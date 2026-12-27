import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Score

open Finset
open scoped Classical

variable {H I X J O : Type*}

structure Law (H : Type*) [Fintype H] where
  prob : H → ℝ
  nonneg : ∀ h, 0 ≤ prob h
  total : ∑ h, prob h = 1

structure Joint (I X : Type*) [Fintype I] [Fintype X] where
  prob : I → X → ℝ
  nonneg : ∀ i x, 0 ≤ prob i x
  total : ∑ x, ∑ i, prob i x = 1

section Finite

variable [Fintype I] [Fintype X]

def prior (μ : Joint I X) (i : I) : ℝ := ∑ x, μ.prob i x

def traceMass (μ : Joint I X) (x : X) : ℝ := ∑ i, μ.prob i x

def entropy (μ : Joint I X) : ℝ :=
  ∑ x, traceMass μ x * (-Real.log (traceMass μ x))

def information (μ : Joint I X) : ℝ :=
  ∑ x, ∑ i, μ.prob i x *
    (Real.log (μ.prob i x) - Real.log (prior μ i * traceMass μ x))

def mean (μ : Joint I X) (F : I → X → ℝ) : ℝ :=
  ∑ x, ∑ i, μ.prob i x * F i x

theorem prior_nonneg (μ : Joint I X) (i : I) : 0 ≤ prior μ i :=
  sum_nonneg fun x _ => μ.nonneg i x

theorem traceMass_nonneg (μ : Joint I X) (x : X) : 0 ≤ traceMass μ x :=
  sum_nonneg fun i _ => μ.nonneg i x

theorem prior_total (μ : Joint I X) : ∑ i, prior μ i = 1 := by
  unfold prior
  rw [sum_comm]
  exact μ.total

theorem le_prior (μ : Joint I X) (i : I) (x : X) : μ.prob i x ≤ prior μ i :=
  single_le_sum (f := μ.prob i) (fun y _ => μ.nonneg i y) (mem_univ x)

theorem le_traceMass (μ : Joint I X) (i : I) (x : X) : μ.prob i x ≤ traceMass μ x :=
  single_le_sum (f := fun j => μ.prob j x) (fun j _ => μ.nonneg j x) (mem_univ i)

theorem product_pos (μ : Joint I X) (i : I) (x : X) (hp : 0 < μ.prob i x) :
    0 < prior μ i * traceMass μ x :=
  mul_pos (hp.trans_le (le_prior μ i x)) (hp.trans_le (le_traceMass μ i x))

theorem information_le_entropy (μ : Joint I X) :
    information μ ≤ entropy μ := by
  unfold information entropy
  refine sum_le_sum fun x _ => ?_
  conv_rhs => lhs; unfold traceMass
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (μ.nonneg i x).eq_or_lt with hz | hp
  · simp [← hz]
  have hi := hp.trans_le (le_prior μ i x)
  have hx := hp.trans_le (le_traceMass μ i x)
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [Real.log_mul hi.ne' hx.ne']
  linarith only [Real.log_le_log hp (le_prior μ i x)]

private theorem atom_score {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) :
    a * f ≤ a * (Real.log a - Real.log b) + (b * Real.exp f - a) := by
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz]
    simpa using mul_nonneg hb (Real.exp_pos f).le
  have aux := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp ((Real.log b + f) - Real.log a)) hp.le
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (hs hp), Real.exp_log hp,
    mul_div_cancel₀ _ hp.ne'] at aux
  linarith only [aux]

theorem score_le_information (μ : Joint I X) (F : I → X → ℝ)
    (hnorm : ∀ x, 0 < traceMass μ x → ∑ i, prior μ i * Real.exp (F i x) ≤ 1) :
    mean μ F ≤ information μ := by
  unfold mean information
  refine sum_le_sum fun x _ => ?_
  have residual :
      (∑ i, (prior μ i * traceMass μ x * Real.exp (F i x) - μ.prob i x)) ≤ 0 := by
    have h : traceMass μ x * (∑ i, prior μ i * Real.exp (F i x)) ≤ traceMass μ x := by
      rcases (traceMass_nonneg μ x).eq_or_lt with hz | hp
      · simp [← hz]
      exact mul_le_of_le_one_right hp.le (hnorm x hp)
    rw [sum_sub_distrib]
    apply sub_nonpos.mpr
    rw [mul_sum] at h
    simpa only [traceMass, mul_left_comm, mul_assoc] using h
  apply le_trans (sum_le_sum fun i _ =>
    atom_score (f := F i x) (μ.nonneg i x)
      (mul_nonneg (prior_nonneg μ i) (traceMass_nonneg μ x)) (product_pos μ i x))
  rw [sum_add_distrib]
  exact add_le_of_nonpos_right residual

def partitionZ (μ : Joint I X) (S : I → O → ℝ) (θ : ℝ) (o : O) : ℝ :=
  ∑ i, prior μ i * Real.exp (θ * S i o)

def tilted (μ : Joint I X) (S : I → O → ℝ) (ω : X → O) (θ : ℝ)
    (i : I) (x : X) : ℝ :=
  θ * S i (ω x) - Real.log (partitionZ μ S θ (ω x))

theorem partitionZ_pos (μ : Joint I X) (S : I → O → ℝ) (θ : ℝ) (o : O) :
    0 < partitionZ μ S θ o := by
  have hn : (∑ i, prior μ i) ≠ 0 := by rw [prior_total]; exact one_ne_zero
  obtain ⟨i, hi, hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact sum_pos' (fun j _ => mul_nonneg (prior_nonneg μ j) (Real.exp_pos _).le)
    ⟨i, hi, mul_pos ((prior_nonneg μ i).lt_of_ne hp.symm) (Real.exp_pos _)⟩

theorem tilted_normalized (μ : Joint I X) (S : I → O → ℝ) (ω : X → O) (θ : ℝ) (x : X) :
    ∑ i, prior μ i * Real.exp (tilted μ S ω θ i x) = 1 := by
  have hp := partitionZ_pos μ S θ (ω x)
  simp only [tilted, Real.exp_sub, Real.exp_log hp, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  exact mul_inv_cancel₀ hp.ne'

theorem tilted_le_information (μ : Joint I X) (S : I → O → ℝ) (ω : X → O) (θ : ℝ) :
    mean μ (tilted μ S ω θ) ≤ information μ :=
  score_le_information μ _ fun x _ => (tilted_normalized μ S ω θ x).le

theorem mean_tilted (μ : Joint I X) (S : I → O → ℝ) (ω : X → O) (θ : ℝ) :
    mean μ (tilted μ S ω θ) =
      θ * mean μ (fun i x => S i (ω x)) -
        ∑ x, traceMass μ x * Real.log (partitionZ μ S θ (ω x)) := by
  simp only [mean, tilted, traceMass, sum_mul, mul_sum, mul_sub, sum_sub_distrib,
    mul_left_comm]

end Finite

section Conditional

variable [Fintype H] [Fintype I] [Fintype X]

def condEntropy (q : Law H) (μ : H → Joint I X) : ℝ :=
  ∑ h, q.prob h * entropy (μ h)

def condInformation (q : Law H) (μ : H → Joint I X) : ℝ :=
  ∑ h, q.prob h * information (μ h)

def condMean (q : Law H) (μ : H → Joint I X) (F : H → I → X → ℝ) : ℝ :=
  ∑ h, q.prob h * mean (μ h) (F h)

theorem condInformation_le_condEntropy (q : Law H) (μ : H → Joint I X) :
    condInformation q μ ≤ condEntropy q μ :=
  sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (information_le_entropy (μ h)) (q.nonneg h)

theorem condScore_le_condInformation (q : Law H) (μ : H → Joint I X) (F : H → I → X → ℝ)
    (hnorm : ∀ h, 0 < q.prob h → ∀ x, 0 < traceMass (μ h) x →
      ∑ i, prior (μ h) i * Real.exp (F h i x) ≤ 1) :
    condMean q μ F ≤ condInformation q μ := by
  refine sum_le_sum fun h _ => ?_
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (score_le_information _ _ (hnorm h hp)) hp.le

theorem conditional_tilted (q : Law H) (μ : H → Joint I X)
    (S : H → I → O → ℝ) (ω : H → X → O) (θ : ℝ) :
    condMean q μ (fun h => tilted (μ h) (S h) (ω h) θ) ≤ condInformation q μ ∧
    condInformation q μ ≤ condEntropy q μ := by
  exact ⟨condScore_le_condInformation _ _ _ (fun h _ x _ =>
    (tilted_normalized (μ h) (S h) (ω h) θ x).le), condInformation_le_condEntropy _ _⟩

theorem final_design (q : Law H) (μ : H → Joint I X) (S : H → I → O → ℝ)
    (ω : H → X → O) (c₂ : ℝ) (D : ℕ) (hD : 20 ≤ Real.log D)
    (hscore : c₂ ^ 2 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ) / 8 ≤
      condMean q μ (fun h => tilted (μ h) (S h) (ω h) c₂)) :
    c₂ ^ 2 / 160 * Real.log D ≤ condInformation q μ ∧
    c₂ ^ 2 / 160 * Real.log D ≤ condEntropy q μ := by
  have hfloor : Real.log (D : ℝ) ≤ 20 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ) := by
    linarith only [hD, Nat.lt_floor_add_one (Real.log (D : ℝ) / 10)]
  have hscale : c₂ ^ 2 / 160 * Real.log D ≤
      c₂ ^ 2 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ) / 8 := by
    linarith only [mul_le_mul_of_nonneg_left hfloor (sq_nonneg c₂)]
  obtain ⟨hs, hi⟩ := conditional_tilted q μ S ω c₂
  have hl := hscale.trans (hscore.trans hs)
  exact ⟨hl, hl.trans hi⟩

end Conditional

section RevealedBits

variable [Fintype J] [DecidableEq J] [Fintype X]

def agreeing (C : Finset J) (b : J → Bool) : Finset (J → Bool) :=
  univ.filter fun i => ∀ j ∈ C, i j = b j

theorem card_agreeing (C : Finset J) (b : J → Bool) :
    (agreeing C b).card ≤ (2 : ℕ) ^ Cᶜ.card := by
  let f : (J → Bool) → (↥(Cᶜ) → Bool) := fun i j => i j
  have h : (agreeing C b).card ≤ (univ : Finset (↥(Cᶜ) → Bool)).card := by
    apply card_le_card_of_injOn f (fun i _ => mem_univ _)
    intro i hi i' hi' he
    have ai : ∀ j ∈ C, i j = b j := (mem_filter.mp hi).2
    have ai' : ∀ j ∈ C, i' j = b j := (mem_filter.mp hi').2
    funext j
    by_cases hj : j ∈ C
    · exact (ai j hj).trans (ai' j hj).symm
    · exact congrFun he ⟨j, mem_compl.mpr hj⟩
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using h

theorem mass_forces_bits (μ : Joint (J → Bool) X)
    (hfair : ∀ i, prior μ i = ((2 : ℝ) ^ Fintype.card J)⁻¹)
    (x : X) (C : Finset J) (b : J → Bool)
    (hforced : ∀ i, 0 < μ.prob i x → ∀ j ∈ C, i j = b j) :
    traceMass μ x ≤ ((2 : ℝ) ^ C.card)⁻¹ := by
  have h : traceMass μ x ≤ ∑ _i ∈ agreeing C b, ((2 : ℝ) ^ Fintype.card J)⁻¹ := by
    unfold traceMass agreeing
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · rw [← hfair i]
      exact le_prior μ i x
    · rename_i hn
      exact le_of_not_gt fun hp => hn (hforced i hp)
  rw [sum_const, nsmul_eq_mul] at h
  have hc : ((agreeing C b).card : ℝ) ≤ (2 : ℝ) ^ Cᶜ.card := by
    exact_mod_cast card_agreeing C b
  have hn : 0 < (2 : ℝ) ^ Cᶜ.card := pow_pos (by norm_num) _
  refine h.trans ((mul_le_mul_of_nonneg_right hc
    (inv_nonneg.mpr (pow_nonneg (by norm_num) _))).trans ?_)
  rw [← card_compl_add_card C, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn.ne',
    one_mul]

theorem entropy_forces_bits (μ : Joint (J → Bool) X)
    (hfair : ∀ i, prior μ i = ((2 : ℝ) ^ Fintype.card J)⁻¹)
    (C : X → Finset J) (b : X → J → Bool)
    (hforced : ∀ i x, 0 < μ.prob i x → ∀ j ∈ C x, i j = b x j) :
    Real.log 2 * (∑ x, traceMass μ x * ((C x).card : ℝ)) ≤ entropy μ := by
  unfold entropy
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (traceMass_nonneg μ x).eq_or_lt with hz | hp
  · simp [← hz]
  have h := Real.log_le_log hp (mass_forces_bits μ hfair x (C x) (b x)
    (fun i => hforced i x))
  rw [Real.log_inv, Real.log_pow] at h
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  linarith only [h]

def discrepancies (base read : J → Bool → Bool) : Finset J :=
  univ.filter fun j => ∃ v, read j v ≠ base j v

def inferSide (base read : J → Bool → Bool) (j : J) : Bool :=
  if read j false = base j false then false else true

omit [DecidableEq J] in
theorem matching_side_forced (base read : J → Bool → Bool) (i : J → Bool)
    (hmatch : ∀ j, read j (i j) = base j (i j)) (j : J)
    (hj : j ∈ discrepancies base read) :
    i j = inferSide base read j := by
  have hm := hmatch j
  unfold inferSide
  cases he : i j with
  | false =>
    rw [he] at hm
    exact (ite_eq_left hm).symm
  | true =>
    rw [he] at hm
    obtain ⟨v, hv⟩ := (mem_filter.mp hj).2
    cases v with
    | false => exact (ite_eq_right hv).symm
    | true => exact (hv hm).elim

theorem paired_entropy (μ : Joint (J → Bool) X)
    (base : J → Bool → Bool) (read : X → J → Bool → Bool)
    (hfair : ∀ i, prior μ i = ((2 : ℝ) ^ Fintype.card J)⁻¹)
    (hmatch : ∀ i x, 0 < μ.prob i x → ∀ j, read x j (i j) = base j (i j)) :
    Real.log 2 *
      (∑ x, traceMass μ x * ((discrepancies base (read x)).card : ℝ)) ≤ entropy μ :=
  entropy_forces_bits μ hfair (fun x => discrepancies base (read x))
    (fun x => inferSide base (read x))
    (fun i x hp => matching_side_forced _ _ _ (hmatch i x hp))

theorem conditional_paired_entropy [Fintype H]
    (q : Law H) (μ : H → Joint (J → Bool) X)
    (base : H → J → Bool → Bool) (read : H → X → J → Bool → Bool)
    (hfair : ∀ h, 0 < q.prob h → ∀ i, prior (μ h) i = ((2 : ℝ) ^ Fintype.card J)⁻¹)
    (hmatch : ∀ h, 0 < q.prob h → ∀ i x, 0 < (μ h).prob i x →
      ∀ j, read h x j (i j) = base h j (i j)) :
    Real.log 2 * (∑ h, q.prob h *
      ∑ x, traceMass (μ h) x * ((discrepancies (base h) (read h x)).card : ℝ)) ≤
        condEntropy q μ := by
  unfold condEntropy
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · simp [← hz]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (paired_entropy _ _ _ (hfair h hp) (hmatch h hp)) hp.le

end RevealedBits

section Push

variable {G : Type*} [Fintype I] [Fintype X] [DecidableEq X] [Fintype G]

def push (p : Law G) (f : G → X) (x : X) : ℝ :=
  ∑ g, if f g = x then p.prob g else 0

theorem push_total (p : Law G) (f : G → X) : ∑ x, push p f x = 1 := by
  unfold push
  rw [sum_comm]
  simpa using p.total

theorem push_mean (p : Law G) (f : G → X) (l : X → ℝ) :
    ∑ x, push p f x * l x = ∑ g, p.prob g * l (f g) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp

omit [Fintype X] in
theorem push_support (p : Law G) (f : G → X) (x : X) (hp : push p f x ≠ 0) :
    ∃ g, 0 < p.prob g ∧ f g = x := by
  obtain ⟨g, _, hg⟩ := exists_ne_zero_of_sum_ne_zero hp
  split at hg
  · rename_i he
    exact ⟨g, (p.nonneg g).lt_of_ne hg.symm, he⟩
  · exact (hg rfl).elim

def observed (p : Law I) (K : I → Law G) (f : G → X) : Joint I X where
  prob i x := p.prob i * push (K i) f x
  nonneg i x := by
    refine mul_nonneg (p.nonneg i) (sum_nonneg fun g _ => ?_)
    split
    · exact (K i).nonneg g
    · exact le_rfl
  total := by
    rw [sum_comm]
    simp only [← mul_sum, push_total, mul_one, p.total]

theorem prior_observed (p : Law I) (K : I → Law G) (f : G → X) (i : I) :
    prior (observed p K f) i = p.prob i := by
  simp only [prior, observed, ← mul_sum, push_total, mul_one]

theorem trace_mean_observed (p : Law I) (K : I → Law G) (f : G → X) (l : X → ℝ) :
    ∑ x, traceMass (observed p K f) x * l x =
      ∑ i, p.prob i * ∑ g, (K i).prob g * l (f g) := by
  simp only [traceMass, observed, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, push_mean]

end Push

section Tables

variable {S G : Type*} [Fintype J] [DecidableEq J] [Fintype S] [Fintype G]

def iid (J : Type*) [Fintype J] [DecidableEq J] (α : Law S) : Law (J → S) where
  prob r := ∏ j, α.prob (r j)
  nonneg r := prod_nonneg fun j _ => α.nonneg (r j)
  total := by
    rw [← Fintype.prod_sum (fun (_ : J) (s : S) => α.prob s)]
    simp [α.total]

theorem iid_single (α : Law S) (j : J) (f : S → ℝ) :
    ∑ r, (iid J α).prob r * f (r j) = ∑ s, α.prob s * f s := by
  let L (k : J) (s : S) := α.prob s * (if j = k then f s else 1)
  calc
    _ = ∑ r : J → S, ∏ k, L k (r k) := by
      refine sum_congr rfl fun r _ => ?_
      simp only [L, prod_mul_distrib, iid]
      rw [Fintype.prod_ite_eq j (fun k => f (r k))]
    _ = ∏ k, ∑ s, L k s := (Fintype.prod_sum L).symm
    _ = ∏ k : J, if j = k then ∑ s, α.prob s * f s else 1 := by
      refine prod_congr rfl fun k _ => ?_
      by_cases he : j = k
      · simp [L, he]
      · simp [L, he, α.total]
    _ = _ := Fintype.prod_ite_eq j (fun _ => ∑ s, α.prob s * f s)

theorem iid_count (α : Law S) (f : S → ℝ) :
    ∑ r, (iid J α).prob r * (∑ j, f (r j)) =
      (Fintype.card J : ℝ) * ∑ s, α.prob s * f s := by
  simp only [mul_sum _ _ ((iid J α).prob _)]
  rw [sum_comm]
  simp only [iid_single, sum_const, card_univ, nsmul_eq_mul]

def kept (i : J → Bool) (w : J → Bool → S) (j : J) : S := w j (i j)

def ghost (i : J → Bool) (w : J → Bool → S) (j : J) : S := w j (!i j)

def unpair (i : J → Bool) : (J → Bool → S) ≃ (J → S) × (J → S) where
  toFun w := (kept i w, ghost i w)
  invFun p j b := if b = i j then p.1 j else p.2 j
  left_inv w := by
    funext j b
    by_cases he : b = i j
    · simp [he, kept]
    · simp [ghost, Bool.eq_not_iff.mpr he]
  right_inv p := by
    apply Prod.ext <;> funext j <;> simp [kept, ghost]

theorem pair_factor (α : Law S) (i : J → Bool) (w : J → Bool → S) :
    (iid J (iid Bool α)).prob w =
      (iid J α).prob (kept i w) * (iid J α).prob (ghost i w) := by
  simp only [iid, ← prod_mul_distrib, Fintype.prod_bool, kept, ghost]
  refine prod_congr rfl fun j _ => ?_
  cases i j <;> simp [mul_comm]

theorem table_expectation (α : Law S) (i : J → Bool) (f : (J → S) → (J → S) → ℝ) :
    ∑ w, (iid J (iid Bool α)).prob w * f (kept i w) (ghost i w) =
      ∑ r, (iid J α).prob r * ∑ r', (iid J α).prob r' * f r r' := by
  let F (p : (J → S) × (J → S)) :=
    (iid J α).prob p.1 * (iid J α).prob p.2 * f p.1 p.2
  calc
    _ = ∑ w, F (unpair i w) := by
      refine sum_congr rfl fun w _ => ?_
      rw [pair_factor α i w]
      rfl
    _ = ∑ p, F p := Equiv.sum_comp (unpair i) F
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [F, mul_sum, mul_assoc]

def fair (J : Type*) [Fintype J] [DecidableEq J] : Law (J → Bool) where
  prob _ := ((2 : ℝ) ^ Fintype.card J)⁻¹
  nonneg _ := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  total := by
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne'

def readings (w : J → Bool → S) (g : S → Bool) (j : J) (b : Bool) : Bool := g (w j b)

def tableJoint (K : (J → S) → Law G) (row : G → S → Bool) (w : J → Bool → S) :
    Joint (J → Bool) (J → Bool → Bool) :=
  observed (fair J) (fun i => K (kept i w)) (fun g => readings w (row g))

def misses (h g : S → Bool) (r : J → S) : ℝ :=
  ∑ j, if g (r j) ≠ h (r j) then 1 else 0

omit [Fintype S] [DecidableEq J] in
theorem discrepancies_eq_misses (h g : S → Bool) (w : J → Bool → S) (i : J → Bool)
    (hm : ∀ j, g (kept i w j) = h (kept i w j)) :
    ((discrepancies (readings w h) (readings w g)).card : ℝ) = misses h g (ghost i w) := by
  unfold discrepancies misses
  rw [sum_boole]
  congr 2
  refine filter_congr fun j _ => ?_
  constructor
  · rintro ⟨v, hv⟩
    have hne : v ≠ i j := by
      rintro rfl
      exact hv (hm j)
    rw [Bool.eq_not_iff.mpr hne] at hv
    exact hv
  · exact fun he => ⟨!i j, he⟩

omit [Fintype S] in

theorem fixed_table_bound (K : (J → S) → Law G) (row : G → S → Bool) (h : S → Bool)
    (w : J → Bool → S)
    (hmatch : ∀ i g, 0 < (K (kept i w)).prob g →
      ∀ j, row g (kept i w j) = h (kept i w j)) :
    Real.log 2 * (∑ i, (fair J).prob i *
      ∑ g, (K (kept i w)).prob g * misses h (row g) (ghost i w)) ≤
        entropy (tableJoint K row w) := by
  have hf : ∀ i, prior (tableJoint K row w) i = ((2 : ℝ) ^ Fintype.card J)⁻¹ := by
    intro i
    rw [tableJoint, prior_observed]
    rfl
  have hm : ∀ i x, 0 < (tableJoint K row w).prob i x →
      ∀ j, x j (i j) = readings w h j (i j) := by
    intro i x hp
    have hz : push (K (kept i w)) (fun g => readings w (row g)) x ≠ 0 :=
      (mul_ne_zero_iff.mp hp.ne').2
    obtain ⟨g, hg, rfl⟩ := push_support _ _ _ hz
    exact hmatch i _ hg
  have bound := paired_entropy _ _ (fun x => x) hf hm
  unfold tableJoint at bound
  rw [trace_mean_observed] at bound
  refine le_trans ?_ bound
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rcases ((K (kept i w)).nonneg g).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [discrepancies_eq_misses h (row g) w i (hmatch i _ hp)]

def risk (α : Law S) (h g : S → Bool) : ℝ :=
  ∑ s, α.prob s * if g s ≠ h s then 1 else 0

def expectedRisk (α : Law S) (K : (J → S) → Law G) (row : G → S → Bool) (h : S → Bool) : ℝ :=
  ∑ r, (iid J α).prob r * ∑ g, (K r).prob g * risk α h (row g)

theorem independent_misses (α : Law S) (K : (J → S) → Law G) (row : G → S → Bool)
    (h : S → Bool) :
    (∑ r, (iid J α).prob r * ∑ r', (iid J α).prob r' *
      ∑ g, (K r).prob g * misses h (row g) r') =
      (Fintype.card J : ℝ) * expectedRisk α K row h := by
  unfold expectedRisk
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (Fintype.card J : ℝ)]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  simp only [mul_left_comm _ ((K r).prob g), ← mul_sum]
  unfold misses risk
  rw [iid_count α (J := J) (fun s => if row g s ≠ h s then 1 else 0)]

theorem swap_law (α : Law S) (f : (J → Bool) → (J → S) → (J → S) → ℝ) :
    (∑ w, (iid J (iid Bool α)).prob w *
      ∑ i, (fair J).prob i * f i (kept i w) (ghost i w)) =
    ∑ i, (fair J).prob i *
      ∑ r, (iid J α).prob r * ∑ r', (iid J α).prob r' * f i r r' := by
  simp only [mul_sum _ _ ((iid J (iid Bool α)).prob _)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_left_comm _ ((fair J).prob i), ← mul_sum _ _ ((fair J).prob i)]
  rw [table_expectation α i (f i)]

theorem paired_stage (α : Law S) (K : (J → S) → Law G) (row : G → S → Bool)
    (h : S → Bool) (hmatch : ∀ r, 0 < (iid J α).prob r →
      ∀ g, 0 < (K r).prob g → ∀ j, row g (r j) = h (r j)) :
    (Fintype.card J : ℝ) * Real.log 2 * expectedRisk α K row h ≤
      condEntropy (iid J (iid Bool α)) (tableJoint K row) := by
  have bound : (∑ w, (iid J (iid Bool α)).prob w *
      (Real.log 2 * (∑ i, (fair J).prob i *
        ∑ g, (K (kept i w)).prob g * misses h (row g) (ghost i w)))) ≤
      condEntropy (iid J (iid Bool α)) (tableJoint K row) := by
    refine sum_le_sum fun w _ => ?_
    rcases ((iid J (iid Bool α)).nonneg w).eq_or_lt with hz | hp
    · simp [← hz]
    refine mul_le_mul_of_nonneg_left (fixed_table_bound K row h w ?_) hp.le
    intro i
    rw [pair_factor α i w] at hp
    exact hmatch _ (((iid J α).nonneg _).lt_of_ne
      (mul_ne_zero_iff.mp hp.ne').1.symm)
  refine le_trans (le_of_eq ?_) bound
  simp only [mul_left_comm _ (Real.log 2), ← mul_sum _ _ (Real.log 2)]
  rw [swap_law α (fun (_ : J → Bool) r r' => ∑ g, (K r).prob g * misses h (row g) r')]
  rw [← sum_mul, (fair J).total, one_mul]
  rw [independent_misses]
  ring

theorem averaged_paired_stage [Fintype H] (q : Law H) (α : H → Law S)
    (K : H → (J → S) → Law G) (row : G → S → Bool) (base : H → S → Bool)
    (hmatch : ∀ t, 0 < q.prob t → ∀ r, 0 < (iid J (α t)).prob r →
      ∀ g, 0 < (K t r).prob g → ∀ j, row g (r j) = base t (r j)) :
    (Fintype.card J : ℝ) * Real.log 2 *
      (∑ t, q.prob t * expectedRisk (α t) (K t) row (base t)) ≤
      ∑ t, q.prob t *
        condEntropy (iid J (iid Bool (α t))) (tableJoint (K t) row) := by
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rcases (q.nonneg t).eq_or_lt with hz | hp
  · simp [← hz]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (paired_stage (α t) (K t) row (base t) (hmatch t hp)) hp.le

end Tables

end SampleCompression.Score
