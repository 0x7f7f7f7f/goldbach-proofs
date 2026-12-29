import Mathlib

namespace OuterQuasiMinusculeRoots

abbrev D := Fin 6 → ℤ

def C (r : D) : D :=
  ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
    2*r 4-r 0-r 5, 2*r 5-r 4]

def b (r s : D) : ℤ := ∑ i, r i * C s i

def root (r : D) : Prop := b r r = 2

instance (r : D) : Decidable (root r) := inferInstanceAs (Decidable (b r r = 2))

def e (i j : Fin 6) : ℤ := if j = i then 1 else 0

def θ : D := ![3,2,2,1,2,1]
def δ : D := ![2,1,1,0,1,0]

def ht (r : D) : ℤ := ∑ i, r i

lemma b_symm (r s : D) : b r s = b s r := by
  norm_num [b, C, Fin.sum_univ_six]
  ring

lemma b_add_left (r s t : D) : b (r+s) t = b r t + b s t := by
  simp only [b, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma b_add_right (r s t : D) : b r (s+t) = b r s + b r t := by
  rw [b_symm, b_add_left, b_symm s, b_symm t]

lemma b_sub_left (r s t : D) : b (r-s) t = b r t - b s t := by
  simp only [b, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma b_sub_right (r s t : D) : b r (s-t) = b r s - b r t := by
  rw [b_symm, b_sub_left, b_symm s, b_symm t]

lemma b_neg_left (r s : D) : b (-r) s = -b r s := by
  simp only [b, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma b_neg_right (r s : D) : b r (-s) = -b r s := by
  rw [b_symm, b_neg_left, b_symm s]

lemma b_zero_left (r : D) : b 0 r = 0 := by simp [b]

lemma b_zero_right (r : D) : b r 0 = 0 := by rw [b_symm, b_zero_left]

lemma b_e_left (i : Fin 6) (r : D) : b (e i) r = C r i := by
  simp [b, e, ite_mul]

lemma b_e_right (r : D) (i : Fin 6) : b r (e i) = C r i := by
  rw [b_symm, b_e_left]

lemma b_theta (r : D) : b r θ = r 1 := by
  norm_num [b, C, θ, Fin.sum_univ_six]

lemma root_neg_iff (r : D) : root (-r) ↔ root r := by
  rw [root, root, b_neg_left, b_neg_right, neg_neg]

lemma root_e (i : Fin 6) : root (e i) := by
  rw [root, b_e_left]
  fin_cases i <;> decide

lemma root_theta : root θ := by rw [root, b_theta]; rfl

lemma root_delta : root δ := by
  norm_num [root, b, C, δ, Fin.sum_univ_six]

lemma not_root_zero : ¬ root 0 := by rw [root, b_zero_left]; decide

lemma ht_add (r s : D) : ht (r+s) = ht r + ht s := by
  simp only [ht, Pi.add_apply, Finset.sum_add_distrib]

lemma ht_sub (r s : D) : ht (r-s) = ht r - ht s := by
  simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]

lemma ht_neg (r : D) : ht (-r) = -ht r := by
  simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]

lemma ht_e (i : Fin 6) : ht (e i) = 1 := by simp [ht, e]

lemma ht_theta : ht θ = 11 := by norm_num [ht, θ, Fin.sum_univ_six]

lemma ht_delta : ht δ = 5 := by norm_num [ht, δ, Fin.sum_univ_six]

lemma b_add_self (r s : D) :
    b (r+s) (r+s) = b r r + 2 * b r s + b s s := by
  rw [b_add_left, b_add_right, b_add_right, b_symm s r]
  ring

lemma b_sub_self (r s : D) :
    b (r-s) (r-s) = b r r - 2 * b r s + b s s := by
  rw [b_sub_left, b_sub_right, b_sub_right, b_symm s r]
  ring

lemma b_smul_left (a : ℤ) (r s : D) : b (a • r) s = a * b r s := by
  simp only [b, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma b_smul_right (a : ℤ) (r s : D) : b r (a • s) = a * b r s := by
  rw [b_symm, b_smul_left, b_symm s]

-- An integral diagonalization, eliminating the leaves of the diagram first.
lemma b_diag (r : D) :
    6*b r r = (r 0)^2 + 3*(2*r 1-r 0)^2 +
      (3*r 2-2*r 0)^2 + 3*(2*r 3-r 2)^2 +
      (3*r 4-2*r 0)^2 + 3*(2*r 5-r 4)^2 := by
  norm_num [b, C, Fin.sum_univ_six]
  ring

lemma b_even (r : D) : ∃ m : ℤ, b r r = 2*m := by
  refine ⟨(∑ i, (r i)^2) - r 0*(r 1+r 2+r 4) - r 2*r 3 - r 4*r 5, ?_⟩
  norm_num [b, C, Fin.sum_univ_six]
  ring

lemma b_pos {r : D} (hr : r ≠ 0) : 2 ≤ b r r := by
  by_contra! h
  have hd := b_diag r
  obtain ⟨z,hz⟩ := b_even r
  have h0 := sq_nonneg (r 0)
  have h1 := sq_nonneg (2*r 1-r 0)
  have h2 := sq_nonneg (3*r 2-2*r 0)
  have h3 := sq_nonneg (2*r 3-r 2)
  have h4 := sq_nonneg (3*r 4-2*r 0)
  have h5 := sq_nonneg (2*r 5-r 4)
  have e0 : r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e1 : 2*r 1-r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e2 : 3*r 2-2*r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e3 : 2*r 3-r 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have e4 : 3*r 4-2*r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e5 : 2*r 5-r 4 = 0 := sq_eq_zero_iff.mp (by omega)
  apply hr
  funext i
  fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.reduceFinMk] <;> omega

lemma b_nonneg (r : D) : 0 ≤ b r r := by
  by_cases h : r = 0
  · rw [h, b_zero_left]
  · exact le_trans (by decide : (0 : ℤ) ≤ 2) (b_pos h)

lemma root_ne_zero {r : D} (hr : root r) : r ≠ 0 := by
  rintro rfl
  exact not_root_zero hr

lemma root_add_iff {r s : D} (hr : root r) (hs : root s) :
    root (r+s) ↔ b r s = -1 := by
  unfold root at *
  rw [b_add_self, hr, hs]
  omega

lemma root_sub_iff {r s : D} (hr : root r) (hs : root s) :
    root (r-s) ↔ b r s = 1 := by
  unfold root at *
  rw [b_sub_self, hr, hs]
  omega

lemma b_le_one {r s : D} (hr : root r) (hs : root s) (hne : r ≠ s) :
    b r s ≤ 1 := by
  have hh := b_pos (sub_ne_zero.mpr hne)
  unfold root at hr hs
  rw [b_sub_self, hr, hs] at hh
  omega

lemma neg_one_le_b {r s : D} (hr : root r) (hs : root s) (hne : r ≠ -s) :
    -1 ≤ b r s := by
  have h := b_le_one hr ((root_neg_iff _).mpr hs) hne
  rw [b_neg_right] at h
  omega

-- Columns of three times the inverse Cartan matrix, kept integral.
private def weight3 : Fin 6 → D :=
  ![![18,9,12,6,12,6], ![9,6,6,3,6,3], ![12,6,10,5,8,4],
    ![6,3,5,4,4,2], ![12,6,8,4,10,5], ![6,3,4,2,5,4]]

private lemma b_weight3 (i : Fin 6) (r : D) : b r (weight3 i) = 3*r i := by
  fin_cases i <;> norm_num [b, C, weight3, Fin.sum_univ_six, mul_comm]

lemma theta_pos (i : Fin 6) : 0 < θ i := by fin_cases i <;> decide

lemma root_bound {r : D} (hr : root r) (i : Fin 6) : -θ i ≤ r i ∧ r i ≤ θ i := by
  have h := b_nonneg ((3*r i) • r - (2:ℤ) • weight3 i)
  simp only [b_sub_self, b_smul_left, b_smul_right, b_weight3, Pi.smul_apply,
    smul_eq_mul, show b r r = 2 from hr] at h
  have hq : 3*(r i)^2 ≤ 2*weight3 i i := by nlinarith only [h]
  have ht : 2*weight3 i i < 3*(θ i+1)^2 := by fin_cases i <;> decide
  have hp := theta_pos i
  constructor
  · by_contra! he
    have ha : θ i + 1 ≤ -(r i) := by omega
    have hsq := pow_le_pow_left₀ (by omega : 0 ≤ θ i + 1) ha 2
    rw [neg_sq] at hsq
    omega
  · by_contra! he
    have ha : θ i + 1 ≤ r i := by omega
    have hsq := pow_le_pow_left₀ (by omega : 0 ≤ θ i + 1) ha 2
    omega

lemma root_finite : Set.Finite {r | root r} := by
  apply (Set.finite_Icc (-θ) θ).subset
  exact fun _ hr => ⟨fun i => (root_bound hr i).1, fun i => (root_bound hr i).2⟩

lemma root_distinct_mod_two {r s : D} (hr : root r) (hs : root s)
    (hne : r ≠ s) (hopp : r ≠ -s) : ∃ i, ¬ (2 : ℤ) ∣ (r i - s i) := by
  by_contra! h
  choose w hw using h
  have he : r - s = (2 : ℤ) • w := by
    funext i
    exact hw i
  have hn : w ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at he
    exact hne (sub_eq_zero.mp he)
  have hp := b_pos hn
  have hl := neg_one_le_b hr hs hopp
  have hb := b_sub_self r s
  rw [he, b_smul_left, b_smul_right, show b r r = 2 from hr, show b s s = 2 from hs] at hb
  omega

lemma ht_le {r : D} (hr : root r) : ht r ≤ 11 := by
  rw [← ht_theta]
  exact Finset.sum_le_sum (fun i _ => (root_bound hr i).2)

lemma ht_eq {r : D} (hr : root r) (h : ht r = 11) : r = θ := by
  funext i
  by_contra hi
  have hl : ht r < ht θ := Finset.sum_lt_sum (fun j _ => (root_bound hr j).2)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (root_bound hr i).2 hi⟩
  rw [h, ht_theta] at hl
  exact lt_irrefl _ hl

-- The only nonzero lattice point in the nonpositive chamber with first
-- arm coordinate strictly above -2 would have to vanish by integrality.
private lemma chamber_vanish {r : D} (h : ∀ i, C r i ≤ 0) (h1 : -1 ≤ r 1) : r = 0 := by
  have h0 := h 0
  have h1' := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [C] at h0 h1' h2 h3 h4 h5
  have h2' : 3*r 2 ≤ 2*r 0 := by omega
  have h4' : 3*r 4 ≤ 2*r 0 := by omega
  have he : r 0 = 0 := by
    have hu : r 0 ≤ 0 := by omega
    have hl : -2 ≤ r 0 := by omega
    interval_cases he : r 0 <;> omega
  funext i
  fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.reduceFinMk] <;> omega

lemma root_minimal {a : D} (ha : root a) (h : ∀ i, ¬ root (a - e i))
    (hne : ∀ i, a ≠ e i) : a = -θ := by
  have hC (i : Fin 6) : C a i ≤ 0 := by
    have hl := b_le_one ha (root_e i) (hne i)
    have hn := mt (root_sub_iff ha (root_e i)).mpr (h i)
    rw [b_e_right] at hl hn
    omega
  by_contra hθ
  have h1 := neg_one_le_b ha root_theta hθ
  rw [b_theta] at h1
  exact root_ne_zero ha (chamber_vanish hC h1)

private lemma C_upper {r : D} (hr : 0 ≤ r) (i : Fin 6) : C r i ≤ 2 * r i := by
  have h0 : 0 ≤ r 0 := hr 0
  have h1 : 0 ≤ r 1 := hr 1
  have h2 : 0 ≤ r 2 := hr 2
  have h3 : 0 ≤ r 3 := hr 3
  have h4 : 0 ≤ r 4 := hr 4
  have h5 : 0 ≤ r 5 := hr 5
  fin_cases i <;> norm_num [C] <;> omega

-- Disjoint nonnegative parts have nonpositive pairing. If both parts were
-- nonzero, the norm of their difference would be at least four.
lemma root_sign {r : D} (hr : root r) : r ≤ 0 ∨ 0 ≤ r := by
  let p : D := fun i => max (r i) 0
  let q : D := fun i => max (-r i) 0
  have hp : 0 ≤ p := fun i => le_max_right _ _
  have hq : 0 ≤ q := fun i => le_max_right _ _
  have hd : p-q = r := by
    funext i
    change max (r i) 0 - max (-r i) 0 = r i
    omega
  have hpq : b p q ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : r i ≤ 0
    · simp [p, max_eq_right hi]
    · have he : q i = 0 := max_eq_right (by omega)
      have hc := C_upper hq i
      rw [he] at hc
      exact mul_nonpos_of_nonneg_of_nonpos (hp i) (by omega)
  by_cases h : p = 0
  · left
    rw [← hd, h, zero_sub]
    exact neg_nonpos.mpr hq
  by_cases h' : q = 0
  · right
    rw [← hd, h', sub_zero]
    exact hp
  have h1 := b_pos h
  have h2 := b_pos h'
  have hn := b_sub_self p q
  rw [hd, show b r r = 2 from hr] at hn
  omega

lemma ht_zero_nonroot {r : D} (h : ht r = 0) : ¬ root r := by
  intro hr
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (root_ne_zero hr)
  have hz : ht 0 = 0 := by simp [ht]
  rcases root_sign hr with hn | hp
  · have hh : ht r < ht 0 := Finset.sum_lt_sum (fun j _ => hn j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hn i) hi⟩
    omega
  · have hh : ht 0 < ht r := Finset.sum_lt_sum (fun j _ => hp j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hp i) hi.symm⟩
    omega

end OuterQuasiMinusculeRoots

noncomputable section
namespace OuterQuasiMinusculeRoots

abbrev R := {r : D // root r}
abbrev M (k : Type) := (Fin 6 → k) × (R → k)
variable {k : Type} [Field k]

def E (r : D) : M k := (0, fun s => if s.1 = r then 1 else 0)
def H (r : D) : M k := (fun i => (r i : k), 0)
def hc (i : Fin 6) : M k →ₗ[k] k :=
  (LinearMap.proj i).comp (LinearMap.fst k _ _)
def cf (s : D) : M k →ₗ[k] k :=
  if h : root s then (LinearMap.proj (⟨s, h⟩ : R)).comp (LinearMap.snd k _ _) else 0
def pair (r : D) : M k →ₗ[k] k := ∑ i, (C r i : k) • hc i

lemma cf_apply (s : D) (hs : root s) (x : M k) : cf s x = x.2 ⟨s, hs⟩ := by
  rw [cf, dite_eq_left hs]
  rfl

lemma cf_nonroot (s : D) (hs : ¬root s) (x : M k) : cf s x = 0 := by
  simp [cf, hs]

lemma cf_E (s r : D) (hs : root s) : cf s (E r : M k) = if s = r then 1 else 0 :=
  cf_apply s hs _

lemma cf_H (s r : D) : cf s (H r : M k) = 0 := by
  by_cases hs : root s
  · exact cf_apply s hs _
  · exact cf_nonroot s hs _

lemma E_nonroot (r : D) (hr : ¬root r) : (E r : M k) = 0 := by
  refine Prod.ext rfl ?_
  funext s
  exact ite_eq_right (show s.1 ≠ r from fun h => hr (h ▸ s.2))

lemma pair_apply (s : D) (x : M k) :
    pair s x = ∑ i, (C s i : k) * x.1 i := by
  rw [pair, LinearMap.sum_apply]
  rfl

lemma pair_E (r s : D) : pair r (E s : M k) = 0 := by
  simp [pair_apply, E]

lemma pair_H (r s : D) : pair r (H s : M k) = (b s r : k) := by
  simp [pair_apply, H, b, mul_comm]

lemma M_ext {x y : M k} (hf : x.1 = y.1) (hs : ∀ r, root r → cf r x = cf r y) :
    x = y := by
  apply Prod.ext hf
  funext r
  simpa only [cf_apply _ r.2] using hs r.1 r.2

def torAd (i : Fin 6) : M k →ₗ[k] M k :=
  LinearMap.prod 0 (LinearMap.pi fun s : R => (C s.1 i : k) • cf s.1)

def rootAd (r : D) : M k →ₗ[k] M k :=
  LinearMap.prod (LinearMap.smulRight (cf (-r)) (H r : M k).1)
    (LinearMap.pi fun s : R => cf (s.1-r) + if s.1 = r then pair r else 0)

lemma rootAd_fst (r : D) (x : M k) :
    (rootAd r x).1 = cf (-r) x • (H r : M k).1 := rfl

lemma cf_rootAd (s r : D) (hs : root s) (x : M k) :
    cf s (rootAd r x) = cf (s-r) x + if s = r then pair r x else 0 := by
  rw [cf_apply s hs]
  change (cf (s-r) + if s = r then pair r else 0 : M k →ₗ[k] k) x = _
  split <;> simp

lemma rootAd_E (r s : D) (hr : root r) (hs : root s) :
    rootAd r (E s : M k) = if s = -r then H r else E (r+s) := by
  have hterm (t : D) : cf (t-r) (E s : M k) = if t = r+s then 1 else 0 := by
    have h : t-r = s ↔ t = r+s := by rw [sub_eq_iff_eq_add, add_comm]
    by_cases htr : root (t-r)
    · simp only [cf_E _ _ htr, h]
    · rw [cf_nonroot _ htr, ite_eq_right (mt h.mpr (fun he => htr (he.symm ▸ hs)))]
  apply M_ext
  · rw [rootAd_fst, cf_E _ _ ((root_neg_iff r).mpr hr)]
    by_cases he : s = -r
    · rw [he, ite_eq_left rfl, ite_eq_left rfl, one_smul]
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he, zero_smul]
      rfl
  · intro t ht
    rw [cf_rootAd t r ht, pair_E, hterm]
    by_cases he : s = -r
    · simp [he, cf_H, show t ≠ 0 from fun he' => not_root_zero (he' ▸ ht)]
    · simp [he, cf_E _ _ ht]

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k]

instance : Fintype R := root_finite.fintype

def br : M k →ₗ[k] M k →ₗ[k] M k :=
  (∑ i, (hc i).smulRight (torAd i)) +
    ∑ r : R, (cf r.1).smulRight (rootAd r.1)

def T (r : D) (z : k) : M k →ₗ[k] M k :=
  LinearMap.id + z • br (E r) + (z^2) • (cf (-r)).smulRight (E r)

lemma T_apply (r : D) (z : k) (x : M k) :
    T r z x = x + z • br (E r) x + (z^2 * cf (-r) x) • E r := by
  simp only [T, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, mul_smul]

lemma br_apply (x : M k) :
    br x = (∑ i, x.1 i • torAd i) + ∑ r : R, x.2 r • rootAd r.1 := by
  simp only [br, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
  congr 1
  exact Finset.sum_congr rfl (fun r _ => by rw [cf_apply _ r.2])

lemma br_E (r : D) (hr : root r) : br (E r : M k) = rootAd r := by
  rw [br_apply]
  have h (s : R) : s.1 = r ↔ s = ⟨r,hr⟩ := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp [E, h, ite_smul]

lemma br_EE (r s : D) (hr : root r) (hs : root s) :
    br (E r : M k) (E s) = if s = -r then H r else E (r+s) := by
  rw [br_E _ hr, rootAd_E _ _ hr hs]

lemma br_EH (r s : D) (hr : root r) :
    br (E r : M k) (H s) = (b s r : k) • E r := by
  rw [br_E _ hr]
  apply M_ext
  · rw [rootAd_fst, cf_H, zero_smul, Prod.smul_fst]
    simp [E]
  · intro t ht
    rw [cf_rootAd _ _ ht, cf_H, pair_H, map_smul, cf_E _ _ ht]
    split <;> simp

lemma cf_br_E (s r : D) (hs : root s) (hr : root r) (x : M k) :
    cf s (br (E r) x) = cf (s-r) x + if s = r then pair r x else 0 := by
  rw [br_E _ hr, cf_rootAd s r hs x]

lemma fst_br_E (r : D) (hr : root r) (x : M k) :
    (br (E r) x).1 = cf (-r) x • (H r : M k).1 := by
  rw [br_E _ hr, rootAd_fst]

lemma pair_br_E (s r : D) (hr : root r) (x : M k) :
    pair s (br (E r) x) = (b r s : k) * cf (-r) x := by
  rw [← pair_H, pair_apply, fst_br_E _ hr, pair_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma br_H (r : D) (x : M k) :
    br (H r) x = ∑ i, (r i : k) • torAd i x := by
  simp [br_apply, H, LinearMap.sum_apply]

lemma br_HE (r s : D) (_hs : root s) : br (H r : M k) (E s) = (b r s : k) • E s := by
  rw [br_H]
  have h (i : Fin 6) : torAd i (E s : M k) = (C s i : k) • E s := by
    refine Prod.ext (by simp [torAd, E]) ?_
    funext t
    change (C t.1 i : k) * cf t.1 (E s) = (C s i : k) * (E s : M k).2 t
    rw [cf_apply _ t.2]
    by_cases he : t.1 = s
    · rw [congrArg (fun z => (C z i : k)) he]
    · simp [E, he]
  simp only [h, smul_smul, ← Finset.sum_smul, b, Int.cast_sum, Int.cast_mul]

lemma br_HH (r s : D) : br (H r : M k) (H s) = 0 := by
  rw [br_H]
  have h (i : Fin 6) : torAd i (H s : M k) = 0 := by
    refine Prod.ext rfl ?_
    funext t
    change (C t.1 i : k) * cf t.1 (H s) = 0
    rw [cf_H, mul_zero]
  simp [h]

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k]

lemma expandM (x : M k) : x =
    (∑ i, x.1 i • H (e i)) + ∑ r : R, x.2 r • E r.1 := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [H, E, e, Prod.fst_sum, Finset.sum_apply]
  · funext t
    have hh (r : R) : t.1 = r.1 ↔ t = r := Subtype.ext_iff.symm
    simp [H, E, hh, Prod.snd_sum, Finset.sum_apply]

lemma testM (P : M k → Prop) (hH : ∀ r : D, P (H r)) (hE : ∀ r : D, root r → P (E r))
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (c : k) x, P x → P (c • x)) :
    ∀ x, P x := by
  have h0 : P 0 := by simpa using hs 0 _ (hH 0)
  have hsum {ι : Type} (s : Finset ι) (f : ι → M k) (hf : ∀ i, P (f i)) :
      P (∑ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (hf i) ih
  intro x
  rw [expandM x]
  exact ha _ _ (hsum _ _ (fun i => hs _ _ (hH _))) (hsum _ _ (fun r => hs _ _ (hE _ r.2)))

lemma diag_br (r t : D) (ht : root t) (x : M k) :
    cf t (br (H r) x) = (b r t : k) * cf t x := by
  rw [br_H, map_sum, b, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, cf_apply t ht (torAd i x), Int.cast_mul]
  exact (mul_assoc _ _ _).symm

variable [CharP k 2]

lemma double0 (x : M k) : x + x = 0 := by
  rw [← two_smul k x, CharTwo.two_eq_zero, zero_smul]

lemma eq_self_neg (x : M k) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (double0 x)

lemma H_neg (r : D) : (H (-r) : M k) = H r := by
  apply Prod.ext
  · funext i
    simp [H, CharTwo.neg_eq]
  · rfl

lemma neg_ne {r : D} (hr : root r) : -r ≠ r := by
  intro h
  have hh := congrArg (b r) h
  rw [b_neg_right, show b r r = 2 from hr] at hh
  omega

lemma no_double {r : D} (hr : root r) : ¬root (r+r) := by
  rw [root_add_iff hr hr, show b r r = 2 from hr]
  decide

omit [CharP k 2] in
lemma br_E_same {r : D} (hr : root r) : br (E r : M k) (E r) = 0 := by
  rw [br_EE _ _ hr hr, ite_eq_right (Ne.symm (neg_ne hr)), E_nonroot _ (no_double hr)]

omit [CharP k 2] in
lemma cf_E_neg {r : D} (hr : root r) : cf (-r) (E r : M k) = 0 := by
  rw [cf_E _ _ ((root_neg_iff _).mpr hr), ite_eq_right (neg_ne hr)]

lemma br_comm (x y : M k) : br x y = br y x := by
  have he (r s : D) (hr : root r) (hs : root s) :
      br (E r : M k) (E s) = br (E s) (E r) := by
    rw [br_EE _ _ hr hs, br_EE _ _ hs hr]
    by_cases h : s = -r
    · simp [h, H_neg]
    · simp [h, show r ≠ -s from (mt (fun he => by rw [he, neg_neg]) h), add_comm r s]
  have ah (r : D) (z : M k) : br (H r) z = br z (H r) := by
    refine testM (fun y : M k => br (H r) y = br y (H r)) ?_ ?_ ?_ ?_ z
    · intro t; rw [br_HH, br_HH]
    · intro t ht; rw [br_HE _ _ ht, br_EH _ _ ht]
    · intro u v hu hv; simp [hu,hv]
    · intro c u hu; simp [hu]
  refine testM (fun z : M k => br z y = br y z) (fun r => ah _ _) ?_ ?_ ?_ x
  · intro r hr
    refine testM (fun z : M k => br (E r) z = br z (E r)) (fun t => (ah t _).symm)
      (fun t ht => he _ _ hr ht) ?_ ?_ y
    · intro u v hu hv; simp [hu,hv]
    · intro c u hu; simp [hu]
  · intro u v hu hv; simp [hu,hv]
  · intro c u hu; simp [hu]

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k]

lemma br_kill (r : D) (hr : root r) (x : M k) : cf (-r) (br (E r) x) = 0 := by
  have h : ¬root (-r-r) := by
    rw [sub_eq_add_neg, ← neg_add, root_neg_iff]
    exact no_double hr
  rw [cf_br_E _ r ((root_neg_iff r).mpr hr) hr, cf_nonroot _ h, ite_eq_right (neg_ne hr),
    zero_add]

lemma one_pair {r s : D} (hr : root r) (hs : root s) (h : root (r+s)) : b r (r+s) = 1 := by
  rw [b_add_right, show b r r = 2 from hr, (root_add_iff hr hs).mp h]
  decide

lemma two_opposed {r s : D} (hr : root r) (hp : b r s = 1) : s ≠ -r := by
  rintro rfl
  rw [b_neg_right, show b r r = 2 from hr] at hp
  omega

variable [CharP k 2]

lemma br_sq (r : D) (hr : root r) (x : M k) : br (E r) (br (E r) x) = 0 := by
  refine testM (fun z : M k => br (E r) (br (E r) z) = 0) ?_ ?_ ?_ ?_ x
  · intro s
    rw [br_EH _ _ hr, map_smul, br_E_same hr, smul_zero]
  · intro s hs
    rw [br_EE _ _ hr hs]
    by_cases h : s = -r
    · rw [ite_eq_left h, br_EH _ _ hr, show b r r = 2 from hr, Int.cast_ofNat,
        CharTwo.two_eq_zero, zero_smul]
    rw [ite_eq_right h]
    by_cases hrs : root (r+s)
    · have hu := one_pair hr hs hrs
      have hd : ¬root (r+(r+s)) := by rw [root_add_iff hr hrs, hu]; decide
      rw [br_EE _ _ hr hrs, ite_eq_right (two_opposed hr hu), E_nonroot _ hd]
    · rw [E_nonroot _ hrs, map_zero]
  · intro v w hv hw; rw [map_add, map_add, hv, hw, zero_add]
  · intro c v hv; rw [map_smul, map_smul, hv, smul_zero]

omit [CharP k 2] in
lemma cross_E (r s t : D) (hr : root r) (hs : root s) (ht : root t) :
    br (E (r+s) : M k) (E (r+t)) = (if -r = s+t then 1 else 0 : k) • E r := by
  split
  · next e =>
    have he : r+(s+t) = 0 := by rw [← e, add_neg_cancel]
    have hs' : r+s = -t := eq_neg_of_add_eq_zero_left (by rw [add_assoc, he])
    have ht' : r+t = -s := eq_neg_of_add_eq_zero_left (by rw [add_assoc, add_comm t s, he])
    have hn : -s ≠ -(-t) := by
      rw [neg_neg]
      intro h
      rw [← h, add_neg_cancel] at e
      exact root_ne_zero hr (neg_eq_zero.mp e)
    rw [hs', ht', br_EE _ _ ((root_neg_iff _).mpr ht) ((root_neg_iff _).mpr hs),
      ite_eq_right hn, add_comm (-t), ← neg_add, ← e, neg_neg, one_smul]
  · next e =>
    rw [zero_smul]
    by_cases hs' : root (r+s)
    case neg => rw [E_nonroot _ hs', map_zero, LinearMap.zero_apply]
    by_cases ht' : root (r+t)
    case neg => rw [E_nonroot _ ht', map_zero]
    have h1 := one_pair hr hs hs'
    have h2 := one_pair hr ht ht'
    have hne : r+t ≠ -(r+s) := by
      intro h
      rw [h, b_neg_right, h1] at h2
      omega
    have hh : ¬ root (r+s+(r+t)) := by
      intro hh
      have h3 : 2 ≤ b r (r+s+(r+t)) := by rw [b_add_right, h1, h2]; decide
      have h4 : r = r+s+(r+t) := by
        by_contra h
        exact (by omega : ¬ 2 ≤ (1:ℤ)) (h3.trans (b_le_one hr hh h))
      exact e (by
        apply neg_eq_of_add_eq_zero_left
        apply add_left_cancel (a := r)
        rw [add_zero]
        exact Eq.trans (by abel) h4.symm)
    rw [br_EE _ _ hs' ht', ite_eq_right hne, E_nonroot _ hh]

end OuterQuasiMinusculeRoots
end

namespace OuterQuasiMinusculeRoots

-- When the total is nonzero this integer multiplies the root vector at the
-- total. The first branch accounts for an opposite pair in the inner bracket.
private def jacCoeff (x y : ℤ) : ℤ :=
  if x = -2 then y else if x = -1 then 1 else 0

private lemma jacParity {x y z : ℤ} (hx : -2 ≤ x) (hy : -2 ≤ y) (hz : -2 ≤ z)
    (hs : x+y+z = -2) :
    (2 : ℤ) ∣ (jacCoeff x y - (jacCoeff y z + jacCoeff z x)) := by
  unfold jacCoeff
  split_ifs <;> omega

private lemma jacLower {r s : D} (hr : root r) (hs : root s) : -2 ≤ b r s := by
  have h := b_nonneg (r+s)
  unfold root at hr hs
  rw [b_add_self, hr, hs] at h
  omega

variable {k : Type} [Field k] {r s t d : D}

private lemma jacEntry (hr : root r) (hs : root s) (ht : root t) (he : r+(s+t) = d) :
    br (E r : M k) (br (E s) (E t)) =
      if d = 0 then H r else (jacCoeff (b s t) (b r s) : k) • E d := by
  rw [br_EE _ _ hs ht]
  by_cases h0 : d = 0
  · have he' : s+t = -r := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact he.trans h0
    have hne : t ≠ -s := by
      intro hh
      exact root_ne_zero hr (by simpa [hh] using he.trans h0)
    rw [ite_eq_left h0, ite_eq_right hne, he', br_EE _ _ hr ((root_neg_iff r).mpr hr),
      ite_eq_left rfl]
  rw [ite_eq_right h0, jacCoeff]
  by_cases hop : t = -s
  · have hd : d = r := by simpa [hop] using he.symm
    have hb : b s t = -2 := by rw [hop, b_neg_right, show b s s = 2 from hs]
    rw [ite_eq_left hop, br_EH _ _ hr, ite_eq_left hb, hd, b_symm s r]
  have hb : b s t ≠ -2 := by
    have hl := neg_one_le_b ht hs hop
    rw [b_symm t s] at hl
    omega
  rw [ite_eq_right hop, ite_eq_right hb]
  by_cases hst : root (s+t)
  · have hm : s+t ≠ -r := by
      intro hh
      exact h0 (by rw [← he, hh, add_neg_cancel])
    rw [br_EE _ _ hr hst, ite_eq_right hm, he,
      ite_eq_left ((root_add_iff hs ht).mp hst), Int.cast_one, one_smul]
  · rw [E_nonroot _ hst, map_zero, ite_eq_right (mt (root_add_iff hs ht).mpr hst),
      Int.cast_zero, zero_smul]

variable [CharP k 2]

private lemma jacNegH (r : D) : (H (-r) : M k) = H r := by
  refine Prod.ext ?_ rfl
  funext i
  simp [H, CharTwo.neg_eq]

private lemma jacSwap (hr : root r) (hs : root s) :
    br (E r : M k) (E s) = br (E s) (E r) := by
  rw [br_EE _ _ hr hs, br_EE _ _ hs hr, add_comm r s]
  by_cases he : s = -r
  · have he' : r = -s := by rw [he, neg_neg]
    rw [ite_eq_left he, ite_eq_left he', he, jacNegH]
  · have he' : r ≠ -s := by
      intro h
      exact he (by rw [h, neg_neg])
    rw [ite_eq_right he, ite_eq_right he']

private lemma jacMove (hr : root r) (hs : root s) (ht : root t) :
    br (br (E r : M k) (E s)) (E t) = br (E t) (br (E r) (E s)) := by
  rw [br_EE _ _ hr hs]
  split
  · rw [br_HE _ _ ht, br_EH _ _ ht]
  · by_cases hh : root (r+s)
    · exact jacSwap hh ht
    · rw [E_nonroot _ hh, map_zero, LinearMap.zero_apply, map_zero]

theorem jac_roots {k : Type} [Field k] [CharP k 2] (r s t : D)
    (hr : root r) (hs : root s) (ht : root t) :
    br (E r : M k) (br (E s) (E t)) =
      br (br (E r) (E s)) (E t) + br (E s) (br (E r) (E t)) := by
  let d := r+(s+t)
  have h1 : r+(s+t) = d := rfl
  have h2 : t+(r+s) = d := by unfold d; abel
  have h3 : s+(t+r) = d := by unfold d; abel
  rw [jacMove hr hs ht, jacSwap hr ht, jacEntry hr hs ht h1, jacEntry ht hr hs h2,
    jacEntry hs ht hr h3]
  by_cases hd : d = 0
  · have he : r = -(t+s) := by
      rw [eq_neg_iff_add_eq_zero, add_comm t s]
      exact h1.trans hd
    rw [ite_eq_left hd, ite_eq_left hd, ite_eq_left hd, he, jacNegH]
    refine Prod.ext ?_ (by simp [H])
    funext i
    simp [H]
  rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right hd]
  by_cases hh : root d
  · have hb : b s t + b r s + b t r = -2 := by
      unfold root at hr hs ht hh
      rw [← h1, b_add_self, b_add_right, b_add_self, hr, hs, ht, b_symm r t] at hh
      omega
    have hc : (jacCoeff (b s t) (b r s) : k) =
        (jacCoeff (b r s) (b t r) : k) + (jacCoeff (b t r) (b s t) : k) := by
      rw [← sub_eq_zero, ← Int.cast_add, ← Int.cast_sub, CharP.intCast_eq_zero_iff k 2]
      exact jacParity (jacLower hs ht) (jacLower hr hs) (jacLower ht hr) hb
    rw [hc, add_smul]
  · rw [E_nonroot _ hh, smul_zero, smul_zero, smul_zero, add_zero]

end OuterQuasiMinusculeRoots

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k]

private def jj (x y z : M k) : M k :=
  br x (br y z) + br y (br z x) + br z (br x y)

private lemma jj_rot (x y z : M k) : jj x y z = jj y z x := by
  unfold jj
  abel

private lemma jj_test (y z : M k) (hh : ∀ r : D, jj (H r) y z = 0)
    (he : ∀ r : D, root r → jj (E r) y z = 0) (x : M k) : jj x y z = 0 := by
  refine testM (fun w => jj w y z = 0) hh he ?_ ?_ x
  · intro v w hv hw
    calc
      _ = jj v y z + jj w y z := by simp only [jj, map_add, LinearMap.add_apply]; abel
      _ = 0 := by rw [hv, hw, zero_add]
  · intro c v hv
    calc
      _ = c • jj v y z := by simp only [jj, map_smul, LinearMap.smul_apply, smul_add]
      _ = 0 := by rw [hv, smul_zero]

variable [CharP k 2]

private lemma jj_HH (r s : D) (z : M k) : jj (H r) (H s) z = 0 := by
  rw [jj_rot, jj_rot]
  apply jj_test
  · intro t; simp only [jj, br_HH, map_zero, zero_add]
  · intro t ht
    simp only [jj, br_HH, map_zero, br_EH _ _ ht, br_HE _ _ ht, map_smul, smul_smul]
    rw [zero_add, mul_comm (b r t : k), double0]

private lemma jj_H (r : D) (y z : M k) : jj (H r) y z = 0 := by
  rw [jj_rot]
  apply jj_test
  · intro s; rw [jj_rot, jj_rot]; exact jj_HH _ _ _
  · intro s hs
    rw [jj_rot]
    apply jj_test
    · intro t; exact jj_HH _ _ _
    · intro t ht
      rw [jj_rot]
      unfold jj
      rw [br_EH _ _ ht, br_HE _ _ hs, map_smul, map_smul,
        br_comm (E t) (E s), add_assoc, ← add_smul, add_comm (b r t : k), ← Int.cast_add, ← b_add_right]
      rw [br_EE _ _ hs ht]
      by_cases h : t = -s
      · simp [h, b_zero_right, br_HH]
      · rw [ite_eq_right h]
        by_cases hst : root (s+t)
        · rw [br_HE _ _ hst, double0]
        · rw [E_nonroot _ hst, map_zero, smul_zero, zero_add]

lemma br_jac
    (hj : ∀ r s t : D, root r → root s → root t →
      br (E r : M k) (br (E s) (E t)) =
        br (br (E r) (E s)) (E t) + br (E s) (br (E r) (E t)))
    (x y z : M k) : br x (br y z) = br (br x y) z + br y (br x z) := by
  have hc : jj x y z = 0 := by
    refine jj_test y z (fun r => jj_H _ _ _) ?_ x
    intro r hr
    rw [jj_rot]
    refine jj_test _ _ (fun s => jj_H _ _ _) ?_ y
    intro s hs
    rw [jj_rot]
    refine jj_test _ _ (fun t => jj_H _ _ _) ?_ z
    intro t ht
    rw [jj_rot, jj, hj _ _ _ hr hs ht, br_comm (br (E r) (E s)) (E t),
      br_comm (E r) (E t), add_assoc, add_comm (br (E t) (br (E r) (E s))), double0]
  rw [jj, add_assoc, br_comm z x, br_comm z (br x y), add_comm (br y _)] at hc
  exact (eq_neg_of_add_eq_zero_left hc).trans (eq_self_neg _)

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k] [CharP k 2]

private def JE (r : D) (x y : M k) : Prop :=
  br (br (E r) x) (br (E r) y) = cf (-r) x • br (E r) y +
    cf (-r) y • br (E r) x + cf (-r) (br x y) • E r

private lemma JE.flip {r : D} {x y : M k} (h : JE r x y) : JE r y x := by
  unfold JE
  rw [br_comm (br _ y), add_comm (cf _ y • _), br_comm y x]
  exact h

private lemma JE.cartan (r s : D) (hr : root r) (y : M k) : JE r (H s) y := by
  unfold JE
  rw [cf_H, zero_smul, zero_add, br_EH _ _ hr, map_smul, LinearMap.smul_apply, br_sq _ hr,
    smul_zero, diag_br _ _ ((root_neg_iff _).mpr hr), b_neg_right, Int.cast_neg,
    smul_smul, neg_mul, neg_smul, mul_comm (cf (-r) y), add_neg_cancel]

private lemma JE.neg (r : D) (hr : root r) (t : D) (ht : root t) :
    JE r (E (-r)) (E t : M k) := by
  have hn := (root_neg_iff _).mpr hr
  unfold JE
  rw [br_EE _ _ hr hn, ite_eq_left rfl, cf_E _ _ hn, ite_eq_left rfl, one_smul]
  have h0 : cf (-r) (br (E (-r)) (E t : M k)) = 0 := by
    rw [cf_br_E _ _ hn hn, sub_self, cf_nonroot _ not_root_zero, pair_E]
    simp
  rw [h0, zero_smul, add_zero, cf_E _ _ hn]
  by_cases he : t = -r
  · rw [he, br_EE _ _ hr hn, ite_eq_left rfl, br_HH, ite_eq_left rfl, one_smul, double0]
  rw [ite_eq_right (Ne.symm he), zero_smul, add_zero, br_EE _ _ hr ht, ite_eq_right he]
  by_cases hs : root (r+t)
  · rw [br_HE _ _ hs, one_pair hr ht hs, Int.cast_one, one_smul]
  · rw [E_nonroot _ hs, map_zero]

private lemma JE.roots (r s t : D) (hr : root r) (hs : root s) (ht : root t) :
    JE r (E s) (E t : M k) := by
  by_cases hs' : s = -r
  · rw [hs']; exact JE.neg r hr t ht
  by_cases ht' : t = -r
  · rw [ht']; exact (JE.neg r hr s hs).flip
  have hn := (root_neg_iff _).mpr hr
  unfold JE
  rw [br_EE _ _ hr hs, br_EE _ _ hr ht, ite_eq_right hs', ite_eq_right ht',
    cf_E _ _ hn, cf_E _ _ hn, ite_eq_right (Ne.symm hs'), ite_eq_right (Ne.symm ht'),
    zero_smul, zero_smul, zero_add, zero_add, br_EE _ _ hs ht, cross_E r s t hr hs ht]
  by_cases he : t = -s
  · rw [ite_eq_left he]
    have hne : -r ≠ s + t := by rw [he, add_neg_cancel]; exact neg_ne_zero.mpr (root_ne_zero hr)
    rw [ite_eq_right hne, cf_H]
  · rw [ite_eq_right he, cf_E _ _ hn]

omit [CharP k 2] in
private lemma JE.test {r : D} {y : M k} (hh : ∀ s, JE r (H s) y)
    (he : ∀ s, root s → JE r (E s) y) (x : M k) : JE r x y := by
  refine testM (fun z => JE r z y) hh he ?_ ?_ x
  · intro a b ha hb
    unfold JE at *
    simp only [map_add, LinearMap.add_apply, add_smul, smul_add, ha, hb]
    abel
  · intro c a ha
    unfold JE at *
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ha, smul_add,
      smul_comm (cf (-r) y) c]

lemma br_extremal (r : D) (hr : root r) (x y : M k) :
    br (br (E r) x) (br (E r) y) = cf (-r) x • br (E r) y +
      cf (-r) y • br (E r) x + cf (-r) (br x y) • E r := by
  apply JE.test (fun s => JE.cartan r s hr y) _ x
  intro s hs
  exact (JE.test (fun t => JE.cartan r t hr (E s))
    (fun t ht => JE.roots _ _ _ hr ht hs) y).flip

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots

def u (k : Type) [Field k] : M k := ∑ i, E (-e i)

variable {k : Type} [Field k]

private lemma highest_ne (i : Fin 6) : root (-e i) := (root_neg_iff _).mpr (root_e i)

private lemma highest_e_inj : Function.Injective e := by
  intro i j h
  by_contra hn
  have hx := congrFun h i
  simp [e, hn] at hx

private lemma highest_fst (Y : M k) (i : Fin 6) :
    (br (u k) Y).1 i = -cf (e i) Y := by
  rw [u, map_sum, LinearMap.sum_apply, Prod.fst_sum, Finset.sum_apply]
  simp only [fst_br_E _ (highest_ne _), neg_neg, Pi.smul_apply, smul_eq_mul]
  simp [H, e]

private lemma highest_cf (Y : M k) (a : D) (ha : root a) :
    cf a (br (u k) Y) = ∑ i, (cf (a + e i) Y + if a = -e i then pair (-e i) Y else 0) := by
  rw [u, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [cf_br_E _ _ ha (highest_ne i), sub_neg_eq_add]

private lemma highest_pair (Y : M k) (h : Y.1 = 0) (a : D) : pair a Y = 0 := by
  simp [pair_apply, h]

private lemma highest_top (Y : M k) (h : ∃ a, cf a Y ≠ 0) :
    ∃ a, root a ∧ cf a Y ≠ 0 ∧ ∀ s, ht a < ht s → cf s Y = 0 := by
  classical
  let f := Finset.univ.filter (fun r : R => cf r.1 Y ≠ 0)
  have hf {r : R} : r ∈ f ↔ cf r.1 Y ≠ 0 := by simp [f]
  have hn : f.Nonempty := by
    obtain ⟨a, ha⟩ := h
    have hr : root a := by_contra fun hr => ha (cf_nonroot _ hr _)
    exact ⟨⟨a, hr⟩, hf.mpr ha⟩
  obtain ⟨r, hr, hmax⟩ := f.exists_max_image (fun t => ht t.1) hn
  refine ⟨r.1, r.2, hf.mp hr, ?_⟩
  intro s hs
  by_cases hsr : root s
  · by_contra hn
    exact (not_le_of_gt hs) (hmax ⟨s, hsr⟩ (hf.mpr hn))
  · exact cf_nonroot _ hsr _

private lemma highest_eigen (Y : M k) (hn : Y ≠ 0) (c : k)
    (he : br (u k) Y = c • Y) : c = 0 := by
  by_contra hc
  have hcart (h : ∀ i, cf (e i) Y = 0) : Y.1 = 0 := by
    funext i
    have hf := highest_fst Y i
    rw [he, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, h, neg_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left hc
  have hex : ∃ a, cf a Y ≠ 0 := by
    by_contra! h
    exact hn (M_ext (hcart (fun i => h (e i))) (fun r _ => by rw [h, map_zero]))
  obtain ⟨a, ha, hca, htop⟩ := highest_top Y hex
  have hz : cf a (br (u k) Y) = 0 := by
    rw [highest_cf _ a ha]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [htop _ (by rw [ht_add, ht_e]; omega), zero_add]
    split
    · next eq =>
      have hy := hcart (fun j => htop _ (by rw [eq, ht_neg, ht_e, ht_e]; decide))
      exact highest_pair _ hy _
    · rfl
  rw [he, map_smul, smul_eq_mul] at hz
  exact (mul_ne_zero hc hca) hz

variable [CharP k 2]

private lemma highest_cartan (Y : M k) (hz : br (u k) Y = 0) : Y.1 = 0 := by
  have hp (i : Fin 6) : pair (-e i) Y = 0 := by
    have h := highest_cf Y _ (highest_ne i)
    rw [hz, map_zero, Finset.sum_eq_single i] at h
    · rw [neg_add_cancel, cf_nonroot _ not_root_zero, zero_add, ite_eq_left rfl] at h
      exact h.symm
    · intro j _ hji
      have ht : ht (-e i + e j) = 0 := by rw [ht_add, ht_neg, ht_e, ht_e]; decide
      rw [cf_nonroot _ (ht_zero_nonroot ht), zero_add,
        ite_eq_right (mt neg_inj.mp (mt (@highest_e_inj i j) (Ne.symm hji)))]
    · simp
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  norm_num [pair_apply, Fin.sum_univ_six, C, e, CharTwo.neg_eq]
    at h0 h1 h2 h3 h4 h5
  simp only [CharTwo.two_eq_zero, zero_mul, add_zero, zero_add] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> simp_all

omit [CharP k 2] in
private lemma highest_br_zero (U V : M k)
    (hu : ∀ s : D, root s → 0 < ht s → cf s U = 0)
    (hv : ∀ s : D, root s → 0 < ht s → cf s V = 0) :
    (br U V).1 = 0 := by
  have htor (i : Fin 6) : (torAd i V).1 = 0 := rfl
  rw [br_apply]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Prod.fst_add, Prod.fst_sum, Prod.smul_fst, htor, smul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_eq_zero
  intro r _
  have hn : ht r.1 ≠ 0 := fun h => ht_zero_nonroot h r.2
  rcases lt_or_gt_of_ne hn with h | h
  · rw [rootAd_fst, hv _ ((root_neg_iff _).mpr r.2) (by rw [ht_neg]; omega),
      zero_smul, smul_zero]
  · have hh := hu _ r.2 h
    rw [cf_apply _ r.2] at hh
    rw [hh, zero_smul]

private lemma highest_lower (Y : M k) (hc : Y.1 = 0)
    (a : D) (ha : root a) (htop : ∀ s, ht a < ht s → cf s Y = 0)
    (s : D) (hs : root s) (hp : 0 < ht s) : cf s (br Y (E (-a))) = 0 := by
  rw [br_comm, cf_br_E _ _ hs ((root_neg_iff _).mpr ha), sub_neg_eq_add,
    htop _ (by rw [ht_add]; omega), highest_pair _ hc]
  simp

private lemma highest_unique (Y : M k) (hc : Y.1 = 0)
    (L : M k →ₗ[k] k) (hl : ∀ s : D, root s → L (E s) = cf (-s) Y)
    (hx : ∀ x y : M k, br (br Y x) (br Y y) =
      L x • br Y y + L y • br Y x + L (br x y) • Y)
    (a : D) (ha : root a) (hca : cf a Y ≠ 0) (htop : ∀ s, ht a < ht s → cf s Y = 0)
    (d : D) (hd : root d) (hcd : cf d Y ≠ 0) (hh : ht d = ht a) : d = a := by
  have htop' : ∀ s, ht d < ht s → cf s Y = 0 := by rw [hh]; exact htop
  have h := highest_br_zero _ _ (highest_lower Y hc a ha htop) (highest_lower Y hc d hd htop')
  rw [hx, Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, Prod.smul_fst,
    hc, smul_zero, add_zero, hl _ ((root_neg_iff _).mpr ha),
    hl _ ((root_neg_iff _).mpr hd), neg_neg, neg_neg] at h
  have hf (s : D) (hs : root s) : (br Y (E (-s))).1 = cf s Y • (H s : M k).1 := by
    rw [br_comm, fst_br_E _ ((root_neg_iff _).mpr hs), neg_neg, H_neg]
  rw [hf _ hd, hf _ ha, smul_smul, smul_smul, mul_comm (cf d Y), ← smul_add] at h
  have hk := (smul_eq_zero.mp h).resolve_left (mul_ne_zero hca hcd)
  by_contra hne
  have hopp : d ≠ -a := by
    intro he
    rw [he, ht_neg] at hh
    exact ht_zero_nonroot (by omega : ht a = 0) ha
  obtain ⟨i, hi⟩ := root_distinct_mod_two hd ha hne hopp
  apply hi
  apply (CharP.intCast_eq_zero_iff k 2 (d i - a i)).mp
  rw [Int.cast_sub, sub_eq_add_neg, CharTwo.neg_eq]
  exact congrFun hk i

/-- A nonzero extremal eigenvector of the principal lowering operator lies on the
lowest root line. At the highest occupied height, the Cartan part of the extremal
identity rules out a second nonzero coefficient. -/
theorem highest (Y : M k) (hn : Y ≠ 0) (c : k) (he : br (u k) Y = c • Y)
    (L : M k →ₗ[k] k) (hl : ∀ s : D, root s → L (E s) = cf (-s) Y)
    (hx : ∀ x y : M k, br (br Y x) (br Y y) =
      L x • br Y y + L y • br Y x + L (br x y) • Y) :
    c = 0 ∧ ∃ t : k, t ≠ 0 ∧ Y = t • E (-θ) := by
  have hzero := highest_eigen Y hn c he
  refine ⟨hzero, ?_⟩
  rw [hzero, zero_smul] at he
  have hc := highest_cartan Y he
  have hex : ∃ a, cf a Y ≠ 0 := by
    by_contra! h
    exact hn (M_ext hc (fun r _ => by rw [h, map_zero]))
  obtain ⟨a, ha, hca, htop⟩ := highest_top Y hex
  have huniq := highest_unique Y hc L hl hx a ha hca htop
  have hne (i : Fin 6) : a ≠ e i := by
    intro h
    have hf := highest_fst Y i
    rw [he, ← h, show (0 : M k).1 i = 0 from rfl, eq_comm, neg_eq_zero] at hf
    exact hca hf
  have hmin (i : Fin 6) : ¬root (a - e i) := by
    intro hs
    have h := highest_cf Y _ hs
    rw [he, map_zero] at h
    simp only [highest_pair _ hc, ite_self, add_zero] at h
    rw [Finset.sum_eq_single i] at h
    · rw [sub_add_cancel] at h
      exact hca h.symm
    · intro j _ hne'
      by_contra hnc
      have hr : root (a - e i + e j) := by_contra fun hr => hnc (cf_nonroot _ hr _)
      have heq := huniq _ hr hnc (by rw [ht_add, ht_sub, ht_e, ht_e]; omega)
      have hee : e j = e i := add_left_cancel (heq.trans (sub_add_cancel a (e i)).symm)
      exact hne' (highest_e_inj hee)
    · simp
  have hlo := root_minimal ha hmin hne
  refine ⟨cf a Y, hca, ?_⟩
  rw [← hlo]
  refine M_ext ?_ ?_
  · rw [hc, Prod.smul_fst, show (E a : M k).1 = 0 from rfl, smul_zero]
  · intro s hs
    rw [map_smul, cf_E _ _ hs, smul_eq_mul]
    by_cases hsa : s = a
    · rw [hsa, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hsa, mul_zero]
      by_contra hns
      have ht1 : ht s ≤ ht a := le_of_not_gt (fun h => hns (htop _ h))
      have ht2 := ht_le ((root_neg_iff _).mpr hs)
      rw [ht_neg] at ht2
      have ht3 : ht a = -11 := by rw [hlo, ht_neg, ht_theta]
      exact hsa (huniq _ hs hns (by omega))


end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots

section

variable {k V : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

private theorem orbit_twice (k : Type) [Field k] [CharP k 2]
    {V : Type} [AddCommGroup V] [Module k V] (x : V) : x + x = 0 := by
  have h : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  rw [← two_smul k x, h, zero_smul]

private theorem orbit_step_inv (D : V →ₗ[k] V) (R : V) (L : V →ₗ[k] k)
    (sq : ∀ x, D (D x) = 0) (dR : D R = 0) (zero : ∀ x, L (D x) = 0)
    (lR : L R = 0) (z : k) (x : V) (t : V →ₗ[k] V)
    (ht : ∀ v, t v = v + z • D v + (z^2 * L v) • R) :
    t (t x) = x := by
  simp only [ht]
  simp only [map_add, map_smul, sq, dR, zero, lR, smul_zero, add_zero]
  rw [show x + z • D x + (z ^ 2 * L x) • R + z • D x + (z ^ 2 * L x) • R =
    x + ((z • D x + (z ^ 2 * L x) • R) + (z • D x + (z ^ 2 * L x) • R)) by abel,
    orbit_twice k, add_zero]

private theorem orbit_step_br (b : V →ₗ[k] V →ₗ[k] V) (R : V) (L : V →ₗ[k] k)
    (comm : ∀ x y : V, b x y = b y x)
    (jac : ∀ x y z : V, b x (b y z) = b (b x y) z + b y (b x z))
    (extre : ∀ x y, b (b R x) (b R y) =
      L x • b R y + L y • b R x + L (b x y) • R)
    (sq : ∀ x, b R (b R x) = 0) (dR : b R R = 0) (z : k) (x y : V) (t : V →ₗ[k] V)
    (ht : ∀ v, t v = v + z • b R v + (z^2 * L v) • R) :
    b (t x) (t y) = t (b x y) := by
  simp only [ht]
  have hq : L x • b R y + L y • b R x + b (b R x) (b R y) = L (b x y) • R := by
    rw [extre, ← add_assoc, orbit_twice k, zero_add]
  calc
    _ = b x y + z • (b (b R x) y + b x (b R y)) +
        z^2 • (L x • b R y + L y • b R x + b (b R x) (b R y)) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        comm (b R x) R, comm x R, sq, dR, smul_zero, add_zero]
      module
    _ = _ := by rw [← jac, hq, mul_smul]

end

variable {k : Type} [Field k]

def orbit : List (D × k) → M k →ₗ[k] M k
  | [] => LinearMap.id
  | g :: w => (orbit w).comp (T g.1 g.2)

lemma orbit_nil (x : M k) : orbit [] x = x := rfl

lemma orbit_cons (g : D × k) (w : List (D × k)) (x : M k) :
    orbit (g :: w) x = orbit w (T g.1 g.2 x) := rfl

lemma orbit_append (w v : List (D × k)) (x : M k) :
    orbit (w ++ v) x = orbit v (orbit w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => rw [List.cons_append, orbit_cons, orbit_cons, ih]

private lemma orbit_reverse_cons (g : D × k) (w : List (D × k)) (x : M k) :
    orbit (g :: w).reverse x = T g.1 g.2 (orbit w.reverse x) := by
  rw [List.reverse_cons, orbit_append]
  rfl

private lemma orbit_diag (r : D) (hr : root r) :
    br (E r) (E r : M k) = 0 ∧ cf (-r) (E r : M k) = 0 := by
  have hn : r ≠ -r := by
    intro h
    have h' := congrArg (fun s => b s r) h
    change b r r = b (-r) r at h'
    rw [b_neg_left] at h'
    unfold root at hr
    omega
  have hd : ¬ root (r + r) := by
    unfold root at *
    rw [b_add_left, b_add_right, hr]
    decide
  rw [br_EE r r hr hr, ite_eq_right hn, E_nonroot _ hd,
    cf_E _ _ ((root_neg_iff r).mpr hr), ite_eq_right (Ne.symm hn)]
  exact ⟨rfl, rfl⟩

section

variable [CharP k 2]
  (comm : ∀ x y : M k, br x y = br y x)
  (jac : ∀ x y z : M k, br x (br y z) = br (br x y) z + br y (br x z))
  (extremal : ∀ r : D, root r → ∀ x y : M k, br (br (E r) x) (br (E r) y) =
    cf (-r) x • br (E r) y + cf (-r) y • br (E r) x + cf (-r) (br x y) • E r)
  (sq : ∀ r : D, root r → ∀ x : M k, br (E r) (br (E r) x) = 0)
  (kill : ∀ r : D, root r → ∀ x : M k, cf (-r) (br (E r) x) = 0)

include sq kill in
lemma orbit_inv (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (x : M k) :
    orbit w.reverse (orbit w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hr, hw⟩ := List.forall_mem_cons.mp hw
    have h := orbit_diag (k := k) g.1 hr
    rw [orbit_reverse_cons, orbit_cons, ih hw]
    exact orbit_step_inv (k := k) (V := M k) (br (E g.1)) (E g.1) (cf (-g.1))
      (sq _ hr) h.1 (kill _ hr) h.2 g.2 x (T g.1 g.2) (T_apply _ _)

include comm jac extremal sq in
lemma orbit_br (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (x y : M k) :
    br (orbit w x) (orbit w y) = orbit w (br x y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hr, hw⟩ := List.forall_mem_cons.mp hw
    rw [orbit_cons, orbit_cons, orbit_cons, ih hw]
    apply congrArg (orbit w)
    exact orbit_step_br (k := k) (V := M k) br (E g.1) (cf (-g.1)) comm jac (extremal _ hr)
      (sq _ hr) (orbit_diag g.1 hr).1 g.2 x y (T g.1 g.2) (T_apply _ _)

include comm jac extremal sq kill in
lemma orbit_extremal (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (a : D)
    (ha : root a) (x y : M k) :
    let Y := orbit w (E a)
    let L := fun t => cf (-a) (orbit w.reverse t)
    br (br Y x) (br Y y) = L x • br Y y + L y • br Y x + L (br x y) • Y := by
  have hinv := orbit_inv sq kill w hw
  have hbr := orbit_br comm jac extremal sq w hw
  have hs : Function.Surjective (orbit w) := by
    intro t
    refine ⟨orbit w.reverse t, ?_⟩
    have h := orbit_inv sq kill w.reverse (by simpa using hw) t
    simpa only [List.reverse_reverse] using h
  obtain ⟨u, rfl⟩ := hs x
  obtain ⟨v, rfl⟩ := hs y
  dsimp only
  simp only [hbr, hinv, extremal a ha, map_add, map_smul]

end

/-- The invariant pairing on dual root and Cartan vectors, propagated through a word. -/
lemma orbit_cf_pair (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (a : D) (ha : root a) :
    (∀ s : D, cf a (orbit w (E (-s))) = cf s (orbit w.reverse (E (-a)))) ∧
    (∀ s : D, cf a (orbit w (H s)) = pair s (orbit w.reverse (E (-a)))) := by
  induction w with
  | nil =>
    constructor
    · intro s
      by_cases hs : root s
      · rw [orbit_nil, List.reverse_nil, orbit_nil, cf_E _ _ ha, cf_E _ _ hs]
        by_cases h : a = -s
        · simp [h]
        · rw [ite_eq_right h, ite_eq_right (show s ≠ -a from fun e => h (by rw [e, neg_neg]))]
      · rw [E_nonroot _ (mt (root_neg_iff s).mp hs), map_zero, map_zero, cf_nonroot _ hs]
    · intro s
      rw [orbit_nil, List.reverse_nil, orbit_nil, cf_H, pair_E]
  | cons g w ih =>
    obtain ⟨hr, hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨he, hh⟩ := ih hw
    have hei := he (-g.1)
    rw [neg_neg] at hei
    constructor
    · intro s
      by_cases hs : root s
      · have ht : cf a (orbit w (br (E g.1) (E (-s)))) =
            cf s (br (E g.1) (orbit w.reverse (E (-a)))) := by
          rw [br_EE _ _ hr ((root_neg_iff s).mpr hs), cf_br_E _ _ hs hr]
          by_cases eq : s = g.1
          · rw [eq, ite_eq_left rfl, hh, sub_self, cf_nonroot _ not_root_zero, zero_add, ite_eq_left rfl]
          · rw [ite_eq_right (mt neg_inj.mp eq), ite_eq_right eq, add_zero,
              show g.1 + -s = -(s - g.1) by abel, he]
        rw [orbit_cons, orbit_reverse_cons, T_apply, T_apply]
        simp only [map_add, map_smul, smul_eq_mul, he, ht, hei,
          cf_E _ _ ((root_neg_iff g.1).mpr hr), cf_E _ _ hs, neg_inj]
        by_cases eq : s = g.1
        · simp [eq]
        · simp [eq, Ne.symm eq]
      · rw [E_nonroot _ (mt (root_neg_iff s).mp hs), map_zero, map_zero, cf_nonroot _ hs]
    · intro s
      rw [orbit_cons, orbit_reverse_cons, T_apply, T_apply, br_EH _ _ hr]
      simp only [map_add, map_smul, smul_eq_mul, hh, hei, cf_H, pair_E,
        pair_br_E _ _ hr, b_symm s g.1, mul_zero, zero_mul, add_zero]

lemma orbit_cf (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (a b : D)
    (ha : root a) (_hb : root b) :
    cf a (orbit w (E (-b))) = cf b (orbit w.reverse (E (-a))) :=
  (orbit_cf_pair w hw a ha).1 b

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k] [CharP k 2]

def positiveOff (x : M k) : Prop := ∀ r : D, root r → 0 < r 1 → cf r x = 0

lemma root_nTheta : root (-θ) := (root_neg_iff θ).mpr root_theta

omit [CharP k 2] in
lemma nTheta_ne : (E (-θ) : M k) ≠ 0 := by
  intro he
  have hh := cf_E (-θ) (-θ) root_nTheta (k := k)
  rw [he, map_zero, ite_eq_left rfl] at hh
  exact zero_ne_one hh

lemma theta_pair (x : M k) : pair (-θ) x = x.1 1 := by
  have h (i : Fin 6) : C (-θ) i = if i = 1 then -1 else 0 := by
    fin_cases i <;> decide
  simp [pair_apply, h, ite_mul, CharTwo.neg_eq]

lemma to_eigen (x : M k) (hx : positiveOff x) :
    br (E (-θ)) x = x.1 1 • E (-θ) := by
  apply M_ext
  · rw [fst_br_E _ root_nTheta, neg_neg, hx θ root_theta (by decide), zero_smul]
    simp [E]
  · intro t ht
    have h0 : cf (t- -θ) x = 0 := by
      rw [sub_neg_eq_add]
      by_cases h : root (t+θ)
      · have hb := (root_add_iff ht root_theta).mp h
        rw [b_theta] at hb
        exact hx _ h (by rw [Pi.add_apply, hb]; decide)
      · exact cf_nonroot _ h _
    rw [cf_br_E _ _ ht root_nTheta, h0, zero_add, theta_pair, map_smul, cf_E _ _ ht]
    split <;> simp

lemma from_eigen (x : M k) (hx : br (E (-θ)) x = 0) : positiveOff x ∧ x.1 1 = 0 := by
  have hp : positiveOff x := by
    intro r hr h1
    by_cases he : r = θ
    · subst r
      have hh := fst_br_E (-θ) root_nTheta x
      rw [hx, neg_neg] at hh
      have he' := congrFun hh 3
      change 0 = cf θ x * ((-θ) 3 : k) at he'
      rw [show (-θ) 3 = -1 from rfl] at he'
      simpa using he'.symm
    · have h2 := b_le_one hr root_theta he
      rw [b_theta] at h2
      have ht := (root_sub_iff hr root_theta).mpr (by rw [b_theta]; omega)
      have hn : r-θ ≠ -θ := fun h => root_ne_zero hr (by
        rw [sub_eq_iff_eq_add, neg_add_cancel] at h
        exact h)
      have e := cf_br_E _ _ ht root_nTheta x
      rw [hx, map_zero, ite_eq_right hn, add_zero, sub_neg_eq_add, sub_add_cancel] at e
      exact e.symm
  refine ⟨hp, ?_⟩
  rw [to_eigen x hp] at hx
  exact (smul_eq_zero.mp hx).resolve_right nTheta_ne

lemma br_u_theta : br (u k) (E (-θ)) = 0 := by
  have hp : positiveOff (u k) := by
    intro r hr h
    unfold u
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [cf_E _ _ hr, ite_eq_right (show r ≠ -e i from by
        intro eq
        rw [eq, Pi.neg_apply, e] at h
        split at h <;> omega)]
  rw [br_comm, to_eigen _ hp]
  simp [u, E, Prod.fst_sum]

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k] [CharP k 2]

/-- The parabolic condition already detects the line in characteristic two. -/
theorem flag (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (a j : k) :
    (positiveOff (orbit w (u k)) ∧
      j * cf θ (orbit w (E δ)) + a * (orbit w (u k)).1 1 = 0) ↔
    ∃ t : k, t ≠ 0 ∧ orbit w (E (-θ)) = t • E (-θ) := by
  let Y : M k := orbit w.reverse (E (-θ))
  have hrev : ∀ g ∈ w.reverse, root g.1 := by simpa using hw
  have hy : orbit w Y = E (-θ) := by
    simpa only [List.reverse_reverse] using orbit_inv br_sq br_kill w.reverse hrev (E (-θ))
  have hinv := orbit_inv br_sq br_kill w hw
  have hbr := orbit_br br_comm (br_jac jac_roots) br_extremal br_sq w hw
  have hcf (s : D) : cf θ (orbit w (E s)) = cf (-s) Y := by
    simpa only [neg_neg] using (orbit_cf_pair w hw θ root_theta).1 (-s)
  constructor
  · rintro ⟨hp, _⟩
    have hn : Y ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hy
      exact nTheta_ne hy.symm
    let L := (cf θ).comp (orbit w)
    let c := (orbit w (u k)).1 1
    have he : br (u k) Y = c • Y := by
      have h := hbr (u k) Y
      rw [hy, br_comm, to_eigen _ hp] at h
      exact (hinv _).symm.trans ((congrArg (orbit w.reverse) h.symm).trans (map_smul _ _ _))
    have hx (x y : M k) : br (br Y x) (br Y y) =
        L x • br Y y + L y • br Y x + L (br x y) • Y := by
      simpa only [neg_neg, List.reverse_reverse, L, Y, LinearMap.comp_apply] using
        orbit_extremal br_comm (br_jac jac_roots) br_extremal br_sq br_kill
          w.reverse hrev (-θ) root_nTheta x y
    obtain ⟨_, t, ht, hY⟩ := highest Y hn c he L (fun s _ => hcf s) hx
    rw [hY, map_smul] at hy
    exact ⟨t⁻¹, inv_ne_zero ht, (inv_smul_smul₀ ht _).symm.trans (congrArg (t⁻¹ • ·) hy)⟩
  · rintro ⟨t, ht, he⟩
    have h := hbr (u k) (E (-θ))
    rw [he, map_smul, br_u_theta, map_zero, br_comm] at h
    obtain ⟨hp, hc⟩ := from_eigen _ ((smul_eq_zero.mp h).resolve_left ht)
    have hY : Y = t⁻¹ • E (-θ) := by
      have hh := hinv (E (-θ))
      rw [he, map_smul] at hh
      exact (inv_smul_smul₀ ht _).symm.trans (congrArg (t⁻¹ • ·) hh)
    refine ⟨hp, ?_⟩
    have hne : -δ ≠ -θ := by decide
    rw [hc, hcf, hY, map_smul, cf_E _ _ ((root_neg_iff _).mpr root_delta),
      ite_eq_right hne, smul_zero, mul_zero, mul_zero, add_zero]

end OuterQuasiMinusculeRoots
end

noncomputable section
namespace OuterQuasiMinusculeRoots
variable {k : Type} [Field k]

abbrev Raw (k : Type) := (Fin 6 → k) × (D → k)

def rawE (r : D) : Raw k := (0, fun s => if s = r then 1 else 0)

def rawAct (f : Raw k) (g : D × k) : Raw k :=
  let r := g.1
  let z := g.2
  (fun i => f.1 i + (r i : k) * z * f.2 (-r),
   fun s => if root s then f.2 s +
    (if root (s-r) then z * f.2 (s-r) else 0) +
    (if s = r then z * (∑ i, (C r i : k) * f.1 i) + z ^ 2 * f.2 (-r) else 0)
    else 0)

def emb : M k →ₗ[k] Raw k := LinearMap.prod (LinearMap.fst k _ _) (LinearMap.pi cf)

lemma emb_inj : Function.Injective (emb (k := k)) := by
  intro x y e
  have he := congrArg Prod.fst e
  have he' := congrArg Prod.snd e
  exact M_ext he (fun r _ => congrFun he' r)

lemma emb_E (r : D) (hr : root r) : emb (E r : M k) = rawE r := by
  refine Prod.ext rfl ?_
  funext s
  change cf s (E r : M k) = if s = r then 1 else 0
  by_cases hs : root s
  · exact cf_E _ _ hs
  · rw [cf_nonroot _ hs, ite_eq_right (show s ≠ r from fun h => hs (h.symm ▸ hr))]

lemma emb_u : emb (u k) = ∑ i, rawE (-e i) := by
  rw [u, map_sum]
  exact Finset.sum_congr rfl fun i _ => emb_E _ ((root_neg_iff _).mpr (root_e i))

lemma emb_T (r : D) (z : k) (hr : root r) (x : M k) :
    emb (T r z x) = rawAct (emb x) (r,z) := by
  apply Prod.ext
  · funext i
    change (T r z x).1 i = x.1 i + (r i : k) * z * cf (-r) x
    rw [T_apply]
    simp only [Prod.fst_add, Prod.smul_fst, fst_br_E _ hr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [H, E, Pi.zero_apply]
    ring
  · funext s
    change cf s (T r z x) = if root s then cf s x +
      (if root (s-r) then z * cf (s-r) x else 0) +
      (if s = r then z * (∑ i, (C r i : k) * x.1 i) + z^2 * cf (-r) x else 0) else 0
    by_cases hs : root s
    · rw [ite_eq_left hs, T_apply, map_add, map_add, map_smul, map_smul, cf_br_E _ _ hs hr,
        cf_E _ _ hs, pair_apply]
      have hn : (if root (s-r) then z * cf (s-r) x else 0) = z * cf (s-r) x := by
        split
        · rfl
        · next h => rw [cf_nonroot _ h, mul_zero]
      rw [hn, smul_eq_mul, smul_eq_mul]
      split <;> ring
    · rw [ite_eq_right hs, cf_nonroot _ hs]

lemma emb_w (w : List (D × k)) (hw : ∀ g ∈ w, root g.1) (x : M k) :
    w.foldl rawAct (emb x) = emb (orbit w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hr, hw⟩ := List.forall_mem_cons.mp hw
    rw [List.foldl_cons, ← emb_T _ _ hr x, orbit_cons, ih hw]

theorem flag_raw [CharP k 2] (act : Raw k → (D × k) → Raw k) (hact : act = rawAct)
    (w : List (D × k)) (a j : k) (_hj : j ≠ 0) (hw : ∀ g ∈ w, root g.1) :
    let f := w.foldl act (∑ i, rawE (-e i))
    let h := w.foldl act (rawE δ)
    (((∀ r, root r → 0 < r 1 → f.2 r = 0) ∧ j * h.2 θ + a * f.1 1 = 0) ↔
      (∃ t : k, t ≠ 0 ∧ w.foldl act (rawE (-θ)) = t • rawE (-θ))) := by
  subst act
  dsimp only
  rw [← emb_u, ← emb_E δ root_delta, ← emb_E (-θ) root_nTheta, emb_w _ hw, emb_w _ hw,
    emb_w _ hw]
  simp only [← map_smul, emb_inj.eq_iff]
  exact flag w hw a j

end OuterQuasiMinusculeRoots
end

namespace OuterQuasiMinusculeRoots

theorem cube_unit {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (u : PowerSeries k) (hu : IsUnit u) :
    ∃ v : PowerSeries k, IsUnit v ∧ v ^ 3 = u := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  let f : Polynomial (PowerSeries k) := Polynomial.X ^ 3 - Polynomial.C u
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C u (by decide)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff u)
    (show 0 < 3 by decide)
  have hau : IsUnit a := (isUnit_pow_iff (by decide : (3:ℕ) ≠ 0)).mp
    (ha.symm ▸ hu.map PowerSeries.constantCoeff)
  have h₀ : f.eval (PowerSeries.C a) ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, ha]
  -- The reduction of the derivative is a², a unit in characteristic two.
  have hd : IsUnit (f.derivative.eval (PowerSeries.C a)) := by
    have h2 : PowerSeries.constantCoeff (2 : PowerSeries k) = 0 := by
      rw [← one_add_one_eq_two, map_add, map_one, CharTwo.add_self_eq_zero]
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [f, Polynomial.derivative_X_pow, h2] using hau.pow 2
  obtain ⟨v, hv, _⟩ := HenselianRing.is_henselian f hm (PowerSeries.C a) h₀
    (hd.map (Ideal.Quotient.mk I))
  have he : v ^ 3 = u := by
    simpa [Polynomial.IsRoot.def, f, sub_eq_zero] using hv
  refine ⟨v, (isUnit_pow_iff (by decide : (3:ℕ) ≠ 0)).mp ?_, he⟩
  rwa [he]

end OuterQuasiMinusculeRoots

noncomputable section
namespace OuterQuasiMinusculePrincipal

open Module

variable {k X H : Type} [Field k] [AddCommGroup H] [Module k H]

private theorem avoid [Infinite X] [FiniteDimensional k H] (v : X → H)
    (hv : ∀ ℓ : Dual k H, ℓ ≠ 0 → Set.Finite {x | ℓ (v x) = 0})
    (B : Finset X) (n : ℕ) :
    ∃ x : Fin n → X, Function.Injective x ∧ (∀ i, x i ∉ B) ∧
      ∀ S : Submodule k H, (∀ i, v (x i) ∈ S) →
        min n (finrank k H) ≤ finrank k S := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · exact Function.injective_of_subsingleton _
    · exact fun i => Fin.elim0 i
    · simp
  | succ n ih =>
    obtain ⟨x,hx,hb,hd⟩ := ih
    let S := Submodule.span k (Set.range (v ∘ x))
    have hS : ∀ i, v (x i) ∈ S := fun i => Submodule.subset_span ⟨i,rfl⟩
    have hdim := hd S hS
    have hbad : Set.Finite {a | S ≠ ⊤ ∧ v a ∈ S} := by
      by_cases ht : S = ⊤
      · simp [ht]
      obtain ⟨ℓ,hℓ,hker⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ht)
      exact (hv ℓ hℓ).subset (fun _ ha => LinearMap.mem_ker.mp (hker ha.2))
    obtain ⟨a,ha⟩ := ((B.finite_toSet.union (Set.finite_range x)).union hbad).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or] at ha
    refine ⟨Fin.cons a x, Fin.cons_injective_iff.mpr ⟨ha.1.2,hx⟩, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha.1.1
      | succ i => simpa using hb i
    · intro T hT
      have hst : S ≤ T := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i,rfl⟩
        simpa using hT i.succ
      by_cases ht : S = ⊤
      · have ht' : T = ⊤ := top_unique (ht ▸ hst)
        rw [ht',finrank_top]
        exact min_le_right _ _
      have hlt : S < T := lt_of_le_not_ge hst fun h =>
        ha.2 ⟨ht,h (show v a ∈ T from hT 0)⟩
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega

private theorem selectRank [Infinite X] [FiniteDimensional k H] (v : X → H)
    (hv : ∀ ℓ : Dual k H, ℓ ≠ 0 → Set.Finite {x | ℓ (v x) = 0})
    (n : ℕ) (F : (Fin n → X) → (Fin n → k) →ₗ[k] H)
    (hf : ∀ x i, v (x i) ∈ LinearMap.range (F x))
    (B : Finset X) :
    ∃ x : Fin n → X, Function.Injective x ∧ (∀ i, x i ∉ B) ∧
      finrank k (LinearMap.range (F x)) = min n (finrank k H) := by
  obtain ⟨x,hx,hb,hD⟩ := avoid v hv B n
  refine ⟨x,hx,hb,le_antisymm (le_min ?_ (F x).range.finrank_le) (hD _ (hf x))⟩
  simpa using (F x).finrank_range_le

private theorem finiteFromDual {Z : Type} [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (dual : Z ≃ₗ[k] Dual k H) : FiniteDimensional k H := by
  let _ : FiniteDimensional k (Dual k H) := dual.finiteDimensional
  exact Module.Finite.of_injective (Dual.eval k H) (Free.chooseBasis k H).eval_injective

private abbrev Parts (X k : Type) [Field k] := X →₀ (ℕ →₀ k)

private def point (s : X → k) (x : X) : Parts X k := Finsupp.single x (Finsupp.single 0 (s x))

private def rows (s : X → k) {n : ℕ} (x : Fin n → X) :
    (Fin n → k) →ₗ[k] Parts X k :=
  ∑ i, (LinearMap.proj i : (Fin n → k) →ₗ[k] k).smulRight (point s (x i))

private theorem rowSum (s : X → k) {n : ℕ} (x : Fin n → X) (a : Fin n → k) :
    rows s x a = ∑ i, a i • point s (x i) := by
  simp [rows, LinearMap.sum_apply]

private theorem rowSingle (s : X → k) {n : ℕ} (x : Fin n → X) (i : Fin n) :
    rows s x (Pi.single i 1) = point s (x i) := by
  classical
  rw [rowSum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem rowCoeff (s : X → k) (hs : ∀ x, s x ≠ 0)
    {n : ℕ} (x : Fin n → X) (hx : Function.Injective x) (a : Fin n → k) (i : Fin n) :
    rows s x a (x i) 0 / s (x i) = a i := by
  classical
  let e : Parts X k →ₗ[k] k :=
    (Finsupp.lapply 0).comp (Finsupp.lapply (x i))
  change e (rows s x a) / s (x i) = a i
  rw [rowSum, map_sum, Finset.sum_eq_single i]
  · simp [e, point, hs]
  · intro j _ hj
    simp [e, point, hx.eq_iff, hj]
  · simp

private theorem dualPoint {Z : Type} [AddCommGroup Z] [Module k Z]
    (π : Parts X k →ₗ[k] H) (jet : Z →ₗ[k] (X → PowerSeries k)) (dual : Z ≃ₗ[k] Dual k H)
    (h : ∀ z (p : Parts X k), dual z (π p) = p.sum (fun x a =>
      a.sum (fun j b => b * PowerSeries.coeff j (jet z x))))
    (s : X → k) (z : Z) (x : X) :
    dual z (π (point s x)) = s x * PowerSeries.coeff 0 (jet z x) := by
  rw [h]
  unfold point
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

private theorem getRank [Infinite X] {Z Y : Type} [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (π : Parts X k →ₗ[k] H) (jet : Z →ₗ[k] (X → PowerSeries k)) (dual : Z ≃ₗ[k] Dual k H)
    (h : ∀ z (p : Parts X k), dual z (π p) = p.sum (fun x a =>
      a.sum (fun j b => b * PowerSeries.coeff j (jet z x))))
    (s : X → k) (hs : ∀ x, s x ≠ 0)
    (hz : ∀ z, z ≠ 0 → Set.Finite {x | PowerSeries.coeff 0 (jet z x) = 0})
    (δ : H →ₗ[k] Y) (hd : Function.Surjective δ) (n : ℕ) (B : Finset X) :
    ∃ x : Fin n → X, Function.Injective x ∧ (∀ i, x i ∉ B) ∧
      finrank k (LinearMap.range (δ.comp (π.comp (rows s x)))) = min n (finrank k Y) := by
  let v := fun x => δ (π (point s x))
  have hv : ∀ ℓ : Dual k Y, ℓ ≠ 0 → Set.Finite {x | ℓ (v x) = 0} := by
    intro ℓ hℓ
    obtain ⟨z,hz'⟩ := dual.surjective (ℓ.comp δ)
    have hne : z ≠ 0 := by
      rintro rfl
      apply hℓ
      ext y
      obtain ⟨w,rfl⟩ := hd y
      change (ℓ.comp δ) w = 0
      rw [← hz', map_zero, LinearMap.zero_apply]
    refine (hz z hne).subset ?_
    intro x hx
    change (ℓ.comp δ) (π (point s x)) = 0 at hx
    rw [← hz', dualPoint π jet dual h] at hx
    exact (mul_eq_zero.mp hx).resolve_left (hs x)
  refine selectRank v hv n (fun x => δ.comp (π.comp (rows s x))) ?_ B
  intro x i
  exact ⟨Pi.single i 1, by simp [rowSingle, v]⟩

private theorem corrRange {U : Type} [AddCommGroup U] [Module k U] [IsAlgClosed k]
    (q : U → H) (ha : ∀ u v, q (u + v) = q u + q v)
    (hs : ∀ (t : k) u, q (t • u) = t^2 • q u) :
    Set.range q = (Submodule.span k (Set.range q) : Set H) := by
  apply Set.Subset.antisymm Submodule.subset_span
  intro x hx
  change x ∈ Submodule.span k (Set.range q) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simpa using hs 0 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,ha u v⟩
  | smul c x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    exact ⟨t • u,hs t u⟩

set_option maxHeartbeats 900000 in
theorem outerPP {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] : (by
  classical
  exact
    ∀ (X G V W U : Type) [Infinite X] [AddCommGroup U] [Module k U] [AddCommGroup G] [Module k G]
        [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        [AddCommGroup W] [Module k W] [FiniteDimensional k W],
        let P := X →₀ (ℕ →₀ k)
        ∀ (pp : G →ₗ[k] P) (s : X → k), (∀ x, s x ≠ 0) →
          ∀ (H : Type) [AddCommGroup H] [Module k H] (π : P →ₗ[k] H),
          Function.Surjective π → LinearMap.ker π = LinearMap.range pp →
          ∀ (jet : (V × W) →ₗ[k] (X → PowerSeries k))
            (dual : (V × W) ≃ₗ[k] Module.Dual k H),
            (∀ z (p : P), dual z (π p) = p.sum (fun x a =>
              a.sum (fun j b => b * PowerSeries.coeff j (jet z x)))) →
            (∀ z, z ≠ 0 → Set.Finite {x | PowerSeries.coeff 0 (jet z x) = 0}) →
            ∀ q : U → P, (∀ u v, q (u+v) = q u + q v) →
              (∀ (a : k) u, q (a • u) = a ^ 2 • q u) →
              let corr := fun u => π (q u)
              let den := Submodule.span k (Set.range corr)
              (Set.range corr = (den : Set H)) ∧
              (∀ z : V × W,
                ((∀ u, dual z (corr u) = 0) ↔
                  ∃ l : Module.Dual k (H ⧸ den), ∀ h, l (den.mkQ h) = dual z h)) ∧
              (∀ n : ℕ,
              let A := Fin n → k
              let v : X → P := fun x => Finsupp.single x (Finsupp.single 0 (s x))
              let raw := fun x : Fin n → X =>
                ∑ i, (LinearMap.proj i : A →ₗ[k] k).smulRight (v (x i))
              let f := fun x => den.mkQ.comp (π.comp (raw x))
              let shift := fun (x : Fin n → X) (u : U) (g : G) (w : Fin n → Option k) (i : Fin n) =>
                (w i).map (fun z => z + (pp g + q u) (x i) 0 / s (x i))
              (∀ (x : Fin n → X) (a b : A), Function.Injective x →
                (f x a = f x b ↔ (∃ (u : U) (g : G), pp g + q u = raw x (b-a) ∧
                  ∀ w : Fin n → Option k, ∀ i,
                    shift x u g w i = (w i).map (fun z => z + (b-a) i)))) ∧
              (∀ B : Finset X, ∃ x : Fin n → X, Function.Injective x ∧
                (∀ i, x i ∉ B) ∧ Module.finrank k ↥(LinearMap.range (f x)) =
                  min n (Module.finrank k (H ⧸ den))))) := by
  classical
  intro X G V W U _ _ _ _ _ _ _ _ _ _ _ P pp s hs H _ _ π _ hk jet dual h hz q hq hq' corr den
  let _ : FiniteDimensional k H := finiteFromDual dual
  have hden : Set.range corr = (den : Set H) := by
    apply corrRange corr
    · intro u v
      simp [corr, hq]
    · intro c u
      simp [corr, hq']
  have hmem (u : U) : corr u ∈ den := Submodule.subset_span ⟨u,rfl⟩
  refine ⟨hden, ?_, ?_⟩
  · intro z
    constructor
    · intro hzero
      have hle : den ≤ LinearMap.ker (dual z) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨u,rfl⟩
        exact LinearMap.mem_ker.mpr (hzero u)
      exact ⟨den.liftQ (dual z) hle,fun _ => rfl⟩
    · rintro ⟨l,hl⟩ u
      rw [← hl, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero den).mpr (hmem u), map_zero]
  · intro n A v raw f shift
    refine ⟨?_, getRank π jet dual h s hs hz den.mkQ den.mkQ_surjective n⟩
    intro x a b hx
    constructor
    · intro he
      have hzero : den.mkQ (π (raw x (b-a))) = 0 := by
        change f x (b-a) = 0
        rw [map_sub, he, sub_self]
      have hcorr : π (raw x (b-a)) ∈ Set.range corr := by
        rw [hden]
        exact (Submodule.Quotient.mk_eq_zero den).mp hzero
      obtain ⟨u,hu⟩ := hcorr
      have hker : raw x (b-a) - q u ∈ LinearMap.ker π := by
        exact LinearMap.mem_ker.mpr ((map_sub π (raw x (b-a)) (q u)).trans (sub_eq_zero.mpr hu.symm))
      rw [hk] at hker
      obtain ⟨g,hg⟩ := hker
      have hraw : pp g + q u = raw x (b-a) :=
        (congrArg (· + q u) hg).trans (sub_add_cancel (raw x (b-a)) (q u))
      refine ⟨u,g,hraw,?_⟩
      intro w i
      unfold shift
      rw [hraw]
      change (w i).map (fun z => z + rows s x (b-a) (x i) 0 / s (x i)) = _
      rw [rowCoeff s hs x hx]
    · rintro ⟨u,g,hg,_⟩
      have hker : pp g ∈ LinearMap.ker π := by rw [hk]; exact ⟨g,rfl⟩
      have hzero : f x (b-a) = 0 := by
        change den.mkQ (π (raw x (b-a))) = 0
        rw [← hg, map_add, LinearMap.mem_ker.mp hker, zero_add]
        exact (Submodule.Quotient.mk_eq_zero den).mpr (hmem u)
      rw [map_sub, sub_eq_zero] at hzero
      exact hzero.symm

end OuterQuasiMinusculePrincipal
end

theorem Conjectures.LanglandsBridges.OuterQuasiMinusculeCorrection : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let D := Fin 6 → ℤ
      let C : D → D := fun r =>
        ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
          2*r 4-r 0-r 5, 2*r 5-r 4]
      let root : D → Prop := fun r => (∑ i, r i * C r i) = 2
      let e := fun (i j : Fin 6) => if j = i then (1 : ℤ) else 0
      let θ : D := ![3,2,2,1,2,1]
      let δ : D := ![2,1,1,0,1,0]
      let M := (Fin 6 → k) × (D → k)
      let E : D → M := fun r => (0, fun s => if s = r then 1 else 0)
      let u := ∑ i, E (-e i)
      ∀ act : M → (D × k) → M, act = (fun f g =>
        let r := g.1
        let z := g.2
        (fun i => f.1 i + (r i : k) * z * f.2 (-r),
         fun s => if root s then f.2 s +
          (if root (s-r) then z * f.2 (s-r) else 0) +
          (if s = r then z * (∑ i, (C r i : k) * f.1 i) + z ^ 2 * f.2 (-r) else 0)
          else 0)) →
      (∀ (w : List (D × k)) (a j : k), j ≠ 0 → (∀ g ∈ w, root g.1) →
        let f := w.foldl act u
        let h := w.foldl act (E δ)
        (((∀ r, root r → 0 < r 1 → f.2 r = 0) ∧ j * h.2 θ + a * f.1 1 = 0) ↔
         (∃ t : k, t ≠ 0 ∧ w.foldl act (E (-θ)) = t • E (-θ)))) ∧
      (∀ u : PowerSeries k, IsUnit u → ∃ v : PowerSeries k, IsUnit v ∧ v ^ 3 = u) ∧
      (∀ (X G V W U : Type) [Infinite X] [AddCommGroup U] [Module k U] [AddCommGroup G] [Module k G]
        [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        [AddCommGroup W] [Module k W] [FiniteDimensional k W],
        let P := X →₀ (ℕ →₀ k)
        ∀ (pp : G →ₗ[k] P) (s : X → k), (∀ x, s x ≠ 0) →
          ∀ (H : Type) [AddCommGroup H] [Module k H] (π : P →ₗ[k] H),
          Function.Surjective π → LinearMap.ker π = LinearMap.range pp →
          ∀ (jet : (V × W) →ₗ[k] (X → PowerSeries k))
            (dual : (V × W) ≃ₗ[k] Module.Dual k H),
            (∀ z (p : P), dual z (π p) = p.sum (fun x a =>
              a.sum (fun j b => b * PowerSeries.coeff j (jet z x)))) →
            (∀ z, z ≠ 0 → Set.Finite {x | PowerSeries.coeff 0 (jet z x) = 0}) →
            ∀ q : U → P, (∀ u v, q (u+v) = q u + q v) →
              (∀ (a : k) u, q (a • u) = a ^ 2 • q u) →
              let corr := fun u => π (q u)
              let den := Submodule.span k (Set.range corr)
              (Set.range corr = (den : Set H)) ∧
              (∀ z : V × W,
                ((∀ u, dual z (corr u) = 0) ↔
                  ∃ l : Module.Dual k (H ⧸ den), ∀ h, l (den.mkQ h) = dual z h)) ∧
              (∀ n : ℕ,
              let A := Fin n → k
              let v : X → P := fun x => Finsupp.single x (Finsupp.single 0 (s x))
              let raw := fun x : Fin n → X =>
                ∑ i, (LinearMap.proj i : A →ₗ[k] k).smulRight (v (x i))
              let f := fun x => den.mkQ.comp (π.comp (raw x))
              let shift := fun (x : Fin n → X) (u : U) (g : G) (w : Fin n → Option k) (i : Fin n) =>
                (w i).map (fun z => z + (pp g + q u) (x i) 0 / s (x i))
              (∀ (x : Fin n → X) (a b : A), Function.Injective x →
                (f x a = f x b ↔ (∃ (u : U) (g : G), pp g + q u = raw x (b-a) ∧
                  ∀ w : Fin n → Option k, ∀ i,
                    shift x u g w i = (w i).map (fun z => z + (b-a) i)))) ∧
              (∀ B : Finset X, ∃ x : Fin n → X, Function.Injective x ∧
                (∀ i, x i ∉ B) ∧ Module.finrank k ↥(LinearMap.range (f x)) =
                  min n (Module.finrank k (H ⧸ den)))))) := by
  classical
  intro k _ _ _ D C root e θ δ M E u act hact
  exact ⟨OuterQuasiMinusculeRoots.flag_raw act hact, OuterQuasiMinusculeRoots.cube_unit, OuterQuasiMinusculePrincipal.outerPP (k := k)⟩
