import Mathlib

/- Root coordinates, the extremal identity in characteristic two, and the E7 subspace of the E8 algebra. -/

namespace MovingContact

abbrev D := Fin 8 → ℤ

def C (r : D) : D :=
  ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
    2*r 4-r 0-r 5, 2*r 5-r 4-r 6, 2*r 6-r 5-r 7, 2*r 7-r 6]

def b (r s : D) : ℤ := ∑ i, r i * C s i

def root (r : D) : Prop := b r r = 2

instance (r : D) : Decidable (root r) := inferInstanceAs (Decidable (b r r = 2))

def e (i j : Fin 8) : ℤ := if j = i then 1 else 0

def θ : D := ![6,3,4,2,5,4,3,2]
def θ7 : D := ![4,2,3,2,3,2,1,0]
def δ : D := ![2,1,1,0,1,0,0,0]

def ht (r : D) : ℤ := ∑ i, r i

lemma sumEight (f : Fin 8 → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  ring

lemma b_symm (r s : D) : b r s = b s r := by
  norm_num [b, C, sumEight]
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

lemma b_e_left (i : Fin 8) (r : D) : b (e i) r = C r i := by
  simp [b, e, ite_mul]

lemma b_e_right (r : D) (i : Fin 8) : b r (e i) = C r i := by
  rw [b_symm, b_e_left]

lemma b_theta (r : D) : b r θ = r 7 := by
  norm_num [b, C, θ, sumEight]

lemma root_neg_iff (r : D) : root (-r) ↔ root r := by
  rw [root, root, b_neg_left, b_neg_right, neg_neg]

lemma root_e (i : Fin 8) : root (e i) := by
  rw [root, b_e_left]
  fin_cases i <;> decide

lemma root_theta : root θ := by rw [root, b_theta]; rfl

lemma root_delta : root δ := by
  norm_num [root, b, C, δ, sumEight]

lemma not_root_zero : ¬ root 0 := by rw [root, b_zero_left]; decide

lemma ht_add (r s : D) : ht (r+s) = ht r + ht s := by
  simp only [ht, Pi.add_apply, Finset.sum_add_distrib]

lemma ht_sub (r s : D) : ht (r-s) = ht r - ht s := by
  simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]

lemma ht_neg (r : D) : ht (-r) = -ht r := by
  simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]

lemma ht_e (i : Fin 8) : ht (e i) = 1 := by simp [ht, e]

lemma ht_theta : ht θ = 29 := by norm_num [ht, θ, sumEight]

lemma ht_delta : ht δ = 5 := by norm_num [ht, δ, sumEight]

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
    60*b r r = 2*(r 0)^2 + 30*(2*r 1-r 0)^2 +
      10*(3*r 2-2*r 0)^2 + 30*(2*r 3-r 2)^2 +
      3*(5*r 4-4*r 0)^2 + 5*(4*r 5-3*r 4)^2 + 10*(3*r 6-2*r 5)^2 +
      30*(2*r 7-r 6)^2 := by
  norm_num [b, C, sumEight]
  ring

lemma b_even (r : D) : ∃ m : ℤ, b r r = 2*m := by
  refine ⟨(∑ i, (r i)^2) - r 0*(r 1+r 2+r 4) - r 2*r 3 - r 4*r 5 - r 5*r 6 - r 6*r 7, ?_⟩
  norm_num [b, C, sumEight]
  ring

lemma b_pos {r : D} (hr : r ≠ 0) : 2 ≤ b r r := by
  by_contra! h
  have hd := b_diag r
  obtain ⟨z,hz⟩ := b_even r
  have h0 := sq_nonneg (r 0)
  have h1 := sq_nonneg (2*r 1-r 0)
  have h2 := sq_nonneg (3*r 2-2*r 0)
  have h3 := sq_nonneg (2*r 3-r 2)
  have h4 := sq_nonneg (5*r 4-4*r 0)
  have h5 := sq_nonneg (4*r 5-3*r 4)
  have h6 := sq_nonneg (3*r 6-2*r 5)
  have h7 := sq_nonneg (2*r 7-r 6)
  have e0 : r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e1 : 2*r 1-r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e2 : 3*r 2-2*r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e3 : 2*r 3-r 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have e4 : 5*r 4-4*r 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e5 : 4*r 5-3*r 4 = 0 := sq_eq_zero_iff.mp (by omega)
  have e6 : 3*r 6-2*r 5 = 0 := sq_eq_zero_iff.mp (by omega)
  have e7 : 2*r 7-r 6 = 0 := sq_eq_zero_iff.mp (by omega)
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

private def weight : Fin 8 → D :=
  ![![30,15,20,10,24,18,12,6], ![15,8,10,5,12,9,6,3],
    ![20,10,14,7,16,12,8,4], ![10,5,7,4,8,6,4,2],
    ![24,12,16,8,20,15,10,5], ![18,9,12,6,15,12,8,4],
    ![12,6,8,4,10,8,6,3], ![6,3,4,2,5,4,3,2]]

private lemma b_weight (i : Fin 8) (r : D) : b r (weight i) = r i := by
  fin_cases i <;> norm_num [b, C, weight, sumEight]

lemma root_bound {r : D} (hr : root r) (i : Fin 8) : -7 ≤ r i ∧ r i ≤ 7 := by
  have h := b_nonneg ((r i) • r - (2:ℤ) • weight i)
  simp only [b_sub_self, b_smul_left, b_smul_right, b_weight, Pi.smul_apply,
    smul_eq_mul, show b r r = 2 from hr] at h
  have ht : weight i i ≤ 30 := by fin_cases i <;> decide
  have hs : (r i)^2 ≤ 60 := by nlinarith only [h, ht]
  constructor <;> by_contra! he <;> nlinarith

lemma root_finite : Set.Finite {r | root r} := by
  apply (Set.finite_Icc (fun _ => (-7 : ℤ)) (fun _ => 7) : Set.Finite (Set.Icc (fun _ : Fin 8 => -7) _)).subset
  exact fun _ hr => ⟨fun i => (root_bound hr i).1, fun i => (root_bound hr i).2⟩

end MovingContact

namespace MovingContact
private lemma C_upper {r : D} (hr : 0 ≤ r) (i : Fin 8) : C r i ≤ 2 * r i := by
  have h0 : 0 ≤ r 0 := hr 0
  have h1 : 0 ≤ r 1 := hr 1
  have h2 : 0 ≤ r 2 := hr 2
  have h3 : 0 ≤ r 3 := hr 3
  have h4 : 0 ≤ r 4 := hr 4
  have h5 : 0 ≤ r 5 := hr 5
  have h6 : 0 ≤ r 6 := hr 6
  have h7 : 0 ≤ r 7 := hr 7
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


private lemma ascend {r : D} (hr : root r) (hp : 0 ≤ r) (hne : r ≠ θ) :
    ∃ i : Fin 8, root (r + e i) := by
  by_contra! h
  have hc (i : Fin 8) : 0 ≤ C r i := by
    have hi : r ≠ -e i := by
      intro hh
      have he : 0 ≤ r i := hp i
      simp [hh, e] at he
    have h1 := neg_one_le_b hr (root_e i) hi
    have hn := mt (root_add_iff hr (root_e i)).mpr (h i)
    rw [b_e_right] at h1 hn
    omega
  have he := b_le_one root_theta hr (Ne.symm hne)
  have hall (i : Fin 8) : C r i = 0 := by
    have hl : θ i * C r i ≤ b θ r :=
      Finset.single_le_sum (f := fun j => θ j * C r j)
        (fun j _ => mul_nonneg (by fin_cases j <;> decide) (hc j)) (Finset.mem_univ i)
    have hi : 2 ≤ θ i := by fin_cases i <;> decide
    have hui := mul_le_mul_of_nonneg_right hi (hc i)
    have := hc i
    omega
  rw [root, b] at hr
  simp [hall] at hr

private lemma top_le {r : D} (hr : root r) (hp : 0 ≤ r) : r ≤ θ := by
  suffices ∀ (n : ℕ) (s : D), root s → 0 ≤ s → 56 - ht s ≤ n → s ≤ θ by
    exact this (56 - ht r).toNat r hr hp (by omega)
  have hb {s : D} (hs : root s) : ht s ≤ 56 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (f := s) (g := fun _ => (7 : ℤ))
      (fun i _ => (root_bound hs i).2)
    simpa [ht] using h
  intro n
  induction n with
  | zero =>
    intro s hs hp hd
    by_cases h : s = θ
    · exact h.le
    obtain ⟨i, hi⟩ := ascend hs hp h
    have hx := hb hi
    rw [ht_add, ht_e] at hx
    omega
  | succ n ih =>
    intro s hs hp hd
    by_cases h : s = θ
    · exact h.le
    obtain ⟨i, hi⟩ := ascend hs hp h
    have he : 0 ≤ e i := by intro j; change (0 : ℤ) ≤ e i j; unfold e; split <;> decide
    exact (le_add_of_nonneg_right he).trans (ih _ hi (add_nonneg hp he)
      (by rw [ht_add, ht_e];omega))

lemma root_bound_sharp {r : D} (hr : root r) (i : Fin 8) : -θ i ≤ r i ∧ r i ≤ θ i := by
  have hi : 0 ≤ θ i := by fin_cases i <;> decide
  rcases root_sign hr with hn | hp
  · have h : (-r) i ≤ θ i := top_le ((root_neg_iff _).mpr hr) (neg_nonneg.mpr hn) i
    have h' : r i ≤ 0 := hn i
    rw [Pi.neg_apply] at h
    omega
  · have h : r i ≤ θ i := top_le hr hp i
    have h' : 0 ≤ r i := hp i
    omega

end MovingContact

noncomputable section
namespace MovingContact

abbrev R := {r : D // root r}
abbrev M (k : Type) := (Fin 8 → k) × (R → k)
variable {k : Type} [Field k]

def E (r : D) : M k := (0, fun s => if s.1 = r then 1 else 0)
def H (r : D) : M k := (fun i => (r i : k), 0)
def hc (i : Fin 8) : M k →ₗ[k] k :=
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

def torAd (i : Fin 8) : M k →ₗ[k] M k :=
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

end MovingContact
end

noncomputable section
namespace MovingContact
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
  have h (i : Fin 8) : torAd i (E s : M k) = (C s i : k) • E s := by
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
  have h (i : Fin 8) : torAd i (H s : M k) = 0 := by
    refine Prod.ext rfl ?_
    funext t
    change (C t.1 i : k) * cf t.1 (H s) = 0
    rw [cf_H, mul_zero]
  simp [h]

end MovingContact
end

noncomputable section
namespace MovingContact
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

end MovingContact
end

noncomputable section
namespace MovingContact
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

end MovingContact
end

namespace MovingContact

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

end MovingContact

noncomputable section
namespace MovingContact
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

end MovingContact
end

noncomputable section
namespace MovingContact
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

end MovingContact
end

noncomputable section
namespace MovingContact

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

end MovingContact
end

noncomputable section
namespace MovingContact

abbrev W (k : Type) := List (D × k)

def l (eight : Bool) : Fin 8 := if eight then 7 else 3
def eRoot (eight : Bool) (a : D) := root a ∧ (eight = true ∨ a 7 = 0)
instance (eight : Bool) (a : D) : Decidable (eRoot eight a) := by unfold eRoot; infer_instance

def θe (eight : Bool) : D := if eight then θ else θ7
def η (eight : Bool) : D := if eight then θ7 else ![2,1,1,0,2,2,1,0]
def γ (eight : Bool) : D := if eight then ![2,1,1,0,2,2,1,0] else δ
def A (eight : Bool) : D := e (l eight)
def u (eight : Bool) : D :=
  A eight + (if eight then ![1,0,1,0,1,1,1,0] else ![1,0,1,0,1,0,0,0])
def v (eight : Bool) : D :=
  A eight + (if eight then ![1,1,0,0,1,1,1,0] else ![1,1,1,0,0,0,0,0])

def ok {k : Type} (eight : Bool) (w : W k) := ∀ p ∈ w, eRoot eight p.1

def f (eight : Bool) (k : Type) [Field k] : M k :=
  ∑ i : Fin 8, if i = l eight ∨ (eight = false ∧ i = 7) then 0 else E (-e i)

variable {k : Type} [Field k]

def read (eight : Bool) (Y : M k) :=
  ∑ i : Fin 8, if i = l eight ∨ (eight = false ∧ i = 7) then 0 else cf (e i) Y

def jet (eight : Bool) (j r : k) (Y : M k) :=
  j * cf (-γ eight) Y + (if eight then r * cf (-δ) Y else 0)

def cone (eight : Bool) (p q x b a : k) : M k :=
  p ^ 2 • E (-θe eight) + b • E (A eight - θe eight) +
  (x * p) • (E (u eight - θe eight) + E (v eight - θe eight)) +
  (p * q) • H (θe eight) + x ^ 2 • E (-η eight) + a • E (A eight) +
  (x * q) • (E (u eight) + E (v eight)) + q ^ 2 • E (θe eight)

end MovingContact
end
