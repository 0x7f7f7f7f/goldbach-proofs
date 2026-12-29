import Mathlib

namespace MX8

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

end MX8

noncomputable section
namespace MX8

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

end MX8
end

noncomputable section
namespace AffO
open MX8

def active (small : Bool) (i : Fin 8) : Prop :=
  small = false ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4

instance (small : Bool) (i : Fin 8) : Decidable (active small i) :=
  inferInstanceAs (Decidable (small = false ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4))

def supported (small : Bool) (u : D) := ∀ i, ¬active small i → u i = 0
def rt (small : Bool) (u : D) := root u ∧ supported small u
def high (small : Bool) : D := if small then δ else θ
def period (small : Bool) : ℤ := if small then 6 else 30

instance (small : Bool) (u : D) : Decidable (supported small u) :=
  inferInstanceAs (Decidable (∀ i, ¬active small i → u i = 0))
instance (small : Bool) (u : D) : Decidable (rt small u) :=
  inferInstanceAs (Decidable (root u ∧ supported small u))

def B (u v : D) : ℤ := (∑ i, u i * v i) -
  (u 0 * v 1 + u 0 * v 2 + u 0 * v 4 + u 2 * v 3 + u 4 * v 5 + u 5 * v 6 + u 6 * v 7)
def σ (u v : D) : D := v - b u v • u

abbrev EndM (K : Type) [Field K] := Module.End K (M K)
variable {K : Type} [Field K]

def sg (u v : D) : K := if B u v % 2 = 0 then 1 else -1

def adE (u : D) : EndM K :=
  LinearMap.prod (LinearMap.smulRight (cf (-u)) (-(H u : M K).1))
    (LinearMap.pi fun s : R =>
      (sg u (s.1-u) : K) • cf (s.1-u) + if s.1 = u then -pair u else 0)

def T (u : D) (z : K) : EndM K :=
  LinearMap.id + z • adE u + (z^2) • (cf (-u)).smulRight (E u)

def N (u : D) (z : K) : EndM K := T u z * T (-u) z⁻¹ * T u z

end AffO
end

namespace MX8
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

end MX8

namespace AffO
open MX8

variable {small : Bool} {u v : D} {i : Fin 8}

lemma rt_sign (hu : rt small u) : u ≤ 0 ∨ 0 ≤ u := root_sign hu.1

lemma rt_neg (hu : rt small u) : rt small (-u) :=
  ⟨(root_neg_iff _).mpr hu.1,fun j hj => by rw [Pi.neg_apply,hu.2 j hj,neg_zero]⟩

lemma rt_high (small : Bool) : rt small (high small) := by
  cases small <;> decide +kernel

lemma ht_high (small : Bool) : ht (high small) = period small - 1 := by
  cases small <;> decide +kernel

lemma rt_e (hi : active small i) : rt small (e i) := by
  refine ⟨root_e i,fun j hj => ?_⟩
  have hn : j ≠ i := fun h => hj (h.symm ▸ hi)
  simp [e,hn]

lemma rt_bound (hu : rt small u) : u ≤ high small := by
  cases small
  · exact fun i => (root_bound_sharp hu.1 i).2
  by_cases he : u = δ
  · rw [he];exact le_rfl
  have h3 := hu.2 3 (by decide)
  have h5 := hu.2 5 (by decide)
  have h6 := hu.2 6 (by decide)
  have h7 := hu.2 7 (by decide)
  have h0 : u 0 ≤ 1 := by
    have hp := b_le_one hu.1 root_delta he
    have hh : b u δ = u 0 := by
      norm_num [b,C,δ,sumEight,h3,h5]
    rwa [hh] at hp
  have hl (j : Fin 8) : C u j ≤ 2 := by
    rw [← b_e_right]
    by_cases h : u = e j
    · rw [h];exact le_of_eq (root_e j)
    exact (b_le_one hu.1 (root_e j) h).trans (by decide)
  have h1 := hl 1
  have h2 := hl 2
  have h4 := hl 4
  norm_num [C] at h1 h2 h4
  intro j
  change u j ≤ δ j
  fin_cases j <;> norm_num [δ] <;> omega

lemma rt_ht (hu : rt small u) : -period small < ht u ∧ ht u < period small := by
  have bound {v : D} (hv : rt small v) : ht v ≤ period small - 1 := by
    rw [← ht_high]
    exact Finset.sum_le_sum fun i _ => rt_bound hv i
  have h1 := bound hu
  have h2 := bound (rt_neg hu)
  rw [ht_neg] at h2
  omega

lemma height_rigid (h : u ≤ v) (he : ht u = ht v) : u = v := by
  by_contra hn
  have hx : ∃ i, u i ≠ v i := Function.ne_iff.mp hn
  obtain ⟨i,hi⟩ := hx
  exact (Finset.sum_lt_sum (s:=Finset.univ) (f:=u) (g:=v) (fun j _ => h j)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h i) hi⟩).ne he

lemma rt_max (hu : rt small u) (hh : ht u = period small - 1) : u = high small :=
  height_rigid (rt_bound hu) (hh.trans (ht_high _).symm)

lemma rt_simple (hu : rt small u) (hh : ht u = 1) : ∃ i, active small i ∧ u = e i := by
  have hn : 0 ≤ u := by
    rcases rt_sign hu with hn|hn
    · have hz : ht u ≤ 0 := Finset.sum_nonpos fun j _ => hn j
      omega
    · exact hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (root_ne_zero hu.1)
  change u i ≠ 0 at hi
  have h : active small i := Classical.byContradiction fun h => hi (hu.2 i h)
  refine ⟨i,h,Eq.symm (height_rigid ?_ ((ht_e _).trans hh.symm))⟩
  intro j
  by_cases hj : j=i
  · subst j
    have hm : 0 ≤ u i := hn i
    simp only [e,ite_true]
    omega
  · simp only [e,ite_eq_right hj]
    exact hn j

end AffO

namespace AffO
open MX8

lemma B_swap (u v : D) : B u v + B v u = b u v := by
  simp [B,b,C,sumEight]
  ring

lemma B_add_left (u v w : D) : B (u+v) w = B u w + B v w := by
  simp [B,add_mul,Finset.sum_add_distrib]
  ring

lemma B_add_right (u v w : D) : B u (v+w) = B u v + B u w := by
  simp [B,mul_add,Finset.sum_add_distrib]
  ring

lemma B_neg_left (u v : D) : B (-u) v = - B u v := by
  simp [B]
  ring

lemma B_neg_right (u v : D) : B u (-v) = - B u v := by
  simp [B]
  ring

variable {u v : D}
lemma B_diag (hu : root u) : B u u = 1 := by
  have h := B_swap u u
  rw [show b u u = 2 from hu] at h
  omega

variable {K : Type} [Field K]

lemma T_apply (u : D) (z : K) (X : M K) :
    T u z X = X + z • adE u X + (z^2*cf (-u) X) • E u := by
  simp only [T,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,mul_smul]

lemma adE_fst (u : D) (X : M K) : (adE u X).1 = cf (-u) X • (-(H u : M K).1) := rfl

lemma cf_adE (s r : D) (hs : root s) (X : M K) :
    cf s (adE r X) = sg r (s-r) * cf (s-r) X + if s = r then -pair r X else 0 := by
  rw [cf_apply s hs]
  change ((sg r (s-r) : K) • cf (s-r) + if s=r then -pair r else 0 : M K →ₗ[K] K) X = _
  split <;> simp

lemma adE_H (_hu : root u) (v : D) : adE u (H v : M K) = -(b u v : K) • E u := by
  refine M_ext ?_ (fun r hr => ?_)
  · simp [adE_fst,cf_H,E]
  rw [cf_adE _ _ hr,cf_H,pair_H,map_smul,cf_E _ _ hr,b_symm v u]
  split <;> simp

lemma adE_E (hu : root u) (hv : root v) :
    adE u (E v : M K) = if v = -u then -H u else (sg u v : K) • E (u+v) := by
  have hneg := (root_neg_iff _).mpr hu
  have hterm (s : D) : cf (s-u) (E v : M K) = if s = u+v then 1 else 0 := by
    have hh : s-u = v ↔ s = u+v := by rw [sub_eq_iff_eq_add,add_comm]
    by_cases hx : root (s-u)
    · simp only [cf_E _ _ hx,hh]
    rw [cf_nonroot _ hx,ite_eq_right (fun he => hx ((hh.mpr he).symm ▸ hv))]
  split
  · rename_i h
    subst v
    refine M_ext ?_ (fun s hs => ?_)
    · simp [adE_fst,cf_E _ _ hneg]
    rw [cf_adE _ _ hs,hterm,add_neg_cancel,ite_eq_right (root_ne_zero hs),pair_E,map_neg,cf_H]
    simp
  · rename_i h
    refine M_ext ?_ (fun s hs => ?_)
    · rw [adE_fst,cf_E _ _ hneg,ite_eq_right (Ne.symm h)]
      simp [E]
    rw [cf_adE _ _ hs,hterm,pair_E,map_smul,cf_E _ _ hs]
    by_cases he : s = u+v
    · rw [he,add_sub_cancel_left]
      simp
    simp [he]

lemma T_H (hu : root u) (z : K) (v : D) : T u z (H v) = H v - (z * (b u v : K)) • E u := by
  rw [T_apply,adE_H hu,cf_H,mul_zero,zero_smul,add_zero,neg_smul,smul_neg,mul_smul,sub_eq_add_neg]

lemma T_E (hu : root u) (hv : root v) (z : K) :
    T u z (E v) = if v = -u then E v - z • H u + (z^2) • E u
      else E v + (z * sg u v) • E (u+v) := by
  rw [T_apply,adE_E hu hv,cf_E _ _ ((root_neg_iff _).mpr hu)]
  by_cases he : v = -u
  · simp [he,sub_eq_add_neg]
  simp [he,Ne.symm he,mul_smul]

end AffO

namespace AffO
open MX8
variable {u v : D}

lemma σ_add (u v w : D) : σ u (v+w) = σ u v + σ u w := by
  unfold σ
  rw [b_add_right,add_smul]
  abel

lemma σ_neg (u v : D) : σ u (-v) = -σ u v := by
  rw [σ,σ,b_neg_right,neg_smul]
  abel

lemma σ_opp (u v : D) : σ (-u) v = σ u v := by
  rw [σ,σ,b_neg_left,neg_smul,smul_neg,neg_neg]

lemma σ_self (hu : root u) : σ u u = -u := by
  rw [σ,show b u u = 2 from hu,two_zsmul]
  abel

lemma σ_pair (hu : root u) (v : D) : b u (σ u v) = -b u v := by
  rw [σ,b_sub_right,b_smul_right,show b u u = 2 from hu]
  ring

lemma σ_isometry (hu : root u) (v w : D) : b (σ u v) (σ u w) = b v w := by
  unfold σ
  rw [b_sub_left,b_smul_left,b_sub_right,b_sub_right,b_smul_right,b_smul_right,
    b_symm v u,show b u u = 2 from hu]
  ring

lemma σ_root (hu : root u) (hv : root v) : root (σ u v) := by
  rw [root,σ_isometry hu]
  exact hv

lemma σ_inv (hu : root u) (v : D) : σ u (σ u v) = v := by
  change σ u v - b u (σ u v) • u = v
  rw [σ_pair hu,σ,neg_smul]
  abel

def σEquiv (u : D) (hu : root u) : D ≃+ D where
  toFun := σ u
  invFun := σ u
  left_inv := σ_inv hu
  right_inv := σ_inv hu
  map_add' := σ_add u

lemma σ_inj (hu : root u) : Function.Injective (σ u) :=
  (σEquiv u hu).injective

lemma σ_support {small : Bool} (hu : supported small u) (hv : supported small v) :
    supported small (σ u v) := by
  intro i hi
  rw [σ,Pi.sub_apply,Pi.smul_apply,hu i hi,hv i hi,smul_zero,sub_zero]

lemma σ_rt {small : Bool} (hu : rt small u) (hv : rt small v) : rt small (σ u v) :=
  ⟨σ_root hu.1 hv.1,σ_support hu.2 hv.2⟩

lemma σ_rt_iff {small : Bool} (hu : rt small u) : rt small (σ u v) ↔ rt small v :=
  ⟨fun h => by have := σ_rt hu h; rwa [σ_inv hu.1] at this,σ_rt hu⟩

variable {K : Type} [Field K]

lemma root_ext {f g : EndM K} (hH : ∀ v : D, f (H v) = g (H v))
    (hE : ∀ v : D, root v → f (E v) = g (E v)) : f = g := by
  let : Fintype R := root_finite.fintype
  apply LinearMap.ext
  intro x
  have hx : x = (∑ i, x.1 i • H (e i)) + ∑ r : R, x.2 r • E r.1 := by
    refine Prod.ext ?_ ?_
    · funext i
      simp [H, E, e, Prod.fst_sum, Finset.sum_apply]
    · funext t
      have hh (r : R) : t.1 = r.1 ↔ t = r := Subtype.ext_iff.symm
      simp [H, E, hh, Prod.snd_sum, Finset.sum_apply]
  rw [hx]
  simp only [map_add,map_smul,map_sum,hH,
    show ∀ r : R, f (E r.1) = g (E r.1) from fun r => hE _ r.2]

lemma H_add (u v : D) : (H (u+v) : M K) = H u + H v := by
  refine Prod.ext ?_ ?_
  · funext i; simp [H]
  · simp [H]

lemma H_neg (u : D) : (H (-u) : M K) = -H u := by
  refine Prod.ext ?_ ?_
  · funext i; simp [H]
  · simp [H]

lemma H_σ (u v : D) : (H (σ u v) : M K) = H v - (b u v : K) • H u := by
  refine Prod.ext ?_ ?_
  · funext i; simp [H,σ]
  · simp [H]

lemma opp_ne (hu : root u) : -u ≠ u := by
  intro h
  have hh := congrArg (b u) h
  rw [b_neg_right,show b u u = 2 from hu] at hh
  omega

end AffO

noncomputable section
namespace AffO
open MX8

variable {K : Type} [Field K] {u v : D}

private def paritySign (n : ℤ) : K := if n % 2 = 0 then 1 else -1

private lemma parity_add (m n : ℤ) :
    (paritySign (m+n) : K) = paritySign m * paritySign n := by
  unfold paritySign
  split_ifs <;> first | omega | simp

private lemma parity_neg (n : ℤ) : (paritySign (-n) : K) = paritySign n := by
  unfold paritySign
  simp only [show -n % 2 = 0 ↔ n % 2 = 0 by omega]

private lemma parity_even (m n : ℤ) :
    (paritySign (m + 2*n) : K) = paritySign m := by
  unfold paritySign
  simp only [show (m + 2*n) % 2 = 0 ↔ m % 2 = 0 by omega]

lemma sg_sign (u v : D) : (sg u v : K) = 1 ∨ (sg u v : K) = -1 := by
  unfold sg; split <;> simp

lemma sg_self (hu : root u) : (sg u u : K) = -1 := by
  rw [sg,B_diag hu,ite_eq_right (by decide)]

lemma sg_sq (u v : D) : (sg u v : K)*sg u v = 1 := by
  rcases sg_sign (K:=K) u v with h|h <;> simp [h]

lemma sg_add_left (u v w : D) : (sg (u+v) w : K) = sg u w * sg v w := by
  change paritySign (B (u+v) w) = _
  rw [B_add_left,parity_add]
  rfl

lemma sg_add_right (u v w : D) : (sg u (v+w) : K) = sg u v * sg u w := by
  change paritySign (B u (v+w)) = _
  rw [B_add_right,parity_add]
  rfl

lemma sg_neg_left (u v : D) : (sg (-u) v : K) = sg u v := by
  change paritySign (B (-u) v) = _
  rw [B_neg_left,parity_neg]
  rfl

lemma sg_neg_right (u v : D) : (sg u (-v) : K) = sg u v := by
  change paritySign (B u (-v)) = _
  rw [B_neg_right,parity_neg]
  rfl

lemma sg_symm (h : b u v = 0) : (sg v u : K) = sg u v := by
  change paritySign (B v u) = _
  rw [show B v u = -B u v by have := B_swap u v; omega,parity_neg]
  rfl

lemma sg_skew (h : b u v = -1 ∨ b u v = 1) : (sg v u : K) = -sg u v := by
  change paritySign (B v u) = _
  rw [show B v u = b u v + -B u v by have := B_swap u v; omega,parity_add,parity_neg]
  have hp : (paritySign (b u v) : K) = -1 := by
    rw [paritySign,ite_eq_right (by omega)]
  rw [hp,neg_one_mul]
  rfl

lemma B_zleft (m : ℤ) (u v : D) : B (m • u) v = m * B u v := by
  simp [B, sumEight, Pi.smul_apply]
  ring

lemma B_zright (m : ℤ) (u v : D) : B u (m • v) = m * B u v := by
  simp [B, sumEight, Pi.smul_apply]
  ring

lemma B_reflect (hu : root u) (v w : D) :
    B (σ u v) (σ u w) = B v w - b u v * B u w + b u w * B u v := by
  rw [σ,σ,sub_eq_add_neg,sub_eq_add_neg,B_add_left,B_neg_left,B_zleft,
    B_add_right,B_neg_right,B_zright,B_add_right,B_neg_right,B_zright,
    B_diag hu,(show B v u = b u v - B u v by have := B_swap u v; omega)]
  ring

def eta (u v : D) : K := paritySign (b u v * B u v)

lemma eta_sign (u v : D) : (eta u v : K) = 1 ∨ (eta u v : K) = -1 := by
  unfold eta paritySign; split <;> simp

lemma eta_sq (u v : D) : (eta u v : K)*eta u v = 1 := by
  rcases eta_sign (K:=K) u v with h|h <;> simp [h]

lemma eta_neg (u v : D) : (eta u (-v) : K) = eta u v := by
  simp only [eta,b_neg_right,B_neg_right,neg_mul_neg]

lemma eta_zero (h : b u v = 0) : (eta u v : K) = 1 := by
  simp [eta,paritySign,h]

lemma eta_self (hu : root u) : (eta u u : K) = 1 := by
  simp [eta,paritySign,show b u u = 2 from hu,B_diag hu]

lemma eta_sg (h : b u v = -1 ∨ b u v = 1) : (eta u v : K) = sg u v := by
  rw [eta]
  rcases h with h|h
  · rw [h,neg_one_mul,parity_neg]; rfl
  · rw [h,one_mul]; rfl

lemma eta_mul (hu : root u) (v w : D) :
    (sg v w : K) * eta u (v+w) =
    eta u v * eta u w * sg (σ u v) (σ u w) := by
  change paritySign (B v w) * _ = _ * paritySign (B (σ u v) (σ u w))
  simp only [eta,← parity_add,B_reflect hu,b_add_right,B_add_right]
  rw [show B v w + (b u v + b u w) * (B u v + B u w) =
      b u v * B u v + b u w * B u w + (B v w - b u v * B u w + b u w * B u v) +
      2 * (b u v * B u w) by ring,parity_even]

end AffO
end

noncomputable section
namespace AffO
open MX8
variable {K : Type} [Field K] {u v : D}

lemma T0 (u : D) : T u (0 : K) = 1 := by
  apply LinearMap.ext
  intro X
  simp [T_apply]

lemma T_oppE (hu : root u) (z : K) :
    T u z (E (-u)) = E (-u) - z • H u + z^2 • E u := by
  rw [T_E hu ((root_neg_iff _).mpr hu),ite_eq_left rfl]

lemma T_oppE' (hu : root u) (z : K) :
    T (-u) z (E u) = E u + z • H u + z^2 • E (-u) := by
  rw [T_E ((root_neg_iff _).mpr hu) hu,ite_eq_left (neg_neg u).symm,H_neg,
    smul_neg,sub_neg_eq_add]

lemma T_neg_H (hu : root u) (z : K) (d : D) :
    T (-u) z (H d) = H d + (z * (b u d : K)) • E (-u) := by
  rw [T_H ((root_neg_iff _).mpr hu),b_neg_left,Int.cast_neg,mul_neg,neg_smul,sub_neg_eq_add]

lemma T_stay (hu : root u) (hv : root v) (h : 0 ≤ b u v) (z : K) :
    T u z (E v) = E v := by
  have hn : v ≠ -u := by
    rintro rfl
    rw [b_neg_right,show b u u = 2 from hu] at h
    omega
  rw [T_E hu hv,ite_eq_right hn,E_nonroot (u+v) (by rw [root_add_iff hu hv]; omega),
    smul_zero,add_zero]

lemma T_self (hu : root u) (z : K) : T u z (E u) = E u :=
  T_stay hu hu (by rw [show b u u = 2 from hu]; decide) z

lemma T_shift (hu : root u) (hv : root v) (h : b u v = -1) (z : K) :
    T u z (E v) = E v + (z*sg u v) • E (u+v) := by
  rw [T_E hu hv,ite_eq_right]
  rintro rfl
  rw [b_neg_right,show b u u = 2 from hu] at h
  omega

lemma T_shift_neg (hu : root u) (hv : root v) (h : b u v = 1) (z : K) :
    T (-u) z (E v) = E v + (z*sg u v) • E (v-u) := by
  rw [T_shift ((root_neg_iff _).mpr hu) hv (by rw [b_neg_left,h]),
    sg_neg_left,add_comm (-u),sub_eq_add_neg]

lemma T_add (hu : root u) (x y : K) : T u x * T u y = T u (x+y) := by
  refine root_ext (fun d => ?_) (fun v hv => ?_)
  · rw [mul_apply_eq_comp,T_H hu,T_H hu,map_sub,T_H hu,map_smul,T_self hu]
    module
  rw [mul_apply_eq_comp]
  by_cases h : v = -u
  · subst v
    rw [T_oppE hu,T_oppE hu,map_add,map_sub,T_oppE hu,map_smul,T_H hu,
      show b u u = 2 from hu,Int.cast_ofNat,map_smul,T_self hu]
    module
  have hfix : T u x (E (u+v)) = E (u+v) := by
    by_cases he : root (u+v)
    · exact T_stay hu he (by rw [b_add_right,show b u u = 2 from hu,
        (root_add_iff hu hv).mp he]; decide) x
    rw [E_nonroot _ he,map_zero]
  rw [T_E hu hv,ite_eq_right h,T_E hu hv,ite_eq_right h,map_add,T_E hu hv,ite_eq_right h,
    map_smul,hfix]
  module

end AffO
end

noncomputable section
namespace AffO
open MX8
variable {K : Type} [Field K] {u v : D} {x : K}

lemma T_cancel (hu : root u) (z : K) (X : M K) : T u z (T u (-z) X) = X := by
  rw [← mul_apply_eq_comp,T_add hu,add_neg_cancel,T0]
  rfl

private lemma N_test (hu : root u) (X Y : M K)
    (h : T (-u) x⁻¹ (T u x X) = T u (-x) Y) : N u x X = Y := by
  rw [N,mul_apply_eq_comp,mul_apply_eq_comp,h,T_cancel hu]

lemma N_H (hu : root u) (hx : x ≠ 0) (d : D) :
    N u x (H d) = H (σ u d) := by
  apply N_test hu
  rw [T_H hu,map_sub,T_neg_H hu,map_smul,T_oppE' hu,T_H hu,H_σ,σ_pair hu,Int.cast_neg]
  simp only [smul_add,← mul_smul]
  rw [show x*(b u d : K)*x⁻¹ = (b u d : K) by field_simp,
    show x*(b u d : K)*(x⁻¹)^2 = x⁻¹ * (b u d : K) by field_simp]
  module

private lemma N_self (hu : root u) (hx : x ≠ 0) :
    N u x (E u) = (x⁻¹)^2 • E (-u) := by
  apply N_test hu
  rw [T_self hu,T_oppE' hu,map_smul,T_oppE hu]
  simp only [smul_add,smul_sub,← mul_smul]
  rw [show (x⁻¹)^2 * (-x) = -x⁻¹ by field_simp,
    show (x⁻¹)^2 * (-x)^2 = 1 by field_simp]
  module

private lemma N_oppE (hu : root u) (hx : x ≠ 0) :
    N u x (E (-u)) = x^2 • E u := by
  apply N_test hu
  rw [T_oppE hu,map_add,map_sub,T_self ((root_neg_iff _).mpr hu),map_smul,
    T_neg_H hu,show b u u = 2 from hu,Int.cast_ofNat,map_smul,T_oppE' hu,map_smul,T_self hu]
  simp only [smul_add,← mul_smul]
  rw [show x^2 * x⁻¹ = x by field_simp, show x^2 * (x⁻¹)^2 = 1 by field_simp,
    show x * (x⁻¹ * 2) = 2 by field_simp]
  module

lemma N_E (hu : root u) (hv : root v) (hx : x ≠ 0) :
    N u x (E v) = (eta u v * x ^ (-b u v)) • E (σ u v) := by
  by_cases h : v = u
  · subst v
    rw [N_self hu hx,eta_self hu,one_mul,σ_self hu,show b u u = 2 from hu,
      zpow_neg, zpow_ofNat,inv_pow]
  by_cases hn : v = -u
  · subst v
    rw [N_oppE hu hx,eta_neg,eta_self hu,one_mul,σ_neg,σ_self hu,neg_neg,
      b_neg_right,neg_neg,show b u u = 2 from hu,zpow_ofNat]
  have h1 : b u v ≤ 1 := by rw [b_symm]; exact b_le_one hv hu h
  have h2 : -1 ≤ b u v := by rw [b_symm]; exact neg_one_le_b hv hu hn
  rcases (show b u v = 0 ∨ b u v = -1 ∨ b u v = 1 by omega) with hb|hb|hb
  · rw [eta_zero hb,σ,hb,zero_smul,sub_zero,neg_zero,zpow_zero,mul_one,one_smul]
    apply N_test hu
    rw [T_stay hu hv hb.ge,T_stay ((root_neg_iff _).mpr hu) hv (by rw [b_neg_left,hb]; omega),
      T_stay hu hv hb.ge]
  · have hh := (root_add_iff hu hv).mpr hb
    have hm : b u (u+v) = 1 := by rw [b_add_right,hb,show b u u = 2 from hu]; decide
    rw [eta_sg (.inl hb),σ,hb,neg_neg,zpow_one,neg_one_smul,sub_neg_eq_add,add_comm v u]
    apply N_test hu
    rw [T_shift hu hv hb,map_add,T_stay ((root_neg_iff _).mpr hu) hv (by rw [b_neg_left,hb]; decide),
      map_smul,T_shift_neg hu hh hm,add_sub_cancel_left,map_smul,T_stay hu hh (by omega),
      sg_add_right,sg_self hu]
    simp only [smul_add,← mul_smul]
    rw [show x * sg u v * (x⁻¹ * (-1 * sg u v)) = (-1 : K) by
      rcases sg_sign (K:=K) u v with hs|hs <;> rw [hs] <;> field_simp]
    module
  · have hh := (root_sub_iff hv hu).mpr (by rw [b_symm,hb])
    have hm : b u (v-u) = -1 := by rw [b_sub_right,hb,show b u u = 2 from hu]; decide
    rw [eta_sg (.inr hb),σ,hb,one_smul,zpow_neg,zpow_one]
    apply N_test hu
    rw [T_stay hu hv (by omega),T_shift_neg hu hv hb,map_smul,T_shift hu hh hm,
      show u + (v-u) = v by abel,sub_eq_add_neg,sg_add_right,sg_neg_right,sg_self hu]
    simp only [smul_add,← mul_smul]
    rw [show sg u v * x⁻¹ * (-x * (sg u v * -1)) = (1 : K) from by
      rcases sg_sign (K:=K) u v with hs|hs <;> rw [hs] <;> field_simp]
    module

end AffO
end
