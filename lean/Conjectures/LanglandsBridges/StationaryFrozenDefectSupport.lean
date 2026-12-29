import Mathlib

namespace StatDF

abbrev D := Fin 8 → ℤ

def C (r : D) : D :=
  ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
    2*r 4-r 0-r 5, 2*r 5-r 4-r 6, 2*r 6-r 5-r 7, 2*r 7-r 6]

def b (r s : D) : ℤ := ∑ i, r i * C s i

def root (r : D) : Prop := b r r = 2

instance (r : D) : Decidable (root r) := inferInstanceAs (Decidable (b r r = 2))

def e (i j : Fin 8) : ℤ := if i = j then 1 else 0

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

def weight : Fin 8 → D :=
  ![![30,15,20,10,24,18,12,6], ![15,8,10,5,12,9,6,3],
    ![20,10,14,7,16,12,8,4], ![10,5,7,4,8,6,4,2],
    ![24,12,16,8,20,15,10,5], ![18,9,12,6,15,12,8,4],
    ![12,6,8,4,10,8,6,3], ![6,3,4,2,5,4,3,2]]

lemma b_weight (i : Fin 8) (r : D) : b r (weight i) = r i := by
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


def coc (a b : D) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7

lemma b_coc (r s : D) : b r s = coc r s + coc s r := by
  norm_num [b, coc, C, sumEight]
  ring

lemma root_iff (r : D) : root r ↔ coc r r = 1 := by
  rw [root,b_coc]
  omega

lemma ht_bound (r : D) (hr : root r) : ht r ≤ 29 :=
  (Finset.sum_le_sum (fun i _ => (root_bound_sharp hr i).2)).trans ht_theta.le

lemma ht_pos (r : D) (hr : root r) (hp : 0 ≤ r) : 0 < ht r := by
  have hx : ∃ i, 0 < r i := by
    by_contra! hn
    exact root_ne_zero hr (le_antisymm hn hp)
  obtain ⟨i,hi⟩ := hx
  exact hi.trans_le (Finset.single_le_sum (f:=r) (fun j _ => hp j) (Finset.mem_univ i))

lemma ht_nonzero (r : D) (hr : root r) : ht r ≠ 0 := by
  rcases root_sign hr with h | h
  · have := ht_pos (-r) ((root_neg_iff _).mpr hr) (neg_nonneg.mpr h)
    rw [ht_neg] at this; omega
  · exact (ht_pos r hr h).ne'

abbrev I := Fin 120
abbrev J := Fin 8 ⊕ (Bool × I)
abbrev W (k : Type) := (Fin 8 → k) × (D → k)

noncomputable def step {k : Type} [CommRing k] (x : W k) (r : D) (c : k) : W k :=
  let h := ∑ j, ((coc r (e j) + coc (e j) r : ℤ) : k) * x.1 j
  ((fun j => x.1 j - c * (r j : k) * x.2 (-r)),
    fun s => if coc s s = 1 then x.2 s +
      (if s = r then c^2 * x.2 (-r) - c * h else 0) +
      (if coc (s-r) (s-r) = 1 then
        (if coc r (s-r) % 2 = 0 then c else -c) * x.2 (s-r) else 0)
      else x.2 s)

end StatDF

noncomputable section
namespace StatDF

def word {k : Type} [CommRing k] (a : I → D) (u : I → k) (x : W k) : W k :=
  (List.finRange 120).foldl (fun y i => step y (a i) (u i)) x

def seed {k : Type} [Field k] (x : W k) : Prop :=
  x.1 = 0 ∧ (∀ r : D, root r → ht r ≠ -1 → x.2 r = 0) ∧ ∀ i, x.2 (-e i) ≠ 0

def same {k : Type} [Field k] (x y : W k) : Prop :=
  x.1 = y.1 ∧ ∀ r : D, root r → x.2 r = y.2 r

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]

def reg (x : K) : Prop := ∃ c : PowerSeries k, algebraMap (PowerSeries k) K c = x

def regular (x : W K) : Prop :=
  (∀ i, reg k (x.1 i)) ∧ ∀ r : D, root r → reg k (x.2 r)

def ready (x : W K) : Prop :=
  regular k x ∧ (∀ r : D, root r → ht r < -1 → x.2 r = 0) ∧
    ∀ i, ∃ c : PowerSeries k,
      algebraMap (PowerSeries k) K c = x.2 (-e i) ∧ PowerSeries.constantCoeff c ≠ 0

end StatDF
end

noncomputable section
namespace StatDF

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

def sgn (r s : D) : k := if coc r s % 2 = 0 then 1 else -1

lemma sgn_ne (k : Type) [Field k] (r s : D) : (sgn r s : k) ≠ 0 := by
  unfold sgn; split <;> simp

def rootAd (r : D) : M k →ₗ[k] M k :=
  LinearMap.prod (LinearMap.smulRight (-(cf (-r))) (H r : M k).1)
    (LinearMap.pi fun s : R => (sgn r (s.1-r) : k) • cf (s.1-r) + if s.1 = r then -pair r else 0)

lemma rootAd_fst (r : D) (x : M k) :
    (rootAd r x).1 = -cf (-r) x • (H r : M k).1 := rfl

lemma cf_rootAd (s r : D) (hs : root s) (x : M k) :
    cf s (rootAd r x) = sgn r (s-r) * cf (s-r) x + if s = r then -pair r x else 0 := by
  rw [cf_apply s hs]
  change ((sgn r (s-r) : k) • cf (s-r) + if s = r then -pair r else 0 : M k →ₗ[k] k) x = _
  split <;> simp

lemma rootAd_E (r s : D) (hr : root r) (hs : root s) :
    rootAd r (E s : M k) = if s = -r then -H r else (sgn r s : k) • E (r+s) := by
  have hterm (t : D) : cf (t-r) (E s : M k) = if t = r+s then 1 else 0 := by
    have h : t-r = s ↔ t = r+s := by rw [sub_eq_iff_eq_add, add_comm]
    by_cases htr : root (t-r)
    · simp only [cf_E _ _ htr, h]
    · rw [cf_nonroot _ htr, ite_eq_right (mt h.mpr (fun he => htr (he.symm ▸ hs)))]
  apply M_ext
  · rw [rootAd_fst, cf_E _ _ ((root_neg_iff r).mpr hr)]
    by_cases he : s = -r
    · rw [he, ite_eq_left rfl, ite_eq_left rfl, neg_smul, one_smul]
      rfl
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he, neg_zero, zero_smul]
      simp [E]
  · intro t ht
    rw [cf_rootAd t r ht, pair_E, hterm]
    by_cases he : s = -r
    · simp [he, cf_H, show t ≠ 0 from fun he' => not_root_zero (he' ▸ ht)]
    · by_cases ht2 : t = r+s
      · simp [he, ht2, cf_E _ _ (ht2 ▸ ht : root (r+s))]
      · simp [he, cf_E _ _ ht, ht2]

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
    br (E r : M k) (E s) = if s = -r then -H r else (sgn r s : k) • E (r+s) := by
  rw [br_E _ hr, rootAd_E _ _ hr hs]

lemma br_EH (r s : D) (hr : root r) :
    br (E r : M k) (H s) = -(b s r : k) • E r := by
  rw [br_E _ hr]
  apply M_ext
  · rw [rootAd_fst, cf_H, neg_zero, zero_smul, Prod.smul_fst]
    simp [E]
  · intro t ht
    rw [cf_rootAd _ _ ht, cf_H, pair_H, map_smul, cf_E _ _ ht]
    split <;> simp

lemma cf_br_E (s r : D) (hs : root s) (hr : root r) (x : M k) :
    cf s (br (E r) x) = sgn r (s-r) * cf (s-r) x + if s = r then -pair r x else 0 := by
  rw [br_E _ hr, cf_rootAd s r hs x]

lemma fst_br_E (r : D) (hr : root r) (x : M k) :
    (br (E r) x).1 = -cf (-r) x • (H r : M k).1 := by
  rw [br_E _ hr, rootAd_fst]

lemma pair_br_E (s r : D) (hr : root r) (x : M k) :
    pair s (br (E r) x) = -(b r s : k) * cf (-r) x := by
  rw [← pair_H, pair_apply, fst_br_E _ hr, pair_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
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

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

def sharp (x : M k) : Prop :=
  ∀ z : M k, ∃ c : k, br x (br z x) = c • x

def below (p : ℤ) (x : M k) : Prop :=
  (p < 0 → x.1 = 0) ∧ (∀ s : D, p < ht s → cf s x = 0)

lemma cf_root {x : M k} {s : D} (h : cf s x ≠ 0) : root s := by
  by_contra hn
  exact h (cf_nonroot _ hn _)

lemma cf_degree {x : M k} {s : D} {p : ℤ} (hx : below p x) (h : cf s x ≠ 0) :
    ht s ≤ p := le_of_not_gt fun ht => h (hx.2 _ ht)

lemma pair_zero {x : M k} (hf : x.1 = 0) (s : D) : pair s x = 0 := by
  simp [pair_apply, hf]

lemma proj_tor (s : D) (hs : root s) (i : Fin 8) (x : M k) :
    cf s (torAd i x) = (C s i : k) * cf s x := by
  rw [cf_apply s hs]
  change (C s i : k) * cf s x = _
  rw [cf_apply s hs]

lemma proj_br (s : D) (hs : root s) (x y : M k) :
    cf s (br x y) = pair s x * cf s y - cf s x * pair s y +
      ∑ r : R, cf r.1 x * (sgn r.1 (s-r.1) * cf (s-r.1) y) := by
  rw [br_apply]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
    map_smul, smul_eq_mul, proj_tor _ hs, cf_rootAd _ _ hs]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hterm : (∑ r : R, x.2 r * (if s = r.1 then -pair r.1 y else 0)) =
      -(cf s x * pair s y) := by
    rw [Finset.sum_eq_single (⟨s,hs⟩ : R)]
    · simp [cf_apply _ hs]
    · exact fun r _ hr => by rw [ite_eq_right (show s ≠ r.1 from fun h => hr
        (Subtype.ext h.symm)),mul_zero]
    · simp
  rw [hterm, pair_apply s x, Finset.sum_mul]
  have ht : (∑ i, x.1 i * ((C s i:k) * cf s y)) = ∑ i, (C s i:k) * x.1 i * cf s y :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [ht, sub_eq_add_neg, add_assoc, add_comm (-(cf s x * pair s y))]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [cf_apply _ r.2]

lemma proj_above {x y : M k} {p q : ℤ} (hx : below p x) (hy : below q y)
    (s : D) (hs : p+q < ht s) : cf s (br x y) = 0 := by
  by_cases h : root s
  · rw [proj_br _ h]
    have h1 : pair s x * cf s y = 0 := by
      by_cases hp : p < 0
      · rw [pair_zero (hx.1 hp), zero_mul]
      · rw [hy.2 s (by omega),mul_zero]
    have h2 : cf s x * pair s y = 0 := by
      by_cases hq : q < 0
      · rw [pair_zero (hy.1 hq),mul_zero]
      · rw [hx.2 s (by omega),zero_mul]
    rw [h1,h2,zero_sub,neg_zero,zero_add]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : p < ht r.1
    · rw [hx.2 _ hr,zero_mul]
    · rw [hy.2 _ (by rw [ht_sub]; omega),mul_zero,mul_zero]
  · exact cf_nonroot _ h _

lemma proj_H (r s : D) (x : M k) : cf s (br (H r) x) = (b r s:k) * cf s x := by
  by_cases hs : root s
  · simp only [br_H, map_sum, map_smul, smul_eq_mul, proj_tor _ hs, b, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, mul_assoc]
  · rw [cf_nonroot _ hs,cf_nonroot _ hs,mul_zero]

lemma below_H {p : ℤ} {x : M k} (hx : below p x) (r : D) : below p (br (H r) x) := by
  refine ⟨fun _ => ?_, fun s hs => by rw [proj_H, hx.2 _ hs, mul_zero]⟩
  simp [br_H, torAd, Prod.fst_sum]

lemma below_E {p : ℤ} {x : M k} (hx : below p x) {r : D} (hr : root r) :
    below (ht r + p) (br (E r) x) := by
  constructor
  · intro hn
    rw [fst_br_E r hr, hx.2 _ (by rw [ht_neg]; omega), neg_zero, zero_smul]
  · exact proj_above ⟨fun _ => rfl,fun s hs => by
        by_cases h : root s
        · rw [cf_E _ _ h,ite_eq_right (fun e => hs.ne (congrArg ht e.symm))]
        · exact cf_nonroot _ h _⟩ hx

lemma pair_exp (s : D) (x : M k) : pair s x = ∑ i, (s i:k) * pair (e i) x := by
  simp only [pair_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b_e_right, b, Int.cast_sum, Finset.sum_mul]
  simp only [Int.cast_mul, mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show C (e i) j = C (e j) i by rw [← b_e_left, b_e_right]]

lemma pair_sep {x : M k} (h : ∀ i, pair (e i) x = 0) : x.1 = 0 := by
  funext i
  have h0 : pair (weight i) x = 0 := by simp [pair_exp (weight i), h]
  have he (j : Fin 8) : C (weight i) j = e j i := by rw [← b_e_left, b_weight]
  simpa [pair_apply, he, e, ite_mul] using h0

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

lemma cross_zero {p q : ℤ} {x y : M k} (hx : below p x) (hy : below q y)
    (s : D) (hs : ht s = p + q) (h : p = 0 ∨ q = 0) :
    (∑ r : R, cf r.1 x * (sgn r.1 (s-r.1) * cf (s-r.1) y)) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases hx0 : cf r.1 x = 0
  · rw [hx0,zero_mul]
  by_cases hy0 : cf (s-r.1) y = 0
  · rw [hy0,mul_zero,mul_zero]
  have hx1 := cf_degree hx hx0
  have hy1 := cf_degree hy hy0
  have hn1 := ht_nonzero _ r.2
  have hn2 := ht_nonzero _ (cf_root hy0)
  rw [ht_sub] at hy1 hn2
  omega

lemma sharp_torus {x : M k} (he : sharp x)
    (hx : ∀ s, 0 < ht s → cf s x = 0) : x.1 = 0 := by
  apply pair_sep
  intro i
  let r := e i
  have hr := root_e i
  have hp : 0 < ht r := by rw [show r = e i from rfl, ht_e]; decide
  have hb : below 0 x := ⟨by intro hn; omega, hx⟩
  have hc := below_E hb hr
  obtain ⟨c,hh⟩ := he (E (e i))
  have h := congrArg (cf (e i)) hh
  rw [proj_br _ hr, cross_zero hb hc _ (by omega) (.inl rfl),
    cf_br_E _ _ hr hr,sub_self, cf_nonroot _ not_root_zero, ite_eq_left rfl, hx _ hp,
    map_smul,hx _ hp] at h
  change pair (e i) x = 0
  simpa using h

lemma sharp_pairs {x : M k} (he : sharp x) {r s : D} (hr : cf r x ≠ 0) (hs : cf s x ≠ 0)
    (hp : ht r = ht s) (hx : below (ht r) x) : (b r s:k) = 2 := by
  have harr := cf_root hr
  have ha := (root_neg_iff _).mpr harr
  have h0 : below 0 (br (E (-r)) x) := by
    simpa only [ht_neg, neg_add_cancel] using below_E hx ha
  obtain ⟨c,hh⟩ := he (E (-r))
  have hc (a : D) (ht' : ht a = ht r) (hr' : cf a x ≠ 0) :
      -(cf r x * (b r a : k)) = c := by
    have h := congrArg (cf a) hh
    rw [proj_br _ (cf_root hr'), cross_zero hx h0 _ (by omega) (.inr rfl),
      pair_br_E a _ ha, b_neg_left, Int.cast_neg, neg_neg, neg_neg, map_smul, smul_eq_mul] at h
    have hz : pair a x * cf a (br (E (-r)) x) = 0 := by
      have hn := ht_nonzero _ harr
      by_cases hneg : ht r < 0
      · rw [pair_zero (hx.1 hneg),zero_mul]
      · rw [h0.2 _ (by omega),mul_zero]
    rw [hz] at h
    apply mul_right_cancel₀ hr'
    linear_combination h
  apply mul_left_cancel₀ hr
  have h := (hc s hp.symm hs).trans (hc r rfl hr).symm
  rw [show b r r = 2 from harr, Int.cast_ofNat] at h
  exact neg_inj.mp h

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

lemma sharp_distinct [CharP k 3] {x : M k} (he : sharp x) {r s : D}
    (hr : cf r x ≠ 0) (hs : cf s x ≠ 0) (hp : ht r = ht s) (hx : below (ht r) x)
    (hne : r ≠ s) : b r s = -1 := by
  have ha := cf_root hr
  have hb := cf_root hs
  have hc := sharp_pairs he hr hs hp hx
  have h0 : r ≠ -s := by
    intro h
    have h1 := ht_nonzero _ ha
    rw [h,ht_neg] at hp h1
    omega
  have h1 := neg_one_le_b ha hb h0
  have h2 := b_le_one ha hb hne
  have hd : (3:ℤ) ∣ b r s - 2 := by
    apply (CharP.intCast_eq_zero_iff k 3 _).mp
    rw [Int.cast_sub,hc,Int.cast_ofNat,sub_self]
  omega

lemma distinguish (k : Type) [Field k] [CharP k 3] {r s : D} (hr : root r) (hs : root s)
    (hp : b r s = -1) : ∃ i : Fin 8, (r i : k) ≠ (s i : k) := by
  by_contra! h
  have hd : ∀ i, (3:ℤ) ∣ (r-s) i := by
    intro i
    apply (CharP.intCast_eq_zero_iff k 3 _).mp
    rw [Pi.sub_apply, Int.cast_sub,h,sub_self]
  choose w hw using hd
  have he : r-s = (3:ℤ) • w := funext hw
  have hb : b (r-s) (r-s) = 6 := by
    rw [b_sub_self,show b r r = 2 from hr,show b s s = 2 from hs,hp]
    decide
  rw [he, b_smul_left, b_smul_right] at hb
  omega

lemma peak_sign (r s : D) (h : b r s = -1) : (sgn s r : k) = -sgn r s := by
  rw [b_coc] at h
  unfold sgn
  split_ifs <;> first | omega | simp

lemma two_sum {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → k) (r s : ι) (h : r ≠ s)
    (h0 : ∀ t, t ≠ r → t ≠ s → f t = 0) : ∑ i, f i = f r + f s := by
  calc
    _ = ∑ i ∈ ({r,s} : Finset ι), f i :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
        h0 i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi))).symm
    _ = _ := by simp [h]

-- At maximal height, comparison against E(-r) identifies the pairing of
-- two supported roots with 2 in k. Distinct roots could therefore pair to
-- -1 in characteristic three. Testing against a separating Cartan element
-- at r+s rules this out, since only the ordered pairs (r,s),(s,r) contribute.
lemma peak_unique [CharP k 3] {x : M k} (he : sharp x) {r s : D}
    (hr : cf r x ≠ 0) (hs : cf s x ≠ 0) (hp : ht r = ht s) (hx : below (ht r) x) :
    r = s := by
  by_contra hne
  have ha := cf_root hr
  have hb := cf_root hs
  have hp0 := ht_nonzero r ha
  have hp1 := sharp_distinct he hr hs hp hx hne
  have hrs := (root_add_iff ha hb).mpr hp1
  obtain ⟨i,hi⟩ := distinguish k ha hb hp1
  let z := br (H (weight i)) x
  have hz : below (ht r) z := below_H hx _
  have hz' (a : D) : cf a z = (a i:k) * cf a x := by
    dsimp [z]
    rw [proj_H, b_symm, b_weight]
  obtain ⟨c,hc⟩ := he (H (weight i))
  have hproj : cf (r+s) (br x z) = 0 := by
    change br x z = _ at hc
    by_cases hneg : ht r < 0
    · have h := proj_above hx hz r (by omega)
      rw [hc,map_smul,smul_eq_mul] at h
      rw [hc,(mul_eq_zero.mp h).resolve_right hr, zero_smul,map_zero]
    · rw [hc,map_smul, hx.2 _ (by rw [ht_add]; omega),smul_zero]
  have htorus : pair (r+s) x * cf (r+s) z - cf (r+s) x * pair (r+s) z = 0 := by
    by_cases hneg : ht r < 0
    · rw [pair_zero (hx.1 hneg),pair_zero (hz.1 hneg),zero_mul,mul_zero,sub_zero]
    · have hgt : ht r < ht (r+s) := by rw [ht_add]; omega
      rw [hx.2 _ hgt,hz.2 _ hgt,zero_mul,mul_zero,sub_zero]
  rw [proj_br _ hrs,htorus,zero_add] at hproj
  let f : R → k := fun t => cf t.1 x * (sgn t.1 (r+s-t.1) * cf (r+s-t.1) z)
  have h0 : ∀ t : R, t ≠ ⟨r,ha⟩ → t ≠ ⟨s,hb⟩ → f t = 0 := by
    intro t htr hts
    dsimp only [f]
    by_cases h1 : cf t.1 x = 0
    · rw [h1,zero_mul]
    by_cases h2 : cf (r+s-t.1) z = 0
    · rw [h2,mul_zero,mul_zero]
    have h3 := cf_degree hx h1
    have h4 := cf_degree hz h2
    rw [ht_sub,ht_add] at h4
    have h5 := sharp_distinct he hr h1 (by omega) hx (fun heq => htr (Subtype.ext heq.symm))
    have h6 := sharp_distinct he hs h1 (by omega)
      (by rw [← hp]; exact hx) (fun heq => hts (Subtype.ext heq.symm))
    have h7 := (root_sub_iff hrs t.2).mp (cf_root h2)
    rw [b_add_left,h5,h6] at h7
    contradiction
  have hsum := two_sum f ⟨r,ha⟩ ⟨s,hb⟩ (fun h => hne (congrArg Subtype.val h)) h0
  change (∑ t, f t) = 0 at hproj
  rw [hsum] at hproj
  dsimp only [f] at hproj
  rw [add_sub_cancel_left,add_sub_cancel_right,hz',hz',peak_sign _ _ hp1] at hproj
  apply (mul_ne_zero (mul_ne_zero hr hs) (mul_ne_zero (sgn_ne k r s) (sub_ne_zero.mpr hi)))
  linear_combination -hproj

lemma peak_exists {x : M k} (he : sharp x) {s : D} (hs : cf s x ≠ 0) :
    ∃ r : D, cf r x ≠ 0 ∧ below (ht r) x := by
  classical
  let A := Finset.univ.filter (fun r : R => cf r.1 x ≠ 0)
  have hn : A.Nonempty := ⟨⟨s,cf_root hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image A (fun r => ht r.1) hn
  have hb (t : D) (h : ht r.1 < ht t) : cf t x = 0 := by
    by_contra hne
    exact h.not_ge (hmax ⟨t,cf_root hne⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
  exact ⟨r.1,(Finset.mem_filter.mp hr).2,fun h => sharp_torus he
    (fun t ht => hb t (h.trans ht)),hb⟩

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

def degreeOne (f : M k) : Prop := f.1 = 0 ∧ ∀ s, ht s ≠ -1 → cf s f = 0

lemma tor_proj (i : Fin 8) (x f : M k) : (br x f).1 i =
    ∑ t : R, cf t.1 x * (-cf (-t.1) f * (t.1 i : k)) := by
  simp only [br_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Prod.fst_add, Prod.fst_sum, Prod.smul_fst, rootAd_fst]
  have h (j : Fin 8) : (torAd j f).1 = 0 := rfl
  simp only [h, smul_zero, Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, H]
  exact Finset.sum_congr rfl (fun t _ => by rw [cf_apply _ t.2])

lemma peak_pair_nonpos [CharP k 3] {x f : M k} (he : sharp x) (hf : degreeOne f)
    (hxf : br x f = 0) {r : D} (hr : cf r x ≠ 0) (hx : below (ht r) x)
    (i : Fin 8) (hi : cf (-e i) f ≠ 0) : b r (e i) ≤ 0 := by
  have ha := cf_root hr
  have h0 := ht_nonzero _ ha
  let rt : R := ⟨r,ha⟩
  have hu (t : R) (hne : t ≠ rt) (ht : ht t.1 = ht r) : cf t.1 x = 0 := by
    by_contra ht'
    exact hne (Subtype.ext (peak_unique he hr ht' ht.symm hx).symm)
  by_cases hr0 : r = e i
  · have h1 : ht r = 1 := hr0 ▸ ht_e i
    have h := tor_proj i x f
    rw [hxf, Finset.sum_eq_single rt] at h
    · change (0:k) = cf r x * (-cf (-r) f * (r i:k)) at h
      rw [hr0,show e i i = 1 by simp [e], Int.cast_one, mul_one] at h
      exact False.elim (mul_ne_zero (hr0 ▸ hr) (neg_ne_zero.mpr hi) h.symm)
    · intro t _ hne
      by_cases ht : ht t.1 = ht r
      · rw [hu t hne ht, zero_mul]
      · rw [hf.2 _ (by rw [ht_neg]; omega), neg_zero, zero_mul, mul_zero]
    · simp
  by_contra! hpos
  have hr1 := b_le_one ha (root_e i) hr0
  have hsub := (root_sub_iff ha (root_e i)).mpr (show b r (e i) = 1 by omega)
  have h := proj_br _ hsub x f
  rw [hxf, map_zero, hf.2 (r-e i) (by rw [ht_sub,ht_e]; omega),
    pair_zero hf.1, mul_zero, mul_zero, sub_zero, zero_add, Finset.sum_eq_single rt] at h
  · change (0:k) = cf r x * (sgn r (r-e i-r) * cf (r-e i-r) f) at h
    rw [show r-e i-r = -e i by abel] at h
    exact mul_ne_zero hr (mul_ne_zero (sgn_ne k _ _) hi) h.symm
  · intro t _ hne
    by_cases ht : ht t.1 = ht r
    · rw [hu t hne ht,zero_mul]
    · rw [hf.2 _ (by rw [ht_sub,ht_sub,ht_e];omega),mul_zero,mul_zero]
  · simp

def within (S : Set (Fin 8)) (r : D) : Prop := ∀ i, i ∉ S → r i = 0

-- Commutation with the negative simple vector prevents the unique highest
-- component from being lowered along any active simple root. Pairing the
-- displacement r+δ with r then forces r=-δ by positive definiteness.
lemma flag_unique [CharP k 3] {x f : M k} {δ : D} {S : Set (Fin 8)}
    (hd : root δ) (hdpos : 0 ≤ δ) (he : sharp x) (hf : degreeOne f)
    (hS : ∀ i ∈ S, cf (-e i) f ≠ 0) (hxf : br x f = 0)
    (hsupp : ∀ r, cf r x ≠ 0 → -δ ≤ r ∧ within S (r+δ))
    (hd1 : cf (-δ) x = 1) : x = E (-δ) := by
  obtain ⟨r,hr,hx⟩ := peak_exists he (show cf (-δ) x ≠ 0 by rw [hd1]; exact one_ne_zero)
  have ha := cf_root hr
  have hb : b (r+δ) r ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i ∈ S
    · have hx' : 0 ≤ (r+δ) i := neg_le_iff_add_nonneg.mp (hsupp _ hr).1 i
      exact mul_nonpos_of_nonneg_of_nonpos hx' (by rw [← b_e_right]; exact peak_pair_nonpos he hf hxf hr hx _ (hS i hi))
    · rw [(hsupp _ hr).2 _ hi,zero_mul]
  have heq : r = -δ := by
    by_contra hr'
    have h := b_le_one ha ((root_neg_iff _).mpr hd) hr'
    rw [b_neg_right,b_symm] at h
    rw [b_add_left,show b r r = 2 from ha] at hb
    omega
  subst r
  have hneg : ht (-δ) < 0 := by rw [ht_neg]; exact neg_neg_of_pos (ht_pos δ hd hdpos)
  apply M_ext (hx.1 hneg)
  intro t htroot
  rw [cf_E _ _ htroot]
  split
  · rename_i h
    rw [h,hd1]
  · rename_i h
    by_contra hne
    have hle : ht (-δ) ≤ ht t := Finset.sum_le_sum (fun i _ => (hsupp t hne).1 i)
    exact h (peak_unique he hr hne (le_antisymm hle (cf_degree hx hne)) hx).symm

end StatDF
end

noncomputable section
namespace StatDF

lemma unit_nonneg (i : Fin 8) : 0 ≤ e i := by
  intro j
  change (0:ℤ) ≤ e i j
  unfold e; split <;> decide

lemma unit_degree {r : D} (hr : root r) (hh : ht r = 1) : ∃ i, r = e i := by
  have hp : 0 ≤ r := by
    rcases root_sign hr with h | h
    · have h1 := ht_pos (-r) ((root_neg_iff _).mpr hr) (neg_nonneg.mpr h)
      rw [ht_neg,hh] at h1
      omega
    · exact h
  have h0 : ∃ i, 0 < r i := by
    by_contra! h
    exact root_ne_zero hr (le_antisymm h hp)
  obtain ⟨i,hi⟩ := h0
  have hle : e i ≤ r := by
    intro j
    by_cases h : i = j
    · subst j
      simpa [e] using (show (1:ℤ) ≤ r i from hi)
    · rw [show e i j = 0 by simp [e,h]]; exact hp j
  refine ⟨i, ?_⟩
  funext j
  have h1 : (r-e i) j ≤ ht (r-e i) :=
    Finset.single_le_sum (fun l _ => sub_nonneg.mpr hle l) (Finset.mem_univ j)
  rw [ht_sub,hh,ht_e,Pi.sub_apply] at h1
  exact le_antisymm (sub_nonpos.mp (by simpa using h1)) (hle j)

lemma unit_degree_neg {r : D} (hr : root r) (hh : ht r = -1) : ∃ i, r = -e i := by
  obtain ⟨i,hi⟩ := unit_degree ((root_neg_iff _).mpr hr) (by rw [ht_neg,hh];decide)
  exact ⟨i,neg_eq_iff_eq_neg.mp hi⟩

structure dominant (S : Set (Fin 8)) (δ : D) : Prop where
  rt : root δ
  pos : 0 ≤ δ
  mem : within S δ
  top : ∀ r, root r → 0 ≤ r → within S r → ht r ≤ ht δ

lemma dominant.not_enlarge {S : Set (Fin 8)} {δ : D} (hd : dominant S δ)
    {i : Fin 8} (hi : i ∈ S) : ¬root (δ+e i) := by
  intro h
  have hx : within S (δ+e i) := by
    intro j hj
    have h1 : i ≠ j := fun e => hj (e ▸ hi)
    rw [Pi.add_apply, hd.mem j hj]; simp [e,h1]
  have ht' := hd.top _ h (add_nonneg hd.pos (unit_nonneg _)) hx
  rw [ht_add,ht_e] at ht'
  omega

lemma dominant.norm {S : Set (Fin 8)} {δ : D} (hd : dominant S δ)
    {i : Fin 8} (hi : i ∈ S) : 0 ≤ C δ i := by
  have hne : δ ≠ -e i := by
    intro h
    have := ht_pos _ hd.rt hd.pos
    rw [h,ht_neg,ht_e] at this
    omega
  have h1 := neg_one_le_b hd.rt (root_e i) hne
  have h2 := mt (root_add_iff hd.rt (root_e i)).mpr (hd.not_enlarge hi)
  rw [b_e_right] at h1 h2
  omega

def active {k : Type} [Field k] (a : I → D) (v : I → k) : Set (Fin 8) :=
  {j | ∃ i : I, v i ≠ 0 ∧ 0 < a i j}

variable {k : Type} [Field k] {a : I → D} {v : I → k}

lemma active_within (ha : ∀ i, root (a i) ∧ 0 ≤ a i) {i : I} (hi : v i ≠ 0) :
    within (active a v) (a i) := by
  intro j hj
  have hle : 0 ≤ a i j := (ha i).2 j
  exact le_antisymm (le_of_not_gt (fun h => hj ⟨i,hi,h⟩)) hle

lemma dominant_exists (ha : ∀ i, root (a i) ∧ 0 ≤ a i) {i : I} (hi : v i ≠ 0) :
    ∃ δ, dominant (active a v) δ := by
  classical
  let A := Finset.univ.filter (fun r : R => 0 ≤ r.1 ∧ within (active a v) r.1)
  have hn : A.Nonempty :=
    ⟨⟨a i,(ha i).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ha i).2,active_within ha hi⟩⟩
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image A (fun r => ht r.1) hn
  obtain ⟨hp,hw⟩ := (Finset.mem_filter.mp hr).2
  exact ⟨r.1, r.2,hp,hw,fun s hs hs0 hw' => hm ⟨s,hs⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs0,hw'⟩)⟩

lemma moved_exists (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    {δ : D} (hd : dominant (active a v) δ) : ∃ i, v i ≠ 0 ∧ 0 < b (a i) δ := by
  classical
  have hex : ∃ j ∈ active a v, 0 < C δ j := by
    by_contra! h
    have h1 : b δ δ ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : i ∈ active a v
      · exact mul_nonpos_of_nonneg_of_nonpos (hd.pos i) (h _ hi)
      · rw [hd.mem _ hi,zero_mul]
    rw [show b δ δ = 2 from hd.rt] at h1
    omega
  obtain ⟨j,⟨i,hv,hj⟩,hc⟩ := hex
  refine ⟨i,hv, lt_of_lt_of_le (mul_pos hj hc) ?_⟩
  apply Finset.single_le_sum (f := fun j => a i j * C δ j) _ (Finset.mem_univ j)
  intro l _
  by_cases hl : l ∈ active a v
  · exact mul_nonneg ((ha i).2 l) (hd.norm hl)
  · rw [active_within ha hv _ hl,zero_mul]

end StatDF
end

noncomputable section
namespace StatDF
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

lemma H_neg (r : D) : (H (-r) : M k) = -H r := by
  apply Prod.ext
  · funext i; simp [H]
  · simp [H]

lemma neg_ne {r : D} (hr : root r) : -r ≠ r := by
  intro h
  have hh := congrArg (b r) h
  rw [b_neg_right, show b r r = 2 from hr] at hh
  omega

lemma no_double {r : D} (hr : root r) : ¬root (r+r) := by
  rw [root_add_iff hr hr, show b r r = 2 from hr]
  decide

lemma br_E_same {r : D} (hr : root r) : br (E r : M k) (E r) = 0 := by
  rw [br_EE _ _ hr hr, ite_eq_right (Ne.symm (neg_ne hr)), E_nonroot _ (no_double hr), smul_zero]

lemma cf_E_neg {r : D} (hr : root r) : cf (-r) (E r : M k) = 0 := by
  rw [cf_E _ _ ((root_neg_iff _).mpr hr), ite_eq_right (neg_ne hr)]


lemma sgn_swap (r s : D) (h : b r s = -1) : (sgn r s : k) = -sgn s r := by
  rw [b_coc] at h
  unfold sgn
  split_ifs <;> first | omega | simp

lemma br_skew (x y : M k) : br x y = -br y x := by
  have he (r s : D) (hr : root r) (hs : root s) :
      br (E r : M k) (E s) = -br (E s) (E r) := by
    rw [br_EE _ _ hr hs, br_EE _ _ hs hr]
    by_cases h : s = -r
    · simp [h, H_neg]
    · have h' : r ≠ -s := by
        intro hh
        exact h (by rw [hh, neg_neg])
      rw [ite_eq_right h, ite_eq_right h', add_comm s r]
      by_cases hh : root (r+s)
      · rw [sgn_swap _ _ ((root_add_iff hr hs).mp hh), neg_smul]
      · simp [E_nonroot _ hh]
  have ah (r : D) (z : M k) : br (H r) z = -br z (H r) := by
    refine testM (fun y : M k => br (H r) y = -br y (H r)) ?_ ?_ ?_ ?_ z
    · intro t; rw [br_HH, br_HH, neg_zero]
    · intro t ht; rw [br_HE _ _ ht, br_EH _ _ ht, neg_smul, neg_neg]
    · intro u v hu hv; simp [hu, hv, add_comm]
    · intro c u hu; simp [hu]
  refine testM (fun z : M k => br z y = -br y z) (fun r => ah _ _) ?_ ?_ ?_ x
  · intro r hr
    refine testM (fun z : M k => br (E r) z = -br z (E r))
      (fun t => by rw [ah t, neg_neg]) (fun t ht => he _ _ hr ht) ?_ ?_ y
    · intro u v hu hv; simp [hu, hv, add_comm]
    · intro c u hu; simp [hu]
  · intro u v hu hv; simp [hu, hv, add_comm]
  · intro c u hu; simp [hu]

lemma br_sq (r : D) (hr : root r) (x : M k) :
    br (E r) (br (E r) x) = (2 * cf (-r) x) • E r := by
  refine testM (fun y : M k => br (E r) (br (E r) y) = (2 * cf (-r) y) • E r)
    ?_ ?_ ?_ ?_ x
  · intro s
    rw [br_EH _ _ hr, map_smul, br_E_same hr, cf_H]
    simp
  · intro s hs
    rw [br_EE _ _ hr hs, cf_E _ _ ((root_neg_iff _).mpr hr)]
    by_cases he : s = -r
    · rw [ite_eq_left he, ite_eq_left he.symm, map_neg, br_EH _ _ hr,
        show b r r = 2 from hr, neg_smul, neg_neg, mul_one]
      norm_num
    rw [ite_eq_right he, ite_eq_right (Ne.symm he), mul_zero, zero_smul, map_smul]
    by_cases hh : root (r+s)
    · have hb := (root_add_iff hr hs).mp hh
      have hb' : b r (r+s) = 1 := by
        rw [b_add_right, show b r r = 2 from hr, hb]; decide
      have hd : r+s ≠ -r := by
        intro ha
        rw [ha, b_neg_right, show b r r = 2 from hr] at hb'
        omega
      have hn : ¬ root (r+(r+s)) := by rw [root_add_iff hr hh, hb']; decide
      rw [br_EE _ _ hr hh, ite_eq_right hd, E_nonroot _ hn, smul_zero, smul_zero]
    · rw [E_nonroot _ hh, map_zero, smul_zero]
  · intro u v hu hv
    rw [map_add, map_add, hu, hv, map_add, mul_add, add_smul]
  · intro c u hu
    rw [map_smul, map_smul, hu, map_smul, smul_eq_mul, smul_smul, mul_left_comm]

lemma extr_E (r : D) (hr : root r) (x : M k) : ∃ c : k, br (E r) (br (E r) x) = c • E r :=
  ⟨_, br_sq r hr x⟩

lemma cf_neg_br (r : D) (hr : root r) (x : M k) : cf (-r) (br (E r) x) = 0 := by
  have hn : ¬ root (-r-r) := by
    rw [sub_eq_add_neg, ← neg_add, root_neg_iff]
    exact no_double hr
  rw [cf_br_E _ _ ((root_neg_iff _).mpr hr) hr, cf_nonroot _ hn, ite_eq_right (neg_ne hr)]
  simp

lemma T_neg (r : D) (hr : root r) (z : k) (x : M k) : T r (-z) (T r z x) = x := by
  rw [T_apply, T_apply]
  simp only [map_add, map_smul, br_sq _ hr, cf_E_neg hr, br_E_same hr, cf_neg_br _ hr,
    smul_zero, add_zero]
  module

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

def parity (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

def weightJac (x y : ℤ) : ℤ := if x = -2 then -y else if x = -1 then 1 else 0

set_option maxHeartbeats 4000000 in
lemma signedSum {x y z : ℤ} (hx : -2 ≤ x) (hy : -2 ≤ y) (hz : -2 ≤ z)
    (hs : x+y+z = -2) :
    parity z * weightJac x y + parity x * weightJac y z + parity y * weightJac z x = 0 := by
  have h : x ≤ 2 := by omega
  have h' : y ≤ 2 := by omega
  obtain rfl : z = -2 - x - y := by omega
  interval_cases x <;> interval_cases y <;> first | omega | decide

lemma coc_sum (r s t : D) : coc r (s+t) = coc r s + coc r t := by
  simp only [coc, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

lemma eps_sum (r s t : D) : (sgn r (s+t) : k) = sgn r s * sgn r t := by
  unfold sgn
  rw [coc_sum]
  split_ifs <;> first | omega | simp

lemma eps_zero (r : D) : (sgn r 0 : k) = 1 := by simp [sgn, coc]
lemma eps_neg (r s : D) : (sgn r (-s) : k) = sgn r s := by
  have h : coc r (-s) = -coc r s := by
    have he := coc_sum r s (-s)
    rw [add_neg_cancel, show coc r 0 = 0 by simp [coc]] at he
    omega
  unfold sgn
  rw [h]
  split_ifs <;> first | omega | rfl

lemma eps_swap (r s : D) :
    (sgn r s : k) = sgn s r * (parity (b s r) : k) := by
  rw [b_coc]
  unfold sgn parity
  split_ifs <;> first | omega | simp

lemma jacLower {r s : D} (hr : root r) (hs : root s) : -2 ≤ b r s := by
  have h := b_nonneg (r+s)
  unfold root at hr hs
  rw [b_add_self, hr, hs] at h
  omega

variable {r s t d : D}

lemma jacEntry (hr : root r) (hs : root s) (ht : root t) (he : r+(s+t) = d) :
    br (E r : M k) (br (E s) (E t)) =
      if d = 0 then -(sgn s t : k) • H r else
      (sgn s t * sgn r (s+t) * (weightJac (b s t) (b r s) : k)) • E d := by
  rw [br_EE _ _ hs ht]
  by_cases h0 : d = 0
  · have he' : s+t = -r := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact he.trans h0
    have hne : t ≠ -s := by
      intro hh
      exact root_ne_zero hr (by simpa [hh] using he.trans h0)
    rw [ite_eq_left h0, ite_eq_right hne, he', map_smul, br_EE _ _ hr ((root_neg_iff r).mpr hr),
      ite_eq_left rfl, neg_smul, smul_neg]
  rw [ite_eq_right h0, weightJac]
  by_cases hop : t = -s
  · have hd : d = r := by simpa [hop] using he.symm
    have hb : b s t = -2 := by rw [hop, b_neg_right, show b s s = 2 from hs]
    have hss : (sgn s s : k) = -1 := by rw [sgn, (root_iff _).mp hs]; norm_num
    rw [ite_eq_left hop, map_neg, br_EH _ _ hr, ite_eq_left hb, hd, b_symm s r,
      hop, eps_neg, hss, add_neg_cancel, eps_zero, Int.cast_neg, neg_smul]
    simp
  have hb : b s t ≠ -2 := by
    have hl := neg_one_le_b ht hs hop
    rw [b_symm t s] at hl
    omega
  rw [ite_eq_right hop, ite_eq_right hb, map_smul]
  by_cases hst : root (s+t)
  · have hm : s+t ≠ -r := by
      intro hh
      exact h0 (by rw [← he, hh, add_neg_cancel])
    rw [br_EE _ _ hr hst, ite_eq_right hm, he,
      ite_eq_left ((root_add_iff hs ht).mp hst), Int.cast_one, mul_one, smul_smul]
  · rw [E_nonroot _ hst, map_zero, ite_eq_right (mt (root_add_iff hs ht).mpr hst),
      Int.cast_zero, mul_zero, zero_smul, smul_zero]

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k] {r s t d : D}

private lemma cycSign (hr : root r) (hs : root s) (ht : root t)
    (he : r+(s+t) = 0) : (sgn s t : k) = sgn r s := by
  have ht' : t = -(r+s) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, add_assoc]
    exact he
  have h : root (r+s) := (root_neg_iff _).mp (ht' ▸ ht)
  have hss : (sgn s s : k) = -1 := by rw [sgn, (root_iff _).mp hs]; norm_num
  rw [ht', eps_neg, eps_sum, hss, sgn_swap r s ((root_add_iff hr hs).mp h)]
  simp

private lemma jac_roots (hr : root r) (hs : root s) (ht : root t) :
    br (E r : M k) (br (E s) (E t)) + br (E s) (br (E t) (E r)) +
      br (E t) (br (E r) (E s)) = 0 := by
  let d := r+(s+t)
  have h1 : r+(s+t) = d := rfl
  have h2 : t+(r+s) = d := by unfold d; abel
  have h3 : s+(t+r) = d := by unfold d; abel
  rw [jacEntry hr hs ht h1, jacEntry hs ht hr h3, jacEntry ht hr hs h2]
  by_cases hd : d = 0
  · rw [ite_eq_left hd, ite_eq_left hd, ite_eq_left hd, cycSign hs ht hr (h3.trans hd),
      cycSign hr hs ht (h1.trans hd), ← smul_add, ← smul_add]
    have hh : (H r : M k) + H s + H t = 0 := by
      apply Prod.ext
      · funext i
        have hh := congrFun (h1.trans hd) i
        simp only [Pi.add_apply, Pi.zero_apply] at hh
        simp only [H, Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply,
          (add_assoc), ← Int.cast_add, hh, Int.cast_zero]
      · simp [H]
    rw [hh, smul_zero]
  rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right hd]
  by_cases hh : root d
  · have hb : b s t + b r s + b t r = -2 := by
      unfold root at hr hs ht hh
      rw [← h1, b_add_self, b_add_right, b_add_self, hr, hs, ht, b_symm r t] at hh
      omega
    have hc : (parity (b t r) : k) * (weightJac (b s t) (b r s) : k) +
        (parity (b s t) : k) * (weightJac (b r s) (b t r) : k) +
        (parity (b r s) : k) * (weightJac (b t r) (b s t) : k) = 0 := by
      simp only [← Int.cast_mul, ← Int.cast_add]
      rw [signedSum (jacLower hs ht) (jacLower hr hs) (jacLower ht hr) hb, Int.cast_zero]
    rw [← add_smul, ← add_smul, eps_sum, eps_sum, eps_sum, eps_swap r t, eps_swap s r,
      eps_swap t s]
    suffices h :
        (sgn s t : k) * (sgn r s * (sgn t r * (parity (b t r) : k))) *
            (weightJac (b s t) (b r s) : k) +
          sgn t r * (sgn s t * (sgn r s * (parity (b r s) : k))) *
            (weightJac (b t r) (b s t) : k) +
          sgn r s * (sgn t r * (sgn s t * (parity (b s t) : k))) *
            (weightJac (b r s) (b t r) : k) = 0 by rw [h, zero_smul]
    linear_combination sgn s t * sgn r s * sgn t r * hc
  · rw [E_nonroot _ hh, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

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

private lemma jj_HH (r s : D) (z : M k) : jj (H r) (H s) z = 0 := by
  rw [jj_rot, jj_rot]
  apply jj_test
  · intro t; simp only [jj, br_HH, map_zero, zero_add]
  · intro t ht
    simp only [jj, br_HH, map_zero, br_EH _ _ ht, br_HE _ _ ht, map_smul, smul_smul]
    module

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
      rw [br_EH _ _ ht, br_HE _ _ hs, map_smul, map_smul, br_skew (E t) (E s)]
      rw [br_EE _ _ hs ht]
      by_cases h : t = -s
      · simp only [h, ite_true, b_neg_right, Int.cast_neg, map_neg, br_HH]
        module
      · rw [ite_eq_right h, map_smul]
        by_cases hst : root (s+t)
        · rw [br_HE _ _ hst, b_add_right, Int.cast_add]
          module
        · rw [E_nonroot _ hst, map_zero]
          simp

lemma br_jac (x y z : M k) : br x (br y z) = br (br x y) z + br y (br x z) := by
  have hc : jj x y z = 0 := by
    refine jj_test y z (fun r => jj_H _ _ _) ?_ x
    intro r hr
    rw [jj_rot]
    refine jj_test _ _ (fun s => jj_H _ _ _) ?_ y
    intro s hs
    rw [jj_rot]
    refine jj_test _ _ (fun t => jj_H _ _ _) ?_ z
    intro t ht
    rw [jj_rot]
    exact jac_roots hr hs ht
  rw [jj, add_assoc, br_skew z x, br_skew z (br x y), map_neg] at hc
  exact (eq_neg_of_add_eq_zero_left hc).trans (by abel)

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k] [CharP k 3]

lemma br_second (r : D) (hr : root r) (x y : M k) :
    cf (-r) (br x y) • E r =
      cf (-r) x • br (E r) y + br (br (E r) x) (br (E r) y) +
        cf (-r) y • br x (E r) := by
  have h2 : (2 : k) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)
    simpa using h
  apply smul_right_injective _ h2
  have hh := br_sq r hr (br x y)
  rw [br_jac (E r) x y, map_add, br_jac (E r) (br (E r) x) y,
    br_jac (E r) x (br (E r) y), br_sq _ hr, br_sq _ hr, map_smul, map_smul,
    LinearMap.smul_apply] at hh
  dsimp only
  rw [smul_smul, ← hh]
  module

set_option maxHeartbeats 1000000 in
lemma br_T (r : D) (hr : root r) (z : k) (x y : M k) :
    br (T r z x) (T r z y) = T r z (br x y) := by
  rw [T_apply, T_apply, T_apply, mul_smul (z^2) (cf (-r) (br x y)), br_second _ hr,
    br_jac (E r) x y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    br_E_same hr, br_skew (br (E r) x) (E r), br_sq _ hr]
  module

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

def restrictM (S : Set (Fin 8)) (x : M k) : M k := by
  classical
  exact (0, fun r => if within S r.1 then x.2 r else 0)

lemma cf_supp {S : Set (Fin 8)} {t : D} (hw : within S t) (x : M k) :
    cf t (restrictM S x) = cf t x := by
  by_cases ht : root t
  · rw [cf_apply _ ht, cf_apply _ ht]
    exact ite_eq_left hw
  · rw [cf_nonroot _ ht, cf_nonroot _ ht]

lemma cf_nsupp {S : Set (Fin 8)} {t : D} (hw : ¬within S t) (x : M k) :
    cf t (restrictM S x) = 0 := by
  by_cases ht : root t
  · rw [cf_apply _ ht]
    exact ite_eq_right hw
  · exact cf_nonroot _ ht _

lemma deg_restrict (S : Set (Fin 8)) {x : M k} (hx : degreeOne x) : degreeOne (restrictM S x) := by
  refine ⟨rfl,fun t ht => ?_⟩
  by_cases hw : within S t
  · rw [cf_supp hw, hx.2 _ ht]
  · exact cf_nsupp hw x

lemma supp_simple (S : Set (Fin 8)) (i : Fin 8) : within S (-e i) ↔ i ∈ S := by
  constructor
  · intro h
    by_contra hi
    have := h i hi
    simp [e] at this
  · intro h j hj
    have hn : i ≠ j := fun heq => hj (heq ▸ h)
    simp [e,hn]

lemma tor_fix {x : M k} (hx : degreeOne x) {S : Set (Fin 8)} {r : D}
    (hr : root r) (hp : 0 ≤ r) (hw : within S r) (c : k) :
    T r c (x - restrictM S x) = x - restrictM S x := by
  let z := x - restrictM S x
  have hz : degreeOne z := ⟨by rw [show z = x - restrictM S x from rfl,Prod.fst_sub,hx.1,
    (deg_restrict S hx).1, sub_zero], fun t ht => by
      rw [show z = x - restrictM S x from rfl,map_sub,hx.2 t ht,(deg_restrict S hx).2 t ht,sub_zero]⟩
  have hzero (t : D) (ht : within S t) : cf t z = 0 := by
    dsimp [z]
    rw [map_sub,cf_supp ht, sub_self]
  have hnr := hzero (-r) (fun i hi => by rw [Pi.neg_apply, hw _ hi,neg_zero])
  have hbr : br (E r) z = 0 := by
    apply M_ext
    · rw [fst_br_E _ hr, hnr,neg_zero,zero_smul]
      rfl
    · intro s hs
      have hs0 : cf (s-r) z = 0 := by
        by_contra hn
        obtain ⟨i,hi⟩ := unit_degree_neg (cf_root hn) (by
          by_contra hh; exact hn (hz.2 _ hh))
        by_cases hh : i ∈ S
        · exact hn (hzero _ (hi ▸ (supp_simple _ _).mpr hh))
        · have hsi := congrFun hi i
          rw [Pi.sub_apply,hw _ hh,Pi.neg_apply,show e i i = 1 by simp [e]] at hsi
          rcases root_sign hs with h1 | h1
          · have hh0 : ht s ≤ 0 := by
              have := ht_pos (-s) ((root_neg_iff _).mpr hs) (neg_nonneg.mpr h1)
              rw [ht_neg] at this; omega
            have he := congrArg ht hi
            rw [ht_sub,ht_neg,ht_e] at he
            have hph := ht_pos _ hr hp
            have hnn := ht_nonzero _ hs
            omega
          · have h0 : 0 ≤ s i := h1 i
            omega
      rw [cf_br_E _ _ hs hr,hs0,pair_zero hz.1,map_zero]
      simp
  change T r c z = z
  rw [T_apply,hbr,hnr,mul_zero,zero_smul,smul_zero,add_zero,add_zero]

lemma lowest_comm {δ : D} {S : Set (Fin 8)} (hd : dominant S δ)
    {x : M k} (hx : degreeOne x) : br (E (-δ)) (restrictM S x) = 0 := by
  have hr := (root_neg_iff _).mpr hd.rt
  have hf := deg_restrict S hx
  apply M_ext
  · rw [fst_br_E _ hr,neg_neg,hf.2 _ (by have := ht_pos _ hd.rt hd.pos; omega),neg_zero,zero_smul]
    rfl
  · intro r hr'
    have hh : cf (r- -δ) (restrictM S x) = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := unit_degree_neg (cf_root hn) (by
        by_contra he; exact hn (hf.2 _ he))
      have hi' : i ∈ S := by
        by_contra h
        exact hn (cf_nsupp (t := r- -δ) (by rw [hi]; exact mt (supp_simple S i).mp h) x)
      apply hd.not_enlarge hi'
      have h1 : δ + e i = -r := by
        apply neg_injective
        rw [neg_neg]
        calc
          _ = -e i + -δ := by abel
          _ = r := by rw [← hi]; abel
      rw [h1,root_neg_iff]; exact hr'
    rw [cf_br_E _ _ hr' hr,hh,pair_zero hf.1,map_zero]
    simp

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k]

def trim (x : W k) : M k := (x.1, fun r => x.2 r.1)

lemma cf_trim (r : D) (hr : root r) (x : W k) : cf r (trim x) = x.2 r :=
  cf_apply _ hr _

lemma trim_step (r : D) (hr : root r) (c : k) (x : W k) :
    trim (step x r c) = T r c (trim x) := by
  rw [T_apply]
  have hnr := (root_neg_iff _).mpr hr
  apply M_ext
  · funext i
    simp only [Prod.fst_add,Prod.smul_fst,fst_br_E _ hr,cf_trim _ hnr,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    change x.1 i - c * (r i : k) * x.2 (-r) =
      x.1 i + c * (-(x.2 (-r)) * (r i : k)) + _ * 0
    ring
  · intro s hs
    rw [cf_trim _ hs, map_add, map_add, map_smul, map_smul, cf_E _ _ hs,
      cf_br_E _ _ hs hr, cf_trim _ hs, cf_trim _ hnr, pair_apply]
    have hpair : (∑ i, (C r i : k) * (trim x).1 i) = ∑ i, (C r i : k) * x.1 i := rfl
    rw [hpair]
    simp only [step, ← b_coc, b_e_right, smul_eq_mul]
    simp only [← root_iff, hs, ite_true]
    by_cases hz : root (s-r)
    · rw [cf_trim _ hz,ite_eq_left hz]
      unfold sgn
      split_ifs <;> ring
    · rw [cf_nonroot _ hz,ite_eq_right hz]
      split_ifs <;> ring

def run (a : I → D) (v : I → k) (L : List I) (x : M k) : M k :=
  L.foldl (fun y i => T (a i) (v i) y) x

lemma run_nil (a : I → D) (v : I → k) (x : M k) : run a v [] x = x := rfl

lemma run_snoc (a : I → D) (v : I → k) (L : List I) (x : M k) (i : I) :
    run a v (L ++ [i]) x = T (a i) (v i) (run a v L x) := by
  rw [run,List.foldl_append]
  rfl

lemma run_trim (a : I → D) (v : I → k) (x : W k) (ha : ∀ i, root (a i) ∧ 0 ≤ a i) :
    run a v (List.finRange 120) (trim x) = trim (word a v x) := by
  unfold word
  generalize List.finRange 120 = L
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L i ih =>
    rw [run_snoc,ih,List.foldl_append,List.foldl_cons,List.foldl_nil,trim_step _ (ha i).1]

lemma zero_T (r : D) (x : M k) : T r 0 x = x := by simp [T_apply]

lemma run_restrict (a : I → D) (v : I → k) (L : List I) (x : M k)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hx : degreeOne x) (he : run a v L x = x) :
    run a v L (restrictM (active a v) x) = restrictM (active a v) x := by
  let z := restrictM (active a v) x
  have h : run a v L x - run a v L z = x-z := by
    clear he
    induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L i ih =>
      rw [run_snoc,run_snoc,← map_sub,ih]
      by_cases h0 : v i = 0
      · rw [h0,zero_T]
      · exact tor_fix hx (ha i).1 (ha i).2 (active_within ha h0) _
  rw [he] at h
  exact sub_right_injective h

lemma sharp_E (r : D) (hr : root r) : sharp (E r : M k) := by
  intro y
  obtain ⟨c,hc⟩ := extr_E r hr y
  exact ⟨-c,by rw [br_skew y,map_neg,hc,neg_smul]⟩

variable [CharP k 3]

lemma sharp_T {x : M k} (hx : sharp x) (r : D) (hr : root r) (v : k) :
    sharp (T r v x) := by
  intro y
  obtain ⟨c,hc⟩ := hx (T r (-v) y)
  have hv : T r v (T r (-v) y) = y := by simpa only [neg_neg] using T_neg r hr (-v) y
  refine ⟨c, ?_⟩
  calc
    _ = br (T r v x) (br (T r v (T r (-v) y)) (T r v x)) := by rw [hv]
    _ = _ := by rw [br_T _ hr,br_T _ hr,hc,map_smul]

lemma sharp_run (a : I → D) (v : I → k) (L : List I) (x : M k)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hx : sharp x) : sharp (run a v L x) := by
  induction L using List.reverseRecOn with
  | nil => exact hx
  | append_singleton L i ih =>
    rw [run_snoc]
    exact sharp_T ih _ (ha i).1 _

lemma run_comm (a : I → D) (v : I → k) (L : List I) (x y : M k)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hx : br x y = 0) :
    br (run a v L x) (run a v L y) = 0 := by
  induction L using List.reverseRecOn with
  | nil => exact hx
  | append_singleton L i ih => rw [run_snoc,run_snoc,br_T _ (ha i).1,ih,map_zero]

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k] {a : I → D} {v : I → k} {S : Set (Fin 8)} {δ : D}

def slopeSpace (S : Set (Fin 8)) (δ : D) (x : M k) : Prop :=
  (∀ r, cf r x ≠ 0 → -δ ≤ r ∧ within S (r+δ)) ∧ cf (-δ) x = 1

lemma slope_nil (hd : dominant S δ) : slopeSpace S δ (E (-δ) : M k) := by
  constructor
  · intro r hr
    have ha := cf_root hr
    rw [cf_E _ _ ha] at hr
    by_cases h : r = -δ
    · subst r
      exact ⟨le_rfl,fun i _ => by simp⟩
    · exact False.elim (hr (ite_eq_right h))
  · rw [cf_E _ _ ((root_neg_iff _).mpr hd.rt),ite_eq_left rfl]

lemma step_cf {r s : D} (hr : root r) (hs : root s) (h : s ≠ r) (x : M k) (c : k) :
    cf s (T r c x) = cf s x + c * (sgn r (s-r) * cf (s-r) x) := by
  simp only [T_apply,map_add,map_smul,smul_eq_mul,cf_E _ _ hs,cf_br_E _ _ hs hr,
    ite_eq_right h,add_zero,mul_zero]

lemma slope_one (hd : dominant S δ) {x : M k} (hx : slopeSpace S δ x)
    {r : D} (hr : root r) (hp : 0 ≤ r) (hrw : within S r) (c : k) :
    slopeSpace S δ (T r c x) := by
  constructor
  · intro s hs
    by_cases h : s = r
    · subst s
      exact ⟨le_trans (neg_nonpos.mpr hd.pos) hp,fun i hi => by
        rw [Pi.add_apply,hrw _ hi,hd.mem _ hi,add_zero]⟩
    have hs' := cf_root hs
    by_cases h0 : cf s x = 0
    · have hs0 : cf (s-r) x ≠ 0 := by
        intro h1
        apply hs
        rw [step_cf hr hs' h,h0,h1,mul_zero,mul_zero,add_zero]
      obtain ⟨hge,hm⟩ := hx.1 _ hs0
      exact ⟨hge.trans (sub_le_self _ hp), fun i hi => by
        have hab := hm i hi
        rw [Pi.add_apply, Pi.sub_apply, hrw _ hi, sub_zero] at hab
        rw [Pi.add_apply, hab]⟩
    · exact hx.1 _ h0
  · have hn : -δ ≠ r := by
      intro hh
      have h0 := ht_pos _ hr hp
      have h1 := ht_pos _ hd.rt hd.pos
      rw [← hh,ht_neg] at h0
      omega
    have hzero : cf (-δ-r) x = 0 := by
      by_contra h
      have hle := (hx.1 _ h).1
      have hhi : ht (-δ) ≤ ht (-δ-r) := Finset.sum_le_sum (fun i _ => hle i)
      rw [ht_sub] at hhi
      have h1 := ht_pos _ hr hp
      omega
    rw [step_cf hr ((root_neg_iff _).mpr hd.rt) hn, hx.2, hzero, mul_zero,mul_zero,add_zero]

lemma slope_run (hd : dominant (active a v) δ) (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    (L : List I) : slopeSpace (active a v) δ (run a v L (E (-δ))) := by
  induction L using List.reverseRecOn with
  | nil => exact slope_nil hd
  | append_singleton L i ih =>
    rw [run_snoc]
    by_cases h0 : v i = 0
    · rw [h0,zero_T]; exact ih
    · exact slope_one hd ih (ha i).1 (ha i).2 (active_within ha h0) _

lemma fixes_low [CharP k 3] (hd : dominant (active a v) δ) (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    (y : W k) (hy : seed y) (h : same (word a v y) y) :
    run a v (List.finRange 120) (E (-δ)) = E (-δ) := by
  let L := List.finRange 120
  let x := trim y
  have hx : degreeOne x := by
    refine ⟨hy.1,fun t ht => ?_⟩
    by_cases ht' : root t
    · exact (cf_trim _ ht' y).trans (hy.2.1 _ ht' ht)
    · exact cf_nonroot _ ht' _
  have hs : run a v L x = x := by
    rw [show L = List.finRange 120 from rfl,show x = trim y from rfl,run_trim _ _ _ ha]
    apply M_ext h.1
    intro r hr
    rw [cf_trim _ hr,cf_trim _ hr,h.2 _ hr]
  have hres := run_restrict a v L x ha hx hs
  have hbr := run_comm a v L (E (-δ)) _ ha (lowest_comm hd hx)
  rw [hres] at hbr
  have hsharp := sharp_run a v L _ ha (sharp_E _ ((root_neg_iff _).mpr hd.rt))
  have hsp := slope_run hd ha L
  refine flag_unique hd.rt hd.pos hsharp (deg_restrict _ hx) ?_ hbr hsp.1 hsp.2
  intro i hi
  rw [cf_supp ((supp_simple _ _).mpr hi),cf_trim _ ((root_neg_iff _).mpr (root_e i))]
  exact hy.2.2 i

end StatDF
end

noncomputable section
namespace StatDF
variable {k : Type} [Field k] {a : I → D} {v : I → k} {δ : D} {p : ℤ}

def front (δ : D) (p : ℤ) (x : M k) : Prop :=
  ∀ s, ht s < p → cf s x = cf s (E (-δ))

lemma front_step {x : M k} (hx : front δ p x) (hp : p ≤ 0) (hd : root δ)
    {r : D} (hr : root r) (hr0 : 0 ≤ r) (c : k) (hm : c ≠ 0 → 0 < b r δ → p ≤ ht r - ht δ) :
    front δ p (T r c x) := by
  intro s hs
  by_cases h : root s
  · have h1 := ht_pos _ hr hr0
    have hne : s ≠ r := fun he => by rw [he] at hs; omega
    by_cases hc : c = 0
    · rw [hc,zero_T,hx s hs]
    rw [step_cf hr h hne,hx (s-r) (by rw [ht_sub]; omega),hx _ hs]
    have heq : cf (s-r) (E (-δ) : M k) = 0 := by
      by_cases h2 : root (s-r)
      · rw [cf_E _ _ h2]
        apply ite_eq_right
        intro h3
        have he : s = r-δ := by rw [sub_eq_iff_eq_add] at h3; rw [h3]; abel
        have hb := (root_sub_iff hr hd).mp (he ▸ h)
        have h4 := hm hc (by omega)
        rw [he,ht_sub] at hs
        omega
      · exact cf_nonroot _ h2 _
    rw [heq,mul_zero,mul_zero,add_zero]
  · rw [cf_nonroot _ h,cf_nonroot _ h]

lemma front_pair (x : M k) (r s : D) (hr : root r) (c : k) :
    pair s (T r c x) = pair s x + c * (-(b r s : k) * cf (-r) x) := by
  rw [T_apply,map_add,map_add,map_smul,map_smul,pair_br_E _ _ hr,pair_E,smul_zero,add_zero]
  rfl

-- The smallest moving height is detected either on the root a j-δ, or,
-- when a j=δ, by the Cartan functional associated to δ.
lemma detect_front [CharP k 3] (hd : root δ) (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    (hi : Function.Injective a) (j : I) (hv : v j ≠ 0) (hb : 0 < b (a j) δ)
    (hp : ht (a j) - ht δ ≤ 0) :
    ∃ (Q : M k → k) (d : k), d ≠ 0 ∧
      ∀ i (x : M k), front δ (ht (a j) - ht δ) x →
        Q (T (a i) (v i) x) = Q x + if i=j then d else 0 := by
  by_cases hj : a j = δ
  · have h2 : (2:k) ≠ 0 := by
      intro h
      have hd' : (3:ℕ) ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp (by simpa only [Nat.cast_ofNat] using h)
      omega
    refine ⟨pair δ, v j * (-(2:k)),mul_ne_zero hv (neg_ne_zero.mpr h2),?_⟩
    intro i x hx
    have hlow : ht (-a i) < ht (a j) - ht δ := by
      have := ht_pos _ (ha i).1 (ha i).2
      rw [hj,ht_neg]
      omega
    rw [front_pair _ _ _ (ha i).1, hx _ hlow, cf_E _ _ ((root_neg_iff _).mpr (ha i).1)]
    by_cases he : i = j
    · subst i
      rw [hj,show b δ δ = 2 from hd]
      simp
    · have hn : -a i ≠ -δ := fun h => he (hi ((neg_inj.mp h).trans hj.symm))
      simp [hn,he]
  · have hle := b_le_one (ha j).1 hd hj
    have hs := (root_sub_iff (ha j).1 hd).mpr (show b (a j) δ = 1 by omega)
    refine ⟨cf (a j - δ),v j * sgn (a j) (-δ),mul_ne_zero hv (sgn_ne k _ _),?_⟩
    intro i x hx
    have h1 := ht_pos _ (ha i).1 (ha i).2
    have hn : a j - δ ≠ a i := by
      intro h
      have h2 := congrArg ht h
      rw [ht_sub] at h2
      omega
    have hlow : ht (a j - δ - a i) < ht (a j) - ht δ := by rw [ht_sub,ht_sub]; omega
    rw [step_cf (ha i).1 hs hn, hx _ hlow]
    by_cases h : i = j
    · subst i
      rw [show a j - δ - a j = -δ by abel, cf_E _ _ ((root_neg_iff _).mpr hd)]
      simp
    · have h0 : cf (a j - δ - a i) (E (-δ) : M k) = 0 := by
        by_cases hr : root (a j-δ-a i)
        · rw [cf_E _ _ hr]
          apply ite_eq_right
          intro hz
          apply h
          apply hi
          exact sub_eq_zero.mp (show a i - a j = 0 by
            rw [show a i-a j = -(a j-δ-a i)-δ by abel,hz]; abel)
        · exact cf_nonroot _ hr _
      simp [h0,h]

end StatDF
end

noncomputable section
namespace StatDF

-- A word fixing the negative simple vector would also fix the lowest root vector
-- of its active subsystem. A factor of least effective height leaves a nonzero
-- coordinate there. Distinctness of the roots precludes cancellation.
theorem flag (k : Type) [Field k] [CharP k 3] (a : I → D) (v : I → k) (y : W k)
    (hi : Function.Injective a) (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    (hy : seed y) (h : same (word a v y) y) : ∀ i, v i = 0 := by
  classical
  intro i
  by_contra hne
  obtain ⟨δ,hd⟩ := dominant_exists ha hne
  obtain ⟨j₀,hv₀,hb₀⟩ := moved_exists ha hd
  let A := Finset.univ.filter (fun t => v t ≠ 0 ∧ 0 < b (a t) δ)
  have hn : A.Nonempty := ⟨j₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv₀,hb₀⟩⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image A (fun t => ht (a t)) hn
  obtain ⟨hv,hb⟩ := (Finset.mem_filter.mp hj).2
  let p := ht (a j) - ht δ
  have hp : p ≤ 0 := sub_nonpos.mpr
    (hd.top _ (ha j).1 (ha j).2 (active_within ha hv))
  have hmin (u : I) (hu : v u ≠ 0) (h0 : 0 < b (a u) δ) : p ≤ ht (a u) - ht δ :=
    sub_le_sub (hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,h0⟩)) le_rfl
  obtain ⟨Q,d,hne',htest⟩ := detect_front hd.rt ha hi j hv hb hp
  have hL (L : List I) (hnodup : L.Nodup) :
      front δ p (run a v L (E (-δ))) ∧
      Q (run a v L (E (-δ))) = Q (E (-δ)) + if j ∈ L then d else 0 := by
    induction L using List.reverseRecOn with
    | nil => exact ⟨fun _ _ => rfl,by simp [run_nil]⟩
    | append_singleton L u ih =>
      rw [List.nodup_append_comm,List.cons_append,List.nil_append,List.nodup_cons] at hnodup
      obtain ⟨hfront,hQ⟩ := ih hnodup.2
      rw [run_snoc]
      refine ⟨front_step hfront hp hd.rt (ha u).1 (ha u).2 _ (hmin u), ?_⟩
      rw [htest u _ hfront,hQ]
      by_cases hju : j = u
      · subst u
        simp [hnodup.1]
      · simp [hju,Ne.symm hju]
  have hq := (hL _ (List.nodup_finRange 120)).2
  rw [fixes_low hd ha y hy h,ite_eq_left (List.mem_finRange j)] at hq
  exact hne' (add_eq_left.mp hq.symm)

end StatDF
end

noncomputable section
namespace StatDF

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]

def param (K : Type) [Field K] [Algebra (PowerSeries k) K] : K :=
  algebraMap (PowerSeries k) K PowerSeries.X

def dilation (l : D) (x : W K) : W K :=
  (x.1, fun r => param k K ^ (coc l r + coc r l) * x.2 r)

def initial (q : ℕ) (x : W K) : Prop :=
  (∀ i, reg k (x.1 i)) ∧
  (∀ r : D, root r → 0 ≤ r → reg k (x.2 r) ∧ (0 < r 7 → x.2 r = 0)) ∧
  (∀ r : D, root r → 0 ≤ r → (¬ ∃ i, r = e i) → x.2 (-r) = 0) ∧
  ∀ i, ∃ c : PowerSeries k, algebraMap (PowerSeries k) K c =
      (param k K)^(if i = (7 : Fin 8) then q else 0) * x.2 (-e i) ∧
    PowerSeries.constantCoeff c ≠ 0

end StatDF
end

namespace StatDF

lemma param_regular_iff (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (n : ℤ) (c : PowerSeries k)
    (hc : PowerSeries.constantCoeff c ≠ 0) :
    reg k ((param k K)^n * algebraMap (PowerSeries k) K c) ↔ 0 ≤ n := by
  have ht : param k K ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) K)).mpr
    PowerSeries.X_ne_zero
  constructor
  · rintro ⟨d, hd⟩
    by_contra! hn
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m+1 : ℕ) : ℤ) :=
      ⟨(-n-1).toNat, by omega⟩
    rw [hm, zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hd
    have h : d * PowerSeries.X ^ (m+1) = c := by
      apply IsFractionRing.injective (PowerSeries k) K
      rw [map_mul, map_pow]
      exact (eq_div_iff (pow_ne_zero _ ht)).mp hd
    apply hc
    rw [← h]
    simp
  · intro hn
    refine ⟨PowerSeries.X ^ n.toNat * c, ?_⟩
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hn]
    rfl

end StatDF

noncomputable section
namespace StatDF
variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]

def component (a : I → D) (x : W K) : J → K :=
  Sum.elim x.1 (fun p : Bool × I => x.2 (if p.1 then a p.2 else -a p.2))

omit [IsFractionRing (PowerSeries k) K] in
lemma reg_components (a : I → D)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hc : ∀ r, root r → 0 ≤ r → ∃ i, a i = r)
    (x : W K) : (∀ j, reg k (component a x j)) ↔ regular k x := by
  constructor
  · intro h
    refine ⟨fun i => h (.inl i), ?_⟩
    intro r hr
    rcases root_sign hr with hneg | hpos
    · obtain ⟨i, hi⟩ := hc (-r) ((root_neg_iff r).mpr hr) (neg_nonneg.mpr hneg)
      have hi' : -a i = r := by rw [hi, neg_neg]
      rw [← hi']
      exact h (.inr (false, i))
    · obtain ⟨i, rfl⟩ := hc r hr hpos
      exact h (.inr (true, i))
  · rintro ⟨h₁, h₂⟩ (i | ⟨b,i⟩)
    · exact h₁ i
    · cases b
      · exact h₂ _ ((root_neg_iff _).mpr (ha i).1)
      · exact h₂ _ (ha i).1

lemma paramNonzero (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] : param k K ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) K)).mpr PowerSeries.X_ne_zero

lemma jet_reg {x : K} {q : ℕ} (f : PowerSeries k)
    (hf : algebraMap (PowerSeries k) K f = (param k K)^q * x)
    (hz : ∀ n < q, PowerSeries.coeff n f = 0) : reg k x := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_pow_dvd_iff.mpr hz
  rw [map_mul, map_pow] at hf
  exact ⟨g, mul_left_cancel₀ (pow_ne_zero _ (paramNonzero k K)) hf⟩

lemma jet_unit {x : K} {q : ℕ} (f : PowerSeries k)
    (hf : algebraMap (PowerSeries k) K f = (param k K)^(2*q) * x)
    (hz : ∀ n < q, PowerSeries.coeff n f = 0) (hn : PowerSeries.coeff q f ≠ 0) :
    ∃ c : PowerSeries k, algebraMap (PowerSeries k) K c = (param k K)^q * x ∧
      PowerSeries.constantCoeff c ≠ 0 := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_pow_dvd_iff.mpr hz
  rw [map_mul, map_pow, two_mul, pow_add, mul_assoc] at hf
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff] at hn
  exact ⟨g, mul_left_cancel₀ (pow_ne_zero _ (paramNonzero k K)) hf, hn⟩

lemma recover_series {x : K} (n : ℤ) (hn : 0 ≤ n)
    (h : reg k (param k K ^ (-n) * x)) :
    ∃ c : PowerSeries k, algebraMap (PowerSeries k) K c = x ∧
      ∀ m : ℕ, (m : ℤ) < n → PowerSeries.coeff m c = 0 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨PowerSeries.X ^ n.toNat * f, ?_, ?_⟩
  · rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hn, hf, zpow_neg]
    exact mul_inv_cancel_left₀ (zpow_ne_zero _ (paramNonzero k K)) x
  · intro m hm
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

lemma max_sum_root {q : ℕ} (δ : Fin q → D) (hd : ∀ i, δ i = 0 ∨ coc (δ i) (δ i) = 1)
    (hs : (∑ i, δ i) = q • θ) : ∀ i, δ i = θ := by
  have h7 : (∑ i, δ i 7) = ∑ _ : Fin q, (2 : ℤ) := by
    have h := congrFun hs 7
    simpa [Finset.sum_apply, Pi.smul_apply, show θ 7 = 2 by rfl] using h
  intro i
  by_contra hi
  have hle (j : Fin q) : δ j 7 ≤ 2 := by
    rcases hd j with h | h
    · rw [h, Pi.zero_apply]; decide
    · exact (root_bound_sharp ((root_iff _).mpr h) 7).2
  have hlt : δ i 7 < 2 := by
    rcases hd i with h | h
    · rw [h, Pi.zero_apply]; decide
    · rw [← b_theta (δ i)]
      exact lt_of_le_of_lt (b_le_one ((root_iff _).mpr h) root_theta hi) (by decide)
  exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩)) h7

lemma high_zero {r : D} (hr : root r) {m w : ℤ} (hw : 0 < w) (hm : 30*w < m)
    (h7 : 0 < r 7) (h : m*r 7 ≤ (1 + ∑ j, r j)*w) : False := by
  have hb : (∑ j, r j) ≤ 29 := ht_theta ▸
    (show ht r ≤ ht θ from Finset.sum_le_sum fun i _ => (root_bound_sharp hr i).2)
  have h₁ := mul_le_mul_of_nonneg_right (show (1 + ∑ j, r j) ≤ 30 by omega) hw.le
  have h₂ := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ r 7 by omega) (show 0 ≤ m by omega)
  omega

end StatDF
end

namespace StatDF
variable {k T M : Type} [Field k] [AddCommGroup T] [Module k T]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (B : T →ₗ[k] (M →ₗ[k] k)) (C : T →ₗ[k] k)

lemma sep_surjective (sep : ∀ x, (∀ v, B v x = 0) → x = 0) : Function.Surjective B := by
  have ha : (LinearMap.range B).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot _).mpr (sep x fun v =>
      (Submodule.mem_dualCoannihilator x).mp hx _ ⟨v, rfl⟩)
  apply LinearMap.range_eq_top.mp
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range B), ha,
    Submodule.dualAnnihilator_bot]

omit [FiniteDimensional k M] in
lemma free_surj (h : Function.Surjective B) (p : T) (hp : C p ≠ 0) :
    Function.Surjective (fun v : T × k => (B v.1 + v.2 • B p, C v.1)) := by
  rintro ⟨b,c⟩
  obtain ⟨w, rfl⟩ := h b
  let d := (c - C w) / C p
  refine ⟨(w + d • p, -d), ?_⟩
  apply Prod.ext
  · change B (w + d • p) + (-d) • B p = B w
    rw [map_add, map_smul, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · change C (w + d • p) = c
    simp [d, hp]

lemma cut_obstructed (h : Function.Surjective B)
    (hn : ¬Function.Surjective (fun v : T => (B v, C v))) :
    ∃ x : M, ∀ v, B v x = C v := by
  have he (v : T) (hv : B v = 0) : C v = 0 := by
    by_contra hc
    apply hn
    rintro ⟨b,c⟩
    obtain ⟨w, rfl⟩ := h b
    refine ⟨w + ((c - C w) / C v) • v, ?_⟩
    simp [hv, hc]
  obtain ⟨R, hR⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  obtain ⟨x, hx⟩ := (Module.evalEquiv k M).surjective (C.comp R)
  refine ⟨x, fun v => ?_⟩
  have hv : B (R (B v)) = B v := DFunLike.congr_fun hR (B v)
  have hh := he (R (B v) - v) (by rw [map_sub, hv, sub_self])
  rw [map_sub, sub_eq_zero] at hh
  exact (show B v x = C (R (B v)) from DFunLike.congr_fun hx (B v)).trans hh

end StatDF

noncomputable section
namespace StatDF
variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]

lemma initial_of_frame (q : ℕ) (hq : 0 < q) (a : I → D)
    (hc : ∀ r, root r → 0 ≤ r → ∃ i, a i = r) (x : W K)
    (frame : J → ℕ → k) (old : I → ℕ → k)
    (hframe : ∀ j, ∃ f : PowerSeries k,
      algebraMap (PowerSeries k) K f = (param k K)^(2*q) * component a x j ∧
      ∀ n < 2*q, frame j n = PowerSeries.coeff n f)
    (hsupp : ∀ j n, n < 2*q → frame j n ≠ 0 →
      (∃ i, j = Sum.inr (false,i) ∧ a i = e 7) ∧ q ≤ n)
    (hcrit : ∀ i, a i = e 7 → frame (Sum.inr (false,i)) q ≠ 0)
    (hold : ∀ i n, a i ≠ e 7 → (old i n ≠ 0 ↔ n = 0 ∧ (∃ j, a i = e j)))
    (hcomp : ∀ i (f : PowerSeries k), a i ≠ e 7 →
      algebraMap (PowerSeries k) K f = x.2 (-a i) → ∀ n, old i n = PowerSeries.coeff n f)
    (hvan : ∀ i, 0 < a i 7 → reg k (x.2 (a i)) → x.2 (a i) = 0) :
    initial k q x := by
  have regJ (j : J) (h : ∀ i, j = Sum.inr (false,i) → a i ≠ e 7) :
      reg k (component a x j) := by
    obtain ⟨f, hf, hj⟩ := hframe j
    refine jet_reg f hf ?_
    intro n hn
    rw [← hj n hn]
    by_contra hne
    obtain ⟨⟨i, he, hi⟩, _⟩ := hsupp j n hn hne
    exact h i he hi
  have regNeg (i : I) (hne : a i ≠ e 7) : reg k (x.2 (-a i)) := by
    refine regJ (.inr (false,i)) ?_
    intro j hj
    have : i = j := by simpa using hj
    exact this ▸ hne
  refine ⟨fun i => regJ (.inl i) (by simp), ?_, ?_, ?_⟩
  · intro r hr hp
    obtain ⟨i, rfl⟩ := hc r hr hp
    have he : reg k (x.2 (a i)) := regJ (.inr (true,i)) (by simp)
    exact ⟨he, fun h => hvan i h he⟩
  · intro r hr hp h
    obtain ⟨i, rfl⟩ := hc r hr hp
    have hne : a i ≠ e 7 := fun he => h ⟨7, he⟩
    obtain ⟨f, hf⟩ := regNeg i hne
    have hz : f = 0 := by
      ext n
      rw [map_zero, ← hcomp i f hne hf n]
      by_contra h0
      exact h ((hold i n hne).mp h0).2
    rw [← hf, hz, map_zero]
  · intro j
    obtain ⟨i, hi⟩ := hc (e j) (root_e j) (by intro l; change (0 : ℤ) ≤ e j l; unfold e; split <;> norm_num)
    rw [← hi]
    by_cases hj : j = 7
    · subst j
      rw [ite_eq_left rfl]
      obtain ⟨f, hf, hfn⟩ := hframe (.inr (false,i))
      apply jet_unit f hf
      · intro n hn
        have hn' : n < 2*q := by omega
        rw [← hfn n hn']
        exact by_contra fun he => hn.not_ge (hsupp _ n hn' he).2
      · rw [← hfn q (by omega)]
        exact hcrit i hi
    · rw [ite_eq_right hj, pow_zero, one_mul]
      have hne : a i ≠ e 7 := by
        intro he
        have hh := congrFun (hi.symm.trans he) j
        simp [e, Ne.symm hj] at hh
      obtain ⟨f, hf⟩ := regNeg i hne
      refine ⟨f, hf, ?_⟩
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hcomp i f hne hf 0]
      exact (hold i 0 hne).mpr ⟨rfl, j, hi⟩

end StatDF
end

namespace StatDF

namespace Valence

open PowerSeries

variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]

noncomputable def t (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K] : K :=
  algebraMap (PowerSeries k) K X

def jet (φ : K →+* K) (d : ℤ) (x : K) (y : k) : Prop :=
  ∃ f : PowerSeries k, algebraMap (PowerSeries k) K f = t k K ^ d * φ x ∧ constantCoeff f = y

variable {φ : K →+* K} {d e : ℤ} {x x' : K} {y y' : k}

theorem jet.zero : jet φ d 0 (0 : k) := ⟨0, by simp⟩

theorem jet.intCast (n : ℤ) : jet φ 0 (n : K) (n : k) := ⟨n, by simp⟩

theorem jet.neg (hx : jet φ d x y) : jet φ d (-x) (-y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨-f, by simp [hf]⟩

theorem jet.add (hx : jet φ d x y) (hx' : jet φ d x' y') : jet φ d (x+x') (y+y') := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hx'
  exact ⟨f+g, by simp [hf,hg,mul_add]⟩

theorem jet.sub (hx : jet φ d x y) (hx' : jet φ d x' y') : jet φ d (x-x') (y-y') := by
  simpa only [sub_eq_add_neg] using hx.add hx'.neg

theorem jet.sum {ι : Type} [Fintype ι] {x : ι → K} {y : ι → k}
    (hx : ∀ i, jet φ d (x i) (y i)) : jet φ d (∑ i, x i) (∑ i, y i) := by
  choose f hf hg using hx
  exact ⟨∑ i, f i, by simp [hf,hg,Finset.mul_sum]⟩

theorem jet.det [IsFractionRing (PowerSeries k) K] (hx : jet φ d x y) (hx' : jet φ d x y') :
    y = y' := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hx'
  exact congrArg _ (IsFractionRing.injective (PowerSeries k) K (hf.trans hg.symm))

theorem t_ne (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] : t k K ≠ 0 := by
  simp [t]

theorem jet.mul [IsFractionRing (PowerSeries k) K] (hx : jet φ d x y) (hx' : jet φ e x' y') :
    jet φ (d+e) (x*x') (y*y') := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hx'
  refine ⟨f*g, ?_, map_mul _ _ _⟩
  rw [map_mul, hf, hg, map_mul, zpow_add₀ (t_ne k K)]
  ring

end Valence

end StatDF

namespace StatDF
namespace Valence

variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    {φ : K →+* K} {m : ℤ}

def jetW (φ : K →+* K) (m : ℤ) (x : W K) (y : W k) : Prop :=
  (∀ i, jet φ m (x.1 i) (y.1 i)) ∧
  ∀ r, root r → jet φ (m*(1 + ht r)) (x.2 r) (y.2 r)

theorem jetW.step_compat [IsFractionRing (PowerSeries k) K] {x : W K} {y : W k}
    {a : D} {u : K} {v : k} (hxy : jetW φ m x y) (ha : root a) (huv : jet φ (m*ht a) u v) :
    jetW φ m (step x a u) (step y a v) := by
  have hneg := hxy.2 (-a) ((root_neg_iff _).mpr ha)
  rw [ht_neg] at hneg
  constructor
  · intro i
    apply (hxy.1 i).sub
    have h := (huv.mul (jet.intCast (a i))).mul hneg
    rwa [show m*ht a + 0 + m*(1 + -ht a) = m by ring] at h
  · intro r hr
    simp only [step, (root_iff r).mp hr, ite_true]
    apply jet.add
    · apply (hxy.2 r hr).add
      by_cases h : r = a
      · subst r
        simp only [ite_true]
        apply jet.sub
        · have h := (huv.mul huv).mul hneg
          rwa [show m*ht a + m*ht a + m*(1 + -ht a) = m*(1 + ht a) by ring, ← sq, ← sq] at h
        · have h := huv.mul (jet.sum fun j =>
            (jet.intCast (coc a (e j) + coc (e j) a)).mul (hxy.1 j))
          rwa [show m*ht a + (0 + m) = m*(1 + ht a) by ring] at h
      · simpa only [ite_eq_right h] using (jet.zero (φ := φ) (k := k) (d := m*(1 + ht r)))
    · by_cases h : coc (r-a) (r-a) = 1
      · have hz : jet φ (m*ht a)
            (if coc a (r-a) % 2 = 0 then u else -u)
            (if coc a (r-a) % 2 = 0 then v else -v) := by
          split <;> first | exact huv | exact huv.neg
        have ht' := hz.mul (hxy.2 (r-a) ((root_iff _).mpr h))
        rw [ht_sub, show m*ht a + m*(1+(ht r-ht a)) = m*(1+ht r) by ring] at ht'
        simpa only [ite_eq_left h] using ht'
      · simpa only [ite_eq_right h] using (jet.zero (φ := φ) (k := k) (d := m*(1 + ht r)))

theorem jetW.word_compat [IsFractionRing (PowerSeries k) K] {x : W K} {y : W k}
    {a : I → D} {u : I → K} {v : I → k} (hxy : jetW φ m x y) (ha : ∀ i, root (a i))
    (huv : ∀ i, jet φ (m*ht (a i)) (u i) (v i)) : jetW φ m (word a u x) (word a v y) := by
  unfold word
  generalize (List.finRange 120) = l
  induction l generalizing x y with
  | nil => exact hxy
  | cons i l ih => exact ih (hxy.step_compat (ha i) (huv i))

theorem low_word (a : I → D) (v : I → k) (y : W k) (hy : seed y)
    (ha : ∀ i, 0 < ht (a i)) :
    ∀ r, root r → ht r ≤ -1 → (word a v y).2 r = y.2 r := by
  suffices ∀ l : List I, ∀ x : W k, (∀ r, root r → ht r ≤ -1 → x.2 r = y.2 r) →
      ∀ r, root r → ht r ≤ -1 →
        (l.foldl (fun z i => step z (a i) (v i)) x).2 r = y.2 r from
    this _ y (fun _ _ _ => rfl)
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons i l ih =>
    intro x hx
    apply ih
    intro r hr h
    have hi := ha i
    have hne : r ≠ a i := by intro he; rw [he] at h; omega
    simp only [step, (root_iff r).mp hr, ite_true, ite_eq_right hne, add_zero, hx r hr h]
    split
    · next hs =>
        have hrt := (root_iff _).mpr hs
        have hl : ht (r-a i) < -1 := by rw [ht_sub]; omega
        rw [hx _ hrt hl.le, hy.2.1 _ hrt hl.ne, mul_zero, add_zero]
    · rw [add_zero]

end Valence
end StatDF

namespace StatDF
namespace Valence

open PowerSeries

variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    {φ : K →+* K}

lemma slope (h n : I → ℤ) (hh : ∀ i, 0 < h i) (hn : ∃ i, n i < 0) :
    ∃ d m : ℤ, 0 < d ∧ 0 < m ∧ (∀ i, 0 ≤ m*h i + d*n i) ∧
      ∃ i, n i < 0 ∧ m*h i + d*n i = 0 := by
  let d := ∏ i, h i
  have hd : 0 < d := Finset.prod_pos (fun i _ => hh i)
  have hdv (i : I) : h i ∣ d := Finset.dvd_prod_of_mem h (Finset.mem_univ i)
  choose g hg using hdv
  let s := fun i => -n i * g i
  have hcancel (i : I) : s i * h i + d*n i = 0 := by
    rw [hg i]
    unfold s
    ring
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hmin (j : I) : 0 ≤ s i * h j + d*n j := by
    rw [← hcancel j]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (hh j).le) _
  obtain ⟨a,ha⟩ := hn
  have hs : 0 < s i := by
    by_contra! hle
    exact (not_lt_of_ge (hmin a)) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg hle (hh a).le) (mul_neg_of_pos_of_neg hd ha))
  refine ⟨d, s i, hd, hs, hmin, i, ?_, hcancel i⟩
  by_contra! hge
  exact (add_pos_of_pos_of_nonneg (mul_pos hs (hh i)) (mul_nonneg hd.le hge)).ne'
    (hcancel i)

def residual (k : Type) [Field k] [Algebra (PowerSeries k) K] (φ : K →+* K) : Prop :=
  ∀ f : PowerSeries k, jet φ 0 (algebraMap (PowerSeries k) K f) (constantCoeff f)

lemma lift_exists (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (d : ℤ) (hd : 0 < d) :
    ∃ φ : K →+* K, residual k φ ∧ φ (t k K) = (t k K)^d := by
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  have hp : p ≠ 0 := by omega
  let F : PowerSeries k →+* K :=
    (algebraMap (PowerSeries k) K).comp (expand p hp).toRingHom
  have hi : Function.Injective F := by
    intro f g he
    have he' : expand p hp f = expand p hp g := IsFractionRing.injective _ K he
    ext i
    simpa only [coeff_expand_mul] using congrArg (coeff (p*i)) he'
  refine ⟨IsFractionRing.lift hi, ?_, ?_⟩
  · intro f
    exact ⟨expand p hp f, by rw [IsFractionRing.lift_algebraMap, zpow_zero, one_mul]; rfl,
      constantCoeff_expand p hp _⟩
  · simp [t, IsFractionRing.lift_algebraMap, F]

lemma jet.higher {e : ℤ} (he : 0 < e) (φ : K →+* K) : jet φ e 1 (0 : k) := by
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le he.le
  exact ⟨X ^ p, by simp [t, show p ≠ 0 by omega]⟩

variable [IsFractionRing (PowerSeries k) K]

lemma residual.high (hp : residual k φ) {x : K} (hx : reg k x) {e : ℤ} (he : 0 < e) :
    jet φ e x (0 : k) := by
  obtain ⟨f,rfl⟩ := hx
  simpa only [add_zero, one_mul, zero_mul] using (jet.higher (k := k) he φ).mul (hp f)

lemma fraction_form (k : Type) [Field k] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (x : K) :
    ∃ (n : ℤ) (f : PowerSeries k), x = t k K ^ n * algebraMap (PowerSeries k) K f ∧
      (n < 0 → constantCoeff f ≠ 0) ∧ (0 ≤ n → reg k x) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, 0, by simp, by simp, fun _ => ⟨0, map_zero _⟩⟩
  obtain ⟨n,u,h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (irreducible_X (R := k)) hx
  have he : x = t k K ^ n * algebraMap (PowerSeries k) K (u : PowerSeries k) := by
    rw [h, Units.smul_def, Algebra.smul_def, mul_comm]; rfl
  refine ⟨n,u,he,fun _ => (u.isUnit.map constantCoeff).ne_zero, ?_⟩
  intro hn
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact ⟨X^p * (u : PowerSeries k), by simp only [map_mul,map_pow,he,t,zpow_natCast]⟩

lemma jet.frac (hp : residual k φ) {d : ℤ} (ht : φ (t k K) = (t k K)^d)
    (n m : ℤ) (f : PowerSeries k) (hn : 0 ≤ m + d*n) :
    jet φ m (t k K ^ n * algebraMap (PowerSeries k) K f)
      (if m + d*n = 0 then constantCoeff f else 0) := by
  have h : jet φ (m+d*n) (algebraMap (PowerSeries k) K f)
      (if m + d*n = 0 then constantCoeff f else 0) := by
    split
    · next hz => rw [hz]; exact hp f
    · next hz => exact hp.high ⟨f,rfl⟩ (lt_of_le_of_ne hn (Ne.symm hz))
  obtain ⟨u,hu,hc⟩ := h
  refine ⟨u, ?_, hc⟩
  rw [hu,map_mul,map_zpow₀,ht,zpow_add₀ (t_ne k K),zpow_mul,mul_assoc]

lemma parameter_jets (k : Type) [Field k] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (h : I → ℤ) (u : I → K)
    (hh : ∀ i, 0 < h i) (hn : ¬ ∀ i, reg k (u i)) :
    ∃ (φ : K →+* K) (m : ℤ) (v : I → k), residual k φ ∧ 0 < m ∧
      (∃ i, v i ≠ 0) ∧ ∀ i, jet φ (m*h i) (u i) (v i) := by
  choose n f hf hf' hr using fun i => fraction_form k (u i)
  have hn' : ∃ i, n i < 0 := by
    by_contra! h0
    exact hn fun i => hr i (h0 i)
  obtain ⟨d,m,hd,hm,hall,i,hi,h0⟩ := slope h n hh hn'
  obtain ⟨φ,hp,ht⟩ := lift_exists k K d hd
  refine ⟨φ,m,(fun j => if m*h j + d*n j = 0 then constantCoeff (f j) else 0),hp,hm,
    ⟨i, by simpa only [ite_eq_left h0] using hf' i hi⟩, ?_⟩
  intro j
  rw [hf j]
  exact jet.frac hp ht (n j) (m*h j) (f j) (hall j)

end Valence
end StatDF

namespace StatDF

open Valence

theorem valFlag (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (a : I → D) (u : I → K) (x : W K)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    (hx : ready k x) (hy : regular k (word a u x)) (hn : ¬ ∀ i, reg k (u i)) :
    ∃ (y : W k) (v : I → k), seed y ∧ (∃ i, v i ≠ 0) ∧ same (word a v y) y := by

  have hpos (i : I) : 0 < ht (a i) := ht_pos _ (ha i).1 (ha i).2
  obtain ⟨φ,m,v,hp,hm,hv,hu⟩ := parameter_jets k (fun i => ht (a i)) u hpos hn
  have h0 (r : D) : ∃ b : k, root r →
      jet φ (m*(1 + ht r)) (x.2 r) b ∧ (ht r ≠ -1 → b = 0) := by
    by_cases hr : root r
    · rcases lt_trichotomy (ht r) (-1) with hl | he | hg
      · exact ⟨0,fun _ => ⟨by rw [hx.2.1 r hr hl]; exact jet.zero,fun _ => rfl⟩⟩
      · obtain ⟨f,hf⟩ := hx.1.2 r hr
        refine ⟨PowerSeries.constantCoeff f, fun _ => ⟨?_,fun hh => (hh he).elim⟩⟩
        rw [he, add_neg_cancel, mul_zero, ← hf]
        exact hp f
      · exact ⟨0,fun _ => ⟨hp.high (hx.1.2 r hr) (mul_pos hm (by omega)),fun _ => rfl⟩⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose y hy' using h0
  have hseed : seed ((0,y) : W k) := by
    refine ⟨rfl, fun r hr => (hy' r hr).2, ?_⟩
    intro i
    obtain ⟨f,hf,hf'⟩ := hx.2.2 i
    have he := (hy' _ ((root_neg_iff _).mpr (root_e i))).1
    rw [ht_neg, ht_e, add_neg_cancel, mul_zero, ← hf] at he
    exact (he.det (hp f)).trans_ne hf'
  have hjet : jetW φ m x (0,y) :=
    ⟨fun i => hp.high (hx.1.1 i) hm, fun r hr => (hy' r hr).1⟩
  have hout := hjet.word_compat (fun i => (ha i).1) hu
  refine ⟨(0,y),v,hseed,hv,?_,?_⟩
  · funext i
    exact (hout.1 i).det (hp.high (hy.1 i) hm)
  · intro r hr
    rcases le_or_gt (ht r) (-1) with hl | hg
    · exact low_word a v _ hseed hpos r hr hl
    · exact ((hout.2 r hr).det (hp.high (hy.2 r hr) (mul_pos hm (by omega)))).trans
        ((hy' r hr).2 hg.ne').symm

end StatDF

noncomputable section
namespace StatDF

lemma collapse (q : ℕ) (z : D) (hz : z 7 ≤ 2 * (q : ℤ))
    (hlo : ∀ i, ((if i = (7 : Fin 8) then q else 0 : ℕ) : ℤ) ≤ b z (e i)) :
    z = q • θ := by
  let w := z - q • θ
  have hc (i : Fin 8) : 0 ≤ C w i := by
    have he : b θ (e i) = if i = 7 then 1 else 0 := by
      rw [b_symm, b_theta]; rfl
    rw [← b_e_right, show w = z - (q : ℤ) • θ by simp [w], b_sub_left, b_smul_left, he]
    have h := hlo i
    split <;> rename_i h' <;> simp [h'] at h ⊢ <;> omega
  have hb : b θ w ≤ 0 := by
    rw [b_symm, b_theta]
    change z 7 - q • (2 : ℤ) ≤ 0
    rw [nsmul_eq_mul]
    omega
  have hz' (i : Fin 8) : C w i = 0 := by
    have hp (j : Fin 8) : 0 < θ j := by fin_cases j <;> decide
    have hl := Finset.single_le_sum (f := fun j => θ j * C w j)
      (fun j _ => mul_nonneg (hp j).le (hc j)) (Finset.mem_univ i)
    exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hb)
      (lt_of_lt_of_le (mul_pos (hp i) h) hl)) (hc i)
  by_contra hn
  have hpos := b_pos (sub_ne_zero.mpr hn)
  change 2 ≤ b w w at hpos
  simp [b, hz'] at hpos

variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]

lemma fold_low {P : Type} [Field P] (a : I → D) (u : I → P)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (d : ℤ) (hd : d < 0)
    (x : W P) (hx : ∀ r, root r → ht r < d → x.2 r = 0) (l : List I) :
    ∀ r, root r → ht r ≤ d →
      (l.foldl (fun y i => step y (a i) (u i)) x).2 r = x.2 r := by
  induction l generalizing x with
  | nil => exact fun _ _ _ => rfl
  | cons i l ih =>
    have hstep (r : D) (hr : root r) (hle : ht r ≤ d) :
        (step x (a i) (u i)).2 r = x.2 r := by
      have hp := ht_pos _ (ha i).1 (ha i).2
      have hne : r ≠ a i := fun he => by rw [he] at hle; omega
      simp only [step, (root_iff r).mp hr, ite_true, ite_eq_right hne, add_zero]
      split
      · next h =>
        rw [hx _ ((root_iff _).mpr h) (by rw [ht_sub]; omega), mul_zero, add_zero]
      · rw [add_zero]
    intro r hr hle
    rw [List.foldl_cons, ih _ (fun t ht h => (hstep t ht h.le).trans (hx _ ht h)) r hr hle]
    exact hstep r hr hle

omit [IsFractionRing (PowerSeries k) K] in
lemma init_low (q : ℕ) (x : W K) (hx : initial k q x) (r : D) (hr : root r)
    (hl : ht r < -1) : x.2 r = 0 := by
  have hn : r ≤ 0 := (root_sign hr).resolve_right (fun hp => by have := ht_pos r hr hp; omega)
  have h : ¬∃ i, -r = e i := by
    rintro ⟨i, hi⟩
    have h' := congrArg ht hi
    rw [ht_neg, ht_e] at h'
    omega
  simpa only [neg_neg] using hx.2.2.1 (-r) ((root_neg_iff _).mpr hr) (neg_nonneg.mpr hn) h

lemma dil_coeff (k : Type) [Field k] {K : Type} [Field K] [Algebra (PowerSeries k) K]
    (w : D) (x : W K) (r : D) :
    (dilation k w x).2 r = param k K ^ b w r * x.2 r := by rw [b_coc]; rfl

end StatDF
end

noncomputable section
namespace StatDF
variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]

lemma dil_step (k : Type) [Field k] {K : Type} [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (w : D) (x : W K) (a : D) (u : K) :
    dilation k w (step x a u) = step (dilation k w x) a (param k K ^ b w a * u) := by
  have ht := paramNonzero k K
  let v : K := param k K ^ b w a
  have hv : v ≠ 0 := zpow_ne_zero _ ht
  have hd : (dilation k w x).2 (-a) = v⁻¹ * x.2 (-a) := by
    rw [dil_coeff, b_neg_right, zpow_neg]
  have hf : (dilation k w x).1 = x.1 := rfl
  apply Prod.ext
  · funext i
    change x.1 i - u * (a i : K) * x.2 (-a) =
      (dilation k w x).1 i - v * u * (a i : K) * (dilation k w x).2 (-a)
    rw [hd, hf]
    field_simp
  · funext r
    have hh : (dilation k w x).2 (r-a) = param k K ^ b w r * v⁻¹ * x.2 (r-a) := by
      rw [dil_coeff, b_sub_right, zpow_sub₀ ht, div_eq_mul_inv]
    rw [dil_coeff]
    simp only [step, hd, hh, hf]
    rw [dil_coeff k w x r]
    change param k K ^ b w r * _ = _
    by_cases h : coc r r = 1
    · rw [ite_eq_left h, ite_eq_left h]
      have hself : ∀ (y : K),
          param k K ^ b w r * (if r = a then u^2 * x.2 (-a) - u * y else 0) =
           (if r = a then (param k K ^ b w a * u)^2 * (v⁻¹ * x.2 (-a)) -
             param k K ^ b w a * u * y else 0) := by
        intro y
        by_cases e : r = a
        · rw [ite_eq_left e, ite_eq_left e, e]
          change v * _ = (v * u)^2 * _ - v * u * _
          field_simp
        · rw [ite_eq_right e, ite_eq_right e, mul_zero]
      rw [mul_add, mul_add, hself]
      congr 1
      by_cases he : coc (r-a) (r-a) = 1
      · rw [ite_eq_left he, ite_eq_left he]
        change _ = (if _ then v * u else -(v * u)) * _
        split <;> field_simp
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    · rw [ite_eq_right h, ite_eq_right h]

lemma dil_word (k : Type) [Field k] {K : Type} [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (w : D) (a : I → D) (u : I → K) (x : W K) :
    dilation k w (word a u x) =
      word a (fun i => param k K ^ b w (a i) * u i) (dilation k w x) := by
  unfold word
  generalize (List.finRange 120) = l
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih, dil_step]

end StatDF
end

noncomputable section
namespace StatDF

variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]

lemma ceiling_z (q : ℕ) (a : I → D) (z : D) (u : I → K)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i)
    (hcol : ∀ y : W K, regular k y → regular k ((param k K ^ (2*q)) •
      (List.finRange 120).reverse.foldl (fun t i => step t (a i) (u i)) (dilation k z y))) :
    z 7 ≤ 2 * (q : ℤ) := by
  let y : W K := (0, fun _ => 1)
  have hy : regular k y :=
    ⟨fun _ => ⟨0, map_zero _⟩, fun _ _ => ⟨1, map_one _⟩⟩
  have hr := (root_neg_iff _).mpr root_theta
  have hh : ht (-θ) = -29 := by rw [ht_neg, ht_theta]
  have he : ∀ r, root r → ht r < -29 → (dilation k z y).2 r = 0 := by
    intro r h hlt
    have h' := ht_bound (-r) ((root_neg_iff _).mpr h)
    rw [ht_neg] at h'
    omega
  have hm := fold_low a u ha (-29) (by decide) (dilation k z y) he
    (List.finRange 120).reverse (-θ) hr hh.le
  have h := (hcol y hy).2 (-θ) hr
  rw [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hm, dil_coeff, b_neg_right, b_theta] at h
  have hd : reg k (param k K ^ (((2*q : ℕ) : ℤ) + -z 7) * algebraMap (PowerSeries k) K 1) := by
    rw [zpow_add₀ (paramNonzero k K), zpow_natCast, map_one, mul_assoc]
    exact h
  have hl := (param_regular_iff k K _ 1 (by simp)).mp hd
  omega

lemma floor_z (q : ℕ) (a : I → D) (z : D) (u : I → K) (x : W K)
    (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hx : initial k q x)
    (hloc : regular k (dilation k (-z) (word a (fun i => -u i) x))) (j : Fin 8) :
    ((if j = 7 then q else 0 : ℕ) : ℤ) ≤ b z (e j) := by
  have hr := (root_neg_iff _).mpr (root_e j)
  have hh : ht (-e j) = -1 := by rw [ht_neg, ht_e]
  have hlow (l : List I)
      (hg : regular k (dilation k (-z) (l.foldl (fun y i => step y (a i) (-u i)) x))) :
      reg k (param k K ^ b z (e j) * x.2 (-e j)) := by
    have hm := fold_low a (fun i => -u i) ha (-1) (by decide) x (init_low q x hx)
      l (-e j) hr hh.le
    have h := hg.2 (-e j) hr
    rw [dil_coeff, b_neg_left, b_neg_right, neg_neg, hm] at h
    exact h
  unfold word at hloc
  have h := hlow (List.finRange 120) hloc
  obtain ⟨f, hf, hn⟩ := hx.2.2.2 j
  let d := if j = 7 then q else 0
  suffices 0 ≤ b z (e j) - (d : ℤ) from sub_nonneg.mp this
  apply (param_regular_iff k K _ f hn).mp
  rw [hf, show (if j = 7 then q else 0) = d from rfl, ← zpow_natCast, ← mul_assoc,
    ← zpow_add₀ (paramNonzero k K), sub_add_cancel]
  exact h

omit [IsFractionRing (PowerSeries k) K] in
lemma dil_first (q : ℕ) (x : W K) (hx : initial k q x) (i : Fin 8) :
    ∃ f : PowerSeries k, algebraMap (PowerSeries k) K f =
      (dilation k (-(q • θ)) x).2 (-e i) ∧ PowerSeries.constantCoeff f ≠ 0 := by
  obtain ⟨f,hf,hn⟩ := hx.2.2.2 i
  refine ⟨f, ?_, hn⟩
  have h : b (-(q • θ)) (-e i) = ((if i = 7 then q else 0 : ℕ) : ℤ) := by
    rw [b_neg_left, b_neg_right, neg_neg, show q • θ = (q : ℤ) • θ by simp,
      b_smul_left, b_symm, b_theta]
    simp only [e]
    split <;> simp
  rw [dil_coeff, h, zpow_natCast, hf]

omit [IsFractionRing (PowerSeries k) K] in
lemma dil_ready (q : ℕ) (x : W K) (hx : initial k q x) :
    ready k (dilation k (-(q • θ)) x) := by
  refine ⟨⟨hx.1, ?_⟩, ?_, dil_first q x hx⟩
  · intro r hr
    rcases root_sign hr with hn | hp
    · by_cases h : ∃ i, -r = e i
      · obtain ⟨i, hi⟩ := h
        rw [show r = -e i from by rw [← hi, neg_neg]]
        obtain ⟨f,hf,_⟩ := dil_first q x hx i
        exact ⟨f,hf⟩
      · have hz := hx.2.2.1 _ ((root_neg_iff _).mpr hr) (neg_nonneg.mpr hn) h
        rw [neg_neg] at hz
        rw [dil_coeff, hz, mul_zero]
        exact ⟨0, map_zero _⟩
    · obtain ⟨he,hz⟩ := hx.2.1 r hr hp
      rw [dil_coeff]
      by_cases h : 0 < r 7
      · rw [hz h, mul_zero]
        exact ⟨0, map_zero _⟩
      · have h0 : r 7 = 0 := le_antisymm (not_lt.mp h) (hp 7)
        rw [b_neg_left, show q • θ = (q : ℤ) • θ by simp, b_smul_left, b_symm θ r, b_theta, h0,
          mul_zero, neg_zero, zpow_zero, one_mul]
        exact he
  · intro r hr hlt
    rw [dil_coeff, init_low q x hx r hr hlt, mul_zero]

end StatDF
end

namespace StatDF

theorem preForce (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (q : ℕ) (a : I → D) (z : D) (u : I → K) (x : W K)
    (_hi : Function.Injective a) (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hx : initial k q x)
    (hcol : ∀ y : W K, regular k y → regular k ((param k K ^ (2*q)) •
      (List.finRange 120).reverse.foldl (fun t i => step t (a i) (u i)) (dilation k z y)))
    (hloc : regular k (dilation k (-z) (word a (fun i => -u i) x))) :
    z = q • θ ∧ ready k (dilation k (-z) x) ∧
      regular k (word a (fun i => -(param k K ^ (-((q : ℤ) * a i 7)) * u i))
        (dilation k (-z) x)) := by

  have hz := collapse q z (ceiling_z q a z u ha hcol) (floor_z q a z u x ha hx hloc)
  subst z
  refine ⟨rfl, dil_ready q x hx, ?_⟩
  have hp (i : I) : param k K ^ b (-(q • θ)) (a i) * -u i =
      -(param k K ^ (-((q : ℤ) * a i 7)) * u i) := by
    rw [b_neg_left, show q • θ = (q : ℤ) • θ by simp, b_smul_left, b_symm θ (a i),
      b_theta, mul_neg]
  rw [dil_word, funext hp] at hloc
  exact hloc

end StatDF

namespace StatDF

theorem force (k K : Type) [Field k] [CharP k 3] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (q : ℕ) (a : I → D) (z : D) (u : I → K) (x : W K)
    (hi : Function.Injective a) (ha : ∀ i, root (a i) ∧ 0 ≤ a i) (hx : initial k q x)
    (hcol : ∀ y : W K, regular k y → regular k ((param k K ^ (2*q)) •
      (List.finRange 120).reverse.foldl (fun t i => step t (a i) (u i)) (dilation k z y)))
    (hloc : regular k (dilation k (-z) (word a (fun i => -u i) x))) :
    z = q • θ ∧ ∀ i, reg k (param k K ^ (-((q : ℤ) * a i 7)) * u i) := by
  obtain ⟨hz,hr,hw⟩ := preForce k K q a z u x hi ha hx hcol hloc
  let y := dilation k (-z) x
  let v := fun i => -(param k K ^ (-((q : ℤ) * a i 7)) * u i)
  have hreg : ∀ i, reg k (v i) := by
    by_contra hn
    obtain ⟨f,w,hf,⟨j,hj⟩,hfix⟩ := valFlag k K a v y ha hr hw hn
    exact hj (flag k a w f hi ha hf hfix j)
  refine ⟨hz,fun i => ?_⟩
  obtain ⟨b,hb⟩ := hreg i
  exact ⟨-b,by rw [map_neg,hb]; exact neg_neg _⟩

end StatDF

open StatDF

set_option maxHeartbeats 1500000 in
theorem StatDF.fromOrder (order : List StatDF.I) (enforce : ∀ (k K : Type) [Field k] [CharP k 3] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] (q : ℕ) (a : I → D) (z : D) (u : I → K) (x : W K)
    (_hi : Function.Injective a) (_ha : ∀ i, root (a i) ∧ 0 ≤ a i) (_hx : initial k q x)
    (_hcol : ∀ y : W K, regular k y → regular k ((param k K ^ (2*q)) •
      order.foldl (fun t i => step t (a i) (u i)) (dilation k z y)))
    (_hloc : regular k (dilation k (-z) (word a (fun i => -u i) x))),
    z = q • θ ∧ ∀ i, reg k (param k K ^ (-((q : ℤ) * a i 7)) * u i)) : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
      (q : ℕ) (m w : ℤ), 0 < q → 0 < w → 30*w < m →
      let O := PowerSeries k
      let inc := algebraMap O K
      let t := inc PowerSeries.X
      let reg := fun x : K => ∃ a : O, inc a = x
      let Λ := Fin 8 → ℤ
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let pair := fun a b : Λ => D a b + D b a
      let θ : Λ := ![6,3,4,2,5,4,3,2]
      let I := Fin 120
      let J := Fin 8 ⊕ (Bool × I)
      let W := (Fin 8 → K) × (Λ → K)
      ∀ (a : I → Λ) (z : Λ) (u : I → K),
        Function.Injective a → Set.range a = {b | D b b = 1 ∧ ∀ i, 0 ≤ b i} →
        let root := fun p : Bool × I => if p.1 then a p.2 else -a p.2
        let coord := fun (x : W) => Sum.elim x.1 (fun p => x.2 (root p))
        let ok := fun x : W => ∀ j : J, reg (coord x j)
        let scale := fun (l : Λ) (x : W) =>
          ((x.1, fun b => t ^ (pair l b) * x.2 b) : W)
        let step := fun (x : W) (i : I) (c : K) =>
          let b := a i
          let h := ∑ j : Fin 8, (pair b (e j) : K) * x.1 j
          (((fun j => x.1 j - c * (b j : K) * x.2 (-b)),
            fun r => if D r r = 1 then x.2 r +
              (if r = b then c^2 * x.2 (-b) - c * h else 0) +
              (if D (r-b) (r-b) = 1 then
                (if D b (r-b) % 2 = 0 then c else -c) * x.2 (r-b) else 0)
              else x.2 r) : W)
        ∀ U V : W → W,
          U = (fun x => order.foldl (fun y i => step y i (u i)) x) →
          V = (fun x => (List.finRange 120).foldl (fun y i => step y i (-u i)) x) →
          (∀ x, ok x → ok ((t ^ (2*q)) • U (scale z x))) →
          ∀ (T M : Type) [AddCommGroup T] [Module k T] [AddCommGroup M] [Module k M]
            [FiniteDimensional k M] (B : T →ₗ[k] (M →ₗ[k] k)) (C : T →ₗ[k] k)
            (loc : M → W) (frame : J → ℕ → T) (old : I → ℕ → T),
            (∀ x : M, ok (scale (-z) (V (loc x)))) →
            (∀ x : M, ok (loc x) → (∀ v, B v x = 0) → x = 0) →
            (∀ x : M, ∀ j : J, ∃ f : O,
              inc f = t^(2*q) * coord (loc x) j ∧
              ∀ n < 2*q, B (frame j n) x = PowerSeries.coeff n f) →
            (∀ (j : J) (n : ℕ), n < 2*q → C (frame j n) ≠ 0 →
              (∃ i, j = Sum.inr (false,i) ∧ a i = e 7) ∧ q ≤ n) →
            (∀ i, a i = e 7 → C (frame (Sum.inr (false,i)) q) ≠ 0) →
            (∀ (i : I) (n : ℕ), a i ≠ e 7 →
              (C (old i n) ≠ 0 ↔ n = 0 ∧ (∃ j, a i = e j))) →
            (∀ (x : M) (i : I) (f : O), a i ≠ e 7 → inc f = (loc x).2 (-a i) →
              ∀ n, B (old i n) x = PowerSeries.coeff n f) →
            (∀ (x : M) (i : I), 0 < a i 7 → reg ((loc x).2 (a i)) →
              (loc x).2 (a i) ≠ 0 → m * a i 7 ≤ (1 + ∑ j, a i j) * w) →
            let pure := z = q • θ ∧ ∀ i, reg (t ^ (-((q : ℤ) * a i 7)) * u i)
            let cut := fun v : T => (B v,C v)
            let free := fun (p : T) (v : T × k) => (B v.1 + v.2 • B p, C v.1)
            (¬ pure → Function.Surjective cut) ∧
            (∀ p, C p ≠ 0 → Function.Surjective (free p)) ∧
            ∀ (E F : ℤ → Type) (sp : ∀ i, E i → F i),
              let iso := ∀ i, Function.Bijective (sp i)
              (Function.Surjective cut → iso) →
              (¬ iso → pure ∧
                (∀ i, 0 < a i 7 → ∃ f : O, inc f = u i ∧
                  ∀ n : ℕ, (n : ℤ) < (q : ℤ) * a i 7 → PowerSeries.coeff n f = 0) ∧
                ∀ δ : Fin q → Λ, (∀ i, δ i = 0 ∨ D (δ i) (δ i) = 1) →
                (∑ i, δ i) = z → ∀ i, δ i = θ) ∧
              ((∃ p, C p ≠ 0 ∧ (pure → Function.Surjective (free p) → iso)) → iso)) := by
  classical
  intro k K _ _ _ _ _ _ q m w hq hw hm O inc t reg' Λ D' e' pair' θ' I' J' W' a z u
    hi hr root' coord ok scale step' U V hu hv hcol T M _ _ _ _ _ B C loc frame old
    hloc hinj hframe hsupp hcrit hold hcomp hvan pure cut free
  have ha (i : I) : root (a i) ∧ 0 ≤ a i := by
    have hh : a i ∈ Set.range a := ⟨i, rfl⟩
    rw [hr] at hh
    exact ⟨(root_iff _).mpr hh.1, hh.2⟩
  have hc (r : D) (hr' : root r) (hp : 0 ≤ r) : ∃ i, a i = r := by
    change r ∈ Set.range a
    rw [hr]
    exact ⟨(root_iff _).mp hr', hp⟩
  have equivReg (x : W K) : ok x ↔ regular k x := reg_components a ha hc x
  have surj : Function.Surjective B := by
    apply sep_surjective
    intro x hzero
    apply hinj x _ hzero
    intro j
    obtain ⟨f, hf, hj⟩ := hframe x j
    exact jet_reg f hf (fun n hn => (hj n hn).symm.trans (hzero (frame j n)))
  have hfree (p : T) (hp : C p ≠ 0) : Function.Surjective (free p) :=
    free_surj B C surj p hp
  have hforce (hn : ¬ Function.Surjective cut) : pure := by
    obtain ⟨x, hx⟩ := cut_obstructed B C surj hn
    have hx' : initial k q (loc x) := by
      refine initial_of_frame q hq a hc (loc x) (fun j n => C (frame j n))
        (fun i n => C (old i n)) ?_ hsupp hcrit hold ?_ ?_
      · intro j
        obtain ⟨f, hf, hj⟩ := hframe x j
        exact ⟨f, hf, fun n hn => (hx _).symm.trans (hj n hn)⟩
      · intro i f hn' hf n
        exact (hx _).symm.trans (hcomp x i f hn' hf n)
      · intro i h7 hj
        by_contra hne
        exact high_zero (ha i).1 hw hm h7 (hvan x i h7 hj hne)
    have hstep : step' = fun x i c => StatDF.step x (a i) c := rfl
    have hscale : scale = dilation k (K := K) := rfl
    refine enforce k K q a z u (loc x) hi ha hx' ?_ ?_
    · have hh : ∀ y : W K, regular k y →
          regular k (param k K ^ (2*q) • U (dilation k z y)) :=
        fun y hy => (equivReg _).mp (hcol y ((equivReg _).mpr hy))
      rw [hu, hstep] at hh
      dsimp only at hh
      exact hh
    · have h := (equivReg _).mp (hloc x)
      rw [hv, hstep, hscale] at h
      exact h
  refine ⟨fun h => by_contra fun hn => h (hforce hn), hfree, ?_⟩
  intro A F sp iso hiso
  constructor
  · intro h
    have hp := hforce (mt hiso h)
    refine ⟨hp, ?_, ?_⟩
    · intro i h7
      exact recover_series ((q : ℤ) * a i 7) (by positivity) (hp.2 i)
    · intro δ hd hs
      exact max_sum_root δ hd (hs.trans hp.1)
  · rintro ⟨p,hp,h⟩
    by_cases hcut : Function.Surjective cut
    · exact hiso hcut
    · exact h (hforce hcut) (hfree p hp)


theorem Conjectures.LanglandsBridges.StationaryFrozenDefectSupport : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
      (q : ℕ) (m w : ℤ), 0 < q → 0 < w → 30*w < m →
      let O := PowerSeries k
      let inc := algebraMap O K
      let t := inc PowerSeries.X
      let reg := fun x : K => ∃ a : O, inc a = x
      let Λ := Fin 8 → ℤ
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let pair := fun a b : Λ => D a b + D b a
      let θ : Λ := ![6,3,4,2,5,4,3,2]
      let I := Fin 120
      let J := Fin 8 ⊕ (Bool × I)
      let W := (Fin 8 → K) × (Λ → K)
      ∀ (a : I → Λ) (z : Λ) (u : I → K),
        Function.Injective a → Set.range a = {b | D b b = 1 ∧ ∀ i, 0 ≤ b i} →
        let root := fun p : Bool × I => if p.1 then a p.2 else -a p.2
        let coord := fun (x : W) => Sum.elim x.1 (fun p => x.2 (root p))
        let ok := fun x : W => ∀ j : J, reg (coord x j)
        let scale := fun (l : Λ) (x : W) =>
          ((x.1, fun b => t ^ (pair l b) * x.2 b) : W)
        let step := fun (x : W) (i : I) (c : K) =>
          let b := a i
          let h := ∑ j : Fin 8, (pair b (e j) : K) * x.1 j
          (((fun j => x.1 j - c * (b j : K) * x.2 (-b)),
            fun r => if D r r = 1 then x.2 r +
              (if r = b then c^2 * x.2 (-b) - c * h else 0) +
              (if D (r-b) (r-b) = 1 then
                (if D b (r-b) % 2 = 0 then c else -c) * x.2 (r-b) else 0)
              else x.2 r) : W)
        ∀ U V : W → W,
          U = (fun x => (List.finRange 120).reverse.foldl (fun y i => step y i (u i)) x) →
          V = (fun x => (List.finRange 120).foldl (fun y i => step y i (-u i)) x) →
          (∀ x, ok x → ok ((t ^ (2*q)) • U (scale z x))) →
          ∀ (T M : Type) [AddCommGroup T] [Module k T] [AddCommGroup M] [Module k M]
            [FiniteDimensional k M] (B : T →ₗ[k] (M →ₗ[k] k)) (C : T →ₗ[k] k)
            (loc : M → W) (frame : J → ℕ → T) (old : I → ℕ → T),
            (∀ x : M, ok (scale (-z) (V (loc x)))) →
            (∀ x : M, ok (loc x) → (∀ v, B v x = 0) → x = 0) →
            (∀ x : M, ∀ j : J, ∃ f : O,
              inc f = t^(2*q) * coord (loc x) j ∧
              ∀ n < 2*q, B (frame j n) x = PowerSeries.coeff n f) →
            (∀ (j : J) (n : ℕ), n < 2*q → C (frame j n) ≠ 0 →
              (∃ i, j = Sum.inr (false,i) ∧ a i = e 7) ∧ q ≤ n) →
            (∀ i, a i = e 7 → C (frame (Sum.inr (false,i)) q) ≠ 0) →
            (∀ (i : I) (n : ℕ), a i ≠ e 7 →
              (C (old i n) ≠ 0 ↔ n = 0 ∧ (∃ j, a i = e j))) →
            (∀ (x : M) (i : I) (f : O), a i ≠ e 7 → inc f = (loc x).2 (-a i) →
              ∀ n, B (old i n) x = PowerSeries.coeff n f) →
            (∀ (x : M) (i : I), 0 < a i 7 → reg ((loc x).2 (a i)) →
              (loc x).2 (a i) ≠ 0 → m * a i 7 ≤ (1 + ∑ j, a i j) * w) →
            let pure := z = q • θ ∧ ∀ i, reg (t ^ (-((q : ℤ) * a i 7)) * u i)
            let cut := fun v : T => (B v,C v)
            let free := fun (p : T) (v : T × k) => (B v.1 + v.2 • B p, C v.1)
            (¬ pure → Function.Surjective cut) ∧
            (∀ p, C p ≠ 0 → Function.Surjective (free p)) ∧
            ∀ (E F : ℤ → Type) (sp : ∀ i, E i → F i),
              let iso := ∀ i, Function.Bijective (sp i)
              (Function.Surjective cut → iso) →
              (¬ iso → pure ∧
                (∀ i, 0 < a i 7 → ∃ f : O, inc f = u i ∧
                  ∀ n : ℕ, (n : ℤ) < (q : ℤ) * a i 7 → PowerSeries.coeff n f = 0) ∧
                ∀ δ : Fin q → Λ, (∀ i, δ i = 0 ∨ D (δ i) (δ i) = 1) →
                (∑ i, δ i) = z → ∀ i, δ i = θ) ∧
              ((∃ p, C p ≠ 0 ∧ (pure → Function.Surjective (free p) → iso)) → iso)) := by
  exact StatDF.fromOrder (List.finRange 120).reverse StatDF.force
