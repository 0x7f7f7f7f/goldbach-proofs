import Mathlib
import Conjectures.TriangleLogSaving.Wc04.Convex
import Conjectures.TriangleLogSaving.Wc04.Sampling

/-! Fourier families for paired sign vectors. Requires NatFourier and the
ConvexCube estimates through LinearMoments. -/

namespace NatFourier

noncomputable section

open Finset ConvexCube
open scoped ComplexConjugate

/-- The two independent sign vectors give a single vector of differences. -/
def wave (p : ℕ) (n : ℝ) (Z : Finset ℕ) (k : ℕ) : (↥Z × Bool → ℝ) →ₗ[ℝ] ℂ where
  toFun z := (∑ q : ↥Z, ((z (q, false) - z (q, true) : ℝ) : ℂ) * χ p k q) /
    (Real.sqrt n : ℂ)
  map_add' z w := by
    simp only [Pi.add_apply, ← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro q _
    push_cast
    ring
  map_smul' t z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro q _
    push_cast
    ring

theorem wave_apply (p : ℕ) (n : ℝ) (Z : Finset ℕ) (k : ℕ) (z : ↥Z × Bool → ℝ) :
    wave p n Z k z =
      (∑ q : ↥Z, ((z (q, false) - z (q, true) : ℝ) : ℂ) * χ p k q) /
        (Real.sqrt n : ℂ) := rfl

/-- Conjugation gives the frequency -2k, and preserves real linearity. -/
def back (p : ℕ) (n : ℝ) (Z : Finset ℕ) (k : ℕ) : (↥Z × Bool → ℝ) →ₗ[ℝ] ℂ where
  toFun z := star (wave p n Z (2*k) z)
  map_add' z w := by rw [map_add, star_add]
  map_smul' t z := by simp

theorem back_apply (p : ℕ) (n : ℝ) (Z : Finset ℕ) (k : ℕ) (z : ↥Z × Bool → ℝ) :
    back p n Z k z = star (wave p n Z (2*k) z) := rfl

variable {p : ℕ} {n : ℝ} {Z T : Finset ℕ}

/-- The twist c costs no energy if it is nonzero modulo the prime period. -/
theorem wave_energy (hp : Nat.Prime p) (hn : 0 < n) (hZ : Z ⊆ range p)
    (hT : T ⊆ range p) {c : ℕ} (hc : ¬ p ∣ c) (z : ↥Z × Bool → ℝ) :
    (∑ k : ↥T, ‖wave p n Z (c * k.val) z‖ ^ 2) ≤
      2 * ((p : ℝ) / n) * ∑ i, (z i) ^ 2 := by
  let a (q : ℕ) : ℂ := if h : q ∈ Z then
    ((z (⟨q, h⟩, false) - z (⟨q, h⟩, true) : ℝ) : ℂ) else 0
  have ha (q : ↥Z) : a q = ((z (q, false) - z (q, true) : ℝ) : ℂ) := by
    simp only [a, dite_eq_left q.property]
  have hdiff : (∑ q ∈ Z, ‖a q‖ ^ 2) ≤ 2 * ∑ i, (z i) ^ 2 := by
    rw [← sum_coe_sort Z, Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, Fintype.sum_bool]
    nlinarith only [sq_nonneg (z (q, false) + z (q, true))]
  have hw (k : ℕ) : ‖wave p n Z k z‖ ^ 2 =
      ‖∑ q ∈ Z, a q * χ p k q‖ ^ 2 / n := by
    rw [wave_apply, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hn.le, ← sum_coe_sort Z]
    simp_rw [ha]
  rw [sum_coe_sort T (fun k => ‖wave p n Z (c*k) z‖ ^ 2)]
  refine (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)).trans ?_
  simp_rw [hw]
  rw [← sum_div, parseval hp hZ hc]
  calc
    _ ≤ (p : ℝ) * (2 * ∑ i, (z i) ^ 2) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity)) hn.le
    _ = _ := by ring

theorem wave_back_energy (hp : Nat.Prime p) (h3 : 3 < p) (hn : 0 < n)
    (hZ : Z ⊆ range p) (hT : T ⊆ range p) (z : ↥Z × Bool → ℝ) :
    (∑ k : ↥T, (‖wave p n Z k.val z‖ ^ 2 + ‖back p n Z k.val z‖ ^ 2)) ≤
      4 * ((p : ℝ) / n) * ∑ i, (z i) ^ 2 := by
  have h₁ := wave_energy hp hn hZ hT (c := 1) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) z
  have h₂ := wave_energy hp hn hZ hT (c := 2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) z
  simp only [one_mul] at h₁
  simp only [back_apply, norm_star, sum_add_distrib]
  linarith only [h₁, h₂]

theorem wave_back_apply (p : ℕ) (n : ℝ) (Z : Finset ℕ) (k : ℕ) (u v : ℂ)
    (z : ↥Z × Bool → ℝ) :
    u * wave p n Z k z + v * back p n Z k z =
      (∑ q : ↥Z, ((z (q, false) - z (q, true) : ℝ) : ℂ) *
        (u * χ p k q + v * conj (χ p (2*k) q))) / (Real.sqrt n : ℂ) := by
  rw [back_apply, wave_apply, wave_apply, Complex.star_def, map_div₀, Complex.conj_ofReal,
    map_sum, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- Opposite coefficients on the two independent signs give twice the variance. -/
private theorem paired_second (Z : Finset ℕ) (hn : 0 < n) (a : ℕ → ℂ) :
    mean (fun x : Vertex (↥Z × Bool) =>
      ‖(∑ q : ↥Z, ((sign x (q, false) - sign x (q, true) : ℝ) : ℂ) * a q) /
        (Real.sqrt n : ℂ)‖ ^ 2) = (2 * ∑ q ∈ Z, ‖a q‖ ^ 2) / n := by
  let w (i : ↥Z × Bool) : ℂ :=
    if i.2 then -(a i.1 / (Real.sqrt n : ℂ)) else a i.1 / (Real.sqrt n : ℂ)
  have he (x : Vertex (↥Z × Bool)) :
      (∑ q : ↥Z, ((sign x (q, false) - sign x (q, true) : ℝ) : ℂ) * a q) /
        (Real.sqrt n : ℂ) = ∑ i, (sign x i : ℂ) * w i := by
    rw [sum_div, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    simp only [Fintype.sum_bool, w, Complex.ofReal_sub, ite_true, Bool.false_eq_true, ite_false]
    ring
  simp_rw [he]
  rw [complex_sign_second, Fintype.sum_prod_type, ← sum_coe_sort Z, mul_sum, sum_div]
  refine sum_congr rfl fun q _ => ?_
  simp only [Fintype.sum_bool, w, ite_true, Bool.false_eq_true, ite_false,
    norm_neg, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn.le]
  ring

private theorem norm_row_sq (p k q : ℕ) (u v : ℂ) :
    ‖u * χ p k q + v * conj (χ p (2*k) q)‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * conj v * χ p (3*k) q).re := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, norm_mul, Complex.norm_conj, norm_χ,
    norm_χ, mul_one, mul_one, map_mul, starRingEnd_self_apply,
    show 3*k = k + 2*k by omega, χ_add]
  congr 3
  ring

/-- Only the sum at frequency 3k contributes to the off-diagonal term. -/
theorem wave_back_second (p : ℕ) (hn : 0 < n) (Z : Finset ℕ) (k : ℕ) (u v : ℂ) :
    mean (fun x => ‖u * wave p n Z k (sign x) + v * back p n Z k (sign x)‖ ^ 2) =
      (2 * (Z.card * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        2 * (u * conj v * ∑ q ∈ Z, χ p (3*k) q).re)) / n := by
  simp_rw [wave_back_apply]
  rw [paired_second Z hn (fun q => u * χ p k q + v * conj (χ p (2*k) q))]
  simp_rw [norm_row_sq]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, ← mul_sum]

theorem wave_back_second_bounds (hn : 0 < n) (hlo : n / 5 ≤ Z.card) (hhi : (Z.card : ℝ) ≤ n)
    {k : ℕ} (hk : ‖∑ q ∈ Z, χ p (3*k) q‖ ≤ (Z.card : ℝ) / 2) (u v : ℂ) :
    let m := mean (fun x => ‖u * wave p n Z k (sign x) + v * back p n Z k (sign x)‖ ^ 2)
    (‖u‖ ^ 2 + ‖v‖ ^ 2) / 5 ≤ m ∧ m ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hcross :
      |(u * conj v * ∑ q ∈ Z, χ p (3*k) q).re| ≤
        (Z.card : ℝ) / 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_mul, Complex.norm_conj]
    apply (mul_le_mul_of_nonneg_left hk (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) Z.card) (sq_nonneg (‖u‖ - ‖v‖))]
  rw [abs_le] at hcross
  have hsum : 0 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by positivity
  dsimp only
  rw [wave_back_second p hn]
  constructor
  · rw [le_div_iff₀ hn]
    linarith only [hcross.1, mul_le_mul_of_nonneg_right hlo hsum]
  · rw [div_le_iff₀ hn]
    linarith only [hcross.2, mul_le_mul_of_nonneg_right hhi hsum]

/-- Combined energy and sign-moment estimates on the retained frequencies. -/
theorem family_bound (hp : Nat.Prime p) (h3 : 3 < p) (hn : 0 < n)
    (hlo : n / 5 ≤ Z.card) (hhi : (Z.card : ℝ) ≤ n)
    (hZ : Z ⊆ range p) (hT : T ⊆ range p)
    (hgood : ∀ k ∈ T, ‖∑ q ∈ Z, χ p (3*k) q‖ ≤ (Z.card : ℝ) / 2) :
    ConvexCube.FamilyBound ((p : ℝ) / n)
      (fun k : ↥T => wave p n Z k.val) (fun k : ↥T => back p n Z k.val) where
  energy := wave_back_energy hp h3 hn hZ hT
  second k u v := wave_back_second_bounds hn hlo hhi (hgood k k.property) u v

end
end NatFourier

/-!
# Distinguishing a pair of sign patterns by a cubic Fourier statistic

Pass to a mixed difference, conditioning on each half of the free signs.
We require a lower bound only for the number of informative frequencies,
not independence of data at those frequencies.
-/

noncomputable section
namespace FourierContrast

open NatFourier FourCorners ConvexCube MixedCubic Finset
open scoped Classical

def observed (p : ℕ) (P : Finset ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ q ∈ P, (u q : ℂ) * χ p k q

def cubic (p : ℕ) (P : Finset ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  (observed p P u k)^2 * star (observed p P u (2*k))

def extend (S : Finset ℕ) (u : ℕ → ℝ) (J : Finset ℕ) (q : ℕ) :=
  if q ∈ S then u q else if q ∈ J then 1 else -1

def part (p : ℕ) (U : Finset ℕ) (x : ↥U → Bool) (k : ℕ) :=
  ∑ q : ↥U, (sign x q : ℂ) * χ p k q

/-- The free rows are disjoint from the prescribed pattern. -/
theorem expand {P S X Y : Finset ℕ} (hS : S ⊆ P)
    (hXY : Disjoint X Y) (h : X ∪ Y = P \ S)
    (p : ℕ) (u : ℕ → ℝ) (x : ↥X → Bool) (y : ↥Y → Bool) (k : ℕ) :
    observed p P (extend S u (subsetOf X Y x y)) k =
      observed p S u k + (part p X x k + part p Y y k) := by
  let J := subsetOf X Y x y
  let z (q : ℕ) := (extend S u J q : ℂ) * χ p k q
  have off (q : ℕ) (hq : q ∈ X ∪ Y) : q ∉ S := (mem_sdiff.mp (h ▸ hq)).2
  have sx : ∑ q ∈ X, z q = part p X x k := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro q _
    simp only [z, J, extend, ite_eq_right (off q (mem_union_left _ q.property)),
      mem_subsetOf_left hXY, sign]
  have sy : ∑ q ∈ Y, z q = part p Y y k := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro q _
    simp only [z, J, extend, ite_eq_right (off q (mem_union_right _ q.property)),
      mem_subsetOf_right hXY, sign]
  have ss : ∑ q ∈ S, z q = observed p S u k := by
    apply sum_congr rfl
    intro q hq
    simp only [z, extend, ite_eq_left hq]
  change ∑ q ∈ P, z q = _
  rw [← sum_sdiff hS, ← h, sum_union hXY, sx, sy, ss, add_comm]

theorem part_sub (p : ℕ) {n : ℝ} (hn : 0 < n)
    (Z : Finset ℕ) (x : ↥Z × Bool → Bool) (k : ℕ) :
    part p Z (pick x false) k - part p Z (pick x true) k =
      (Real.sqrt n : ℂ) * wave p n Z k (sign x) := by
  have hr : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  rw [wave_apply, mul_div_cancel₀ _ hr]
  unfold part
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by rw [Complex.ofReal_sub, sub_mul]; rfl

theorem star_part_sub (p : ℕ) {n : ℝ} (hn : 0 < n)
    (Z : Finset ℕ) (x : ↥Z × Bool → Bool) (k : ℕ) :
    star (part p Z (pick x false) (2*k)) - star (part p Z (pick x true) (2*k)) =
      (Real.sqrt n : ℂ) * back p n Z k (sign x) := by
  rw [← star_sub, part_sub p hn, star_mul, mul_comm, back_apply]
  simp

def accepts (p : ℕ) (P S T : Finset ℕ) (u v : ℕ → ℝ) (n : ℝ) (J : Finset ℕ) :=
  ∀ k ∈ T, ‖cubic p P (extend S u J) k - cubic p P (extend S v J) k‖ ≤ 2/n^3

def diff (p : ℕ) (S : Finset ℕ) (u v : ℕ → ℝ) (k : ℕ) :=
  observed p S u k - observed p S v k

theorem diff_sum (p : ℕ) (S : Finset ℕ) (u v : ℕ → ℝ) (k : ℕ) :
    diff p S u v k = ∑ q ∈ S, ((u q : ℂ) - v q) * χ p k q := by
  simp only [diff, observed, sub_mul, sum_sub_distrib]

/-- Each informative frequency bounds one bilinear summand on every
rectangle of successful assignments. -/
theorem small_entry {p : ℕ} {P S T X Y : Finset ℕ} {n : ℝ}
    (hS : S ⊆ P) (hXY : Disjoint X Y) (h : X ∪ Y = P \ S)
    {u v : ℕ → ℝ} (hn : 23 ≤ n)
    (x : ↥X × Bool → Bool) (y : ↥Y × Bool → Bool)
    (hrect : ∀ i j : Bool, accepts p P S T u v n
      (subsetOf X Y (pick x i) (pick y j)))
    {k : ℕ} (hk : k ∈ T) (hlarge : 2/n^2 < ‖diff p S u v k‖) :
    let A := diff p S u v k
    let B := star (diff p S u v (2*k))
    let m := amp A B
    ‖wave p n X k (sign x) *
        ((B/m) * wave p n Y k (sign y) + (A/m) * back p n Y k (sign y)) +
      back p n X k (sign x) * ((A/m) * wave p n Y k (sign y))‖ ≤ 1/256 := by
  have corner (i j : Bool) := hrect i j k hk
  simp only [cubic, expand hS hXY h, star_add] at corner
  have hpos : 0 < n := by linarith
  dsimp only [diff]
  rw [star_sub]
  exact MixedCubic.small hn hlarge (part_sub p hpos X x k) (star_part_sub p hpos X x k)
    (part_sub p hpos Y y k) (star_part_sub p hpos Y y k)
    (corner false false) (corner true false) (corner false true) (corner true true)

/-- A finite form. For an arbitrary support and fixed pair of signals,
only the two frequency conditions and the disjoint partition are needed. -/
theorem finite_tail {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p)
    {P S X Y T : Finset ℕ} (hpP : P ⊆ range p)
    (hS : S ⊆ P) (hXY : Disjoint X Y) (h : X ∪ Y = P \ S)
    (hT : T ⊆ range p) (ht : 0 < T.card) (hn : 23 ≤ (P.card : ℝ))
    (hx : (P.card:ℝ)/5 ≤ X.card) (hy : (P.card:ℝ)/5 ≤ Y.card)
    {u v : ℕ → ℝ}
    (hlarge : ∀ k ∈ T, 2/(P.card:ℝ)^2 < ‖diff p S u v k‖)
    (hgood : ∀ k ∈ T, ‖∑ q ∈ X, χ p (3*k) q‖ ≤ (X.card:ℝ)/2 ∧
      ‖∑ q ∈ Y, χ p (3*k) q‖ ≤ (Y.card:ℝ)/2)
    (g : Finset ℕ → Prop) (hg : ∀ J, g J → accepts p P S T u v P.card J) :
    ((((P \ S).powerset.filter g).card:ℝ) / (P \ S).powerset.card)^4 ≤
      (576+4/3+432*128^2) * Real.exp (-(T.card:ℝ) / (16*576*256^2*((p:ℝ)/P.card))) := by
  let n : ℝ := P.card
  have np : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have ps : X ∪ Y ⊆ P := h ▸ sdiff_subset
  have xs : X ⊆ P := subset_trans subset_union_left ps
  have ys : Y ⊆ P := subset_trans subset_union_right ps
  have cX : (X.card : ℝ) ≤ n := Nat.cast_le.mpr <| card_le_card xs
  have cY : (Y.card : ℝ) ≤ n := Nat.cast_le.mpr <| card_le_card ys
  have bX := family_bound hp h3 np hx cX (subset_trans xs hpP) hT (fun k hk => (hgood k hk).1)
  have bY := family_bound hp h3 np hy cY (subset_trans ys hpP) hT (fun k hk => (hgood k hk).2)
  let a (k : ↥T) := diff p S u v k
  let b (k : ↥T) := star (diff p S u v (2*k.val))
  let f (x : ↥X → Bool) (y : ↥Y → Bool) := g (subsetOf X Y x y)
  have normed (k : ↥T) : max ‖b k / amp (a k) (b k)‖ ‖a k / amp (a k) (b k)‖ = 1 :=
    normalized (a := a k) (b := b k) <| lt_of_lt_of_le
      (lt_trans (by positivity : 0 < 2/n^2) (hlarge k k.property)) (le_max_left ‖a k‖ ‖b k‖)
  rw [← h, subset_probability hXY g]
  apply (rect_bound f).trans
  have ht' : 0 < Fintype.card ↥T := by simpa using ht
  have hr : 0 < (p:ℝ)/n := div_pos (by exact_mod_cast hp.pos) np
  have tail := bilinear_tail (ι := ↥X × Bool) (κ := ↥Y × Bool) (τ := ↥T) hr ht'
    (fun k => wave p n X k) (fun k => back p n X k)
    (fun k => wave p n Y k) (fun k => back p n Y k) bX bY
    (fun k => b k / amp (a k) (b k)) (fun k => a k / amp (a k) (b k)) normed (rect f)
  rw [← Fintype.card_coe T]
  simp only [XX, YY, Vertex, Fintype.card_fun] at tail ⊢
  apply tail
  intro x y hxy
  have he : ∀ i j : Bool, accepts p P S T u v n
      (subsetOf X Y (pick x i) (pick y j)) :=
    fun i j => hg _ ((mem_filter.mp hxy).2 i j)
  apply le_trans (b := ∑ _ : ↥T, (1:ℝ)/256)
  · exact sum_le_sum fun k _ =>
      small_entry hS hXY h hn x y he k.property (hlarge k k.property)
  · simp [div_eq_mul_inv]

/-- Sampling and the four-corner estimate combine on any finite support.
It suffices to count informative frequencies on an initial subinterval. -/
theorem density {p a m M : ℕ} (hp : Nat.Prime p) (h3 : 3 < p)
    {P S : Finset ℕ} (hpP : P ⊆ range p) (hS : S ⊆ P) (hsize : 2 * S.card ≤ P.card)
    (hn : 23 ≤ (P.card : ℝ)) (hap : a + m ≤ p) (hMm : M ≤ m) (hm : 0 < M)
    (hceil : 100 * (p:ℝ) / Real.log P.card ≤ M)
    (hdiscard : 40 * (p:ℝ) / P.card ≤ (M:ℝ) / 2000000)
    {u v : ℕ → ℝ}
    (hc : M ≤ 1000000 * ((Ico a (a + M)).filter fun k =>
      2 / (P.card:ℝ)^2 < ‖∑ q ∈ S, ((u q : ℂ) - v q) * χ p k q‖).card)
    (g : Finset ℕ → Prop) (hg : ∀ J, g J → accepts p P S (Ico a (a + m)) u v P.card J)
    {c : ℝ}
    (hend : ∀ s δ : ℝ, 0 < (p:ℝ) → 100*p/Real.log P.card/2000000 ≤ s → 0 ≤ δ →
      δ^4 ≤ (576 + 4/3 + 432*128^2) * Real.exp (-s / (16*576*256^2*((p:ℝ)/P.card))) →
      δ ≤ Real.exp (-c*P.card/Real.log P.card)) :
    (((P \ S).powerset.filter g).card:ℝ) ≤
      ((P \ S).powerset.card:ℝ) * Real.exp (-c*P.card/Real.log P.card) := by
  let U := (Ico a (a + M)).filter fun k =>
    2 / (P.card:ℝ)^2 < ‖∑ q ∈ S, ((u q : ℂ) - v q) * χ p k q‖
  have hU : U ⊆ Ico a (a + m) := by
    intro k hk
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hk).1
    exact mem_Ico.mpr ⟨l, lt_of_lt_of_le r (Nat.add_le_add_left hMm a)⟩
  have hu' : U ⊆ range p := fun k hk =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp (hU hk)).2 hap)
  have hn' : 0 < (P.card:ℝ) := lt_of_lt_of_le (by norm_num) hn
  obtain ⟨X,Y,hxy,h,hx,hy⟩ := exists_partition hS hsize hn
  have ps : X ∪ Y ⊆ P := h ▸ sdiff_subset
  have xs : X ⊆ range p := subset_trans subset_union_left (subset_trans ps hpP)
  have ys : Y ⊆ range p := subset_trans subset_union_right (subset_trans ps hpP)
  obtain ⟨T,hT,cT,good⟩ := retain hp h3 xs ys hu' hn' hx hy
  have cu : (M:ℝ) ≤ 1000000 * (U.card:ℝ) := by
    change M ≤ 1000000 * U.card at hc
    exact_mod_cast hc
  have ct : (M:ℝ)/2000000 ≤ T.card := by linarith only [cT, hdiscard, cu]
  have ht : 0 < T.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ct)
  have hl (k : ℕ) (hk : k ∈ T) : 2/(P.card:ℝ)^2 < ‖diff p S u v k‖ := by
    rw [diff_sum]
    exact (mem_filter.mp (hT hk)).2
  have hδ := finite_tail hp h3 hpP hS hxy h (subset_trans hT hu') ht hn hx hy hl good g
    (fun J hj k hk => hg J hj k (hU (hT hk)))
  have den : 0 < ((P \ S).powerset.card:ℝ) := by rw [card_powerset]; positivity
  rw [mul_comm, ← div_le_iff₀ den]
  exact hend T.card _ (by exact_mod_cast hp.pos)
    (le_trans (div_le_div_of_nonneg_right hceil (by norm_num)) ct) (by positivity) hδ

end FourierContrast
end
