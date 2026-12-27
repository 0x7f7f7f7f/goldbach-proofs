import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FieldSupply
import Mathlib
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FourierTools

section

/-!
Removing the constant box from the high frequencies.
All expectations on the dual use normalized counting measure.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Balance

variable {Ω X : Type*} [Fintype Ω]

def energy (f : Ω → ℂ) := 𝔼 i, ‖f i‖ ^ 2
def charge (a : Ω → ℝ) (f : Ω → ℂ) := 𝔼 i, a i * ‖f i‖ ^ 2
def pair (f j : ℂ) := (f * conj j).re
def mixed (f j : Ω → ℂ) := 𝔼 i, pair (f i) (j i)
def main (m : Ω → ℝ) (f j : Ω → ℂ) :=
  𝔼 i, m i * (2 * pair (f i) (j i) - ‖j i‖ ^ 2)

lemma pair_symm (z w : ℂ) : pair z w = pair w z := by
  simp only [pair, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma diff (z w : ℂ) : ‖z-w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * pair z w := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, pair, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma pair_bound (z w : ℂ) : |pair z w| ≤ ‖z‖ * ‖w‖ := by
  simpa only [norm_mul, RCLike.norm_conj, pair] using
    Complex.abs_re_le_norm (z * conj w)

lemma pair_point (z w : ℂ) {s : ℝ} (hs : 0 < s) (d : ℝ) (hd : 0 ≤ d) :
    2 * d * |pair z w| ≤ s * ‖z‖ ^ 2 + s⁻¹ * (d ^ 2 * ‖w‖ ^ 2) := by
  apply (mul_le_mul_of_nonneg_left (pair_bound z w) (mul_nonneg (by norm_num) hd)).trans
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add, ← mul_assoc s s⁻¹, mul_inv_cancel₀ hs.ne']
  nlinarith only [sq_nonneg (s * ‖z‖ - d * ‖w‖)]

/-- The term involving the constant box only needs a squared loss at the cutoff. -/
lemma residual_point (z w : ℂ) {s a : ℝ} (hs : 0 < s) (ha : a ≤ 1) :
    a * ‖z-w‖ ^ 2 ≤ a * ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * pair z w +
      s * ‖z‖ ^ 2 + s⁻¹ * ((1-a)^2 * ‖w‖ ^ 2) := by
  rw [diff]
  have hd := sub_nonneg.mpr ha
  have e := (mul_le_mul_of_nonneg_left (le_abs_self (pair z w))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)).trans (pair_point z w hs _ hd)
  linarith only [e, mul_nonneg hd (sq_nonneg ‖w‖)]

def miss (a : Ω → ℝ) (j : Ω → ℂ) := 𝔼 i, (1-a i)^2 * ‖j i‖ ^ 2

theorem residual (f j : Ω → ℂ) {s : ℝ} (hs : 0 < s) (a : Ω → ℝ)
    (ha : ∀ i, a i ≤ 1) :
    charge a (f-j) ≤ charge a f + energy j - 2 * mixed f j +
      s * energy f + s⁻¹ * miss a j := by
  have h := expect_le_expect (s := univ) fun i _ => residual_point (f i) (j i) hs (ha i)
  simpa only [charge, Pi.sub_apply, energy, mixed, miss, expect_add_distrib,
    expect_sub_distrib, ← mul_expect] using h

lemma tail_point (z w : ℂ) {s m a : ℝ} (hs : 0 < s) (hm : |m| ≤ 1)
    (ha : 0 ≤ a) (hu : a ≤ 1) :
    m * (2 * pair z w - ‖w‖ ^ 2) - s * ‖z‖ ^ 2 -
      (1 + s⁻¹) * ((1-a) * ‖w‖ ^ 2) ≤ a * m * (2 * pair z w - ‖w‖ ^ 2) := by
  have hp : m * pair z w ≤ |pair z w| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hm
  have hw := mul_le_mul_of_nonneg_right (abs_le.mp hm).1 (sq_nonneg ‖w‖)
  have he : m * (2 * pair z w - ‖w‖ ^ 2) ≤
      s * ‖z‖ ^ 2 + (1+s⁻¹) * ‖w‖ ^ 2 := by
    linarith only [hw,hp,pair_point z w hs 1 zero_le_one]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu),
    mul_nonneg ha (mul_nonneg hs.le (sq_nonneg ‖z‖))]

theorem split (m a : Ω → ℝ) (f j : Ω → ℂ)
    (hm : ∀ i, |m i| ≤ 1) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    charge ((1-a)*m) f + charge (a*m) (f-j) + main m f j -
      s * energy f - (1+s⁻¹) * charge (1-a) j ≤ charge m f := by
  have h := expect_le_expect (s := univ) fun i _ =>
    tail_point (f i) (j i) hs (hm i) (ha i) (hu i)
  have e :
      charge ((1-a)*m) f + charge (a*m) (f-j) +
        (𝔼 i, a i * m i * (2 * pair (f i) (j i) - ‖j i‖ ^ 2)) = charge m f := by
    unfold charge
    rw [← expect_add_distrib, ← expect_add_distrib]
    apply expect_congr rfl
    intro i _
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, diff]
    ring
  simp only [expect_sub_distrib, ← mul_expect] at h
  rw [← e]
  simp only [charge, main, energy, Pi.sub_apply, Pi.one_apply]
  linarith only [h]
end Cubic169.Balance

end
end

section

/-!
The finite inequality used to combine the bounds on the two sides of the cutoff.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Balance

variable {Ω X : Type*} [Fintype Ω] {s C : ℝ}

def residualCost (s : ℝ) (w : Ω → ℝ) (f j : Ω → ℂ) :=
  charge w f + energy j - 2 * mixed f j + s * energy f + s⁻¹ * miss w j

lemma lower (a m : Ω → ℝ) (f j : Ω → ℂ) (S : Finset X)
    (d : X → ℝ) (w : X → Ω → ℝ) (F J : X → Ω → ℂ)
    (hm : ∀ i, |m i| ≤ 1) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 1)
    (hs : 0 < s) (hd : ∀ x ∈ S, 0 ≤ d x) (hw : ∀ x ∈ S, ∀ i, w x i ≤ 1)
    (hk : -(∑ x ∈ S, d x * charge (w x) (F x-J x)) ≤ charge (a*m) (f-j)) :
    charge ((1-a)*m) f + main m f j - s * energy f - (1+s⁻¹) * charge (1-a) j -
      ∑ x ∈ S, d x * residualCost s (w x) (F x) (J x) ≤ charge m f := by
  have h :
      ∑ x ∈ S, d x * charge (w x) (F x-J x) ≤
      ∑ x ∈ S, d x * residualCost s (w x) (F x) (J x) := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hd x hx)
    exact residual (F x) (J x) hs (w x) (hw x hx)
  linarith only [split m a f j hm ha hu hs, hk, h]

lemma residualCost_upper {w : Ω → ℝ} {f j : Ω → ℂ} {u : ℝ}
    (hc : charge w f ≤ (2+u)*C) (hj : energy j ≤ (1+u)*C)
    (hx : (1-u)*C ≤ mixed f j) (hf : s * energy f ≤ u*C)
    (hb : s⁻¹ * miss w j ≤ u*C) :
    residualCost s w f j ≤ (1+6*u)*C := by
  unfold residualCost
  linarith only [hc,hj,hx,hf,hb]

theorem combine (a m : Ω → ℝ) (f j : Ω → ℂ) (S : Finset X)
    (d : X → ℝ) (w : X → Ω → ℝ) (F J : X → Ω → ℂ)
    (hm : ∀ i, |m i| ≤ 1) (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, a i ≤ 1)
    (hs : 0 < s) (hd : ∀ x ∈ S, 0 ≤ d x) (hw : ∀ x ∈ S, ∀ i, w x i ≤ 1)
    (hk : -(∑ x ∈ S, d x * charge (w x) (F x-J x)) ≤ charge (a*m) (f-j))
    {u D : ℝ} (hC : 0 < C) (hu : 0 < u)
    (hD : 22*u*D ≤ D - ∑ x ∈ S, d x) (hp : 0 < D)
    (hlo : -u*(D*C) ≤ charge ((1-a)*m) f)
    (hh : (1-u)*(D*C) ≤ main m f j)
    (hf : s * energy f ≤ u*(D*C)) (hj : (1+s⁻¹) * charge (1-a) j ≤ u*(D*C))
    (hQ : ∀ x ∈ S, charge (w x) (F x) ≤ (2+u)*C)
    (hJ : ∀ x ∈ S, energy (J x) ≤ (1+u)*C)
    (hX : ∀ x ∈ S, (1-u)*C ≤ mixed (F x) (J x))
    (hF : ∀ x ∈ S, s * energy (F x) ≤ u*C)
    (hB : ∀ x ∈ S, s⁻¹ * miss (w x) (J x) ≤ u*C) :
    0 < charge m f := by
  have hle :
      ∑ x ∈ S, d x * residualCost s (w x) (F x) (J x) ≤
      (∑ x ∈ S, d x) * ((1+6*u)*C) := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hd x hx)
    exact residualCost_upper (hQ x hx) (hJ x hx) (hX x hx) (hF x hx) (hB x hx)
  have h' := mul_le_mul_of_nonneg_right hD hC.le
  have h'' : ∑ x ∈ S, d x ≤ D := by linarith only [hD,mul_pos hu hp]
  refine lt_of_lt_of_le ?_ (lower a m f j S d w F J hm ha ht hs hd hw hk)
  linarith only [hlo,hh,hf,hj,hle,h',mul_pos (mul_pos hu hp) hC,
    mul_le_mul_of_nonneg_right h'' (mul_pos hu hC).le]

end Cubic169.Balance

end
end

section

/-!
Orthogonality along a fixed modulus.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Twist

variable {G X H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup X]
  [Fintype X] [DecidableEq X] [Fintype H]
open Balance

abbrev D (G : Type*) [AddCommGroup G] := AddChar G ℂ

def turn (π : G →+ X) (ξ : D G) (η : D X) : D G :=
  ξ + η.compAddMonoidHom π

omit [Fintype G] [Fintype X] [DecidableEq X] in
lemma applied (π : G →+ X) (ξ : D G) (η : D X) (x : G) :
    turn π ξ η x = ξ x * η (π x) := by rfl

omit [DecidableEq X] in
lemma invariant_avg (π : G →+ X) (f : D G → ℝ) :
    (𝔼 ξ, 𝔼 η, f (turn π ξ η)) = 𝔼 ξ, f ξ := by
  rw [expect_comm]
  have h (η : D X) : (𝔼 ξ, f (turn π ξ η)) = 𝔼 ξ, f ξ :=
    Fintype.expect_equiv (Equiv.addRight (η.compAddMonoidHom π)) _ _ (by intro; rfl)
  simp_rw [h, expect_const univ_nonempty]

def expansion (S : Finset X) (v : X → ℂ) (η : D X) : ℂ := ∑ x ∈ S, η x * v x

def term (b z w : ℂ) : ℝ := (b * z * conj w).re

def arc (S : Finset X) (u : X) (b : ℂ) (v : X → ℂ) : ℝ :=
  ∑ x ∈ S, if x+u ∈ S then term b (v x) (v (x+u)) else 0

def form (S : Finset X) (u : H → X) (b : H → ℂ) (v : X → ℂ) : ℝ :=
  𝔼 h, arc S (u h) (b h) v

omit [DecidableEq X] in
lemma twist_term (η : D X) (x y u : X) (b z w : ℂ) :
    b * η u * (η x * z) * conj (η y * w) =
      η (x + u - y) * (b * z * conj w) := by
  rw [AddChar.map_sub_eq_div, AddChar.map_add_eq_mul, div_eq_mul_inv,
    AddChar.inv_apply_eq_conj,map_mul]
  ring

lemma extract (S : Finset X) (u : X) (b : ℂ) (v : X → ℂ) :
    (𝔼 η : D X, (b * η u).re * ‖expansion S v η‖^2) = arc S u b v := by
  have he (η : D X) :
      (b * η u).re * ‖expansion S v η‖^2 =
      (b * η u * expansion S v η * conj (expansion S v η)).re := by
    rw [mul_assoc (b * η u), Complex.mul_conj, Complex.re_mul_ofReal,
      Complex.normSq_eq_norm_sq]
  simp_rw [he, expansion, map_sum, mul_sum, sum_mul, twist_term]
  rw [← Complex.re_expect, expect_sum_comm, Complex.re_sum]
  simp_rw [expect_sum_comm, Complex.re_sum]
  rw [sum_comm]
  unfold arc
  refine sum_congr rfl fun x hx => ?_
  simp_rw [← expect_mul, AddChar.expect_apply_eq_ite, sub_eq_zero, ite_mul, one_mul,
    zero_mul, apply_ite Complex.re, Complex.zero_re]
  simp only [sum_ite_eq, term]

lemma orbit (π : G →+ X) (S : Finset X) (u : H → X) (b : D G → H → ℂ)
    (m a : D G → ℝ) (f : D G → ℂ) (v : D G → X → ℂ)
    (hm : ∀ ξ η, m (turn π ξ η) = 𝔼 h, (b ξ h * η (u h)).re)
    (ha : ∀ ξ η, a (turn π ξ η) = a ξ)
    (hv : ∀ ξ η, f (turn π ξ η) = expansion S (v ξ) η) :
    charge (a*m) f = 𝔼 ξ, a ξ * form S u (b ξ) (v ξ) := by
  unfold charge
  rw [← invariant_avg π]
  refine expect_congr rfl fun ξ _ => ?_
  simp only [Pi.mul_apply, ha, hm, hv, mul_assoc, ← mul_expect, form]
  congr 1
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun h _ => extract S (u h) (b ξ h) (v ξ)

lemma parse_expansion (S : Finset X) (v : X → ℂ) :
    (𝔼 η, ‖expansion S v η‖ ^ 2) = ∑ x ∈ S, ‖v x‖^2 := by
  have e := extract S 0 1 v
  simpa only [arc,term, AddChar.map_zero_eq_one, mul_one, Complex.one_re, one_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using (show (𝔼 η, (1 * η (0:X)).re * ‖expansion S v η‖ ^ 2) =
      ∑ x ∈ S, term 1 (v x) (v x) by
      rw [e, arc]
      apply sum_congr rfl
      intro x hx
      rw [add_zero, ite_eq_left hx])

theorem disjoint (π : G →+ X) (S : Finset X) (a : D G → ℝ)
    (ha : ∀ ξ η, a (turn π ξ η) = a ξ) (f : D G → ℂ) (v : D G → X → ℂ)
    (hv : ∀ ξ η, f (turn π ξ η) = expansion S (v ξ) η) :
    charge a f = ∑ x ∈ S, charge a (fun i => v i x) := by
  unfold charge
  rw [← invariant_avg π, ← expect_sum_comm]
  apply expect_congr rfl
  intro i _
  simp only [ha, hv, ← mul_expect, parse_expansion, mul_sum]

end Cubic169.Twist

end
end

section

/-!
Splitting waves by residue and the unit symbol by congruence labels.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Cell

open Edge Twist Balance

variable {N : ℕ} [NeZero N] {X H : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] [Fintype H] [DecidableEq H]

def part (r : Triple → X) (P : Finset Triple) (x : X) :=
  P.filter fun y => r y = x

def slice (r : Triple → X) (P : Finset Triple) (ξ : Freq N) (x : X) :=
  wave (part r P x) ξ

omit [NeZero N] [Fintype X] in
lemma wave_turn (π : Grid N →+ X) (S : Finset X) (P : Finset Triple)
    (hp : ∀ y ∈ P, π (reduce N y) ∈ S) (ξ : Freq N) (η : D X) :
    wave P (turn π ξ η) = expansion S (slice (π.comp (reduce N)) P ξ) η := by
  unfold wave expansion slice part
  rw [← sum_fiberwise_of_maps_to hp]
  apply sum_congr rfl
  intro x _
  rw [wave, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [applied, show π (reduce N y) = x from (mem_filter.mp hy).2, mul_comm]

lemma wave_remainder (π : Grid N →+ X) (S : Finset X) (P Q : Finset Triple)
    (hp : ∀ y ∈ P, π (reduce N y) ∈ S) (hq : ∀ y ∈ Q, π (reduce N y) ∈ S)
    (c : ℝ) (ξ : Freq N) (η : D X) :
    wave P (turn π ξ η) - c * wave Q (turn π ξ η) =
      expansion S (fun x => slice (π.comp (reduce N)) P ξ x -
        c * slice (π.comp (reduce N)) Q ξ x) η := by
  rw [wave_turn π S P hp, wave_turn π S Q hq]
  simp only [expansion, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def packet (label : Triple → H) (U : Finset Triple) (h : H) :=
  U.filter fun u => label u = h

def ratio (label : Triple → H) (U : Finset Triple) (h : H) : ℝ :=
  (Fintype.card H : ℝ) * (packet label U h).card / U.card

def coeff (z : Triple) (label : Triple → H) (U : Finset Triple) (ξ : Freq N) (h : H) : ℂ :=
  𝔼 u ∈ packet label U h, ξ (reduce N (prod u z))

def adjusted (z : Triple) (label : Triple → H) (U : Finset Triple) (ξ : Freq N)
    (h : H) : ℂ := (ratio label U h : ℂ) * coeff z label U ξ h

def intensity (z : Triple) (label : Triple → H) (U : Finset Triple) (ξ : Freq N) : ℝ :=
  𝔼 h, ‖coeff z label U ξ h‖ ^ 2

lemma symbol_bound (z : Triple) (U : Finset Triple) (ξ : Freq N) :
    |symbol z U ξ| ≤ 1 := by
  by_cases h : U.Nonempty
  · apply (abs_expect_le _ _).trans
    exact expect_le h fun u _ => (Complex.abs_re_le_norm _).trans (AddChar.norm_apply _ _).le
  · simp [symbol, not_nonempty_iff_eq_empty.mp h]

omit [Fintype H] in
lemma coeff_bound (z : Triple) (label : Triple → H) (U : Finset Triple)
    (ξ : Freq N) (h : H) : ‖coeff z label U ξ h‖ ≤ 1 := by
  rw [coeff, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  by_cases he : (packet label U h).Nonempty
  · rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr he), one_mul]
    exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
  · simp [not_nonempty_iff_eq_empty.mp he]

omit [NeZero N] in
lemma adjust_sum (z : Triple) (label : Triple → H) (U : Finset Triple)
    (ξ : Freq N) (h : H) :
    adjusted z label U ξ h = (Fintype.card H : ℂ) / U.card *
      ∑ u ∈ packet label U h, ξ (reduce N (prod u z)) := by
  rw [adjusted, ratio, coeff, expect_eq_sum_div_card]
  push_cast
  by_cases he : (packet label U h).Nonempty
  · have hn : ((packet label U h).card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr he).ne'
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    rw [show ∀ a b c d : ℂ, a*b*c*(d*b⁻¹) = a*c*d*(b*b⁻¹) by intros; ring,
        mul_inv_cancel₀ hn, mul_one]
  · simp [not_nonempty_iff_eq_empty.mp he]

omit [Fintype H] [NeZero N] [DecidableEq X] [Fintype X] in
lemma coeff_turn (π : Grid N →+ X) (z : Triple) (label : Triple → H)
    (U : Finset Triple) (step : H → X)
    (hr : ∀ u ∈ U, π (reduce N (prod u z)) = step (label u))
    (ξ : Freq N) (η : D X) (h : H) :
    coeff z label U (turn π ξ η) h = coeff z label U ξ h * η (step h) := by
  unfold coeff
  rw [expect_mul]
  refine expect_congr rfl fun u hu => ?_
  obtain ⟨hU, rfl⟩ := mem_filter.mp hu
  rw [applied, hr u hU]

lemma intensity_turn (π : Grid N →+ X) (z : Triple) (label : Triple → H)
    (U : Finset Triple) (step : H → X)
    (hr : ∀ u ∈ U, π (reduce N (prod u z)) = step (label u))
    (ξ : Freq N) (η : D X) :
    intensity z label U (turn π ξ η) = intensity z label U ξ := by
  simp only [intensity, coeff_turn π z label U step hr, norm_mul, AddChar.norm_apply, mul_one]

variable [Nonempty H]

lemma symbol_avg (z : Triple) (label : Triple → H) (U : Finset Triple) (ξ : Freq N) :
    symbol z U ξ = 𝔼 h, (adjusted z label U ξ h).re := by
  unfold symbol
  rw [← Complex.re_expect, ← Complex.re_expect]
  congr 1
  simp_rw [adjust_sum, expect_eq_sum_div_card, ← mul_sum, packet,
    sum_fiberwise U label, card_univ]
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp

lemma symbol_turn (π : Grid N →+ X) (z : Triple) (label : Triple → H)
    (U : Finset Triple) (step : H → X)
    (hr : ∀ u ∈ U, π (reduce N (prod u z)) = step (label u))
    (ξ : Freq N) (η : D X) :
    symbol z U (turn π ξ η) = 𝔼 h, (adjusted z label U ξ h * η (step h)).re := by
  rw [symbol_avg z label]
  simp only [adjusted, coeff_turn π z label U step hr, mul_assoc]

end Cubic169.Cell

end
end

section

/-!
A twist-invariant cutoff, with boundary loss tested by one lift per residue.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Cell

open Edge Twist Balance
variable {N : ℕ} [NeZero N] {X H : Type*} [AddCommGroup X] [Fintype X]
    [Fintype H] [DecidableEq H]

def rms (b : H → ℂ) := Real.sqrt (𝔼 h, ‖b h‖^2)

omit [DecidableEq H] in
lemma rms_avg [Nonempty H] (b : H → ℂ) :
    (𝔼 h, ‖b h‖) ≤ rms b := by
  apply Real.le_sqrt_of_sq_le
  let v := 𝔼 h, ‖b h‖
  have hp : 0 ≤ 𝔼 h, (‖b h‖^2 - 2*v * ‖b h‖ + v^2) :=
    expect_nonneg fun h _ => by nlinarith [sq_nonneg (‖b h‖ - v)]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at hp
  unfold v at hp
  linarith

def gate (δ : ℝ) (b : H → ℂ) : ℝ := if δ ≤ rms b then 1 else 0

omit [DecidableEq H] in
lemma gate_nonneg (δ : ℝ) (b : H → ℂ) : 0 ≤ gate δ b := by
  unfold gate
  split <;> norm_num

omit [DecidableEq H] in
lemma gate_le (δ : ℝ) (b : H → ℂ) : gate δ b ≤ 1 := by
  unfold gate
  split <;> norm_num

lemma rms_turn (π : Grid N →+ X) (z : Triple) (label : Triple → H)
    (U : Finset Triple) (step : H → X)
    (hr : ∀ u ∈ U, π (reduce N (prod u z)) = step (label u))
    (ξ : Freq N) (η : D X) :
    rms (adjusted z label U (turn π ξ η)) = rms (adjusted z label U ξ) := by
  have he (h : H) : ‖adjusted z label U (turn π ξ η) h‖ = ‖adjusted z label U ξ h‖ := by
    simp only [adjusted, coeff_turn π z label U step hr, norm_mul, AddChar.norm_apply, mul_one]
  simp only [rms, he]

lemma gate_turn (π : Grid N →+ X) (z : Triple) (label : Triple → H) (δ : ℝ)
    (U : Finset Triple) (step : H → X)
    (hr : ∀ u ∈ U, π (reduce N (prod u z)) = step (label u))
    (ξ : Freq N) (η : D X) :
    gate δ (adjusted z label U (turn π ξ η)) = gate δ (adjusted z label U ξ) := by
  rw [gate, gate, rms_turn π z label U step hr]

variable [Nonempty H]

lemma major (z : Triple) (label : Triple → H) (U : Finset Triple) (ξ : Freq N) :
    |symbol z U ξ| ≤ rms (adjusted z label U ξ) := by
  rw [symbol_avg z label]
  exact (abs_expect_le _ _).trans ((expect_le_expect fun _ _ =>
    Complex.abs_re_le_norm _).trans (rms_avg _))

lemma adj_apply (z : Triple) (label : Triple → H) (U : Finset Triple) (ξ : Freq N)
    (e : H → ℂ) :
    (𝔼 h, adjusted z label U ξ h * e h) =
      𝔼 u ∈ U, ξ (reduce N (prod u z)) * e (label u) := by
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp_rw [adjust_sum, expect_eq_sum_div_card, mul_assoc, ← mul_sum, card_univ]
  rw [← sum_fiberwise U label (fun u => ξ (reduce N (prod u z)) * e (label u))]
  have hs (h : H) :
      (∑ u ∈ packet label U h, ξ (reduce N (prod u z))) * e h =
        ∑ u ∈ U with label u = h, ξ (reduce N (prod u z)) * e (label u) := by
    rw [sum_mul]
    exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
  simp_rw [hs]
  field_simp

def liftDiff (z : Triple) (label : Triple → H) (lift : H → Triple) (u : Triple) :=
  prod u z - lift (label u)

def anchor (z : Triple) (label : Triple → H) (U : Finset Triple) (lift : H → Triple)
    (ξ : Freq N) : ℝ := 𝔼 u ∈ U, (ξ (reduce N (liftDiff z label lift u))).re

theorem anchor_le (z : Triple) (label : Triple → H) (U : Finset Triple) (lift : H → Triple)
    (ξ : Freq N) (hu : U.Nonempty) :
    anchor z label U lift ξ ≤ min 1 rms (adjusted z label U ξ) := by
  refine le_min (expect_le hu fun _ _ => (Complex.re_le_norm _).trans
    (AddChar.norm_apply _ _).le) ?_
  unfold anchor liftDiff
  simp_rw [map_sub, AddChar.map_sub_eq_div, div_eq_mul_inv]
  rw [← Complex.re_expect, ← adj_apply z label U ξ (fun h => (ξ (reduce N (lift h)))⁻¹),
    Complex.re_expect]
  refine le_trans ?_ (rms_avg _)
  refine expect_le_expect fun h _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_inv, AddChar.norm_apply, inv_one, mul_one]


omit [DecidableEq H] [Nonempty H] in
lemma gate_loss {b : H → ℂ} {c w δ : ℝ} (hc : c ≤ min 1 (rms b))
    (hd : δ ≤ 1/2) (hw : min 1 (rms b) ≤ w) (ht : w ≤ 1) :
    1 - gate δ b ≤ 2 * (1-c) ∧ (1 - gate δ b * w)^2 ≤ 2 * (1-c) := by
  have h0 : 0 ≤ w := (le_min zero_le_one (Real.sqrt_nonneg _)).trans hw
  have h1 := hc.trans hw
  have h2 := hc.trans (min_le_right _ _)
  unfold gate
  split
  · rw [one_mul]
    constructor
    · linarith only [ht,h1]
    · nlinarith only [h0,ht,h1, mul_nonneg h0 (sub_nonneg.mpr ht)]
  · rw [zero_mul, sub_zero, one_pow]
    constructor <;> linarith

end Cubic169.Cell

end
end

section

/-!
Linear supports of the averaged quadratic norm.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Cell

open Balance

variable {H : Type*} [Fintype H]

lemma rms_nonneg (a : H → ℂ) : 0 ≤ rms a := Real.sqrt_nonneg _

lemma rms_sq (a : H → ℂ) : rms a ^ 2 = 𝔼 i, ‖a i‖^2 :=
  Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)

lemma rms_cont : Continuous (rms (H:=H)) := by
  unfold rms
  simp only [expect_eq_sum_div_card]
  fun_prop

lemma rms_limit [Nonempty H] {a : H → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ h, ‖a h‖ ≤ d) : rms a ≤ d :=
  Real.sqrt_le_iff.mpr ⟨hd,expect_le univ_nonempty fun h _ =>
    pow_le_pow_left₀ (norm_nonneg _) (ha h) _⟩

lemma prod_rms (a b : H → ℂ) : (𝔼 i, ‖a i‖ * ‖b i‖) ≤ rms a * rms b := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nonneg _) (rms_nonneg _))
  rw [mul_pow,rms_sq,rms_sq,expect_eq_sum_div_card,expect_eq_sum_div_card,
    expect_eq_sum_div_card,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖b i‖)) (by positivity)

lemma scalar_pair (a b : ℝ) (x y z : ℂ) :
    pair (a • x + b • y) z = a * pair x z + b * pair y z := by
  rw [pair,pair,pair,Complex.real_smul,Complex.real_smul,add_mul,Complex.add_re,
    mul_assoc, mul_assoc (b:ℂ), Complex.re_ofReal_mul,Complex.re_ofReal_mul]

lemma diagonal_pair (a : ℂ) : pair a a = ‖a‖^2 := by
  rw [pair,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def plane (b a : H → ℂ) : ℝ := (𝔼 i, pair (a i) (b i)) / rms b

lemma plane_cont (b : H → ℂ) : Continuous (plane b) := by
  unfold plane
  simp only [expect_eq_sum_div_card,pair]
  fun_prop

lemma plane_self (b : H → ℂ) : plane b b = rms b := by
  simp only [plane,diagonal_pair,← rms_sq]
  by_cases h : rms b = 0
  · rw [h]; norm_num
  · rw [sq,mul_div_cancel_right₀ _ h]

lemma plane_bound (b a : H → ℂ) : plane b a ≤ rms a := by
  unfold plane
  rcases (rms_nonneg b).eq_or_lt with h|h
  · rw [← h, div_zero]; exact rms_nonneg _
  · rw [div_le_iff₀ h]
    exact (expect_le_expect fun i _ => (le_abs_self _).trans (pair_bound (a i) (b i))).trans
      (prod_rms a b)

lemma plane_mix (t : H → ℂ) (x y : H → ℂ) (a b : ℝ) :
    plane t (a • x + b • y) = a * plane t x + b * plane t y := by
  simp only [plane,Pi.add_apply,Pi.smul_apply,scalar_pair,expect_add_distrib,← mul_expect]
  ring

end Cubic169.Cell

end
end

section

/-!
An odd directed loop. All estimates allow repeated vertices and repeated labels.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Cycle

open Balance Twist
open scoped Fin.CommRing

abbrev Vec := Fin 7 → ℂ

def size (v : Vec) : ℝ := ∑ i, ‖v i‖ ^ 2

def loss (p v : Vec) : ℝ := -(∑ i, term (p i) (v i) (v (i+1)))

def joint (p v : Vec) (i : Fin 7) : ℝ := ‖p i * v i + v (i+1)‖

lemma minus_norm (x : ℂ) : ‖-x‖ = ‖x‖ := by simp

lemma walk (p v : Vec) (hp : ∀ i, ‖p i‖ = 1) (a : Fin 7) (n : ℕ) :
    ‖v (a+(n:Fin 7)) - (∏ j ∈ range n, (-1:ℂ) * p (a+(j:Fin 7))) * v a‖ ≤
      ∑ j ∈ range n, joint p v (a+(j:Fin 7)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ, Nat.cast_succ, ← add_assoc]
    set z := ∏ j ∈ range n, (-1:ℂ) * p (a+(j:Fin 7))
    have h : v (a+(n:Fin 7)+1) - z * (-1 * p (a+(n:Fin 7))) * v a =
        (-p (a+(n:Fin 7))) * (v (a+(n:Fin 7)) - z * v a) + (p (a+(n:Fin 7)) * v (a+(n:Fin 7)) + v (a+(n:Fin 7)+1)) := by ring
    rw [h]
    apply (norm_add_le _ _).trans
    rw [norm_mul, minus_norm, hp, one_mul]
    exact add_le_add_left ih _

lemma close_walk (p v : Vec) (hp : ∀ i, ‖p i‖ = 1) (ht : ∏ i, p i = 1) (a : Fin 7) :
    2 * ‖v a‖ ≤ ∑ i, joint p v i := by
  have hp' : (∏ j ∈ range 7, p (a+(j:Fin 7))) = 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [Fin.cast_val_eq_self]
    exact (Fintype.prod_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)).trans ht
  have hs : (∑ j ∈ range 7, joint p v (a+(j:Fin 7))) = ∑ i, joint p v i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Fin.cast_val_eq_self]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have h := walk p v hp a 7
  rw [hs, prod_mul_distrib, hp', prod_const, card_range,
    show ((7:ℕ) : Fin 7) = 0 by decide, add_zero] at h
  have e : v a - (-1)^7 * 1 * v a = (2:ℂ) * v a := by ring
  rw [e, norm_mul] at h
  simpa using h

theorem joint_lower (p v : Vec) (hp : ∀ i, ‖p i‖ = 1) (ht : ∏ i, p i = 1) :
    (4/49) * size v ≤ ∑ i, joint p v i ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 7 => (1:ℝ)) (joint p v)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at cs
  have h (a : Fin 7) : 4 * ‖v a‖^2 ≤ 7 * ∑ i, joint p v i ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) (close_walk p v hp ht a) 2
    linarith only [cs,h]
  have h' := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h'
  unfold size
  linarith only [h']

lemma joint_re (p z w : ℂ) (hp : ‖p‖ = 1) :
    ‖p*z+w‖^2 = ‖z‖^2 + ‖w‖^2 + 2 * term p z w := by
  have h := diff (p*z) (-w)
  rw [sub_neg_eq_add, norm_mul, hp, one_mul, minus_norm] at h
  simpa only [term, pair, map_neg, mul_neg, Complex.neg_re, sub_neg_eq_add] using h

lemma size_shift (v : Vec) : (∑ i : Fin 7, ‖v (i+1)‖ ^ 2) = size v :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl

theorem spectral (p v : Vec) (hp : ∀ i, ‖p i‖ = 1) (ht : ∏ i, p i = 1) :
    loss p v ≤ (47/49) * size v := by
  have h := joint_lower p v hp ht
  simp_rw [joint, joint_re _ _ _ (hp _)] at h
  rw [sum_add_distrib, sum_add_distrib, size_shift, ← mul_sum] at h
  unfold loss
  unfold size at *
  linarith only [h]

end Cubic169.Cycle

end
end

section

/-!
The normalized loop cost as the supremum of continuous linear tests.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Cycle

open Balance Twist
open scoped NNReal

lemma term_bound (b z w : ℂ) : |term b z w| ≤ ‖b‖ * ((‖z‖^2 + ‖w‖^2)/2) := by
  refine (pair_bound (b*z) w).trans ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖z‖-‖w‖)]) (norm_nonneg _)

lemma size_nonneg (v : Vec) : 0 ≤ size v := sum_nonneg fun _ _ => sq_nonneg _

lemma loss_bound (p v : Vec) : loss p v ≤ ‖p‖ * size v := by
  unfold loss
  rw [← sum_neg_distrib]
  have h (i : Fin 7) :
      -term (p i) (v i) (v (i+1)) ≤ ‖p‖ * ((‖v i‖^2 + ‖v (i+1)‖^2)/2) := by
    exact (neg_le_abs _).trans ((term_bound _ _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (by positivity)))
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  rw [← mul_sum, ← sum_div, sum_add_distrib, size_shift]
  unfold size
  exact le_of_eq (by ring)

def test (p v : Vec) : ℝ := 49 / 47 * loss p v / size v

def cost (p : Vec) : ℝ := ⨆ v, test p v

lemma test_le {p v : Vec} {r : ℝ} (hr : 0 ≤ r) (hl : loss p v ≤ r * size v) :
    test p v ≤ 49/47 * r := by
  rcases (size_nonneg v).eq_or_lt with h|h
  · rw [test, ← h, div_zero]
    positivity
  · rw [test, div_le_iff₀ h, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)

lemma bounded (p : Vec) : BddAbove (Set.range (test p)) :=
  ⟨49 / 47 * ‖p‖, by
    rintro _ ⟨v,rfl⟩
    exact test_le (norm_nonneg _) (loss_bound p v)⟩

lemma test_cost (p v : Vec) : test p v ≤ cost p := le_ciSup (bounded p) v

lemma cost_nonneg (p : Vec) : 0 ≤ cost p := by
  have h := test_cost p 0
  simpa [test,size] using h

theorem loss_le (p v : Vec) : loss p v ≤ 47 / 49 * cost p * size v := by
  rcases (size_nonneg v).eq_or_lt with h|h
  · simpa only [← h, mul_zero] using loss_bound p v
  · have t := (div_le_iff₀ h).mp (test_cost p v)
    linarith only [t]

lemma test_add (p q v : Vec) : test (p+q) v = test p v + test q v := by
  simp only [test,loss,Pi.add_apply,term,add_mul,Complex.add_re, sum_add_distrib]
  ring

lemma test_smul (r : ℝ) (p v : Vec) : test (r • p) v = r * test p v := by
  simp only [test,loss,Pi.smul_apply,term,Complex.real_smul, mul_assoc, Complex.re_ofReal_mul,
    ← mul_sum]
  ring

lemma test_cont (v : Vec) : Continuous fun p : Vec => test p v := by
  unfold test loss term
  fun_prop

lemma cost_sub (p q : Vec) : cost p - cost q ≤ (49/47) * ‖p-q‖ := by
  rw [sub_le_iff_le_add]
  refine ciSup_le fun v => ?_
  calc
    test p v = test (p-q) v + test q v := by rw [← test_add, sub_add_cancel]
    _ ≤ _ := add_le_add (test_le (norm_nonneg _) (loss_bound _ _)) (test_cost q v)

theorem cost_cont : Continuous cost := by
  let k : ℝ≥0 := ⟨49 / 47,by norm_num⟩
  suffices LipschitzWith k cost from this.continuous
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  rw [Real.norm_eq_abs, abs_le]
  have h := cost_sub q p
  rw [norm_sub_rev] at h
  exact ⟨by change -(49 / 47 * ‖p-q‖) ≤ _; linarith only [h], cost_sub p q⟩

lemma cost_approx (p : Vec) {ε : ℝ} (he : 0 < ε) :
    ∃ v, cost p < test p v + ε := by
  obtain ⟨v,hv⟩ := exists_lt_of_lt_ciSup (f:=test p) (b:=cost p - ε) (sub_lt_self _ he)
  exact ⟨v,by linarith⟩

end Cubic169.Cycle

end
end

section

/-!
Conditional phase laws on the seven edges. The measure need not be a probability.
-/

open Finset MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Cycle

open Balance Twist
open scoped ENNReal

lemma integrated {μ : Measure Vec} [IsFiniteMeasure μ]
    (hi : ∀ i, Integrable (fun p : Vec => p i) μ) (v : Vec) :
    (∫ p, loss p v ∂μ) = loss (fun i => ∫ p, p i ∂μ) v := by
  have ht (i : Fin 7) :
      Integrable (fun p : Vec => term (p i) (v i) (v (i+1))) μ :=
    (((hi i).mul_const _).mul_const _).re
  unfold loss
  rw [integral_neg, integral_finsetSum _ (fun i _ => ht i)]
  congr 1
  apply sum_congr rfl
  intro i _
  have e := integral_re (((hi i).mul_const (v i)).mul_const (conj (v (i+1))))
  rw [integral_mul_const,integral_mul_const] at e
  exact e

lemma law_bound (μ : Measure Vec) [IsFiniteMeasure μ] (p : Vec)
    (hi : ∀ i, Integrable (fun y : Vec => y i) μ)
    (hμ : ∀ᵐ y ∂μ, (∀ i, ‖y i‖ = 1) ∧ ∏ i, y i = 1)
    (hp : ∀ i, ∫ y, y i ∂μ = p i) (v : Vec) :
    loss p v ≤ (47 / 49 * μ.real Set.univ) * size v := by
  have ih : Integrable (fun y => loss y v) μ := by
    exact (integrable_finsetSum univ (f := fun i (y : Vec) => term (y i) (v i) (v (i+1)))
      (fun i _ => (((hi i).mul_const _).mul_const _).re)).neg
  have he : (fun y => loss y v) ≤ᵐ[μ] (fun _ => 47/49 * size v) :=
    hμ.mono fun y hy => spectral y v hy.1 hy.2
  have lt := integral_mono_ae ih (integrable_const _) he
  rw [integrated hi, integral_const, smul_eq_mul, show (fun i => ∫ y, y i ∂μ) = p from funext hp] at lt
  linarith only [lt]

theorem cost_law (μ : Measure Vec) [IsFiniteMeasure μ] (p : Vec)
    (hi : ∀ i, Integrable (fun y : Vec => y i) μ)
    (hμ : ∀ᵐ y ∂μ, (∀ i, ‖y i‖ = 1) ∧ ∏ i, y i = 1)
    (hp : ∀ i, ∫ y, y i ∂μ = p i) :
    cost p ≤ μ.real Set.univ := by
  apply ciSup_le
  intro v
  have h := test_le (by positivity) (law_bound μ p hi hμ hp v)
  linarith only [h]

end Cubic169.Cycle

end
end

section

/-!
The local progress property of the admissible directed loops. A loop can use the same edge more than once.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Net

variable {X H Q : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]

def edges (S : Finset X) (u : H → X) : Finset (X × H) :=
  (S ×ˢ univ).filter fun e => e.1 + u e.2 ∈ S

omit [DecidableEq H] in
lemma mem_edges {S : Finset X} {u : H → X} {e : X × H} :
    e ∈ edges S u ↔ e.1 ∈ S ∧ e.1 + u e.2 ∈ S := by simp [edges]

def degree (S : Finset X) (u : H → X) : ℝ :=
  (edges S u).card / (Fintype.card H : ℝ)

structure Packing (S : Finset X) (u : H → X) (allow : (Fin 7 → H) → Prop)
    (Q : Type*) where
  C : Finset Q
  path : Q → Fin 7 → X × H
  wt : Q → ℝ
  mem : ∀ q ∈ C, ∀ i, (path q i).1 ∈ S
  move : ∀ q ∈ C, ∀ i, (path q i).1 + u (path q i).2 = (path q (i+1)).1
  labels : ∀ q ∈ C, allow (fun i => (path q i).2)
  pos : ∀ q ∈ C, 0 ≤ wt q
  budget : ∀ e ∈ edges S u,
    (∑ q ∈ C, ∑ i, if path q i = e then wt q else 0) ≤ (Fintype.card H : ℝ)⁻¹

end Cubic169.Net

end
end

section

/-!
Exact charge conservation for a weighted packing of admissible loops.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Net

open Twist
variable {X H Q : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {S : Finset X} {u : H → X} {allow : (Fin 7 → H) → Prop}

def endAt (u : H → X) (e : X × H) (j : Bool) := if j then e.1 else e.1+u e.2

def weight (b : H → ℂ) (v : X → ℂ) (u : H → X) (e : X × H) :=
  term (b e.2) (v e.1) (v (e.1+u e.2))

omit [DecidableEq H] in
lemma as_edges (S : Finset X) (u : H → X) (b : H → ℂ) (v : X → ℂ) :
    form S u b v = ∑ e ∈ edges S u, (Fintype.card H:ℝ)⁻¹ * weight b v u e := by
  rw [form,expect_eq_sum_div_card,card_univ,div_eq_inv_mul, ← mul_sum,
    edges,sum_filter,sum_product,sum_comm]
  simp only [arc,weight]

namespace Packing

variable (P : Packing S u allow Q)

def spent (e : X × H) := ∑ q ∈ P.C, ∑ i, if P.path q i = e then P.wt q else 0

def rem (e : X × H) := (Fintype.card H:ℝ)⁻¹ - P.spent e

lemma path_mem {q : Q} (hq : q ∈ P.C) (i : Fin 7) : P.path q i ∈ edges S u := by
  rw [mem_edges,P.move q hq i]
  exact ⟨P.mem q hq i,P.mem q hq _⟩

lemma rem_nonneg {e : X × H} (h : e ∈ edges S u) : 0 ≤ P.rem e :=
  sub_nonneg.mpr (P.budget e h)

lemma spent_sum (w : X × H → ℝ) :
    (∑ e ∈ edges S u, P.spent e * w e) = ∑ q ∈ P.C, P.wt q * ∑ i, w (P.path q i) := by
  simp only [spent,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq_of_mem _ _ _ (P.path_mem hq i)]

theorem account (w : X × H → ℝ) :
    (∑ e ∈ edges S u, (Fintype.card H:ℝ)⁻¹ * w e) =
    (∑ e ∈ edges S u, P.rem e * w e) + ∑ q ∈ P.C, P.wt q * ∑ i, w (P.path q i) := by
  rw [← P.spent_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← add_mul,rem,sub_add_cancel]

theorem degree_eq : degree S u =
    (∑ e ∈ edges S u, P.rem e) + 7 * ∑ q ∈ P.C, P.wt q := by
  have h := P.account (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← sum_mul] at h
  rw [degree,div_eq_mul_inv,h,mul_comm (7:ℝ)]

abbrev Post (X H Q : Type*) := ((X × H) × Bool) ⊕ (Q × Fin 7)

def posts : Finset (Post X H Q) := ((edges S u) ×ˢ univ).disjSum (P.C ×ˢ univ)

def owner : Post X H Q → X
  | .inl (e,j) => endAt u e j
  | .inr (q,i) => (P.path q i).1

def share : Post X H Q → ℝ
  | .inl (e,_) => P.rem e / 2
  | .inr (q,_) => 47 / 49 * P.wt q

lemma owner_mem {i : Post X H Q} (hi : i ∈ P.posts) : P.owner i ∈ S := by
  rcases i with ⟨e,j⟩ | ⟨q,i⟩
  · obtain ⟨hl,hr⟩ := mem_edges.mp (mem_product.mp (inl_mem_disjSum.mp hi)).1
    cases j
    · exact hr
    · exact hl
  · exact P.mem q (mem_product.mp (inr_mem_disjSum.mp hi)).1 i

lemma share_nonneg {i : Post X H Q} (hi : i ∈ P.posts) : 0 ≤ P.share i := by
  rcases i with ⟨e,j⟩ | ⟨q,i⟩
  · exact div_nonneg (P.rem_nonneg (mem_product.mp (inl_mem_disjSum.mp hi)).1) (by norm_num)
  · exact mul_nonneg (by norm_num) (P.pos q (mem_product.mp (inr_mem_disjSum.mp hi)).1)

theorem sum_shares : (∑ i ∈ P.posts, P.share i) =
    degree S u - 2/7 * ∑ q ∈ P.C, P.wt q := by
  rw [posts,sum_disjSum,sum_product,sum_product,P.degree_eq]
  simp only [share,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_sum,← sum_div]
  ring

end Packing

end Cubic169.Net

end
end

section

/-!
The prime sample in the coefficient box and its admissible residues.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Real Residue Cell
open scoped Topology

def primeBox (T : ℕ) := (box3 T).filter fun x => good x ∧ T^2 < nval x

lemma primeBox_mem {x : Triple} {T : ℕ} :
    x ∈ primeBox T ↔ ‖x‖ ≤ (T:ℝ) ∧ good x ∧ T^2 < nval x := by
  simp only [primeBox,mem_filter,box_mem]

lemma primeBox_sub (T : ℕ) : primeBox T ⊆ countSet 1 0 T := by
  intro x hx
  obtain ⟨hx,hg,_⟩ := primeBox_mem.mp hx
  exact mem_filter.mpr ⟨box_mem.mpr hx,hg,by simp [congruent]⟩

lemma primeBox_unit {m T : ℕ} {x : Triple} (hm : 0 < m) (ht : m ≤ T^2) (hx : x ∈ primeBox T) :
    IsUnit (res m x) := by
  obtain ⟨_,hg,hx⟩ := primeBox_mem.mp hx
  apply isUnit_residue
  exact (Nat.Prime.coprime_iff_not_dvd hg).mpr (fun hd => (not_le.mpr (ht.trans_lt hx))
    (Nat.le_of_dvd hm hd))

lemma norm_res {m : ℕ} {x y : Triple} (h : res m x = res m y) :
    (normForm x:ZMod m) = normForm y := by
  have hr := (Residue.reduce_eq m x y).mpr ((res_eq m x y).mp h)
  change ((x.1:ZMod m),(x.2.1:ZMod m),(x.2.2:ZMod m)) =
    ((y.1:ZMod m),(y.2.1:ZMod m),(y.2.2:ZMod m)) at hr
  simp only [Prod.mk.injEq] at hr
  simp only [normForm]
  push_cast
  rw [hr.1,hr.2.1,hr.2.2]

lemma res_one (m : ℕ) : res m one = 1 := by
  change Ideal.Quotient.mk (modulus m) (Field.ofTriple one) = 1
  rw [Field.ofTriple_one,map_one]

theorem residue_coprime {m : ℕ} {x : Triple} (hx : IsUnit (res m x)) :
    Nat.Coprime (nval x) m := by
  obtain ⟨y,hy⟩ := res_onto m (↑(hx.unit⁻¹))
  have hs : res m (prod x y) = res m one := by
    rw [res_mul,hy,res_one]
    exact hx.unit.val_inv
  have hz := norm_res hs
  rw [norm_prod, Int.cast_mul, show normForm one = 1 by decide, Int.cast_one] at hz
  have hu : IsUnit (normForm x : ZMod m) := ⟨⟨_,_,hz,by rw [mul_comm]; exact hz⟩,rfl⟩
  rw [← ZMod.isUnit_iff_coprime, nval, ← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 (normForm x) with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Int.cast_neg]
    exact hu.neg

theorem threshold : ∀ᶠ T : ℕ in atTop, (T:ℝ)^2 ≤ lowerCut T := by
  filter_upwards [eventually_gt_atTop 1,(tendsto_order.mp lower_log_limit).1 2 (by norm_num)]
    with T ht hl
  have ht' : (1:ℝ) < T := by exact_mod_cast ht
  have hp := log_pos ht'
  have hx := (lt_div_iff₀ hp).mp hl
  have hc : 0 < lowerCut (T:ℝ) := by unfold lowerCut; positivity
  rw [← Real.log_le_log_iff (by positivity) hc, Real.log_pow]
  push_cast
  exact hx.le

lemma prime_part {T m : ℕ} (a : Triple) :
    part (res m) (primeBox T) (res m a) =
      (countSet m a T).filter (fun x => T^2 < nval x) := by
  ext x
  simp only [part,primeBox,mem_filter,countSet,res_eq]
  tauto

end Cubic169.Supply

end
end

section

/-!
Removal of all prime norms at most T² and uniform estimates per invertible residue.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Real Residue Cell Cubic169.Field
open scoped Topology

lemma count_lower (m T : ℕ) (ht : (T:ℝ)^2 ≤ lowerCut T) (a : Triple) :
    (countSet m a T).card ≤
      (part (res m) (primeBox T) (res m a)).card + (low T (lowerCut T)).card := by
  rw [prime_part]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  by_cases h : T^2 < nval y
  · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hy).1,
      le_trans (show mass y ≤ (T:ℝ)^2 by unfold mass; exact_mod_cast le_of_not_gt h) ht⟩)

theorem cut_limit {m : ℕ} (hm : 0 < m) {x : Residue.Ring m} (hx : IsUnit x) :
    Tendsto (fun T : ℕ => ((part (res m) (primeBox T) x).card:ℝ) * log T / (T:ℝ)^3)
      atTop (𝓝 (density / phiK m)) := by
  obtain ⟨a,rfl⟩ := res_onto m x
  have h₁ := density_limit hm (residue_coprime hx)
  have h₂ := h₁.sub low_log_limit
  rw [sub_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁ ?_ ?_
  · filter_upwards [threshold,eventually_gt_atTop 1] with T ht hT
    have hT' : 1 < (T:ℝ) := by exact_mod_cast hT
    have h : ((countSet m a T).card:ℝ) ≤
        (part (res m) (primeBox T) (res m a)).card + ((low T (lowerCut T)).card:ℝ) := by
      exact_mod_cast count_lower m T ht a
    have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (log_pos hT').le)
      (show 0 ≤ (T:ℝ)^3 by positivity)
    unfold lowMass scaledCount
    rw [add_mul,add_div] at h'
    rw [div_mul_eq_mul_div]
    exact sub_le_iff_le_add.mpr h'
  · filter_upwards [eventually_gt_atTop 1] with T ht
    rw [prime_part,scaledCount]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _))
      (log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)).le) (by positivity)

def volume (T : ℕ) : ℝ := (2*(T:ℝ)+1)^3
def share (m T : ℕ) : ℝ := volume T / (m:ℝ)^3
def proportion (m : ℕ) : ℝ := (phiK m:ℝ) / (m:ℝ)^3
def constant (m : ℕ) : ℝ := (3 * dedekindZeta_residue K * proportion m)⁻¹
def rate (m T : ℕ) : ℝ := constant m / log T
def budget (m T : ℕ) : ℝ := rate m T ^ 2 * share m T

lemma volume_pos (T : ℕ) : 0 < volume T := by unfold volume; positivity
lemma phi_pos {m : ℕ} (hm : 0 < m) : 0 < phiK m := by
  let _ : Finite (O ⧸ modulus m) := quot_finite hm
  exact Nat.card_pos
lemma share_pos {m : ℕ} (hm : 0 < m) (T : ℕ) : 0 < share m T :=
  div_pos (volume_pos _) (by positivity)
lemma proportion_pos {m : ℕ} (hm : 0 < m) : 0 < proportion m :=
  div_pos (by exact_mod_cast phi_pos hm) (by positivity)
lemma constant_pos {m : ℕ} (hm : 0 < m) : 0 < constant m :=
  inv_pos.mpr (mul_pos (mul_pos (by norm_num) (dedekindZeta_residue_pos K)) (proportion_pos hm))
lemma rate_pos {m T : ℕ} (hm : 0 < m) (ht : 1 < T) : 0 < rate m T :=
  div_pos (constant_pos hm) (log_pos (by exact_mod_cast ht))
lemma budget_pos {m T : ℕ} (hm : 0 < m) (ht : 1 < T) : 0 < budget m T :=
  mul_pos (sq_pos_of_pos (rate_pos hm ht)) (share_pos hm T)

lemma scale_volume :
    Tendsto (fun T : ℕ => volume T / (T:ℝ)^3) atTop (𝓝 8) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have ha := (h.const_add 2).pow 3
  norm_num at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T ht
  simp only [volume,← div_pow]
  field_simp

lemma scale_rate {m : ℕ} (hm : 0 < m) :
    Tendsto (fun T : ℕ => rate m T * share m T * log T / (T:ℝ)^3)
      atTop (𝓝 (density / phiK m)) := by
  have ha := (scale_volume.div_const ((m:ℝ)^3)).const_mul (constant m)
  have eq : constant m * (8 / (m:ℝ)^3) = density / phiK m := by
    unfold constant proportion density
    have hf := phi_pos hm
    have hk := dedekindZeta_residue_pos K
    field_simp
  rw [eq] at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have hT := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  unfold rate share
  field_simp

theorem cut_relative {m : ℕ} (hm : 0 < m) {x : Residue.Ring m} (hx : IsUnit x) :
    Tendsto (fun T : ℕ => ((part (res m) (primeBox T) x).card:ℝ) / (rate m T * share m T))
      atTop (𝓝 1) := by
  have hp : 0 < density / (phiK m:ℝ) := div_pos density_pos (by exact_mod_cast phi_pos hm)
  have ha := (cut_limit hm hx).div (scale_rate hm) hp.ne'
  rw [div_self hp.ne'] at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have hT := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have ht' : 0 < (T:ℝ) := by positivity
  simp only [Pi.div_apply]
  field_simp

end Cubic169.Supply

end
end

section

/-!
# Two independent translation averages and a rectangular fourth moment

The two sets of shifts can have different sizes. We use a probability
average on each set, and counting measure on the set of translates.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Rect
variable {ι κ : Type*}

lemma avg_triangle (s : Finset ι) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

lemma avg_cs (s : Finset ι) (f g : ι → ℂ) :
    ‖𝔼 i ∈ s, f i * g i‖^2 ≤
       (𝔼 i ∈ s, ‖f i‖^2) * (𝔼 i ∈ s, ‖g i‖^2) := by
  have h := avg_triangle s (fun i => f i * g i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (expect_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖))

lemma avg_square (s : Finset ι) (f : ι → ℝ) :
    (𝔼 i ∈ s, f i)^2 ≤ 𝔼 i ∈ s, f i ^ 2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  simpa [expect_const h] using expect_mul_sq_le_sq_mul_sq s f (fun _ => (1:ℝ))

lemma sq_avg (s : Finset ι) (f : ι → ℂ) :
    (↑(‖𝔼 i ∈ s, f i‖^2) : ℂ) = 𝔼 i ∈ s, 𝔼 j ∈ s, f i * conj (f j) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [← mul_expect, ← expect_mul]
  congr 1
  simp [expect_eq_sum_div_card]

def rect (s : Finset ι) (t : Finset κ) (M : ι → κ → ℂ) : ℝ :=
  𝔼 i ∈ s, 𝔼 l ∈ s, ‖𝔼 j ∈ t, M i j * conj (M l j)‖ ^ 2

lemma rect_nonneg (s : Finset ι) (t : Finset κ) (M : ι → κ → ℂ) :
    0 ≤ rect s t M :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

lemma rect_eq (s : Finset ι) (t : Finset κ) (M : ι → κ → ℂ) :
    (rect s t M : ℂ) = 𝔼 i ∈ s, 𝔼 l ∈ s, 𝔼 j ∈ t, 𝔼 k ∈ t,
      M i j * conj (M l j) * conj (M i k) * M l k := by
  simp only [rect, Complex.ofReal_expect, sq_avg, map_mul, starRingEnd_self_apply, mul_assoc]

lemma gram_expand (s : Finset ι) (t : Finset κ) (M : ι → κ → ℂ) (f : ι → ℂ) :
    (↑(𝔼 j ∈ t, ‖𝔼 i ∈ s, f i * M i j‖^2) : ℂ) =
    𝔼 i ∈ s, 𝔼 l ∈ s, (f i * conj (f l)) * 𝔼 j ∈ t, M i j * conj (M l j) := by
  simp only [Complex.ofReal_expect, sq_avg, map_mul]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun l _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun j _ => by ring

lemma gram_bound (s : Finset ι) (t : Finset κ) (M : ι → κ → ℂ) (f : ι → ℂ) :
    (𝔼 j ∈ t, ‖𝔼 i ∈ s, f i * M i j‖^2)^2 ≤
      (𝔼 i ∈ s, ‖f i‖^2)^2 * rect s t M := by
  let F (p : ι × ι) := f p.1 * conj (f p.2)
  let G (p : ι × ι) := 𝔼 j ∈ t, M p.1 j * conj (M p.2 j)
  have h := avg_cs (s ×ˢ s) F G
  simp only [expect_product, F, G, ← gram_expand, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_mul, RCLike.norm_conj, mul_pow] at h
  simp only [← mul_expect, ← expect_mul] at h
  rw [pow_two (𝔼 i ∈ s, ‖f i‖^2)]
  exact h

theorem matrix_bound (s : Finset ι) (t : Finset κ) (M : ι → κ → ℂ)
    (f : ι → ℂ) (g : κ → ℂ) :
    ‖𝔼 j ∈ t, (𝔼 i ∈ s, f i * M i j) * g j‖^4 ≤
    (𝔼 i ∈ s, ‖f i‖^2)^2 * (𝔼 j ∈ t, ‖g j‖^2)^2 * rect s t M := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _)
    (avg_cs t (fun j => 𝔼 i ∈ s, f i * M i j) g) 2).trans
  rw [mul_pow, mul_right_comm _ _ (rect s t M)]
  exact mul_le_mul_of_nonneg_right (gram_bound s t M f) (sq_nonneg _)

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

omit [AddCommGroup Γ] [Fintype Γ] in
set_option maxHeartbeats 600000 in
lemma matrix_sum_bound (s : Finset ι) (t : Finset κ)
    (L : Finset Γ) (M : Γ → ι → κ → ℂ) (f : Γ → ι → ℂ) (g : Γ → κ → ℂ) :
    ‖∑ z ∈ L, 𝔼 j ∈ t, (𝔼 i ∈ s, f z i * M z i j) * g z j‖^4 ≤
      (∑ z ∈ L, 𝔼 i ∈ s, ‖f z i‖^4) * (∑ z ∈ L, 𝔼 j ∈ t, ‖g z j‖^4) *
      (L.card * ∑ z ∈ L, rect s t (M z)) := by
  let F z := 𝔼 i ∈ s, ‖f z i‖^2
  let G z := 𝔼 j ∈ t, ‖g z j‖^2
  let R z := rect s t (M z)
  let H z := 𝔼 j ∈ t, (𝔼 i ∈ s, f z i * M z i j) * g z j
  have hf z : 0 ≤ F z := expect_nonneg fun _ _ => sq_nonneg _
  have hg z : 0 ≤ G z := expect_nonneg fun _ _ => sq_nonneg _
  have hr z : 0 ≤ R z := rect_nonneg _ _ _
  have hh z : ‖H z‖ ≤ Real.sqrt (F z * G z) * Real.sqrt (Real.sqrt (R z)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, show (4:ℕ)=2*2 by decide, pow_mul (Real.sqrt (F z * G z)),
      Real.sq_sqrt (mul_nonneg (hf _) (hg _)),mul_pow, pow_mul (Real.sqrt (Real.sqrt (R z))),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hr _)]
    exact matrix_bound s t (M z) (f z) (g z)
  have h₁ := (norm_sum_le L H).trans (sum_le_sum fun z _ => hh z)
  have h₂ := (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    (sum_mul_sq_le_sq_mul_sq L (fun z => Real.sqrt (F z * G z))
      (fun z => Real.sqrt (Real.sqrt (R z))))
  simp only [Real.sq_sqrt (mul_nonneg (hf _) (hg _)), Real.sq_sqrt (Real.sqrt_nonneg _)] at h₂
  rw [show (4:ℕ)=2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul ((sum_mul_sq_le_sq_mul_sq L F G).trans ?_) ?_ (sq_nonneg _) (by positivity)
  · refine mul_le_mul (sum_le_sum ?_) (sum_le_sum ?_) (by positivity) (by positivity)
    · intro z _
      simpa only [F,G,pow_mul] using avg_square s (fun i => ‖f z i‖^2)
    · intro z _
      simpa only [F,G,pow_mul] using avg_square t (fun j => ‖g z j‖^2)
  · simpa [Real.sq_sqrt (hr _)] using
      sum_mul_sq_le_sq_mul_sq L (fun _ => (1:ℝ)) (fun z => Real.sqrt (R z))

def shifted (s : Finset Γ) (a F : Γ → ℂ) (x : Γ) : ℂ :=
  𝔼 i ∈ s, a i * F (x-i)

def translates (K : Γ → ℂ) (z i j : Γ) : ℂ := K (z+i+j)

lemma translate_sum (s t : Finset Γ) (K a b F G : Γ → ℂ) :
    ∑ x, K x * shifted s a F x * shifted t b G x =
    ∑ z, 𝔼 j ∈ t, (𝔼 i ∈ s, (a i * G (z+i)) * translates K z i j) * (b j * F (z+j)) := by
  simp only [shifted, mul_expect, expect_mul, ← expect_sum_comm]
  refine expect_congr rfl fun j _ => expect_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (i+j))
    (fun x : Γ => K x * (a i * F (x-i)) * (b j * G (x-j)))]
  apply sum_congr rfl
  intro z _
  simp only [Equiv.coe_addRight, translates, show z+(i+j)-i=z+j by abel,
    show z+(i+j)-j=z+i by abel, add_assoc]
  ring

lemma fourth_shift_sum (s L : Finset Γ) (a F : Γ → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    ∑ z ∈ L, 𝔼 i ∈ s, ‖a i * F (z+i)‖^4 ≤ ∑ z, ‖F z‖^4 := by
  simp only [norm_mul,ha,one_mul]
  rw [← expect_sum_comm]
  have hn : 0 ≤ ∑ z, ‖F z‖^4 := by positivity
  rcases s.eq_empty_or_nonempty with h|h
  · simpa [h] using hn
  apply expect_le h
  intro i _
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ L) (by intros; positivity)).trans
  exact (Equiv.sum_comp (Equiv.addRight i) (fun z => ‖F z‖^4)).le

theorem shifted_bound (s t L : Finset Γ) (K a b F G : Γ → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hL : ∀ z ∉ L, ∀ i ∈ s, ∀ j ∈ t, K (z+i+j) * G (z+i) * F (z+j) = 0) :
    ‖∑ x, K x * shifted s a F x * shifted t b G x‖^4 ≤
      (∑ x, ‖G x‖^4) * (∑ x, ‖F x‖^4) * (L.card * ∑ z ∈ L, rect s t (translates K z)) := by
  rw [translate_sum]
  rw [← sum_subset (subset_univ L)]
  · apply (matrix_sum_bound s t L (translates K)
      (fun z i => a i * G (z+i)) (fun z j => b j * F (z+j))).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul (fourth_shift_sum s L a G ha)
      (fourth_shift_sum t L b F hb) (by positivity) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun z _ => rect_nonneg _ _ _))
  · intro z _ hz
    simp only [expect_mul,translates]
    apply expect_eq_zero
    intro j hj
    apply expect_eq_zero
    intro i hi
    rw [show a i * G (z+i) * K (z+i+j) * (b j * F (z+j)) =
       a i * b j * (K (z+i+j) * G (z+i) * F (z+j)) by ring, hL z hz i hi j hj, mul_zero]

end Cubic169.Rect

end
end

section

/-!
# Exact spectral form of the rectangular average
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Rect

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

abbrev Dual (Γ : Type*) [AddCommGroup Γ] := AddChar Γ ℂ

def packet (s : Finset Γ) (k : Dual Γ) : ℂ := 𝔼 i ∈ s, k i

def superpose (c : Dual Γ → ℂ) (x : Γ) : ℂ := ∑ k, c k * k x

def atom (k l r h : Dual Γ) (z i i' j j' : Γ) :=
  k (z+i+j) * conj (l (z+i'+j)) * conj (r (z+i+j')) * h (z+i'+j')

lemma conj_eval (k : Dual Γ) (x : Γ) : conj (k x) = (-k) x := by
  rw [AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

lemma atom_split (k l r h : Dual Γ) (z i i' j j' : Γ) :
    atom k l r h z i i' j j' =
    (k-l-r+h) z * ((k-r) i * (h-l) i' * (k-l) j * (h-r) j') := by
  simp only [atom, AddChar.map_add_eq_mul, map_mul, conj_eval, sub_eq_add_neg, AddChar.add_apply]
  ring

lemma packet_inv (s : Finset Γ) (k : Dual Γ) : packet s (-k) = conj (packet s k) := by
  simp only [packet,← conj_eval, expect_eq_sum_div_card, map_div₀, map_sum, Complex.conj_natCast]

set_option maxHeartbeats 700000 in
lemma atom_avg (k l r h : Dual Γ) (s t : Finset Γ) :
    (𝔼 z, 𝔼 i ∈ s, 𝔼 i' ∈ s, 𝔼 j ∈ t, 𝔼 j' ∈ t, atom k l r h z i i' j j') =
    if k-l-r+h=0 then (↑(‖packet s (k-r)‖^2 * ‖packet t (k-l)‖^2) : ℂ) else 0 := by
  simp only [atom_split, ← mul_expect]
  rw [← expect_mul, AddChar.expect_eq_ite]
  split
  · rename_i hd
    have hs : h-l=-(k-r) := by linear_combination (norm := abel) hd
    have ht : h-r=-(k-l) := by linear_combination (norm := abel) hd
    rw [hs,ht]
    simp only [one_mul, ← expect_mul, ← mul_expect]
    change packet s (k-r) * packet s (-(k-r)) * packet t (k-l) * packet t (-(k-l)) = _
    rw [packet_inv,packet_inv,Complex.ofReal_mul,Complex.sq_norm,Complex.sq_norm,
        ← Complex.mul_conj,← Complex.mul_conj]
    ring
  · simp

def coefficient (c : Dual Γ → ℂ) (k l r h : Dual Γ) : ℂ :=
  c k * conj (c l) * conj (c r) * c h

set_option maxHeartbeats 600000 in
lemma atom_expand (c : Dual Γ → ℂ) (z i i' j j' : Γ) :
    superpose c (z+i+j) * conj (superpose c (z+i'+j)) *
      conj (superpose c (z+i+j')) * superpose c (z+i'+j') =
    ∑ k, ∑ l, ∑ r, ∑ h, coefficient c k l r h * atom k l r h z i i' j j' := by
  simp only [superpose, map_sum, map_mul]
  rw [sum_mul, sum_mul, sum_mul]
  apply sum_congr rfl
  intro k _
  conv_lhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro l _
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  exact sum_congr rfl fun h _ => by unfold coefficient atom; ring

set_option maxHeartbeats 700000 in
theorem spectrum (s t : Finset Γ) (c : Dual Γ → ℂ) :
    (↑(𝔼 z, rect s t (translates (superpose c) z)) : ℂ) =
      ∑ k, ∑ l, ∑ r, coefficient c k l r (l+r-k) *
        (↑(‖packet s (k-r)‖^2 * ‖packet t (k-l)‖^2) : ℂ) := by
  simp only [Complex.ofReal_expect, rect_eq, translates, atom_expand]
  simp only [expect_sum_comm, ← mul_expect,atom_avg]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  have he (h : Dual Γ) : k-l-r+h = 0 ↔ h=l+r-k := by
    constructor
    · intro e
      linear_combination (norm := abel) e
    · rintro rfl
      abel
  simp [he]

def intensity (a : Dual Γ → ℝ) (s : Finset Γ) (k : Dual Γ) :=
    ∑ r, a r * ‖packet s (k-r)‖^2

/- Allow all four spectral factors to be estimated by a single envelope.
Only the fourth factor requires the peak of the envelope. -/
set_option maxHeartbeats 800000 in
theorem spectrum_bound (s t : Finset Γ) {c : Dual Γ → ℂ} {a : Dual Γ → ℝ}
    (ha : ∀ k, ‖c k‖ ≤ a k) {B : ℝ} (hb : ∀ k, a k ≤ B) :
    (𝔼 z, rect s t (translates (superpose c) z)) ≤
       B * ∑ k, a k * intensity a s k * intensity a t k := by
  have hn k := (norm_nonneg _).trans (ha k)
  have h := spectrum s t c
  have h0 : 0 ≤ 𝔼 z, rect s t (translates (superpose c) z) :=
    expect_nonneg fun _ _ => rect_nonneg _ _ _
  rw [← Real.norm_of_nonneg h0, ← Complex.norm_real, h, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  unfold intensity
  rw [mul_sum, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [mul_sum, sum_mul, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : ‖coefficient c k l r (l+r-k)‖ ≤ a k * a l * a r * B := by
    simp only [coefficient, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (mul_le_mul (ha k) (ha l)
        (norm_nonneg _) (hn k)) (ha r) (norm_nonneg _) (mul_nonneg (hn k) (hn l)))
      ((ha _).trans (hb _)) (norm_nonneg _) (mul_nonneg (mul_nonneg (hn k) (hn l)) (hn r))
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end Cubic169.Rect

end
end

section

/-!
# A positive Fourier envelope evaluated on differences
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Rect

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def kernel (a : Dual Γ → ℝ) (z : Γ) : ℂ := superpose (fun k => a k) z

lemma kernel_zero (a : Dual Γ → ℝ) : kernel a 0 = ↑(∑ k, a k) := by
  simp [kernel,superpose]

lemma packet_square (s : Finset Γ) (k : Dual Γ) :
    (↑(‖packet s k‖^2) : ℂ) = 𝔼 i ∈ s, 𝔼 j ∈ s, k (i-j) := by
  rw [packet, sq_avg]
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    AddChar.inv_apply_eq_conj]

lemma kernel_packet (a : Dual Γ → ℝ) (s : Finset Γ) (k : Dual Γ) :
    (intensity a s k : ℂ) = 𝔼 i ∈ s, 𝔼 j ∈ s, k (i-j) * conj (kernel a (i-j)) := by
  simp only [intensity, kernel, superpose, Complex.ofReal_sum, Complex.ofReal_mul,
    packet_square, mul_expect, map_sum, map_mul, Complex.conj_ofReal, mul_sum,expect_sum_comm]
  apply sum_congr rfl
  intro r _
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg k, AddChar.add_apply, ← conj_eval]
  ring

lemma kernel_energy (a : Dual Γ → ℝ) (s : Finset Γ) :
    (∑ k, a k * intensity a s k) = 𝔼 i ∈ s, 𝔼 j ∈ s, ‖kernel a (i-j)‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,kernel_packet,Complex.ofReal_expect,
    Complex.sq_norm,← Complex.mul_conj,mul_expect, ← expect_sum_comm, ← mul_assoc,← sum_mul]
  rfl

omit [Fintype Γ] in
lemma average_split (s : Finset Γ) {a b : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (f : Γ → ℝ)
    (h0 : f 0 ≤ a) (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f (i-j) ≤ b) :
    (𝔼 i ∈ s, 𝔼 j ∈ s, f (i-j)) ≤ a / s.card + b := by
  rcases s.eq_empty_or_nonempty with h|h
  · simpa [h] using hb
  apply expect_le h
  intro i hi
  calc
    _ ≤ 𝔼 j ∈ s, ((if j=i then a else 0)+b) := by
      apply expect_le_expect
      intro j hj
      by_cases he : j=i
      · subst j; simpa using h0.trans (le_add_of_nonneg_right hb)
      simpa [he] using h1 i hi j hj (Ne.symm he)
    _ = _ := by rw [expect_add_distrib, expect_const h,expect_eq_sum_div_card]; simp [hi]

lemma intensity_nonneg {a : Dual Γ → ℝ} (ha : ∀ k, 0 ≤ a k) (s : Finset Γ)
    (k : Dual Γ) : 0 ≤ intensity a s k :=
  sum_nonneg fun r _ => mul_nonneg (ha r) (sq_nonneg _)

lemma intensity_bound {a : Dual Γ → ℝ} (ha : ∀ k, 0 ≤ a k) (s : Finset Γ)
    {M : ℝ} (hm : 0 ≤ M) (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖kernel a (i-j)‖ ≤ M)
    (k : Dual Γ) : intensity a s k ≤ (∑ r, a r) / s.card + M := by
  have h0 : 0 ≤ ∑ r, a r := sum_nonneg fun r _ => ha r
  rw [← Real.norm_of_nonneg (intensity_nonneg ha s k),← Complex.norm_real,kernel_packet]
  refine (avg_triangle _ _).trans ((expect_le_expect fun i _ => avg_triangle _ _).trans ?_)
  simp only [norm_mul,AddChar.norm_apply,one_mul,RCLike.norm_conj]
  exact average_split s h0 hm (fun x => ‖kernel a x‖)
    (by rw [kernel_zero,Complex.norm_real,Real.norm_of_nonneg h0]) hs

theorem kernel_bound (s t : Finset Γ) {c : Dual Γ → ℂ} {a : Dual Γ → ℝ}
    (ha : ∀ k, ‖c k‖ ≤ a k) {B M : ℝ} (hb : ∀ k, a k ≤ B)
    (hm : 0 ≤ M) (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖kernel a (i-j)‖ ≤ M)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ‖kernel a (i-j)‖ ≤ M) :
    (𝔼 z, rect s t (translates (superpose c) z)) ≤
      B * (((∑ k, a k) / s.card + M) * ((∑ k, a k)^2 / t.card + M^2)) := by
  have hn k := (norm_nonneg _).trans (ha k)
  have h0 : 0 ≤ ∑ k, a k := sum_nonneg fun k _ => hn k
  apply (spectrum_bound s t ha hb).trans
  apply mul_le_mul_of_nonneg_left _ ((hn 0).trans (hb _))
  refine le_trans (b := ((∑ k, a k) / s.card + M) * ∑ k, a k * intensity a t k) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [← mul_assoc, mul_comm _ (a k)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (intensity_bound hn s hm hs k) (hn _)) (intensity_nonneg hn t k)
  · rw [kernel_energy]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine average_split t (sq_nonneg _) (sq_nonneg _) (fun y => ‖kernel a y‖^2) ?_ ?_
    · rw [kernel_zero,Complex.norm_real,Real.norm_of_nonneg h0]
    · exact fun i hi j hj hij => pow_le_pow_left₀ (norm_nonneg _) (ht i hi j hj hij) 2

end Cubic169.Rect

end
end

section

/-!
# The large conductor estimate by two Fourier first moments
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Rect

open Fejer

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma circle_square (s : Finset Γ) {a : Γ → ℂ} (h : ∀ i, ‖a i‖ = 1) :
    (𝔼 k, ‖circle s id a k‖^2) = 1 / (s.card : ℝ) := by
  let f x := if x ∈ s then a x / (s.card : ℂ) else 0
  have hc (k : Dual Γ) : circle s id a k = wave f k := by
    simp only [circle, id_eq, expect_eq_sum_div_card, wave, f,
      ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [sum_div,div_mul_eq_mul_div]
  simp_rw [hc,wave_parseval]
  simp only [f,apply_ite norm, norm_zero, ite_pow, show (0:ℝ)^2=0 by norm_num,
    norm_div,h,Complex.norm_natCast, ← sum_filter, filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]
  by_cases h0 : (s.card:ℝ)=0
  · simp [h0]
  field_simp

lemma shifted_wave (s : Finset Γ) (a F : Γ → ℂ) (k : Dual Γ) :
    wave (shifted s a F) k = circle s id a k * wave F k := by
  have he : shifted s a F = synth (circle s id a * wave F) := by
    ext x : 1
    simp [synth_circle_mul,shifted]
  rw [he, wave_synth]; rfl

lemma shifted_first (s : Finset Γ) {a : Γ → ℂ} (h : ∀ i, ‖a i‖ = 1) (F : Γ → ℂ) :
    (𝔼 k, ‖wave (shifted s a F) k‖)^2 ≤ 1/s.card * ∑ x, ‖F x‖^2 := by
  simp_rw [shifted_wave, norm_mul]
  exact (expect_mul_sq_le_sq_mul_sq univ (fun k => ‖circle s id a k‖)
     (fun k => ‖wave F k‖)).trans_eq (by rw [circle_square s h, wave_parseval])

lemma wave_pair (F G : Γ → ℂ) (k : Dual Γ) :
    wave (F * G) k = 𝔼 l, wave F l * wave G (k-l) := by
  conv_lhs =>
    unfold wave
    arg 2
    ext x
    rw [Pi.mul_apply,← synth_wave F x]
  simp only [synth, expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun l _ => ?_
  conv_rhs => rhs; unfold wave
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [AddChar.sub_apply]
  ring

lemma packet_pairing {c : Dual Γ → ℂ} (F G : Γ → ℂ) {B : ℝ} (hb : ∀ k, ‖c k‖ ≤ B) :
    ‖∑ x, superpose c x * F x * G x‖ ≤
       (B * Fintype.card Γ) * (𝔼 k, ‖wave F k‖) * 𝔼 l, ‖wave G l‖ := by
  have he : ∑ x, superpose c x * F x * G x = ∑ k, c k * wave (F * G) k := by
    simp only [superpose,sum_mul,wave,Pi.mul_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring
  rw [he]
  apply (norm_sum_le _ _).trans
  have h (k : Dual Γ) : ‖c k * wave (F * G) k‖ ≤
      B * 𝔼 l, ‖wave F l‖ * ‖wave G (k-l)‖ := by
    rw [norm_mul,wave_pair]
    exact mul_le_mul (hb _) ((avg_triangle _ _).trans_eq (by simp only [norm_mul]))
      (norm_nonneg _) ((norm_nonneg _).trans (hb k))
  refine (sum_le_sum fun k _ => h k).trans_eq ?_
  rw [← mul_sum,← expect_sum_comm]
  have hs (l : Dual Γ) : (∑ k, ‖wave G (k-l)‖) = (Fintype.card Γ:ℝ) * 𝔼 k, ‖wave G k‖ := by
    refine (Equiv.sum_comp (Equiv.subRight l) (fun k => ‖wave G k‖)).trans ?_
    rw [expect_eq_sum_div_card,card_univ,AddChar.card_eq]
    have hp : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  simp_rw [← mul_sum, hs]
  rw [← expect_mul]
  ring

theorem high_conductor (s t : Finset Γ) {a b : Γ → ℂ} (F G : Γ → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    {c : Dual Γ → ℂ} {B : ℝ} (hc : ∀ k, ‖c k‖ ≤ B) :
    ‖∑ x, superpose c x * shifted s a F x * shifted t b G x‖^2 ≤
       (B * Fintype.card Γ)^2 * (1/s.card * ∑ x, ‖F x‖^2) *
         (1/t.card * ∑ x, ‖G x‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (packet_pairing _ _ hc) 2).trans
  rw [mul_pow,mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (shifted_first s ha F) (sq_nonneg _))
    (shifted_first t hb G) (sq_nonneg _) (by positivity)

end Cubic169.Rect

end
end
