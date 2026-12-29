import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeAggregate

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- A bounded function costs just four powers of its supremum
when replacing the square of a face mean by its absolute first moment. -/
theorem cube_le {F : ZMod P → ℝ} {B : ℝ} (hF : ∀ x, |F x| ≤ B) :
    cube F ≤ B^4 * (𝔼 i : ZMod P, 𝔼 j : ZMod P, |𝔼 x : ZMod P, face F i j x|) := by
  unfold cube
  rw [mul_expect]
  apply expect_le_expect
  intro i _
  rw [mul_expect]
  apply expect_le_expect
  intro j _
  have he : |𝔼 x : ZMod P, face F i j x| ≤ B^4 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => face_abs hF i j x)
  change (𝔼 x : ZMod P, face F i j x)^2 ≤ _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

theorem cube_scale (F : ZMod P → ℝ) (a : ℝ) :
    cube (fun x => F x * a) = cube F * a^8 := by
  unfold cube
  rw [expect_mul]
  apply expect_congr rfl
  intro i _
  rw [expect_mul]
  apply expect_congr rfl
  intro j _
  have he : (𝔼 x : ZMod P,
      F x * a * (F (x+i) * a) * (F (x+j) * a) * (F (x+i+j) * a)) =
      (𝔼 x : ZMod P, F x * F (x+i) * F (x+j) * F (x+i+j)) * a^4 := by
    rw [expect_mul]
    apply expect_congr rfl
    intro x _
    ring
  rw [he]
  ring

theorem simplify_bound (Z A B : ℝ) (hZ : 1 ≤ Z) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (Z*1601)^4 * (408 * Z^5 * A + Z^4 * 1601^2 * (48 * B)) ≤
      (10:ℝ)^30 * Z^9 * (A + B) := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hz' : Z^8 ≤ Z^9 := pow_le_pow_right₀ hZ (by decide)
  calc
    _ = (408 * 1601^4) * Z^9 * A + (48 * 1601^6) * Z^8 * B := by ring
    _ ≤ (10:ℝ)^30 * Z^9 * A + (10:ℝ)^30 * Z^9 * B := by gcongr <;> norm_num
    _ = _ := by ring

theorem raw_bound {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    cube (fun x => ρ x * combo D x) ≤
      (10:ℝ)^30 * Z^9 * ((d:ℝ)^8/P + 1/(Y:ℝ)^52) := by
  have hF (x : ZMod P) : |ρ x * combo D x| ≤ Z * 1601 := by
    rw [abs_mul]
    exact mul_le_mul (hρ x) (combo_abs hY hP h hm (Subset.refl D) x) (abs_nonneg _)
      (zero_le_one.trans hZ)
  refine (cube_le hF).trans ?_
  refine (mul_le_mul_of_nonneg_left (aggregate hY hd hP h hm hZ hρ hρ') (by positivity)).trans ?_
  rw [mul_div_assoc, show 48 / (Y:ℝ)^52 = 48 * (1 / (Y:ℝ)^52) by ring]
  exact simplify_bound _ _ _ hZ (by positivity) (by positivity)

end Cube

/-- Weighted eight-point estimate for the normalised divisor majorant. -/
theorem cube_nu (Y d : ℕ) (D : Finset ℕ) {P : ℕ} [Fact P.Prime] (Z : ℝ)
    (ρ : ZMod P → ℝ) (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (hD : ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧
      ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ Y^52 < i ∧ i < j ∧ t = i*j)
    (hm : 0 < mass D) (hm' : mass D ≤ 1) (hZ : 1 ≤ Z)
    (hρ : ∀ x, |ρ x| ≤ Z) (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    cube (fun x => ρ x * (nu D x - 1)) ≤
      (10:ℝ)^30 * Z^9 * (mass D)⁻¹^8 * ((d:ℝ)^8/P + 1/(Y:ℝ)^52) := by
  have he : (fun x => ρ x * (nu D x - 1)) =
      (fun x => ρ x * Cube.combo D x * (mass D)⁻¹) := by
    funext x
    rw [nu, Cube.combo_eq]
    field_simp
  rw [he, Cube.cube_scale]
  refine (mul_le_mul_of_nonneg_right
    (Cube.raw_bound hY hd hP (show Cube.Family Y d D from hD) hm' hZ hρ hρ')
    (show 0 ≤ (mass D)⁻¹^8 by positivity)).trans ?_
  exact le_of_eq (by ring)

end EG02
