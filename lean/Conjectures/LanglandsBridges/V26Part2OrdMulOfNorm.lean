import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

theorem Conjectures.LanglandsBridges.V26Part2OrdMulOfNorm : (∀ (k : Type) [NontriviallyNormedField k] (q : ℕ) (ord : k → ℤ),
      2 ≤ q →
      (∀ x : k, x ≠ 0 → ‖x‖ = (q : ℝ) ^ (-ord x)) →
      (∀ x y : k, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y) ∧
      ord 1 = 0 ∧
      (∀ x : k, x ≠ 0 → ord x⁻¹ = -ord x) ∧
      (∀ x : k, x ≠ 0 → ord (x ^ 2) = 2 * ord x)) := by
  intro k _ q ord hq hnorm
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq1
  have hqne0 : (q : ℝ) ≠ 0 := ne_of_gt hq0
  have hqne1 : (q : ℝ) ≠ 1 := ne_of_gt hq1
  have hinj : Function.Injective (fun n : ℤ => (q : ℝ) ^ n) := zpow_right_injective₀ hq0 hqne1
  have hord_mul : ∀ x y : k, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y := by
    intro x y hx hy
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have h1 : (q : ℝ) ^ (-ord (x * y)) = (q : ℝ) ^ (-(ord x + ord y)) := by
      calc
        (q : ℝ) ^ (-ord (x * y)) = ‖x * y‖ := (hnorm (x * y) hxy).symm
        _ = ‖x‖ * ‖y‖ := norm_mul x y
        _ = (q : ℝ) ^ (-ord x) * (q : ℝ) ^ (-ord y) := by rw [hnorm x hx, hnorm y hy]
        _ = (q : ℝ) ^ (-ord x + -ord y) := (zpow_add₀ hqne0 (-ord x) (-ord y)).symm
        _ = (q : ℝ) ^ (-(ord x + ord y)) := by congr 1; omega
    have h2 : -ord (x * y) = -(ord x + ord y) := hinj h1
    omega
  have hord_one : ord 1 = 0 := by
    have h1 : ord (1 * 1) = ord 1 + ord 1 := hord_mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h1
    omega
  refine ⟨hord_mul, hord_one, ?_, ?_⟩
  · intro x hx
    have h1 : ord (x * x⁻¹) = ord x + ord x⁻¹ := hord_mul x x⁻¹ hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, hord_one] at h1
    omega
  · intro x hx
    rw [sq, hord_mul x x hx hx]
    omega
