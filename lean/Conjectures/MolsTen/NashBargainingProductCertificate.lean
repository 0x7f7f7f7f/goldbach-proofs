import Mathlib

theorem Conjectures.MolsTen.NashBargainingProductCertificate : ∀ (α s u v : ℝ), 0 < α → α < 1 → 0 ≤ s → 0 ≤ u → 0 ≤ v → u / α + v / (1 - α) ≤ 2 * s → (α * s) * ((1 - α) * s) = α * (1 - α) * s ^ 2 ∧ u * v ≤ (α * s) * ((1 - α) * s) ∧ α * s + (1 - α) * s = s := by
  intro α s u v hα0 hα1 hs hu hv hfront
  have hα : α ≠ 0 := ne_of_gt hα0
  have h1α : (1 : ℝ) - α ≠ 0 := by
    intro h
    apply absurd hα1
    linarith [sub_eq_zero.mp h]
  set A := u / α with hA
  set B := v / (1 - α) with hB
  have hA0 : 0 ≤ A := div_nonneg hu (le_of_lt hα0)
  have hB0 : 0 ≤ B := div_nonneg hv (by linarith)
  have hAB : A * B ≤ s ^ 2 := by
    have hsq := sq_nonneg (A - B)
    have hsum2 : (A + B) ^ 2 ≤ (2 * s) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ A + B) hfront
    nlinarith [hsq, hsum2]
  have huv : u * v = α * (1 - α) * (A * B) := by
    rw [hA, hB]
    field_simp <;> ring
  have hcoef : 0 ≤ α * (1 - α) := by positivity
  refine ⟨by ring, ?_, by ring⟩
  rw [huv]
  have hle := mul_le_mul_of_nonneg_left hAB hcoef
  linarith [hle]
