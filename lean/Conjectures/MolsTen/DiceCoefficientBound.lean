import Mathlib

theorem Conjectures.MolsTen.DiceCoefficientBound : ∀ (I A B : ℝ), 0 ≤ I → I ≤ A → I ≤ B → 0 < A + B → 0 ≤ 2 * I / (A + B) ∧ 2 * I / (A + B) ≤ 1 ∧ 1 - 2 * I / (A + B) = (A + B - 2 * I) / (A + B) ∧ (I = A → I = B → 2 * I / (A + B) = 1) := by
  intro I A B hI hIA hIB hsum
  refine ⟨by positivity, by
    rw [div_le_one hsum]
    linarith, by
    field_simp <;> ring, fun h1 h2 => by
    have hne : A + B ≠ 0 := ne_of_gt hsum
    field_simp
    linarith [h1, h2]⟩
