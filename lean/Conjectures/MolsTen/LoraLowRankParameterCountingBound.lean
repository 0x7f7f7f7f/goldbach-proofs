import Mathlib

theorem Conjectures.MolsTen.LoraLowRankParameterCountingBound : (∀ (m n r : ℕ) (α : ℝ), 0 < m → 0 < n → 0 < r → 2 * r ≤ m → 2 * r ≤ n → r * (m + n) ≤ m * n ∧ (r * (m + n) : ℝ) / (m * n) ≤ 1 ∧ (α / r) * r = α ∧ r * (m + n) = r * m + r * n) := by
  intro m n r a hm hn hr h k
  have u : r * (m + n) ≤ m * n := by nlinarith
  refine ⟨u, (div_le_one (by positivity)).2 ?_, div_mul_cancel₀ _ (by positivity), Nat.mul_add ..⟩
  exact_mod_cast u
