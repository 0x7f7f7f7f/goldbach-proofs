import Mathlib

theorem Conjectures.MolsTen.KvCacheMemoryCountingBound : ∀ (l h n m d : ℕ), 1 ≤ n → n ≤ m → 2 * l * h * (2 * n) * d = 2 * (2 * l * h * n * d) ∧ 2 * l * h * d ≤ 2 * l * h * n * d ∧ 2 * l * h * n * d ≤ 2 * l * h * m * d := by
  intro l h n m d hn hnm
  refine ⟨by ring, by
    calc 2 * l * h * d = (2 * l * h * d) * 1 := by ring
      _ ≤ (2 * l * h * d) * n := Nat.mul_le_mul_left _ hn
      _ = 2 * l * h * n * d := by ring, by
    calc 2 * l * h * n * d = (2 * l * h * d) * n := by ring
      _ ≤ (2 * l * h * d) * m := Nat.mul_le_mul_left _ hnm
      _ = 2 * l * h * m * d := by ring⟩
