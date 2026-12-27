import Mathlib

theorem Conjectures.MolsTen.LshBandingCollisionBound : ∀ (p : ℝ) (r b : ℕ), 0 ≤ p → p ≤ 1 → 0 < r → p ^ r ≤ p ∧ (p ^ r) ^ b = p ^ (r * b) ∧ p ^ (r * b) ≤ 1 ∧ 0 ≤ 1 - (1 - p ^ r) ^ b ∧ 1 - (1 - p ^ r) ^ b ≤ 1 := by
  intro p r b hp0 hp1 hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hpr : p ^ (k + 1) ≤ p := by
    rw [pow_succ']
    have h := mul_le_mul_of_nonneg_left
      (pow_le_one₀ hp0 hp1 (n := k)) hp0
    simpa using h
  have hbase : 0 ≤ 1 - p ^ (k + 1) ∧ 1 - p ^ (k + 1) ≤ 1 := by
    constructor <;> linarith [pow_nonneg hp0 (k + 1), hpr, hp0]
  refine ⟨hpr, by rw [← pow_mul],
    pow_le_one₀ hp0 hp1, by
      have h := pow_le_one₀ hbase.1 hbase.2 (n := b)
      linarith, by
      have h := pow_nonneg hbase.1 b
      linarith⟩
