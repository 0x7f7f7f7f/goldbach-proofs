import Mathlib

theorem Conjectures.MolsTen.GqaKvHeadCountingBound : ∀ (hq hk g d : ℕ), 0 < hk → hk ≤ hq → hq = g * hk → hk * d ≤ hq * d ∧ hq * d = g * (hk * d) ∧ 2 * (hk * d) ≤ 2 * (hq * d) ∧ hk ≤ hq := by
  intro hq hk g d hhk hle hg
  refine ⟨Nat.mul_le_mul_right d hle, by rw [hg]; ring,
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d hle), hle⟩
