import Mathlib

theorem Conjectures.Goldbach.MolsTenCrossAvoidingSharedTranspositionsPrimeBundle : (∀ (l s : ℕ), (l > 14520 ∧ Nat.Prime l ∧ 5 * l + s = 87638 ∧ (2 * l + 5 * s) % 31 = 18 ∧ Nat.Prime s ∧ l % 41 = 36 ∧ s - l = 92) → Nat.Prime s ∧ l % 41 = 36 ∧ l > 14520 ∧ s - l = 92 ∧ Nat.Prime l ∧ (2 * l + 5 * s) % 31 = 18 ∧ 5 * l + s = 87638) := by
  intro l s h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.1, h.2.2.2.2.2.2, h.2.1, h.2.2.2.1, h.2.2.1⟩
