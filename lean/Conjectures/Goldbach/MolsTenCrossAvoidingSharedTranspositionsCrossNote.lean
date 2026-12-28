import Mathlib

theorem Conjectures.Goldbach.MolsTenCrossAvoidingSharedTranspositionsCrossNote : (∀ (m n : ℕ), m < n → m % 73 = 48 → Nat.Prime m → 7 * m + 16 * n = 477573 → m + n = 41496 → (10 * m + 13 * n) % 47 = 42 → 7 * m + 16 * n = 477573 ∧ Nat.Prime m ∧ (10 * m + 13 * n) % 47 = 42 ∧ m + n = 41496 ∧ m % 73 = 48 ∧ m < n) := by
  classical
  intro m n h0 h1 h2 h3 h4 h5
  exact ⟨h3, h2, h5, h4, h1, h0⟩
