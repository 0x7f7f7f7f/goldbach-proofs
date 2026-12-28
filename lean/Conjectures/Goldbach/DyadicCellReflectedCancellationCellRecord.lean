import Mathlib

theorem Conjectures.Goldbach.DyadicCellReflectedCancellationCellRecord : (∀ (e f : ℕ), e + f = 32548 → 5 * f - 3 * e = 32908 → Nat.Prime e → (7 * e + 3 * f) % 59 = 15 → e < f → f % 43 = 22 → f % 43 = 22 ∧ Nat.Prime e ∧ 5 * f - 3 * e = 32908 ∧ e + f = 32548 ∧ (7 * e + 3 * f) % 59 = 15 ∧ e < f) := by
  intro e f h0 h1 h2 h3 h4 h5
  exact ⟨h5, h2, h1, h0, h3, h4⟩
