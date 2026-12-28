import Mathlib

theorem Conjectures.Goldbach.B11DeepFarCofactorsCofactorRecord : (∀ (j k : ℕ), j + k = 35556 → j % 41 = 17 → Nat.Prime j → 8 * k - 3 * j = 89429 → j < k → (4 * j + 9 * k) % 67 = 8 → (j % 41 = 17 ∧ j < k ∧ (4 * j + 9 * k) % 67 = 8) ∧ (Nat.Prime j ∧ 8 * k - 3 * j = 89429 ∧ j + k = 35556)) := by
  intro j k h1 h2 h3 h4 h5 h6
  exact ⟨⟨h2, h5, h6⟩, ⟨h3, h4, h1⟩⟩
