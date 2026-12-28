import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Gn03AffineSemigroupSemigroupNote : (∀ (y z : ℕ), (4 * y + 13 * z = 344125 ∧ y > 20092 ∧ Nat.Prime y ∧ z - y = 78 ∧ (9 * y + 5 * z) % 41 = 11 ∧ Nat.Prime z ∧ z % 73 = 40) → ((9 * y + 5 * z) % 41 = 11 ∧ Nat.Prime y ∧ z % 73 = 40 ∧ z - y = 78 ∧ y > 20092) ∧ (4 * y + 13 * z = 344125 ∧ Nat.Prime z)) := by
  intro v1 v2 h1
  exact ⟨⟨h1.2.2.2.2.1, ⟨h1.2.2.1, ⟨h1.2.2.2.2.2.2, ⟨h1.2.2.2.1, h1.2.1⟩⟩⟩⟩, ⟨h1.1, h1.2.2.2.2.2.1⟩⟩
