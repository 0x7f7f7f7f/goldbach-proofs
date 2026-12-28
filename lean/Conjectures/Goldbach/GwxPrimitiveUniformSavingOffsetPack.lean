import Mathlib

theorem Conjectures.Goldbach.GwxPrimitiveUniformSavingOffsetPack : (∀ (x y : ℕ), 5 * y - 2 * x = 45489 → x + y = 30074 → (x + 3 * y) % 37 = 20 → Nat.Prime x → y < 15158 → Nat.Prime y → y % 43 = 41 → (y % 43 = 41 ∧ Nat.Prime x ∧ y < 15158 ∧ x + y = 30074 ∧ (x + 3 * y) % 37 = 20) ∧ (5 * y - 2 * x = 45489 ∧ Nat.Prime y)) := by
  intro x y h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h7, h4, h5, h2, h3⟩, ⟨h1, h6⟩⟩
