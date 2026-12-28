import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.NtqGoldAdaptWindowPack : (∀ (c d : ℕ), (c % 59 = 56 ∧ Nat.Prime c ∧ c > 15018 ∧ d - c = 86 ∧ (4 * c + d) % 43 = 40 ∧ Nat.Prime d ∧ 3 * c + 2 * d = 75677) → (3 * c + 2 * d = 75677 ∧ (4 * c + d) % 43 = 40 ∧ Nat.Prime d ∧ c > 15018) ∧ (Nat.Prime c ∧ c % 59 = 56 ∧ d - c = 86)) := by
  intro v1 v2 h1
  exact ⟨⟨h1.2.2.2.2.2.2, ⟨h1.2.2.2.2.1, ⟨h1.2.2.2.2.2.1, h1.2.2.1⟩⟩⟩, ⟨h1.2.1, ⟨h1.1, h1.2.2.2.1⟩⟩⟩
