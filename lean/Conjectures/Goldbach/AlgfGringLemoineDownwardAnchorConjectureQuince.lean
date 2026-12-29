import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AlgfGringLemoineDownwardAnchorConjectureQuince : (∀ (a b : ℕ), ({a, b} : Finset ℕ).card = 2 → Nat.Prime b → Nat.Prime a → 99 * a - 77 * b = 666116 → b - a = 154 → b % 263 = 200 → (39 * a + 32 * b) % 157 = 116 → (Nat.Prime a ∧ b - a = 154 ∧ Nat.Prime b) ∧ (b % 263 = 200 ∧ ({a, b} : Finset ℕ).card = 2 ∧ (39 * a + 32 * b) % 157 = 116 ∧ 99 * a - 77 * b = 666116)) := by
  intro a b h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h3, ⟨h5, h2⟩⟩, ⟨h6, ⟨h1, ⟨h7, h4⟩⟩⟩⟩
