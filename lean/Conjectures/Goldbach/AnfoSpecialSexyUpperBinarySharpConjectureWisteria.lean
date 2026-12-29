import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AnfoSpecialSexyUpperBinarySharpConjectureWisteria : (∀ (w x : ℕ), 75 * w + 101 * x = 6437312 → x - w = 144 → Nat.Prime w → Nat.Prime x → 1 * w = w → x % 449 = 268 → (Nat.Prime w ∧ 1 * w = w ∧ Nat.Prime x) ∧ (75 * w + 101 * x = 6437312 ∧ x % 449 = 268 ∧ x - w = 144)) := by
  intro w x h1 h2 h3 h4 h5 h6
  exact ⟨⟨h3, ⟨h5, h4⟩⟩, ⟨h1, ⟨h6, h2⟩⟩⟩
