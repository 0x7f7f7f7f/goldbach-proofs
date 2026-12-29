import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.Gn16RadixButterflyClematis : (∀ (u v : ℕ), (Nat.Prime u ∧ 139 * u - 117 * v = 806458 ∧ (59 * u + 52 * v) % 263 = 255 ∧ u + v = v + u ∧ u % 467 = 63 ∧ v - u = 144 ∧ Nat.Prime v) → (Nat.Prime u ∧ Nat.Prime v ∧ v - u = 144) ∧ (u + v = v + u ∧ 139 * u - 117 * v = 806458 ∧ u % 467 = 63 ∧ (59 * u + 52 * v) % 263 = 255)) := by
  intro u v h1
  exact ⟨⟨h1.1, ⟨h1.2.2.2.2.2.2, h1.2.2.2.2.2.1⟩⟩, ⟨h1.2.2.2.1, ⟨h1.2.1, ⟨h1.2.2.2.2.1, h1.2.2.1⟩⟩⟩⟩
