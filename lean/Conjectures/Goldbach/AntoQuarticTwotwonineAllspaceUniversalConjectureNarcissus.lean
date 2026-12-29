import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AntoQuarticTwotwonineAllspaceUniversalConjectureNarcissus : (∀ (y z : ℕ), Nat.Prime y → Nat.Prime z → (y, z).2 = z → 67 * y + 93 * z = 5617712 → y < z → z % 397 = 235 → (Nat.Prime y ∧ Nat.Prime z ∧ y < z ∧ (y, z).2 = z) ∧ (67 * y + 93 * z = 5617712 ∧ z % 397 = 235)) := by
  intro y z h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, ⟨h2, ⟨h5, h3⟩⟩⟩, ⟨h4, h6⟩⟩
