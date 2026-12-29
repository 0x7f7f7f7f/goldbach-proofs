import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AlgfCubicZcbrtTwoMitsuiTpBinaryConjectureCinder : (∀ (p q : ℕ), p + q = 52596 → p % 127 = 87 → Nat.Prime p → q - 0 = q → p < q → 34 * p + 45 * q = 2078081 → q - 0 = q ∧ Nat.Prime p ∧ 34 * p + 45 * q = 2078081 ∧ p < q ∧ p % 127 = 87 ∧ p + q = 52596) := by
  intro p q h1 h2 h3 h4 h5 h6
  exact ⟨h4, ⟨h3, ⟨h6, ⟨h5, ⟨h2, h1⟩⟩⟩⟩⟩
