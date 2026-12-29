import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AnfoLinearCoupledOneAndThreeSharpConjectureBriar : (∀ (d e : ℕ), d ≤ d → Nat.Prime d → d + e = 57198 → 48 * d + 63 * e = 3175359 → d < e → e % 181 = 59 → (e % 181 = 59 ∧ 48 * d + 63 * e = 3175359 ∧ d < e) ∧ (Nat.Prime d ∧ d + e = 57198 ∧ d ≤ d)) := by
  intro d e h1 h2 h3 h4 h5 h6
  exact ⟨⟨h6, ⟨h4, h5⟩⟩, ⟨h2, ⟨h3, h1⟩⟩⟩
