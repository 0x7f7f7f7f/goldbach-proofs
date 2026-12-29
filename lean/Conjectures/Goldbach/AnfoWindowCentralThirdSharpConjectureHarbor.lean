import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AnfoWindowCentralThirdSharpConjectureHarbor : (∀ (d e : ℕ), d < e → e % 211 = 172 → 50 * d + 67 * e = 3444717 → d + e = 58864 → d % 1 = 0 → Nat.Prime d → (d + e = 58864 ∧ d % 1 = 0 ∧ Nat.Prime d) ∧ (e % 211 = 172 ∧ d < e ∧ 50 * d + 67 * e = 3444717)) := by
  intro d e h1 h2 h3 h4 h5 h6
  exact ⟨⟨h4, ⟨h5, h6⟩⟩, ⟨h2, ⟨h1, h3⟩⟩⟩
