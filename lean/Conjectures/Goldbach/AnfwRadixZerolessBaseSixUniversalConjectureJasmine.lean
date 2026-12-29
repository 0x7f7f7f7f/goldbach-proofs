import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AnfwRadixZerolessBaseSixUniversalConjectureJasmine : (∀ (s t : ℕ), 63 * s + 89 * t = 5199512 → t % 373 = 324 → s + t = 68390 → Nat.Prime s → s < t → [s, t].length = 2 → (Nat.Prime s ∧ [s, t].length = 2 ∧ s < t) ∧ (63 * s + 89 * t = 5199512 ∧ s + t = 68390 ∧ t % 373 = 324)) := by
  intro s t h1 h2 h3 h4 h5 h6
  exact ⟨⟨h4, ⟨h6, h5⟩⟩, ⟨h1, ⟨h3, h2⟩⟩⟩
