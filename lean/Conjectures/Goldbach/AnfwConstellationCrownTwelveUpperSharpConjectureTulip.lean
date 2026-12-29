import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AnfwConstellationCrownTwelveUpperSharpConjectureTulip : (∀ (s t : ℕ), Nat.Prime s → Nat.Prime t → [s].length = 1 → 73 * s + 99 * t = 6199892 → s < t → t % 433 = 168 → (Nat.Prime s ∧ Nat.Prime t ∧ s < t ∧ [s].length = 1) ∧ (73 * s + 99 * t = 6199892 ∧ t % 433 = 168)) := by
  intro s t h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, ⟨h2, ⟨h5, h3⟩⟩⟩, ⟨h4, h6⟩⟩
