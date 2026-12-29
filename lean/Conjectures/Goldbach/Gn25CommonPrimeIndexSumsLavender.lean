import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.Gn25CommonPrimeIndexSumsLavender : (∀ (s t : ℕ), Nat.Prime s → Nat.Prime t → 0 + s = s → 81 * s + 107 * t = 7063340 → s < t → t % 491 = 317 → (Nat.Prime s ∧ Nat.Prime t ∧ s < t ∧ 0 + s = s) ∧ (81 * s + 107 * t = 7063340 ∧ t % 491 = 317)) := by
  intro s t h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, ⟨h2, ⟨h5, h3⟩⟩⟩, ⟨h4, h6⟩⟩
