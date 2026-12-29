import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AnfoCometMultiplicityFiveSharpConjectureMaple : (∀ (d e : ℕ), Nat.Prime d → d + e = 60494 → d ∣ d → 52 * d + 71 * e = 3721635 → e % 239 = 199 → d < e → (e % 239 = 199 ∧ d < e ∧ 52 * d + 71 * e = 3721635) ∧ (d + e = 60494 ∧ Nat.Prime d ∧ d ∣ d)) := by
  intro d e h1 h2 h3 h4 h5 h6
  exact ⟨⟨h5, ⟨h6, h4⟩⟩, ⟨h2, ⟨h1, h3⟩⟩⟩
