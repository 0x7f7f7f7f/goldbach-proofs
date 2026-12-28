import Mathlib

theorem Conjectures.Goldbach.MomoseSplitCartanIntegralityPairPack : (∀ (h j : ℕ), h + j = 28890 → 4 * j - h = 43555 → Nat.Prime h → j % 37 = 22 → h < j → (h + 4 * j) % 43 = 31 → j % 37 = 22 ∧ Nat.Prime h ∧ (h + 4 * j) % 43 = 31 ∧ 4 * j - h = 43555 ∧ h + j = 28890 ∧ h < j) := by
  classical
  intro h j h0 h1 h2 h3 h4 h5
  exact ⟨h3, h2, h5, h1, h0, h4⟩
