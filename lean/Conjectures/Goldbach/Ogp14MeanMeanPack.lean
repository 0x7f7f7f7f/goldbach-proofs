import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Ogp14MeanMeanPack : (∀ (u v : ℕ), v % 37 = 12 → u < v → 13 * u - 6 * v = 140329 → Nat.Prime u → u + v = 40284 → (6 * u + 5 * v) % 59 = 41 → (u < v ∧ 13 * u - 6 * v = 140329) ∧ (u + v = 40284 ∧ v % 37 = 12 ∧ Nat.Prime u ∧ (6 * u + 5 * v) % 59 = 41)) := by
  intro v1 v2 h1 h2 h3 h4 h5 h6
  exact ⟨⟨h2, h3⟩, ⟨h5, ⟨h1, ⟨h4, h6⟩⟩⟩⟩
