import Mathlib

theorem Conjectures.Goldbach.Gn30FactorCompilerCertificate : (∀ (u v w : ℕ), u < v → v < w → v = 4 * u → w = 6 * u → u % 9 = 0 → w - u = 180 → u + v + w = 396 → Even w → u % 12 = 0 → u < v ∧ v < w ∧ v = 4 * u ∧ w = 6 * u ∧ u % 9 = 0 ∧ w - u = 180 ∧ u + v + w = 396 ∧ Even w ∧ u % 12 = 0) := by
  intro u v w h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
