import Mathlib

theorem Conjectures.Goldbach.Gn18CubicSpringCertificate : (∀ (h d e : ℕ), h < d → e < h → d = 3 * e → h = 2 * e → d % 24 = 12 → h % 10 = 0 → e % 6 = 0 → d - e = 120 → Even d → h < d ∧ e < h ∧ d = 3 * e ∧ h = 2 * e ∧ d % 24 = 12 ∧ h % 10 = 0 ∧ e % 6 = 0 ∧ d - e = 120 ∧ Even d) := by
  intro v1 v2 v3 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
