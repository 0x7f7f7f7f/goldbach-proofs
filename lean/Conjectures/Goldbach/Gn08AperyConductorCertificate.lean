import Mathlib

theorem Conjectures.Goldbach.Gn08AperyConductorCertificate : (∀ (h d e : ℕ), h < d → d < 2 * h → e ≤ h → d % 18 = 0 → h % 7 = 0 → e % 7 = 0 → d - e = 84 → h + e = 126 → Even h → h < d ∧ d < 2 * h ∧ e ≤ h ∧ d % 18 = 0 ∧ h % 7 = 0 ∧ e % 7 = 0 ∧ d - e = 84 ∧ h + e = 126 ∧ Even h) := by
  intro h d e h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
