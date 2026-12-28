import Mathlib

theorem Conjectures.Goldbach.Gn19CycleTreeDistortionCertificate : (∀ (h d e : ℕ), h < d → d < 2 * h → e ≤ h → d % 24 = 0 → h % 8 = 0 → e % 8 = 0 → d - e = 112 → h + e = 168 → Even h → h < d ∧ d < 2 * h ∧ e ≤ h ∧ d % 24 = 0 ∧ h % 8 = 0 ∧ e % 8 = 0 ∧ d - e = 112 ∧ h + e = 168 ∧ Even h) := by
  intro h d e h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
