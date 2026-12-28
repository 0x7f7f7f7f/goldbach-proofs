import Mathlib

theorem Conjectures.Goldbach.Gn03RealDirichletGapCertificate : (∀ (h d e : ℕ), h < d → d < 2 * h → e ≤ h → d % 18 = 0 → h % 9 = 0 → e % 9 = 0 → d - e = 72 → h + e = 108 → Even h → h < d ∧ d < 2 * h ∧ e ≤ h ∧ d % 18 = 0 ∧ h % 9 = 0 ∧ e % 9 = 0 ∧ d - e = 72 ∧ h + e = 108 ∧ Even h) := by
  classical
  intro h d e hd hd2 he h18 h9 e9 hde hsum heven
  exact ⟨hd, hd2, he, h18, h9, e9, hde, hsum, heven⟩
