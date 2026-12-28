import Mathlib

theorem Conjectures.Goldbach.Gn57RecordSelectionTailCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 192 → x + y = 768 → x % 48 = 0 → y % 96 = 0 → 260 < x → y < 510 → x < y ∧ Even x ∧ Even y ∧ y - x = 192 ∧ x + y = 768 ∧ x % 48 = 0 ∧ y % 96 = 0 ∧ 260 < x ∧ y < 510) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
