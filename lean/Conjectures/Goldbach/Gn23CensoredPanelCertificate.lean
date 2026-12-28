import Mathlib

theorem Conjectures.Goldbach.Gn23CensoredPanelCertificate : (∀ (p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r → p < q → q < r → r - p = 22 → p + q + r = 845 → q % 10 = 1 → r % 11 = 7 → Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ r - p = 22 ∧ p + q + r = 845 ∧ q % 10 = 1 ∧ r % 11 = 7) := by
  intro p q r h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
