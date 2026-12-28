import Mathlib

theorem Conjectures.Goldbach.Gn09CutWidthCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 12 → 210 ≤ p → q ≤ 223 → Odd q → p % 9 = 4 → q % 8 = 7 → p + q = 434 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 12 ∧ 210 ≤ p ∧ q ≤ 223 ∧ Odd q ∧ p % 9 = 4 ∧ q % 8 = 7 ∧ p + q = 434) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
