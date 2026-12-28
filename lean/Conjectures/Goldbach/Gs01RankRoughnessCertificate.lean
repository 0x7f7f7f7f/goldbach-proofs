import Mathlib

theorem Conjectures.Goldbach.Gs01RankRoughnessCertificate : (∀ (p q : ℕ), q % 41 = 3 → Nat.Prime p → q < 7820 → 15496 = p + q → Nat.Prime q → 7680 < p → q - p = 90 → p % 29 = 18 → (15496 = p + q ∧ q < 7820) ∧ (Nat.Prime p ∧ q % 41 = 3 ∧ q - p = 90) ∧ (7680 < p ∧ Nat.Prime q ∧ p % 29 = 18)) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨h4, h3⟩, ⟨h2, h1, h7⟩, ⟨h6, h5, h8⟩⟩
