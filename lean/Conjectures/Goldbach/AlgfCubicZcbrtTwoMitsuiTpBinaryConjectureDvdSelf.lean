import Mathlib

theorem Conjectures.Goldbach.AlgfCubicZcbrtTwoMitsuiTpBinaryConjectureDvdSelf : (∀ (c d : ℕ), c + d = 47958 → 17 * c + 29 * d = 1103634 → Nat.Prime c → (12 * c + 15 * d) % 73 = 0 → c < d → 17 * c + 29 * d = 1103634 ∧ c < d ∧ (12 * c + 15 * d) % 73 = 0 ∧ Nat.Prime c ∧ c ∣ c ∧ c + d = 47958) := by
  intro c d h1 h2 h3 h4 h5
  exact ⟨h2, h5, h4, h3, dvd_refl c, h1⟩
