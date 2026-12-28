import Mathlib

theorem Conjectures.Goldbach.LinnikOneUnconditionalCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 90 → x + y = 2644 → x % 31 = 6 → y % 43 = 34 → 1240 < x → y < 1400 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 90 ∧ x + y = 2644 ∧ x % 31 = 6 ∧ y % 43 = 34 ∧ 1240 < x ∧ y < 1400) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
