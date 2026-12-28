import Mathlib

theorem Conjectures.Goldbach.Hps18ReflectedMatchingCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 108 → x + y = 1510 → x % 17 = 4 → y % 29 = 26 → 670 < x → y < 840 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 108 ∧ x + y = 1510 ∧ x % 17 = 4 ∧ y % 29 = 26 ∧ 670 < x ∧ y < 840) := by
  classical
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
