import Mathlib

theorem Conjectures.Goldbach.SurplusAffineJointCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 94 → x + y = 1848 → x % 29 = 7 → y % 43 = 25 → 840 < x → y < 1000 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 94 ∧ x + y = 1848 ∧ x % 29 = 7 ∧ y % 43 = 25 ∧ 840 < x ∧ y < 1000) := by
  intro x y h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
