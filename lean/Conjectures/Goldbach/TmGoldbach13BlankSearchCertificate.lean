import Mathlib

theorem Conjectures.Goldbach.TmGoldbach13BlankSearchCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 186 → x + y = 1048 → x % 23 = 17 → y % 31 = 28 → 400 < x → y < 650 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 186 ∧ x + y = 1048 ∧ x % 23 = 17 ∧ y % 31 = 28 ∧ 400 < x ∧ y < 650) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
