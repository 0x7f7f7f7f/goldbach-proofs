import Mathlib

theorem Conjectures.Goldbach.LiuSmoothCfriedlanderCertificate : (∀ (x y : ℕ), x % 17 = 15 → x < y → y % 41 = 26 → Nat.Prime x → y < 6330 → x + y = 12502 → Nat.Prime y → 6180 < x → x % 29 = 26 → y - x = 96 → (Nat.Prime y ∧ x + y = 12502) ∧ (y < 6330 ∧ y - x = 96 ∧ Nat.Prime x) ∧ (y % 41 = 26 ∧ x % 17 = 15) ∧ (x < y ∧ 6180 < x ∧ x % 29 = 26)) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨⟨h7, h6⟩, ⟨h5, h10, h4⟩, ⟨h3, h1⟩, ⟨h2, h8, h9⟩⟩
