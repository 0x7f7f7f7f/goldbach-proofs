import Mathlib

theorem Conjectures.Goldbach.Hpc18vSquareCertificate : (∀ (x y : ℕ), y - x = 98 → x > 11190 → Nat.Prime x → x % 23 = 12 → x % 29 = 19 → Nat.Prime y → 11330 > y → y > x → y % 41 = 36 → 22524 = x + y → (x % 23 = 12 ∧ Nat.Prime x ∧ x % 29 = 19 ∧ y > x) ∧ (x > 11190 ∧ 22524 = x + y ∧ 11330 > y) ∧ (Nat.Prime y ∧ y % 41 = 36 ∧ y - x = 98)) := by
  intro x y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨⟨h4, h3, h5, h8⟩, ⟨h2, h10, h7⟩, ⟨h6, h9, h1⟩⟩
