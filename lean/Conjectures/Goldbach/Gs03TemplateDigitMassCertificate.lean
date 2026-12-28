import Mathlib

theorem Conjectures.Goldbach.Gs03TemplateDigitMassCertificate : (∀ (m n : ℕ), n % 13 = 8 → m < n → n % 41 = 26 → Nat.Prime m → n < 5020 → m + n = 9896 → Nat.Prime n → 4880 < m → m % 29 = 8 → n - m = 78 → (Nat.Prime m ∧ m + n = 9896 ∧ n % 13 = 8) ∧ (m < n ∧ 4880 < m) ∧ (Nat.Prime n ∧ m % 29 = 8 ∧ n < 5020) ∧ (n - m = 78 ∧ n % 41 = 26)) := by
  intro m n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨⟨h4, h6, h1⟩, ⟨h2, h8⟩, ⟨h7, h9, h5⟩, ⟨h10, h3⟩⟩
