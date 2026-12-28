import Mathlib

theorem Conjectures.Goldbach.Anon05DiffTotalDistinctGapRecord : (∀ (m n : ℕ), m % 41 = 26 → Nat.Prime m → m > 13154 → 26478 = m + n → m < n → n - m = 104 → n % 29 = 9 → (m < n ∧ m > 13154 ∧ n % 29 = 9 ∧ n - m = 104) ∧ (Nat.Prime m ∧ 26478 = m + n ∧ m % 41 = 26)) := by
  intros; tauto
