import Mathlib

theorem Conjectures.Goldbach.BalancedChenIntSquare : (∀ n p q : ℕ, p + q = n → (p - q) ^ 2 ≤ n → (q - p) ^ 2 ≤ n →
      ((p : ℤ) - (q : ℤ)) ^ 2 ≤ (n : ℤ) ∧ (2 * (p : ℤ) - (n : ℤ)) ^ 2 ≤ (n : ℤ) ∧
      (2 * (q : ℤ) - (n : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  rintro _ p q rfl a b
  push_cast
  have h : ((p : ℤ) - q)^2 ≤ p + q := by
    rcases le_total q p with t|t
    · exact_mod_cast (show ((p : ℤ) - q)^2 ≤ (↑(p+q : ℕ) : ℤ) by rw [← Nat.cast_sub t]; exact_mod_cast a)
    · rw [← neg_sq, neg_sub, ← Nat.cast_sub t]
      exact_mod_cast b
  exact ⟨h,by linarith,by linarith⟩
