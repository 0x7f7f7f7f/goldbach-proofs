import Mathlib

theorem Conjectures.Goldbach.BeaumontThreeTargetCases : (∀ n p q : ℕ, 18 ≤ n → Even n → p.Prime → q.Prime →
      3 * p ≤ 2 * n → 2 * n ≤ 6 * p →
      |(p : ℤ) + (q : ℤ) - (n : ℤ)| ≤ 2 →
      (p : ℤ) + (q : ℤ) = (n : ℤ) - 2 ∨ (p : ℤ) + (q : ℤ) = (n : ℤ) ∨
      (p : ℤ) + (q : ℤ) = (n : ℤ) + 2) := by
  intro n p q h e a b l u t
  rw [abs_le] at t
  obtain ⟨k,rfl⟩ := e
  rcases a.eq_two_or_odd with r|r <;> rcases b.eq_two_or_odd with s|s <;> omega
