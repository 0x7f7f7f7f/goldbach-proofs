import Mathlib

theorem Conjectures.Goldbach.ChenTwoFactorSplitWindow : (∀ p : ℕ, (∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a * b = p + 2 ∧
      a ^ 5 ≤ p + 2 ∧ p + 2 ≤ a ^ 6) →
    ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a * b = p + 2 ∧
      a ^ 4 ≤ b ∧ b ≤ a ^ 5 ∧ a ≤ b ∧ a ^ 5 ≤ p + 2 ∧ p + 2 ≤ a ^ 6) := by
  rintro p ⟨a,b,ha,hb,h,l,u⟩
  have hl : a^4 ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha.pos
    rw [← pow_succ', h]
    exact l
  have hu : b ≤ a^5 := by
    apply Nat.le_of_mul_le_mul_left _ ha.pos
    rw [← pow_succ', h]
    exact u
  exact ⟨a,b,ha,hb,h,hl,hu,(Nat.le_self_pow (by decide) a).trans hl,l,u⟩
