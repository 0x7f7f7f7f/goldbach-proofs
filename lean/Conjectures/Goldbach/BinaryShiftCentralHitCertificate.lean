import Mathlib

theorem Conjectures.Goldbach.BinaryShiftCentralHitCertificate : (∀ (n e p q : ℕ), Even n → 4 ≤ n → 1 ≤ e → (2 ^ e) ^ 2 ≤ n → Nat.Prime p → Nat.Prime q → n = p + q + 2 ^ e → p + q ≤ 3 * p → 3 * p ≤ 2 * (p + q) → n = p + q + 2 ^ e ∧ (2 ^ e) ^ 2 ≤ n ∧ p + q ≤ 3 * p ∧ 3 * p ≤ 2 * (p + q) ∧ 2 ^ e ≤ n ∧ 0 < 2 ^ e ∧ p ≤ n ∧ q ≤ n ∧ 1 ≤ e) := by
  intro n e p q hEven hn he hsq hp hq hsum h1 h2
  exact ⟨hsum, hsq, h1, h2, by omega, pow_pos (by norm_num) e,
    by rw [hsum]; exact le_trans (Nat.le_add_right p q) (Nat.le_add_right (p + q) (2 ^ e)),
    by rw [hsum]; exact le_trans (Nat.le_add_left q p) (Nat.le_add_right (p + q) (2 ^ e)), he⟩
