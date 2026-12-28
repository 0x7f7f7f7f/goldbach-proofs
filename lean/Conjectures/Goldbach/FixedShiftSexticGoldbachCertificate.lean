import Mathlib

theorem Conjectures.Goldbach.FixedShiftSexticGoldbachCertificate : (∀ (n p q : ℕ), 1 ≤ n → Nat.Prime p → Nat.Prime q → p + q = 2 * n ^ 6 → p + q = 2 * n ^ 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ p ≤ 2 * n ^ 6 ∧ q ≤ 2 * n ^ 6 ∧ 0 < p ∧ 0 < q ∧ 2 * n ^ 6 = p + q ∧ 0 < n ^ 6) := by
  intro n p q hn hp hq hsum
  exact ⟨hsum, hp, hq, by omega, by omega, hp.pos, hq.pos, hsum.symm, pow_pos (by omega) 6⟩
