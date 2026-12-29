import Mathlib

theorem Conjectures.Goldbach.AnfoLinearCoupledOneAndThreeSharpConjectureRowan : (∀ (d e : ℕ), (e % 271 = 257 ∧ 54 * d + 75 * e = 4011027 ∧ d + e = 62164 ∧ d < e ∧ Nat.Prime d ∧ Nat.gcd d d = d) → (d + e = 62164 ∧ Nat.gcd d d = d ∧ Nat.Prime d) ∧ (54 * d + 75 * e = 4011027 ∧ d < e ∧ e % 271 = 257)) := by
  intros; tauto
