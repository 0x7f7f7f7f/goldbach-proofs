import Mathlib

theorem Conjectures.Goldbach.AlgfRealZsqrtTwoTpBinaryConjectureFreesia : (∀ (u v : ℕ), (u ^ 1 = u ∧ Nat.Prime v ∧ Nat.Prime u ∧ 117 * u - 95 * v = 721186 ∧ v - u = 144 ∧ v % 353 = 12 ∧ (48 * u + 41 * v) % 199 = 139) → (Nat.Prime u ∧ v - u = 144 ∧ Nat.Prime v) ∧ (v % 353 = 12 ∧ u ^ 1 = u ∧ (48 * u + 41 * v) % 199 = 139 ∧ 117 * u - 95 * v = 721186)) := by
  intros; tauto
