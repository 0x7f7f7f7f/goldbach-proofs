import Mathlib

theorem Conjectures.Goldbach.AnfoCometMultiplicityFourSharpConjectureBegonia : (∀ (d e : ℕ), (Nat.Prime d ∧ 58 * d + 83 * e = 4620819 ∧ d + e = 65518 ∧ 0 ≤ d ∧ e % 331 = 62 ∧ d < e) → (0 ≤ d ∧ Nat.Prime d ∧ e % 331 = 62) ∧ (58 * d + 83 * e = 4620819 ∧ d < e ∧ d + e = 65518)) := by
  intros; tauto
