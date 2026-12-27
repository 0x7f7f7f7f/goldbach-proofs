import Mathlib
import Conjectures.Oeis.A005809PrimePowerReductionModP6

theorem Conjectures.Oeis.A005809SmallPrimePowerExclusion : (∀ p a : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 31 → 2 ≤ a → ¬ Nat.ModEq ((p ^ a) ^ 3) (Nat.choose (3 * p ^ a) (p ^ a)) 3) := by
  intro p a hp hl hu ha h
  have hd : p ^ 6 ∣ (p ^ a) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have he := (Conjectures.Oeis.A005809PrimePowerReductionModP6 p a hp hl ha).symm.trans
    (Nat.ModEq.of_dvd hd h)
  rw [Nat.choose_eq_factorial_div_factorial (show p ≤ 3 * p by omega)] at he
  have bad : ¬ Nat.ModEq (p ^ 6)
      ((3*p).factorial / (p.factorial * (3*p-p).factorial)) 3 := by
    interval_cases p <;> decide +kernel
  exact bad he
