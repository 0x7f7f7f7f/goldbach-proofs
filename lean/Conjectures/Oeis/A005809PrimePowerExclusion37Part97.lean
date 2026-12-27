import Mathlib
import Conjectures.Oeis.A005809PrimePowerReductionModP6

set_option maxHeartbeats 2500000 in
theorem Conjectures.Oeis.A005809PrimePowerExclusion37Part97 : (∀ p a : ℕ, Nat.Prime p → 37 ≤ p → p ≤ 97 → 2 ≤ a → ¬ Nat.ModEq ((p ^ a) ^ 3) (Nat.choose (3 * p ^ a) (p ^ a)) 3) := by
  intro p a hp hl hu ha h
  have hd : p ^ 6 ∣ (p ^ a) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have he := (Conjectures.Oeis.A005809PrimePowerReductionModP6 p a hp (by omega) ha).symm.trans
    (Nat.ModEq.of_dvd hd h)
  rw [Nat.choose_eq_factorial_div_factorial (show p ≤ 3 * p by omega)] at he
  have bad : ¬ Nat.ModEq (p ^ 6)
      ((3*p).factorial / (p.factorial * (3*p-p).factorial)) 3 := by
    interval_cases p <;> decide +kernel
  exact bad he
