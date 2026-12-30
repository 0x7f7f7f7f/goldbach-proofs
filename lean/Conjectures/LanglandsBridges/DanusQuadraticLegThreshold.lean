import Mathlib
open PowerSeries

theorem Conjectures.LanglandsBridges.DanusQuadraticLegThreshold : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (c : PowerSeries k)
      (n : ℕ) (b : k), PowerSeries.order c = 1 → 2 ≤ n → b ≠ 0 →
      ((∃ u y : PowerSeries k,
        let Q := y^2 + c*u^2
        PowerSeries.X^n ∣ u*Q ∧ PowerSeries.X^n ∣ y*Q + u^12 ∧
        ∀ j : ℕ, j < n → PowerSeries.coeff j u = if j = 1 then b else 0) ↔ n ≤ 4)) := by
  intro k _ _ c n b hc hn hb
  have dv (z : PowerSeries k) : X ^ n ∣ z ↔ (n : ENat) ≤ order z :=
    X_pow_dvd_iff.trans nat_le_order_iff.symm
  constructor
  · rintro ⟨u, y, h, _, hu⟩
    have huo : order u = 1 := by
      rw [← Nat.cast_one (R := ENat), order_eq_nat]
      constructor
      · simpa [hu 1 (by omega)] using hb
      · intro i hi
        rw [hu i (by omega), if_neg (by omega)]
    have hne (a : ENat) : 2 * a ≠ 3 := by
      cases a with
      | top => simp
      | coe a => exact_mod_cast (show 2 * a ≠ 3 by omega)
    have hy : order (y ^ 2) ≠ order (c * u ^ 2) := by
      rw [PowerSeries.order_mul, hc, PowerSeries.order_pow, PowerSeries.order_pow,
        huo, nsmul_eq_mul, nsmul_eq_mul]
      norm_num
      exact hne _
    have hval := (dv _).mp h
    rw [PowerSeries.order_mul, huo, order_add_of_order_ne _ _ hy] at hval
    have he := hval.trans (add_le_add_right (min_le_right _ _) _)
    rw [PowerSeries.order_mul, hc, PowerSeries.order_pow, huo, nsmul_eq_mul] at he
    norm_num at he
    exact_mod_cast he
  · intro h
    refine ⟨monomial 1 b, 0, ?_, ?_, fun j _ => coeff_monomial j 1 b⟩
    · rw [dv]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add, PowerSeries.order_mul,
        PowerSeries.order_pow, order_monomial_of_ne_zero 1 b hb, hc, nsmul_eq_mul]
      norm_num
      exact_mod_cast h
    · rw [dv, zero_mul, zero_add, PowerSeries.order_pow, order_monomial_of_ne_zero 1 b hb,
        nsmul_eq_mul]
      norm_num
      exact_mod_cast (show n ≤ 12 by omega)
