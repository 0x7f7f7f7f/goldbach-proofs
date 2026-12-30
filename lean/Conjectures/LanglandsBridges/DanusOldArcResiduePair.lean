import Mathlib

theorem Conjectures.LanglandsBridges.DanusOldArcResiduePair : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (i Y : PowerSeries k),
      PowerSeries.coeff 1 i ≠ 0 →
      (((∀ u v : k, PowerSeries.coeff 1
        (Y * (PowerSeries.C (v^2) + i * PowerSeries.C (u^2))) = 0)) ↔
        (PowerSeries.coeff 0 Y = 0 ∧ PowerSeries.coeff 1 Y = 0))) := by
  intro k _ _ i Y hi
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  constructor
  · intro h
    have hY : PowerSeries.coeff 1 Y = 0 := by simpa using h 0 1
    have hYi : PowerSeries.coeff 1 (Y * i) = 0 := by simpa using h 1 0
    rw [PowerSeries.coeff_one_mul, hY, zero_mul, zero_add] at hYi
    exact ⟨(mul_eq_zero.mp hYi).resolve_left hi, hY⟩
  · rintro ⟨h₀, h₁⟩ u v
    rw [PowerSeries.coeff_one_mul, h₀, h₁, zero_mul, mul_zero, zero_add]
