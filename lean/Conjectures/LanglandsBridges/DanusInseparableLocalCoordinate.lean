import Mathlib

theorem Conjectures.LanglandsBridges.DanusInseparableLocalCoordinate : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (f g : PowerSeries k),
      PowerSeries.X^2 ∣ f → PowerSeries.X ∣ g →
      PowerSeries.derivative g ≠ 0 →
      ∃ c : k, PowerSeries.X^2 ∣ f + PowerSeries.C c * g^2 ∧
        PowerSeries.derivative (f + PowerSeries.C c * g^2) ≠ 0) := by
  classical
  intro k _ _ f g hX2f hXg hdg
  by_cases hf : PowerSeries.derivative f ≠ 0
  · refine ⟨0, ?_, ?_⟩
    · simpa using hX2f
    · simpa using hf
  · have hf0 : PowerSeries.derivative f = 0 := not_not.mp hf
    refine ⟨1, ?_, ?_⟩
    · have hg2 : PowerSeries.X ^ 2 ∣ g ^ 2 := by
        rcases hXg with ⟨q, rfl⟩
        exact ⟨q ^ 2, by ring⟩
      have hsum : PowerSeries.X ^ 2 ∣ f + g ^ 2 := dvd_add hX2f hg2
      simpa using hsum
    · intro hzero
      have hg_ne : g ≠ 0 := by
        intro hg0
        apply hdg
        rw [hg0]
        simp
      have h2k : (2 : k) ≠ 0 := by
        intro h2
        have hdvd : (3 : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp h2
        have hle : 3 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      have h2 : (2 : PowerSeries k) ≠ 0 := by
        intro h2p
        have h2C : (2 : PowerSeries k) = PowerSeries.C (2 : k) :=
          (map_ofNat PowerSeries.C 2).symm
        rw [h2C] at h2p
        have hc : (2 : k) = 0 := by
          simpa using congrArg PowerSeries.constantCoeff h2p
        exact h2k hc
      have hprod : PowerSeries.derivative (f + PowerSeries.C 1 * g ^ 2) =
          (2 : PowerSeries k) * g * PowerSeries.derivative g := by
        rw [show PowerSeries.C (1 : k) = 1 by simp, one_mul, map_add, hf0, zero_add]
        rw [PowerSeries.derivative_pow]
        norm_num
      rw [hprod] at hzero
      exact mul_ne_zero (mul_ne_zero h2 hg_ne) hdg hzero
