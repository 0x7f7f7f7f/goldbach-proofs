import Mathlib

theorem Conjectures.LanglandsBridges.DanusInseparableArcCutoff : (by
  classical
  exact
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      [PerfectRing k p] (c : PowerSeries k) (a : ℕ),
      ((∃ z : PowerSeries k, PowerSeries.X ^ a ∣ c - z^p) ↔
        (∀ n < a, ¬ p ∣ n → PowerSeries.coeff n c = 0)) ∧
      (∀ z w : PowerSeries k, PowerSeries.X ^ a ∣ c - z^p →
        (PowerSeries.X ^ a ∣ c - w^p ↔ PowerSeries.X ^ ((a+p-1)/p) ∣ z-w))) := by
  classical
  intro k _ p hp _ _ c a
  have hpos : 0 < p := (show p.Prime from hp.out).pos
  have mult (z : PowerSeries k) (i : ℕ) :
      PowerSeries.coeff (p*i) (z^p) = frobenius k p (PowerSeries.coeff i z) := by
    rw [← PowerSeries.map_frobenius_expand p hpos.ne', PowerSeries.coeff_map,
      PowerSeries.coeff_expand_mul]
  have off (z : PowerSeries k) (n : ℕ) (hn : ¬p ∣ n) :
      PowerSeries.coeff n (z^p) = 0 := by
    rw [← PowerSeries.map_frobenius_expand p hpos.ne', PowerSeries.coeff_map,
      PowerSeries.coeff_expand_of_not_dvd p hpos.ne' z hn, map_zero]
  have cut (z : PowerSeries k) :
      PowerSeries.X^a ∣ c - z^p ↔
        ∀ n < a, PowerSeries.coeff n c = PowerSeries.coeff n (z^p) := by
    simp only [PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]
  constructor
  · constructor
    · rintro ⟨z, hz⟩ n hn hd
      exact ((cut z).mp hz n hn).trans (off z n hd)
    · intro h
      let z : PowerSeries k := PowerSeries.mk fun i =>
        (frobeniusEquiv k p).symm (PowerSeries.coeff (p*i) c)
      refine ⟨z, (cut z).mpr ?_⟩
      intro n hn
      by_cases hd : p ∣ n
      · obtain ⟨i, rfl⟩ := hd
        unfold z
        rw [mult, PowerSeries.coeff_mk]
        exact (frobeniusEquiv_symm_pow_p k p _).symm
      · rw [off z n hd, h n hn hd]
  · intro z w hz
    have depth (i : ℕ) : i < (a+p-1)/p ↔ p*i < a := by
      rw [Nat.lt_div_iff_mul_lt hpos, Nat.mul_comm i p]
      omega
    rw [cut z] at hz
    rw [cut w, PowerSeries.X_pow_dvd_iff]
    constructor
    · intro hw i hi
      have he := (hz (p*i) ((depth i).mp hi)).symm.trans (hw _ ((depth i).mp hi))
      rw [mult, mult] at he
      rw [map_sub, sub_eq_zero]
      exact frobenius_inj k p he
    · intro h n hn
      rw [hz n hn]
      by_cases hd : p ∣ n
      · obtain ⟨i, rfl⟩ := hd
        have he := h i ((depth i).mpr hn)
        rw [map_sub, sub_eq_zero] at he
        rw [mult, mult, he]
      · rw [off z n hd, off w n hd]
