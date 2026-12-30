import Mathlib

open PowerSeries

private theorem jetPower {k : Type} [Field k] (y : PowerSeries k) (r d : ℕ) (hd : 0 < d) :
    X ^ r ∣ y ^ d ↔ X ^ ((r + d - 1) / d) ∣ y := by
  by_cases hy : y = 0
  · simp [hy, zero_pow hd.ne']
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    ← order_eq_emultiplicity_X, ← order_eq_emultiplicity_X, order_pow,
    nsmul_eq_mul, ← coe_toNat_order hy, ← Nat.cast_mul, ENat.natCast_le_natCast,
    ENat.natCast_le_natCast, ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hd]

private theorem jetUnit {k : Type} [Field k] [CharP k 2] (x : PowerSeries k) (m : ℕ)
    (hm : Odd m) (ha : constantCoeff x ^ m = 1) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i * (C (constantCoeff x)) ^ (m - 1 - i)) := by
  have hn : constantCoeff x ≠ 0 := by
    intro h
    rw [h, zero_pow hm.pos.ne'] at ha
    exact zero_ne_one ha
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  simp only [map_sum, map_mul, map_pow, constantCoeff_C, geom_sum₂_self]
  exact mul_ne_zero ((CharP.cast_eq_zero_iff k 2 m).not.mpr hm.not_two_dvd_nat)
    (pow_ne_zero _ hn)

theorem Conjectures.LanglandsBridges.DanusDiagonalJetRoots : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (x : PowerSeries k) (m t r : ℕ),
      Odd m → 0 < r →
      ((PowerSeries.X ^ r ∣ x^(2^t*m)-1) ↔
        ∃! a : k, a^m = 1 ∧
          PowerSeries.X ^ ((r+2^t-1)/2^t) ∣ x - PowerSeries.C a)) := by
  intro k _ _ _ x m t r hm hr
  let : CharP (PowerSeries k) 2 := charP_of_injective_ringHom (C (R := k)).injective 2
  have hd : 0 < 2 ^ t := by positivity
  have he : x ^ (2 ^ t * m) - 1 = (x ^ m - 1) ^ (2 ^ t) := by
    rw [sub_pow_char_pow (p := 2), one_pow, Nat.mul_comm (2 ^ t) m, pow_mul]
  rw [he, jetPower _ _ _ hd]
  have hq : 0 < (r + 2 ^ t - 1) / 2 ^ t := by
    rw [← Nat.ceilDiv_eq_add_pred_div, ← not_le, ceilDiv_le_iff_le_mul hd, mul_zero]
    exact not_le.mpr hr
  have hc : ∀ y : PowerSeries k, X ^ ((r + 2 ^ t - 1) / 2 ^ t) ∣ y → constantCoeff y = 0 :=
    fun _ hy => X_dvd_iff.mp ((dvd_pow_self _ hq.ne').trans hy)
  constructor
  · intro h
    have ha := hc _ h
    rw [map_sub, map_pow, map_one, sub_eq_zero] at ha
    refine ⟨constantCoeff x, ⟨ha, ?_⟩, ?_⟩
    · apply (jetUnit x m hm ha).dvd_mul_left.mp
      rw [geom_sum₂_mul, ← map_pow, ha, map_one]
      exact h
    · intro b hb
      have hh := hc _ hb.2
      rw [map_sub, constantCoeff_C, sub_eq_zero] at hh
      exact hh.symm
  · rintro ⟨a, ⟨ha, h⟩, _⟩
    have hh := h.trans (sub_dvd_pow_sub_pow x (C a) m)
    rwa [← map_pow, ha, map_one] at hh
