import Mathlib

namespace Rib

open PowerSeries

theorem factor {K : Type} [Field K] [CharP K 2] [PerfectRing K 2] (e : ℕ) (x y : PowerSeries K)
    (h : PowerSeries.order (PowerSeries.derivative (x^2 + PowerSeries.X*y^2)) =
      ((2 * e : ℕ) : ENat)) :
    ∃ a : PowerSeries K, IsUnit a ∧ y = PowerSeries.X^e * a := by
  have h2 : ((2 : ℕ) : PowerSeries K) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := K)), CharP.cast_eq_zero K 2, map_zero]
  have hd : derivative (x^2 + X*y^2) = y^2 := by
    rw [map_add, Derivation.leibniz, derivative_pow, derivative_pow, derivative_X, h2]
    simp
  rw [hd, order_pow, nsmul_eq_mul] at h
  have hy : y ≠ 0 := by
    intro hz
    have hn : (((2 * e : ℕ) : ENat)) ≠ ⊤ := ENat.natCast_ne_top _
    apply hn
    rw [← h, hz]
    simp
  have ht := congrArg ENat.toNat h
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at ht
  have he : y.order.toNat = e := by omega
  refine ⟨divXPowOrder y, isUnit_divided_by_X_pow_order hy, ?_⟩
  rw [← he, X_pow_order_mul_divXPowOrder]

end Rib
