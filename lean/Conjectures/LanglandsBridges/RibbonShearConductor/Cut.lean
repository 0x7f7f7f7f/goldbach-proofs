import Mathlib

namespace Rib

theorem cut {K : Type} [Field K] [CharP K 2] [PerfectRing K 2] (b t : ℕ) (hbt : b ≤ t) (S : Set (PowerSeries K))
    (hS : ∀ f : PowerSeries K, f ∈ S ↔
      ((∀ j : ℕ, j < b → PowerSeries.coeff (2 * j) f = 0) ∧
       (∀ j : ℕ, j < t → PowerSeries.coeff (2 * j + 1) f = 0))) :
    ∀ N : ℕ, (∀ f : PowerSeries K, PowerSeries.X^N * f ∈ S) ↔ 2*t ≤ N := by
  intro N
  constructor
  · intro h
    by_contra hlt
    have hzero := ((hS _).mp (h (PowerSeries.X ^ (2*t - 1 - N)))).2 (t-1) (by omega)
    rw [← pow_add, show N + (2*t - 1 - N) = 2*(t-1) + 1 by omega,
      PowerSeries.coeff_X_pow_self] at hzero
    exact one_ne_zero hzero
  · intro hN f
    apply (hS _).mpr
    constructor <;> intro j hj <;> rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

end Rib
