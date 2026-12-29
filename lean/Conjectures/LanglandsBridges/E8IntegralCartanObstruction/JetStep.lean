import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Series
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

open PowerSeries (C coeff)

private theorem jet_rootOp (n : ℕ) (a : L) (v : Space (PowerSeries K)) :
    jet n (rootOp (PowerSeries K) a v) = rootOp K a (jet n v) := by
  have hch : coeff n (charge a v.1) = charge a (jet n v).1 := by
    rw [charge, map_sum, charge]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_intCast (C (R := K)) (ip a (e i)), PowerSeries.coeff_C_mul]
    rfl
  apply space_ext
  · intro i
    change coeff n (-(coord v (-a) * (a i : PowerSeries K))) =
      -(coord (jet n v) (-a) * (a i : K))
    rw [← map_intCast (C (R := K)) (a i), map_neg, PowerSeries.coeff_mul_C, coord_jet]
  · intro b hb
    have hs : sign (PowerSeries K) a (b - a) = C (sign K a (b - a)) := by
      unfold sign
      split <;> simp
    rw [coord_jet, coord_rootOp _ _ hb, coord_rootOp _ _ hb, map_add, hs,
      PowerSeries.coeff_C_mul, coord_jet]
    split <;> simp only [map_neg, hch, map_zero]

private theorem jet_quad (n : ℕ) (a : L) (v : Space (PowerSeries K)) :
    jet n (quad (PowerSeries K) a v) = quad K a (jet n v) := by
  change jet n (coord v (-a) • rv (PowerSeries K) a) = coord (jet n v) (-a) • rv K a
  rw [coord_jet]
  apply Prod.ext
  · funext i
    simp [jet, rv]
  · funext b
    by_cases h : b.val = a <;> simp [jet, rv, h]

private theorem jet_C_smul (n : ℕ) (c : K) (v : Space (PowerSeries K)) :
    jet n (C c • v) = c • jet n v := by
  ext <;> simp [jet, PowerSeries.coeff_C_mul]

private theorem jet_x (n : ℕ) (a : L) (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet n (x a z v) = jet n v + jet n (z • rootOp (PowerSeries K) a v) +
      jet n (z ^ 2 • quad (PowerSeries K) a v) := by
  rw [x_apply, jet_add, jet_add]
  rfl

private theorem jet_x_C (n : ℕ) (a : L) (c : K) (v : Space (PowerSeries K)) :
    jet n (x a (C c) v) = x a c (jet n v) := by
  rw [jet_x, ← map_pow, jet_C_smul, jet_C_smul, jet_rootOp, jet_quad]
  rfl

private theorem jet_split (n : ℕ) (a : L) (ha : Rt a) (z : PowerSeries K)
    (v : Space (PowerSeries K)) :
    jet n (x a z v) = x a (coeff 0 z) (jet n (x a (z - C (coeff 0 z)) v)) := by
  rw [← jet_x_C, ← mul_apply_eq_comp, x_add a ha, add_sub_cancel]

private theorem mul_zero_coeff (z w : PowerSeries K) :
    coeff 0 (z * w) = coeff 0 z * coeff 0 w := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]

private theorem mul_one_coeff (z w : PowerSeries K) :
    coeff 1 (z * w) = coeff 0 z * coeff 1 w + coeff 1 z * coeff 0 w := by
  rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  ring

private theorem mul_two_coeff (z w : PowerSeries K) :
    coeff 2 (z * w) = coeff 0 z * coeff 2 w + (coeff 1 z * coeff 1 w + coeff 2 z * coeff 0 w) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private theorem jet_smul_zero (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet 0 (z • v) = coeff 0 z • jet 0 v := by
  ext <;> simp [jet, mul_zero_coeff]

private theorem jet_smul_one (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet 1 (z • v) = coeff 0 z • jet 1 v + coeff 1 z • jet 0 v := by
  ext <;> simp [jet, mul_one_coeff]

private theorem jet_smul_two (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet 2 (z • v) = coeff 0 z • jet 2 v + (coeff 1 z • jet 1 v + coeff 2 z • jet 0 v) := by
  ext <;> simp [jet, mul_two_coeff]

theorem step_zero (a : L) (ha : Rt a) (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet 0 (x a z v) = x a (coeff 0 z) (jet 0 v) := by
  rw [jet_split 0 a ha, jet_x, jet_smul_zero, jet_smul_zero]
  simp [pow_two, mul_zero_coeff]

theorem step_one (a : L) (ha : Rt a) (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet 1 (x a z v) = x a (coeff 0 z) (jet 1 v + coeff 1 z • rootOp K a (jet 0 v)) := by
  rw [jet_split 1 a ha, jet_x, jet_smul_one, jet_smul_one]
  simp [pow_two, mul_zero_coeff, mul_one_coeff, jet_rootOp]

theorem step_two (a : L) (ha : Rt a) (z : PowerSeries K) (v : Space (PowerSeries K)) :
    jet 2 (x a z v) = x a (coeff 0 z) (jet 2 v + coeff 1 z • rootOp K a (jet 1 v) +
      coeff 2 z • rootOp K a (jet 0 v) + (coeff 1 z) ^ 2 • quad K a (jet 0 v)) := by
  rw [jet_split 2 a ha, jet_x, jet_smul_two, jet_smul_two]
  simp [pow_two, mul_zero_coeff, mul_one_coeff, mul_two_coeff,
    jet_rootOp, jet_quad, add_assoc]

end EIC
