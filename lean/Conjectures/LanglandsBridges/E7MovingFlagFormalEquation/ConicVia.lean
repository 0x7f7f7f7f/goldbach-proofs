import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF.Conic

variable {K : Type} [Field K]

private theorem axis_subst {t : O K} (ht : t ∈ axisIdeal leg) : PowerSeries.HasSubst t := by
  have h : axisIdeal (leg : O K) ≤ PowerSeries.HasSubst.ideal := by
    apply Ideal.span_le.mpr
    rintro x (⟨i, rfl⟩ | h)
    · exact PowerSeries.HasSubst.X (uid i)
    · rw [Set.mem_singleton_iff] at h
      subst x
      exact PowerSeries.HasSubst.X (33 : P)
  exact h ht

private def shift (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun i => PowerSeries.coeff (i + 1) f

private theorem subst_shift (f : PowerSeries K) {t : O K} (ht : t ∈ axisIdeal leg) :
    PowerSeries.subst t f = t * PowerSeries.subst t (shift f) + C (PowerSeries.constantCoeff f) := by
  have hs := axis_subst ht
  have h := congrArg (PowerSeries.subst t) (PowerSeries.eq_X_mul_shift_add_const f)
  rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
    PowerSeries.subst_C] at h
  exact h

private theorem subst_diff (f : PowerSeries K) {t : O K} (ht : t ∈ axisIdeal leg) :
    PowerSeries.subst t f - C (PowerSeries.constantCoeff f) ∈ axisIdeal leg := by
  rw [subst_shift f ht, add_sub_cancel_right]
  exact Ideal.mul_mem_right _ _ ht

theorem via_diff (l : L → PowerSeries K) {t : O K} (ht : t ∈ axisIdeal leg) (r : L) :
    via l t r - C (PowerSeries.constantCoeff (l r)) ∈ axisIdeal leg :=
  subst_diff (l r) ht

theorem via_theta (l : L → PowerSeries K) {t : O K} (ht : t ∈ axisIdeal leg)
    (h : PowerSeries.constantCoeff (l theta) = 0) :
    via l t theta - t * C (PowerSeries.coeff 1 (l theta)) ∈ (axisIdeal leg) ^ 2 := by
  have hs : PowerSeries.constantCoeff (shift (l theta)) = PowerSeries.coeff 1 (l theta) :=
    PowerSeries.constantCoeff_mk
  rw [via, subst_shift _ ht, h, map_zero, add_zero, ← hs, ← mul_sub, pow_two]
  exact Ideal.mul_mem_mul ht (subst_diff _ ht)

end EMF.Conic
