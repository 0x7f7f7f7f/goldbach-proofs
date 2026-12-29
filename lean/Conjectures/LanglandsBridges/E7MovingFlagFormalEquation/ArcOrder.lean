import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ArcCalc
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ProbeLaws
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Inverse

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

private theorem residue_expansion (l : L → PowerSeries K) :
    ∃ d : O K, residue l =
      -C (lzero l theta) + leg * (-C (c₁ (lzero l)) +
        leg * (-C (c₂ (lzero l)) + leg * d)) := by
  let g := via l ((leg : O K) ^ 3)
  let b : L → O K := fun r => PowerSeries.subst (leg ^ 3)
    (PowerSeries.mk fun i => PowerSeries.coeff (i + 1) (l r))
  have hv (r : L) : g r = leg ^ 3 * b r + C (lzero l r) := by
    have hs : PowerSeries.HasSubst ((leg : O K) ^ 3) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp [leg])
    have he := congrArg (PowerSeries.subst ((leg : O K) ^ 3))
      (PowerSeries.eq_X_mul_shift_add_const (l r))
    rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
      PowerSeries.subst_C] at he
    exact he
  have h₁ : c₁ g = leg ^ 3 * c₁ b + C (c₁ (lzero l)) := by
    simp only [c₁, hv, map_add]
    ring
  have h₂ : c₂ g = leg ^ 3 * c₂ b + C (c₂ (lzero l)) := by
    simp only [c₂, hv, map_add, map_sub]
    ring
  refine ⟨-b theta - leg * c₁ b - leg ^ 2 * c₂ b +
    (g (tangent 4) - g (tangent 3)) + leg * g (e 6), ?_⟩
  change chartQ g (lineX leg) (lineN leg) = _
  rw [arc_Q, hv theta, h₁, h₂]
  ring

private theorem linear_on_line {w a : O K} (h : onLine w = leg * a) :
    constantCoeff w = 0 ∧ coeff (Finsupp.single 33 1) w = constantCoeff a := by
  have hz : constantCoeff w = 0 := by
    rw [← cc_onLine, h, map_mul, constantCoeff_X, zero_mul]
  obtain ⟨g, hg, hc⟩ := split_coords w hz
  have hp : onLine w = leg * onLine (g 33) := by
    rw [hg, ← onLineAlg_apply, map_sum, Finset.sum_eq_single (33 : P)]
    · rw [map_mul, onLineAlg_apply, onLineAlg_apply, onLine_leg, mul_comm]
    · intro i _ hi
      rw [map_mul, onLineAlg_apply, onLineAlg_apply]
      rcases coverP i with ⟨j, rfl⟩ | rfl | rfl
      · rw [show onLine (X (uid j) : O K) = 0 from onLine_uvar j, mul_zero]
      · rw [show onLine (X 32 : O K) = 0 from onLine_chi, mul_zero]
      · exact (hi rfl).elim
    · simp
  have he : onLine (g 33) = a :=
    (mul_cancel_left_mem_nonZeroDivisors (show (leg : O K) ∈ nonZeroDivisors (O K)
      from X_mem_nonZeroDivisors)).mp (hp.symm.trans h)
  exact ⟨hz, by rw [← hc, ← cc_onLine, he]⟩

theorem arc_order {K : Type} [Field K] (l : L → PowerSeries K)
    (h : lzero l theta ≠ 0 ∨ c₁ (lzero l) ≠ 0 ∨ c₂ (lzero l) ≠ 0)
    {w : O K} {m : ℕ}
    (hm : m = if lzero l theta ≠ 0 then 0 else if c₁ (lzero l) ≠ 0 then 1 else 2)
    (hw : onLine w * (if m = 2 then leg else 1) ^ 2 = residue l) :
    (IsUnit w ∧ (if m = 2 then (leg : O K) else 1) ^ 2 = leg ^ m) ∨
      (m = 1 ∧ (if m = 2 then (leg : O K) else 1) = 1 ∧
       constantCoeff w = 0 ∧ coeff (Finsupp.single 33 1) w ≠ 0) := by
  obtain ⟨d, hd⟩ := residue_expansion l
  rw [hd] at hw
  by_cases h₀ : lzero l theta = 0
  · rw [h₀, map_zero, neg_zero, zero_add] at hw
    rw [ite_eq_right (not_not.2 h₀)] at hm
    by_cases h₁ : c₁ (lzero l) = 0
    · rw [ite_eq_right (not_not.2 h₁)] at hm
      subst m
      have h₂ : c₂ (lzero l) ≠ 0 := h.resolve_left (not_not.2 h₀) |>.resolve_left (not_not.2 h₁)
      rw [ite_eq_left rfl, h₁, map_zero, neg_zero, zero_add, ← mul_assoc, ← pow_two,
        mul_comm (onLine w)] at hw
      have he := (mul_cancel_left_mem_nonZeroDivisors ((nonZeroDivisors (O K)).pow_mem
        (show (leg : O K) ∈ nonZeroDivisors (O K) from X_mem_nonZeroDivisors) 2)).mp hw
      refine Or.inl ⟨?_, by rw [ite_eq_left rfl]⟩
      rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← cc_onLine, he,
        map_add, map_neg, constantCoeff_C, map_mul, constantCoeff_X, zero_mul, add_zero]
      exact neg_ne_zero.mpr h₂
    · rw [ite_eq_left h₁] at hm
      subst m
      rw [ite_eq_right (by decide : ¬ (1 : ℕ) = 2), one_pow, mul_one] at hw
      obtain ⟨hz, hc⟩ := linear_on_line hw
      refine Or.inr ⟨rfl, by simp, hz, ?_⟩
      rw [hc, map_add, map_neg, constantCoeff_C, map_mul, constantCoeff_X, zero_mul, add_zero]
      exact neg_ne_zero.mpr h₁
  · rw [ite_eq_left h₀] at hm
    subst m
    rw [ite_eq_right (by decide : ¬ (0 : ℕ) = 2), one_pow, mul_one] at hw
    refine Or.inl ⟨?_, by simp⟩
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← cc_onLine, hw, map_add, map_neg,
      constantCoeff_C, map_mul, constantCoeff_X, zero_mul, add_zero]
    exact neg_ne_zero.mpr h₀

end EMF
