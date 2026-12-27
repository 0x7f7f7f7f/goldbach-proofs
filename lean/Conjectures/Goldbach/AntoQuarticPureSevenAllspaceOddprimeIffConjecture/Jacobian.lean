import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Polar

-- SPDX-License-Identifier: Apache-2.0
/-!
# Change of variables in the logarithmic and angular coordinates
-/
noncomputable section
namespace Quartic7.Semi
open MeasureTheory Filter
open scoped Topology NNReal

theorem expo_strict (s : Space) : HasStrictFDerivAt expo (cmulCLM (expo s)) s := by
  let p (i : Fin 4) : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i) := (Real.hasStrictDerivAt_exp (p i s)).hasStrictFDerivAt.comp s (p i).hasStrictFDerivAt
  have e := ((Complex.hasStrictDerivAt_exp (cxCLM s)).hasStrictFDerivAt.restrictScalars ℝ).comp
    s cxCLM.hasStrictFDerivAt
  apply hasStrictFDerivAt_pi''
  intro i
  fin_cases i
  · convert h 0 using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    change Real.exp (s 0) * x 0 = x 0 * Real.exp (s 0)
    rw [mul_comm]
  · convert h 1 using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    change Real.exp (s 1) * x 1 = x 1 * Real.exp (s 1)
    rw [mul_comm]
  · convert Complex.reCLM.hasStrictFDerivAt.comp s e using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    change (Complex.exp (cx s) * cx x).re = (cx x * Complex.exp (cx s)).re
    rw [mul_comm]
  · convert Complex.imCLM.hasStrictFDerivAt.comp s e using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    change (Complex.exp (cx s) * cx x).im = (cx x * Complex.exp (cx s)).im
    rw [mul_comm]

theorem chart_strict (v s : Space) : HasStrictFDerivAt (chart v) (cmulCLM (chart v s)) s := by
  convert (cmulCLM v).hasStrictFDerivAt.comp s (expo_strict s) using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  exact cmul_assoc v (expo s) u

theorem chart_cont (v : Space) : Continuous (chart v) :=
  continuous_iff_continuousAt.mpr fun s => (chart_strict v s).hasFDerivAt.continuousAt

theorem expo_cont : Continuous expo :=
  continuous_iff_continuousAt.mpr fun s => (expo_strict s).hasFDerivAt.continuousAt

theorem cx_cont : Continuous cx := cxCLM.continuous
theorem cmul_cont : Continuous (fun z : Space × Space => cmul z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cmul,pair,cx,Complex.mul_re,Complex.mul_im] <;> fun_prop

theorem expo_origin :
    HasStrictFDerivAt expo ((ContinuousLinearEquiv.refl ℝ Space) : Space →L[ℝ] Space) 0 := by
  convert expo_strict 0 using 1
  ext s
  simp

theorem expo_open : IsOpenMap expo := by
  refine isOpenMap_iff_nhds_le.mpr fun s => ?_
  let e : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
    { cmulL (expo s) with
      invFun := cmul (cinv (expo s))
      left_inv := fun x => by simp [← cmul_assoc,cinv_cmul (solid_expo s)]
      right_inv := fun x => by simp [← cmul_assoc,cmul_cinv (solid_expo s)] }
  have h : HasStrictFDerivAt expo (e : Space →L[ℝ] Space) s := expo_strict s
  exact h.map_nhds_eq_of_equiv.ge

variable {v : Space} {A : Set Space}

theorem chart_open (hv : solid v) : IsOpenMap (chart v) := by
  let e : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
    { cmulL v with
      invFun := cmul (cinv v)
      left_inv := fun x => by simp [← cmul_assoc,cinv_cmul hv]
      right_inv := fun x => by simp [← cmul_assoc,cmul_cinv hv] }
  exact e.isOpenMap.comp expo_open

theorem chart_measurable (hv : solid v) (hA : MeasurableSet A)
    (ha : ∀ s ∈ A, principal s) : MeasurableSet (chart v '' A) :=
  measurable_image_of_fderivWithin hA
    (fun s _ => (chart_strict v s).hasFDerivAt.hasFDerivWithinAt)
    (fun _ hx _ hy => chart_inj hv (ha _ hx) (ha _ hy))

theorem chart_volume (hv : solid v) (hA : MeasurableSet A)
    (ha : ∀ s ∈ A, principal s) :
    volume.real (chart v '' A) = ∫ s in A, weight (chart v s) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one,det_cmul] using
    integral_image_eq_integral_abs_det_fderiv_smul volume hA
      (fun s _ => (chart_strict v s).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx _ hy => chart_inj hv (ha _ hx) (ha _ hy)) (fun _ => (1:ℝ))

end Quartic7.Semi
