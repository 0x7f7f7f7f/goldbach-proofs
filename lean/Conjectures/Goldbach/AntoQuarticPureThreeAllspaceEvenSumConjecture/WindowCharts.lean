import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowSpace

-- SPDX-License-Identifier: Apache-2.0

/-!
Logarithmic coordinates on the archimedean multiplicative group.
The complex place uses one radial and one angular coordinate.
-/

open MeasureTheory Metric Set Filter
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace Quartic3.Semi

def chart (s : Space) : Space :=
  ![Real.exp (s 0),Real.exp (s 1),(Complex.exp (zi s)).re,(Complex.exp (zi s)).im]

@[simp] lemma chart0 (s : Space) : chart s 0 = Real.exp (s 0) := rfl
@[simp] lemma chart1 (s : Space) : chart s 1 = Real.exp (s 1) := rfl
@[simp] lemma zi_chart (s : Space) : zi (chart s) = Complex.exp (zi s) := rfl

@[simp] lemma chart_zero : chart 0 = ident := by apply plane_ext <;> simp

lemma chart_solid (s : Space) : solid (chart s) := by
  simp [solid_iff, Complex.exp_ne_zero,Real.exp_ne_zero]

lemma chart_add (s u : Space) : chart (s+u) = times (chart s) (chart u) := by
  apply plane_ext <;> simp [Real.exp_add,Complex.exp_add]

def curve (v s : Space) := times v (chart s)

lemma curve_eq (v s : Space) : curve v s = multMap v (chart s) := (multMap_apply ..).symm
lemma curve_eq' {v : Space} (hv : solid v) (s : Space) :
    curve v s = mulEquiv hv (chart s) := (mulEquiv_apply ..).symm
@[simp] lemma curve_zero (v : Space) : curve v 0 = v := by simp [curve]
@[simp] lemma curve_ident (s : Space) : curve ident s = chart s := by simp [curve]

lemma curve_add (v s u : Space) : curve v (s+u) = curve (curve v s) u := by
  rw [curve,chart_add,← times_assoc]; rfl

lemma curve_mul (v w s u : Space) :
    times (curve v s) (curve w u) = curve (times v w) (s+u) := by
  simp only [curve,chart_add,times_assoc]
  conv_lhs => rw [← times_assoc (chart s),times_comm (chart s),times_assoc]

lemma curve_solid {v : Space} (hv : solid v) (s : Space) : solid (curve v s) :=
  solid_times hv (chart_solid s)

lemma chart_strict :
    HasStrictFDerivAt chart (ContinuousLinearMap.id ℝ Space) (0 : Space) := by
  let p := fun i : Fin 4 => (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)
  have h₁ (i : Fin 4) :
      HasStrictFDerivAt (fun x : Space => Real.exp (x i)) (p i) (0 : Space) := by
    have h := (Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt (0:Space) (p i).hasStrictFDerivAt
    rw [map_zero,Real.exp_zero,one_smul] at h
    exact h
  have h₂ : HasStrictFDerivAt (fun x : Space => Complex.exp (zi x)) ziL (0:Space) := by
    have h := (Complex.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt (0:Space) ziL.hasStrictFDerivAt
    rw [map_zero,Complex.exp_zero,one_smul] at h
    exact h
  change HasStrictFDerivAt (fun x i => chart x i) (ContinuousLinearMap.pi p) (0:Space)
  refine (hasStrictFDerivAt_pi (φ:=fun i x => chart x i) (φ':=p)).mpr ?_
  intro i
  fin_cases i
  · exact h₁ 0
  · exact h₁ 1
  · exact Complex.reCLM.hasStrictFDerivAt.comp _ h₂
  · exact Complex.imCLM.hasStrictFDerivAt.comp _ h₂

lemma curve_strict {v : Space} (hv : solid v) (s : Space) :
    HasStrictFDerivAt (curve v) (mulEquiv (curve_solid hv s) : Space →L[ℝ] Space) s := by
  let A := (mulEquiv (curve_solid hv s) : Space →L[ℝ] Space)
  have hs : HasStrictFDerivAt (fun x : Space => x-s) (ContinuousLinearMap.id ℝ Space) s :=
    (hasStrictFDerivAt_id (𝕜:=ℝ) s).sub_const _
  have hc : HasStrictFDerivAt chart (ContinuousLinearMap.id ℝ Space) (s-s) := by
    rw [sub_self]; exact chart_strict
  have h := A.hasStrictFDerivAt.comp s (hc.comp (f:=fun x : Space => x-s) s hs)
  have he : (fun x : Space => A (chart (x-s))) = curve v := by
    funext x
    change mulEquiv (curve_solid hv s) (chart (x-s)) = _
    rw [← curve_eq',←curve_add,add_sub_cancel]
  rw [he] at h
  exact h

lemma curve_open {v : Space} (hv : solid v) : IsOpenMap (curve v) :=
  isOpenMap_of_hasStrictFDerivAt_equiv
    (f':=fun s => mulEquiv (curve_solid hv s)) (curve_strict hv)

lemma curve_diff {v : Space} (hv : solid v) : Differentiable ℝ (curve v) :=
  fun s => (curve_strict hv s).hasFDerivAt.differentiableAt

lemma chart_cont : Continuous chart := by
  simpa only [show curve ident = chart from funext curve_ident] using
    (curve_diff solid_ident).continuous

lemma curve_cont (v : Space) : Continuous (curve v) :=
  show Continuous (fun s => curve v s) by
    simp_rw [curve_eq]
    exact (multMap v).continuous_of_finiteDimensional.comp chart_cont

lemma chart_inj {x y : Space} (h : chart x = chart y)
    (hd : |x 3 - y 3| < 2*Real.pi) : x = y := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  rw [chart0,chart0] at h₀
  rw [chart1,chart1] at h₁
  refine plane_ext (Real.exp_injective h₀) (Real.exp_injective h₁) ?_
  have h₂ := congrArg zi h
  rw [zi_chart,zi_chart,Complex.exp_eq_exp_iff_exists_int] at h₂
  obtain ⟨n,hn⟩ := h₂
  have he : x 3 - y 3 = (n:ℝ)*(2*Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hd
  have hlt : |(n:ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by rwa [one_mul]) (by positivity : (0:ℝ) ≤ 2*Real.pi)
  have hn' : |n| < (1:ℤ) := by exact_mod_cast hlt
  have : n = 0 := by have := abs_lt.mp hn'; omega
  simpa [this] using hn

lemma curve_inj {v x y : Space} (hv : solid v) (h : curve v x = curve v y)
    (hd : |x 3 - y 3| < 2*Real.pi) : x = y := by
  rw [curve_eq' hv,curve_eq' hv] at h
  exact chart_inj ((mulEquiv hv).injective h) hd

lemma volume_curve (v : Space) (U : Set Space) :
    volume.real (curve v '' U) = size v * volume.real (chart '' U) := by
  rw [show curve v = (multMap v) ∘ chart from funext (curve_eq v),image_comp,
    measureReal_def,Measure.addHaar_image_linearMap,det_multMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (size_nonneg _),measureReal_def]

end Quartic3.Semi
end
