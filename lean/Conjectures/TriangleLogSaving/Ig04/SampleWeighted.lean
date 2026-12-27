import Conjectures.TriangleLogSaving.Ig04.SampleGap

noncomputable section
namespace Ig04Core.Sample
open Shape Weave Finset MeasureTheory
open scoped Classical

def logMass (s : Finset ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ s, if Real.log p ≤ Y then Real.log p else 0

variable {Y : ℝ} {s : Finset ℕ} {K j N : ℕ}

lemma step_int (a Y : ℝ) :
    IntervalIntegrable (fun t => if a ≤ t then (1:ℝ) else 0) volume 0 Y := by
  have h : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 Y := intervalIntegrable_const
  have hi : IntervalIntegrable ((Set.Ici a).indicator (fun _ => (1:ℝ))) volume 0 Y :=
    ⟨h.1.indicator measurableSet_Ici,h.2.indicator measurableSet_Ici⟩
  have he : (fun t => if a ≤ t then (1:ℝ) else 0) =
      (Set.Ici a).indicator (fun _ => (1:ℝ)) := by
    ext t; simp only [Set.indicator,Set.mem_Ici]
  rw [he]; exact hi

lemma step_value {a : ℝ} (ha : 0 ≤ a) (hY : 0 ≤ Y) :
    (∫ t in (0:ℝ)..Y, if a ≤ t then (1:ℝ) else 0) =
      Y * (if a ≤ Y then 1 else 0) - (if a ≤ Y then a else 0) := by
  have he : (fun t => if a ≤ t then (1:ℝ) else 0) =
      (Set.Ici a).indicator (fun _ => (1:ℝ)) := by
    ext t; simp only [Set.indicator,Set.mem_Ici]
  rw [he,intervalIntegral.integral_of_le hY, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_comm,Set.Ioc_inter_Ioi,max_eq_right ha,setIntegral_const,
    Real.volume_real_Ioc,smul_eq_mul,mul_one]
  by_cases h : a ≤ Y
  · simp [h,max_eq_left (sub_nonneg.mpr h)]
  · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

lemma count_int (s : Finset ℕ) (Y : ℝ) : IntervalIntegrable (countAt s) volume 0 Y := by
  have he : countAt s = ∑ p ∈ s, fun t => if Real.log p ≤ t then (1:ℝ) else 0 := by
    ext t; simp only [countAt,Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum s fun p _ => step_int _ _

lemma count_weighted (s : Finset ℕ) (hY : 0 ≤ Y) :
    logMass s Y = Y * countAt s Y - ∫ t in (0:ℝ)..Y, countAt s t := by
  unfold logMass countAt
  rw [intervalIntegral.integral_finsetSum (s:=s) (fun i _ => step_int (Real.log i) Y),
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [step_value (Real.log_natCast_nonneg _) hY,sub_sub_cancel]

lemma total_deriv {g : ℝ → ℝ} (hi : Integrable g) (hc : Continuous g) (t : ℝ) :
    HasDerivAt (totalAt g) (g t) t := by
  have he (y : ℝ) : totalAt g y = (∫ x in (0:ℝ)..y, g x) + totalAt g 0 := by
    unfold totalAt
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel]
  rw [funext he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

lemma weighted_int (hK : Strong K) (hj : 1 ≤ j) :
    Integrable (fun x => x * density (layer K j) x) := by
  have hf := hK.layer_smooth hj
  apply (continuous_id.mul (density_cont hf.int)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (K:=Set.Icc (ledge K j) (ceilL K j)) isCompact_Icc
  intro x hx
  by_contra h
  exact hx (by rw [Pi.mul_apply,hf.supp.density_out hf.int h,mul_zero])

lemma row_weighted (hK : Strong K) (hj : 1 ≤ j) (N : ℕ) :
    rowTerm K j N = Real.log N * totalAt (density (layer K j)) (Real.log N) -
      ∫ t in (0:ℝ)..Real.log N, totalAt (density (layer K j)) t := by
  have hf := hK.layer_smooth hj
  have hc := density_cont hf.int
  have hi := hf.supp.density_int hf.int
  have hwi := weighted_int hK hj
  have hz : (∫ x in Set.Iic (0:ℝ), x * density (layer K j) x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hf.supp.density_out hf.int (show x ∉ Set.Icc (ledge K j) (ceilL K j) by
      intro hh; linarith only [hh.1,hK.long hj,Set.mem_Iic.mp hx]),mul_zero]
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=fun x : ℝ => x) (u':=fun _ => (1:ℝ))
    (v:=totalAt (density (layer K j))) (v':=density (layer K j))
    (fun x _ => hasDerivAt_id' x) (fun x _ => total_deriv hi hc x)
    intervalIntegrable_const (hc.intervalIntegrable 0 (Real.log N))
  rw [← intervalIntegral.integral_Iic_sub_Iic hwi.integrableOn hwi.integrableOn,hz] at he
  simpa only [rowTerm,sub_zero,zero_mul,one_mul] using he

lemma layer_log_error (hK : Strong K) (hj : 1 ≤ j)
    (hl : ledge K j ≤ Real.log N)
    (hs : ∀ t, ‖(∑ p ∈ s, atom (Real.log p) t) - layer K j t‖ ≤
        Real.exp (0.26*ledge K j) * growth t) :
    |logMass s (Real.log N) - rowTerm K j N| ≤ 2 * Real.log N * allowance (Real.log N) := by
  let g := density (layer K j)
  let Y := Real.log N
  have hY : 0 ≤ Y := Real.log_natCast_nonneg N
  have hf := hK.layer_smooth hj
  have hi : Continuous (totalAt g) := continuous_iff_continuousAt.mpr fun t =>
    (total_deriv (hf.supp.density_int hf.int) (density_cont hf.int) t).continuousAt
  have h1 : |(∫ t in (0:ℝ)..Y, countAt s t) - ∫ t in (0:ℝ)..Y, totalAt g t| ≤
      Y * allowance Y := by
    rw [← intervalIntegral.integral_sub (count_int s Y) (hi.intervalIntegrable 0 Y),
      ←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hY).trans ?_
    refine (intervalIntegral.integral_mono_on hY
      ((count_int s Y).sub (hi.intervalIntegrable _ _)).norm
      (intervalIntegrable_const (c:=allowance Y)) ?_).trans ?_
    · intro t ht; rw [Real.norm_eq_abs]
      exact count_gap hK hj hl hs _ ht.2
    · simp
  have h2 := mul_le_mul_of_nonneg_left (count_gap hK hj hl hs _ le_rfl) hY
  rw [count_weighted _ hY,row_weighted hK hj]
  change |Y * countAt s Y - _ - (Y * totalAt g Y - _)| ≤ _
  rw [sub_sub_sub_comm,←mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hY]
  exact (add_le_add h2 h1).trans (le_of_eq (by unfold Y; ring))

lemma layer_above (hK : Strong K) (hj : 1 ≤ j) (hl : Real.log N < ledge K j) :
    rowTerm K j N = 0 := by
  have hf := hK.layer_smooth hj
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [hf.supp.density_out hf.int (show x ∉ Set.Icc (ledge K j) (ceilL K j) from
    fun hh => hl.not_ge (hh.1.trans (Set.mem_Iic.mp hx))),mul_zero]

end Ig04Core.Sample
