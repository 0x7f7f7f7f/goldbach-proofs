import Conjectures.TriangleLogSaving.Ig04.SampleFourier

noncomputable section
namespace Ig04Core.Sample
open Shape Weave Finset MeasureTheory
open scoped Classical

variable {K j : ℕ} {s : Finset ℕ} {ε Y : ℝ} {g : ℝ → ℝ}

lemma continuous_sandwich (he : 0 < ε) (hi : Integrable g) (hc : Continuous g)
    (hg : ∀ x, 0 ≤ g x) (y : ℝ) :
    totalAt g (y-ε) ≤ softInt g ε y ∧ softInt g ε y ≤ totalAt g y := by
  have hp : Continuous (fun x => g x * soft true ε (y-x)) := by
    simp_rw [soft_formula he]
    fun_prop
  have hh : Integrable (fun x => g x * soft true ε (y-x)) := by
    refine hi.mono' hp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg x) (soft_range he _).1)]
    exact mul_le_of_le_one_right (hg _) (soft_range he _).2
  unfold totalAt softInt
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic]
  constructor
  · refine integral_mono (hi.indicator measurableSet_Iic) hh fun x => ?_
    by_cases hx : x ≤ y-ε
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx),soft_full he (by linarith : ε ≤ y-x),mul_one]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (y-ε) from hx)]
      exact mul_nonneg (hg _) (soft_range he _).1
  · refine integral_mono hh (hi.indicator measurableSet_Iic) fun x => ?_
    by_cases hx : x ≤ y
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
      exact mul_le_of_le_one_right (hg _) (soft_range he _).2
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic y from hx),
        soft_before he (by linarith : y-x ≤ 0),mul_zero]

lemma totalAt_gap {A : ℝ} (hi : Integrable g) (hc : Continuous g)
    (hg : ∀ x, g x ≤ A) (y : ℝ) (he : 0 ≤ ε) :
    totalAt g (y+ε) - totalAt g y ≤ ε * A := by
  unfold totalAt
  rw [intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  refine (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
    intervalIntegrable_const (fun x _ => hg x)).trans ?_
  simp [intervalIntegral.integral_const]

lemma edge_gap (hK : Strong K) (hj : 1 ≤ j) (hl : ledge K j ≤ Y)
    (y : ℝ) :
    totalAt (density (layer K j)) (y+veil Y) - totalAt (density (layer K j)) y ≤ tax := by
  have hf := hK.layer_smooth hj
  refine (totalAt_gap (hf.supp.density_int hf.int) (density_cont hf.int)
    (fun x => (le_abs_self _).trans (hf.density_bound x)) y (veil_pos Y).le).trans ?_
  rw [←mul_assoc,veil,amp,←Real.exp_add]
  exact mul_le_of_le_one_left tax_pos.le (Real.exp_le_one_iff.mpr
    (by unfold chip; linarith only [hl,hK.long hj]))

lemma count_gap (hK : Strong K) (hj : 1 ≤ j) (hl : ledge K j ≤ Y)
    (hs : ∀ t, ‖(∑ p ∈ s, atom (Real.log p) t) - layer K j t‖ ≤
        Real.exp (0.26*ledge K j) * growth t) (y : ℝ) (hy : y ≤ Y) :
    |countAt s y - totalAt (density (layer K j)) y| ≤ allowance Y := by
  have hl0 : 0 ≤ ledge K j := by linarith only [hK.long hj]
  have hY := hl0.trans hl
  have hf := hK.layer_smooth hj
  have hsm (z : ℝ) := continuous_sandwich (veil_pos Y) (hf.supp.density_int hf.int)
    (density_cont hf.int) (layer_nn K hj) z
  have h0 := (hsm y).1
  have h1 := (hsm (y+veil Y)).2
  have h2 := edge_gap hK hj hl y
  have h3 := edge_gap hK hj hl (y-veil Y)
  rw [sub_add_cancel] at h3
  have ht := soft_transfer hf hs hl0 hl (by linarith : y ≤ Y+1)
  have hu := soft_transfer hf hs hl0 hl (add_le_add hy (veil_one hY))
  obtain ⟨hv,hw⟩ := soft_sandwich (veil_pos Y) s y
  have hh : tax ≤ tax * ((3+Y)*Real.exp (0.27*Y)) :=
    le_mul_of_one_le_right tax_pos.le (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_exp_iff.mpr (by positivity)))
  unfold allowance
  rw [abs_le]
  constructor
  · linarith only [hh, h0, h3, hv, (abs_le.mp ht).1]
  · linarith only [hh, h1, h2, hw, (abs_le.mp hu).2]

end Ig04Core.Sample
