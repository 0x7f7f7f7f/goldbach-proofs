import Conjectures.TriangleLogSaving.Zj01.Base

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ZJ

private lemma layer_mass {Z : ℝ → ℂ} {M : ℝ} (hZ : Measurable Z) (hs : small Z M)
    (u s : ℝ) (hs' : 0 < s) :
    (volume.restrict I₀) {x | |(Z x).re-u| ≤ s} ≤ ENNReal.ofReal (M*s) := by
  let E := {x | |(Z x).re-u| ≤ s}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hfin : (volume.restrict I₀) E ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (subset_univ E))
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have h := hs u s hs'
  have heq : (∫ x in I₀, if |(Z x).re-u| ≤ s then (1:ℝ) else 0) =
      ((volume.restrict I₀) E).toReal := by
    rw [← Measure.real_def, ← integral_indicator_one hE]
    simp [Set.indicator, E]
  rw [heq] at h
  simpa only [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal h

private lemma layer_radius {r t y : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hy : t ≤ Real.log (1 + r / |y|)) : |y| ≤ r / (Real.exp t - 1) := by
  have he : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  by_cases h : y = 0
  · subst y
    rw [abs_zero]
    positivity
  have hh := Real.exp_le_exp.mpr hy
  rw [Real.exp_log (by positivity)] at hh
  rw [le_div_iff₀ he, mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr h)).mp (by linarith)

private lemma layer_kernel {t : ℝ} (ht : 0 < t) :
    2*t / (Real.exp t - 1) ≤ 12 * (1 + t^2)⁻¹ := by
  have he : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have h := Real.sum_le_exp_of_nonneg ht.le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [← div_eq_mul_inv, div_le_div_iff₀ he (by positivity)]
  nlinarith [sq_nonneg t]

private lemma layer_majorant {Z : ℝ → ℂ} {M r : ℝ} (hZ : Measurable Z)
    (hM : 0 < M) (hr : 0 < r) (hs : small Z M) (u t : ℝ) (ht : 0 < t) :
    (volume.restrict I₀) {x | t ≤ Real.log (1 + r / |(Z x).re-u|)} *
        ENNReal.ofReal (2*t) ≤
      ENNReal.ofReal (12*M*r * (1+t^2)⁻¹) := by
  have he : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hsub : {x | t ≤ Real.log (1 + r / |(Z x).re-u|)} ⊆
      {x | |(Z x).re-u| ≤ r / (Real.exp t - 1)} := fun _ hx => layer_radius hr ht hx
  refine (mul_le_mul_left ((measure_mono hsub).trans
    (layer_mass hZ hs u _ (by positivity))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (M*r) * (2*t / (Real.exp t - 1)) := by ring
    _ ≤ (M*r) * (12 * (1 + t^2)⁻¹) :=
      mul_le_mul_of_nonneg_left (layer_kernel ht) (by positivity)
    _ = _ := by ring

private lemma layer_integral {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (12*M*r * (1+t^2)⁻¹)) =
      ENNReal.ofReal (6*Real.pi * M * r) := by
  have hi : Integrable (fun t : ℝ => 12*M*r * (1+t^2)⁻¹)
      (volume.restrict (Ioi 0)) :=
    (integrable_inv_one_add_sq.const_mul (12*M*r)).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t => by
      change 0 ≤ 12*M*r * (1+t^2)⁻¹
      positivity)), integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero]
  congr 1
  ring

theorem layer :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℝ → ℂ) (M r : ℝ), Measurable Z → 0 < M → 0 < r →
    small Z M → ∀ u : ℝ, IntegrableOn (fun x => H r ((Z x).re-u)) I₀ ∧
    (∫ x in I₀, H r ((Z x).re-u)) ≤ C * M * r := by
  refine ⟨6*Real.pi, by positivity, ?_⟩
  intro Z M r hZ hM hr hs u
  let f := fun x : ℝ => Real.log (1 + r / |(Z x).re-u|)
  let μ : Measure ℝ := volume.restrict I₀
  have hf : Measurable f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[μ] f := ae_of_all _ fun x =>
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hsq : ∀ y : ℝ, (∫ t in (0:ℝ)..y, 2*t) = y^2 := by
    intro y
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hnn : 0 ≤ᵐ[μ] (fun x => f x ^ 2) := ae_of_all _ fun x => sq_nonneg _
  have hm : AEStronglyMeasurable (fun x => f x ^ 2) μ := (hf.pow_const 2).aestronglyMeasurable
  have hb : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal (6*Real.pi*M*r) := by
    have heq := lintegral_comp_eq_lintegral_meas_le_mul (g := fun t => 2*t) μ hn
      hf.aemeasurable (fun t _ => (by fun_prop : Continuous (fun x : ℝ => 2*x)).intervalIntegrable _ _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by norm_num) (le_of_lt ht))
    simp only [hsq] at heq
    rw [heq, ← layer_integral hM hr]
    exact setLIntegral_mono' measurableSet_Ioi (fun t ht => layer_majorant hZ hM hr hs u t ht)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  change (∫ x, f x ^ 2 ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end ZJ
