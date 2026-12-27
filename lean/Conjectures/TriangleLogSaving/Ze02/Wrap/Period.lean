import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal
namespace GridStability
namespace Wrap

/- Unfolding one period. The estimates use absolute summability almost everywhere. -/
private lemma shift (k : ℤ) (x : ℝ) :
    (AddSubgroup.zmultiplesEquivInt (by norm_num : (2:ℝ) ≠ 0)).symm.toEquiv k +ᵥ x = x + 2*k := by
  change (AddSubgroup.zmultiplesEquivInt (by norm_num : (2:ℝ) ≠ 0)).symm k +ᵥ x = _
  rw [AddSubgroup.vadd_def, AddSubgroup.coe_zmultiplesEquivInt_symm_apply,
    vadd_eq_add, zsmul_eq_mul]
  ring

private lemma sum_mass (D : ℝ → ℂ) :
    (∑' k : ℤ, ∫⁻ x in Icc (-1:ℝ) 1, ‖D (x + 2*k)‖ₑ) = ∫⁻ x, ‖D x‖ₑ := by
  have h := (isAddFundamentalDomain_Ioc (by norm_num : (0:ℝ) < 2) (-1) volume).lintegral_eq_tsum''
    (fun x => ‖D x‖ₑ)
  rw [← (AddSubgroup.zmultiplesEquivInt (by norm_num : (2:ℝ) ≠ 0)).symm.toEquiv.tsum_eq,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  simpa only [shift, show (-1:ℝ) + 2 = 1 by norm_num] using h.symm

private lemma abs_mass {D : ℝ → ℂ} (hi : Integrable D) :
    (∫⁻ x in Icc (-1:ℝ) 1, ∑' k : ℤ, ‖D (x + 2*k)‖ₑ) = ∫⁻ x, ‖D x‖ₑ := by
  rw [lintegral_tsum, sum_mass]
  exact fun k => (hi.comp_add_right (2*k)).restrict.aestronglyMeasurable.eNorm

private lemma norm_mass {D : ℝ → ℂ} (hi : Integrable D) :
    (∫⁻ x in Icc (-1:ℝ) 1, ‖wrap D x‖ₑ) ≤ ∫⁻ x, ‖D x‖ₑ := by
  rw [← abs_mass hi]
  exact lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm

lemma period_int {D : ℝ → ℂ} (hi : Integrable D) :
    IntegrableOn (wrap D) (Icc (-1:ℝ) 1) := by
  refine ⟨AEStronglyMeasurable.tsum (fun k => (hi.comp_add_right (2*k)).restrict.1), ?_⟩
  exact (norm_mass hi).trans_lt hi.hasFiniteIntegral

lemma period_norm {D : ℝ → ℂ} (hi : Integrable D) :
    (∫ x in Icc (-1:ℝ) 1, ‖wrap D x‖) ≤ ∫ x, ‖D x‖ := by
  rw [integral_norm_eq_lintegral_eNorm (period_int hi).1,
    integral_norm_eq_lintegral_eNorm hi.1]
  exact ENNReal.toReal_mono hi.hasFiniteIntegral.ne (norm_mass hi)

lemma period_integral {D : ℝ → ℂ} (hi : Integrable D) :
    (∫ x in Icc (-1:ℝ) 1, wrap D x) = ∫ x, D x := by
  have h := (isAddFundamentalDomain_Ioc (by norm_num : (0:ℝ) < 2) (-1) volume).integral_eq_tsum'' D hi
  rw [← (AddSubgroup.zmultiplesEquivInt (by norm_num : (2:ℝ) ≠ 0)).symm.toEquiv.tsum_eq,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  unfold wrap
  rw [integral_tsum (f := fun (k : ℤ) (x : ℝ) => D (x + 2*k)) (fun k => (hi.comp_add_right (2*k)).restrict.1)
    (by rw [sum_mass]; exact hi.hasFiniteIntegral.ne)]
  simpa only [shift, show (-1:ℝ) + 2 = 1 by norm_num] using h.symm

lemma period_summable {D : ℝ → ℂ} (hi : Integrable D) :
    ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 1), Summable (fun k : ℤ => D (x + 2*k)) := by
  have hm : AEMeasurable (fun x => ∑' k : ℤ, ‖D (x + 2*k)‖ₑ)
      (volume.restrict (Icc (-1:ℝ) 1)) :=
    AEMeasurable.tsum (fun k => (hi.comp_add_right (2*k)).restrict.1.eNorm)
  filter_upwards [ae_lt_top' hm (by rw [abs_mass hi]; exact hi.hasFiniteIntegral.ne)] with x hx
  apply Summable.of_norm
  simpa only [toReal_eNorm] using ENNReal.summable_toReal hx.ne

lemma period_shift {D : ℝ → ℂ} (hi : Integrable D) (x : ℝ) :
    IntegrableOn (fun y => wrap D (x+y)) (Icc (-1:ℝ) 1) := by
  have h := period_int (hi.comp_add_left x)
  unfold wrap at h ⊢
  simpa only [add_assoc] using h

lemma period_diff {D : ℝ → ℂ} (hi : Integrable D) (y : ℝ) :
    (∫ x in Icc (-1:ℝ) 1, ‖wrap D x - wrap D (x+y)‖) ≤
      ∫ x, ‖D x - D (x+y)‖ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (period_norm (hi.sub (hi.comp_add_right y)))
  filter_upwards [period_summable hi, period_summable (hi.comp_add_right y)] with x hx hy
  simp only [wrap, hx.tsum_sub hy, add_right_comm x y]

end Wrap

theorem wrap_int {D : ℝ → ℂ} (hi : Integrable D) :
    IntegrableOn (wrap D) (Set.Icc (0:ℝ) 1) :=
  (Wrap.period_int hi).mono_set (Icc_subset_Icc (by norm_num) le_rfl)

end GridStability
