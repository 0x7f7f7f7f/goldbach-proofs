import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace TriangleRv03.Upper
open MeasureTheory Set Filter
open scoped ENNReal

private lemma major_tail :
    (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(9/8):ℝ))) = ENNReal.ofReal 8 := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(9/8:ℝ) < -1) zero_lt_one
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun t : ℝ => t ^ (-(9/8):ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp ht).le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Ioi_rpow_of_lt (by norm_num : -(9/8:ℝ) < -1) zero_lt_one, Real.one_rpow]
  norm_num

private lemma layer_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hu : μ univ = 1) (F : Ω → ℝ) (hn : ∀ x, 0 ≤ F x) (hm : AEMeasurable F μ)
    {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {x | F x ≤ r} ≤ ENNReal.ofReal (r ^ (15/8:ℝ)) * ENNReal.ofReal M) :
    (∫⁻ x, ENNReal.ofReal (F x ^ (-(7/4):ℝ)) ∂μ) ≤ ENNReal.ofReal (16 * M) := by
  have hinv (x : Ω) : F x ^ (-(7/4):ℝ) = (F x)⁻¹ ^ (7/4:ℝ) := by
    rw [Real.inv_rpow (hn x), Real.rpow_neg (hn x)]
  simp only [hinv]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ
    (Eventually.of_forall (fun x => inv_nonneg.mpr (hn x))) hm.inv (by norm_num : 0 < (7/4:ℝ))]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  let g := fun t : ℝ => μ {x | t ≤ (F x)⁻¹} * ENNReal.ofReal (t ^ ((7/4:ℝ) - 1))
  have h₁ : (∫⁻ t in Ioc (0:ℝ) 1, g t) ≤ 1 := by
    refine le_trans (b := ∫⁻ _ in Ioc (0:ℝ) 1, (1:ℝ≥0∞)) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      have hpow : t ^ ((7/4:ℝ)-1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ht'.1 ht'.2
          (show (0:ℝ) ≤ 7/4-1 by norm_num)
      have hp : ENNReal.ofReal (t ^ ((7/4:ℝ)-1)) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal hpow
      exact (mul_le_mul' ((measure_mono (subset_univ _)).trans_eq hu) hp).trans (one_mul _).le
    · rw [setLIntegral_const, Real.volume_Ioc]
      simp
  have h₂ : (∫⁻ t in Ioi (1:ℝ), g t) ≤ ENNReal.ofReal 8 * ENNReal.ofReal M := by
    rw [← major_tail, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have ht1 : 1 < t := ht'
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hs : {x | t ≤ (F x)⁻¹} ⊆ {x | F x ≤ t⁻¹} := by
      intro x hx
      change t ≤ (F x)⁻¹ at hx
      rcases (hn x).eq_or_lt with hx0|hx0
      · exact hx0.symm.le.trans (inv_nonneg.mpr ht0.le)
      · exact (le_inv_comm₀ ht0 hx0).mp hx
    have hb := (measure_mono (μ := μ) hs).trans
      (ht _ (inv_pos.mpr ht0) (inv_le_one_of_one_le₀ ht1.le))
    unfold g
    refine (mul_le_mul' hb le_rfl).trans ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow ht0.le,
      ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0,
      show -(15/8:ℝ)+(7/4-1) = -(9/8) by norm_num]
  have hM0 := zero_le_one.trans hM
  apply le_trans (mul_le_mul' le_rfl ((lintegral_union_le g _ _).trans (add_le_add h₁ h₂)))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem layer {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hu : μ univ = 1) (F : Ω → ℝ) (hn : ∀ x, 0 ≤ F x) (hm : AEMeasurable F μ)
    {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ.real {x | F x ≤ r} ≤ r ^ (15/8:ℝ) * M) :
    Integrable (fun x => F x ^ (-(7/4):ℝ)) μ ∧
    (∫ x, F x ^ (-(7/4):ℝ) ∂μ) ≤ 16 * M := by
  have hb : (∫⁻ x, ENNReal.ofReal (F x ^ (-(7/4):ℝ)) ∂μ) ≤ ENNReal.ofReal (16 * M) := by
    apply layer_bound hu F hn hm hM
    intro r hr h1
    have hf := (measure_mono (μ := μ) (subset_univ {x | F x ≤ r})).trans_eq hu
    have hl := (hf.trans_lt ENNReal.one_lt_top).ne
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_toReal hl).symm.le.trans (ENNReal.ofReal_le_ofReal (ht r hr h1))
  have hn' : 0 ≤ᵐ[μ] (fun x => F x ^ (-(7/4):ℝ)) :=
    Eventually.of_forall (fun x => Real.rpow_nonneg (hn x) _)
  have hi : Integrable (fun x => F x ^ (-(7/4):ℝ)) μ :=
    ⟨(hm.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn').2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn'] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hb

end TriangleRv03.Upper
end
