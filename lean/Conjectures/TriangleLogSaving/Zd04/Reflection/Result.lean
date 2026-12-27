import Conjectures.TriangleLogSaving.Zd04.Basic
import Conjectures.TriangleLogSaving.Zd04.Modular.Result
import Conjectures.TriangleLogSaving.Zd04.Regular.Density

noncomputable section
open ZetaWindow Set MeasureTheory
namespace HalfLog
namespace Reflection

lemma weight_integrable {g : ℂ → ℂ} (hg : flat g) :
    IntegrableOn (weight g) (Ioo (-1 : ℝ) 1) := by
  have hw : ContinuousOn (weight g) (Ioo (-1 : ℝ) 1) := by
    intro t ht
    have hc : ContinuousAt (weight g) t :=
      speed_cont.continuousAt.mul ((hg.1 _ (arc_pos ht)).continuousAt.comp arc_cont.continuousAt)
    exact hc.continuousWithinAt
  obtain ⟨C, _, hb⟩ := hg.2 0
  have hi : IntegrableOn (fun _ : ℝ => 2 * C) (Ioo (-1) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine Integrable.mono' hi (hw.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [weight, norm_mul]
  exact mul_le_mul (speed_bound t) (by simpa using hb t ht) (norm_nonneg _) (by norm_num)

private def full (g : ℂ → ℂ) (x t : ℝ) : ℂ :=
  (Real.exp (x / 2) : ℂ) * (weight g t * jacobiTheta (Regular.scale (arc t) x))

/- The constant theta coefficient integrates to zero against the centered weight. -/
private lemma packet_full {g : ℂ → ℂ} (hg : flat g) (hz : arcInt g = 0) (x : ℝ) :
    packet g x = (∫ t : ℝ in Ioo (-1) 1, full g x t).re := by
  have hi : IntegrableOn (fun t => weight g t * wave (arc t) x) (Ioo (-1 : ℝ) 1) := by
    have h0 : Regular.density g 0 x = fun t => weight g t * wave (arc t) x := by
      funext t
      simp only [Regular.density, pow_zero, one_mul, iteratedDeriv_zero, Regular.kernel,
        Regular.scale, wave]
    rw [← h0]
    exact Regular.density_integrable hg 0 x
  have hsum : (∫ t : ℝ in Ioo (-1) 1, weight g t * jacobiTheta (Regular.scale (arc t) x)) =
      (∫ t : ℝ in Ioo (-1) 1, weight g t * wave (arc t) x) + arcInt g := by
    unfold arcInt
    rw [← integral_add hi (weight_integrable hg)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [Regular.scale, wave]
    ring
  unfold packet full
  rw [integral_const_mul, Complex.re_ofReal_mul, hsum, hz, add_zero]

private lemma centered_S (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    centered k (-1 / z) = Modular.factor z ^ 3 * centered k z := by
  unfold centered
  rw [form_S k z hz, form_S 0 z hz]
  simp only [Modular.factor, Complex.sqrt, one_div]
  ring

private lemma scale_neg (t x : ℝ) :
    Regular.scale (arc (-t)) (-x) = -1 / Regular.scale (arc t) x := by
  unfold Regular.scale
  rw [arc_neg, mul_neg, Real.exp_neg, Complex.ofReal_inv, ← div_eq_mul_inv, div_div]

private lemma factor_scale (z : ℂ) (x : ℝ) :
    Modular.factor (Regular.scale z x) = Modular.factor z * (Real.exp x : ℂ) := by
  have ha : (-Complex.I * z).arg + (Real.exp (2 * x) : ℂ).arg ∈
      Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le, add_zero]
    exact Complex.arg_mem_Ioc _
  have he : (Real.exp (2 * x) : ℂ) ^ (2⁻¹ : ℂ) = (Real.exp x : ℂ) := by
    rw [two_mul x, Real.exp_add, Complex.ofReal_mul, ← sq]
    exact Complex.sq_cpow_two_inv (by rw [Complex.ofReal_re]; exact Real.exp_pos _)
  unfold Modular.factor Complex.sqrt Regular.scale
  rw [← mul_assoc, Complex.mul_cpow ha, he]

private lemma full_neg (k : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    full (centered k) (-x) (-t) = full (centered k) x t := by
  have he : (Real.exp (-x / 2) : ℂ) * (Real.exp x : ℂ) = (Real.exp (x / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -x / 2 + x = x / 2 by ring]
  have hs : speed (-t) * Modular.factor (arc t) ^ 4 = speed t := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Modular.factor_sq, speed_neg]
  unfold full weight
  rw [scale_neg, arc_neg, centered_S k (arc_pos ht),
    Modular.theta_S (Regular.scale_pos (arc_pos ht) x), factor_scale, ← hs, ← he]
  ring

private lemma integral_reflect (f : ℝ → ℂ) :
    (∫ t : ℝ in Ioo (-1) 1, f (-t)) = ∫ t : ℝ in Ioo (-1) 1, f t := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_neg_eq_self ((Ioo (-1 : ℝ) 1).indicator f) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h : -t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  simp only [Set.indicator, h]

end Reflection

theorem centered_sym (k : ℕ) (hg : flat (centered k)) (hz : arcInt (centered k) = 0) :
    sym (packet (centered k)) := by
  intro x
  rw [Reflection.packet_full hg hz (-x), Reflection.packet_full hg hz x]
  apply congrArg Complex.re
  rw [← Reflection.integral_reflect (Reflection.full (centered k) (-x))]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => Reflection.full_neg k x ht)

end HalfLog
