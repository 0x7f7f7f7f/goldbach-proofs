import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Fixed

/- Bound the slowly moving logarithmic offset by the integral of the
fourth powers at fixed offsets, including the window derivative. -/

open MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace Annulus.Random

variable {f W : ℝ → ℝ} {T h : ℝ}

lemma four_add {a b : ℝ} : (a+b)^4 ≤ 8 * (a^4+b^4) := by
  have h := sq_nonneg (a-b)
  have hp := pow_le_pow_left₀ (sq_nonneg (a+b)) (show (a+b)^2 ≤ 2*(a^2+b^2) by linarith) 2
  nlinarith [sq_nonneg (a^2-b^2)]

lemma integral_sq_one {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in Set.Icc (0:ℝ) 1, g t)^2 ≤ ∫ t in Set.Icc (0:ℝ) 1, (g t)^2 := by
  let m := ∫ t in Set.Icc (0:ℝ) 1, g t
  have hs : 0 ≤ ∫ t in Set.Icc (0:ℝ) 1, ((g t)^2 - 2*m*g t + m^2) :=
    integral_nonneg fun t => by
      change (0:ℝ) ≤ (g t)^2 - 2*m*g t + m^2
      nlinarith [sq_nonneg (g t-m)]
  have h₂ : Continuous fun t => 2*m*g t := by fun_prop
  have h₃ : Continuous fun _ : ℝ => m^2 := continuous_const
  have hi : IntegrableOn (fun t => (g t)^2) (Set.Icc (0:ℝ) 1) :=
    (hg.pow 2).integrableOn_Icc
  have hj : IntegrableOn (fun t => 2*m*g t) (Set.Icc (0:ℝ) 1) := h₂.integrableOn_Icc
  have hk : IntegrableOn (fun t => (g t)^2 - 2*m*g t) (Set.Icc (0:ℝ) 1) := hi.sub hj
  rw [integral_add hk h₃.integrableOn_Icc,integral_sub hi hj,
    integral_const_mul,setIntegral_const,Real.volume_real_Icc] at hs
  norm_num [smul_eq_mul] at hs
  change m^2 ≤ _
  change 0 ≤ _ - 2*m*m + m^2 at hs
  linarith

lemma fourth_shift {g g' : ℝ → ℂ} (hg : ∀ b : ℝ, HasDerivAt g (g' b) b)
    (hc : Continuous g') {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖g x‖^4 ≤ 8 * (‖g 0‖^4 + ∫ t in Set.Icc (0:ℝ) 1, ‖g' t‖^4) := by
  have h₁ : ‖g x - g 0‖ ≤ ∫ t in Set.Icc (0:ℝ) 1, ‖g' t‖ := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := x) (fun b _ => hg b) (hc.intervalIntegrable 0 x)
    rw [← he,intervalIntegral.integral_of_le hx.1]
    exact (norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_set hc.norm.integrableOn_Icc (Filter.Eventually.of_forall fun _ =>
        norm_nonneg _) (Filter.Eventually.of_forall fun _ he => ⟨he.1.le,he.2.trans hx.2⟩)
  have h₂ := (norm_le_norm_add_norm_sub' (g x) (g 0)).trans (add_le_add le_rfl h₁)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 4).trans (four_add.trans ?_)
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) (integral_sq_one hc.norm) 2
  have h₄ := h₃.trans (integral_sq_one (hc.norm.pow 2))
  simp only [← pow_mul,show 2*2=4 from rfl] at h₄
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h₄) (by norm_num)

lemma shifted_deriv (hf : Local W) (f : ℝ → ℝ) (hh : 0 < h) (T t b : ℝ) :
    HasDerivAt (fun b => shortWave f W h T t (h*b)) (shortWave f (deriv W) h T t (h*b)) b := by
  unfold shortWave
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
  let c := x T n - x T m
  have hq : HasDerivAt (fun s => (c+h*s)/h) 1 b := by
    convert (((hasDerivAt_id' b).const_mul h).const_add c).div_const h using 1
    rw [mul_one,div_self hh.ne']
  have hd := (contDiff_infty_iff_deriv.mp hf.smooth.diff).1
  have he := (hd ((c+h*b)/h)).hasDerivAt.comp b hq
  rw [mul_one] at he
  exact (((he.const_mul _).div_const _).ofReal_comp).mul_const _

lemma joint_short (hw : Local W) (f : ℝ → ℝ) (T h : ℝ) :
    Continuous (fun p : ℝ × ℝ => shortWave f W h T p.1 (h*p.2)) := by
  have := hw.smooth.diff.continuous
  have hc := e_cont
  unfold shortWave
  fun_prop

lemma off_range (hh : 0 < h) (ht : 1 < T) (hl : Real.log (2*Real.pi) ≤ h * Real.log T)
    {t : ℝ} (ht' : t ∈ Jmid T) : off T t / h ∈ Set.Icc (0:ℝ) 1 := by
  have hp := Real.pi_gt_three
  have ht0 : 0 < T := by linarith
  have ht1 : 0 < t := by linarith [ht'.1]
  have h₁ : 0 < t/(2*Real.pi) := by positivity
  have h₂ : t/(2*Real.pi) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [ht'.2]
  have h₃ := Real.log_le_log h₁ h₂
  have h₄ := Real.log_le_log ht0 (by linarith [ht'.1] : T ≤ t)
  have hl0 := Real.log_pos ht
  unfold off
  constructor
  · exact div_nonneg (sub_nonneg.mpr ((div_le_one hl0).mpr h₃)) hh.le
  · rw [div_le_one hh,sub_le_comm,le_div_iff₀ hl0,
      Real.log_div ht1.ne' (by positivity)]
    nlinarith

lemma off_int_aux (Z : ℝ → ℝ → ℂ)
    (hz : Continuous fun p : ℝ × ℝ => Z p.1 (h*p.2)) (hh : 0 < h) (ht : 1 < T) :
    IntegrableOn (fun t => ‖Z t (off T t)‖^4) (Jmid T) := by
  have ht' : ∀ t ∈ Jmid T, t/(2*Real.pi) ≠ 0 := by
    intro t hu
    exact (div_pos (by linarith [hu.1]) (by positivity : 0 < 2*Real.pi)).ne'
  have ho : ContinuousOn (off T) (Jmid T) := by
    unfold off
    exact continuousOn_const.sub (((continuous_id.continuousOn.div_const _).log ht').div_const _)
  have hc : ContinuousOn (fun t => Z t (off T t)) (Jmid T) := by
    simpa only [Function.comp_def, id, mul_div_cancel₀ _ hh.ne'] using
      hz.comp_continuousOn (continuousOn_id.prodMk (ho.div_const h))
  exact (hc.norm.pow 4).integrableOn_Icc

lemma off_int (hw : Local W) (f : ℝ → ℝ) (hh : 0 < h) (ht : 1 < T) :
    IntegrableOn (fun t => ‖shortWave f W h T t (off T t)‖^4) (Jmid T) :=
  off_int_aux (shortWave f W h T) (joint_short hw f T h) hh ht

lemma moving_integral {f W : ℝ → ℝ} (hw : Local W) (hh : 0 < h) (ht : 1 < T)
    (hl : Real.log (2*Real.pi) ≤ h * Real.log T) :
    (∫ t in Jmid T, ‖shortWave f W h T t (off T t)‖^4) ≤
      8 * ((∫ t in Jmid T, ‖shortWave f W h T t 0‖^4) +
        ∫ b in Set.Icc (0:ℝ) 1, ∫ t in Jmid T, ‖shortWave f (deriv W) h T t (h*b)‖^4) := by
  let g (t b : ℝ) := ‖shortWave f (deriv W) h T t (h*b)‖^4
  have hc : Continuous (Function.uncurry g) := (joint_short hw.derivative f T h).norm.pow 4
  have hi : Integrable (Function.uncurry g) ((volume.restrict (Jmid T)).prod
      (volume.restrict (Set.Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h₁ : IntegrableOn (fun t => ‖shortWave f W h T t 0‖^4) (Jmid T) :=
    ((cont_short f W T h 0).norm.pow 4).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => ∫ b in Set.Icc (0:ℝ) 1, g t b) (Jmid T) :=
    hi.integral_prod_left
  change _ ≤ 8 * (_ + ∫ b in Set.Icc (0:ℝ) 1, ∫ t in Jmid T, g t b)
  rw [← integral_integral_swap (f := g) hi,← integral_add h₁ h₂,← integral_const_mul]
  refine setIntegral_mono_on (off_int hw f hh ht) ((h₁.add h₂).const_mul 8) measurableSet_Icc ?_
  intro t htm
  have hd : Continuous (fun b => shortWave f (deriv W) h T t (h*b)) :=
    by
      have hu : Continuous (fun b : ℝ => (t,b)) := continuous_const.prodMk continuous_id
      simpa only [Function.comp_def] using (joint_short hw.derivative f T h).comp hu
  have hu := fourth_shift (shifted_deriv hw f hh T t) hd (off_range hh ht hl htm)
  rw [mul_div_cancel₀ _ hh.ne',mul_zero] at hu
  exact hu

theorem moving_bound (he : MomentInput) (f W : ℝ → ℝ) (hf : Test f) (hw : Window W) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
      ∀ᶠ T : ℝ in atTop,
        (∫ t in Jmid T, ‖shortWave f W h T t (off T t)‖^4) ≤ A*h^2*T := by
  have hw' := Local.of_window hw
  obtain ⟨C,hc,hC⟩ := fixed_bound he f W hf hw'
  obtain ⟨D,hd,hD⟩ := fixed_bound he f _ hf hw'.derivative
  refine ⟨8*(C+D),by positivity,?_⟩
  intro h hh hh'
  filter_upwards [hC h hh hh',hD h hh hh',eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log (2*Real.pi)/h)] with T h₁ h₂ ht hl
  have hb := moving_integral (f := f) hw' hh ht ((div_le_iff₀' hh).mp hl)
  have hu : (∫ b in Set.Icc (0:ℝ) 1, ∫ t in Jmid T,
      ‖shortWave f (deriv W) h T t (h*b)‖^4) ≤ D*h^2*T := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := D*h^2*T) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => by positivity)]
      exact h₂ _ (mul_nonneg hh.le hb.1)
    · simp [Real.volume_real_Icc]
  exact hb.trans ((mul_le_mul_of_nonneg_left (add_le_add (h₁ 0 le_rfl) hu)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

end Annulus.Random
