import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Wave
import Conjectures.TriangleLogSaving.Zd04.Arc

noncomputable section
open MeasureTheory Complex Set Filter ZetaWindow
open scoped Topology
namespace HalfLog.WaveMellin

def coeff (g : ℂ → ℂ) (s : ℂ) :=
  ∫ t : ℝ in Ioo (-1) 1, weight g t * phase s (arc t)

def innerWave (g : ℂ → ℂ) (x : ℝ) :=
  ∫ t : ℝ in Ioo (-1) 1, weight g t * wave (arc t) x

lemma weight_cont {g : ℂ → ℂ} (hg : flat g) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (weight g) t :=
  speed_cont.continuousAt.mul ((hg.1 _ (arc_pos ht)).continuousAt.comp arc_cont.continuousAt)

lemma weight_bound {g : ℂ → ℂ} (hg : flat g) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, ‖weight g t‖ ≤ A * (arc t).im ^ n := by
  obtain ⟨C, hC, hc⟩ := hg.2 n
  refine ⟨2*C, by positivity, fun t ht => ?_⟩
  rw [weight, norm_mul, mul_assoc]
  exact mul_le_mul (speed_bound t) (hc t ht) (norm_nonneg _) (by norm_num)

private lemma phase_bound (s : ℂ) (t : ℝ) :
    ‖phase s (arc t)‖ ≤ Real.exp (Real.pi * ‖s‖) := by
  have hlog : ‖Complex.log (-(I * arc t))‖ ≤ Real.pi := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im, norm_neg, norm_mul, norm_I, arc_norm, one_mul, Real.log_one,
      abs_zero, zero_add]
    exact abs_arg_le_pi _
  rw [phase, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
  rw [norm_mul, norm_neg, norm_div, Complex.norm_two]
  exact mul_le_mul hlog (by linarith [norm_nonneg s]) (by positivity) Real.pi_pos.le

theorem coeff_diff {g : ℂ → ℂ} (hg : flat g) : Differentiable ℂ (coeff g) := by
  intro s
  obtain ⟨A, hA, ha⟩ := weight_bound hg 0
  let C := A * Real.exp (Real.pi * (‖s‖ + 2))
  have hm : Integrable (fun _ : ℝ => C) (volume.restrict (Ioo (-1 : ℝ) 1)) := integrableOn_const measure_Ioo_lt_top.ne
  refine diff_integral (F := fun v t => weight g t * phase v (arc t)) zero_lt_one hm ?_ ?_
  · intro w _
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    intro t ht
    exact ((weight_cont hg ht).mul
      ((phase_diff (arc_pos ht) w).continuousAt.comp arc_cont.continuousAt)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro w hw
    refine ⟨?_, ?_⟩
    · unfold phase
      fun_prop
    · have hwt : ‖weight g t‖ ≤ A := by simpa only [pow_zero, mul_one] using ha t ht
      have hw' : ‖w‖ ≤ ‖s‖ + 2 := by simpa using (norm_lt_of_mem_ball hw).le
      rw [norm_mul]
      exact mul_le_mul hwt ((phase_bound w t).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw' Real.pi_pos.le)))
        (norm_nonneg _) hA.le

private lemma wave_pair {p : ℝ × ℝ} (hp : 0 < (arc p.1).im) :
    ContinuousAt (fun q : ℝ × ℝ => wave (arc q.1) q.2) p := by
  let V : ℝ × ℝ → ℂ := fun q => arc q.1 * Real.exp (2*q.2)
  have hv : Continuous V :=
    (arc_cont.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)))
  have hz : 0 < (V p).im := by
    simp only [V, mul_im, ofReal_im, mul_zero, ofReal_re, zero_add]
    exact mul_pos hp (Real.exp_pos _)
  have hj := (continuousAt_jacobiTheta hz).comp (f := V) hv.continuousAt
  simpa only [Pi.sub_def, Function.comp_def, V, wave] using
    hj.sub (continuousAt_const (y := (1 : ℂ)))

private lemma joint_cont {g : ℂ → ℂ} (hg : flat g) (s : ℂ) :
    ContinuousOn (Function.uncurry fun t x => weight g t * scaled s (arc t) x)
      (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have ht := (weight_cont hg hp.1).comp (f := fun q : ℝ × ℝ => q.1) continuous_fst.continuousAt
  have he : ContinuousAt (fun q : ℝ × ℝ => Complex.exp (s * q.2)) p := by fun_prop
  have hv := wave_pair (p := p) (arc_pos hp.1)
  change ContinuousWithinAt (fun i : ℝ × ℝ => weight g i.1 * scaled s (arc i.1) i.2) _ p
  simpa only [scaled, Pi.mul_def, Function.comp_def] using
    (ht.mul (he.mul hv)).continuousWithinAt (s := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))

private lemma joint_integrable (hw : WaveBound) {g : ℂ → ℂ} (hg : flat g)
    {s : ℂ} (hs : Strip s) :
    Integrable (Function.uncurry fun t x => weight g t * scaled s (arc t) x)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod volume) := by
  obtain ⟨A, hA, ha⟩ := weight_bound hg 1
  obtain ⟨B, hB, hb⟩ := weight_bound hg 3
  obtain ⟨C, hC, hc⟩ := scaled_bound hw
  have hi : Integrable (fun _ : ℝ => (A+B)*C) (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine (hi.mul_prod exp_tail).mono' ?_ ?_
  · rw [Measure.restrict_prod_eq_prod_univ]
    exact (joint_cont hg s).aestronglyMeasurable (measurableSet_Ioo.prod .univ)
  · rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod .univ)] with p hp
    have ht := hp.1
    have hv := arc_pos ht
    refine hc s hs _ hv (weight g p.1) (A+B) (by positivity) ?_ ?_ p.2
    · simpa only [pow_one] using (ha p.1 ht).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (pow_nonneg hv.le 1))
    · exact (hb p.1 ht).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (pow_nonneg hv.le 3))

theorem inner_integral (hw : WaveBound) {g : ℂ → ℂ} (hg : flat g) {s : ℂ} (hs : Strip s) :
    Integrable (fun x : ℝ => Complex.exp (s * x) * innerWave g x) ∧
    (∫ x : ℝ, Complex.exp (s * x) * innerWave g x) = completedRiemannZeta s * coeff g s := by
  have hi := joint_integrable hw hg hs
  have he : (fun x : ℝ => Complex.exp (s * x) * innerWave g x) =
      fun x : ℝ => ∫ t : ℝ in Ioo (-1) 1, weight g t * scaled s (arc t) x := by
    funext x
    rw [innerWave, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact mul_left_comm (Complex.exp (s*x)) (weight g t) (wave (arc t) x)
  rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi, coeff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [integral_const_mul, wave_integral hw hs (arc_pos ht), mul_left_comm]

end HalfLog.WaveMellin
