import Conjectures.TriangleLogSaving.Zd04.Basic
import Conjectures.TriangleLogSaving.Za01.Zeros.Result

noncomputable section
open MeasureTheory Filter ZetaWindow
namespace HalfLog

/- A single exponential bound suffices on each disc and for each fixed moment. -/
private lemma rapid_majorant {f : ℝ → ℝ} (hb : rapid f) (r : ℝ) (j : ℕ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ s : ℂ, ‖s‖ ≤ r → ∀ x : ℝ,
      ‖(x : ℂ)^j * Complex.exp ((s-1/2)*x) * f x‖ ≤ g x := by
  obtain ⟨C, _, hf⟩ := hb ((j : ℝ) + r + 2)
  have ht : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero]
    norm_num
  refine ⟨fun x => C * Real.exp (-|x|), ht.const_mul C, fun s hs x => ?_⟩
  have hp : |x|^j ≤ Real.exp ((j : ℝ) * |x|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [Real.add_one_le_exp |x|]) j
  have hs' : ‖s-1/2‖ ≤ r+1 := by
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith
  have hz : ((s-1/2) * (x : ℂ)).re ≤ (r+1) * |x| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs' (abs_nonneg x)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul hp (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le
    (Real.exp_pos _).le) (hf x) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_left_comm _ C, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma rapid_moment_int {f : ℝ → ℝ} (hc : Continuous f) (hb : rapid f)
    (s : ℂ) (j : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ)^j * Complex.exp ((s-1/2)*x) * f x) := by
  obtain ⟨_, hi, hu⟩ := rapid_majorant hb ‖s‖ j
  exact hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ (hu s le_rfl))

private lemma rapid_moment_deriv {f : ℝ → ℝ} (hc : Continuous f) (hb : rapid f)
    (s : ℂ) (j : ℕ) : HasDerivAt (fun z => J f z j) (J f s (j+1)) s := by
  let G (n : ℕ) (z : ℂ) (x : ℝ) := (x : ℂ)^n * Complex.exp ((z-1/2)*x) * f x
  have hi (n : ℕ) (z : ℂ) : Integrable (G n z) := rapid_moment_int hc hb z n
  obtain ⟨_, hg, hu⟩ := rapid_majorant hb (‖s‖+1) (j+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G j) (F' := G (j+1))
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun z => (hi j z).aestronglyMeasurable) (hi j s)
    (hi (j+1) s).aestronglyMeasurable
    (ae_of_all _ fun x z hz => hu z (norm_lt_of_mem_ball hz).le x) hg ?_).2
  refine ae_of_all _ fun x z _ => ?_
  have h := (((hasDerivAt_id' z).sub_const (1/2 : ℂ)).mul_const (x : ℂ)).cexp
  unfold G
  convert (h.const_mul ((x : ℂ)^j)).mul_const (f x : ℂ) using 1
  ring

theorem rapid_diff {f : ℝ → ℝ} (hc : Continuous f) (hb : rapid f) :
    Differentiable ℂ (trans f) := by
  have he : trans f = fun z => J f z 0 := by funext z; simp [ZetaWindow.trans, J]
  rw [he]
  exact fun s => (rapid_moment_deriv hc hb s 0).differentiableAt

private lemma rapid_iterated {f : ℝ → ℝ} (hc : Continuous f) (hb : rapid f)
    (s : ℂ) (j : ℕ) : iteratedDeriv j (trans f) s = J f s j := by
  induction j generalizing s with
  | zero => simp [ZetaWindow.trans, J]
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (trans f) = fun z => J f z j from funext ih]
    exact (rapid_moment_deriv hc hb s j).deriv

/- At every zero of xi the prefactor has order zero, so multiplication preserves multiplicity. -/
theorem rapid_vanish {f : ℝ → ℝ} (hc : Continuous f) (hb : rapid f)
    (he : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, s*(s-1)*trans f s = F s * xi s) :
    vanish f := by
  obtain ⟨F, hF, heq⟩ := he
  have hd := rapid_diff hc hb
  have hfin (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
    intro htop
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z xi_diff.analyticAt).mp htop
    exact xi_zero (congrFun hz 0)
  rw [vanish_iff hd (rapid_iterated hc hb), entire_quotient_iff_order hd xi_diff hfin]
  let p (s : ℂ) := s * (s-1)
  have hid : p * trans f = F * xi := funext heq
  intro z
  by_cases hz : xi z = 0
  · have hp : AnalyticAt ℂ p z := by unfold p; fun_prop
    have hne : p z ≠ 0 := by
      intro h
      change z * (z-1) = 0 at h
      norm_num [xi, h] at hz
    have hle : analyticOrderAt xi z ≤ analyticOrderAt (p * trans f) z := by
      rw [hid, analyticOrderAt_mul (hF.analyticAt z) (xi_diff.analyticAt z)]
      exact le_add_self
    rwa [analyticOrderAt_mul hp (hd.analyticAt z), hp.analyticOrderAt_eq_zero.mpr hne,
      zero_add] at hle
  · rw [(xi_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hz]
    exact bot_le

end HalfLog
