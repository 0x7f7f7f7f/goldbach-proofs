import Conjectures.TriangleLogSaving.Ig04.Window

noncomputable section
namespace Ig04Core

open Filter Set Metric
open scoped Topology Real ComplexConjugate NNReal

def factor (s : ℂ) : ℂ :=
  (Complex.exp (-s / 4) - 1)^2 / ((-s)^2 * (Quarter.normal : ℂ)) / (normT : ℂ)
def qlog (s : ℂ) : ℂ := Complex.log (factor s)
def expo (T : ℝ) (s : ℂ) : ℂ := ((β : ℂ) - s) * T + qlog s

lemma factor_eq {s : ℂ} (hs : 0 < s.re) :
    factor s = Quarter.W (-s) / (normT : ℂ) := by
  have h : s ≠ 0 := by intro e; simp [e] at hs
  rw [Quarter.W_formula (neg_ne_zero.mpr h)]
  rfl

lemma factor_real {x : ℝ} (hx : 0 < x) :
    factor (x : ℂ) = (↑(tilt x / normT) : ℂ) := by
  rw [factor_eq (by simpa using hx),W_real hx,Complex.ofReal_div]

lemma factor_beta : factor (β : ℂ) = 1 := by
  rw [factor_real beta_pos, tilt_beta, div_self normT_pos.ne', Complex.ofReal_one]

lemma qlog_beta : qlog (β : ℂ) = 0 := by simp [qlog, factor_beta]

lemma qlog_analytic : AnalyticAt ℂ qlog (β : ℂ) := by
  have hp : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_pos.ne'
  have hn : (Quarter.normal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Quarter.normal_pos.ne'
  have hr : (normT : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr normT_pos.ne'
  have hf : AnalyticAt ℂ factor (β : ℂ) := by
    unfold factor
    fun_prop (disch := first | exact hr | exact mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr hp)) hn | norm_num)
  exact hf.clog (by rw [factor_beta]; exact Complex.one_mem_slitPlane)

lemma seedM_exp {s : ℂ} (hs : 0 < s.re) (T : ℝ) :
    seedM T s = Complex.exp (expo T s) := by
  have hw : 0 < ‖Quarter.W (-s)‖ := by
    have h : s ≠ 0 := by intro e; simp [e] at hs
    rw [Quarter.W_formula (neg_ne_zero.mpr h)]
    apply norm_pos_iff.mpr
    apply div_ne_zero
    · apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro he
      have hh : ‖Complex.exp (-s/4)‖ < 1 := by
        rw [Complex.norm_exp, Real.exp_lt_one_iff]
        simp
        linarith
      rw [he, norm_one] at hh
      exact lt_irrefl _ hh
    exact mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr h)) (Complex.ofReal_ne_zero.mpr Quarter.normal_pos.ne')
  have hf : factor s ≠ 0 := by
    rw [factor_eq hs]
    exact div_ne_zero (norm_pos_iff.mp hw) (Complex.ofReal_ne_zero.mpr normT_pos.ne')
  rw [expo, qlog, Complex.exp_add, Complex.exp_log hf, factor_eq hs, seedM, scaled,
    Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul,
    sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg]
  ring

lemma exp_qlog_real {x : ℝ} (hx : 0 < x) :
    Real.exp (qlog (x : ℂ)).re = tilt x / normT := by
  rw [qlog, factor_real hx, Complex.log_re, Complex.norm_of_nonneg (div_pos (tilt_pos hx) normT_pos).le,
    Real.exp_log (div_pos (tilt_pos hx) normT_pos)]

lemma seedM_deriv {s : ℂ} (hs : 0 < s.re) (h : DifferentiableAt ℂ qlog s) (T : ℝ) :
    deriv (seedM T) s = Complex.exp (expo T s) * (-T + deriv qlog s) := by
  have he : seedM T =ᶠ[𝓝 s] fun w => Complex.exp (expo T w) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with w hw
    exact seedM_exp hw T
  have ha : HasDerivAt (expo T) (-(T:ℂ) + deriv qlog s) s := by
    simpa [expo] using! (((hasDerivAt_id' s).const_sub (β : ℂ)).mul_const (T:ℂ)).add h.hasDerivAt
  exact (ha.cexp.congr_of_eventuallyEq he).deriv

structure Chamber (r M : ℝ) : Prop where
  rad : 0 < r
  thin : r ≤ 1 / 4
  cost : 0 < M
  lip : ∀ z ∈ closedBall (β : ℂ) r, ∀ w ∈ closedBall (β : ℂ) r,
    ‖qlog z - qlog w‖ ≤ M * ‖z - w‖
  diff : ∀ z ∈ closedBall (β : ℂ) r, DifferentiableAt ℂ qlog z ∧ ‖deriv qlog z‖ ≤ M
  low : ∀ z ∈ closedBall (β : ℂ) r, ‖qlog z‖ ≤ π / 10
  close : ∀ z ∈ closedBall (β : ℂ) r,
    0.9 * v ≤ gap z.re z.im ∧ gap z.re z.im ≤ 1.1 * v
  loss : ∀ z ∈ closedBall (β : ℂ) r, Ig04Core.loss β 0 / 2 ≤ Ig04Core.loss z.re 0

theorem chamber_exists : ∃ r M : ℝ, Chamber r M := by
  obtain ⟨C,U,hU,hL⟩ := qlog_analytic.hasStrictFDerivAt.exists_lipschitzOnWith
  have hq : ∀ᶠ z in 𝓝 (β : ℂ), ‖qlog z‖ ≤ π / 10 :=
    (qlog_analytic.continuousAt.norm.eventually
      (gt_mem_nhds (by rw [qlog_beta, norm_zero]; positivity : ‖qlog (β : ℂ)‖ < π / 10))).mono
      (fun _ h => le_of_lt h)
  have hg : ∀ᶠ z in 𝓝 (β : ℂ), 0.9 * v ≤ gap z.re z.im ∧ gap z.re z.im ≤ 1.1 * v := by
    have h₀ : gap (β : ℂ).re (β : ℂ).im = v := rfl
    exact (gap_cont.eventually (Ioo_mem_nhds (by linarith [v_pos] : 0.9 * v < gap (β : ℂ).re (β : ℂ).im)
      (by linarith [v_pos] : gap (β : ℂ).re (β : ℂ).im < 1.1 * v))).mono
      (fun _ h => ⟨h.1.le, h.2.le⟩)
  have hl : ∀ᶠ z in 𝓝 (β : ℂ), loss β 0 / 2 ≤ loss z.re 0 := by
    have hc : ContinuousAt (fun z : ℂ => loss z.re 0) (β : ℂ) :=
      loss_cont.comp (f := Complex.re) (x := (β : ℂ)) Complex.continuous_re.continuousAt
    exact (hc.eventually (lt_mem_nhds
      (by dsimp; linarith [loss_zero_pos beta_pos] : loss β 0 / 2 < loss (β : ℂ).re 0))).mono
        (fun _ h => le_of_lt h)
  have hs : ∀ᶠ z in 𝓝 (β : ℂ), U ∈ 𝓝 z ∧ AnalyticAt ℂ qlog z ∧ ‖qlog z‖ ≤ π / 10 ∧
      (0.9 * v ≤ gap z.re z.im ∧ gap z.re z.im ≤ 1.1 * v) ∧ loss β 0 / 2 ≤ loss z.re 0 :=
    (eventually_eventually_nhds.mpr hU).and (qlog_analytic.eventually_analyticAt.and (hq.and (hg.and hl)))
  obtain ⟨δ,hδ,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let r := min δ (1 / 4)
  have hr : 0 < r := by unfold r; positivity
  have hmm : closedBall (β : ℂ) r ⊆ closedBall (β : ℂ) δ := closedBall_subset_closedBall (min_le_left ..)
  have hh (z) (hz : z ∈ closedBall (β : ℂ) r) := hD (hmm hz)
  have hU' (z) (hz : z ∈ closedBall (β : ℂ) r) := mem_of_mem_nhds (hh z hz).1
  refine ⟨r, (C:ℝ)+1, hr, min_le_right .., by positivity, ?_, ?_,
    fun z hz => (hh z hz).2.2.1,fun z hz => (hh z hz).2.2.2.1,fun z hz => (hh z hz).2.2.2.2⟩
  · intro z hz w hw
    exact (lipschitzOnWith_iff_norm_sub_le.mp hL (hU' z hz) (hU' w hw)).trans
      (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))
  · intro z hz
    exact ⟨(hh z hz).2.1.differentiableAt, (norm_deriv_le_of_lipschitzOn (hh z hz).1 hL).trans (by simp)⟩

end Ig04Core
