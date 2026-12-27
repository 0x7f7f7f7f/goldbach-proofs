import Conjectures.TriangleLogSaving.Ze02.Basic
import Conjectures.TriangleLogSaving.Zd04.Collision.Kernel
import Conjectures.TriangleLogSaving.Zd04.Positive.Regular
import Conjectures.TriangleLogSaving.Za01.Basis.Result

noncomputable section
open MeasureTheory Filter ZetaWindow HalfLog
open scoped Topology
namespace GridStability

lemma open_band : IsOpen band :=
  isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const

/-- The same majorant works on a whole closed vertical strip. -/
theorem moment_majorant {f : ℝ → ℝ} (hf : ker f) {b : ℝ} (hb : b < 1) (j : ℕ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ s : ℂ, |s.re-1/2| ≤ b → ∀ x : ℝ,
      ‖(x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x‖ ≤ g x := by
  obtain ⟨C, hC, h⟩ := Collision.value_bound hf
  let r := 2/(1-b)
  have hr : 0 < r := div_pos two_pos (by linarith)
  have he : Integrable (fun x : ℝ => Real.exp (-(|x|/r))) := by
    simpa only [Positive.expTail, abs_div, abs_of_pos hr] using
      Positive.tail_int.comp_div (R := r) hr.ne'
  let K := (j.factorial:ℝ)*r^j
  refine ⟨_, he.const_mul (K*C), fun s hs x => ?_⟩
  have hk : 0 < K := by unfold K; positivity
  have hp : |x|^j ≤ K * Real.exp (|x|/r) := by
    have h1 := Real.pow_div_factorial_le_exp _ (show 0 ≤ |x|/r by positivity) j
    have h2 : (|x|/r)^j ≤ Real.exp (|x|/r) * j.factorial :=
      (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp h1
    rw [div_pow, div_le_iff₀ (by positivity : 0 < r^j)] at h2
    exact h2.trans_eq (by unfold K; ring)
  have hreal : ((s-1/2)*x).re ≤ b*|x| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (s-1/2).re = s.re-1/2 by norm_num]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul hp (Real.exp_le_exp.mpr hreal) (Real.exp_pos _).le
    (by positivity)) (h x) (abs_nonneg _) (by positivity)).trans_eq ?_
  have hx : |x|/r + b*|x| - |x| = -(|x|/r) := by
    unfold r
    rw [div_div_eq_mul_div]
    ring
  rw [← hx, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

private lemma moment_int {f : ℝ → ℝ} (hf : ker f) {s : ℂ} (hs : s ∈ band) (j : ℕ) :
    Integrable (fun x : ℝ => (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x) := by
  obtain ⟨_, hi, hu⟩ := moment_majorant hf (show |s.re-1/2| < 1 from hs) j
  have hc := (hf.2.1.1 0).continuous
  exact hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ (hu s le_rfl))

private lemma moment_deriv {f : ℝ → ℝ} (hf : ker f) {s : ℂ} (hs : s ∈ band) (j : ℕ) :
    HasDerivAt (fun z => J f z j) (J f s (j+1)) s := by
  let F (n : ℕ) (z : ℂ) (x : ℝ) := (x:ℂ)^n * Complex.exp ((z-1/2)*x) * f x
  obtain ⟨b, hsb, hb⟩ := exists_between (show |s.re-1/2| < 1 from hs)
  obtain ⟨_, hi, hu⟩ := moment_majorant hf hb (j+1)
  have hn : {z : ℂ | |z.re-1/2| < b} ∈ 𝓝 s :=
    (isOpen_lt (show Continuous (fun z : ℂ => |z.re-1/2|) by fun_prop) continuous_const).mem_nhds hsb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F j) (F' := F (j+1))
    hn ?_ (moment_int hf hs j) (moment_int hf hs (j+1)).aestronglyMeasurable
    (ae_of_all _ fun x z hz => hu z (le_of_lt hz) x) hi ?_).2
  · filter_upwards [open_band.mem_nhds hs] with z hz
    exact (moment_int hf hz j).aestronglyMeasurable
  · refine ae_of_all _ fun x z _ => ?_
    have h := (((hasDerivAt_id' z).sub_const (1/2 : ℂ)).mul_const (x : ℂ)).cexp
    unfold F
    convert (h.const_mul ((x : ℂ)^j)).mul_const (f x : ℂ) using 1
    ring

theorem band_transform {f : ℝ → ℝ} (hf : ker f) :
    AnalyticOnNhd ℂ (trans f) band ∧
    ∀ s ∈ band, ∀ j : ℕ, iteratedDeriv j (trans f) s = J f s j := by
  have h0 : trans f = fun z => J f z 0 := by funext z; simp [ZetaWindow.trans, J]
  constructor
  · intro s hs
    rw [Complex.analyticAt_iff_eventually_differentiableAt, h0]
    filter_upwards [open_band.mem_nhds hs] with z hz
    exact (moment_deriv hf hz 0).differentiableAt
  intro s hs j
  induction j generalizing s with
  | zero => rw [iteratedDeriv_zero, h0]
  | succ j ih =>
    have he : iteratedDeriv j (trans f) =ᶠ[𝓝 s] fun z => J f z j := by
      filter_upwards [open_band.mem_nhds hs] with z hz using ih z hz
    rw [iteratedDeriv_succ, he.deriv_eq, (moment_deriv hf hs j).deriv]

theorem band_bound {f : ℝ → ℝ} (hf : ker f) {b : ℝ} (hb : b < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, |s.re-1/2| ≤ b → ‖trans f s‖ ≤ M := by
  obtain ⟨g, hi, hu⟩ := moment_majorant hf hb 0
  refine ⟨1 + |∫ x, g x|, by positivity, fun s hs => ?_⟩
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans
    (by linarith [le_abs_self (∫ x, g x)])
  simpa only [pow_zero, one_mul] using hu s hs x

end GridStability
