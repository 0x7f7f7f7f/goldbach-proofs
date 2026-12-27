import Conjectures.TriangleLogSaving.Ig04.Core
import Conjectures.Goldbach.GmSmoothedExplicitFormula

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Set Filter GoldbachR581
open scoped Topology

variable {T a c x : ℝ} {s z : ℂ}

lemma win_compact : HasCompactSupport Quarter.win :=
  HasCompactSupport.of_support_subset_isCompact (K := Icc (0 : ℝ) (1/2)) isCompact_Icc
    fun _ h => ⟨(Quarter.win_in h).1.le,(Quarter.win_in h).2.le⟩

lemma win_analytic (s : ℂ) : AnalyticAt ℂ Quarter.W s :=
  analyticAt_laplaceTransform Quarter.win_cont win_compact s

lemma seed_an (T : ℝ) (s : ℂ) : AnalyticAt ℂ (seedM T) s := by
  have he : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w * T)) s :=
    (analyticAt_id.neg.mul analyticAt_const).cexp
  exact (analyticAt_const.mul he).mul ((win_analytic (-s)).comp analyticAt_id.neg)

lemma seed_diff (T : ℝ) : Differentiable ℂ (seedM T) :=
  fun s => (seed_an T s).differentiableAt

lemma win_vert (a t : ℝ) :
    ‖Quarter.W (-verticalPoint a t)‖ ≤ ‖Quarter.W (-(a : ℂ))‖ := by
  let g (y : ℝ) := Quarter.win y * Real.exp (-a * y)
  have hg : 0 ≤ ∫ y, g y :=
    integral_nonneg fun y => mul_nonneg (Quarter.win_bound y).1 (Real.exp_pos _).le
  have ha : Quarter.W (-(a : ℂ)) = ((∫ y, g y : ℝ) : ℂ) := by
    rw [Quarter.W, Quarter.transform, ← integral_complex_ofReal]
    congr 1
    ext y : 1
    simp [g, ofReal_exp]
  rw [ha, norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
  unfold Quarter.W Quarter.transform
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  ext y : 1
  simp [norm_exp, g, abs_of_nonneg (Quarter.win_bound y).1]

lemma seed_vert (T a t : ℝ) : ‖seedM T (verticalPoint a t)‖ ≤ ‖seedM T (a : ℂ)‖ := by
  simp only [seedM, norm_mul, norm_exp, mul_re, neg_re, neg_im, verticalPoint_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (win_vert a t) (by positivity)

def amp (T : ℝ) := scaled T * Real.exp T * 1200
lemma amp_pos (T : ℝ) : 0 < amp T := by
  have := scaled_pos T
  unfold amp
  positivity

lemma seed_small (hT : 0 ≤ T) (hs : -1 ≤ s.re) :
    ‖seedM T s‖ ≤ amp T / (1 + ‖s‖)^2 := by
  have h1 : ‖Quarter.W (-s)‖ ≤ 1200 / (1 + ‖s‖)^2 := by
    simpa only [norm_neg] using Quarter.W_bound (z := -s) (by rw [neg_re]; linarith)
  have h2 : -s.re * T ≤ T := by nlinarith
  rw [seedM, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (scaled_pos _), norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  unfold amp
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2)
    (scaled_pos _).le) h1 (norm_nonneg _) (mul_nonneg (scaled_pos _).le (Real.exp_pos _).le)

/-- Cauchy's estimate preserves the quadratic decay of the pulse. -/
lemma seed_slope (hT : 0 ≤ T) (hs : 0 ≤ s.re) :
    ‖deriv (seedM T) s‖ ≤ 4 * amp T / (1 + |s.im|)^2 := by
  have ha := amp_pos T
  have hb (w : ℂ) (hw : w ∈ Metric.sphere s 1) :
      ‖seedM T w‖ ≤ 4 * amp T / (1 + |s.im|)^2 := by
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hwr := (abs_re_le_norm (w - s)).trans hw.le
    rw [sub_re] at hwr
    have hw0 : -1 ≤ w.re := by linarith [(abs_le.mp hwr).1]
    have h1 : 1 + |s.im| ≤ 2 * (1 + ‖w‖) := by
      have h2 : ‖s‖ ≤ ‖w‖ + 1 := by
        simpa only [hw] using norm_le_norm_add_norm_sub w s
      linarith [abs_im_le_norm s, norm_nonneg w]
    refine (seed_small hT hw0).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
      ha.le).trans_eq (by ring)
  simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := s) (by norm_num : (0:ℝ) < 1) (seed_diff T).diffContOnCl hb

lemma seed_decay (hT : 0 ≤ T) (hs : 0 ≤ s.re) :
    ‖seedM T s‖ ≤ amp T / (1 + |s.im|)^2 := by
  have h1 : 1 + |s.im| ≤ 1 + ‖s‖ := add_le_add_right (abs_im_le_norm _) _
  exact (seed_small hT (by linarith : -1 ≤ s.re)).trans
    (div_le_div_of_nonneg_left (amp_pos _).le (by positivity)
      (pow_le_pow_left₀ (by positivity) h1 _))

end Ig04Core.Mell
