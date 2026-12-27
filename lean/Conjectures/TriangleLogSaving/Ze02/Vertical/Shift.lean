import Conjectures.TriangleLogSaving.Ze02.Basic

/- A single fixed Gaussian suffices to move a vertical line. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace GridStability

def vertical (x t : ℝ) : ℂ := x + t * I

private lemma vertical_int {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F band)
    {C : ℝ} (hb : ∀ z : ℂ, |z.re-1/2| ≤ 3/4 → ‖F z‖ ≤ C * Real.exp (-z.im^2))
    {x : ℝ} (hx : |x-1/2| ≤ 3/4) : Integrable (fun t => F (vertical x t)) := by
  have he (t : ℝ) : |(vertical x t).re-1/2| ≤ 3/4 := by simpa [vertical] using hx
  have hc : Continuous (fun t => F (vertical x t)) :=
    ha.continuousOn.comp_continuous (by unfold vertical; fun_prop) fun t =>
      show |(vertical x t).re-1/2| < 1 by linarith [he t]
  apply ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul C).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun t => by simpa [vertical] using hb _ (he t)

/-- Deform the integral from the left edge to the right edge. -/
theorem vertical_shift {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F band)
    {C : ℝ} (hb : ∀ z : ℂ, |z.re-1/2| ≤ 3/4 → ‖F z‖ ≤ C * Real.exp (-z.im^2)) :
    (∫ t : ℝ, F (vertical (5/4) t)) = ∫ t : ℝ, F (vertical (-1/4) t) := by
  let a : ℝ := -1/4
  let b : ℝ := 5/4
  have hstrip {x : ℝ} (hx : x ∈ uIcc a b) : |x-1/2| ≤ 3/4 := by
    rw [uIcc_of_le (by norm_num [a,b])] at hx
    obtain ⟨h₁,h₂⟩ := hx
    unfold a b at *
    rw [abs_le]; constructor <;> linarith
  let side (y : ℝ) := ∫ x in a..b, F (vertical x y)
  have hside (y : ℝ) : ‖side y‖ ≤ C * Real.exp (-y^2) * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    simpa [vertical] using hb (vertical x y)
      (by simpa [vertical] using hstrip (uIoc_subset_uIcc hx))
  have hlim : Tendsto (fun R : ℝ => C * Real.exp (-R^2) * |b-a|) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (α := ℝ) (show 2 ≠ (0:ℕ) by decide))
    simpa [Function.comp_def] using (h.const_mul C).mul_const |b-a|
  have htop : Tendsto side atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall hside) hlim
  have hbot : Tendsto (fun R => side (-R)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun R => by simpa using hside (-R)) hlim
  let seg (x R : ℝ) := ∫ y in -R..R, F (vertical x y)
  have hv (x : ℝ) (hx : |x-1/2| ≤ 3/4) :
      Tendsto (seg x) atTop (𝓝 (∫ t, F (vertical x t))) :=
    intervalIntegral_tendsto_integral (vertical_int ha hb hx) tendsto_neg_atTop_atBot tendsto_id
  have hz (R : ℝ) : side (-R) - side R + I * seg b R - I * seg a R = 0 := by
    have hd : DifferentiableOn ℂ F (uIcc a b ×ℂ uIcc (-R) R) := by
      apply ha.differentiableOn.mono
      intro z hz
      change |z.re - 1/2| < 1
      linarith [hstrip (show z.re ∈ uIcc a b from hz.1)]
    exact integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,-R⟩ ⟨b,R⟩ hd
  have h := ((hbot.sub htop).add ((hv b (by norm_num [b])).const_mul I)).sub
    ((hv a (by norm_num [a])).const_mul I)
  have h0 := tendsto_nhds_unique h (tendsto_const_nhds.congr (fun R => (hz R).symm))
  rw [sub_self, zero_add, sub_eq_zero] at h0
  exact mul_left_cancel₀ I_ne_zero h0

def gaussian (A h : ℝ) (s : ℂ) : ℂ :=
  exp ((A:ℂ) * (s-1/2-h*I)^2)

theorem gaussian_sym (A h : ℝ) (s : ℂ) : gaussian A h (1-s) = gaussian A (-h) s := by
  unfold gaussian
  push_cast
  congr 1
  ring

private lemma gaussian_bound {B : ℝ} (hB : 0 < B) (h : ℝ) (s : ℂ)
    (hs : |s.re-1/2| ≤ 3/4) :
    ‖gaussian (2*(B+1)) h s‖ * Real.exp (B*(1+s.im^2)) ≤
      Real.exp (2*(B+1)*(1+h^2)+B) * Real.exp (-s.im^2) := by
  have hr : (s.re-1/2)^2 ≤ 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hs
    nlinarith
  have ht : 2*(s.im-h)^2 ≥ s.im^2-2*h^2 := by nlinarith [sq_nonneg (s.im-2*h)]
  rw [gaussian, norm_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hx : Complex.re ((s - 1/2 - (h:ℂ)*I)^2) = (s.re-1/2)^2-(s.im-h)^2 := by
    simp [sq, mul_re, mul_im]
  rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hx]
  linarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2*(B+1)),
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ B+1)]

/-- Reflection turns the shifted line into the opposite modulation. -/
theorem gaussian_shift {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F band)
    (he : ∀ s : ℂ, line s → F (1-s) = F s)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 → ‖F s‖ ≤ Real.exp (B*(1+s.im^2))) (h : ℝ) :
    (∫ t : ℝ, gaussian (2*(B+1)) h (vertical (5/4) t) * F (vertical (5/4) t)) =
      ∫ t : ℝ, gaussian (2*(B+1)) (-h) (vertical (5/4) t) * F (vertical (5/4) t) := by
  have hg : AnalyticOnNhd ℂ (gaussian (2*(B+1)) h) band := by
    have hg : Differentiable ℂ (gaussian (2*(B+1)) h) := by unfold gaussian; fun_prop
    exact fun s _ => hg.analyticAt s
  have hs := vertical_shift (hg.mul ha)
    (C := Real.exp (2*(B+1)*(1+h^2)+B)) (fun s hs => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb _ hs) (norm_nonneg _)).trans (gaussian_bound hB h s hs))
  refine hs.trans ?_
  rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [show vertical (-1/4) (-t) = 1 - vertical (5/4) t by unfold vertical; push_cast; ring,
    gaussian_sym, he _ (by simp [line, vertical])]

end GridStability
