import Conjectures.TriangleLogSaving.Ze02.Vertical.Result

/- The shifted Gaussian comparison of xiao-qiu-qiu (ZE02 Vertical)
is used here for two distinct functions, without a symmetry condition. -/
noncomputable section
open MeasureTheory Complex Filter GridStability GridStability.Gaussian
open scoped FourierTransform Topology Real
namespace OneSide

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
theorem paired_shift {F G : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F band)
    (he : ∀ s : ℂ, line s → F (1-s) = G s)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 → ‖F s‖ ≤ Real.exp (B*(1+s.im^2))) (h : ℝ) :
    (∫ t : ℝ, gaussian (2*(B+1)) h (vertical (5/4) t) * F (vertical (5/4) t)) =
      ∫ t : ℝ, gaussian (2*(B+1)) (-h) (vertical (5/4) t) * G (vertical (5/4) t) := by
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

lemma pair_of_fourier {f g : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f) (hc' : Continuous g) (hi' : Integrable g)
    (he : ∀ h : ℝ, (∫ x : ℝ, exp (-(h:ℂ)*x*I) * f x) =
      ∫ x : ℝ, exp (-((-h:ℝ):ℂ)*x*I) * g x) (x : ℝ) : g (-x) = f x := by
  let d : ℝ → ℂ := fun t => g (-t) - f t
  have hd : Continuous d := by unfold d; fun_prop
  have hid : Integrable d := hi'.comp_neg.sub hi
  have hz : 𝓕 d = 0 := by
    funext t
    let h := 2*π*t
    let e (a x : ℝ) := exp (-(a:ℂ)*x*I)
    have hei (k : ℝ → ℂ) (hk : Integrable k) :
        Integrable (fun x => e h x * k x) := by
      refine hk.norm.mono' ((Continuous.aestronglyMeasurable (f := e h)
        (by unfold e; fun_prop)).mul hk.aestronglyMeasurable) ?_
      exact ae_of_all _ fun u => by simp [e, norm_exp, mul_re, mul_im]
    have hneg : (∫ u : ℝ, e h u * g (-u)) = ∫ u : ℝ, e (-h) u * g u := by
      rw [← integral_neg_eq_self _ volume]
      simp [e]
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul, show ∀ u : ℝ, exp ((-2*π*u*t:ℝ)*I) = e h u by
      intro u; unfold e h; push_cast; congr 1; ring]
    unfold d
    simp_rw [mul_sub]
    rw [integral_sub (hei _ hi'.comp_neg) (hei _ hi), hneg]
    exact sub_eq_zero.mpr (he h).symm
  have hv := hd.fourierInv_fourier_eq hid (by rw [hz]; simp)
  apply sub_eq_zero.mp
  change d x = 0
  rw [← hv, hz, Real.fourierInv_eq]
  simp

theorem paired_strip {L P : ℝ → ℂ} {F G : ℂ → ℂ} (hc : Continuous L)
    (hi : ∀ s : ℂ, line s → Integrable (lap L s) ∧ (∫ x : ℝ, lap L s x) = F s)
    (hc' : Continuous P) (hi' : ∀ s : ℂ, line s → Integrable (lap P s) ∧ (∫ x : ℝ, lap P s x) = G s)
    (ha : AnalyticOnNhd ℂ F band) (he : ∀ s : ℂ, line s → F (1-s) = G s)
    {B : ℝ} (hB : 0 < B) (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖F s‖ ≤ Real.exp (B*(1+s.im^2))) (x : ℝ) : P (-x) = L x := by
  let A := 2*(B+1)
  have hA : 0 < A := by unfold A; positivity
  have hline (t : ℝ) : line (vertical (5/4) t) := by simp [line, vertical]
  have hint := (hi _ (hline 0)).1
  have hint' := (hi' _ (hline 0)).1
  have hsym : smooth P A (-x) = smooth L A x := by
    apply pair_of_fourier (by unfold smooth; fun_prop) (smooth_int hc hint hA) (by unfold smooth; fun_prop) (smooth_int hc' hint' hA)
    intro h
    apply mul_left_cancel₀ (factor_ne hA)
    rw [← formula hc hint hA, ← formula hc' hint' hA]
    simp_rw [fun t => (hi _ (hline t)).2, fun t => (hi' _ (hline t)).2]
    exact paired_shift ha he hB hb h
  unfold smooth at hsym
  rw [ofReal_neg, neg_sq] at hsym
  exact mul_left_cancel₀ (exp_ne_zero _) hsym

end OneSide
