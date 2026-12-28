import Conjectures.Cuts.Refutebb822231d341657de2999f20.Line
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Quot
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Paired

/- The gamma product and growth estimate are from xiao-qiu-qiu's ZE02.
Here the two axes are attached to the function and its reverse separately. -/
noncomputable section
open MeasureTheory Set ZetaWindow GridStability
open scoped Real
namespace OneSide

private def productFactor (s : ℂ) :=
  -(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s)

private lemma symmetric_factor (s : ℂ) : productFactor (1-s) = productFactor s := by
  unfold productFactor
  rw [show 1-s+2 = 3-s by ring, show 3-(1-s) = s+2 by ring, mul_right_comm]

private lemma product_growth {Q : ℂ → ℂ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 → ‖Q s‖ ≤ Real.exp (B*(1+s.im^2))) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖productFactor s * Q s‖ ≤ Real.exp (A*(1+s.im^2)) := by
  obtain ⟨M, hM, hm⟩ := gamma_pair.2.1
  refine ⟨M+B, by positivity, fun s hs => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul ((hm _ hs).trans (show M ≤ Real.exp M by linarith [Real.add_one_le_exp M]))
    (hb _ hs) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg hM.le (sq_nonneg s.im)]

private theorem reversed (f : ℝ → ℝ) (s : ℂ) :
    trans (fun x => f (-x)) s = trans f (1-s) := by
  unfold ZetaWindow.trans
  rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with x
  simp only [neg_neg, Complex.ofReal_neg]
  rw [show (s - 1/2) * -(x:ℂ) = (1-s-1/2)*x by ring]

private lemma transform_axis {f W : ℝ → ℝ} {Q : ℂ → ℂ}
    (hw : Continuous W)
    (hline : ∀ s : ℂ, line s → Integrable (weight W s) ∧
      trans f s = riemannZeta s * (∫ r : ℝ, weight W s r))
    (he : ∀ s : ℂ, line s → trans f s = Q s * xi s)
    (s : ℂ) (hs : line s) :
    Integrable (lap (axis W) s) ∧
    (∫ x : ℝ, lap (axis W) s x) = productFactor s * Q s := by
  obtain ⟨hi, hl⟩ := hline s hs
  obtain ⟨hint, ht⟩ := axis_transform hw hs hi
  refine ⟨hint, ht.trans ?_⟩
  have hid : productFactor s * riemannZeta s = xi s * (Complex.Gammaℝ (1-s) / 2) :=
    gamma_pair.2.2 s hs
  apply mul_left_cancel₀ (xi_ne (show 1 ≤ s.re by rw [show s.re = 5/4 from hs]; norm_num))
  rw [he s hs] at hl
  linear_combination -(productFactor s) * hl - (∫ r : ℝ, weight W s r) * hid

theorem reflect_nonzero {f : ℝ → ℝ} (hf : Ready f) (hpos : trans f (5/4) ≠ 0)
    {w v : ℝ → ℝ} (hw : Continuous w) (hv : Continuous v)
    (hc : Continuous (axis w)) (hd : Continuous (axis v))
    (hline : ∀ s : ℂ, line s → Integrable (weight w s) ∧
      trans f s = riemannZeta s * (∫ r : ℝ, weight w s r))
    (hline' : ∀ s : ℂ, line s → Integrable (weight v s) ∧
      trans (fun x => f (-x)) s = riemannZeta s * (∫ r : ℝ, weight v s r)) :
    (∀ x : ℝ, axis v (-x) = axis w x) ∧ axis w ≠ 0 := by
  obtain ⟨Q, hq, he⟩ := OneSide.band_quotient hf
  obtain ⟨B, hB, hb⟩ := strip_bound xi_diff hq he (OneSide.bounded_factors hf) (xi_floor zeta_floor)
  obtain ⟨A, hA, ha⟩ := product_growth hB hb
  have hmem (s : ℂ) (hs : line s) : s ∈ band ∧ 1-s ∈ band := by
    simp [band, show s.re = 5/4 from hs]
    norm_num
  have hp : AnalyticOnNhd ℂ productFactor band := gamma_pair.1
  have hx := transform_axis (Q := Q) hw hline (fun s hs => he s (hmem s hs).1)
  have hy := transform_axis (Q := fun s => Q (1-s)) hv hline' (by
    intro s hs
    rw [reversed, he (1-s) (hmem s hs).2, xi_sym])
  constructor
  · exact paired_strip hc hx hd hy (hp.mul hq) (by intro s _; rw [symmetric_factor]) hA ha
  intro h
  have line54 : line (5/4) := by norm_num [line]
  have hz := (hx _ line54).2
  have hprod : productFactor (5/4) ≠ 0 := by
    unfold productFactor
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))) (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  rw [h] at hz
  simp only [lap, Pi.zero_apply, mul_zero, integral_zero] at hz
  apply hpos
  rw [he _ (hmem _ line54).1, (mul_eq_zero.mp hz.symm).resolve_left hprod, zero_mul]

end OneSide
