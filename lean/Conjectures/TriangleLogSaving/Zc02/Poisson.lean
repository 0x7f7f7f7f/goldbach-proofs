import Conjectures.TriangleLogSaving.Zc02.Base
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS

open AnalyticNumberTheory AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.Gamma
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks

noncomputable section

namespace ZDen

-- Adapted from lixiang90's LocalPoleWindow in MGWLS. Enlarge the digamma strip
-- to accommodate the abscissa 5/2, where the Poisson kernel has width 2.
private theorem pole_estimate (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ (Z : ZetaZeroEnumeration) {s : ℂ}, 0 < s.re → s.re ≤ 3 → 2 ≤ |s.im| →
      riemannZeta s ≠ 0 →
      |Z.poissonMass s - (deriv riemannZeta s / riemannZeta s).re -
        (1/2) * Real.log (|s.im|/(2*Real.pi))| ≤ C / |s.im| := by
  obtain ⟨D, hD, H⟩ := abs_re_digamma_sub_log_height_le 3 (by norm_num)
  refine ⟨1+D, by positivity, ?_⟩
  intro Z s hs hs₂ ht hζ
  have ht₀ : 0 < |s.im| := two_pos.trans_le ht
  have hs₀ : s ≠ 0 := fun he => by simp [he] at hs
  have hs₁ : s ≠ 1 := fun he => by rw [he, Complex.one_im, abs_zero] at ht; linarith
  let z : ℂ := s/2+1
  have hzre : z.re = s.re/2+1 := by simp [z]
  have hzim : |z.im| = |s.im|/2 := by simp [z, abs_div]
  have hgz := H z (by rw [hzre, abs_of_nonneg (by linarith)]; linarith)
    (by rw [hzim]; linarith)
  rw [hzim] at hgz
  have hp : |((1 : ℂ)/(s-1)).re| ≤ 1/|s.im| := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div, norm_one]
    apply one_div_le_one_div_of_le ht₀
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm (s-1)
  have hlog : Real.log (|s.im|/(2*Real.pi)) = Real.log (|s.im|/2) - Real.log Real.pi := by
    rw [← Real.log_div (div_pos ht₀ two_pos).ne' Real.pi_ne_zero]
    congr 1
    ring
  have he : Z.poissonMass s - (deriv riemannZeta s / riemannZeta s).re -
      (1/2) * Real.log (|s.im|/(2*Real.pi)) =
      ((1 : ℂ)/(s-1)).re + (1/2) * ((AnalyticTools.Gamma.digamma z).re - Real.log (|s.im|/2)) := by
    rw [← Z.re_logDeriv_xi_eq_poissonMass hRH hs₀ (fun hz => hζ (xi_eq_zero_iff.mp hz).1),
      xi_logDeriv_eq_parts hs hs₁ hζ, hlog]
    change _ = _ + (1/2) * ((AnalyticTools.Gamma.digamma (s/2+1)).re - _)
    simp only [Complex.add_re, Complex.sub_re]
    norm_num [Complex.mul_re]
    ring
  rw [he]
  calc
    _ ≤ |((1 : ℂ)/(s-1)).re| + |(1/2 : ℝ) * ((AnalyticTools.Gamma.digamma z).re - Real.log (|s.im|/2))| := abs_add_le ..
    _ ≤ 1/|s.im| + (1/2) * (D/(|s.im|/2)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      exact add_le_add hp (mul_le_mul_of_nonneg_left hgz (by norm_num))
    _ = (1+D) / |s.im| := by ring

private def linePt (t : ℝ) : ℂ := ((5/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

private theorem logDeriv_bound (t : ℝ) :
    (deriv riemannZeta (linePt t) / riemannZeta (linePt t)).re ≤ 6 := by
  have h := norm_riemannZeta_ge_of_one_lt_re (by norm_num : (1 : ℝ) < 5/2) t
  have h' := norm_deriv_riemannZeta_le_of_one_lt_re (by norm_num : (1 : ℝ) < 5/2) t
  unfold linePt
  apply (Complex.re_le_norm _).trans
  rw [norm_div, div_le_iff₀ (by linarith)]
  linarith

private theorem kernel_eq (hRH : RiemannHypothesisProp) (Z : ZetaZeroEnumeration) (t : ℝ) :
    (∑' n, 4 / (4 + ((Z.zero n).im - t)^2)) = 2 * Z.poissonMass (linePt t) := by
  have hr : (linePt t).re = 5 / 2 := by simp [linePt]
  have hi : (linePt t).im = t := by simp [linePt]
  rw [ZetaZeroEnumeration.poissonMass, hr, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hz := riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr, hi, hz]
  ring

-- Use Pc04.ZeroBlocks only for summability. Comparing directly to height 2
-- keeps the final constant independent of the chosen enumeration.
private theorem small_height (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    (∑' n, 4 / (4 + ((Z.zero n).im - s)^2)) ≤
      3 * ∑' n, 4 / (4 + ((Z.zero n).im - 2)^2) := by
  obtain ⟨_, _, H⟩ := zero_cauchy_sum_le Z hRH
  have hsum (t : ℝ) : Summable (fun n => 4 / (4 + ((Z.zero n).im - t)^2)) := by
    simpa only [← mul_div_assoc, mul_one] using ((H t).1.mul_left 4)
  rw [← tsum_mul_left]
  refine (hsum s).tsum_le_tsum (fun n => ?_) ((hsum 2).mul_left 3)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((Z.zero n).im - s), sq_nonneg ((Z.zero n).im - s - (s - 2))]

theorem zeroBound (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ (Z : ZetaZeroEnumeration) (T s : ℝ), 2 ≤ T → s ∈ Set.Icc 0 T →
      (∑' n, 4 / (4 + ((Z.zero n).im - s)^2)) ≤ Real.log T + C := by
  have hr := riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨D, hD, HD⟩ := pole_estimate hr
  have large (Z : ZetaZeroEnumeration) (s : ℝ) (hs : 2 ≤ s) :
      (∑' n, 4 / (4 + ((Z.zero n).im - s)^2)) ≤ Real.log s + (12 + 2 * D) := by
    have hs0 : 0 < s := by linarith
    have hre : (linePt s).re = 5/2 := by simp [linePt]
    have him : |(linePt s).im| = s := by simp [linePt, abs_of_pos hs0]
    have hz := riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hr (linePt s)
      (by rw [hre]; norm_num)
    have h := HD Z (s := linePt s) (by linarith) (by linarith) (by rwa [him]) hz
    rw [him] at h
    have hl : Real.log (s / (2 * Real.pi)) ≤ Real.log s :=
      Real.log_le_log (by positivity) (div_le_self hs0.le (by linarith [Real.pi_gt_three]))
    have hd : D / s ≤ D := div_le_self hD.le (by linarith)
    rw [kernel_eq hr]
    linarith [(abs_le.mp h).2, logDeriv_bound s]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨3 * (Real.log 2 + (12 + 2 * D)), by positivity, ?_⟩
  intro Z T s hT hs
  rcases le_total 2 s with h | h
  · have hl := Real.log_le_log (show 0 < s by linarith) hs.2
    linarith [large Z s h]
  · have hl : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    linarith [small_height hRH Z s hs.1 h, large Z 2 le_rfl]

end ZDen
