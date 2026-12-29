import Conjectures.TriangleLogSaving.Zn01.Defs

noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real
namespace LogGrid

/- Uses the hyperbolic lower bound of allezgavin in ZK03. -/
private lemma slack4 (x : ℝ) : x^4 ≤ 512 * slack x := by
  have h : 1+x^2/32 ≤ Real.cosh (x/4) := by
    have e := lowerPoint (x/2)
    rw [show x/2/2 = x/4 by ring] at e
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  have hd := Real.cosh_two_mul (x/4)
  rw [show 2*(x/4) = x/2 by ring, Real.sinh_sq] at hd
  unfold slack
  linarith only [h2,hd]

private lemma largeExp (z : ℂ) (hr : |z.re| ≤ 1/2) (x : ℝ) :
    ‖Complex.exp (z*x)‖ ≤ 2 * Real.cosh (x/2) := by
  have he : (z*x).re ≤ |x/2| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right hr (abs_nonneg x)]
  rw [Complex.norm_exp, ← Real.cosh_abs, Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr he, Real.exp_pos (-|x/2|)]

private lemma polyLarge (u : ℂ) (m : ℝ) (hu : ‖u‖ ≤ m) (hm : 1 ≤ m) :
    ‖∑ i ∈ range 4, u^i / (i.factorial : ℂ)‖ ≤ 4 * m^4 := by
  calc
    _ ≤ ∑ i ∈ range 4, ‖u^i / (i.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range 4, m^4 := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hf : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
      exact (div_le_self (by positivity) hf).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans
          (pow_le_pow_right₀ hm (mem_range.mp hi).le))
    _ = _ := by simp

theorem rem (z : ℂ) (hz : ‖z‖ ≤ 1000) (hr : |z.re| ≤ 1/2) (x : ℝ) :
    ‖Complex.exp (z*x) - ∑ i ∈ range 4, (z*x)^i / (i.factorial : ℂ)‖ ≤
    (10:ℝ)^30 * slack x := by
  let m := 1000 * |x|
  have hu : ‖z*x‖ ≤ m := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have h4 : m^4 = 1000^4 * x^4 := by
    unfold m
    rw [mul_pow, show |x|^4 = x^4 by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, pow_mul]]
  have hs := slack4 x
  have hn : 0 ≤ slack x := by linarith only [hs, show 0 ≤ x^4 by positivity]
  rcases le_total m 1 with hm | hm
  · apply (Complex.norm_exp_sub_sum_le_norm_mul_exp (z*x) 4).trans
    have he : Real.exp ‖z*x‖ ≤ 3 := by
      linarith only [Real.exp_le_exp.mpr (hu.trans hm), Real.exp_one_lt_d9]
    have hb := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 4) he
      (Real.exp_pos _).le (by positivity)
    linarith only [hb,h4,hs,hn]
  · have h1 := one_le_pow₀ hm (n := 4)
    have h2 : x^2 ≤ m^4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (show |x| ≤ m by
        unfold m
        linarith [abs_nonneg x]) 2).trans (pow_le_pow_right₀ hm (by decide))
    apply (norm_sub_le _ _).trans
    have he : Real.cosh (x/2) = slack x + 1 + x^2/8 := by unfold slack; ring
    linarith only [he,largeExp z hr x,polyLarge _ _ hu hm,h1,h2,h4,hs,hn]

end LogGrid
