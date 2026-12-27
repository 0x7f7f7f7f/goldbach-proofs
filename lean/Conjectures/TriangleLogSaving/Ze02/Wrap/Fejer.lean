import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal
namespace GridStability
namespace Wrap

/- Frequencies are integers in the period-two convention. -/
def tone (m : ℤ) (y : ℝ) : ℂ := Complex.exp (-(π:ℂ)*Complex.I*m*y)

lemma tone_cont (m : ℤ) : Continuous (tone m) := by unfold tone; fun_prop

lemma tone_norm (m : ℤ) (y : ℝ) : ‖tone m y‖ = 1 := by
  simp [tone, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma tone_add (m : ℤ) (y z : ℝ) : tone m (y+z) = tone m y * tone m z := by
  simp only [tone, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma tone_period (m k : ℤ) (y : ℝ) : tone m (y+2*k) = tone m y := by
  rw [tone_add]
  have h : tone m (2*k) = 1 := by
    unfold tone
    convert Complex.exp_int_mul_two_pi_mul_I (-m*k) using 2
    push_cast
    ring
  rw [h, mul_one]

private lemma tone_sub (i j : ℕ) (y : ℝ) :
    tone (i-j) y = tone i y * (starRingEnd ℂ) (tone j y) := by
  unfold tone
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Int.cast_sub]
  ring

private lemma tone_integral (m : ℤ) :
    (∫ y in Icc (-1:ℝ) 1, tone m y) = if m = 0 then (2:ℂ) else 0 := by
  by_cases hm : m = 0
  · simp only [hm, tone, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      setIntegral_const, Real.volume_real_Icc]
    norm_num
  · let z := -(π:ℂ)*Complex.I*m
    have hz : z ≠ 0 := by
      unfold z
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    have he : Complex.exp (z * ((1:ℝ):ℂ)) = Complex.exp (z * ((-1:ℝ):ℂ)) := by
      have h : z * ((1:ℝ):ℂ) = z * ((-1:ℝ):ℂ) + ((-m:ℤ):ℂ)*(2*π*Complex.I) := by
        unfold z
        push_cast
        ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    unfold tone
    rw [ite_eq_right hm, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      integral_exp_mul_complex hz, he, sub_self, zero_div]

def kernel (n : ℕ) (y : ℝ) : ℝ := ‖∑ i ∈ Finset.range n, tone i y‖^2

lemma kernel_nonneg (n : ℕ) (y : ℝ) : 0 ≤ kernel n y := sq_nonneg _

lemma kernel_cont (n : ℕ) : Continuous (kernel n) := by
  have h : Continuous (fun y => ∑ i ∈ Finset.range n, tone i y) := by
    apply continuous_finsetSum
    exact fun i _ => tone_cont i
  exact h.norm.pow 2

lemma kernel_int (n : ℕ) : IntegrableOn (kernel n) (Icc (-1:ℝ) 1) :=
  (kernel_cont n).integrableOn_Icc

lemma expansion (n : ℕ) (y : ℝ) :
    (kernel n y : ℂ) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, tone (i-j) y := by
  simp only [kernel, Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul,
    Finset.mul_sum, tone_sub]
  exact Finset.sum_comm

lemma kernel_mass (n : ℕ) : (∫ y in Icc (-1:ℝ) 1, kernel n y) = 2*n := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [expansion]
  have h (i j : ℕ) : IntegrableOn (tone (i-j)) (Icc (-1:ℝ) 1) :=
    (tone_cont _).integrableOn_Icc
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  simp_rw [integral_finsetSum _ (fun j _ => h _ j), tone_integral, sub_eq_zero, Nat.cast_inj]
  simp [Finset.sum_ite_eq, mul_comm]
  rw [Finset.sum_congr (s₂ := Finset.range n) (g := fun _ => (2:ℂ)) rfl
    (fun x hx => ite_eq_left (Finset.mem_range.mp hx))]
  simp

private lemma circle_gap (y : ℝ) (hy : |y| ≤ 1) : 2 * |y| ≤ ‖tone 1 y - 1‖ := by
  have h : tone 1 y = Complex.exp (Complex.I * ((-(π*y):ℝ):ℂ)) := by
    unfold tone
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : |Real.sin (-(π*y)/2)| = |Real.sin (π*|y|/2)| := by
    rcases le_total 0 y with hy' | hy'
    · rw [abs_of_nonneg hy', neg_div, Real.sin_neg, abs_neg]
    · rw [abs_of_nonpos hy', mul_neg]
  rw [hs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp := Real.pi_pos
  have hl := Real.mul_le_sin (by positivity : 0 ≤ π*|y|/2)
    (by nlinarith [mul_le_mul_of_nonneg_left hy hp.le])
  exact le_trans (by field_simp; exact le_rfl) (hl.trans (le_abs_self _))

lemma kernel_far (n : ℕ) {y η : ℝ} (hη : 0 < η) (hy : |y| ≤ 1) (hh : η ≤ |y|) :
    kernel n y ≤ (η⁻¹)^2 := by
  let a := tone 1 y
  have ha : ‖a‖ = 1 := tone_norm 1 y
  have he (i : ℕ) : tone i y = a^i := by
    unfold a tone
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hg := congrArg norm (geom_sum_mul a n)
  rw [norm_mul] at hg
  have hu : ‖a^n - 1‖ ≤ 2 := by
    simpa only [norm_pow, ha, one_pow, norm_one, one_add_one_eq_two] using norm_sub_le (a^n) 1
  simp only [kernel, he]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← one_div, le_div_iff₀ hη]
  have hl : 2*η ≤ ‖a-1‖ := (by linarith : 2*η ≤ 2*|y|).trans (circle_gap y hy)
  nlinarith [mul_le_mul_of_nonneg_left hl (norm_nonneg (∑ i ∈ Finset.range n, a^i))]

end Wrap
end GridStability
