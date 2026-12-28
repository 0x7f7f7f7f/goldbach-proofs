import Conjectures.TriangleLogSaving.Rl05.GaussKernel

noncomputable section
namespace Twist.RL.Char
open Osc MeasureTheory ProbabilityTheory
open scoped Classical

lemma scale_pdf {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    (∫ t, f t * Real.exp (-((v^2 - 1)*t^2/4)) ∂gau) =
      v⁻¹ * ∫ y, f (y/v) ∂gau := by
  rw [gau, integral_gaussianReal_eq_integral_smul (by norm_num),
    integral_gaussianReal_eq_integral_smul (by norm_num)]
  let h (y : ℝ) := gaussianPDFReal 0 2 y * f (y/v)
  have hc := Measure.integral_comp_mul_left h v
  rw [abs_of_pos (inv_pos.mpr hv),smul_eq_mul] at hc
  refine Eq.trans ?_ hc
  congr 1
  ext t : 1
  unfold h
  rw [mul_div_cancel_left₀ _ hv.ne',smul_eq_mul]
  unfold gaussianPDFReal
  push_cast
  rw [sub_zero,sub_zero, show -((v*t)^2) / (2*2) =
    -(t^2) / (2*2) + -((v^2-1)*t^2/4) by ring, Real.exp_add]
  ring

lemma shape_formula {m : ℝ} (hm : 0 ≤ m) :
    (∫ t, coeff t * Real.exp (-((sA*t)^2 * m/2)) ∂gau) = shape m 1 := by
  let v := Real.sqrt (1 + m)
  have hv : 0 < v := by unfold v; positivity
  have he (t : ℝ) : (sA*t)^2 * m/2 = (v^2-1)*t^2/4 := by
    rw [mul_pow,sA_sq,show v^2 = 1+m from Real.sq_sqrt (by positivity)]
    ring
  simp_rw [he]
  rw [scale_pdf hv]
  have hf (y : ℝ) : coeff (y/v) = 1/5 - y^2 / v^2 / 18 := by rw [coeff,div_pow]
  simp_rw [hf]
  rw [integral_sub (integrable_const _) ((gau_int2.div_const _).div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_div, gau_square,
    shape, one_pow]
  change v⁻¹ * (1/5 - 2/v^2/18) = (9*(1/v)-5*(1/v)^3)/45
  field_simp
  ring

lemma tilt_mass : (∫ t, Real.exp (t^2/8) ∂gau) = sA⁻¹ := by
  have h := scale_pdf sA_pos (fun _ => 1)
  have he (t : ℝ) : -((sA^2 - 1)*t^2/4) = t^2 / 8 := by rw [sA_sq];ring
  simpa only [he, one_mul, integral_const, probReal_univ, one_smul, mul_one] using h

lemma tilt_int : Integrable (fun t : ℝ => Real.exp (t^2/8)) gau := by
  by_contra h
  have he := tilt_mass
  rw [integral_undef h] at he
  exact (inv_pos.mpr sA_pos).ne he

lemma kernel_price (t : ℝ) :
    |coeff t| * (1+|sA*t|)^4 ≤ 50000 * Real.exp (t^2/8) := by
  have hx : |coeff t| ≤ 1+t^2 := by
    rw [coeff, abs_le]
    constructor <;> nlinarith [sq_nonneg t]
  have h0 : |sA*t| ≤ |t| := by
    rw [abs_mul, abs_of_pos sA_pos]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (by nlinarith [sA_sq,sA_pos] : sA ≤ 1)
  have h1 : (1+|sA*t|)^2 ≤ 2*(1+t^2) := by
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_right h0 1) 2).trans ?_
    nlinarith [sq_abs t,sq_nonneg (|t|-1)]
  have h2 : (1+t^2)^3 ≤ (8*(1+t^2/8))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 := Real.pow_div_factorial_le_exp (1+t^2/8) (by positivity) 3
  rw [Real.exp_add] at h3
  norm_num [Nat.factorial] at h3
  have h4 := mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    (Real.exp_pos (t^2/8)).le
  calc
    _ ≤ (1+t^2) * (2*(1+t^2))^2 := by
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
      exact mul_le_mul hx (pow_le_pow_left₀ (sq_nonneg _) h1 2) (by positivity) (by positivity)
    _ = 4 * (1+t^2)^3 := by ring
    _ ≤ 4 * (8*(1+t^2/8))^3 := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ _ := by rw [mul_pow]; linarith only [h3,h4,Real.exp_pos (t^2/8)]

end Twist.RL.Char
end
