import Conjectures.TriangleLogSaving.Zd04.Modular.Transform

noncomputable section
open ZetaWindow Complex
open scoped Real
namespace HalfLog.Modular

private def term (v : ℂ) (n : ℕ) :=
  Complex.exp (π * I * ((n : ℂ) + 1) ^ 2 * v)

private lemma even_cancel (v : ℂ) (n : ℕ) :
    term (1 + v) (2 * n) + term v (2 * n) = 0 := by
  have ha : (π * I * (((2 * n : ℕ) : ℂ) + 1) ^ 2) =
      π * I + ((2 * n * (n + 1) : ℕ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  unfold term
  rw [mul_add, mul_one, Complex.exp_add, ha, Complex.exp_add (π * I),
    Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one, neg_one_mul, neg_add_cancel]

private lemma odd_double (v : ℂ) (n : ℕ) :
    term (1 + v) (2 * n + 1) + term v (2 * n + 1) = 2 * term (4 * v) n := by
  have ha : π * I * (((2 * n + 1 : ℕ) : ℂ) + 1) ^ 2 =
      ((2 * (n + 1) ^ 2 : ℕ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  have hb : π * I * (((2 * n + 1 : ℕ) : ℂ) + 1) ^ 2 * v =
      π * I * ((n : ℂ) + 1) ^ 2 * (4 * v) := by
    push_cast
    ring
  unfold term
  rw [mul_add, mul_one, Complex.exp_add, hb, ha, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
    two_mul]

lemma four_im_pos {v : ℂ} (hv : 0 < v.im) : 0 < (4 * v).im := by
  simpa only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    using mul_pos (by norm_num : (0 : ℝ) < 4) hv

lemma theta_one_add {v : ℂ} (hv : 0 < v.im) :
    jacobiTheta (1 + v) = 2 * jacobiTheta (4 * v) - jacobiTheta v := by
  let f (n : ℕ) := term (1 + v) n + term v n
  have hv' : 0 < (1 + v).im := by simpa using hv
  have h : HasSum f ((jacobiTheta (1 + v) - 1) / 2 + (jacobiTheta v - 1) / 2) :=
    (hasSum_nat_jacobiTheta hv').add (hasSum_nat_jacobiTheta hv)
  have he : HasSum (fun n : ℕ => f (2 * n)) 0 :=
    hasSum_zero.congr_fun (even_cancel v)
  have ho : HasSum (fun n : ℕ => f (2 * n + 1)) (2 * ((jacobiTheta (4 * v) - 1) / 2)) :=
    ((hasSum_nat_jacobiTheta (four_im_pos hv)).mul_left 2).congr_fun (odd_double v)
  have hh := h.unique (HasSum.even_add_odd (f := f) he ho)
  linear_combination 2 * hh

private lemma factor_four (v : ℂ) : factor (4 * v) = 2 * factor v := by
  have ha : (4 : ℂ).arg + (-I * v).arg ∈ Set.Ioc (-π) π := by
    rw [ofNat_arg, zero_add]
    exact arg_mem_Ioc _
  have hb : (4 : ℂ) ^ (2⁻¹ : ℂ) = 2 := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num]
    exact Complex.sq_cpow_two_inv (by norm_num)
  unfold factor Complex.sqrt
  rw [show -I * (4 * v) = 4 * (-I * v) by ring, Complex.mul_cpow ha, hb]

/- At the cusp 1 the constant terms of the two transformed theta series cancel. -/
lemma theta_inverted {v : ℂ} (hv : 0 < v.im) :
    factor v * jacobiTheta (1 + v) = jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v) := by
  rw [theta_one_add hv, show (-1 / v) / 4 = -1 / (4 * v) by rw [div_div, mul_comm v],
    theta_S (four_im_pos hv), factor_four, theta_S hv]
  ring

end HalfLog.Modular
