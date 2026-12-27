import Conjectures.TriangleLogSaving.Zd04.Basic

noncomputable section
open ZetaWindow Complex
open scoped UpperHalfPlane Real
namespace HalfLog
namespace Modular

def factor (z : ℂ) : ℂ := Complex.sqrt (-I * z)

lemma nz {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  intro h
  rw [h, zero_im] at hz
  exact lt_irrefl _ hz

lemma factor_sq (z : ℂ) : factor z ^ 2 = -I * z := by
  simp [factor, Complex.sqrt]

lemma factor_ne {z : ℂ} (hz : 0 < z.im) : factor z ≠ 0 := by
  have h : factor z ^ 2 ≠ 0 := by
    rw [factor_sq]
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (nz hz)
  exact fun he => h (by rw [he]; norm_num)

lemma theta_S {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-1 / z) = factor z * jacobiTheta z := by
  have h := jacobiTheta_S_smul (⟨z, hz⟩ : ℍ)
  rw [UpperHalfPlane.modular_S_smul] at h
  change jacobiTheta ((-z)⁻¹) = (-I * z) ^ (1 / 2 : ℂ) * jacobiTheta z at h
  simpa only [neg_div, one_div, inv_neg, factor, Complex.sqrt] using h

/- The argument of -Iz lies between -π/2 and π/2. -/
lemma eta_S {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) = factor z * ModularForm.eta z := by
  have ha : I.arg + (-I * z).arg ∈ Set.Ioc (-π) π := by
    have hr : 0 ≤ (-I * z).re := by simpa [neg_mul, I_mul_re] using hz.le
    have hb := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hr)
    rw [arg_I]
    constructor <;> linarith [Real.pi_pos]
  have hroot : Complex.sqrt z = Complex.sqrt I * factor z := by
    have h := Complex.mul_cpow ha (2⁻¹ : ℂ)
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at h
    exact h
  have hI : Complex.sqrt I ≠ 0 := by simp [Complex.sqrt, I_ne_zero]
  have h := ModularForm.eta_comp_eq_csqrt_I_inv (x := z) hz
  change ModularForm.eta (-1 / z) =
    (Complex.sqrt I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) at h
  rw [h, hroot, mul_assoc (Complex.sqrt I), inv_mul_cancel_left₀ hI]

private def phase : ℂ := Complex.exp (2 * π * I / 24)

private lemma eta_one_add (z : ℂ) :
    ModularForm.eta (1 + z) = phase * ModularForm.eta z := by
  have hq (n : ℕ) : ModularForm.eta_q n (1 + z) = ModularForm.eta_q n z := by
    rw [ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_pow, mul_add, mul_one,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have h : Function.Periodic.qParam 24 (1 + z) = phase * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, phase, mul_add, mul_one, add_div,
      Complex.exp_add]
  simp only [ModularForm.eta, h, hq, mul_assoc]

lemma norm_eta_one_add (z : ℂ) : ‖ModularForm.eta (1 + z)‖ = ‖ModularForm.eta z‖ := by
  have h : ‖phase‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.div_ofNat_re, Complex.mul_I_re]
  rw [eta_one_add, norm_mul, h, one_mul]

lemma eta_two_add_pow (z : ℂ) : ModularForm.eta (2 + z) ^ 12 = ModularForm.eta z ^ 12 := by
  have h : (phase * phase) ^ 12 = 1 := by
    rw [← sq, ← pow_mul, phase, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    norm_num
    ring
  rw [show 2 + z = 1 + (1 + z) by ring, eta_one_add, eta_one_add, ← mul_assoc,
    mul_pow, h, one_mul]

end Modular
end HalfLog
