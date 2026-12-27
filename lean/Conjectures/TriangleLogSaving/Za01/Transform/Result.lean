import Conjectures.TriangleLogSaving.Za01.Basic
import Conjectures.TriangleLogSaving.Za01.Laplace.Result

noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace ZetaWindow

theorem trans_sym {f : ℝ → ℝ} (h : sym f) (s : ℂ) : trans f (1-s) = trans f s := by
  unfold trans
  rw [← integral_neg_eq_self (fun x : ℝ => Complex.exp ((s-1/2)*x) * f x) volume]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [h x, Complex.ofReal_neg, show (1-s-1/2) * (x : ℂ) = (s-1/2) * (-↑x) by ring]

theorem trans_conj (f : ℝ → ℝ) (s : ℂ) : trans f (star s) = star (trans f s) := by
  unfold trans
  rw [Complex.star_def, ← integral_conj]
  simp [← Complex.exp_conj, Complex.conj_ofNat]

private lemma transform_integrable {f : ℝ → ℝ} {a : ℝ} (hc : Continuous f)
    (hf : decay a f) (s : ℂ) :
    Integrable (fun x : ℝ => Complex.exp ((s-1/2)*x) * f x) := by
  simpa only [pow_zero, one_mul] using decay_integrable hc hf s 0

/- Whole-line integration by parts uses integrability of the product and both derivative terms. -/
theorem trans_derivative {f : ℝ → ℝ} {a b : ℝ} (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (hf : decay a f) (hg : decay b (deriv f)) (s : ℂ) :
    trans (deriv f) s = -(s-1/2) * trans f s := by
  let u (x : ℝ) := Complex.exp ((s-1/2)*x)
  have du (x : ℝ) : HasDerivAt u ((s-1/2) * u x) x := by
    rw [mul_comm (s-1/2) (u x)]
    simpa only [u, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id' x).ofReal_comp.const_mul (s-1/2)).cexp
  have hi := transform_integrable hd.continuous hf s
  have hi' : Integrable (fun x : ℝ => (s-1/2) * u x * f x) := by
    simp_rw [mul_assoc]
    exact hi.const_mul (s-1/2)
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := fun x => (s-1/2) * u x)
    (v := fun x => (f x : ℂ)) (v' := fun x => Complex.ofReal (deriv f x))
    (fun x _ => du x) (fun x _ => (hd x).hasDerivAt.ofReal_comp)
    (transform_integrable hc hg s) hi' hi
  simp_rw [mul_assoc, integral_const_mul] at ibp
  rw [neg_mul]
  exact ibp

/- On the critical line, subtract before inversion so the Fourier transform is integrable. -/
theorem trans_injective {f g : ℝ → ℝ} {a b : ℝ} (hc : Continuous f) (hd : Continuous g)
    (hf : decay a f) (hg : decay b g) (h : trans f = trans g) : f = g := by
  let d (x : ℝ) := (f x : ℂ) - g x
  have hcont : Continuous d := by unfold d; fun_prop
  have hint : Integrable d := by
    simpa [d] using (transform_integrable hc hf (1/2)).sub' (transform_integrable hd hg (1/2))
  have hzero : 𝓕 d = 0 := by
    funext t
    let z : ℂ := 1/2 - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
    have hz := sub_eq_zero.mpr (congrFun h z)
    unfold trans at hz
    rw [← integral_sub (transform_integrable hc hf z) (transform_integrable hd hg z)] at hz
    refine Eq.trans ?_ hz
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    have he : ((-2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I = (z-1/2) * x := by
      unfold z
      push_cast
      ring
    dsimp only
    rw [he, smul_eq_mul]
    exact mul_sub _ _ _
  have hfreq : Integrable (𝓕 d) := by rw [hzero]; simp
  have hinv := hcont.fourierInv_fourier_eq hint hfreq
  funext x
  apply Complex.ofReal_injective
  apply sub_eq_zero.mp
  change d x = 0
  rw [← hinv, hzero, Real.fourierInv_eq]
  simp

end ZetaWindow
