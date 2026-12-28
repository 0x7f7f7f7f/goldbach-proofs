import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL.Char
open Osc MeasureTheory ProbabilityTheory Complex
open scoped Classical

def coeff (u : ℝ) := 1/5 - u^2/18
lemma coeff_ct : Continuous coeff := by unfold coeff; fun_prop
lemma coeff_int : Integrable coeff gau := (integrable_const _).sub (gau_int2.div_const _)

lemma char_second (t : ℝ) :
    (∫ x, (x : ℂ)^2 * cis (t*x) ∂gau) =
      (2 - 4*(t : ℂ)^2) * (Real.exp (-(t^2)) : ℂ) := by
  have ht : MemLp id (↑(2:ℕ)) gau := memLp_id_gaussianReal' _ (by simp)
  have he := iteratedDeriv_charFun (t := t) (n := 2) ht
  have hD (u : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-(x^2)))
      (Real.exp (-(u^2)) * (-(2*u))) u := by
    simpa using! ((hasDerivAt_id' u).pow 2).neg.exp
  have hf : charFun gau = fun s => (Real.exp (-(s^2)):ℂ) := funext gau_char
  have hg : deriv (charFun gau) = fun s => ((Real.exp (-(s^2)) * (-(2*s)) : ℝ) : ℂ) := by
    rw [hf]
    exact funext fun s => (hD s).ofReal_comp.deriv
  have h2 := ((hD t).mul ((hasDerivAt_id' t).const_mul 2).neg).ofReal_comp
  simp only [Pi.mul_apply,Pi.neg_apply] at h2
  rw [show (2:ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hg,
    h2.deriv, show (1:ℕ)+1 = 2 by rfl, I_sq, neg_one_mul] at he
  simp only [cis, ofReal_mul]
  rw [← neg_inj, ← he]
  push_cast
  ring

lemma kernel_int (a : ℝ) :
    Integrable (fun t => (coeff t : ℂ) * cis (sA * t * a)) gau := by
  refine coeff_int.norm.mono'
    ((continuous_ofReal.comp coeff_ct).mul (cis_cont.comp (by fun_prop))).aestronglyMeasurable ?_
  filter_upwards with t
  simp [cis_norm]

lemma transform (a : ℝ) :
    (∫ t, (coeff t : ℂ) * cis (sA * t * a) ∂gau) = (W a : ℂ) := by
  let u := sA * a
  have hu : u^2 = a^2/2 := by unfold u; rw [mul_pow, sA_sq]; ring
  have hi : Integrable (fun t => cis (u*t)) gau := signal_int (by fun_prop)
  have hj : Integrable (fun t : ℝ => (t : ℂ)^2 * cis (u*t)) gau := by
    refine gau_int2.mono' ((continuous_ofReal.pow 2).mul
      (cis_cont.comp (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards with t
    simp [cis_norm,sq_abs]
  have he (t : ℝ) : (coeff t : ℂ) * cis (sA*t*a) =
      (1/5:ℂ) * cis (u*t) - (1/18:ℂ) * ((t:ℂ)^2 * cis (u*t)) := by
    rw [show sA*t*a = u*t by unfold u;ring]
    unfold coeff
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    gau_exp, char_second, ← ofReal_pow, hu, W]
  push_cast
  ring

end Twist.RL.Char
end
