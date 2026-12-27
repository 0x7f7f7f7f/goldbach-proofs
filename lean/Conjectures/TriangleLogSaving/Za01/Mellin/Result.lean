import Conjectures.TriangleLogSaving.Za01.Basic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ZetaWindow

/- Integrating a unit increment only requires integrability of the derivative. -/
private theorem mellin_increment {F R : ℝ → ℂ}
    (hF : ∀ x, HasDerivAt F (R x) x) (hR : Integrable R) :
    Integrable (fun x => F (1 + x) - F x) ∧
    (∫ x, F (1 + x) - F x) = ∫ x, R x := by
  have hprod : Integrable (Function.uncurry fun t x : ℝ => R (t + x))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    refine (integrable_prod_iff (hR.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add _ _))).mpr ⟨Eventually.of_forall hR.comp_add_left, ?_⟩
    simp only [Function.comp_apply]
    simp_rw [integral_add_left_eq_self (fun x => ‖R x‖)]
    exact integrable_const _
  have heq : (fun x => F (1 + x) - F x) =
      (fun x => ∫ t in Ioc (0 : ℝ) 1, R (t + x)) := by
    funext x
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right, zero_add]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF t) hR.intervalIntegrable).symm
  rw [heq]
  refine ⟨hprod.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hprod]
  simp_rw [integral_add_left_eq_self R]
  simp

/- Taking increments first makes the boundary terms integrable. -/
private theorem mellin_integral_zero {G F R : ℝ → ℂ} {a : ℂ}
    (hG : ∀ x, HasDerivAt G (F x + a * G x) x)
    (hF : ∀ x, HasDerivAt F (R x) x)
    (hg : Integrable G) (hr : Integrable R) : (∫ x, R x) = 0 := by
  obtain ⟨hf, hsum⟩ := mellin_increment hF hr
  have hdiff : ∀ x : ℝ, HasDerivAt (fun t => G (1 + t) - G t)
      ((F (1 + x) - F x) + a * (G (1 + x) - G x)) x := by
    intro x
    convert ((hG (1 + x)).comp_const_add 1 x).sub (hG x) using 1
    ring
  have hi : Integrable (fun x => G (1 + x) - G x) := (hg.comp_add_left 1).sub hg
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hdiff
    (hf.add (hi.const_mul a)) hi
  rw [integral_add hf (hi.const_mul a), hsum, integral_const_mul,
    integral_sub (hg.comp_add_left 1) hg, integral_add_left_eq_self] at hz
  simpa using hz

open HurwitzZeta

private theorem mellin_theta_kernel (x : ℝ) :
    theta x = Real.exp (x / 2) * ((cosKernel 0 (Real.exp (2 * x)) - 1) / 2) := by
  have h := ((hasSum_nat_cosKernel₀ 0 (Real.exp_pos (2 * x))).div_const 2).mul_left
    (Real.exp (x / 2))
  unfold theta
  refine (h.congr_fun fun n => ?_).tsum_eq
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_mul]
  ring

private theorem mellin_theta_change (s : ℂ) (x : ℝ) :
    Real.exp x • (((Real.exp x : ℝ) : ℂ) ^ (s - 1) •
      (((cosKernel 0 (Real.exp x ^ (2 : ℝ)) : ℂ) - 1) / 2)) =
    Complex.exp ((s - 1 / 2) * x) * theta x := by
  rw [Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'), ← Complex.ofReal_log (Real.exp_pos x).le,
    Real.log_exp, ← Real.exp_mul, mul_comm x (2 : ℝ), mellin_theta_kernel]
  push_cast
  rw [show (s - 1 / 2) * (x : ℂ) = x + x * (s - 1) - x / 2 by ring,
    Complex.exp_sub, Complex.exp_add]
  field_simp

private theorem mellin_theta {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun x : ℝ => Complex.exp ((s - 1 / 2) * x) * theta x) ∧
    trans theta s = completedRiemannZeta s / 2 := by
  let K : ℝ → ℂ := fun t => ((cosKernel 0 t : ℂ) - 1) / 2
  have hcos := (hurwitzEvenFEPair 0).symm.hasMellin
    (show 1 / 2 < (s / 2).re by rw [Complex.div_ofNat_re]; linarith)
  have hc : MellinConvergent K (s / 2) := hcos.1.div_const 2
  have hm : mellin K (s / 2) = completedRiemannZeta s := by
    rw [← completedCosZeta_zero, completedCosZeta]
    exact (mellin_div_const _ _ _).trans (congrArg (· / 2) hcos.2)
  have hp : MellinConvergent (fun t => K (t ^ (2 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0), Complex.ofReal_ofNat]
    exact hc
  have he : mellin (fun t => K (t ^ (2 : ℝ))) s = completedRiemannZeta s / 2 := by
    rw [mellin_comp_rpow, Complex.ofReal_ofNat, hm, abs_of_pos two_pos, Complex.real_smul]
    push_cast
    ring
  unfold MellinConvergent at hp
  unfold mellin at he
  rw [← integrable_comp_exp] at hp
  rw [← integral_comp_exp] at he
  simp only [K, mellin_theta_change] at hp he
  exact ⟨hp, he⟩

/- With a = s - 1/2 we integrate the derivative of exp(ax)(theta' - a theta). -/
private theorem mellin_phi_right
    (ht : ∀ x : ℝ, DifferentiableAt ℝ theta x)
    (ht2 : ∀ x : ℝ, HasDerivAt (deriv theta) (phi x + theta x / 4) x)
    {s : ℂ} (hs : 1 < s.re)
    (hi : Integrable (fun x : ℝ => Complex.exp ((s - 1 / 2) * x) * phi x)) :
    trans phi s = xi s := by
  obtain ⟨hg, htheta⟩ := mellin_theta hs
  let a := s - 1 / 2
  let E := fun x : ℝ => Complex.exp (a * x)
  let G := fun x : ℝ => E x * theta x
  let F := fun x : ℝ => E x * (Complex.ofReal (deriv theta x) - a * theta x)
  let R := fun x : ℝ => E x * phi x - (s * (s - 1)) * G x
  have dE (x : ℝ) : HasDerivAt E (E x * a) x := by
    simpa only [E, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id' x).ofReal_comp.const_mul a).cexp
  have dG (x : ℝ) : HasDerivAt G (F x + 2 * a * G x) x := by
    convert (dE x).mul (ht x).hasDerivAt.ofReal_comp using 1
    dsimp only [G, F]
    ring
  have dF (x : ℝ) : HasDerivAt F (R x) x := by
    convert (dE x).mul ((ht2 x).ofReal_comp.sub
      ((ht x).hasDerivAt.ofReal_comp.const_mul a)) using 1
    dsimp only [R, G, a, Pi.sub_apply]
    push_cast
    ring
  have hr : Integrable R := hi.sub (hg.const_mul (s * (s - 1)))
  have hz := mellin_integral_zero dG dF hg hr
  unfold R G E a at hz
  rw [integral_sub hi (hg.const_mul (s * (s - 1))), integral_const_mul] at hz
  change trans phi s - s * (s - 1) * trans theta s = 0 at hz
  have h0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, Complex.one_re] at hs
    exact lt_irrefl _ hs)
  rw [sub_eq_zero.mp hz, htheta, completedRiemannZeta_eq, xi]
  field_simp
  ring

theorem trans_phi
    (ht : ∀ x : ℝ, DifferentiableAt ℝ theta x)
    (ht2 : ∀ x : ℝ, HasDerivAt (deriv theta) (phi x + theta x / 4) x)
    (hd : Differentiable ℂ (trans phi))
    (hi : ∀ s : ℂ, Integrable (fun x : ℝ => Complex.exp ((s - 1 / 2) * x) * phi x)) :
    trans phi = xi := by
  have hx : Differentiable ℂ xi := by
    unfold xi
    exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
      differentiable_completedZeta₀).add_const 1).div_const 2
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hx) (z₀ := (2 : ℂ))
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
  exact mellin_phi_right ht ht2 hs (hi s)

end ZetaWindow
