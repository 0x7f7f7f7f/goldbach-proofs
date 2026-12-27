import Conjectures.TriangleLogSaving.Ze02.Basic

/- The derivative of the inversion equation has a positive norm
   majorant. The derivative of the square-root weight will account
   exactly for the variation lost in inversion. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace GridStability

lemma phase_norm : ‖phase‖ = 1 := by
  have h : phase^2 = -Complex.I := by simp [phase, Complex.sqrt]
  have he := congrArg norm h
  rw [norm_pow, norm_neg, Complex.norm_I] at he
  nlinarith [norm_nonneg phase]

lemma phase_gap : 3/2 ≤ ‖1 + phase‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have hr : phase.re = √(1/2:ℝ) := by
    rw [phase, Complex.sqrt, Complex.cpow_inv_two_re, norm_neg, Complex.norm_I,
      Complex.neg_re, Complex.I_re, neg_zero, add_zero]
  rw [Complex.add_re, Complex.one_re, hr]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num),
    Real.sqrt_nonneg (1/2)]

variable {H : ℝ → ℂ} {C : ℝ}

lemma Arch.reflect_deriv (ha : Arch H C) (x : ℝ) :
    deriv H (-x) = -star (deriv H x) := by
  have h := deriv_comp_neg H x
  rw [show (fun t => H (-t)) = star ∘ H ∘ (starRingEnd ℝ) by
    funext t; simp [ha.refl], deriv_star_conj] at h
  simpa using (congrArg Neg.neg h).symm

lemma Arch.norm_even (ha : Arch H C) (x : ℝ) : ‖deriv H (-x)‖ = ‖deriv H x‖ := by
  rw [ha.reflect_deriv, norm_neg, norm_star]

lemma Arch.inverse (ha : Arch H C) (hd : dual H) {t : ℝ} (ht : 0 < t) :
    (1/t^2) * ‖deriv H (1/t)‖ ≤
      √t * ‖deriv H t‖ + (1/(2*√t))*‖H t‖ := by
  have he : (fun u : ℝ => H (-1/u)) =ᶠ[𝓝 t]
      fun u => phase * (√u:ℂ) * H u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu using hd u hu
  have hneg : -1/t ≠ 0 := by exact div_ne_zero (by simp) ht.ne'
  have hx : HasDerivAt (fun u : ℝ => -1/u) (1/t^2) t := by
    simpa using! (hasDerivAt_const t (-1:ℝ)).div (hasDerivAt_id' t) ht.ne'
  have hl := (ha.smooth _ hneg).hasDerivAt.scomp t hx
  have hr := ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp.const_mul phase).mul
    (ha.smooth _ ht.ne').hasDerivAt
  have hu := hl.unique (hr.congr_of_eventuallyEq he)
  have h := le_trans (congrArg norm hu).le (norm_add_le _ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/t^2),
    neg_div, ha.norm_even] at h
  simp only [norm_mul, phase_norm, one_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (show 0 ≤ 1/(2*√t) by positivity)] at h
  exact h.trans_eq (add_comm _ _)

private lemma weight_sum {t : ℝ} (ht : 0 < t) (C : ℝ) :
    √t * (C * t ^ (-(3:ℝ)/4)) + (1/(2*√t)) * (C * t ^ ((1:ℝ)/4)) =
      (1/t^2) * ((3*C/2) * (1/t) ^ (-(7:ℝ)/4)) := by
  have h₁ : √t * t ^ (-(3:ℝ)/4) = t ^ (-(1:ℝ)/4) := by
    rw [sqrt_eq_rpow, ← rpow_add ht]; congr 1; norm_num
  have h₂ : t ^ ((1:ℝ)/4) / √t = t ^ (-(1:ℝ)/4) := by
    rw [sqrt_eq_rpow, ← rpow_sub ht]; congr 1; norm_num
  have h₃ : (1/t) ^ (-(7:ℝ)/4) / t^2 = t ^ (-(1:ℝ)/4) := by
    rw [one_div, Real.inv_rpow ht.le, ← rpow_neg ht.le, ← rpow_two, ← rpow_sub ht]
    congr 1; norm_num
  linear_combination C*h₁ + C/2*h₂ - (3*C/2)*h₃

theorem Arch.distant (ha : Arch H C) (hd : dual H) {x : ℝ} (hx : 1 ≤ |x|) :
    ‖deriv H x‖ ≤ 3*C/2 * |x| ^ (-(7:ℝ)/4) := by
  have hx₀ : 0 < |x| := by linarith
  have hi : 0 < 1/|x| := by positivity
  have hn : ‖deriv H |x|‖ = ‖deriv H x‖ := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ha.norm_even]
  have h := ha.inverse hd hi
  have hf := ha.first _ hi.ne'
  have hg := ha.small _ hi.ne'
  rw [abs_of_pos hi] at hf hg
  have hb := h.trans (add_le_add (mul_le_mul_of_nonneg_left hf (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hg (by positivity)))
  rw [weight_sum hi, one_div_one_div, hn] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end GridStability
