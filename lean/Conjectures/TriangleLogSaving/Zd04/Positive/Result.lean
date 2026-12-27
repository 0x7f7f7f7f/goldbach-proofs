import Conjectures.TriangleLogSaving.Zd04.Positive.Regular
import Conjectures.TriangleLogSaving.Za01.Zeros.Result

noncomputable section
open MeasureTheory ZetaWindow
namespace HalfLog
namespace Positive

private lemma phi_vanish : vanish phi := by
  apply (vanish_iff (trans_diff phi_cont phi_env) (trans_deriv phi_cont phi_env)).mpr
  exact ⟨fun _ => 1, differentiable_const _, fun s => by simp [phi_transform]⟩

private def mixed (s : ℂ) (j : ℕ) (x t : ℝ) : ℂ :=
  (x : ℂ)^j * Complex.exp ((s-1/2)*x) * ((expTail t * phi (x-t) : ℝ) : ℂ)

/- The strip costs half the available exponent. Spend another quarter on the polynomial. -/
private lemma strip_bound {s : ℂ} (hs : zero s) (j : ℕ) (x : ℝ) :
    ‖(x : ℂ)^j * Complex.exp ((s-1/2)*x)‖ ≤
      4^j * (j.factorial : ℝ) * Real.exp (3*|x|/4) := by
  have hr : ((s-1/2) * (x : ℂ)).re ≤ |x|/2 := by
    have ha : |s.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (s-1/2).re = s.re-1/2 by norm_num]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hp := Real.pow_div_factorial_le_exp (x := |x|/4) (by positivity) j
  rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ (by positivity)] at hp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine (mul_le_mul hp (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [show 3*|x|/4 = |x|/4 + |x|/2 by ring, Real.exp_add]
  exact le_of_eq (by ring)

private lemma split_tail (x t : ℝ) :
    Real.exp (3*|x|/4) * expTail x * expTail (x-t) ≤
      Real.exp (-|x|/8) * Real.exp (-|t|/8) := by
  unfold expTail
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri := abs_sub_le t x 0
  simp only [sub_zero, abs_sub_comm t x] at htri
  linarith [abs_nonneg (x-t)]

private lemma mixed_integrable {s : ℂ} (hs : zero s) (j : ℕ) :
    Integrable (Function.uncurry (mixed s j)) (volume.prod volume) := by
  obtain ⟨C, hC, h⟩ := decay_super phi_env 2
  have h8 : Integrable (fun x : ℝ => Real.exp (-|x|/8)) := by
    simpa only [expTail, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8), neg_div] using
      tail_int.comp_div (R := 8) (by norm_num)
  have hc : Continuous (Function.uncurry (mixed s j)) := by
    have ht := tail_cont
    have hp := phi_cont
    unfold Function.uncurry mixed
    fun_prop
  let A := 4^j * (j.factorial : ℝ)
  refine ((h8.mul_prod h8).const_mul (A*C)).mono' hc.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  rintro ⟨x,t⟩
  dsimp only [Function.uncurry, mixed]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ A * Real.exp (3*|x|/4) * (C * expTail x * expTail (x-t)) :=
      mul_le_mul (strip_bound hs j x) (tail_localized hC h x t) (abs_nonneg _) (by positivity)
    _ = A*C * (Real.exp (3*|x|/4) * expTail x * expTail (x-t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (split_tail x t) (by unfold A; positivity)

/- Translating a moment of order j only involves moments of orders at most j. -/
private lemma translated_zero {s : ℂ} (hs : zero s) {j : ℕ}
    (hj : j < analyticOrderNatAt riemannZeta s) (t : ℝ) :
    (∫ x : ℝ, mixed s j x t) = 0 := by
  let coeff (k : ℕ) : ℂ :=
    (t : ℂ)^(j-k) * (j.choose k : ℂ) * Complex.exp ((s-1/2)*t) * expTail t
  let term (k : ℕ) (y : ℝ) : ℂ :=
    coeff k * ((y : ℂ)^k * Complex.exp ((s-1/2)*y) * phi y)
  have hi (k : ℕ) : Integrable (term k) :=
    (decay_integrable phi_cont phi_env s k).const_mul (coeff k)
  have he (y : ℝ) :
      mixed s j (y+t) t = ∑ k ∈ Finset.range (j+1), term k y := by
    unfold mixed
    rw [add_sub_cancel_right, Complex.ofReal_add, mul_add (s-1/2), Complex.exp_add,
      Complex.ofReal_mul, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold term coeff
    ring
  rw [← integral_add_right_eq_self _ t]
  simp_rw [he]
  rw [integral_finsetSum _ (f := term) (fun k _ => hi k)]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  unfold term
  rw [integral_const_mul]
  change coeff k * J phi s k = 0
  rw [(phi_vanish s hs).2 k (lt_of_le_of_lt hkj hj), mul_zero]

theorem smoothTail_vanish : vanish (smoothTail phi) := by
  intro s hs
  refine ⟨(phi_vanish s hs).1, fun j hj => ?_⟩
  calc
    J (smoothTail phi) s j = ∫ x : ℝ, ∫ t : ℝ, mixed s j x t := by
      unfold J smoothTail mixed
      simp_rw [integral_const_mul, integral_complex_ofReal]
    _ = ∫ t : ℝ, ∫ x : ℝ, mixed s j x t := integral_integral_swap (mixed_integrable hs j)
    _ = 0 := by simp [translated_zero hs hj]

end Positive

open HalfLog.Positive

theorem positive_kernel :
    ∃ f : ℝ → ℝ, ker f ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-|x|) ≤ f x :=
  ⟨smoothTail phi, ⟨smoothTail_sym, smoothTail_reg, smoothTail_vanish⟩, smoothTail_lower⟩

end HalfLog
