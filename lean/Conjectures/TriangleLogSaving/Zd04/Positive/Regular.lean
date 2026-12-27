import Conjectures.TriangleLogSaving.Zd04.Basic
import Conjectures.TriangleLogSaving.Za01.Basis.Result

/- The real derivatives fall on the smooth factor of the convolution. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
namespace HalfLog.Positive

def expTail (t : ℝ) : ℝ := Real.exp (-|t|)

def smoothTail (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t : ℝ, expTail t * g (x-t)

lemma tail_pos (t : ℝ) : 0 < expTail t := Real.exp_pos _

lemma tail_cont : Continuous expTail := by unfold expTail; fun_prop

private lemma tail_mass : (∫ t : ℝ, expTail t) = 2 := by
  unfold expTail
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

lemma tail_int : Integrable expTail := by
  apply Integrable.of_integral_ne_zero
  rw [tail_mass]
  norm_num

private lemma phi_bounded (j : ℕ) : ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j phi x| ≤ C := by
  obtain ⟨C, _, h⟩ := decay_super (phi_decay j) 0
  exact ⟨C, fun x => by simpa using h x⟩

private lemma deriv_integrand_bound {j : ℕ} {C : ℝ}
    (h : ∀ y, |iteratedDeriv j phi y| ≤ C) (x t : ℝ) :
    ‖expTail t * iteratedDeriv j phi (x-t)‖ ≤ expTail t * C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tail_pos t)]
  exact mul_le_mul_of_nonneg_left (h _) (tail_pos t).le

private lemma deriv_integrand_int (j : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ => expTail t * iteratedDeriv j phi (x-t)) := by
  have hc := ContDiff.continuous_iteratedDeriv' j (phi_smooth j)
  obtain ⟨C, h⟩ := phi_bounded j
  refine (tail_int.mul_const C).mono' ?_ (ae_of_all _ (deriv_integrand_bound h x))
  exact (tail_cont.mul (hc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable

private lemma smoothTail_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (smoothTail (iteratedDeriv j phi))
      (smoothTail (iteratedDeriv (j+1) phi) x) x := by
  let F (n : ℕ) (y t : ℝ) := expTail t * iteratedDeriv n phi (y-t)
  obtain ⟨C, h⟩ := phi_bounded (j+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F j) (F' := F (j+1)) (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun y => (deriv_integrand_int j y).aestronglyMeasurable)
    (deriv_integrand_int j x) (deriv_integrand_int (j+1) x).aestronglyMeasurable
    (ae_of_all _ fun t y _ => deriv_integrand_bound h y t) (tail_int.mul_const C) ?_).2
  refine ae_of_all _ fun t y _ => ?_
  have hd := ContDiff.differentiable_iteratedDeriv' j (phi_smooth (j+1))
  have he := (hd (y-t)).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const t)
  simpa only [F, iteratedDeriv_succ, Function.comp_def, mul_one] using he.const_mul (expTail t)

private lemma smoothTail_iterated (j : ℕ) :
    iteratedDeriv j (smoothTail phi) = smoothTail (iteratedDeriv j phi) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (smoothTail_deriv j x).deriv

/- Keep one translated exponential in the majorant for integration in t. -/
lemma tail_localized {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ y, |g y| ≤ C * Real.exp (-2 * |y|)) (x t : ℝ) :
    |expTail t * g (x-t)| ≤ C * expTail x * expTail (x-t) := by
  rw [abs_mul, abs_of_pos (tail_pos t)]
  refine (mul_le_mul_of_nonneg_left (h (x-t)) (tail_pos t).le).trans ?_
  unfold expTail
  rw [mul_left_comm, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have htri := abs_sub_le x t 0
  simp only [sub_zero] at htri
  linarith

theorem smoothTail_reg : reg (smoothTail phi) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j (smoothTail phi)) := by
    rw [smoothTail_iterated]
    exact fun x => (smoothTail_deriv j x).differentiableAt
  constructor
  · intro l
    exact contDiff_nat_iff_iteratedDeriv.mpr
      ⟨fun j _ => (hd j).continuous, fun j _ => hd j⟩
  intro j
  obtain ⟨C,hC,h⟩ := decay_super (phi_decay j) 2
  refine ⟨2*C, by positivity, fun x => ?_⟩
  rw [smoothTail_iterated, smoothTail, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t : ℝ, C * expTail x * expTail (x-t) := by
      refine norm_integral_le_of_norm_le ((tail_int.comp_sub_left x).const_mul _) ?_
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]
        exact tail_localized hC h x t
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self, tail_mass]
      unfold expTail
      ring

theorem smoothTail_sym : sym (smoothTail phi) := by
  intro x
  unfold smoothTail
  rw [← integral_neg_eq_self (fun t : ℝ => expTail t * phi (-x-t)) volume]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only [expTail]
  rw [abs_neg, show -x - -t = -(x-t) by ring, phi_sym]

private lemma shifted_phi_int (x : ℝ) :
    Integrable (fun y : ℝ => expTail (x-y) * phi y) := by
  have hi := deriv_integrand_int 0 x
  rw [iteratedDeriv_zero] at hi
  simpa only [sub_sub_self] using hi.comp_sub_left x

theorem smoothTail_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-|x|) ≤ smoothTail phi x := by
  have hp (y : ℝ) : 0 < phi y := (Real.exp_pos _).trans_le (phi_lower y)
  have hi : Integrable (fun y : ℝ => expTail y * phi y) := by
    simpa only [expTail, zero_sub, abs_neg] using shifted_phi_int 0
  refine ⟨∫ y : ℝ, expTail y * phi y, ?_, fun x => ?_⟩
  · exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (tail_cont.mul phi_cont) hi (fun y => (mul_pos (tail_pos y) (hp y)).le)
      (mul_pos (tail_pos 0) (hp 0)).ne'
  have he : smoothTail phi x = ∫ y : ℝ, expTail (x-y) * phi y := by
    unfold smoothTail
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_self]
  rw [he, ← integral_mul_const]
  refine integral_mono (hi.mul_const _) (shifted_phi_int x) fun y => ?_
  have hxy : expTail y * Real.exp (-|x|) ≤ expTail (x-y) := by
    unfold expTail
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htri := abs_sub_le x 0 y
    simp only [sub_zero, zero_sub, abs_neg] at htri
    linarith
  dsimp only
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hxy (hp y).le

end HalfLog.Positive
