import Conjectures.TriangleLogSaving.Zd04.Basic

/- Rational parametrization of the upper unit semicircle, traversed left to right. -/
noncomputable section
open Set MeasureTheory
namespace HalfLog

theorem den_ne (t : ℝ) : (1 : ℂ) + Complex.I*t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'

theorem arc_cont : Continuous arc := by
  unfold arc
  exact (Complex.continuous_ofReal.add continuous_const).div
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)) den_ne

theorem speed_cont : Continuous speed := by
  unfold speed
  have h : Continuous (fun t : ℝ => (1:ℂ) + Complex.I*t) := by fun_prop
  have h2 : Continuous (fun t : ℝ => ((1:ℂ) + Complex.I*t)^2) := h.pow 2
  exact (continuous_const (y := (2:ℂ))).div h2 (fun t => pow_ne_zero 2 (den_ne t))

theorem arc_deriv (t : ℝ) : HasDerivAt arc (speed t) t := by
  have h := (hasDerivAt_id' t).ofReal_comp
  have hd := (h.add_const Complex.I).fun_div ((h.const_mul Complex.I).const_add 1) (den_ne t)
  have he : (1 : ℂ) + Complex.I*t - (t+Complex.I)*Complex.I = 2 := by
    linear_combination -Complex.I_sq
  simpa only [Complex.ofReal_one, mul_one, one_mul, he, speed] using! hd

theorem arc_re (t : ℝ) : (arc t).re = 2*t/(1+t^2) := by
  simp [arc, Complex.div_re, Complex.normSq_apply]
  ring

theorem arc_im (t : ℝ) : (arc t).im = (1-t^2)/(1+t^2) := by
  simp [arc, Complex.div_im, Complex.normSq_apply]
  ring

theorem arc_norm (t : ℝ) : ‖arc t‖ = 1 := by
  have h : ‖arc t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, arc_re, arc_im]
    field_simp
    ring
  nlinarith [norm_nonneg (arc t)]

theorem speed_bound (t : ℝ) : ‖speed t‖ ≤ 2 := by
  rw [speed, norm_div, norm_pow, Complex.norm_two, Complex.sq_norm, Complex.normSq_apply]
  simp
  exact div_le_self (by norm_num) (by nlinarith)

theorem arc_pos {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < (arc t).im := by
  rw [arc_im]
  exact div_pos (by nlinarith [ht.1, ht.2]) (by positivity)

theorem arc_cone {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    |(arc t).re-1| ≤ (arc t).im ∨ |(arc t).re+1| ≤ (arc t).im := by
  rw [arc_re, arc_im]
  have hp : 0 < 1+t^2 := by positivity
  rcases le_total 0 t with h | h
  · left
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [ht.2]
  · right
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [ht.1]

theorem cusp_flat {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hc : cusp g) : flat g := by
  refine ⟨hd, fun m => ?_⟩
  obtain ⟨C, hp, h⟩ := hc m
  refine ⟨C, hp, fun t ht => h _ (arc_pos ht) ?_ (arc_cone ht)⟩
  exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (arc_norm _))

theorem arc_ne (t : ℝ) : arc t ≠ 0 := norm_pos_iff.mp (by rw [arc_norm]; norm_num)

theorem arc_neg (t : ℝ) : arc (-t) = -1 / arc t := by
  rw [eq_div_iff (arc_ne _)]
  unfold arc
  have h := den_ne (-t)
  have h' := den_ne t
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h h')]
  push_cast
  linear_combination (1 - (t:ℂ)^2) * Complex.I_sq

theorem speed_neg (t : ℝ) : speed (-t) * (-Complex.I * arc t)^2 = speed t := by
  have h := den_ne (-t)
  have h' := den_ne t
  have hrew : -Complex.I * arc t = (1 + Complex.I * (-t:ℝ)) / (1 + Complex.I * t) := by
    rw [arc, ← mul_div_assoc]
    congr 1
    push_cast
    linear_combination -Complex.I_sq
  rw [hrew, speed, speed]
  field_simp

end HalfLog
