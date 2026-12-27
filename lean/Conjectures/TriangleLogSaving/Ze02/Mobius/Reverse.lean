import Conjectures.TriangleLogSaving.Ze02.Mobius.Inverse
import Conjectures.TriangleLogSaving.Ze02.Mobius.Line

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

/- An exponential bound on the positive half-line is enough by symmetry. -/
theorem midpoint_bound {w r C E : ℝ} (hE : 0 < E)
    (hw : |w| ≤ C * Real.exp (-r)) (he : Real.exp (r/2) * |w| ≤ E) :
    |w| ≤ (Real.sqrt E * Real.sqrt C) * Real.exp (-(3/4*r)) := by
  have he' : |w| ≤ E * Real.exp (-(r/2)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact he
  have h := Real.sqrt_le_sqrt (mul_le_mul he' hw (abs_nonneg _) (by positivity))
  rw [← sq, Real.sqrt_sq (abs_nonneg _),
    show E * Real.exp (-(r/2)) * (C * Real.exp (-r)) =
        E * (C * Real.exp (-(r/2) + -r)) by rw [Real.exp_add]; ring,
    Real.sqrt_mul hE.le, Real.sqrt_mul (show 0 ≤ C from
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hw) (Real.exp_pos _)),
    ← Real.exp_half, ← mul_assoc, show (-(r/2) + -r)/2 = -(3/4*r) by ring] at h
  exact h

theorem pointwise_recovery {f : ℝ → ℝ} (hb : bounded f) {C E : ℝ}
    (hw : envelope (W f) C) (hE : 0 < E)
    (he : ∀ r : ℝ, 0 ≤ r → Real.exp (r/2) * |W f r| ≤ E)
    (r : ℝ) (hr : 0 ≤ r) :
    |f r| ≤ cost (5/4) * ((Real.sqrt E * Real.sqrt C) * Real.exp (-(3/4*r))) := by
  rw [inversion hb r]
  apply abs_sum_bound (by norm_num : (1:ℝ) < 5/4)
  intro d
  have hm := midpoint_bound (w := W f (r + Real.log d)) (C := C) hE
    (by simpa using hw.2 0 (by decide) (r + Real.log d))
    (he _ (add_nonneg hr (Real.log_natCast_nonneg _)))
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (damp_nonneg _ _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hm (damp_nonneg _ _)).trans_eq ?_
  have hd := damp_shift (by norm_num : (0:ℝ) < 3/4) r d
  rw [show (3:ℝ)/4 + 1/2 = 5/4 by norm_num] at hd
  rw [mul_left_comm, hd, mul_left_comm (Real.sqrt E * Real.sqrt C)]

theorem integral_recovery {f : ℝ → ℝ} (hf : ker f) (hb : bounded f) {C E : ℝ}
    (hw : envelope (W f) C) (hE : 0 < E)
    (he : ∀ r : ℝ, 0 ≤ r → Real.exp (r/2) * |W f r| ≤ E) :
    (∫ x : ℝ, |f x|) ≤ (8/3 * cost (5/4) * Real.sqrt C) * Real.sqrt E := by
  let A := cost (5/4) * (Real.sqrt E * Real.sqrt C)
  have ha : (-3/4:ℝ) < 0 := by norm_num
  have h (x : ℝ) : |f x| ≤ A * Real.exp ((-3/4) * |x|) := by
    have hx := pointwise_recovery hb hw hE he |x| (abs_nonneg _)
    have hsym : f |x| = f x := by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0]
      rw [abs_of_nonpos h0, hf.1]
    rw [hsym, ← mul_assoc, ← neg_mul, ← neg_div] at hx
    exact hx
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (f x))
    ((exp_integrable ha).const_mul A) (ae_of_all _ h)).trans_eq ?_
  rw [integral_const_mul, exp_mass ha]
  unfold A
  ring

end GridStability.Mobius

