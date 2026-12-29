import Conjectures.TriangleLogSaving.Zn06.Step

noncomputable section
open MeasureTheory ZE
open scoped Real
namespace OneSide

variable {T A a : ℝ} {v : ℝ → ℝ}

lemma Ripple.recover (h : Ripple T a A v) (x : ℝ) :
    (∫ y, lap v (point 0 y) * ix (point 0 y) x) = ang * (v x:ℂ) := by
  have hc := h.box.cont
  simpa only [ix,point,Complex.ofReal_zero,zero_add] using
    (OneSide.recover (g := fun x => (v x : ℂ)) (by fun_prop) h.box.int.ofReal h.int
      (fun y => by simp [lap,point]) x)

lemma Ripple.cap (h : Ripple T a A v) (x : ℝ) : |v x| ≤ A := by
  have hh : |v x| ≤ ‖ang * (v x:ℂ)‖ := by
    rw [norm_mul,Complex.norm_of_nonneg ang_pos.le,Complex.norm_real,Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) ang_ge
  rw [← h.recover x] at hh
  refine hh.trans ((norm_integral_le_of_norm_le h.int.norm (ae_of_all _ fun y => ?_)).trans h.small)
  rw [norm_mul,ix_norm]
  simp

private def summand (v : ℝ → ℝ) (x y t : ℝ) :=
  lap v (point 0 y) * ix (point 0 y) x * atom (point (-1/2) y) t

private lemma term_rep (h : Ripple T a A v) (x t : ℝ) :
    Integrable (fun y => summand v x y t) ∧
    (∫ y, summand v x y t) = ang * (etaTerm v x t:ℂ) := by
  have hh (y : ℝ) : summand v x y t = (Real.exp (-Real.log t/2):ℂ) *
      (lap v (point 0 y) * ix (point 0 y) (x-Real.log t)) := by
    have he : ix (point 0 y) x * atom (point (-1/2) y) t =
        (Real.exp (-Real.log t/2):ℂ) * ix (point 0 y) (x-Real.log t) := by
      rw [atom,ix,ix,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
      unfold point
      push_cast
      ring_nf
    rw [summand,mul_assoc,he,mul_left_comm]
  simp_rw [hh]
  constructor
  · exact (invRow_int h.int (x-Real.log t)).const_mul _
  rw [integral_const_mul,h.recover,etaTerm,Complex.ofReal_mul]
  ring

private lemma jump_rep {f : ℝ → ℝ → ℂ} {g : ℝ → ℝ}
    (h : ∀ t, Integrable (fun y => f y t) ∧ (∫ y, f y t) = ang * (g t:ℂ)) (t : ℝ) :
    Integrable (fun y => jumpD (f y) t) ∧
    (∫ y, jumpD (f y) t) = ang * ((jumpD g t:ℝ):ℂ) := by
  refine ⟨(h _).1.sub (h _).1,?_⟩
  simp only [jumpD,integral_sub (h (t+1)).1 (h t).1,(h _).2,Complex.ofReal_sub,mul_sub]

lemma Ripple.third_diff (h : Ripple T a A v) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |jumpD (jumpD (jumpD (etaTerm v x))) t| ≤ A*T^3 * Real.exp (-(7/2)*Real.log t) := by
  let f := fun y => jumpD (jumpD (jumpD (summand v x y))) t
  let c := Real.exp (-(7/2)*Real.log t)
  have he : (∫ y, f y) = ang * ((jumpD (jumpD (jumpD (etaTerm v x))) t:ℝ):ℂ) :=
    (jump_rep (jump_rep (jump_rep (term_rep h x))) t).2
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) ang_ge)
  rw [← Real.norm_eq_abs,← Complex.norm_real,← Complex.norm_of_nonneg ang_pos.le,
    ← norm_mul,← he]
  apply (norm_integral_le_of_norm_le (h.third.mul_const c) (f := f) (ae_of_all _ fun y => ?_)).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.deriv (Real.exp_pos _).le
  · have hh : f y = lap v (point 0 y)*ix (point 0 y) x *
        jumpD (jumpD (jumpD (atom (point (-1/2) y)))) t := by
      simp only [f,jumpD,summand,mul_sub]
    rw [hh,norm_mul,norm_mul,ix_norm,neg_zero,zero_mul,Real.exp_zero,mul_one,profile,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cube_atom y ht) (norm_nonneg _)

end OneSide
