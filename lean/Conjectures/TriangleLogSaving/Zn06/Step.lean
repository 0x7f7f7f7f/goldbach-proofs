import Conjectures.TriangleLogSaving.Zn06.Ripple

/- Three finite differences of t^(-1/2+iy) will make the alternating
   Dirichlet translates decay at infinity with an exponent larger than two. -/
noncomputable section
open MeasureTheory ZE Set
open scoped Real
namespace OneSide

def jumpD {E : Type*} [Sub E] (f : ℝ → E) (t : ℝ) := f (t+1)-f t
def atom (s : ℂ) (t : ℝ) := Complex.exp (s * Real.log t)
def etaTerm (v : ℝ → ℝ) (x t : ℝ) := Real.exp (-Real.log t/2) * v (x-Real.log t)

private lemma step_bound {t C : ℝ} {f g : ℝ → ℂ}
    (hd : ∀ r ≥ t, HasDerivAt f (g r) r) (hb : ∀ r ≥ t, ‖g r‖ ≤ C) :
    ‖jumpD f t‖ ≤ C := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a := t) (b := t+1)
    (f := f) (f' := g) (fun x hx => (hd x hx.1).hasDerivWithinAt)
    (fun x hx => hb x hx.1) (t+1) (by constructor <;> linarith)
  simpa [jumpD] using hh

private lemma step_der {t : ℝ} {f g : ℝ → ℂ} (hd : ∀ r ≥ t, HasDerivAt f (g r) r)
    (r : ℝ) (hr : t ≤ r) : HasDerivAt (jumpD f) (jumpD g r) r := by
  have hh := (hd (r+1) (by linarith)).scomp r ((hasDerivAt_id' r).add_const 1)
  simpa [jumpD,Function.comp_def] using! hh.sub (hd r hr)

lemma atom_der (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (atom s) (s * atom (s-1) t) t := by
  refine (((Real.hasDerivAt_log ht.ne').ofReal_comp.const_mul s).cexp).congr_deriv ?_
  rw [atom,sub_mul,one_mul,Complex.exp_sub,← Complex.ofReal_exp,Real.exp_log ht,Complex.ofReal_inv]
  ring

private lemma cube_est {s : ℂ} {t : ℝ} (ht : 0 < t) {C : ℝ}
    (hb : ∀ r ≥ t, ‖s*((s-1)*((s-1-1)*atom (s-1-1-1) r))‖ ≤ C) :
    ‖jumpD (jumpD (jumpD (atom s))) t‖ ≤ C := by
  let f (r : ℝ) := s*atom (s-1) r
  let g (r : ℝ) := s*((s-1)*atom (s-1-1) r)
  let k (r : ℝ) := s*((s-1)*((s-1-1)*atom (s-1-1-1) r))
  have ha (r : ℝ) (hr : t ≤ r) : HasDerivAt (atom s) (f r) r := atom_der s (ht.trans_le hr)
  have hf (r : ℝ) (hr : t ≤ r) : HasDerivAt f (g r) r :=
    (atom_der (s-1) (ht.trans_le hr)).const_mul _
  have hg (r : ℝ) (hr : t ≤ r) : HasDerivAt g (k r) r :=
    ((atom_der (s-1-1) (ht.trans_le hr)).const_mul _).const_mul _
  apply step_bound (step_der (step_der ha))
  intro r hr
  apply step_bound (t := r) (fun x hx => step_der hf x (hr.trans hx))
  intro x hx
  apply step_bound (t := x) (fun y hy => hg y ((hr.trans hx).trans hy))
  exact fun y hy => hb _ ((hr.trans hx).trans hy)

lemma cube_atom (y : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖jumpD (jumpD (jumpD (atom (point (-1/2) y)))) t‖ ≤
      (4+|y|)^3 * Real.exp (-(7/2)*Real.log t) := by
  let s := point (-1/2) y
  apply cube_est ht
  intro r hr
  have hh : ‖s‖ ≤ 1+|y| := by
    have hx := cnorm s
    rw [show s.re = -1/2 from point_re _ _,show s.im = y from point_im _ _] at hx
    norm_num at hx
    linarith
  have h₁ : ‖s-1‖ ≤ 2+|y| := by linarith [norm_sub_le s 1,norm_one (α := ℂ)]
  have h₂ : ‖s-1-1‖ ≤ 4+|y| := by linarith [norm_sub_le (s-1) 1,norm_one (α := ℂ)]
  have he : (s-1-1-1).re = -(7/2) := by norm_num [s,point]
  change ‖s*((s-1)*((s-1-1)*atom (s-1-1-1) r))‖ ≤ _
  rw [norm_mul,norm_mul,norm_mul,atom,Complex.norm_exp,Complex.mul_re,he,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← mul_assoc,← mul_assoc,
    pow_succ,pow_two]
  have h₃ : ‖s‖ ≤ 4+|y| := by linarith
  have h₄ : ‖s-1‖ ≤ 4+|y| := by linarith
  have h₅ : -(7/2)*Real.log r ≤ -(7/2)*Real.log t := by linarith [Real.log_le_log ht hr]
  gcongr

end OneSide
