import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Reg

private theorem norm_star_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

private theorem dot_sq {I : Type} [Fintype I] (x : I → ℂ) :
    dotProduct (star x) x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, norm_star_sq, Complex.ofReal_sum]

theorem contract {C I:Type} [Fintype I] [DecidableEq I]
    (L : (C → ℂ) → Matrix I I ℂ)
    (hone : L 1 = 1)
    (hop : ∀ f g, L (f+g) = L f + L g ∧ L (f*g) = L f * L g)
    (hsm : ∀ z : ℂ, ∀ f, L (z • f) = z • L f)
    (hst : ∀ f, L (star f) = (L f).conjTranspose)
    (f : C → ℂ) (c : ℝ) (h : ∀ j, ‖f j‖ ≤ c) (x:I → ℂ) :
    (∑ j, ‖((L f).mulVec x) j‖^2) ≤ c^2 * ∑ j, ‖x j‖^2 := by
  let g : C → ℂ := fun j => Real.sqrt (c^2 - ‖f j‖^2)
  have hg : star f * f + star g * g = ((c^2 : ℝ) : ℂ) • (1 : C → ℂ) := by
    funext j
    have hp := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.star_apply, norm_star_sq, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, g, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hp, ← Complex.ofReal_add, add_sub_cancel]
  have hm := congrArg L hg
  rw [(hop _ _).1, (hop _ _).2, (hop (star g) g).2, hst, hst, hsm, hone] at hm
  have hd := congrArg (fun M : Matrix I I ℂ => dotProduct (star x) (M.mulVec x)) hm
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec (star x), ← Matrix.star_mulVec,
    ← Matrix.star_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, dot_sq, dot_sq, dot_sq, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hd
  rw [← Complex.ofReal_injective hd]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end Reg
