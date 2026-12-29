import Mathlib
namespace EP
open Matrix

variable {m d : ℕ}
variable (A P : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)

private theorem mov {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℂ) (v : Fin d → ℂ) (w : Fin m → ℂ) :
    C.mulVec v ⬝ᵥ star w = v ⬝ᵥ star (C.conjTranspose.mulVec w) := by
  rw [star_mulVec,conjTranspose_conjTranspose,dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem identity (ha : A.conjTranspose = A)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let D := (1 - (t:ℂ)⁻¹ * (t : ℂ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ) - C * C.conjTranspose
    let M := A * (1-P) + D * P
    let F := ((t:ℂ)⁻¹-t) • (M⁻¹ * C)
    let B := fun u => C.conjTranspose.mulVec u
    M.det ≠ 0 → ∀ a u, A.mulVec u = 0 →
      (P * F).mulVec a ⬝ᵥ star u + (t : ℂ)^2 / (1 - (t : ℂ)^2) *
        (B ((P * F).mulVec a) ⬝ᵥ star (B u)) = -(t : ℂ) * (a ⬝ᵥ star (B u)) := by
  intro D M F B hm a u hu
  have he : M * F = ((t:ℂ)⁻¹-t) • C := by
    unfold F
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), Matrix.one_mul]
  have hv := congrArg (fun X : Matrix (Fin m) (Fin d) ℂ => X.mulVec a ⬝ᵥ star u) he
  unfold M at hv
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc D, add_mulVec, add_dotProduct,
    ← mulVec_mulVec a A, mov, ha, hu, star_zero, dotProduct_zero, zero_add,
    ← mulVec_mulVec a D, smul_mulVec, smul_dotProduct, mov C] at hv
  unfold D at hv
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct,
    ← mulVec_mulVec _ C, mov C] at hv
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht1 : (1:ℂ) - (t:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1:ℝ)-t^2 ≠ 0 by nlinarith)
  unfold B
  simp only [smul_eq_mul] at hv
  field_simp at hv ⊢
  linear_combination -hv

end EP
