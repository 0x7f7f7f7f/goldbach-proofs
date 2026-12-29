import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleCoord

/-! Transporting the matrix action by the diagonal coordinate change
preserves determinant and rank in every characteristic. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

def S : M k n := Matrix.diagonal (fun i => (R.coeff i)⁻¹)
def T : M k n := Matrix.diagonal R.coeff

lemma ST : R.S * R.T = 1 := by
  rw [S, T, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ (R.coeff_ne i))

lemma TS : R.T * R.S = 1 := by
  rw [S, T, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (R.coeff_ne i))

def C : M k n ≃+* M k n where
  toFun A := R.S * A * R.T
  invFun A := R.T * A * R.S
  left_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc R.T, ← Matrix.mul_assoc R.T, R.TS, Matrix.one_mul,
      Matrix.mul_assoc, R.TS, Matrix.mul_one]
  right_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc R.S, ← Matrix.mul_assoc R.S, R.ST, Matrix.one_mul,
      Matrix.mul_assoc, R.ST, Matrix.mul_one]
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    rw [← Matrix.mul_assoc R.S A B, ← Matrix.mul_assoc _ _ R.T,
      ← Matrix.mul_assoc _ R.S B, Matrix.mul_assoc _ R.T R.S, R.TS, Matrix.mul_one]

lemma C_apply (A : M k n) : R.C A = R.S * A * R.T := rfl

lemma C_entry (A : M k n) (i j : I n) :
    R.C A i j = (R.coeff i)⁻¹ * A i j * R.coeff j := by
  rw [C_apply, S, T, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma C_zero (A : M k n) (i j : I n) : R.C A i j = 0 ↔ A i j = 0 := by
  rw [C_entry, mul_eq_zero, or_iff_left (R.coeff_ne j), mul_eq_zero,
    or_iff_right (inv_ne_zero (R.coeff_ne i))]

lemma C_same (A : M k n) (i j : I n) (h : R.coeff i = R.coeff j) :
    R.C A i j = A i j := by
  rw [C_entry, h, mul_comm _ (R.coeff j), mul_inv_cancel_left₀ (R.coeff_ne j)]

lemma C_det (A : M k n) : (R.C A).det = A.det := by
  rw [C_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, R.ST,
    Matrix.det_one, one_mul]

lemma C_rank (A : M k n) : (R.C A).rank = A.rank := by
  apply le_antisymm
  · rw [C_apply]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : R.T * R.C A * R.S = A := R.C.symm_apply_apply A
    have hle := (Matrix.rank_mul_le_left (R.T * R.C A) R.S).trans
      (Matrix.rank_mul_le_right R.T (R.C A))
    rwa [h] at hle

lemma C_act (A : M k n) (x : Inert.P k n) :
    (R.C A).mulVec (R.Φ x) = R.Φ (A.mulVec x) := by
  have hx (y : Inert.P k n) : R.Φ y = R.S.mulVec y :=
    funext fun i => (Matrix.mulVec_diagonal (fun j => (R.coeff j)⁻¹) y i).symm
  rw [C_apply, hx, hx, Matrix.mulVec_mulVec, Matrix.mul_assoc _ R.T, R.TS,
    Matrix.mul_one, Matrix.mulVec_mulVec]

def g₁ : G →* M k n := R.C.toMonoidHom.comp R.g

lemma g₁_apply (a : G) : R.g₁ a = R.C (R.g a) := rfl

lemma g₁_inj : Function.Injective R.g₁ := R.C.injective.comp R.gi

lemma g₁_model : model R.g₁ := by
  intro B
  obtain ⟨A, rfl⟩ := R.C.surjective B
  have hr : R.C A ∈ Set.range R.g₁ ↔ A ∈ Set.range R.g := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, R.C.injective ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  rw [hr, R.hg, R.C_det]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := R.Φ.surjective x
    rw [R.C_act]
    apply mul_left_cancel₀ R.hd
    rw [R.Φ_quad, R.Φ_quad]
    exact h y
  · intro h x
    have he := h (R.Φ x)
    rw [R.C_act] at he
    exact (R.Φ_quad _).symm.trans ((congrArg (R.d * ·) he).trans (R.Φ_quad _))

end TJ.Raw
