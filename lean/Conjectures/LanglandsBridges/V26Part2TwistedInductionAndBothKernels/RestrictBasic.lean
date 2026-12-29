import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Setup
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrthogonal

/-! Orthogonal extension in split coordinates, including its determinant,
rank difference and continuity at the identity. -/

noncomputable section
namespace TJ.Restrict
open LiuInert LiuInert.Inert
open LiuSplit (Idx Mat)

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}
  (A : (Idx n → k) →ₗ[k] P k n)

def proj : P k n →ₗ[k] (Idx n → k) :=
  LinearMap.pi fun i => IW.polar IW.half (A (Pi.single (LiuSplit.opp i) 1))

theorem proj_apply (y : P k n) (i : Idx n) :
    proj A y i = pol (A (Pi.single (LiuSplit.opp i) 1)) y :=
  (IW.pol_eq _ _).symm

theorem proj_orth (y : P k n) (hy : ∀ x, pol y (A x) = 0) :
    proj A y = 0 := by
  funext i
  rw [proj_apply, IW.pol_swap, hy]
  rfl

theorem proj_left (hQ : ∀ x, Q (A x) = LiuSplit.Q x) (x : Idx n → k) :
    proj A (A x) = x := by
  funext i
  rw [proj_apply, pol, ← map_add, hQ, hQ, hQ, ← LiuSplit.pol_eq,
    LiuSplit.pol_single, LiuSplit.opp_opp]

theorem matrix_left (hQ : ∀ x, Q (A x) = LiuSplit.Q x) :
    LinearMap.toMatrix' (proj A) * LinearMap.toMatrix' A = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    proj_left A hQ, Matrix.one_mulVec]

def extend (T : Mat k n) : M k n :=
  1 + LinearMap.toMatrix' A * (T - 1) * LinearMap.toMatrix' (proj A)

theorem extend_apply (T : Mat k n) (y : P k n) :
    (extend A T).mulVec y = y + A ((T - 1).mulVec (proj A y)) := by
  rw [extend, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]

theorem extend_orth (T : Mat k n) (y : P k n) (hy : ∀ x, pol y (A x) = 0) :
    (extend A T).mulVec y = y := by
  rw [extend_apply, proj_orth A y hy, Matrix.mulVec_zero, map_zero, add_zero]

theorem extend_A (hQ : ∀ x, Q (A x) = LiuSplit.Q x) (T : Mat k n) (x : Idx n → k) :
    (extend A T).mulVec (A x) = A (T.mulVec x) := by
  rw [extend_apply, proj_left A hQ, Matrix.sub_mulVec, Matrix.one_mulVec,
    map_sub, add_sub_cancel]

theorem extend_det (hQ : ∀ x, Q (A x) = LiuSplit.Q x) (T : Mat k n) :
    (extend A T).det = T.det := by
  rw [extend, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, matrix_left A hQ,
    Matrix.one_mul, add_sub_cancel]

theorem extend_rank (hQ : ∀ x, Q (A x) = LiuSplit.Q x) (T : Mat k n) :
    (extend A T - 1).rank = (T - 1).rank := by
  rw [extend, add_sub_cancel_left]
  let a := LinearMap.toMatrix' A
  let b := LinearMap.toMatrix' (proj A)
  have hba : b * a = 1 := matrix_left A hQ
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have he : b * (a * (T - 1) * b) * a = T - 1 := by
    rw [Matrix.mul_assoc b _ a, Matrix.mul_assoc _ b a, hba, Matrix.mul_one,
      ← Matrix.mul_assoc, hba, Matrix.one_mul]
  calc
    (T - 1).rank = (b * (a * (T - 1) * b) * a).rank := congrArg Matrix.rank he.symm
    _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem extend_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Mat k n, (∀ i j, ‖(T - 1) i j‖ < δ) →
      ∀ i j, ‖(extend A T - 1) i j‖ < ε := by
  let F : (Idx n → Idx n → k) → M k n := fun T => extend A (Matrix.of T) - 1
  have hm : Continuous (fun T : Idx n → Idx n → k => Matrix.of T) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hc : Continuous F :=
    (continuous_const.add
      ((continuous_const.matrix_mul (hm.sub continuous_const)).matrix_mul
        continuous_const)).sub continuous_const
  let W := {T | ∀ i j, ‖F T i j‖ < ε}
  have ho : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (hc.matrix_elem i j).norm continuous_const
  let z : Idx n → Idx n → k := (1 : Mat k n)
  have hz : z ∈ W := by
    intro i j
    change ‖(extend A 1 - 1) i j‖ < ε
    simpa [extend] using hε
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp ho z hz
  refine ⟨δ, hδ, fun T hT => ?_⟩
  let x : Idx n → Idx n → k := T
  apply show x ∈ Metric.ball z δ → x ∈ W from fun hx => h hx
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
  intro i
  rw [pi_norm_lt_iff hδ]
  exact hT i

end TJ.Restrict
end
