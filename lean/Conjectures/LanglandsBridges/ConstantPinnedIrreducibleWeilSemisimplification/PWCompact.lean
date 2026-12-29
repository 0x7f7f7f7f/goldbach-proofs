import Mathlib.Analysis.Normed.Ring.Lemmas
import Conjectures.LanglandsBridges.E7WeilExtensionAlgebraicCoefficients
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-! Extension and descent for a triangular Frobenius of unit diagonal norms.
The extension uses the compactness and graph lemmas of
`Conjectures.LanglandsBridges.E7WeilExtensionAlgebraicCoefficients`. -/

noncomputable section
namespace PW

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}

def conj (A : G →* Matrix (Fin n) (Fin n) k) (P : Matrix (Fin n) (Fin n) k)
    (hP : IsUnit P) : G →* Matrix (Fin n) (Fin n) k where
  toFun g := P⁻¹ * A g * P
  map_one' := by
    rw [map_one, mul_one, Matrix.nonsing_inv_mul _ (P.isUnit_iff_isUnit_det.mp hP)]
  map_mul' g h := by
    rw [map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      P.mul_nonsing_inv_cancel_right _ (P.isUnit_iff_isUnit_det.mp hP)]

theorem conj_embedding [TopologicalSpace G]
    (A : G →* Matrix (Fin n) (Fin n) k) (P : Matrix (Fin n) (Fin n) k)
    (hP : IsUnit P) (hA : Topology.IsClosedEmbedding A) :
    Topology.IsClosedEmbedding (conj A P hP) := by
  have hu := P.isUnit_iff_isUnit_det.mp hP
  let e : Matrix (Fin n) (Fin n) k ≃ₜ Matrix (Fin n) (Fin n) k :=
    { toFun := fun T => P⁻¹ * T * P
      invFun := fun T => P * T * P⁻¹
      left_inv := fun T => by
        dsimp only
        rw [← mul_assoc, P.mul_nonsing_inv_cancel_left _ hu,
          P.mul_nonsing_inv_cancel_right _ hu]
      right_inv := fun T => by
        dsimp only
        rw [← mul_assoc, P.nonsing_inv_mul_cancel_left _ hu,
          P.nonsing_inv_mul_cancel_right _ hu]
      continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  exact e.isClosedEmbedding.comp hA

end PW
