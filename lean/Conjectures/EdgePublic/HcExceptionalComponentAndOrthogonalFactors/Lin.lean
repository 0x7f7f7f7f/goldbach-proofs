import Mathlib

namespace ExFactor
open Matrix LinearMap

theorem lin : (∀ (F:Type) [Field F] (a b:ℕ)
 (A:Matrix (Fin a) (Fin b) F) (G:Matrix (Fin b) (Fin a) F),
 Matrix.det (A*G)≠0 →
 let P := G*(A*G)⁻¹*A
 P*P=P ∧ A*P=A ∧ P*G=G ∧
 LinearMap.range (Matrix.toLin' P)=LinearMap.range (Matrix.toLin' G) ∧
 LinearMap.ker (Matrix.toLin' P)=LinearMap.ker (Matrix.toLin' A) ∧
 IsCompl (LinearMap.ker (Matrix.toLin' A)) (LinearMap.range (Matrix.toLin' G))) := by
  intro F _ a b A G h P
  have hunit : IsUnit (A * G).det := isUnit_iff_ne_zero.mpr h
  have ha : A * P = A := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hg : P * G = G := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hp : P * P = P := by
    calc
      _ = G * (A * G)⁻¹ * (A * P) := Matrix.mul_assoc _ _ _
      _ = P := by rw [ha]
  have hr : LinearMap.range (toLin' P) = LinearMap.range (toLin' G) := by
    apply le_antisymm
    · unfold P
      rw [Matrix.mul_assoc, Matrix.toLin'_mul]
      exact LinearMap.range_comp_le_range _ _
    · calc
        _ = LinearMap.range (toLin' (P * G)) := by rw [hg]
        _ ≤ _ := by rw [Matrix.toLin'_mul]; exact LinearMap.range_comp_le_range _ _
  have hk : LinearMap.ker (toLin' P) = LinearMap.ker (toLin' A) := by
    apply le_antisymm
    · calc
        LinearMap.ker (toLin' P) ≤ LinearMap.ker (toLin' (A * P)) := by
          rw [Matrix.toLin'_mul A P]
          exact LinearMap.ker_le_ker_comp (toLin' P) (toLin' A)
        _ = _ := by rw [ha]
    · unfold P
      rw [Matrix.toLin'_mul]
      exact LinearMap.ker_le_ker_comp _ _
  refine ⟨hp, ha, hg, hr, hk, ?_⟩
  have he : IsIdempotentElem (toLin' P) := by
    change (toLin' P).comp (toLin' P) = toLin' P
    rw [← Matrix.toLin'_mul, hp]
  rw [← hr, ← hk]
  exact he.isCompl.symm

end ExFactor
