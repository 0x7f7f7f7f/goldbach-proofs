import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace TorExt

theorem gen (F I:Type) [Field F] [Fintype I] :
    Algebra.FinitePresentation F (AddMonoidAlgebra F (I → ℤ)) :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

theorem detFin : ∀ (n:ℕ) (A:Matrix (Fin n) (Fin n) ℤ) (Λ:AddSubgroup (Fin n → ℤ)),
 Matrix.det A≠0 → (∀ x:Fin n → ℤ, A.mulVec x∈Λ) →
 Finite ((Fin n → ℤ)⧸Λ) ∧
 ∀ (F:Type) [Field F],Module.Finite F (AddMonoidAlgebra F ((Fin n → ℤ)⧸Λ)) := by
  intro n A Λ hd hΛ
  have hf : Finite ((Fin n → ℤ) ⧸ Λ) := by
    apply Module.finite_of_fg_torsion
    intro y
    refine QuotientAddGroup.induction_on y fun x => ?_
    refine ⟨⟨A.det, mem_nonZeroDivisors_of_ne_zero hd⟩, ?_⟩
    change A.det • (x : (Fin n → ℤ) ⧸ Λ) = 0
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    have hx := hΛ (A.adjugate.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at hx
    exact hx
  exact ⟨hf, fun F _ => inferInstance⟩

end TorExt
