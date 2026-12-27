import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Basic.Complex.Basic

/- EDGE-Public volume II, V5, line 106. Inversion preserves invariant
   subspaces in finite dimension. For left and right multiplication
   we use the argument of Mathlib's LieAlgebra.ad_isSemisimple_of_isSemisimple. -/

theorem Conjectures.GeneralizedRamanujan.SemisimpleConjugation : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (g : (Module.End ℂ V)ˣ), Module.End.IsSemisimple g.val → Module.End.IsSemisimple (LinearMap.mulLeftRight ℂ (g.val, (g⁻¹).val))) := by
  intro V _ _ _ g hg
  have back (a : (Module.End ℂ V)ˣ) (P : Submodule ℂ V)
      (hP : P ∈ a.val.invtSubmodule) : P ∈ (a⁻¹).val.invtSubmodule := by
    have inv := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hP
    have hin : Function.Injective a.val := by
      have h (x : V) : (a⁻¹).val (a.val x) = x := by
        rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
      exact Function.LeftInverse.injective h
    have hin' : Function.Injective (a.val.restrict inv) := by
      intro x y hxy
      exact Subtype.ext (hin (congrArg Subtype.val hxy))
    intro x hx
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hin' ⟨x,hx⟩
    have hxy : a.val y.val = x := congrArg Subtype.val hy
    change (a⁻¹).val x ∈ P
    rw [← hxy, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    exact y.property
  have hi : (g⁻¹).val.IsSemisimple := by
    apply Module.End.isSemisimple_iff.mpr
    intro P hP
    obtain ⟨Q,hQ,hc⟩ := Module.End.isSemisimple_iff.mp hg P (back g⁻¹ P hP)
    exact ⟨Q,back g Q hQ,hc⟩
  have hl : Module.End.IsSemisimple (LinearMap.mulLeft ℂ g.val) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hg.minpoly_squarefree
    have h : Polynomial.aeval (Algebra.lmul ℂ (Module.End ℂ V) g.val) (minpoly ℂ g.val) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    simpa using! h
  have hr : Module.End.IsSemisimple (LinearMap.mulRight ℂ (g⁻¹).val) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hi.minpoly_squarefree
    have eq : LinearMap.mulRight ℂ (g⁻¹).val =
        (Algebra.lsmul (A := (Module.End ℂ V)ᵐᵒᵖ) ℂ ℂ (Module.End ℂ V)) (.op (g⁻¹).val) := by
      ext; simp [Algebra.lsmul]
    rw [eq, Polynomial.aeval_algHom_apply, Polynomial.aeval_op_apply, minpoly.aeval,
      MulOpposite.op_zero, map_zero]
  exact hr.mul_of_commute (LinearMap.commute_mulLeft_right g.val (g⁻¹).val).symm hl
