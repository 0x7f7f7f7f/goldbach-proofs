import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

theorem Conjectures.LanglandsBridges.DanusEquationCokernelDual : (by
  classical
  exact
    ∀ (R I J M : Type) [CommRing R] [DecidableEq I] [Fintype I] [Fintype J]
      [AddCommGroup M] [Module R M] (D : Matrix J I R),
      let C := LinearMap.range D.transpose.mulVecLin
      let S := {x : I → M // ∀ j, ∑ i, D j i • x i = 0}
      ∃ e : (((I → R) ⧸ C) →ₗ[R] M) ≃ S, ∀ f i,
        (e f).val i = f (C.mkQ (Pi.single i 1))) := by
  classical
  intro R I J M _ _ _ _ _ _ D C S
  let v (i : I) : I → R := Pi.single i 1
  have lin (f : ((I → R) ⧸ C) →ₗ[R] M) (u : I → R) :
      f (C.mkQ u) = ∑ i, u i • f (C.mkQ (v i)) := by
    have e : ∑ i, u i • v i = u := by
      funext j
      simp [Finset.sum_apply,v,Pi.single_apply,ite_mul,mul_ite]
    conv_lhs => rw [← e]
    simp only [map_sum,map_smul]
  have good (f : ((I → R) ⧸ C) →ₗ[R] M) (j : J) :
      ∑ i, D j i • f (C.mkQ (v i)) = 0 := by
    have hj : D j ∈ C := by
      refine ⟨Pi.single j 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      rfl
    rw [← lin f (D j),Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero C).mpr hj,map_zero]
  let F : (((I → R) ⧸ C) →ₗ[R] M) → S := fun f => ⟨fun i => f (C.mkQ (v i)),good f⟩
  have bi : Function.Bijective F := by
    constructor
    · intro f g h
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | _ u =>
        change f (C.mkQ u) = g (C.mkQ u)
        rw [lin,lin g]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (fun y : S => u i • y.val i) h
    · intro x
      let L : (I → R) →ₗ[R] M :=
        { toFun := fun u => ∑ i, u i • x.val i
          map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
          map_smul' := by intros; simp [mul_smul,Finset.smul_sum] }
      have hk : C ≤ LinearMap.ker L := by
        rintro _ ⟨u,rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ i, (∑ j, D j i * u j) • x.val i) = 0
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        simp_rw [mul_comm _ (u j),mul_smul]
        rw [← Finset.smul_sum,x.property j,smul_zero]
      refine ⟨C.liftQ L hk,Subtype.ext ?_⟩
      funext i
      change (C.liftQ L hk) (Submodule.Quotient.mk (v i)) = x.val i
      rw [Submodule.liftQ_apply]
      simp [L,v,Pi.single_apply,ite_smul]
  exact ⟨Equiv.ofBijective F bi,fun _ _ => rfl⟩
