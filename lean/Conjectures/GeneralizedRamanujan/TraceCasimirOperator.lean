import Mathlib

set_option maxHeartbeats 1400000 in
theorem Conjectures.GeneralizedRamanujan.TraceCasimirOperator : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (S : Submodule ℂ (Module.End ℂ V)),
    (∀ X ∈ S, (∀ Y ∈ S, LinearMap.trace ℂ V (X * Y) = 0) → X = 0) →
    ∃ C : Module.End ℂ V, LinearMap.trace ℂ V C = (Module.finrank ℂ S : ℂ) ∧
      (∀ U : Submodule ℂ V, (∀ X ∈ S, ∀ v, X v ∈ U) → ∀ v, C v ∈ U) ∧
      ∀ g : (Module.End ℂ V)ˣ, (∀ X, X ∈ S ↔ g.val * X * (g⁻¹).val ∈ S) →
        Commute C g.val) := by
  classical
  intro V _ _ _ S h
  let T : S →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun x => {
        toFun := fun y => LinearMap.trace ℂ V (x.val * y.val)
        map_add' := by intros; simp [mul_add]
        map_smul' := by intros; simp }
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp }
  have hin : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x e
    apply Subtype.ext
    exact h _ x.property (fun y hy => DFunLike.congr_fun e (⟨y,hy⟩ : S))
  let E := LinearEquiv.ofInjectiveOfFinrankEq T hin (by simp [Module.finrank_linearMap])
  let b := Module.finBasis ℂ S
  let I := Fin (Module.finrank ℂ S)
  let X : I → Module.End ℂ V := fun i => (b i).val
  let y : I → S := fun i => E.symm (b.coord i)
  let Y : I → Module.End ℂ V := fun i => (y i).val
  have ty (i : I) : T (y i) = b.coord i := E.apply_symm_apply _
  have tr (i : I) (z : S) : LinearMap.trace ℂ V (Y i * z.val) = b.repr z i :=
    DFunLike.congr_fun (ty i) z
  have xexp (z : S) : (∑ i : I, LinearMap.trace ℂ V (Y i * z.val) • X i) = z.val := by
    simpa only [tr,X,map_sum,map_smul,Submodule.subtype_apply] using
      congrArg S.subtype (b.sum_repr z)
  have yexp (z : S) : (∑ i : I, LinearMap.trace ℂ V (z.val * X i) • Y i) = z.val := by
    have e : (∑ i : I, T z (b i) • y i) = z := by
      apply hin
      simp only [map_sum,map_smul,ty]
      ext u
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply,smul_eq_mul,Module.Basis.coord_apply,
        map_sum,map_smul,mul_comm] using congrArg (T z) (b.sum_repr u)
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using! congrArg S.subtype e
  refine ⟨∑ i : I, X i * Y i,?_,?_,?_⟩
  · rw [map_sum]
    have c (i : I) : LinearMap.trace ℂ V (X i * Y i) = 1 := by
      rw [LinearMap.trace_mul_comm]
      simpa [X] using tr i (b i)
    simp [c, I]
  · intro U hu v
    rw [LinearMap.sum_apply]
    exact U.sum_mem fun i _ => hu (X i) (b i).property (Y i v)
  · intro g hg
    let A (i : I) : S := ⟨g.val * X i * (g⁻¹).val,(hg _).mp (b i).property⟩
    let B (j : I) : S := ⟨(g⁻¹).val * Y j * g.val,(hg _).mpr (by
      simpa [mul_assoc] using (show Y j ∈ S from (y j).property))⟩
    have cyc (i j : I) : LinearMap.trace ℂ V (Y j * (A i).val) =
        LinearMap.trace ℂ V ((B j).val * X i) := by
      simp only [A,B,← mul_assoc]
      rw [LinearMap.trace_mul_cycle]
      simp only [mul_assoc]
    change (∑ i : I, X i * Y i) * g.val = g.val * ∑ i : I, X i * Y i
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    calc
      _ = ∑ i : I, ∑ j : I, LinearMap.trace ℂ V ((B j).val * X i) • (X j * (g.val * Y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [← cyc, ← smul_mul_assoc, ← Finset.sum_mul, xexp]
        simp [A,mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp_rw [← mul_smul_comm, ← Finset.mul_sum, yexp]
        simp [B,mul_assoc]
