import Mathlib

theorem Conjectures.GeneralizedRamanujan.HomCoefficientClosure : (by
  classical
  exact ∀ (X U V : Type) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (S : Subalgebra ℂ (X → ℂ)) (A : X → Module.End ℂ V) (B : X → Module.End ℂ U),
    (∀ v : V, ∀ l : Module.Dual ℂ V, (fun x => l (A x v)) ∈ S) →
    (∀ u : U, ∀ l : Module.Dual ℂ U, (fun x => l (B x u)) ∈ S) →
    ∀ T : U →ₗ[ℂ] V, ∀ L : Module.Dual ℂ (U →ₗ[ℂ] V),
      (fun x => L ((A x).comp (T.comp (B x)))) ∈ S) := by
  classical
  intro X U V _ _ _ _ _ _ S A B hA hB T L
  let b := Module.finBasis ℂ U
  let R (i : Fin (Module.finrank ℂ U)) : V →ₗ[ℂ] (U →ₗ[ℂ] V) :=
    { toFun := fun v => (b.coord i).smulRight v
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := by intro c v; ext u; simp; exact smul_comm _ _ _ }
  have expand (f : U →ₗ[ℂ] V) : (∑ i, R i (f (b i))) = f := by
    ext u
    simp only [LinearMap.sum_apply, R, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smulRight_apply, Module.Basis.coord_apply]
    simpa only [map_sum, map_smul] using congrArg f (b.sum_repr u)
  suffices e : (fun x => L ((A x).comp (T.comp (B x)))) =
      ∑ i, ∑ j, (fun x => b.coord j (B x (b i))) *
        (fun x => (L.comp (R i)) (A x (T (b j)))) by
    rw [e]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ =>
      S.mul_mem (hB _ _) (hA _ _)
  funext x
  rw [← expand ((A x).comp (T.comp (B x))), map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← b.sum_repr (B x (b i))]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.mul_apply, LinearMap.comp_apply,
    Module.Basis.coord_apply, smul_eq_mul]
