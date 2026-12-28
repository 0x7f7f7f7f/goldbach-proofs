import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace SplitLat

private theorem finite_free {O M ι : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Fintype ι]
    (f : M →ₗ[O] (ι → O)) (hf : Function.Injective f) :
    Module.Finite O M ∧ Module.Free O M := by
  exact ⟨Module.Finite.of_injective f hf,
    Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm⟩

private theorem supports {L A J : Type} [Field L] [AddCommGroup A] [Module L A]
    (V : Submodule L A) [FiniteDimensional L V] (h : A →ₗ[L] (J → L))
    (hs : ∀ a ∈ V, Set.Finite (Function.support (h a))) :
    ∃ S : Finset J, ∀ a ∈ V, ∀ j, j ∉ S → h a j = 0 := by
  let b := Module.finBasis L V
  refine ⟨univ.biUnion (fun i => (hs (b i) (b i).property).toFinset), ?_⟩
  intro a ha j hj
  let g : V →ₗ[L] L := (LinearMap.proj j).comp (h.comp V.subtype)
  have hg : g = 0 := by
    apply b.ext
    intro i
    change h (b i) j = 0
    by_contra hn
    exact hj (mem_biUnion.mpr ⟨i, mem_univ _, (Set.Finite.mem_toFinset _).mpr hn⟩)
  exact DFunLike.congr_fun hg (⟨a, ha⟩ : V)

theorem lattice : ∀ (O L A R J : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [Field L] [Algebra O L] [IsFractionRing O L]
      [AddCommGroup A] [Module L A] [Module O A] [IsScalarTower O L A]
      [AddCommGroup R] [Module O R] [Module.Flat O R]
      (V : Submodule L A) [FiniteDimensional L V] (B : Submodule O A)
      (h : A →ₗ[L] (J → L)) (δ : A →ₗ[O] TensorProduct O A R)
      (d : ℕ) (P : Fin d → A →ₗ[O] A),
      let W := V.restrictScalars O
      let Λ := W ⊓ B
      let tens := fun U : Submodule O A =>
        Submodule.span O {y | ∃ a ∈ U, ∃ b : R, y = TensorProduct.tmul O a b}
      (∀ a : A, ∃ q : O, q ≠ 0 ∧ q • a ∈ B) →
      Set.InjOn h (V : Set A) →
      (∀ a ∈ B, ∀ j, ∃ c : O, h a j = algebraMap O L c) →
      (∀ a ∈ V, Set.Finite (Function.support (h a))) →
      (∃ S : Finset J, ∀ a ∈ V, ∀ j, j ∉ S → h a j = 0) ∧
      Module.Finite O Λ ∧ Module.Free O Λ ∧ Submodule.span L (Λ:Set A) = V := by
  intro O L A R J _ _ _ _ _ _ _ _ _ _ _ _ _ V _ B h δ d P W Λ tens hq hinj hint hs
  obtain ⟨S, hS⟩ := supports V h hs
  have hex (x : Λ) (j : S) : ∃ c : O, h x j = algebraMap O L c :=
    hint x x.property.2 j
  choose f hf using hex
  let F : Λ →ₗ[O] (S → O) := {
    toFun := f
    map_add' := by
      intro x y
      funext j
      apply IsFractionRing.injective O L
      change algebraMap O L (f (x + y) j) = algebraMap O L (f x j + f y j)
      rw [map_add, ← hf, ← hf, ← hf, Submodule.coe_add, map_add, Pi.add_apply]
    map_smul' := by
      intro c x
      funext j
      apply IsFractionRing.injective O L
      change algebraMap O L (f (c • x) j) = algebraMap O L (c * f x j)
      rw [map_mul, ← hf, ← hf, Submodule.coe_smul_of_tower,
        ← IsScalarTower.algebraMap_smul L c (x : A), map_smul, Pi.smul_apply, smul_eq_mul] }
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.property.1 y.property.1
    funext j
    by_cases hj : j ∈ S
    · let i : S := ⟨j, hj⟩
      exact (hf x i).trans ((congrArg (algebraMap O L) (congrFun hxy i)).trans (hf y i).symm)
    · rw [hS x x.property.1 j hj, hS y y.property.1 j hj]
  obtain ⟨hfin, hfree⟩ := finite_free F hF
  refine ⟨⟨S, hS⟩, hfin, hfree, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx
    obtain ⟨q, hne, hB⟩ := hq x
    have hn : algebraMap O L q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hne
    have hm : q • x ∈ Λ := ⟨W.smul_mem q hx, hB⟩
    have hu := (Submodule.span L (Λ : Set A)).smul_mem (algebraMap O L q)⁻¹
      (Submodule.subset_span hm)
    rwa [← IsScalarTower.algebraMap_smul L q x, inv_smul_smul₀ hn] at hu

end SplitLat
