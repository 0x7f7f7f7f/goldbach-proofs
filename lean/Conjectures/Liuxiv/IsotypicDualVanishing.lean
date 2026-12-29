import Mathlib
open CategoryTheory
open scoped MonoidalCategory

set_option maxHeartbeats 400000 in
theorem ilRetract {K Z : Type} [Field K] [CharZero K] [Group Z] (P W : FDRep K Z)
    [Nontrivial W] :
    let PW := (P ⊗ FDRep.of (Representation.dual W.ρ)) ⊗ W
    ∃ (i : P ⟶ PW) (p : PW ⟶ P), i ≫ p = 𝟙 P := by
  let T := FDRep.of (Representation.linHom W.ρ W.ρ)
  let n : K := Module.finrank K W
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := W)).ne'
  let a : K →ₗ[K] Module.End K W := LinearMap.toSpanSingleton K (Module.End K W) 1
  let b : Module.End K W →ₗ[K] K := n⁻¹ • LinearMap.trace K W
  let i : 𝟙_ (FDRep K Z) ⟶ T :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom a), by
      intro z
      ext1
      apply LinearMap.ext
      intro x
      change a x = Representation.linHom W.ρ W.ρ z (a x)
      change x • (1 : Module.End K W) = W.ρ z * (x • 1 * W.ρ z⁻¹)
      rw [smul_mul_assoc, one_mul, mul_smul_comm, ← map_mul, mul_inv_cancel, map_one]⟩
  let p : T ⟶ 𝟙_ (FDRep K Z) :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom b), by
      intro z
      ext1
      apply LinearMap.ext
      intro x
      change b (W.ρ z * (x * W.ρ z⁻¹)) = b x
      unfold b
      simp only [LinearMap.smul_apply]
      rw [LinearMap.trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]⟩
  have hip : i ≫ p = 𝟙 _ := by
    ext1
    ext1
    apply LinearMap.ext
    intro x
    change n⁻¹ * (LinearMap.trace K W (x • 1)) = x
    rw [map_smul, LinearMap.trace_one,smul_eq_mul]
    change n⁻¹ * (x * n) = x
    rw [mul_comm x, inv_mul_cancel_left₀ hn]
  let e := (α_ P (FDRep.of (Representation.dual W.ρ)) W) ≪≫
    (P ◁ᵢ (FDRep.dualTensorIsoLinHom W.ρ W))
  refine ⟨(ρ_ P).inv ≫ (P ◁ i) ≫ e.inv, e.hom ≫ (P ◁ p) ≫ (ρ_ P).hom,?_⟩
  rw [Category.assoc,Category.assoc,e.inv_hom_id_assoc,← Category.assoc (P ◁ i),
    ← MonoidalCategory.whiskerLeft_comp,hip,MonoidalCategory.whiskerLeft_id,
    Category.id_comp,Iso.inv_hom_id]


open CategoryTheory
open scoped MonoidalCategory MonoidAlgebra TensorProduct

theorem ilDetect {K Z : Type} [Field K] [Group Z] (Y : FDRep K Z)
    (hy : Representation.IsSemisimpleRepresentation Y.ρ)
    (R : Representation.IntertwiningMap Y.ρ Y.ρ) (hR : R ≠ 0) :
    ∃ (W : FDRep K Z) (u : Representation.IntertwiningMap W.ρ Y.ρ),
      Function.Injective u ∧ Representation.IsIrreducible W.ρ ∧ R.comp u ≠ 0 := by
  haveI := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule Y.ρ).mp hy
  let e := Representation.IntertwiningMap.equivLinearMapAsModule Y.ρ Y.ρ
  obtain ⟨S, hS, h⟩ := LinearMap.exists_ne_zero_of_sSup_eq_top
    (show e R ≠ 0 from (map_ne_zero_iff e e.injective).mpr hR) _
      (IsSemisimpleModule.sSup_simples_eq_top K[Z] (Representation.asModule Y.ρ))
  let U := RestrictScalars K K[Z] S
  letI ag : AddCommGroup U := inferInstance
  letI mu : Module K U := RestrictScalars.module K K[Z] S
  let f : U →ₗ[K] Y :=
    { toFun := fun x => (Representation.asModuleEquiv Y.ρ) ((RestrictScalars.addEquiv K K[Z] S x).val)
      map_add' := fun x y => rfl
      map_smul' := by
        intro a x
        apply (Representation.asModuleEquiv Y.ρ).symm.injective
        rw [Representation.asModuleEquiv_symm_map_smul]
        rfl }
  have hinj : Function.Injective f := fun _ _ h =>
    (RestrictScalars.addEquiv K K[Z] S).injective
      (Subtype.ext ((Representation.asModuleEquiv Y.ρ).injective h))
  have hfin : Module.Finite K U := Module.Finite.of_injective f hinj
  let ρ' : Representation K Z U := Representation.ofModule (k := K) (G := Z) S
  let W : FDRep K Z := @FDRep.of K Z _ _ U ag mu hfin ρ'
  let u : Representation.IntertwiningMap ρ' Y.ρ := ⟨f,by
    intro z
    ext x
    change f (ρ' z x) = Y.ρ z (f x)
    apply (Representation.asModuleEquiv Y.ρ).symm.injective
    rw [Representation.asModuleEquiv_symm_map_rho]
    rfl⟩
  refine ⟨W,u,hinj,(Representation.isSimpleModule_iff_irreducible_ofModule (k := K) (G := Z) S).mp hS,?_⟩
  intro hu
  apply h
  apply LinearMap.ext
  intro x
  let y : U := (RestrictScalars.addEquiv K K[Z] S).symm x
  exact DFunLike.congr_fun hu y




theorem ilZero {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (f : Y →ₗ[K] Y) (u : Y) (hu : f u ≠ 0) (h : LinearMap.lTensor X f = 0) : Subsingleton X := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hu
  have hz (x : X) : x = 0 := by
    have hx : x ⊗ₜ[K] f u = 0 := by
      change (LinearMap.lTensor X f) (x ⊗ₜ[K] u) = 0
      rw [h]; rfl
    have he := congrArg (TensorProduct.rid K X) (congrArg (LinearMap.lTensor X l) hx)
    simpa [hl] using he
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

set_option maxHeartbeats 400000 in

theorem Conjectures.Liuxiv.IsotypicDualVanishing : (∀ (K Z : Type) [Field K] [CharZero K] [Group Z]
  (C : CategoryTheory.ObjectProperty (FDRep K Z)),
  let T := fun P W : FDRep K Z => CategoryTheory.MonoidalCategory.tensorObj P W
  ∀ (ht : ∀ P W, C P → C W → C (T P W)),
    (∀ W : FDRep K Z, C W → C (FDRep.of (Representation.dual W.ρ))) →
    (∀ U W : FDRep K Z, C W →
      ∀ u : Representation.IntertwiningMap U.ρ W.ρ, Function.Injective u → C U) →
    ∀ (V : FDRep K Z) (N : ℕ),
      let Y := Nat.rec (motive := fun _ => FDRep K Z)
        (CategoryTheory.MonoidalCategory.tensorUnit (FDRep K Z)) (fun _ P => T P V) N
      C Y → Representation.IsSemisimpleRepresentation Y.ρ →
      ∀ (R : Representation.IntertwiningMap Y.ρ Y.ρ),
        R ≠ 0 →
        ∀ (D : CategoryTheory.Functor C.FullSubcategory (ModuleCat.{0} K)) [D.Additive],
          (∀ P W : C.FullSubcategory, Representation.IsIrreducible W.obj.ρ →
            let PW : C.FullSubcategory :=
              ⟨T P.obj W.obj, ht P.obj W.obj P.property W.property⟩
            let post := Representation.IntertwiningMap.llcomp W.obj.ρ Y.ρ Y.ρ R
            LinearMap.lTensor (D.obj PW) post = 0) →
          ∀ P : C.FullSubcategory, Subsingleton (D.obj P)) := by
  classical
  intro K Z _ _ _ C T ht hd hsub V N Y hY hy R hR D _ ha P
  obtain ⟨W,u,hu,hw,hn⟩ := ilDetect Y hy R hR
  haveI : Nontrivial W := by
    by_contra! h
    apply hn
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    simp
  have hW := hsub W Y hY u hu
  let B : C.FullSubcategory := ⟨W,hW⟩
  let Q : C.FullSubcategory := ⟨T P.obj (FDRep.of (Representation.dual W.ρ)),
    ht _ _ P.property (hd W hW)⟩
  let U : C.FullSubcategory := ⟨T Q.obj W,ht _ _ Q.property hW⟩
  haveI hzero : Subsingleton (D.obj U) :=
    ilZero (Representation.IntertwiningMap.llcomp W.ρ Y.ρ Y.ρ R) u hn (ha Q B hw)
  obtain ⟨i,p,hip⟩ := ilRetract P.obj W
  let a : P ⟶ U := ObjectProperty.homMk i
  let b : U ⟶ P := ObjectProperty.homMk p
  have hab : a ≫ b = 𝟙 P := ObjectProperty.hom_ext C hip
  have hl : Function.LeftInverse (D.map b) (D.map a) := by
    intro x
    change (D.map a ≫ D.map b) x = x
    rw [← Functor.map_comp, hab,CategoryTheory.Functor.map_id]
    rfl
  exact ⟨fun x y => hl.injective (Subsingleton.elim _ _)⟩

