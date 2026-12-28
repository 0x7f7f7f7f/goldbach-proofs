import Mathlib

namespace IsoDesc

private theorem kernelChange (P R Q T : Type)
    [CommRing P] [CommRing R] [CommRing Q] [CommRing T]
    [Algebra P R] [Algebra P Q] [Algebra R T] [Algebra Q T] [Algebra P T]
    [IsScalarTower P R T] [IsScalarTower P Q T]
    [Module.Flat P Q] [Algebra.IsPushout P Q R T]
    (k : RingHom.ker (algebraMap P R) →ₗ[P] RingHom.ker (algebraMap Q T))
    (hk : ∀ x, (k x).val = algebraMap P Q x.val) :
    Function.Bijective (k.liftBaseChange Q) := by
  have h : IsBaseChange Q k := by
    refine IsBaseChange.of_left_exact Q k (Algebra.linearMap P Q)
      (IsScalarTower.toAlgHom P R T).toLinearMap
      (f := (LinearMap.ker (Algebra.linearMap P R)).subtype)
      (g := Algebra.linearMap P R)
      (f' := (LinearMap.ker (Algebra.linearMap Q T)).subtype)
      (g' := Algebra.linearMap Q T)
      (LinearMap.ext fun x => (hk x).symm) ?_
      (IsBaseChange.linearMap P Q) Algebra.IsPushout.out
      (LinearMap.exact_subtype_ker_map _) Subtype.val_injective
      (LinearMap.exact_subtype_ker_map _) Subtype.val_injective
    apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_apply P R T x).symm.trans
      (IsScalarTower.algebraMap_apply P Q T x)
  exact h

private theorem compareHOne (F P R Q T : Type)
    [Field F] [CommRing P] [CommRing R] [CommRing Q] [CommRing T]
    [Algebra F P] [Algebra F R] [Algebra F T]
    [Algebra P R] [Algebra P Q] [Algebra R T] [Algebra Q T] [Algebra P T]
    [IsScalarTower F P R] [IsScalarTower F R T]
    [IsScalarTower P R T] [IsScalarTower P Q T]
    [Algebra.FormallySmooth F P] [Algebra.Etale P Q]
    [Algebra.IsPushout P Q R T] [Module.Flat R T] [Algebra.Smooth F T]
    (hp : Function.Surjective (algebraMap P R))
    (hq : Function.Surjective (algebraMap Q T)) :
    Subsingleton (TensorProduct R T (Algebra.H1Cotangent F R)) := by
  let : Algebra F Q := Algebra.compHom Q (algebraMap F P)
  have : IsScalarTower F P Q := .of_algebraMap_eq' rfl
  have : IsScalarTower F P T := .to₁₂₄ F P R T
  have : IsScalarTower F Q T := .to₁₃₄ F P Q T
  let X : Algebra.Extension F R :=
    { Ring := P
      σ := fun x => (hp x).choose
      algebraMap_σ := fun x => (hp x).choose_spec }
  let Y : Algebra.Extension F T :=
    { Ring := Q
      σ := fun x => (hq x).choose
      algebraMap_σ := fun x => (hq x).choose_spec }
  let f : X.Hom Y :=
    { toRingHom := algebraMap P Q
      toRingHom_algebraMap := fun _ => rfl
      algebraMap_toRingHom := fun x =>
        (IsScalarTower.algebraMap_apply P Q T x).symm.trans
          (IsScalarTower.algebraMap_apply P R T x) }
  let : Algebra X.Ring Y.Ring := inferInstanceAs (Algebra P Q)
  have : Algebra.FormallySmooth F X.Ring := inferInstanceAs (Algebra.FormallySmooth F P)
  have : Algebra.FormallySmooth F Y.Ring := Algebra.FormallySmooth.comp F P Q
  have he : f.toRingHom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (inferInstanceAs (Algebra.FormallyEtale P Q))
  have hk := kernelChange P R Q T (f.mapKer rfl) (fun _ => rfl)
  let e := Algebra.Extension.tensorH1CotangentOfFormallyEtale f rfl he hk
  let i := LinearEquiv.baseChange R T _ _ X.equivH1CotangentOfFormallySmooth.symm
  exact ((i.trans e).trans Y.equivH1CotangentOfFormallySmooth).toEquiv.subsingleton

theorem hone : ∀ (F P R Q : Type) [Field F] [CommRing P] [CommRing R] [CommRing Q]
 [Algebra F P] [Algebra F R] [Algebra P R] [IsScalarTower F P R]
 [Algebra P Q] [Algebra.FormallySmooth F P] [Algebra.Etale P Q],
 Function.Surjective (algebraMap P R) →
 Algebra.Smooth F (TensorProduct P R Q) →
 Subsingleton (TensorProduct R (TensorProduct P R Q) (Algebra.H1Cotangent F R)) := by
  intro F P R Q _ _ _ _ _ _ _ _ _ _ _ hp hs
  let : Algebra Q (TensorProduct P R Q) := Algebra.TensorProduct.rightAlgebra
  exact compareHOne F P R Q (TensorProduct P R Q) hp
    (Algebra.TensorProduct.includeRight_surjective Q hp)

end IsoDesc
