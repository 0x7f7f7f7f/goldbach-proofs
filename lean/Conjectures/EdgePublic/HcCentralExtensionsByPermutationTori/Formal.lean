import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace TorExt

private theorem units_surj {B : Type} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥) :
    Function.Surjective (Units.map (Ideal.Quotient.mk J).toMonoidHom) := by
  intro u
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ J)
  have hu : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff (I := J) ⟨2, hJ⟩).mp
    (hb.symm ▸ u.isUnit)
  exact ⟨hu.unit, Units.ext hb⟩

theorem formal (F I : Type) [Field F] [Fintype I] :
    Algebra.FormallySmooth F (AddMonoidAlgebra F (I → ℤ)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.mpr ?_
  intro B _ _ J hJ f
  let q := (Units.map (Ideal.Quotient.mk J).toMonoidHom).toAdditive.toIntLinearMap
  have hq : Function.Surjective q := fun u => by
    obtain ⟨v, hv⟩ := units_surj J hJ u.toMul
    exact ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩
  let g := (AddMonoidAlgebra.lift F (B ⧸ J) (I → ℤ)).symm f
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q
    g.toHomUnits.toAdditiveRight.toIntLinearMap hq
  let m := (Units.coeHom B).comp l.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨AddMonoidAlgebra.lift F B (I → ℤ) m, ?_⟩
  apply (AddMonoidAlgebra.lift F (B ⧸ J) (I → ℤ)).symm.injective
  apply MonoidHom.ext
  intro x
  change Ideal.Quotient.mk J (AddMonoidAlgebra.lift F B (I → ℤ) m
    (AddMonoidAlgebra.of F (I → ℤ) x)) = g x
  rw [AddMonoidAlgebra.lift_of]
  exact congrArg (fun u : Additive (B ⧸ J)ˣ => (u.toMul : B ⧸ J))
    (DFunLike.congr_fun hl x.toAdd)

end TorExt
