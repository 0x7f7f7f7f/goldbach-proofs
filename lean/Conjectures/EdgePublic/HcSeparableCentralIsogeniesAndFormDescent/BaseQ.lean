import Mathlib

namespace IsoDesc

theorem baseq : (∀ (F A At:Type) [Field F] [CommRing A] [CommRing At]
 [Algebra F A] [Algebra F At] [Algebra At A] [IsScalarTower F At A]
 [Algebra.Etale At A] [Module.FaithfullyFlat At A] (n:ℕ)
 (ad:Matrix (Fin n) (Fin n) A) (adt:Matrix (Fin n) (Fin n) At),
 (∀ (F R S : Type) [Field F] [CommRing R] [CommRing S] [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S], Algebra.Smooth F S → Algebra.Smooth F R) →
 ad=adt.map (algebraMap At A) →
 (∀ (B:Matrix (Fin n) (Fin n) F),
 adt.transpose*(B.map (algebraMap F At))*adt=B.map (algebraMap F At) →
 ad.transpose*(B.map (algebraMap F A))*ad=B.map (algebraMap F A)) ∧
 ∀ X:Fin n → F,
 let It:=Ideal.span (Set.range (fun i:Fin n =>
   (∑ j,adt i j*algebraMap F At (X j))-algebraMap F At (X i)))
 let I:=Ideal.span (Set.range (fun i:Fin n =>
   (∑ j,ad i j*algebraMap F A (X j))-algebraMap F A (X i)))
 Nonempty ((TensorProduct At A (At⧸It)) ≃ₐ[F] (A⧸I)) ∧
 (Algebra.Smooth F (A⧸I) ↔ Algebra.Smooth F (At⧸It))) := by
  intro F A At _ _ _ _ _ _ _ _ _ n ad adt descend had
  subst ad
  constructor
  · intro B hB
    have hc : (B.map (algebraMap F At)).map (algebraMap At A) =
        B.map (algebraMap F A) := by
      ext i j
      exact (IsScalarTower.algebraMap_apply F At A (B i j)).symm
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) At =>
      M.map (algebraMap At A)) hB
    simpa only [Matrix.map_mul, Matrix.transpose_map, hc] using h
  intro X It I
  have hI : I = It.map (algebraMap At A) := by
    dsimp only [I, It]
    rw [Ideal.map_span, ← Set.range_comp]
    simp only [Function.comp_def, map_sub, map_sum, map_mul, Matrix.map_apply,
      ← IsScalarTower.algebraMap_apply]
  rw [hI]
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A It).symm.restrictScalars F
  refine ⟨⟨e⟩, ?_⟩
  let e' := ((Algebra.TensorProduct.comm At (At ⧸ It) A).restrictScalars F).trans e
  constructor
  · intro h
    exact descend F (At ⧸ It) (TensorProduct At (At ⧸ It) A)
      (Algebra.Smooth.of_equiv e'.symm)
  · intro h
    have : Algebra.Smooth F (TensorProduct At (At ⧸ It) A) :=
      Algebra.Smooth.comp F (At ⧸ It) _
    exact Algebra.Smooth.of_equiv e'

end IsoDesc
