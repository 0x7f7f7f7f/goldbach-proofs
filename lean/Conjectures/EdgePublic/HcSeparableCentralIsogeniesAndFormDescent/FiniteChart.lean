import Mathlib

namespace IsoDesc

open TensorProduct PrimeSpectrum

private theorem descend_chart (P R Q B T : Type)
    [CommRing P] [CommRing R] [CommRing Q] [CommRing B] [CommRing T]
    [Algebra P R] [Algebra P Q] [Algebra P B] [Algebra P T]
    [Algebra Q T] [IsScalarTower P Q T] [Algebra B T] [IsScalarTower P B T]
    [Module.FaithfullyFlat B T] [Algebra.FiniteType P (R ⊗[P] Q)] :
    Algebra.FiniteType B (B ⊗[P] R) := by
  have : Algebra.FiniteType P (Q ⊗[P] R) :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.comm P R Q)
  have : Algebra.FiniteType Q (Q ⊗[P] R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType P Q _
  have : Algebra.FiniteType T (T ⊗[P] R) :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.cancelBaseChange P Q T T R)
  have : Algebra.FiniteType T (T ⊗[B] (B ⊗[P] R)) :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.cancelBaseChange P B T T R).symm
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat T

private theorem faithful_chart (P Q : Type) [CommRing P] [CommRing Q]
    [Algebra P Q] [Module.Flat P Q] (s : P)
    (h : (basicOpen s : Set (PrimeSpectrum P)) ⊆ Set.range (comap (algebraMap P Q))) :
    Module.FaithfullyFlat (Localization.Away s) (Localization.Away s ⊗[P] Q) := by
  let B := Localization.Away s
  let T := B ⊗[P] Q
  let : Algebra Q T := Algebra.TensorProduct.rightAlgebra
  refine Module.FaithfullyFlat.of_comap_surjective fun x => ?_
  have hx : comap (algebraMap P B) x ∈ (basicOpen s : Set (PrimeSpectrum P)) := by
    rw [← localization_away_comap_range B s]
    exact Set.mem_range_self x
  obtain ⟨y, hy⟩ := h hx
  have hy' : y ∈ Set.range (comap (algebraMap Q T)) := by
    rw [localization_away_comap_range T (algebraMap P Q s)]
    change comap (algebraMap P Q) y ∈ (basicOpen s : Set (PrimeSpectrum P))
    rwa [hy]
  obtain ⟨z, rfl⟩ := hy'
  refine ⟨z, localization_comap_injective B (.powers s) ?_⟩
  rw [← comap_comp_apply, ← IsScalarTower.algebraMap_eq P B T,
    IsScalarTower.algebraMap_eq P Q T, comap_comp_apply]
  exact hy

theorem finitechart : ∀ (F P R Q : Type) [Field F] [CommRing P] [CommRing R] [CommRing Q]
 [Algebra F P] [Algebra F R] [Algebra P R] [IsScalarTower F P R]
 [Algebra P Q] [Algebra.FiniteType F P] [Algebra.Etale P Q]
 [Algebra.FiniteType F (TensorProduct P R Q)]
 (q : Ideal (TensorProduct P R Q)) [q.IsPrime],
 ∃ s : R, algebraMap R (TensorProduct P R Q) s ∉ q ∧
 Algebra.FiniteType F (Localization.Away s) := by
  intro F P R Q _ _ _ _ _ _ _ _ _ _ _ _ q hq
  let T := R ⊗[P] Q
  let : Algebra Q T := Algebra.TensorProduct.rightAlgebra
  let p : PrimeSpectrum T := ⟨q, hq⟩
  have ho : IsOpen (Set.range (comap (algebraMap P Q))) :=
    (isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := P) (S := Q)).isOpen_range
  have hp : comap (algebraMap P T) p ∈ Set.range (comap (algebraMap P Q)) := by
    rw [IsScalarTower.algebraMap_eq P Q T, comap_comp_apply]
    exact Set.mem_range_self _
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hsub⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open hp ho
  refine ⟨algebraMap P R s, ?_, ?_⟩
  · change algebraMap P T s ∉ q at hs
    rwa [IsScalarTower.algebraMap_apply P R T] at hs
  · let B := Localization.Away s
    let U := B ⊗[P] Q
    let : Algebra Q U := Algebra.TensorProduct.rightAlgebra
    let : Algebra R (B ⊗[P] R) := Algebra.TensorProduct.rightAlgebra
    have : Algebra.FiniteType P T := Algebra.FiniteType.of_restrictScalars_finiteType F P T
    have : Module.FaithfullyFlat B U := faithful_chart P Q s hsub
    have h := descend_chart P R Q B U
    have hb : Algebra.FiniteType P (B ⊗[P] R) := Algebra.FiniteType.trans inferInstance h
    have he := (IsLocalization.Away.tensorRightEquiv R s B).restrictScalars P
    exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType F P) (hb.equiv he)

end IsoDesc
