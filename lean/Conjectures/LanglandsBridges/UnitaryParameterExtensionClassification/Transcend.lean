import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical TensorProduct
namespace UPEC

open Polynomial

private theorem transcendental_of_infinite_range {H k : Type} [Field k] (f : H → k)
    (hf : ¬ (Set.range f).Finite) : Transcendental k f := by
  refine transcendental_iff.mpr fun p hp => p.eq_zero_of_infinite_isRoot ?_
  apply Set.Infinite.mono _ hf
  rintro _ ⟨h, rfl⟩
  let e := Pi.evalAlgHom k (fun _ : H => k) h
  have h₁ : aeval (e f) p = 0 := by rw [aeval_algHom_apply, hp, map_zero]
  exact h₁

private theorem smooth_field_char_zero (K F : Type) [Field K] [Field F]
    [CharZero K] [Algebra K F] : Algebra.FormallySmooth K F := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private theorem smooth_polynomial_field {k F : Type} [Field k] [Field F] [CharZero k]
    [Algebra k[X] F] (hi : Function.Injective (algebraMap k[X] F)) :
    Algebra.FormallySmooth k[X] F := by
  let K := FractionRing k[X]
  let : Algebra K F := (IsFractionRing.lift (K := K) hi).toAlgebra
  have : IsScalarTower k[X] K F :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have : Algebra.FormallySmooth k[X] K :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallySmooth K F := smooth_field_char_zero K F
  exact Algebra.FormallySmooth.comp k[X] K F

open KaehlerDifferential in
private theorem differential_X_ne_zero {k F : Type} [Field k] [Field F]
    [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F]
    [Algebra.FormallySmooth k[X] F] : D k F (algebraMap k[X] F X) ≠ 0 := by
  let z := (1 : F) ⊗ₜ[k[X]] D k k[X] X
  have hz : z ≠ 0 := by
    let l := (Algebra.linearMap k[X] F).comp (polynomialEquiv k).toLinearMap
    intro h
    have H := congrArg (l.liftBaseChange F) h
    simp [z, l, polynomialEquiv_D] at H
  intro h
  have H : mapBaseChange k k[X] F z = 0 := by
    unfold z
    rw [mapBaseChange_tmul, one_smul, map_D, h]
  -- Formal smoothness kills the source of the Jacobi–Zariski connecting map.
  obtain ⟨t, ht⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k k[X] F z).mp H
  rw [Subsingleton.elim t 0, map_zero] at ht
  exact hz ht.symm

private theorem derivation_of_transcendental {k F : Type} [Field k] [Field F]
    [CharZero k] [Algebra k F] {x : F} (hx : Transcendental k x) :
    ∃ δ : Derivation k F F, δ x ≠ 0 := by
  let e : k[X] →ₐ[k] F := aeval x
  let : Algebra k[X] F := e.toRingHom.toAlgebra
  have : IsScalarTower k k[X] F :=
    IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  have : Algebra.FormallySmooth k[X] F :=
    smooth_polynomial_field (transcendental_iff_injective.mp hx)
  have h : KaehlerDifferential.D k F x ≠ 0 := by
    have hX : algebraMap k[X] F X = x := aeval_X x
    rw [← hX]
    exact differential_X_ne_zero
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F h
  exact ⟨l.compDer (KaehlerDifferential.D k F), hl⟩

/-- An infinite-range function stays transcendental in a suitable residue field.
In characteristic zero a derivation of that field detects it. -/
theorem exists_detect_derivation {H k : Type} [Field k] [CharZero k] (f : H → k)
    (hf : ¬ (Set.range f).Finite) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (θ : (H → k) →ₐ[k] L)
      (δ : Derivation k L L), δ (θ f) ≠ 0 := by
  let S := (nonZeroDivisors k[X]).map (aeval f)
  have hS : Disjoint ((⊥ : Ideal (H → k)) : Set (H → k)) (S : Set (H → k)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨p, hp, rfl⟩
    exact nonZeroDivisors.ne_zero hp
      ((transcendental_iff.mp (transcendental_of_infinite_range f hf)) p (Ideal.mem_bot.mp h))
  obtain ⟨p, hp, _, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S hS
  let θ := IsScalarTower.toAlgHom k (H → k) p.ResidueField
  refine ⟨p.ResidueField, inferInstance, inferInstance, θ, derivation_of_transcendental ?_⟩
  refine transcendental_iff.mpr fun q hq => ?_
  rw [aeval_algHom_apply] at hq
  by_contra hne
  exact Set.disjoint_left.mp hd (Ideal.algebraMap_residueField_eq_zero.mp hq)
    ⟨q, mem_nonZeroDivisors_of_ne_zero hne, rfl⟩

end UPEC
