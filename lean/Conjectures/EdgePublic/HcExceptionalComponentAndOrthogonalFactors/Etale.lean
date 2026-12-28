import Mathlib

namespace ExFactor

private theorem smooth_of_semisimple (K R : Type) [Field K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [Module.Finite K R] [IsSemisimpleRing R] :
    Algebra.Smooth K R := by
  have : IsArtinianRing R := .of_finite K R
  let (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have : Algebra.Etale K R := by
    apply (Algebra.Etale.iff_exists_algEquiv_prod K R).mpr
    exact ⟨MaximalSpectrum R, inferInstance, fun m => R ⧸ m.asIdeal, inferInstance,
      inferInstance, (IsArtinianRing.equivPi R).restrictScalars K,
      fun _ => ⟨inferInstance, inferInstance⟩⟩
  infer_instance

theorem etale : ∀ (K:Type) [Field K] [IsAlgClosed K] (D:Type) [AddCommGroup D] [Fintype D] (p:ℕ) [Fact p.Prime] [CharP K p],
 ¬ p ∣ Fintype.card D → ∀ I:Ideal (AddMonoidAlgebra K D),
 let R:=(AddMonoidAlgebra K D) ⧸ I
 Algebra.Smooth K R ∧ Module.Finite K R ∧ Finite (R →ₐ[K] K) := by
  intro K _ _ D _ _ p _ _ hp I R
  have : NeZero (Nat.card D : K) := by
    constructor
    rw [Nat.card_eq_fintype_card, ne_eq, CharP.cast_eq_zero_iff K p]
    exact hp
  have : IsSemisimpleRing R :=
    RingHom.isSemisimpleRing_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact ⟨smooth_of_semisimple K R, inferInstance, inferInstance⟩

end ExFactor
