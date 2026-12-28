import Mathlib

theorem Conjectures.Liuxiv.Oai159RationalFixedField : (∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (x : E),
  (∀ σ : E ≃ₐ[ℚ] E, σ x = x) ↔ ∃ r : ℚ, algebraMap ℚ E r = x) := by
  classical
  intro E _ _ _ x
  constructor
  · intro hx
    have fixed : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra R E] [FaithfulSMul R E]
        (a : R), algebraMap R E a = x → ∀ f : R ≃+* R, f a = a := by
      intro R _ _ _ _ a ha f
      obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' R E
      let S := Algebra.adjoin R (Set.range v)
      letI : IsAlgClosure S E := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
      let j : MvPolynomial ι R ≃ₐ[R] S := hv.1.aevalEquiv
      let g : S ≃+* S := j.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv ι f).trans j.toRingEquiv)
      have hg : g (algebraMap R S a) = algebraMap R S (f a) := by
        change j ((MvPolynomial.mapEquiv ι f) (j.symm (algebraMap R S a))) = _
        rw [j.symm.commutes, MvPolynomial.mapEquiv_apply, MvPolynomial.algebraMap_eq,
          MvPolynomial.map_C]
        exact j.commutes _
      have he := hx (IsAlgClosure.equivOfEquiv E E g).toRatAlgEquiv
      change IsAlgClosure.equivOfEquiv E E g x = x at he
      rw [← ha, IsScalarTower.algebraMap_apply R S E, IsAlgClosure.equivOfEquiv_algebraMap, hg] at he
      exact FaithfulSMul.algebraMap_injective R S (show algebraMap R S (f a) = algebraMap R S a from Subtype.ext he)
    have halg : IsAlgebraic ℚ x := by
      by_contra h
      letI : Algebra (Polynomial ℚ) E := (Polynomial.aeval (R := ℚ) x).toRingHom.toAlgebra
      letI : FaithfulSMul (Polynomial ℚ) E :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp h)
      have he := fixed (Polynomial ℚ) Polynomial.X (Polynomial.aeval_X x)
        (Polynomial.algEquivAevalXAddC (1 : ℚ)).toRingEquiv
      change Polynomial.algEquivAevalXAddC (1 : ℚ) Polynomial.X = Polynomial.X at he
      simpa using he
    let y : algebraicClosure ℚ E := ⟨x, mem_algebraicClosure_iff.mpr halg⟩
    have hy : y ∈ Set.range (algebraMap ℚ (algebraicClosure ℚ E)) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ =>
        fixed (algebraicClosure ℚ E) y rfl σ.toRingEquiv
    obtain ⟨r,hr⟩ := hy
    exact ⟨r, congrArg Subtype.val hr⟩
  · rintro ⟨r,rfl⟩ σ
    exact σ.commutes _
