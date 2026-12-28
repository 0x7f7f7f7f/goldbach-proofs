import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientAlgebraUniversalApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Function.Surjective (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ RingHom.ker (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) = Δmin ∧ (∀ a : NumberField.RingOfIntegers K, algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a = 0 ↔ a ∈ Δmin) ∧ (∀ a b : NumberField.RingOfIntegers K, algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a = algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) b ↔ a - b ∈ Δmin) ∧ (∀ (R : Type*) [CommRing R] (f : (NumberField.RingOfIntegers K) →+* R), Δmin ≤ RingHom.ker f → ∃! g : (NumberField.RingOfIntegers K ⧸ Δmin) →+* R, g.comp (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) = f) ∧ (∀ (R : Type*) [CommRing R] [Algebra (NumberField.RingOfIntegers K) R], (∀ a ∈ Δmin, algebraMap (NumberField.RingOfIntegers K) R a = 0) → ∃! g : (NumberField.RingOfIntegers K ⧸ Δmin) →ₐ[NumberField.RingOfIntegers K] R, ∀ a : NumberField.RingOfIntegers K, g (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a) = algebraMap (NumberField.RingOfIntegers K) R a) ∧ (∀ S : Subalgebra (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin), S = ⊤) ∧ Finite (Ideal (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Finite (Submodule (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Finite (Subalgebra (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Finite ℤ (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherian (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinian (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherian ℤ (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinian ℤ (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Algebra.FiniteType (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) := by
  classical
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  haveI := hfin
  haveI : IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) := isArtinian_of_finite
  have hmk : ∀ a : NumberField.RingOfIntegers K, algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a = Ideal.Quotient.mk Δmin a := by
    intro a
    rw [Ideal.Quotient.algebraMap_eq]
  have hsurj : Function.Surjective (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) := by
    intro q
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨a, by rw [hmk a]; exact ha⟩
  have hzero : ∀ a : NumberField.RingOfIntegers K, algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a = 0 ↔ a ∈ Δmin := by
    intro a
    rw [hmk a]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hker : RingHom.ker (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) = Δmin := by
    ext a
    simp only [RingHom.mem_ker]
    exact hzero a
  have heq : ∀ a b : NumberField.RingOfIntegers K,
      algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a = algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) b ↔ a - b ∈ Δmin := by
    intro a b
    rw [hmk a, hmk b]
    exact Ideal.Quotient.eq
  have hsubalg : ∀ S : Subalgebra (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin), S = ⊤ := by
    intro S
    ext q
    constructor
    · intro _
      exact trivial
    · intro _
      obtain ⟨a, ha⟩ := hsurj q
      rw [← ha]
      exact S.algebraMap_mem a
  have hfinIdeal : Finite (Ideal (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    Finite.of_injective (fun I : Ideal (NumberField.RingOfIntegers K ⧸ Δmin) => (I : Set (NumberField.RingOfIntegers K ⧸ Δmin))) SetLike.coe_injective
  have hfinSubmod : Finite (Submodule (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    Finite.of_injective (fun M : Submodule (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) => (M : Set (NumberField.RingOfIntegers K ⧸ Δmin)))
      SetLike.coe_injective
  have hfinSubalg : Finite (Subalgebra (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    Finite.of_injective (fun S : Subalgebra (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) => (S : Set (NumberField.RingOfIntegers K ⧸ Δmin)))
      SetLike.coe_injective
  refine ⟨hbot, hfin, isArtinian_of_finite, hsurj, hker, hzero, heq, ?_,
    ?_, hsubalg, hfinIdeal, hfinSubmod, hfinSubalg, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩
  · intro R _ f hf
    have hkill : ∀ a ∈ Δmin, f a = 0 := by
      intro a ha
      have hmem := hf ha
      rwa [RingHom.mem_ker] at hmem
    refine ⟨Ideal.Quotient.lift Δmin f hkill, ?_, ?_⟩
    · apply RingHom.ext
      intro a
      show Ideal.Quotient.lift Δmin f hkill (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a) = f a
      rw [hmk a]
      exact Ideal.Quotient.lift_mk Δmin f hkill
    · intro g hg
      apply RingHom.ext
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hga : g (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a) = f a := by
        have h1 := RingHom.ext_iff.mp hg a
        simpa using h1
      show g (Ideal.Quotient.mk Δmin a) =
        Ideal.Quotient.lift Δmin f hkill (Ideal.Quotient.mk Δmin a)
      rw [Ideal.Quotient.lift_mk, ← hmk a]
      exact hga
  · intro R _ _ hkill
    have hkill' : ∀ a ∈ Δmin, algebraMap (NumberField.RingOfIntegers K) R a = 0 := hkill
    have hga : ∀ a : NumberField.RingOfIntegers K, Ideal.Quotient.lift Δmin (algebraMap (NumberField.RingOfIntegers K) R) hkill'
        (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) a) = algebraMap (NumberField.RingOfIntegers K) R a := by
      intro a
      rw [hmk a]
      exact Ideal.Quotient.lift_mk Δmin (algebraMap (NumberField.RingOfIntegers K) R) hkill'
    refine ⟨{ Ideal.Quotient.lift Δmin (algebraMap (NumberField.RingOfIntegers K) R) hkill' with
        commutes' := hga }, fun a => AlgHom.commutes _ a, ?_⟩
    intro g' hg'
    apply AlgHom.ext
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← hmk a, hg' a]
    exact (AlgHom.commutes _ a).symm
