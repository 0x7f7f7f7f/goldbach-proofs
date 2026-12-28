import Mathlib

theorem Conjectures.Bsd.DeltaMinFiniteLengthQuotientApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Finite ℤ (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinian ℤ (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherian ℤ (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinian (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherian (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Finite (Ideal (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Finite (Submodule ℤ (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Finite (Submodule (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ WellFoundedLT (Ideal (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ WellFoundedGT (Ideal (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (∀ f : ℕ → Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Monotone f → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N) ∧ (∀ f : ℕ → Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Antitone f → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N) ∧ ∀ n : ℕ, Finite (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧ IsNoetherianRing (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧ Module.Finite ℤ (NumberField.RingOfIntegers K ⧸ Δmin ^ n)) := by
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
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) :=
    Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  haveI := hfin
  have hfinIdeal : Finite (Ideal (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    Finite.of_injective (fun I => (I : Set (NumberField.RingOfIntegers K ⧸ Δmin))) SetLike.coe_injective
  have hfinSubZ : Finite (Submodule ℤ (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    Finite.of_injective (fun N => (N : Set (NumberField.RingOfIntegers K ⧸ Δmin))) SetLike.coe_injective
  have hfinSubO : Finite (Submodule (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    Finite.of_injective (fun N => (N : Set (NumberField.RingOfIntegers K ⧸ Δmin))) SetLike.coe_injective
  haveI := hfinIdeal
  have hchain_up : ∀ f : ℕ → Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Monotone f →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N := by
    intro f hf
    obtain ⟨I, hI⟩ := Set.Finite.exists_maximalFor id (Set.range f) (Set.toFinite _)
      ⟨f 0, 0, rfl⟩
    obtain ⟨N, rfl⟩ := hI.1
    exact ⟨N, fun n hn => le_antisymm (hI.2 ⟨n, rfl⟩ (hf hn)) (hf hn)⟩
  have hchain_down : ∀ f : ℕ → Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Antitone f →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N := by
    intro f hf
    obtain ⟨I, hI⟩ := Set.Finite.exists_minimalFor id (Set.range f) (Set.toFinite _)
      ⟨f 0, 0, rfl⟩
    obtain ⟨N, rfl⟩ := hI.1
    exact ⟨N, fun n hn => le_antisymm (hf hn) (hI.2 ⟨n, rfl⟩ (hf hn))⟩
  have hpow : ∀ n : ℕ, Finite (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧
      IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧ IsNoetherianRing (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧
      Module.Finite ℤ (NumberField.RingOfIntegers K ⧸ Δmin ^ n) := by
    intro n
    have hnepow : Δmin ^ n ≠ ⊥ := by
      have h1 : Δmin ^ n ≠ 0 := pow_ne_zero n hne
      simpa using h1
    have hfinp : Finite (NumberField.RingOfIntegers K ⧸ Δmin ^ n) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ hnepow
    haveI := hfinp
    exact ⟨hfinp, isArtinian_of_finite, inferInstance, Module.Finite.of_finite⟩
  exact ⟨hbot, hfin, Module.Finite.of_finite, Module.Finite.of_finite,
    isArtinian_of_finite, inferInstance, isArtinian_of_finite, inferInstance,
    isArtinian_of_finite, inferInstance, hfinIdeal, hfinSubZ, hfinSubO,
    inferInstance, inferInstance, hchain_up, hchain_down, hpow⟩
