import Mathlib

theorem Conjectures.Bsd.DeltaMinRadicalApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≤ Δmin.radical ∧ Δmin.radical.radical = Δmin.radical ∧ Δmin.radical ≠ ⊥ ∧ (Δmin.radical = ⊤ ↔ Δmin = ⊤) ∧ (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → (Δmin ≤ P ↔ Δmin.radical ≤ P)) ∧ (∃ J : Ideal (NumberField.RingOfIntegers K), Δmin = Δmin.radical * J)) := by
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
  have hle : Δmin ≤ Δmin.radical := by
    intro x hx
    exact ⟨1, by simpa using hx⟩
  have hidem : Δmin.radical.radical = Δmin.radical := by
    apply le_antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hn
      exact ⟨n * m, by rw [pow_mul]; exact hm⟩
    · intro x hx
      exact ⟨1, by simpa using hx⟩
  have hnebot : Δmin.radical ≠ ⊥ := by
    intro h
    exact hbot (le_antisymm (h ▸ hle) bot_le)
  have htop : Δmin.radical = ⊤ ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have h1 : (1 : NumberField.RingOfIntegers K) ∈ Δmin.radical := by simp [h]
      obtain ⟨n, hn⟩ := h1
      rw [one_pow] at hn
      exact Ideal.eq_top_of_isUnit_mem Δmin hn isUnit_one
    · intro h
      exact le_antisymm le_top (h ▸ hle)
  have hprime : ∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → (Δmin ≤ P ↔ Δmin.radical ≤ P) := by
    intro P hP
    constructor
    · intro hleP x hx
      obtain ⟨n, hn⟩ := hx
      have hmem : x ^ n ∈ P := hleP hn
      by_cases hn0 : n = 0
      · rw [hn0, pow_zero] at hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem P hmem isUnit_one) hP.ne_top
      · exact hP.mem_of_pow_mem n hmem
    · intro hleP
      exact le_trans hle hleP
  have hdvd : ∃ J : Ideal (NumberField.RingOfIntegers K), Δmin = Δmin.radical * J :=
    Ideal.dvd_iff_le.mpr hle
  exact ⟨hle, hidem, hnebot, htop, hprime, hdvd⟩
