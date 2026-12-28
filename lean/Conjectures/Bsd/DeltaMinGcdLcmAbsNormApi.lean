import Mathlib

theorem Conjectures.Bsd.DeltaMinGcdLcmAbsNormApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∀ J : Ideal (NumberField.RingOfIntegers K), (Δmin ⊔ J) * (Δmin ⊓ J) = Δmin * J ∧ Ideal.absNorm (Δmin ⊔ J) * Ideal.absNorm (Δmin ⊓ J) = Ideal.absNorm Δmin * Ideal.absNorm J ∧ Ideal.absNorm (Δmin ⊔ J) ∣ Ideal.absNorm Δmin ∧ Ideal.absNorm Δmin ∣ Ideal.absNorm (Δmin ⊓ J) ∧ (Δmin ⊔ J = ⊤ → Δmin ⊓ J = Δmin * J ∧ Ideal.absNorm (Δmin ⊓ J) = Ideal.absNorm Δmin * Ideal.absNorm J) ∧ (Δmin ⊓ J ≠ ⊥ ↔ J ≠ ⊥)) := by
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
  refine ⟨hbot, fun J => ?_⟩
  have hprod : (Δmin ⊔ J) * (Δmin ⊓ J) = Δmin * J := by
    have hassoc : Associated ((Δmin ⊔ J) * (Δmin ⊓ J)) (Δmin * J) := by
      rw [← Ideal.gcd_eq_sup, ← Ideal.lcm_eq_inf]
      exact gcd_mul_lcm Δmin J
    obtain ⟨u, hu⟩ := hassoc
    have hu1 : u = 1 := Subsingleton.elim u 1
    rw [hu1] at hu
    simpa using hu
  have hnorm : Ideal.absNorm (Δmin ⊔ J) * Ideal.absNorm (Δmin ⊓ J) =
      Ideal.absNorm Δmin * Ideal.absNorm J := by
    have h := congrArg Ideal.absNorm hprod
    rw [map_mul, map_mul] at h
    exact h
  have hdvd1 : Ideal.absNorm (Δmin ⊔ J) ∣ Ideal.absNorm Δmin := by
    obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : Δmin ≤ Δmin ⊔ J)
    exact ⟨Ideal.absNorm I, by
      have h := congrArg Ideal.absNorm hI
      rwa [map_mul] at h⟩
  have hdvd2 : Ideal.absNorm Δmin ∣ Ideal.absNorm (Δmin ⊓ J) := by
    obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr (inf_le_left : Δmin ⊓ J ≤ Δmin)
    exact ⟨Ideal.absNorm I, by
      have h := congrArg Ideal.absNorm hI
      rwa [map_mul] at h⟩
  have hcop : Δmin ⊔ J = ⊤ → Δmin ⊓ J = Δmin * J ∧
      Ideal.absNorm (Δmin ⊓ J) = Ideal.absNorm Δmin * Ideal.absNorm J := by
    intro htop
    have hinf : Δmin ⊓ J = Δmin * J := by
      have h := hprod
      rw [htop] at h
      simpa using h
    exact ⟨hinf, by rw [hinf, map_mul]⟩
  have hneinf : Δmin ⊓ J ≠ ⊥ ↔ J ≠ ⊥ := by
    constructor
    · intro h hJ
      apply h
      rw [hJ]
      simp
    · intro hJ hinf
      have hle : Δmin * J ≤ Δmin ⊓ J :=
        le_inf Ideal.mul_le_left Ideal.mul_le_right
      rw [hinf] at hle
      have hzero : Δmin * J = 0 := by
        have hbot2 : Δmin * J = ⊥ := le_bot_iff.mp hle
        simpa using hbot2
      have hJ0 : J = 0 := by
        rcases mul_eq_zero.mp hzero with h | h
        · exact absurd h hne
        · exact h
      exact hJ (by simpa using hJ0)
  exact ⟨hprod, hnorm, hdvd1, hdvd2, hcop, hneinf⟩
