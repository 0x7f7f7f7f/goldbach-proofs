import Mathlib

theorem Conjectures.Bsd.DeltaMinFactorizationApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∃ m : Multiset (Ideal (NumberField.RingOfIntegers K)), m.prod = Δmin ∧ (∀ P : Ideal (NumberField.RingOfIntegers K), P ∈ m → P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ Δmin ∧ Δmin ≤ P ∧ 2 ≤ Ideal.absNorm P) ∧ Ideal.absNorm Δmin = (m.map Ideal.absNorm).prod ∧ (Δmin = ⊤ ↔ m = 0) ∧ (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → P ≠ ⊥ → (Δmin ≤ P ↔ P ∈ m))) := by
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
  set m := UniqueFactorizationMonoid.normalizedFactors Δmin with hm
  have hprod : m.prod = Δmin := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hne
    have hu1 : (u : Ideal (NumberField.RingOfIntegers K)) = 1 := by
      have htop : (u : Ideal (NumberField.RingOfIntegers K)) = ⊤ :=
        Ideal.isUnit_iff.mp u.isUnit
      rw [htop, Ideal.one_eq_top]
    rw [hu1, mul_one] at hu
    exact hu
  have hmem : ∀ P : Ideal (NumberField.RingOfIntegers K), P ∈ m →
      P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ Δmin ∧ Δmin ≤ P ∧ 2 ≤ Ideal.absNorm P := by
    intro P hP
    have hprime : Prime P :=
      UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hPprime : P.IsPrime := Ideal.isPrime_of_prime hprime
    have hPbot : P ≠ ⊥ := by
      intro h
      exact hprime.ne_zero (by simpa [h])
    have hdvd : P ∣ Δmin := by
      rw [← hprod]
      exact Multiset.dvd_prod hP
    have hle : Δmin ≤ P := Ideal.le_of_dvd hdvd
    have hPne : P ≠ 0 := by simpa using hPbot
    have hpos : 0 < Ideal.absNorm P :=
      Nat.pos_of_ne_zero (fun h => hPne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
    have hne1 : Ideal.absNorm P ≠ 1 := by
      intro h
      have hmem1 : ((Ideal.absNorm P : NumberField.RingOfIntegers K)) ∈ P :=
        Ideal.absNorm_mem P
      rw [h] at hmem1
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using hmem1) isUnit_one)
    exact ⟨hPprime, hPbot, hdvd, hle, by omega⟩
  have hnorm : Ideal.absNorm Δmin = (m.map Ideal.absNorm).prod := by
    have hgen : ∀ s : Multiset (Ideal (NumberField.RingOfIntegers K)),
        Ideal.absNorm s.prod = (s.map Ideal.absNorm).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [ih, map_mul]
    rw [← hprod]
    exact hgen m
  have htop : Δmin = ⊤ ↔ m = 0 := by
    constructor
    · intro h
      by_contra hm0
      obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hm0
      have hprime : Prime P :=
        UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hdvd : P ∣ Δmin := (hmem P hP).2.2.1
      rw [h] at hdvd
      exact hprime.not_unit (isUnit_of_dvd_one (by simpa using hdvd))
    · intro h
      rw [h] at hprod
      simp at hprod
      exact hprod.symm
  have hchar : ∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → P ≠ ⊥ →
      (Δmin ≤ P ↔ P ∈ m) := by
    intro P hPprime hPbot
    constructor
    · intro hle
      have hprime : Prime P := Ideal.prime_of_isPrime hPbot hPprime
      have hdvd : P ∣ Δmin := Ideal.dvd_iff_le.mpr hle
      obtain ⟨q, hq, hqassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne
          hprime.irreducible hdvd
      obtain ⟨u, hu⟩ := hqassoc
      have hu1 : (u : Ideal (NumberField.RingOfIntegers K)) = 1 := by
        have htopu : (u : Ideal (NumberField.RingOfIntegers K)) = ⊤ :=
          Ideal.isUnit_iff.mp u.isUnit
        rw [htopu, Ideal.one_eq_top]
      rw [hu1, mul_one] at hu
      rw [hu]
      exact hq
    · intro hP
      exact (hmem P hP).2.2.2.1
  exact ⟨hbot, m, hprod, hmem, hnorm, htop, hchar⟩
