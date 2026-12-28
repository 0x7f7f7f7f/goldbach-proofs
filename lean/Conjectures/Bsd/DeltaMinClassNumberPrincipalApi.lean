import Mathlib

theorem Conjectures.Bsd.DeltaMinClassNumberPrincipalApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ 0 < NumberField.classNumber K ∧ (∃ y : NumberField.RingOfIntegers K, y ≠ 0 ∧ Δmin ^ NumberField.classNumber K = Ideal.span {y} ∧ (Ideal.absNorm Δmin) ^ NumberField.classNumber K = Int.natAbs (Algebra.norm ℤ y)) ∧ (Δmin ^ NumberField.classNumber K = ⊤ ↔ Δmin = ⊤)) := by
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
  have hh : 0 < NumberField.classNumber K :=
    Nat.pos_of_ne_zero (NumberField.classNumber_ne_zero K)
  let J : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))) :=
    ⟨Δmin, mem_nonZeroDivisors_of_ne_zero hne⟩
  have hone : ClassGroup.mk0 (J ^ NumberField.classNumber K) = 1 := by
    simp [NumberField.classNumber]
  have hprinc := (ClassGroup.mk0_eq_one_iff (J ^ NumberField.classNumber K).2).mp hone
  obtain ⟨y, hy⟩ := hprinc
  have hy' : Δmin ^ NumberField.classNumber K = Ideal.span {y} := hy
  have hpowne : Δmin ^ NumberField.classNumber K ≠ ⊥ := by
    simpa using pow_ne_zero _ hne
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy'
    simp at hy'
    exact hpowne hy'
  have hnorm : (Ideal.absNorm Δmin) ^ NumberField.classNumber K =
      Int.natAbs (Algebra.norm ℤ y) := by
    rw [← map_pow, hy', Ideal.absNorm_span_singleton]
  have htop : Δmin ^ NumberField.classNumber K = ⊤ ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have h1 : (Ideal.absNorm Δmin) ^ NumberField.classNumber K = 1 := by
        rw [← map_pow, h]
        simp
      have hnpos : 0 < Ideal.absNorm Δmin :=
        Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
      have h2 : Ideal.absNorm Δmin = 1 := by
        by_contra hne1
        have hge : 2 ≤ Ideal.absNorm Δmin := by omega
        have hle : 2 ≤ (Ideal.absNorm Δmin) ^ NumberField.classNumber K :=
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ NumberField.classNumber K :=
              pow_le_pow_right₀ (by norm_num) hh
            _ ≤ (Ideal.absNorm Δmin) ^ NumberField.classNumber K :=
              pow_le_pow_left₀ (by norm_num) hge _
        omega
      have hmem : ((Ideal.absNorm Δmin : ℕ) : NumberField.RingOfIntegers K) ∈ Δmin :=
        Ideal.absNorm_mem Δmin
      rw [h2] at hmem
      exact Ideal.eq_top_of_isUnit_mem Δmin (by simpa using hmem) isUnit_one
    · intro h
      rw [h]
      simp
  exact ⟨hbot, hh, ⟨y, hy0, hy', hnorm⟩, htop⟩
