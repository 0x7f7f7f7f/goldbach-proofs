import Mathlib

theorem Conjectures.Bsd.DeltaMinMaximalOveridealApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ((∃ M : Ideal (NumberField.RingOfIntegers K), M.IsMaximal ∧ Δmin ≤ M) ↔ Δmin ≠ ⊤) ∧ ((∃ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime ∧ P ≠ ⊥ ∧ Δmin ≤ P) ↔ Δmin ≠ ⊤) ∧ (Δmin ≠ ⊤ → ∃ M : Ideal (NumberField.RingOfIntegers K), M.IsMaximal ∧ Δmin ≤ M ∧ M ≠ ⊥ ∧ 2 ≤ Ideal.absNorm M ∧ Ideal.absNorm M ∣ Ideal.absNorm Δmin ∧ Ideal.absNorm M ≤ Ideal.absNorm Δmin) ∧ (∀ M : Ideal (NumberField.RingOfIntegers K), M.IsMaximal → Δmin ≤ M → (1 : NumberField.RingOfIntegers K) ∉ M ∧ M ≠ ⊤) ∧ (Δmin = ⊤ ↔ ∀ M : Ideal (NumberField.RingOfIntegers K), M.IsMaximal → ¬ Δmin ≤ M))) := by
  intro K _ _ _ E _ _ d
  have h : 0 < d.absNorm := by
    rw [Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff]
    exact finprod_ne_zero fun v => pow_ne_zero _ v.ne_bot
  have u : (1:ℝ) ≤ d.absNorm := by exact_mod_cast h
  have a : d ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr h.ne'
  have b : (∃ M, Ideal.IsMaximal M ∧ d ≤ M) ↔ d ≠ ⊤ :=
    ⟨by rintro ⟨M,p,l⟩;exact ne_top_of_le_ne_top p.ne_top l,Ideal.exists_le_maximal d⟩
  refine ⟨a,b,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro ⟨P,p,_,l⟩;exact ne_top_of_le_ne_top p.ne_top l
  · intro e;obtain ⟨M,p,l⟩ := b.mpr e;exact ⟨M,p.isPrime,ne_bot_of_le_ne_bot a l,l⟩
  · intro e
    obtain ⟨M,p,l⟩ := b.mpr e
    have k := ne_bot_of_le_ne_bot a l
    have v := Ideal.absNorm_dvd_absNorm_of_le l
    refine ⟨M,p,l,k,?_,v,Nat.le_of_dvd h v⟩
    have t := mt Ideal.absNorm_eq_zero_iff.mp k
    have s := mt Ideal.absNorm_eq_one_iff.mp p.ne_top
    omega
  · intro M p _; exact ⟨fun t => p.ne_top (Ideal.eq_top_iff_one _ |>.mpr t),p.ne_top⟩
  · simpa using not_congr b.symm
