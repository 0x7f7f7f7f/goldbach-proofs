import Mathlib

theorem Conjectures.Bsd.DeltaMinConjugateIdealApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∀ σ : K ≃+* K, (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin ≠ ⊥ ∧ (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin = ⊤ ↔ Δmin = ⊤) ∧ Ideal.absNorm (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin) = Ideal.absNorm Δmin ∧ (∀ x : NumberField.RingOfIntegers K, x ∈ Δmin ↔ NumberField.RingOfIntegers.mapRingEquiv σ x ∈ Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J ↔ Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin ≤ Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) J) ∧ (∀ n : ℕ, Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) (Δmin ^ n) = (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin) ^ n) ∧ ((Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin).IsPrime ↔ Δmin.IsPrime) ∧ ((Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin).IsMaximal ↔ Δmin.IsMaximal) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ∣ J ↔ Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) Δmin ∣ Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ) J))) := by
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
  have main : ∀ e : (NumberField.RingOfIntegers K) ≃+* (NumberField.RingOfIntegers K),
      Ideal.map e.toRingHom Δmin ≠ ⊥ ∧ (Ideal.map e.toRingHom Δmin = ⊤ ↔ Δmin = ⊤) ∧
      Ideal.absNorm (Ideal.map e.toRingHom Δmin) = Ideal.absNorm Δmin ∧
      (∀ x : NumberField.RingOfIntegers K, x ∈ Δmin ↔ e x ∈ Ideal.map e.toRingHom Δmin) ∧
      (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J ↔ Ideal.map e.toRingHom Δmin ≤ Ideal.map e.toRingHom J) ∧
      (∀ n : ℕ, Ideal.map e.toRingHom (Δmin ^ n) = (Ideal.map e.toRingHom Δmin) ^ n) ∧
      ((Ideal.map e.toRingHom Δmin).IsPrime ↔ Δmin.IsPrime) ∧
      ((Ideal.map e.toRingHom Δmin).IsMaximal ↔ Δmin.IsMaximal) ∧
      (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ∣ J ↔ Ideal.map e.toRingHom Δmin ∣ Ideal.map e.toRingHom J) := by
    intro e
    have hsymm : ∀ (g : (NumberField.RingOfIntegers K) ≃+* (NumberField.RingOfIntegers K)) (J : Ideal (NumberField.RingOfIntegers K)),
        Ideal.map g.symm.toRingHom (Ideal.map g.toRingHom J) = J := by
      intro g J
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ g.symm.surjective).mp hx
        obtain ⟨z, hz, hzy⟩ :=
          (Ideal.mem_map_iff_of_surjective _ g.surjective).mp hy
        rw [← hzy]
        simpa using hz
      · intro hx
        have h1 := Ideal.mem_map_of_mem g.symm.toRingHom (Ideal.mem_map_of_mem g.toRingHom hx)
        simpa using h1
    have hsymm' : ∀ (g : (NumberField.RingOfIntegers K) ≃+* (NumberField.RingOfIntegers K)) (J : Ideal (NumberField.RingOfIntegers K)),
        Ideal.map g.toRingHom (Ideal.map g.symm.toRingHom J) = J := by
      intro g J
      have h1 := hsymm g.symm J
      simpa using h1
    have hmul : ∀ (g : (NumberField.RingOfIntegers K) ≃+* (NumberField.RingOfIntegers K)) (J L : Ideal (NumberField.RingOfIntegers K)),
        Ideal.map g.toRingHom (J * L) = Ideal.map g.toRingHom J * Ideal.map g.toRingHom L :=
      fun g J L => Ideal.map_mul g.toRingHom J L
    have htop_map : ∀ (g : (NumberField.RingOfIntegers K) ≃+* (NumberField.RingOfIntegers K)), Ideal.map g.toRingHom (⊤ : Ideal (NumberField.RingOfIntegers K)) = ⊤ :=
      fun g => Ideal.map_top g.toRingHom
    have hmem : ∀ (J : Ideal (NumberField.RingOfIntegers K)) (x : NumberField.RingOfIntegers K), x ∈ J ↔ e x ∈ Ideal.map e.toRingHom J := by
      intro J x
      constructor
      · intro hx
        exact Ideal.mem_map_of_mem e.toRingHom hx
      · intro hx
        have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hx
        rw [hsymm e J] at h1
        simpa using h1
    have hne_map : Ideal.map e.toRingHom Δmin ≠ ⊥ := by
      intro h
      apply hbot
      have h1 := congrArg (Ideal.map e.symm.toRingHom) h
      rw [hsymm e Δmin] at h1
      simpa using h1
    have htop_iff : Ideal.map e.toRingHom Δmin = ⊤ ↔ Δmin = ⊤ := by
      constructor
      · intro h
        have h1 := congrArg (Ideal.map e.symm.toRingHom) h
        rw [hsymm e Δmin, htop_map e.symm] at h1
        exact h1
      · intro h
        rw [h, htop_map e]
    have hnorm : Ideal.absNorm (Ideal.map e.toRingHom Δmin) = Ideal.absNorm Δmin := by
      have hfin1 : Finite ((NumberField.RingOfIntegers K) ⧸ Δmin) :=
        Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
      have hfin2 : Finite ((NumberField.RingOfIntegers K) ⧸ Ideal.map e.toRingHom Δmin) :=
        Ideal.finiteQuotientOfFreeOfNeBot _ hne_map
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      exact Nat.card_congr (Ideal.quotientEquiv Δmin (Ideal.map e.toRingHom Δmin) e rfl).symm.toEquiv
    have hle : ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J ↔ Ideal.map e.toRingHom Δmin ≤ Ideal.map e.toRingHom J := by
      intro J
      constructor
      · intro h
        exact Ideal.map_mono h
      · intro h
        have h1 := Ideal.map_mono (f := e.symm.toRingHom) h
        rwa [hsymm e Δmin, hsymm e J] at h1
    have hpow : ∀ n : ℕ, Ideal.map e.toRingHom (Δmin ^ n) = (Ideal.map e.toRingHom Δmin) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, htop_map e]
      | succ n ih => rw [pow_succ, pow_succ, hmul e, ih]
    have hprime : ∀ J : Ideal (NumberField.RingOfIntegers K), (Ideal.map e.toRingHom J).IsPrime ↔ J.IsPrime := by
      intro J
      constructor
      · intro h
        constructor
        · intro htop
          exact h.ne_top (by rw [htop, htop_map e])
        · intro x y hxy
          have hxy' : e x * e y ∈ Ideal.map e.toRingHom J := by
            rw [← map_mul]
            exact (hmem J (x * y)).mp hxy
          rcases h.mem_or_mem hxy' with h1 | h1
          · exact Or.inl ((hmem J x).mpr h1)
          · exact Or.inr ((hmem J y).mpr h1)
      · intro h
        constructor
        · intro htop
          apply h.ne_top
          have h1 := congrArg (Ideal.map e.symm.toRingHom) htop
          rw [hsymm e J, htop_map e.symm] at h1
          exact h1
        · intro x y hxy
          have hxy' : e.symm x * e.symm y ∈ J := by
            have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hxy
            rw [hsymm e J, map_mul] at h1
            exact h1
          rcases h.mem_or_mem hxy' with h1 | h1
          · left
            have h2 := (hmem J (e.symm x)).mp h1
            simpa using h2
          · right
            have h2 := (hmem J (e.symm y)).mp h1
            simpa using h2
    have hmax : ∀ J : Ideal (NumberField.RingOfIntegers K), (Ideal.map e.toRingHom J).IsMaximal ↔ J.IsMaximal := by
      intro J
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := h
        refine ⟨fun htop => h1 (by rw [htop, htop_map e]), fun L hL => ?_⟩
        have hlt : Ideal.map e.toRingHom J < Ideal.map e.toRingHom L := by
          refine lt_of_le_of_ne (Ideal.map_mono hL.le) (fun h3 => ?_)
          have h4 := congrArg (Ideal.map e.symm.toRingHom) h3
          rw [hsymm e J, hsymm e L] at h4
          exact (ne_of_lt hL) h4
        have h3 := h2 (Ideal.map e.toRingHom L) hlt
        have h4 := congrArg (Ideal.map e.symm.toRingHom) h3
        rw [hsymm e L, htop_map e.symm] at h4
        exact h4
      · intro h
        obtain ⟨h1, h2⟩ := h
        refine ⟨fun htop => h1 ?_, fun L hL => ?_⟩
        · have h3 := congrArg (Ideal.map e.symm.toRingHom) htop
          rw [hsymm e J, htop_map e.symm] at h3
          exact h3
        · have hlt : J < Ideal.map e.symm.toRingHom L := by
            have hle1 : J ≤ Ideal.map e.symm.toRingHom L := by
              have h3 := Ideal.map_mono (f := e.symm.toRingHom) hL.le
              rwa [hsymm e J] at h3
            refine lt_of_le_of_ne hle1 (fun h3 => ?_)
            have h4 := congrArg (Ideal.map e.toRingHom) h3
            rw [hsymm' e L] at h4
            exact (ne_of_lt hL) h4
          have h3 := h2 (Ideal.map e.symm.toRingHom L) hlt
          have h4 := congrArg (Ideal.map e.toRingHom) h3
          rw [hsymm' e L, htop_map e] at h4
          exact h4
    have hdvd : ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ∣ J ↔ Ideal.map e.toRingHom Δmin ∣ Ideal.map e.toRingHom J := by
      intro J
      constructor
      · rintro ⟨L, rfl⟩
        exact ⟨Ideal.map e.toRingHom L, by rw [hmul e]⟩
      · rintro ⟨L, hL⟩
        refine ⟨Ideal.map e.symm.toRingHom L, ?_⟩
        have h1 := congrArg (Ideal.map e.symm.toRingHom) hL
        rw [hsymm e J, hmul e.symm, hsymm e Δmin] at h1
        exact h1
    exact ⟨hne_map, htop_iff, hnorm, fun x => hmem Δmin x, hle, hpow,
      hprime Δmin, hmax Δmin, hdvd⟩
  exact ⟨hbot, fun σ => main (NumberField.RingOfIntegers.mapRingEquiv σ)⟩
