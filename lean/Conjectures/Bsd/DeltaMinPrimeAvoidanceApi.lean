import Mathlib

theorem Conjectures.Bsd.DeltaMinPrimeAvoidanceApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ (∀ s : Finset (Ideal (NumberField.RingOfIntegers K)), (∀ P ∈ s, P.IsPrime) → ∃ a ∈ Δmin, a ≠ 0 ∧ Ideal.span {a} ≤ Δmin ∧ ∀ P ∈ s, (a ∈ P ↔ Δmin ≤ P)) ∧ (∀ s : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ v ∈ s, (a ∈ v.asIdeal ↔ Δmin ≤ v.asIdeal)) ∧ (∀ s : Finset (Ideal (NumberField.RingOfIntegers K)), (∀ P ∈ s, P.IsPrime) → (∀ P ∈ s, ¬ Δmin ≤ P) → ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ P ∈ s, a ∉ P) ∧ (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → ¬ Δmin ≤ P → ∃ a ∈ Δmin, a ≠ 0 ∧ a ∉ P)) := by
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
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have habs : 0 < Δmin.absNorm := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hbot
  have avoid : ∀ s : Finset (Ideal (NumberField.RingOfIntegers K)),
      (∀ P ∈ s, P.IsPrime) →
      ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ P ∈ s, (a ∈ P ↔ Δmin ≤ P) := by
    intro s hs
    let t : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      insert ⊥ (s.filter (fun P => ¬ Δmin ≤ P))
    have ht : ∀ P ∈ t, P.IsPrime := by
      intro P hP
      simp only [t, Finset.mem_insert, Finset.mem_filter] at hP
      rcases hP with rfl | ⟨hPs, -⟩
      · exact Ideal.isPrime_bot
      · exact hs P hPs
    have hnot : ¬ (Δmin : Set (NumberField.RingOfIntegers K)) ⊆
        ⋃ P ∈ t, (P : Set (NumberField.RingOfIntegers K)) := by
      intro hsub
      obtain ⟨P, hPt, hIP⟩ := (Ideal.subset_union_prime ⊥ ⊥ (fun i hi _ _ => ht i hi)).mp hsub
      simp only [t, Finset.mem_insert, Finset.mem_filter] at hPt
      rcases hPt with rfl | ⟨-, hnotle⟩
      · exact hbot (le_bot_iff.mp hIP)
      · exact hnotle hIP
    obtain ⟨a, haI, haU⟩ : ∃ a ∈ Δmin,
        a ∉ ⋃ P ∈ t, (P : Set (NumberField.RingOfIntegers K)) := by
      by_contra h
      push Not at h
      exact hnot (fun x hx => h x hx)
    have ha0 : a ≠ 0 := by
      intro h0
      apply haU
      simp [t, h0]
    refine ⟨a, haI, ha0, fun P hPs => ⟨fun haP => ?_, fun hIP => hIP haI⟩⟩
    by_contra hnotle
    apply haU
    simp only [Set.mem_iUnion, Set.mem_iUnion]
    exact ⟨P, by simp [t, hPs, hnotle], haP⟩
  have havoid : ∀ s : Finset (Ideal (NumberField.RingOfIntegers K)),
      (∀ P ∈ s, P.IsPrime) →
      ∃ a ∈ Δmin, a ≠ 0 ∧ Ideal.span {a} ≤ Δmin ∧
        ∀ P ∈ s, (a ∈ P ↔ Δmin ≤ P) := by
    intro s hs
    obtain ⟨a, ha, ha0, hiff⟩ := avoid s hs
    exact ⟨a, ha, ha0, by
      rw [Ideal.span_singleton_le_iff_mem]
      exact ha, hiff⟩
  have hhos : ∀ s : Finset (IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K)),
      ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ v ∈ s, (a ∈ v.asIdeal ↔ Δmin ≤ v.asIdeal) := by
    intro s
    obtain ⟨a, ha, ha0, hiff⟩ := avoid
      (s.image IsDedekindDomain.HeightOneSpectrum.asIdeal) (by
        intro P hP
        simp only [Finset.mem_image] at hP
        obtain ⟨v, -, rfl⟩ := hP
        exact v.isPrime)
    refine ⟨a, ha, ha0, fun v hv => hiff v.asIdeal ?_⟩
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hsep : ∀ s : Finset (Ideal (NumberField.RingOfIntegers K)),
      (∀ P ∈ s, P.IsPrime) → (∀ P ∈ s, ¬ Δmin ≤ P) →
      ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ P ∈ s, a ∉ P := by
    intro s hs hle
    obtain ⟨a, ha, ha0, hiff⟩ := avoid s hs
    exact ⟨a, ha, ha0, fun P hPs haP => hle P hPs ((hiff P hPs).mp haP)⟩
  have hone : ∀ P : Ideal (NumberField.RingOfIntegers K),
      P.IsPrime → ¬ Δmin ≤ P → ∃ a ∈ Δmin, a ≠ 0 ∧ a ∉ P := by
    intro P hP hle
    obtain ⟨a, ha, ha0, hnotin⟩ := hsep {P} (by
      intro Q hQ
      simp only [Finset.mem_singleton] at hQ
      rw [hQ]
      exact hP) (by
      intro Q hQ
      simp only [Finset.mem_singleton] at hQ
      rw [hQ]
      exact hle)
    exact ⟨a, ha, ha0, hnotin P (Finset.mem_singleton_self P)⟩
  exact ⟨hbot, inferInstance, hcard, habs, havoid, hhos, hsep, hone⟩
