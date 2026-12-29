import Mathlib

theorem Conjectures.Bsd.DeltaMinTwoGeneratorsApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ (∀ a ∈ Δmin, a ≠ 0 → ∃ b ∈ Δmin, Δmin = Ideal.span {a, b} ∧ Δmin = Ideal.span {a} ⊔ Ideal.span {b} ∧ (Ideal.span {a} = Δmin ∨ b ∉ Ideal.span {a})) ∧ (∃ a b : NumberField.RingOfIntegers K, a ∈ Δmin ∧ b ∈ Δmin ∧ Δmin = Ideal.span {a, b}) ∧ (∃ s : Finset (NumberField.RingOfIntegers K), s.card ≤ 2 ∧ Δmin = Ideal.span ↑s) ∧ (∃ f : (Fin 2 → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] ↥Δmin, Function.Surjective f) ∧ ((∃ a : NumberField.RingOfIntegers K, Δmin = Ideal.span {a}) ↔ ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ b ∈ Δmin, ∃ c : NumberField.RingOfIntegers K, b = c * a)) := by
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
  have htwo : ∀ a ∈ Δmin, a ≠ 0 → ∃ b ∈ Δmin,
      Δmin = Ideal.span {a, b} ∧
      Δmin = Ideal.span {a} ⊔ Ideal.span {b} ∧
      (Ideal.span {a} = Δmin ∨ b ∉ Ideal.span {a}) := by
    intro a ha ha0
    obtain ⟨b, hb⟩ := IsDedekindDomain.exists_sup_span_eq
      (I := Ideal.span {a}) (J := Δmin) (by
        rw [Ideal.span_singleton_le_iff_mem]
        exact ha) (by
        simp [ha0])
    have hbmem : b ∈ Δmin := by
      have hle : Ideal.span {b} ≤ Δmin := by
        rw [← hb]
        exact le_sup_right
      exact hle (Ideal.subset_span rfl)
    have hpair : Δmin = Ideal.span {a, b} := by
      rw [← hb]
      simp [Ideal.span_insert]
    refine ⟨b, hbmem, hpair, hb.symm, ?_⟩
    by_cases hprin : Ideal.span {a} = Δmin
    · exact Or.inl hprin
    · refine Or.inr (fun hbspan => hprin ?_)
      rw [hpair]
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
      · rw [Ideal.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Ideal.subset_span rfl
        · exact hbspan
  obtain ⟨a₀, ha₀, ha₀0⟩ := (Submodule.ne_bot_iff Δmin).mp hbot
  obtain ⟨b₀, hb₀, hpair₀, -, -⟩ := htwo a₀ ha₀ ha₀0
  have hfinset : ∃ s : Finset (NumberField.RingOfIntegers K),
      s.card ≤ 2 ∧ Δmin = Ideal.span ↑s := by
    refine ⟨{a₀, b₀}, ?_, ?_⟩
    · exact (Finset.card_insert_le a₀ {b₀}).trans (by simp)
    · rw [hpair₀]
      simp
  have hpres : ∃ f : (Fin 2 → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] ↥Δmin,
      Function.Surjective f := by
    let f : (Fin 2 → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] ↥Δmin :=
      (LinearMap.proj 0).smulRight ⟨a₀, ha₀⟩ +
      (LinearMap.proj 1).smulRight ⟨b₀, hb₀⟩
    refine ⟨f, fun y => ?_⟩
    have hy : (y : NumberField.RingOfIntegers K) ∈ Ideal.span {a₀, b₀} := by
      rw [← hpair₀]
      exact y.2
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hy
    refine ⟨![u, v], ?_⟩
    apply Subtype.ext
    show u • a₀ + v • b₀ = (y : NumberField.RingOfIntegers K)
    rw [smul_eq_mul, smul_eq_mul]
    exact huv
  have hprin : (∃ a : NumberField.RingOfIntegers K, Δmin = Ideal.span {a}) ↔
      ∃ a ∈ Δmin, a ≠ 0 ∧ ∀ b ∈ Δmin,
        ∃ c : NumberField.RingOfIntegers K, b = c * a := by
    constructor
    · rintro ⟨a, ha⟩
      have hamem : a ∈ Δmin := by
        rw [ha]
        exact Ideal.subset_span rfl
      have ha0 : a ≠ 0 := by
        intro h0
        apply hbot
        rw [ha, h0]
        simp
      refine ⟨a, hamem, ha0, fun b hb => ?_⟩
      rw [ha] at hb
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
      exact ⟨c, hc.symm⟩
    · rintro ⟨a, ha, -, hdvd⟩
      refine ⟨a, le_antisymm (fun b hb => ?_) ?_⟩
      · obtain ⟨c, hc⟩ := hdvd b hb
        rw [Ideal.mem_span_singleton]
        exact ⟨c, by rw [hc, mul_comm]⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact ha
  exact ⟨hbot, inferInstance, hcard, habs, htwo,
    ⟨a₀, b₀, ha₀, hb₀, hpair₀⟩, hfinset, hpres, hprin⟩
