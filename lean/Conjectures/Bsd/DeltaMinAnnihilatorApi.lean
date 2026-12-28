import Mathlib

theorem Conjectures.Bsd.DeltaMinAnnihilatorApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Module.annihilator (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin ∧ Δmin ≠ ⊥ ∧ (∀ x : NumberField.RingOfIntegers K, (∀ q : NumberField.RingOfIntegers K ⧸ Δmin, x • q = 0) ↔ x ∈ Δmin) ∧ (Module.annihilator (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = ⊤ ↔ Δmin = ⊤) ∧ (∃ x : NumberField.RingOfIntegers K, x ≠ 0 ∧ x ∈ Δmin ∧ Ideal.span {x} ≤ Δmin ∧ Ideal.span {x} ≠ ⊥) ∧ Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) := by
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
  have hchar : ∀ x : NumberField.RingOfIntegers K, (∀ q : NumberField.RingOfIntegers K ⧸ Δmin, x • q = 0) ↔ x ∈ Δmin := by
    intro x
    constructor
    · intro h
      have h1 := h (Δmin.mkQ 1)
      rw [← map_smul, smul_eq_mul, mul_one] at h1
      rw [Submodule.mkQ_apply] at h1
      exact (Submodule.Quotient.mk_eq_zero Δmin).mp h1
    · intro hx q
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective Δmin q
      have hxy : x * y ∈ Δmin := by
        have hmem := Δmin.smul_mem y hx
        rwa [smul_eq_mul, mul_comm] at hmem
      have hzero : Δmin.mkQ (x * y) = 0 := by
        rw [Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero Δmin).mpr hxy
      rw [← map_smul, smul_eq_mul]
      exact hzero
  have hann : Module.annihilator (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin := by
    ext x
    rw [Module.mem_annihilator]
    exact hchar x
  have htop : Module.annihilator (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = ⊤ ↔ Δmin = ⊤ := by
    rw [hann]
  have hex : ∃ x : NumberField.RingOfIntegers K, x ≠ 0 ∧ x ∈ Δmin ∧ Ideal.span {x} ≤ Δmin ∧ Ideal.span {x} ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ : ∃ x : NumberField.RingOfIntegers K, x ∈ Δmin ∧ x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hbot (eq_bot_iff.mpr (fun y hy => by simp [h y hy]))
    exact ⟨x, hx0, hx, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx), fun hsp => hx0 (Ideal.span_singleton_eq_bot.mp hsp)⟩
  have hfin : Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) :=
    Module.Finite.of_surjective Δmin.mkQ (Submodule.mkQ_surjective Δmin)
  exact ⟨hann, hbot, hchar, htop, hex, hfin⟩
