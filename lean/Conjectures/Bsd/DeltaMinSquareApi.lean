import Mathlib

theorem Conjectures.Bsd.DeltaMinSquareApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ^ 2 ≠ ⊥ ∧ Δmin ^ 2 ≤ Δmin ∧ Ideal.absNorm (Δmin ^ 2) = (Ideal.absNorm Δmin) ^ 2 ∧ (Δmin ^ 2 = Δmin ↔ Δmin = ⊤) ∧ (Δmin ^ 2).radical = Δmin.radical ∧ (∃ x : NumberField.RingOfIntegers K, x ≠ 0 ∧ x ∈ Δmin ^ 2 ∧ Ideal.span {x} ≤ Δmin ^ 2 ∧ Ideal.span {x} ≠ ⊥) ∧ Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin ^ 2)) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hsqne : Δmin ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hsqbot : Δmin ^ 2 ≠ ⊥ := by simpa using hsqne
  have hle : Δmin ^ 2 ≤ Δmin := Ideal.pow_le_self (by norm_num)
  have hnorm : Ideal.absNorm (Δmin ^ 2) = (Ideal.absNorm Δmin) ^ 2 := map_pow Ideal.absNorm Δmin 2
  have hpos : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have heq : Δmin ^ 2 = Δmin ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have hn : (Ideal.absNorm Δmin) ^ 2 = Ideal.absNorm Δmin := by
        rw [← hnorm, h]
      have hmul : Ideal.absNorm Δmin * Ideal.absNorm Δmin = Ideal.absNorm Δmin * 1 := by
        rw [pow_two] at hn
        rw [hn, mul_one]
      have h1 : Ideal.absNorm Δmin = 1 := Nat.mul_left_cancel hpos hmul
      exact Ideal.absNorm_eq_one_iff.mp h1
    · intro h
      simp [h]
  have hrad : (Δmin ^ 2).radical = Δmin.radical := by
    apply le_antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, hle hn⟩
    · intro x hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨n * 2, ?_⟩
      rw [pow_mul, pow_two, pow_two]
      exact Ideal.mul_mem_mul hn hn
  have hex : ∃ x : NumberField.RingOfIntegers K, x ≠ 0 ∧ x ∈ Δmin ^ 2 ∧ Ideal.span {x} ≤ Δmin ^ 2 ∧ Ideal.span {x} ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ : ∃ x : NumberField.RingOfIntegers K, x ∈ Δmin ^ 2 ∧ x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hsqbot (eq_bot_iff.mpr (fun y hy => by simp [h y hy]))
    exact ⟨x, hx0, hx, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx), fun hsp => hx0 (Ideal.span_singleton_eq_bot.mp hsp)⟩
  have hfin : Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin ^ 2) :=
    Module.Finite.of_surjective (Δmin ^ 2).mkQ (Submodule.mkQ_surjective (Δmin ^ 2))
  exact ⟨hsqbot, hle, hnorm, heq, hrad, hex, hfin⟩
