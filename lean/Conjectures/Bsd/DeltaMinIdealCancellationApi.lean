import Mathlib

theorem Conjectures.Bsd.DeltaMinIdealCancellationApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ (∀ J L : Ideal (NumberField.RingOfIntegers K), Δmin * J = Δmin * L ↔ J = L) ∧ (∀ J L : Ideal (NumberField.RingOfIntegers K), J * Δmin = L * Δmin ↔ J = L) ∧ (∀ J L : Ideal (NumberField.RingOfIntegers K), Δmin * J ≤ Δmin * L ↔ J ≤ L) ∧ (∃ J : Ideal (NumberField.RingOfIntegers K), ∃ x : NumberField.RingOfIntegers K, J ≠ ⊥ ∧ x ≠ 0 ∧ Δmin * J = Ideal.span {x} ∧ Ideal.absNorm Δmin * Ideal.absNorm J = Int.natAbs (Algebra.norm ℤ x)) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J → ∃ L : Ideal (NumberField.RingOfIntegers K), Δmin = J * L ∧ L ≠ ⊥ ∧ Ideal.absNorm Δmin = Ideal.absNorm J * Ideal.absNorm L ∧ (L = ⊤ ↔ J = Δmin)) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), (∃ L : Ideal (NumberField.RingOfIntegers K), J = Δmin * L) ↔ J ≤ Δmin) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin * J = ⊥ ↔ J = ⊥) ∧ ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin * J = ⊤ ↔ Δmin = ⊤ ∧ J = ⊤) := by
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
  have hpos : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hcancel : ∀ J L : Ideal (NumberField.RingOfIntegers K), Δmin * J = Δmin * L ↔ J = L :=
    fun J L => ⟨fun h => mul_left_cancel₀ hne h, fun h => by rw [h]⟩
  have hcancelr : ∀ J L : Ideal (NumberField.RingOfIntegers K), J * Δmin = L * Δmin ↔ J = L :=
    fun J L => ⟨fun h => mul_right_cancel₀ hne h, fun h => by rw [h]⟩
  have horder : ∀ J L : Ideal (NumberField.RingOfIntegers K), Δmin * J ≤ Δmin * L ↔ J ≤ L := by
    intro J L
    constructor
    · intro hle
      have hdvd : Δmin * L ∣ Δmin * J := Ideal.dvd_iff_le.mpr hle
      have hdvd2 : L ∣ J := (mul_dvd_mul_iff_left hne).mp hdvd
      exact Ideal.dvd_iff_le.mp hdvd2
    · intro hle
      obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
      exact Ideal.dvd_iff_le.mp ⟨C, by rw [hC, ← mul_assoc]⟩
  have hex : ∃ x : NumberField.RingOfIntegers K, x ∈ Δmin ∧ x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hbot
    apply le_antisymm _ bot_le
    intro x hx
    rw [h x hx]
    exact Ideal.zero_mem ⊥
  obtain ⟨x, hx, hx0⟩ := hex
  have hcomp : ∃ J : Ideal (NumberField.RingOfIntegers K), ∃ y : NumberField.RingOfIntegers K, J ≠ ⊥ ∧ y ≠ 0 ∧
      Δmin * J = Ideal.span {y} ∧
      Ideal.absNorm Δmin * Ideal.absNorm J = Int.natAbs (Algebra.norm ℤ y) := by
    have hle : Ideal.span {x} ≤ Δmin :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJbot : J ≠ ⊥ := by
      intro hJb
      apply hx0
      apply Ideal.span_singleton_eq_bot.mp
      rw [hJ, hJb]
      simp
    refine ⟨J, x, hJbot, hx0, hJ.symm, ?_⟩
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul]
  have hover : ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J → ∃ L : Ideal (NumberField.RingOfIntegers K),
      Δmin = J * L ∧ L ≠ ⊥ ∧
      Ideal.absNorm Δmin = Ideal.absNorm J * Ideal.absNorm L ∧
      (L = ⊤ ↔ J = Δmin) := by
    intro J hle
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
    have hLbot : L ≠ ⊥ := by
      intro hLb
      apply hbot
      rw [hL, hLb]
      simp
    have hnorm : Ideal.absNorm Δmin = Ideal.absNorm J * Ideal.absNorm L := by
      rw [hL, map_mul]
    have htop : L = ⊤ ↔ J = Δmin := by
      constructor
      · intro hLt
        rw [hL, hLt]
        simp
      · intro hJeq
        have hmul : J * L = J * ⊤ := by
          rw [← hL, hJeq]
          simp
        have hJne : J ≠ 0 := by
          intro hJ0
          apply hbot
          apply le_antisymm _ bot_le
          rw [hJ0] at hle
          simpa using hle
        have hcan := mul_left_cancel₀ hJne hmul
        simpa using hcan
    exact ⟨L, hL, hLbot, hnorm, htop⟩
  have hfactor : ∀ J : Ideal (NumberField.RingOfIntegers K), (∃ L : Ideal (NumberField.RingOfIntegers K), J = Δmin * L) ↔ J ≤ Δmin := by
    intro J
    constructor
    · rintro ⟨L, hL⟩
      rw [hL]
      exact Ideal.mul_le_left
    · intro hle
      exact Ideal.dvd_iff_le.mpr hle
  have hbotiff : ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin * J = ⊥ ↔ J = ⊥ := by
    intro J
    constructor
    · intro h
      have h2 : Δmin * J = Δmin * ⊥ := by rw [h]; simp
      exact (hcancel J ⊥).mp h2
    · intro h
      rw [h]
      simp
  have htopiff : ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin * J = ⊤ ↔ Δmin = ⊤ ∧ J = ⊤ := by
    intro J
    constructor
    · intro h
      have hnorm : Ideal.absNorm Δmin * Ideal.absNorm J = 1 := by
        have h2 := congrArg Ideal.absNorm h
        rwa [map_mul, Ideal.absNorm_top] at h2
      have h1 : Ideal.absNorm Δmin = 1 := Nat.eq_one_of_mul_eq_one_right hnorm
      have hJ1 : Ideal.absNorm J = 1 := Nat.eq_one_of_mul_eq_one_left hnorm
      exact ⟨Ideal.absNorm_eq_one_iff.mp h1, Ideal.absNorm_eq_one_iff.mp hJ1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
  exact ⟨hbot, hcancel, hcancelr, horder, hcomp, hover, hfactor, hbotiff, htopiff⟩
