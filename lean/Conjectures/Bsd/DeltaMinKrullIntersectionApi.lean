import Mathlib

theorem Conjectures.Bsd.DeltaMinKrullIntersectionApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ((⨅ n : ℕ, Δmin ^ n) = ⊥ ↔ Δmin ≠ ⊤) ∧ ((⨅ n : ℕ, Δmin ^ n) = ⊤ ↔ Δmin = ⊤) ∧ (∀ x : NumberField.RingOfIntegers K, (∀ n : ℕ, x ∈ Δmin ^ n) ↔ x = 0 ∨ Δmin = ⊤) ∧ (∀ x : NumberField.RingOfIntegers K, x ≠ 0 → Δmin ≠ ⊤ → ∃ n : ℕ, x ∉ Δmin ^ n) ∧ (∀ (n : ℕ) (x : NumberField.RingOfIntegers K), x ∈ Δmin ^ n → (Ideal.absNorm Δmin) ^ n ∣ Int.natAbs (Algebra.norm ℤ x)) ∧ (∀ m : ℕ, (⨅ n : ℕ, Δmin ^ (n + m)) = (⨅ n : ℕ, Δmin ^ n)) ∧ ∀ n : ℕ, (⨅ n : ℕ, Δmin ^ n) ≤ Δmin ^ n) := by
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
  have hge2 : Δmin ≠ ⊤ → 2 ≤ Ideal.absNorm Δmin := by
    intro htop
    have h1 : Ideal.absNorm Δmin ≠ 1 :=
      fun h => htop (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have hdvd : ∀ (n : ℕ) (x : NumberField.RingOfIntegers K), x ∈ Δmin ^ n →
      (Ideal.absNorm Δmin) ^ n ∣ Int.natAbs (Algebra.norm ℤ x) := by
    intro n x hx
    have hle : Ideal.span {x} ≤ Δmin ^ n :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have h := map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
    rwa [map_pow, Ideal.absNorm_span_singleton] at h
  have hinf_top : Δmin = ⊤ → (⨅ n : ℕ, Δmin ^ n) = ⊤ := by
    intro h
    simp [h]
  have hinf_bot : Δmin ≠ ⊤ → (⨅ n : ℕ, Δmin ^ n) = ⊥ := by
    intro htop
    apply le_antisymm _ bot_le
    intro x hx
    have hxall : ∀ n : ℕ, x ∈ Δmin ^ n :=
      fun n => (iInf_le (fun n : ℕ => Δmin ^ n) n) hx
    by_contra hxbot
    have hx0 : x ≠ 0 := by
      intro h0
      apply hxbot
      rw [h0]
      exact Ideal.zero_mem ⊥
    set A := Int.natAbs (Algebra.norm ℤ x) with hA
    have hApos : 0 < A := by
      rw [hA]
      exact Int.natAbs_pos.mpr (fun h =>
        hx0 (by simpa using (Algebra.norm_eq_zero_iff (R := ℤ)).mp h))
    have hd := hdvd A x (hxall A)
    have hle1 : (Ideal.absNorm Δmin) ^ A ≤ A := Nat.le_of_dvd hApos hd
    have hle2 : 2 ^ A ≤ (Ideal.absNorm Δmin) ^ A :=
      Nat.pow_le_pow_left (hge2 htop) A
    have hlt : A < 2 ^ A := Nat.lt_two_pow_self
    omega
  have htb : (⊤ : Ideal (NumberField.RingOfIntegers K)) ≠ ⊥ := by
    intro h
    have h1 : (1 : NumberField.RingOfIntegers K) ∈ (⊥ : Ideal (NumberField.RingOfIntegers K)) := h ▸ Submodule.mem_top
    simpa using h1
  have htop_pow : ∀ n : ℕ, (⊤ : Ideal (NumberField.RingOfIntegers K)) ^ n = ⊤ := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Ideal.top_mul]
  have hbotiff : (⨅ n : ℕ, Δmin ^ n) = ⊥ ↔ Δmin ≠ ⊤ := by
    constructor
    · intro h htop
      rw [hinf_top htop] at h
      exact htb h
    · exact hinf_bot
  have htopiff : (⨅ n : ℕ, Δmin ^ n) = ⊤ ↔ Δmin = ⊤ := by
    constructor
    · intro h
      by_contra htop
      rw [hinf_bot htop] at h
      exact htb h.symm
    · exact hinf_top
  have hchar : ∀ x : NumberField.RingOfIntegers K, (∀ n : ℕ, x ∈ Δmin ^ n) ↔ x = 0 ∨ Δmin = ⊤ := by
    intro x
    constructor
    · intro hx
      by_cases htop : Δmin = ⊤
      · exact Or.inr htop
      · left
        have hxinf : x ∈ (⨅ n : ℕ, Δmin ^ n) := by
          rw [Submodule.mem_iInf]
          exact hx
        rw [hinf_bot htop] at hxinf
        simpa using hxinf
    · rintro (rfl | htop)
      · intro n
        exact Ideal.zero_mem _
      · intro n
        rw [htop, htop_pow n]
        exact Submodule.mem_top
  have hexit : ∀ x : NumberField.RingOfIntegers K, x ≠ 0 → Δmin ≠ ⊤ → ∃ n : ℕ, x ∉ Δmin ^ n := by
    intro x hx0 htop
    by_contra h
    push_neg at h
    rcases (hchar x).mp h with h0 | h1
    · exact hx0 h0
    · exact htop h1
  have hshift : ∀ m : ℕ, (⨅ n : ℕ, Δmin ^ (n + m)) = (⨅ n : ℕ, Δmin ^ n) := by
    intro m
    apply le_antisymm
    · apply le_iInf
      intro n
      calc (⨅ k : ℕ, Δmin ^ (k + m)) ≤ Δmin ^ (n + m) := iInf_le _ n
        _ = Δmin ^ n * Δmin ^ m := pow_add Δmin n m
        _ ≤ Δmin ^ n := Ideal.mul_le_left
    · apply le_iInf
      intro n
      exact iInf_le _ (n + m)
  have hle : ∀ n : ℕ, (⨅ k : ℕ, Δmin ^ k) ≤ Δmin ^ n :=
    fun n => iInf_le _ n
  exact ⟨hbot, hbotiff, htopiff, hchar, hexit, hdvd, hshift, hle⟩
