import Mathlib

theorem Conjectures.Bsd.DeltaMinPowerStrictnessApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ (∀ n : ℕ, Δmin ^ n ≠ ⊥) ∧ (∀ n : ℕ, Ideal.absNorm (Δmin ^ n) = (Ideal.absNorm Δmin) ^ n) ∧ (Δmin ≠ ⊤ → ∀ n : ℕ, Δmin ^ (n + 1) < Δmin ^ n) ∧ (Δmin ≠ ⊤ → ∀ (n m : ℕ), n < m → Δmin ^ m < Δmin ^ n) ∧ (Δmin ≠ ⊤ → Function.Injective fun n : ℕ => Δmin ^ n) ∧ (Δmin ^ 2 = Δmin ↔ Δmin = ⊤) ∧ ∀ n : ℕ, Δmin ^ (n + 1) = ⊤ ↔ Δmin = ⊤) := by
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
  have hpow_bot : ∀ n : ℕ, Δmin ^ n ≠ ⊥ :=
    fun n => by simpa using pow_ne_zero n hne
  have hnorm_pow : ∀ n : ℕ, Ideal.absNorm (Δmin ^ n) = (Ideal.absNorm Δmin) ^ n :=
    fun n => map_pow Ideal.absNorm Δmin n
  have hstep_norm : Δmin ≠ ⊤ → ∀ n : ℕ,
      (Ideal.absNorm Δmin) ^ n < (Ideal.absNorm Δmin) ^ (n + 1) := by
    intro htop n
    rw [pow_succ]
    have h2 : (Ideal.absNorm Δmin) ^ n * 2 ≤
        (Ideal.absNorm Δmin) ^ n * Ideal.absNorm Δmin :=
      Nat.mul_le_mul_left _ (hge2 htop)
    have hp := pow_pos hpos n
    omega
  have hmono_le : ∀ (n m : ℕ), n ≤ m →
      (Ideal.absNorm Δmin) ^ n ≤ (Ideal.absNorm Δmin) ^ m := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.le.dest hnm
    rw [pow_add]
    exact Nat.le_mul_of_pos_right _ (pow_pos hpos k)
  have hlt_norm : Δmin ≠ ⊤ → ∀ (n m : ℕ), n < m →
      (Ideal.absNorm Δmin) ^ n < (Ideal.absNorm Δmin) ^ m := by
    intro htop n m hnm
    exact lt_of_lt_of_le (hstep_norm htop n) (hmono_le (n + 1) m hnm)
  have hle_pow : ∀ (n m : ℕ), n ≤ m → Δmin ^ m ≤ Δmin ^ n := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.le.dest hnm
    rw [pow_add]
    exact Ideal.mul_le_left
  have hstrict : Δmin ≠ ⊤ → ∀ (n m : ℕ), n < m → Δmin ^ m < Δmin ^ n := by
    intro htop n m hnm
    refine lt_of_le_of_ne (hle_pow n m (le_of_lt hnm)) (fun h => ?_)
    have hnorm : (Ideal.absNorm Δmin) ^ m = (Ideal.absNorm Δmin) ^ n := by
      rw [← hnorm_pow m, ← hnorm_pow n, h]
    have hlt := hlt_norm htop n m hnm
    omega
  have hstep : Δmin ≠ ⊤ → ∀ n : ℕ, Δmin ^ (n + 1) < Δmin ^ n :=
    fun htop n => hstrict htop n (n + 1) (Nat.lt_succ_self n)
  have hinj : Δmin ≠ ⊤ → Function.Injective fun n : ℕ => Δmin ^ n := by
    intro htop n m h
    simp only at h
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact absurd h (hstrict htop n m hlt).ne'
    · exact heq
    · exact absurd h.symm (hstrict htop m n hgt).ne'
  have htop_pow : ∀ n : ℕ, (⊤ : Ideal (NumberField.RingOfIntegers K)) ^ n = ⊤ := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Ideal.top_mul]
  have hidem : Δmin ^ 2 = Δmin ↔ Δmin = ⊤ := by
    constructor
    · intro h
      by_contra htop
      have hlt := hstep htop 1
      rw [show (1 : ℕ) + 1 = 2 from rfl, pow_one] at hlt
      exact absurd h hlt.ne
    · intro h
      rw [h, htop_pow 2]
  have hsucc_top : ∀ n : ℕ, Δmin ^ (n + 1) = ⊤ ↔ Δmin = ⊤ := by
    intro n
    constructor
    · intro h
      by_contra htop
      have hnorm : (Ideal.absNorm Δmin) ^ (n + 1) = 1 := by
        rw [← hnorm_pow (n + 1), h]
        simp
      have hle : Ideal.absNorm Δmin ≤ (Ideal.absNorm Δmin) ^ (n + 1) := by
        have h1 := hmono_le 1 (n + 1) (Nat.le_add_left 1 n)
        simpa using h1
      have h2 := hge2 htop
      omega
    · intro h
      rw [h, htop_pow (n + 1)]
  exact ⟨hbot, hpow_bot, hnorm_pow, hstep, hstrict, hinj, hidem, hsucc_top⟩
