import Mathlib

theorem Conjectures.Bsd.DeltaMinPrimaryDecompositionApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ ∃ (s : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (e : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℕ), (∀ v ∈ s, 0 < e v) ∧ (∀ v ∈ s, e v = (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ∧ Δmin = ⨅ v ∈ s, v.asIdeal ^ e v ∧ (∀ v ∈ s, (v.asIdeal ^ e v).IsPrimary ∧ (v.asIdeal ^ e v).radical = v.asIdeal ∧ v.asIdeal ^ e v ≠ ⊥ ∧ v.asIdeal ^ e v ≠ ⊤ ∧ Δmin ≤ v.asIdeal ^ e v ∧ v.asIdeal.IsPrime ∧ v.asIdeal ≠ ⊥ ∧ v.asIdeal.IsMaximal ∧ 2 ≤ (v.asIdeal ^ e v).absNorm) ∧ (∀ v ∈ s, ∀ w ∈ s, (v.asIdeal ^ e v).radical = (w.asIdeal ^ e w).radical → v = w) ∧ (∀ v ∈ s, Δmin < ⨅ w ∈ s, ⨅ _ : w ≠ v, w.asIdeal ^ e w) ∧ (s = ∅ ↔ Δmin = ⊤) ∧ (∀ p : Ideal (NumberField.RingOfIntegers K), p.IsPrime → p ≠ ⊥ → (Δmin ≤ p ↔ ∃ v ∈ s, v.asIdeal = p)) ∧ Δmin.absNorm = ∏ v ∈ s, (v.asIdeal ^ e v).absNorm) := by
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
  have hmax : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal.IsMaximal :=
    fun v => v.isPrime.isMaximal v.ne_bot
  have hext : ∀ v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal = w.asIdeal → v = w := by
    intro v w h
    obtain ⟨p, hp, hp0⟩ := v
    obtain ⟨q, hq, hq0⟩ := w
    simp only [] at h
    subst h
    rfl
  have hcop1 : ∀ v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v ≠ w → IsCoprime v.asIdeal w.asIdeal := by
    intro v w hvw
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra htop
    have heq := (hmax v).eq_of_le htop le_sup_left
    have hwle : w.asIdeal ≤ v.asIdeal := by
      have h1 : w.asIdeal ≤ v.asIdeal ⊔ w.asIdeal := le_sup_right
      rw [← heq] at h1
      exact h1
    have hEqIdeal : w.asIdeal = v.asIdeal :=
      (hmax w).eq_of_le (hmax v).ne_top hwle
    exact hvw (hext v w hEqIdeal.symm)
  have hcopPow : ∀ v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v ≠ w →
      IsCoprime (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat) :=
    fun v w hvw => (hcop1 v w hvw).pow
  obtain ⟨s, hsprod, hspos⟩ : ∃ s : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
      Δmin = ∏ v ∈ s, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ∧ ∀ v ∈ s, 0 < (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
    by_cases hsupp :
        (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).Finite
    · refine ⟨hsupp.toFinset, ?_, ?_⟩
      · exact finprod_eq_prod_of_mulSupport_subset _
          (fun v hv => hsupp.mem_toFinset.mpr hv)
      · intro v hv
        have hv' : v ∈ Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat :=
          hsupp.mem_toFinset.mp hv
        rw [Function.mem_mulSupport] at hv'
        rcases Nat.eq_zero_or_pos ((-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) with h0 | hpos
        · rw [h0, pow_zero] at hv'
          exact absurd rfl hv'
        · exact hpos
    · refine ⟨∅, ?_, fun v hv => absurd hv (Finset.notMem_empty v)⟩
      rw [Finset.prod_empty]
      exact finprod_of_infinite_mulSupport hsupp
  have hprodInf : ∀ t : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
      (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
        IsCoprime (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat)) →
      (∏ v ∈ t, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) = ⨅ v ∈ t, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      simp [Ideal.one_eq_top]
    | @insert a t ha ih =>
      intro hcop
      have hcopProd : IsCoprime (a.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (a.adicCompletionIntegers K)).valuation (a.adicCompletion K) ((E.baseChange (a.adicCompletion K)).minimal (a.adicCompletionIntegers K)).Δ)).toNat)
          (∏ v ∈ t, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) :=
        IsCoprime.prod_right (fun v hv =>
          hcop a (Finset.mem_insert_self a t) v (Finset.mem_insert_of_mem hv)
            (fun h => ha (h ▸ hv)))
      rw [Finset.prod_insert ha, Ideal.mul_eq_inf_of_isCoprime hcopProd,
        ih (fun v hv w hw => hcop v (Finset.mem_insert_of_mem hv) w
          (Finset.mem_insert_of_mem hw)), Finset.iInf_insert]
  have hinf : Δmin = ⨅ v ∈ s, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
    rw [hsprod]
    exact hprodInf s (fun v _ w _ hvw => hcopPow v w hvw)
  have hdvd : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal ∣ Δmin ↔ v ∈ s := by
    intro v
    constructor
    · intro hd
      rw [hsprod] at hd
      have hprime : Prime v.asIdeal :=
        Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨w, hw, hdw⟩ := hprime.exists_mem_finset_dvd hd
      have hdvw : v.asIdeal ∣ w.asIdeal := hprime.dvd_of_dvd_pow hdw
      have hwle : w.asIdeal ≤ v.asIdeal := Ideal.dvd_iff_le.mp hdvw
      have hEqIdeal : w.asIdeal = v.asIdeal :=
        (hmax w).eq_of_le (hmax v).ne_top hwle
      have hvw : v = w := hext v w hEqIdeal.symm
      exact hvw ▸ hw
    · intro hv
      rw [hsprod]
      exact dvd_trans (dvd_pow_self v.asIdeal (Nat.pos_iff_ne_zero.mp (hspos v hv)))
        (Finset.dvd_prod_of_mem _ hv)
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have habs : 0 < Δmin.absNorm := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hbot
  have hcompAbs : ∀ v ∈ s, 2 ≤ (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm := by
    intro v hv
    rw [map_pow]
    have h2 : 2 ≤ v.asIdeal.absNorm := by
      have hpos2 : 0 < v.asIdeal.absNorm := by
        rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
        exact v.ne_bot
      by_contra hlt
      push_neg at hlt
      have h1 : v.asIdeal.absNorm = 1 := by omega
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    calc 2 ≤ 2 ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (hspos v hv)) 2
    _ ≤ v.asIdeal.absNorm ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := Nat.pow_le_pow_left h2 _
  have hcomp : ∀ v ∈ s, (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).IsPrimary ∧ (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).radical = v.asIdeal ∧
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊥ ∧ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊤ ∧ Δmin ≤ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ∧ v.asIdeal.IsPrime ∧
      v.asIdeal ≠ ⊥ ∧ v.asIdeal.IsMaximal ∧ 2 ≤ (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm := by
    intro v hv
    have hbotpow : v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊥ := by
      have h1 : v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0 := pow_ne_zero _ (by simpa using v.ne_bot)
      simpa using h1
    have htop : v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊤ := by
      intro htop
      have h2 := hcompAbs v hv
      rw [htop] at h2
      simp at h2
    have hle : Δmin ≤ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
      rw [hinf]
      exact iInf₂_le v hv
    exact ⟨Ideal.isPrimary_of_isMaximal_radical (by rw [Ideal.radical_pow _ (Nat.pos_iff_ne_zero.mp (hspos v hv)), v.isPrime.radical]; exact hmax v), by rw [Ideal.radical_pow _ (Nat.pos_iff_ne_zero.mp (hspos v hv)), v.isPrime.radical],
      hbotpow, htop, hle, v.isPrime, v.ne_bot, hmax v, hcompAbs v hv⟩
  have hradEq : ∀ v ∈ s, ∀ w ∈ s, (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).radical = (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat).radical → v = w := by
    intro v hv w hw h
    rw [(hcomp v hv).2.1, (hcomp w hw).2.1] at h
    exact hext v w h
  have habsprod : Δmin.absNorm = ∏ v ∈ s, (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm := by
    rw [hsprod]
    exact map_prod Ideal.absNorm _ s
  have hirred : ∀ v ∈ s, Δmin < ⨅ w ∈ s, ⨅ _ : w ≠ v, w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat := by
    intro v hv
    refine lt_of_le_of_ne ?_ ?_
    · apply le_iInf₂
      intro w hw
      apply le_iInf
      intro _
      rw [hinf]
      exact iInf₂_le w hw
    · intro heq
      have herase : (⨅ w ∈ s, ⨅ _ : w ≠ v, w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat) = ∏ w ∈ s.erase v, w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat := by
        rw [hprodInf (s.erase v) (fun a _ b _ hab => hcopPow a b hab)]
        apply le_antisymm
        · apply le_iInf₂
          intro w hw
          exact (iInf₂_le w (Finset.mem_of_mem_erase hw)).trans
            (iInf_le _ (Finset.ne_of_mem_erase hw))
        · apply le_iInf₂
          intro w hw
          apply le_iInf
          intro hne2
          exact iInf₂_le w (Finset.mem_erase.mpr ⟨hne2, hw⟩)
      have hnormEq : Δmin.absNorm = ∏ w ∈ s.erase v, (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat).absNorm := by
        rw [heq, herase]
        exact map_prod Ideal.absNorm _ (s.erase v)
      have hsplit : (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm * (∏ w ∈ s.erase v, (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat).absNorm) =
          ∏ w ∈ s, (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat).absNorm := Finset.mul_prod_erase s (fun w => (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat).absNorm) hv
      have hpos : 0 < ∏ w ∈ s.erase v, (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat).absNorm :=
        Finset.prod_pos (fun w hw => by
          have h2 := hcompAbs w (Finset.mem_of_mem_erase hw)
          omega)
      have h2 := hcompAbs v hv
      rw [habsprod, ← hsplit] at hnormEq
      nlinarith [hnormEq, hpos, h2]
  have hempty : s = ∅ ↔ Δmin = ⊤ := by
    constructor
    · intro h
      rw [h, Finset.prod_empty] at hsprod
      rw [hsprod]
      exact Ideal.one_eq_top
    · intro htop
      by_contra hne2
      obtain ⟨v, hv⟩ := Finset.nonempty_of_ne_empty hne2
      have hle := (hcomp v hv).2.2.2.2.1
      rw [htop] at hle
      exact (hcomp v hv).2.2.2.1 (top_unique hle)
  have hprimechar : ∀ p : Ideal (NumberField.RingOfIntegers K), p.IsPrime → p ≠ ⊥ →
      (Δmin ≤ p ↔ ∃ v ∈ s, v.asIdeal = p) := by
    intro p hp hp0
    constructor
    · intro hle
      obtain ⟨v, hvEq⟩ : ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal = p := ⟨⟨p, hp, hp0⟩, rfl⟩
      refine ⟨v, ?_, hvEq⟩
      rw [← hdvd v, hvEq]
      exact Ideal.dvd_iff_le.mpr hle
    · rintro ⟨v, hv, hvEq⟩
      rw [← hvEq]
      exact le_trans (hcomp v hv).2.2.2.2.1 (by obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hspos v hv)); rw [hk, pow_succ]; exact Ideal.mul_le_right)
  exact ⟨hbot, inferInstance, hcard, habs, s, fun v => (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat, hspos,
    fun v _ => rfl, hinf, hcomp, hradEq, hirred, hempty, hprimechar, habsprod⟩
