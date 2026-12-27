import Mathlib

theorem Conjectures.Goldbach.ShiftedPrimePairSieve566Certificate : (∀ (ε : ℝ) (N h p : ℕ), 0 < ε → 16 ≤ N → 0 < h → h < N → p ∈ (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h)) → (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (Real.log (N : ℝ)) ^ 2 → 0 < ε ∧ (11 / 2 : ℝ) < 283 / 50 ∧ (283 / 50 : ℝ) < 57 / 10 ∧ 0 < (283 / 50 : ℝ) + ε ∧ (283 / 50 : ℝ) < (283 / 50 : ℝ) + ε ∧ 16 ≤ N ∧ (16 : ℝ) ≤ (N : ℝ) ∧ 0 < (N : ℝ) ∧ 0 < Real.log (N : ℝ) ∧ 1 < Real.log (N : ℝ) ∧ 1 < (Real.log (N : ℝ)) ^ 2 ∧ 0 < (Real.log (N : ℝ)) ^ 2 ∧ 0 < h ∧ h < N ∧ h ≤ N ∧ (h : ℝ) < (N : ℝ) ∧ 0 < (h : ℝ) ∧ Nat.Prime p ∧ 2 ≤ p ∧ 0 < p ∧ p + h ≤ N ∧ p ≤ N ∧ p < N ∧ Nat.Prime (p + h) ∧ 2 ≤ p + h ∧ p < p + h ∧ h = (p + h) - p ∧ p ∈ (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h)) ∧ ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).Nonempty ∧ 1 ≤ ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card ∧ ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card ≤ N + 1 ∧ (1 : ℝ) ≤ (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ∧ 0 < (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ∧ (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ (N : ℝ) + 1 ∧ 1 ≤ ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ∧ 0 < ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ∧ (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 2 ^ (h.primeFactors.filter (fun q => 2 < q)).card ∧ (∀ q ∈ h.primeFactors.filter (fun q => 2 < q), Nat.Prime q ∧ q ∣ h ∧ 2 < q ∧ 3 ≤ q ∧ q ≤ h ∧ (1 : ℝ) ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) ∧ ((q : ℝ) - 1) / ((q : ℝ) - 2) ≤ 2) ∧ (∀ q : ℕ, Nat.Prime q → q ∣ h → 2 < q → q ∈ h.primeFactors.filter (fun q => 2 < q)) ∧ Nat.Coprime p h ∧ Nat.Coprime (p + h) h ∧ ¬ p ∣ h ∧ h % p ≠ 0 ∧ (Even h ∨ p = 2) ∧ 0 < (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ∧ (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (Real.log (N : ℝ)) ^ 2 ∧ 0 < ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (Real.log (N : ℝ)) ^ 2 ∧ (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧ (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧ (1 : ℝ) ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧ 0 < ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧ (∃ d : ℕ, p + h + d = N ∧ h ≤ d + h ∧ p + d ≤ N)) := by
  intro ε N h p hε hN16 hhpos hhN hpmem hbound
  obtain ⟨-, hpprime, hphN, hphprime⟩ := Finset.mem_filter.mp hpmem
  have hp2 : 2 ≤ p := hpprime.two_le
  have hA5 : (11 / 2 : ℝ) < 283 / 50 := by norm_num
  have hAlt : (283 / 50 : ℝ) < 57 / 10 := by norm_num
  have hApos : 0 < (283 / 50 : ℝ) + ε := by linarith
  have hAgt : (283 / 50 : ℝ) < (283 / 50 : ℝ) + ε := by linarith
  have hNR : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hNposR : 0 < (N : ℝ) := by linarith
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hexp : Real.exp 1 < (N : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hNR
  have hlog1 : 1 < Real.log (N : ℝ) := (Real.lt_log_iff_exp_lt hNposR).mpr hexp
  have hlogsq1 : 1 < (Real.log (N : ℝ)) ^ 2 := one_lt_pow₀ hlog1 (by norm_num)
  have hlogsqpos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
  have hhNle : h ≤ N := le_of_lt hhN
  have hhR : (h : ℝ) < (N : ℝ) := by exact_mod_cast hhN
  have hhposR : 0 < (h : ℝ) := by exact_mod_cast hhpos
  have hppos : 0 < p := by omega
  have hpN : p ≤ N := by omega
  have hpNlt : p < N := by omega
  have hph2 : 2 ≤ p + h := hphprime.two_le
  have hpltph : p < p + h := by omega
  have hdiff : h = (p + h) - p := by omega
  have hpairsne : ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).Nonempty := ⟨p, hpmem⟩
  have hcard1 : 1 ≤ ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card := Finset.card_pos.mpr hpairsne
  have hcardle : ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card ≤ N + 1 := by
    calc ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = N + 1 := Finset.card_range (N + 1)
  have hcardR1 : (1 : ℝ) ≤ (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) := by exact_mod_cast hcard1
  have hcardRpos : 0 < (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) := by linarith
  have hcardRle : (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ (N : ℝ) + 1 := by
    have h1 : (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hcardle
    push_cast at h1
    linarith
  have hfactor : ∀ q ∈ h.primeFactors.filter (fun q => 2 < q), Nat.Prime q ∧ q ∣ h ∧ 2 < q ∧ 3 ≤ q ∧ q ≤ h ∧
      (1 : ℝ) ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) ∧ ((q : ℝ) - 1) / ((q : ℝ) - 2) ≤ 2 := by
    intro q hq
    obtain ⟨hqpf, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hqpf
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hqden : (0 : ℝ) < (q : ℝ) - 2 := by linarith
    refine ⟨hqprime, hqdvd, hq2, hq2, Nat.le_of_dvd hhpos hqdvd, ?_, ?_⟩
    · rw [le_div_iff₀ hqden]
      linarith
    · rw [div_le_iff₀ hqden]
      linarith
  have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), (∀ q ∈ s, 0 ≤ f q) →
      (∀ q ∈ s, f q ≤ g q) → ∏ q ∈ s, f q ≤ ∏ q ∈ s, g q := by
    intro s
    induction s using Finset.induction with
    | empty => intro f g hf hfg; simp
    | insert a s ha ih =>
        intro f g hf hfg
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih f g (fun q hq => hf q (Finset.mem_insert_of_mem hq))
            (fun q hq => hfg q (Finset.mem_insert_of_mem hq)))
          (Finset.prod_nonneg (fun q hq => hf q (Finset.mem_insert_of_mem hq)))
          (le_trans (hf a (Finset.mem_insert_self a s))
            (hfg a (Finset.mem_insert_self a s)))
  have hLF1 : 1 ≤ ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc (1 : ℝ) = ∏ q ∈ h.primeFactors.filter (fun q => 2 < q), (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          hprod_mono _ _ _ (fun q hq => zero_le_one)
            (fun q hq => (hfactor q hq).2.2.2.2.2.1)
  have hLFpos : 0 < ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := lt_of_lt_of_le one_pos hLF1
  have hLFle : (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 2 ^ (h.primeFactors.filter (fun q => 2 < q)).card := by
    calc (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ ∏ q ∈ h.primeFactors.filter (fun q => 2 < q), (2 : ℝ) :=
          hprod_mono _ _ _
            (fun q hq => le_trans zero_le_one (hfactor q hq).2.2.2.2.2.1)
            (fun q hq => (hfactor q hq).2.2.2.2.2.2)
      _ = 2 ^ (h.primeFactors.filter (fun q => 2 < q)).card := Finset.prod_const 2
  have hmemiff : ∀ q : ℕ, Nat.Prime q → q ∣ h → 2 < q → q ∈ h.primeFactors.filter (fun q => 2 < q) := by
    intro q hqp hqd hq2
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, ne_of_gt hhpos⟩, hq2⟩
  have hnotdvd : ¬ p ∣ h := by
    intro hdvd
    have hdvd2 : p ∣ p + h := dvd_add (dvd_refl p) hdvd
    have heq : p + h = p := (hphprime.dvd_iff_eq (by omega)).mp hdvd2
    omega
  have hcop_ph : Nat.Coprime p h := hpprime.coprime_iff_not_dvd.mpr hnotdvd
  have hnotdvd2 : ¬ (p + h) ∣ h := by
    intro hdvd
    have hle : p + h ≤ h := Nat.le_of_dvd hhpos hdvd
    omega
  have hcop_phh : Nat.Coprime (p + h) h :=
    hphprime.coprime_iff_not_dvd.mpr hnotdvd2
  have hmodne : h % p ≠ 0 := fun hm => hnotdvd (Nat.dvd_of_mod_eq_zero hm)
  have hparity : Even h ∨ p = 2 := by
    by_cases hp2eq : p = 2
    · exact Or.inr hp2eq
    · left
      obtain ⟨a, ha⟩ := hpprime.odd_of_ne_two hp2eq
      obtain ⟨b, hb⟩ := hphprime.odd_of_ne_two (by omega)
      exact ⟨b - a, by omega⟩
  have hC0pos : 0 < (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    by_contra hc
    push_neg at hc
    have hnum_nonpos : ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hApos.le hc)
          (Nat.cast_nonneg N))
        hLFpos.le
    have hRHS_nonpos : ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (Real.log (N : ℝ)) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_nonpos hlogsqpos.le
    linarith
  have hRHSpos : 0 < ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (Real.log (N : ℝ)) ^ 2 := lt_of_lt_of_le hcardRpos hbound
  have hmul : (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    (le_div_iff₀ hlogsqpos).mp hbound
  have hcardNum : (((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h))).card : ℝ) ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    le_trans (le_mul_of_one_le_right hcardRpos.le hlogsq1.le) hmul
  have hNum1 : (1 : ℝ) ≤ ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := le_trans hcardR1 hcardNum
  have hNumpos : 0 < ((283 / 50 : ℝ) + ε) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (N : ℝ) * (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := lt_of_lt_of_le one_pos hNum1
  have hex : ∃ d : ℕ, p + h + d = N ∧ h ≤ d + h ∧ p + d ≤ N :=
    ⟨N - (p + h), Nat.add_sub_cancel' hphN, by omega, by omega⟩
  exact ⟨hε, hA5, hAlt, hApos, hAgt, hN16, hNR, hNposR, hlogpos, hlog1,
    hlogsq1, hlogsqpos, hhpos, hhN, hhNle, hhR, hhposR, hpprime, hp2, hppos,
    hphN, hpN, hpNlt, hphprime, hph2, hpltph, hdiff, hpmem, hpairsne, hcard1,
    hcardle, hcardR1, hcardRpos, hcardRle, hLF1, hLFpos, hLFle, hfactor,
    hmemiff, hcop_ph, hcop_phh, hnotdvd, hmodne, hparity, hC0pos, hbound,
    hRHSpos, hmul, hcardNum, hNum1, hNumpos, hex⟩
