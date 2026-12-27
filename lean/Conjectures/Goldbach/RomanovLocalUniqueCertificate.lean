import Mathlib

theorem Conjectures.Goldbach.RomanovLocalUniqueCertificate : ∀ T X H n : ℕ, T ≤ X → 16 ≤ X → X ≤ H ^ 2 → H ≤ X → X ≤ n → n < X + H → Odd n → ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card = 1 → T ≤ X ∧ 16 ≤ X ∧ X ≤ H ^ 2 ∧ H ≤ X ∧ 4 ≤ H ∧ 0 < H ∧ X ≤ n ∧ n < X + H ∧ n < 2 * X ∧ n - X < H ∧ Nat.dist n X < H ∧ H ≤ n ∧ 16 ≤ n ∧ Odd n ∧ n % 2 = 1 ∧ ¬ 2 ∣ n ∧ Nat.Coprime n 2 ∧ Nat.Coprime 2 n ∧ 4 ≤ Nat.sqrt X ∧ Nat.sqrt X ≤ H ∧ (Nat.sqrt X) ^ 2 ≤ X ∧ X < (Nat.sqrt X + 1) ^ 2 ∧ Nat.sqrt X ≤ X ∧ 4 ≤ Nat.log 2 n ∧ 1 ≤ Nat.log 2 n ∧ 2 ^ (Nat.log 2 n) ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) ∧ Nat.log 2 n < n ∧ ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card = 1 ∧ 0 < ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card ∧ ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).Nonempty ∧ n ∈ Finset.Ico X (X + H) ∧ (Finset.Ico X (X + H)).card = H ∧ 0 < (Finset.Ico X (X + H)).card ∧ n ∈ (Finset.Ico X (X + H)).filter (fun m => Odd m ∧ ((Finset.Icc 1 (Nat.log 2 m)).filter (fun e => Nat.Prime (m - 2 ^ e))).card = 1) ∧ Nat.Prime n.minFac ∧ n.minFac ∣ n ∧ 3 ≤ n.minFac ∧ Odd n.minFac ∧ n.minFac % 2 = 1 ∧ 0 < Nat.totient n ∧ (∃ e : ℕ, 1 ≤ e ∧ e ≤ Nat.log 2 n ∧ e ∈ Finset.Icc 1 (Nat.log 2 n) ∧ e ∈ ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))) ∧ ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))) = {e} ∧ Nat.Prime (n - 2 ^ e) ∧ 2 ≤ 2 ^ e ∧ Even (2 ^ e) ∧ 2 ∣ 2 ^ e ∧ (2 ^ e) % 2 = 0 ∧ 2 ^ e < n ∧ 2 ^ e ≤ n - 3 ∧ (n - 2 ^ e) + 2 ^ e = n ∧ 2 ^ e + (n - 2 ^ e) = n ∧ Odd (n - 2 ^ e) ∧ 3 ≤ (n - 2 ^ e) ∧ (n - 2 ^ e) < n ∧ (n - 2 ^ e) % 2 = 1 ∧ ¬ 2 ∣ (n - 2 ^ e) ∧ Nat.Coprime (n - 2 ^ e) 2 ∧ (n - 2 ^ e).minFac = (n - 2 ^ e) ∧ Nat.totient (n - 2 ^ e) = (n - 2 ^ e) - 1 ∧ 0 < Nat.totient (n - 2 ^ e) ∧ Nat.dist (n - 2 ^ e) n = 2 ^ e ∧ Nat.dist n (n - 2 ^ e) = 2 ^ e ∧ (∀ f : ℕ, 1 ≤ f → f ≤ Nat.log 2 n → Nat.Prime (n - 2 ^ f) → f = e) ∧ (∀ f : ℕ, f ≠ e → 1 ≤ f → f ≤ Nat.log 2 n → ¬ Nat.Prime (n - 2 ^ f)) ∧ (∀ r : ℕ, Nat.Prime r → r ∣ (n - 2 ^ e) → r = (n - 2 ^ e)) ∧ e < n ∧ 2 ^ e ≤ 2 ^ (Nat.log 2 n) ∧ (∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p + 2 ^ e = n)) := by
  intro T X H n hTX hX16 hXH2 hHX hXn hnXH hnOdd hR
  have hn16 : 16 ≤ n := by omega
  have hH4 : 4 ≤ H := by
    by_contra h
    push_neg at h
    have h9 : H ^ 2 ≤ 9 := by
      have := Nat.pow_le_pow_left (by omega : H ≤ 3) 2
      norm_num at this
      exact this
    omega
  have hHpos : 0 < H := by omega
  have hn2X : n < 2 * X := by omega
  have hnXH' : n - X < H := by omega
  have hdistnX : Nat.dist n X < H := by
    rw [Nat.dist_eq_sub_of_le_right hXn]
    omega
  have hHn : H ≤ n := by omega
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hnOdd
  have h2nn : ¬ 2 ∣ n := by
    intro h
    obtain ⟨k, hk⟩ := h
    omega
  have hcop_n2 : Nat.Coprime n 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2nn
  have hs4 : 4 ≤ Nat.sqrt X := by
    have h : Nat.sqrt 16 ≤ Nat.sqrt X := Nat.sqrt_le_sqrt hX16
    norm_num at h
    omega
  have hs2X : (Nat.sqrt X) ^ 2 ≤ X := by
    have h := Nat.sqrt_le X
    nlinarith [h]
  have hXs1 : X < (Nat.sqrt X + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt X
    nlinarith [h]
  have hsH : Nat.sqrt X ≤ H := by
    by_contra h
    push_neg at h
    have h1 : (H + 1) ^ 2 ≤ (Nat.sqrt X) ^ 2 := by gcongr <;> omega
    nlinarith [h1, hs2X, hXH2]
  have hsX : Nat.sqrt X ≤ X := Nat.sqrt_le_self X
  have hlog4 : 4 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlog1 : 1 ≤ Nat.log 2 n := by omega
  have hpowlog : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnpowlog : n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) n
  have hlogn : Nat.log 2 n < n :=
    lt_of_lt_of_le Nat.lt_two_pow_self hpowlog
  have hRpos : 0 < ((Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e))).card := by omega
  have hRne : ((Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e))).Nonempty := Finset.card_pos.mp hRpos
  have hmemIco : n ∈ Finset.Ico X (X + H) :=
    Finset.mem_Ico.mpr ⟨hXn, hnXH⟩
  have hcardIco : (Finset.Ico X (X + H)).card = H := by
    rw [Nat.card_Ico]
    omega
  have hcardIcoPos : 0 < (Finset.Ico X (X + H)).card := by omega
  have hmemMother : n ∈ (Finset.Ico X (X + H)).filter
      (fun m => Odd m ∧ ((Finset.Icc 1 (Nat.log 2 m)).filter
        (fun e => Nat.Prime (m - 2 ^ e))).card = 1) :=
    Finset.mem_filter.mpr ⟨hmemIco, hnOdd, hR⟩
  have hminPrime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hminDvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hminNe2 : n.minFac ≠ 2 := by
    intro h
    rw [h] at hminDvd
    exact h2nn hminDvd
  have hmin3 : 3 ≤ n.minFac := by
    have := hminPrime.two_le
    omega
  have hminOdd : Odd n.minFac := by
    rcases hminPrime.eq_two_or_odd with h2 | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have hmin2 : n.minFac % 2 = 1 := Nat.odd_iff.mp hminOdd
  have htotnpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  obtain ⟨e, heF⟩ := Finset.card_eq_one.mp hR
  have heMem : e ∈ (Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e)) := by
    rw [heF]
    exact Finset.mem_singleton_self e
  rw [Finset.mem_filter] at heMem
  obtain ⟨heIcc, hp⟩ := heMem
  rw [Finset.mem_Icc] at heIcc
  obtain ⟨he1, heLog⟩ := heIcc
  have h2dvd : 2 ∣ 2 ^ e := by
    have h := pow_dvd_pow 2 he1
    simpa using h
  have h2dvd' := h2dvd
  obtain ⟨k, hk⟩ := h2dvd'
  have h2epos : 0 < 2 ^ e := pow_pos (by norm_num) e
  have h2e2 : 2 ≤ 2 ^ e := by omega
  have hp2le : 2 ≤ n - 2 ^ e := hp.two_le
  have h2en : 2 ^ e < n := by omega
  have hpsum : (n - 2 ^ e) + 2 ^ e = n := by omega
  have hpodd : Odd (n - 2 ^ e) := by
    have hmod : (n - 2 ^ e) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hmod
  have hpmod : (n - 2 ^ e) % 2 = 1 := Nat.odd_iff.mp hpodd
  have hp3 : 3 ≤ n - 2 ^ e := by omega
  have h2np : ¬ 2 ∣ (n - 2 ^ e) := by
    intro h
    obtain ⟨j, hj⟩ := h
    omega
  have hcop_p2 : Nat.Coprime (n - 2 ^ e) 2 :=
    (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have huniq : ∀ f : ℕ, 1 ≤ f → f ≤ Nat.log 2 n →
      Nat.Prime (n - 2 ^ f) → f = e := by
    intro f hf1 hfLog hfPrime
    have hfMem : f ∈ (Finset.Icc 1 (Nat.log 2 n)).filter
        (fun e => Nat.Prime (n - 2 ^ e)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf1, hfLog⟩, hfPrime⟩
    rw [heF] at hfMem
    exact Finset.mem_singleton.mp hfMem
  have hexists : ∃ e : ℕ, 1 ≤ e ∧ e ≤ Nat.log 2 n ∧
      e ∈ Finset.Icc 1 (Nat.log 2 n) ∧
      e ∈ (Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e)) ∧
      (Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e)) = {e} ∧
      Nat.Prime (n - 2 ^ e) ∧ 2 ≤ 2 ^ e ∧ Even (2 ^ e) ∧ 2 ∣ 2 ^ e ∧
      (2 ^ e) % 2 = 0 ∧ 2 ^ e < n ∧ 2 ^ e ≤ n - 3 ∧
      (n - 2 ^ e) + 2 ^ e = n ∧ 2 ^ e + (n - 2 ^ e) = n ∧
      Odd (n - 2 ^ e) ∧ 3 ≤ n - 2 ^ e ∧ n - 2 ^ e < n ∧
      (n - 2 ^ e) % 2 = 1 ∧ ¬ 2 ∣ (n - 2 ^ e) ∧
      Nat.Coprime (n - 2 ^ e) 2 ∧ (n - 2 ^ e).minFac = n - 2 ^ e ∧
      Nat.totient (n - 2 ^ e) = (n - 2 ^ e) - 1 ∧
      0 < Nat.totient (n - 2 ^ e) ∧
      Nat.dist (n - 2 ^ e) n = 2 ^ e ∧ Nat.dist n (n - 2 ^ e) = 2 ^ e ∧
      (∀ f : ℕ, 1 ≤ f → f ≤ Nat.log 2 n → Nat.Prime (n - 2 ^ f) → f = e) ∧
      (∀ f : ℕ, f ≠ e → 1 ≤ f → f ≤ Nat.log 2 n → ¬ Nat.Prime (n - 2 ^ f)) ∧
      (∀ r : ℕ, Nat.Prime r → r ∣ (n - 2 ^ e) → r = n - 2 ^ e) ∧
      e < n ∧ 2 ^ e ≤ 2 ^ (Nat.log 2 n) ∧
      (∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p + 2 ^ e = n) := by
    refine ⟨e, he1, heLog, Finset.mem_Icc.mpr ⟨he1, heLog⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, heLog⟩, hp⟩, heF, hp,
      h2e2, even_iff_two_dvd.mpr h2dvd, h2dvd, by omega, h2en, by omega,
      hpsum, by omega, hpodd, hp3, by omega, hpmod, h2np, hcop_p2,
      hp.minFac_eq, Nat.totient_prime hp, by
        rw [Nat.totient_prime hp]; omega,
      by rw [Nat.dist_eq_sub_of_le (by omega)]; omega,
      by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega,
      huniq,
      fun f hfe hf1 hfLog hfPrime => hfe (huniq f hf1 hfLog hfPrime),
      fun r hr hrp => (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp,
      by omega, pow_le_pow_right₀ (by norm_num) heLog,
      ⟨n - 2 ^ e, hp, hpodd, hpsum⟩⟩
  exact ⟨hTX, hX16, hXH2, hHX, hH4, hHpos, hXn, hnXH, hn2X, hnXH', hdistnX, hHn, hn16, hnOdd, hn2, h2nn, hcop_n2, hcop_n2.symm, hs4, hsH, hs2X, hXs1, hsX, hlog4, hlog1, hpowlog, hnpowlog, hlogn, hR, hRpos, hRne, hmemIco, hcardIco, hcardIcoPos, hmemMother, hminPrime, hminDvd, hmin3, hminOdd, hmin2, htotnpos, hexists⟩
