import Mathlib

theorem Conjectures.Goldbach.DynUltrashortRestrictedHitCertificate : ∀ X₀ X y w n p q : ℕ, X₀ ≤ X → 16 ≤ X → X ≤ y → y + w ≤ 2 * X → y ≤ n → n ≤ y + w → Even n → Nat.Prime p → Nat.Prime q → Nat.sqrt X ≤ p → p ≤ 2 * Nat.sqrt X → p + q = n → 16 ≤ X ∧ X ≤ y ∧ y ≤ n ∧ n ≤ y + w ∧ n ≤ 2 * X ∧ X ≤ n ∧ 16 ≤ n ∧ y ≤ 2 * X ∧ w ≤ X ∧ w ≤ y ∧ n - y ≤ w ∧ Nat.dist n y ≤ w ∧ Nat.dist n X ≤ X ∧ Even n ∧ n % 2 = 0 ∧ 2 ∣ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ 3 ≤ q ∧ Odd p ∧ Odd q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ ¬ 2 ∣ p ∧ ¬ 2 ∣ q ∧ 4 ≤ Nat.sqrt X ∧ Nat.sqrt X ≤ X ∧ (Nat.sqrt X) ^ 2 ≤ X ∧ X < (Nat.sqrt X + 1) ^ 2 ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧ (Nat.sqrt X) ^ 2 ≤ p ^ 2 ∧ p ^ 2 ≤ 4 * X ∧ X < (p + 1) ^ 2 ∧ p + q = n ∧ n - p = q ∧ n - q = p ∧ p < n ∧ q < n ∧ Nat.dist p n = q ∧ Nat.dist q n = p ∧ Nat.dist p q ≤ n ∧ p * q < n * n ∧ q ≤ 2 * X - Nat.sqrt X ∧ X ≤ q + 2 * Nat.sqrt X ∧ Even (p + q) ∧ (p + q) % 2 = 0 ∧ Nat.Coprime p 2 ∧ Nat.Coprime q 2 ∧ Nat.Coprime (p * q) 2 ∧ Nat.Coprime 2 p ∧ Nat.Coprime 2 q ∧ p.minFac = p ∧ q.minFac = q ∧ Nat.totient p = p - 1 ∧ Nat.totient q = q - 1 ∧ 0 < Nat.totient p ∧ 0 < Nat.totient q ∧ (∀ r : ℕ, Nat.Prime r → r ∣ p → r = p) ∧ (∀ r : ℕ, Nat.Prime r → r ∣ q → r = q) ∧ (∀ r : ℕ, Nat.Prime r → r ∣ p * q → r = p ∨ r = q) ∧ n ∈ Finset.Icc y (y + w) ∧ n ∈ Finset.Icc X (2 * X) ∧ p ∈ Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X) ∧ (Finset.Icc y (y + w)).card = w + 1 ∧ 0 < (Finset.Icc y (y + w)).card ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧ p + q = n) := by
  intro X₀ X y w n p q hX₀ hX16 hXy hyw hyn hnw hnEven hp hq hsp hp2s hpq
  have hn2X : n ≤ 2 * X := by omega
  have hXn : X ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hy2X : y ≤ 2 * X := by omega
  have hwX : w ≤ X := by omega
  have hwy : w ≤ y := by omega
  have hnyw : n - y ≤ w := by omega
  have hdistny : Nat.dist n y ≤ w := by
    rw [Nat.dist_eq_sub_of_le_right hyn]
    omega
  have hdistnX : Nat.dist n X ≤ X := by
    rw [Nat.dist_eq_sub_of_le_right hXn]
    omega
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hnEven
  have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn2
  have hs4 : 4 ≤ Nat.sqrt X := by
    have h : Nat.sqrt 16 ≤ Nat.sqrt X := Nat.sqrt_le_sqrt hX16
    norm_num at h
    omega
  have hsX : Nat.sqrt X ≤ X := Nat.sqrt_le_self X
  have hs2X : (Nat.sqrt X) ^ 2 ≤ X := by
    have h := Nat.sqrt_le X
    nlinarith [h]
  have hXs1 : X < (Nat.sqrt X + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt X
    nlinarith [h]
  have hp4 : 4 ≤ p := by omega
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h2 | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hp5 : 5 ≤ p := by omega
  have hq2 : q % 2 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h2np : ¬ 2 ∣ p := by
    intro h
    obtain ⟨k, hk⟩ := h
    omega
  have h2nq : ¬ 2 ∣ q := by
    intro h
    obtain ⟨k, hk⟩ := h
    omega
  have hs2p2 : (Nat.sqrt X) ^ 2 ≤ p ^ 2 := by gcongr
  have hp24X : p ^ 2 ≤ 4 * X := by
    have h1 : p ^ 2 ≤ (2 * Nat.sqrt X) ^ 2 := by gcongr
    have h2 : (2 * Nat.sqrt X) ^ 2 = 4 * (Nat.sqrt X) ^ 2 := by ring
    omega
  have hXp1 : X < (p + 1) ^ 2 := by
    have h1 : (Nat.sqrt X + 1) ^ 2 ≤ (p + 1) ^ 2 := by gcongr
    omega
  have hnp : n - p = q := by omega
  have hnq : n - q = p := by omega
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have hdistpn : Nat.dist p n = q := by
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hdistqn : Nat.dist q n = p := by
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hdistpq : Nat.dist p q ≤ n := by
    rcases le_total p q with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  have hpqn : p * q < n * n := by
    calc p * q < n * q := by gcongr
    _ < n * n := by gcongr
  have hq2Xs : q ≤ 2 * X - Nat.sqrt X := by omega
  have hXq2s : X ≤ q + 2 * Nat.sqrt X := by omega
  have hevenpq : Even (p + q) := by rw [hpq]; exact hnEven
  have hpq2 : (p + q) % 2 = 0 := by omega
  have hcop_p2 : Nat.Coprime p 2 :=
    (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hcop_q2 : Nat.Coprime q 2 :=
    (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have hcop_pq2 : Nat.Coprime (p * q) 2 :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_p2, hcop_q2⟩
  have hminp : p.minFac = p := hp.minFac_eq
  have hminq : q.minFac = q := hq.minFac_eq
  have htotp : Nat.totient p = p - 1 := Nat.totient_prime hp
  have htotq : Nat.totient q = q - 1 := Nat.totient_prime hq
  have htotppos : 0 < Nat.totient p := by omega
  have htotqpos : 0 < Nat.totient q := by omega
  have hdivp : ∀ r : ℕ, Nat.Prime r → r ∣ p → r = p := by
    intro r hr hrp
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
  have hdivq : ∀ r : ℕ, Nat.Prime r → r ∣ q → r = q := by
    intro r hr hrq
    exact (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
  have hdivpq : ∀ r : ℕ, Nat.Prime r → r ∣ p * q → r = p ∨ r = q := by
    intro r hr hrpq
    rcases (hr.dvd_mul).mp hrpq with h | h
    · exact Or.inl (hdivp r hr h)
    · exact Or.inr (hdivq r hr h)
  have hmemIcc : n ∈ Finset.Icc y (y + w) :=
    Finset.mem_Icc.mpr ⟨hyn, hnw⟩
  have hmemIccX : n ∈ Finset.Icc X (2 * X) :=
    Finset.mem_Icc.mpr ⟨hXn, hn2X⟩
  have hmemp : p ∈ Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X) :=
    Finset.mem_Icc.mpr ⟨hsp, hp2s⟩
  have hcardIcc : (Finset.Icc y (y + w)).card = w + 1 := by
    rw [Nat.card_Icc]
    omega
  have hcardpos : 0 < (Finset.Icc y (y + w)).card := by omega
  have hexists : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧
      p ≤ 2 * Nat.sqrt X ∧ p + q = n :=
    ⟨p, q, hp, hq, hsp, hp2s, hpq⟩
  exact ⟨hX16, hXy, hyn, hnw, hn2X, hXn, hn16, hy2X, hwX, hwy, hnyw, hdistny, hdistnX, hnEven, hn2, h2n, hp, hq, hp5, hq3, hpodd, hqodd, hp2, hq2, h2np, h2nq, hs4, hsX, hs2X, hXs1, hsp, hp2s, hs2p2, hp24X, hXp1, hpq, hnp, hnq, hpn, hqn, hdistpn, hdistqn, hdistpq, hpqn, hq2Xs, hXq2s, hevenpq, hpq2, hcop_p2, hcop_q2, hcop_pq2, hcop_p2.symm, hcop_q2.symm, hminp, hminq, htotp, htotq, htotppos, htotqpos, hdivp, hdivq, hdivpq, hmemIcc, hmemIccX, hmemp, hcardIcc, hcardpos, hexists⟩
