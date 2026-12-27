import Mathlib

theorem Conjectures.Goldbach.WheelTwoShiftFloorCertificate : ∀ N₀ N W a : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N → a < W → Nat.Coprime a W → Nat.Coprime (N + W - a) W → 4096 ≤ N ∧ Even N ∧ N % 2 = 0 ∧ Even W ∧ W % 2 = 0 ∧ Squarefree W ∧ 2 ≤ W ∧ W < N ∧ W ^ 2 ≤ N ∧ W ^ 12 ≤ N ∧ (W ^ 6) ^ 2 ≤ N ∧ a < W ∧ 1 ≤ a ∧ a < N ∧ Odd a ∧ a % 2 = 1 ∧ ¬ 2 ∣ a ∧ 1 ≤ W - a ∧ W - a < W ∧ W - a < N ∧ Odd (W - a) ∧ (W - a) % 2 = 1 ∧ ¬ 2 ∣ W - a ∧ a + (W - a) = W ∧ Nat.dist a (W - a) ≤ W ∧ a * (W - a) < N ∧ a ^ 2 < N ∧ (W - a) ^ 2 < N ∧ a ^ 12 < N ∧ (W - a) ^ 12 < N ∧ N < N + W - a ∧ N + W - a < N + W ∧ N + W - a < 2 * N ∧ Odd (N + W - a) ∧ (N + W - a) % 2 = 1 ∧ ¬ 2 ∣ N + W - a ∧ a + (N + W - a) = N + W ∧ (N + W - a) - (W - a) = N ∧ Nat.dist (N + W - a) N = W - a ∧ a < N + W - a ∧ W - a < N + W - a ∧ Even (a + (N + W - a)) ∧ Even ((N + W - a) - a) ∧ Nat.Coprime a W ∧ Nat.Coprime W a ∧ Nat.Coprime (W - a) W ∧ Nat.Coprime W (W - a) ∧ Nat.Coprime a (W - a) ∧ Nat.Coprime (W - a) a ∧ Nat.Coprime (N + W - a) W ∧ Nat.Coprime W (N + W - a) ∧ Nat.Coprime (a * (W - a)) W ∧ Nat.Coprime (a * (N + W - a)) W ∧ Nat.Coprime ((W - a) * (N + W - a)) W ∧ Nat.Coprime (a * (W - a) * (N + W - a)) W ∧ (∀ p : ℕ, Nat.Prime p → p ∣ W → ¬ p ∣ a ∧ ¬ p ∣ W - a ∧ ¬ p ∣ N + W - a ∧ ¬ p ^ 2 ∣ W) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ a → Odd p ∧ 3 ≤ p ∧ ¬ p ∣ W) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ W - a → Odd p ∧ 3 ≤ p ∧ ¬ p ∣ W) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ N + W - a → Odd p ∧ 3 ≤ p ∧ ¬ p ∣ W) ∧ Nat.Prime (N + W - a).minFac ∧ Odd (N + W - a).minFac ∧ 3 ≤ (N + W - a).minFac ∧ (N + W - a).minFac % 2 = 1 ∧ (N + W - a).minFac ∣ N + W - a ∧ (N + W - a).minFac ≤ N + W - a ∧ ¬ (N + W - a).minFac ∣ W ∧ 0 < Nat.totient W ∧ Nat.totient W < W ∧ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W) ∧ 0 < ((Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W)).card := by
  intro N₀ N W a hN₀ hNeven hW2 hWeven hsq hW12 haW hcop hcopb
  have hn2 : N % 2 = 0 := Nat.even_iff.mp hNeven
  have hw2 : W % 2 = 0 := Nat.even_iff.mp hWeven
  have h2N : 2 ∣ N := Nat.dvd_of_mod_eq_zero hn2
  have h2W : 2 ∣ W := Nat.dvd_of_mod_eq_zero hw2
  have hN4096 : 4096 ≤ N := by
    have h : 2 ^ 12 ≤ W ^ 12 := Nat.pow_le_pow_left hW2 12
    norm_num at h
    omega
  have hW2N : W ^ 2 ≤ N := by
    have h : W ^ 2 ≤ W ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hW6 : (W ^ 6) ^ 2 ≤ N := by
    have h : (W ^ 6) ^ 2 = W ^ 12 := by ring
    omega
  have hWN : W < N := by
    have h : W < W ^ 2 := by
      calc W = W * 1 := by ring
      _ < W * W := by gcongr; omega
      _ = W ^ 2 := by ring
    omega
  have haodd : Odd a := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    have h21 : 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop h.two_dvd h2W
    omega
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp haodd
  have ha1 : 1 ≤ a := by omega
  have haN : a < N := lt_trans haW hWN
  have h2na : ¬ 2 ∣ a := by
    intro h
    have h21 : 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop h h2W
    omega
  have hc1 : 1 ≤ W - a := by omega
  have hcW : W - a < W := by omega
  have hcN : W - a < N := lt_trans hcW hWN
  have hc2 : (W - a) % 2 = 1 := by omega
  have hcodd : Odd (W - a) := Nat.odd_iff.mpr hc2
  have h2nc : ¬ 2 ∣ W - a := by
    intro h
    obtain ⟨k, hk⟩ := h
    omega
  have hac : a + (W - a) = W := by omega
  have hdistac : Nat.dist a (W - a) ≤ W := by
    rcases le_total a (W - a) with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  have hacN : a * (W - a) < N := by
    calc a * (W - a) < W * (W - a) := by gcongr
    _ < W * W := by gcongr
    _ = W ^ 2 := by ring
    _ ≤ N := hW2N
  have ha2N : a ^ 2 < N := lt_of_lt_of_le (by gcongr) hW2N
  have hc2N : (W - a) ^ 2 < N := lt_of_lt_of_le (by gcongr) hW2N
  have ha12N : a ^ 12 < N := lt_of_lt_of_le (by gcongr) hW12
  have hc12N : (W - a) ^ 12 < N := lt_of_lt_of_le (by gcongr) hW12
  have hNb : N < N + W - a := by omega
  have hbNW : N + W - a < N + W := by omega
  have hb2N : N + W - a < 2 * N := by omega
  have hb2 : (N + W - a) % 2 = 1 := by omega
  have hbodd : Odd (N + W - a) := Nat.odd_iff.mpr hb2
  have h2nb : ¬ 2 ∣ N + W - a := by
    intro h
    obtain ⟨k, hk⟩ := h
    omega
  have hab : a + (N + W - a) = N + W := by omega
  have hbc : (N + W - a) - (W - a) = N := by omega
  have hdistb : Nat.dist (N + W - a) N = W - a := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)]
    omega
  have hablt : a < N + W - a := by omega
  have hcblt : W - a < N + W - a := by omega
  have hevenab : Even (a + (N + W - a)) := by
    rw [hab]
    exact hNeven.add hWeven
  have hevenba : Even ((N + W - a) - a) := by
    apply Nat.even_iff.mpr
    omega
  have hcopc : Nat.Coprime (W - a) W := by
    unfold Nat.Coprime
    apply Nat.eq_one_of_dvd_coprimes hcop _ (Nat.gcd_dvd_right (W - a) W)
    have h1 : Nat.gcd (W - a) W ∣ W := Nat.gcd_dvd_right (W - a) W
    have h2 : Nat.gcd (W - a) W ∣ W - a := Nat.gcd_dvd_left (W - a) W
    have h3 : Nat.gcd (W - a) W ∣ W - (W - a) := Nat.dvd_sub h1 h2
    have h4 : W - (W - a) = a := by omega
    rwa [h4] at h3
  have hcopac : Nat.Coprime a (W - a) := by
    unfold Nat.Coprime
    apply Nat.eq_one_of_dvd_coprimes hcop (Nat.gcd_dvd_left a (W - a))
    have h1 : Nat.gcd a (W - a) ∣ a := Nat.gcd_dvd_left a (W - a)
    have h2 : Nat.gcd a (W - a) ∣ W - a := Nat.gcd_dvd_right a (W - a)
    have h3 : Nat.gcd a (W - a) ∣ a + (W - a) := Nat.dvd_add h1 h2
    rwa [hac] at h3
  have hcopacW : Nat.Coprime (a * (W - a)) W :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop, hcopc⟩
  have hcopabW : Nat.Coprime (a * (N + W - a)) W :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop, hcopb⟩
  have hcopcbW : Nat.Coprime ((W - a) * (N + W - a)) W :=
    Nat.coprime_mul_iff_left.mpr ⟨hcopc, hcopb⟩
  have hcopacbW : Nat.Coprime (a * (W - a) * (N + W - a)) W :=
    Nat.coprime_mul_iff_left.mpr ⟨hcopacW, hcopb⟩
  have hprimeW : ∀ p : ℕ, Nat.Prime p → p ∣ W →
      ¬ p ∣ a ∧ ¬ p ∣ W - a ∧ ¬ p ∣ N + W - a ∧ ¬ p ^ 2 ∣ W := by
    intro p hp hpW
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcop h hpW
      have := hp.two_le
      omega
    · intro h
      have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcopc h hpW
      have := hp.two_le
      omega
    · intro h
      have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcopb h hpW
      have := hp.two_le
      omega
    · intro h
      have hsq' : p * p ∣ W := by
        have : p ^ 2 = p * p := by ring
        rwa [this] at h
      have hu : IsUnit p := hsq p hsq'
      rw [Nat.isUnit_iff] at hu
      have := hp.two_le
      omega
  have hodd_of_dvd : ∀ {p x : ℕ}, Nat.Prime p → p ∣ x → Odd x → Odd p ∧ 3 ≤ p := by
    intro p x hp hpx hxodd
    rcases hp.eq_two_or_odd with h2 | ho
    · subst h2
      obtain ⟨k, hk⟩ := hxodd
      obtain ⟨m, hm⟩ := hpx
      omega
    · have hpo : Odd p := Nat.odd_iff.mpr ho
      have := hp.two_le
      have : p % 2 = 1 := Nat.odd_iff.mp hpo
      exact ⟨hpo, by omega⟩
  have hprimea : ∀ p : ℕ, Nat.Prime p → p ∣ a → Odd p ∧ 3 ≤ p ∧ ¬ p ∣ W := by
    intro p hp hpa
    obtain ⟨ho, h3⟩ := hodd_of_dvd hp hpa haodd
    refine ⟨ho, h3, ?_⟩
    intro hpW
    have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcop hpa hpW
    have := hp.two_le
    omega
  have hprimec : ∀ p : ℕ, Nat.Prime p → p ∣ W - a → Odd p ∧ 3 ≤ p ∧ ¬ p ∣ W := by
    intro p hp hpc
    obtain ⟨ho, h3⟩ := hodd_of_dvd hp hpc hcodd
    refine ⟨ho, h3, ?_⟩
    intro hpW
    have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcopc hpc hpW
    have := hp.two_le
    omega
  have hprimeb : ∀ p : ℕ, Nat.Prime p → p ∣ N + W - a → Odd p ∧ 3 ≤ p ∧ ¬ p ∣ W := by
    intro p hp hpb
    obtain ⟨ho, h3⟩ := hodd_of_dvd hp hpb hbodd
    refine ⟨ho, h3, ?_⟩
    intro hpW
    have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hcopb hpb hpW
    have := hp.two_le
    omega
  have hminprime : Nat.Prime (N + W - a).minFac :=
    Nat.minFac_prime (by omega)
  have hmindvd : (N + W - a).minFac ∣ N + W - a := Nat.minFac_dvd _
  obtain ⟨hminodd, hmin3⟩ := hodd_of_dvd hminprime hmindvd hbodd
  have hmin2 : (N + W - a).minFac % 2 = 1 := Nat.odd_iff.mp hminodd
  have hminle : (N + W - a).minFac ≤ N + W - a :=
    Nat.le_of_dvd (by omega) hmindvd
  have hminnW : ¬ (N + W - a).minFac ∣ W := by
    intro h
    have h1 : (N + W - a).minFac = 1 :=
      Nat.eq_one_of_dvd_coprimes hcopb hmindvd h
    have := hminprime.two_le
    omega
  have htotpos : 0 < Nat.totient W := Nat.totient_pos.mpr (by omega)
  have htotlt : Nat.totient W < W := Nat.totient_lt W (by omega)
  have hmem : a ∈ (Finset.range W).filter
      (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haW, hcop, hcopb⟩
  have hcard : 0 < ((Finset.range W).filter
      (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W)).card :=
    Finset.card_pos.mpr ⟨a, hmem⟩
  exact ⟨hN4096, hNeven, hn2, hWeven, hw2, hsq, hW2, hWN, hW2N, hW12, hW6, haW, ha1, haN, haodd, ha2, h2na, hc1, hcW, hcN, hcodd, hc2, h2nc, hac, hdistac, hacN, ha2N, hc2N, ha12N, hc12N, hNb, hbNW, hb2N, hbodd, hb2, h2nb, hab, hbc, hdistb, hablt, hcblt, hevenab, hevenba, hcop, hcop.symm, hcopc, hcopc.symm, hcopac, hcopac.symm, hcopb, hcopb.symm, hcopacW, hcopabW, hcopcbW, hcopacbW, hprimeW, hprimea, hprimec, hprimeb, hminprime, hminodd, hmin3, hmin2, hmindvd, hminle, hminnW, htotpos, htotlt, hmem, hcard⟩
