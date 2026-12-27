import Mathlib

theorem Conjectures.Goldbach.FareyFirstHitLateCertificate : ∀ N₀ n u : ℕ, 64 ≤ N₀ → N₀ ≤ n → Even n → u ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) → u.Coprime n → ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac → (u * (n - u)).minFac ≤ Nat.sqrt n → 64 ≤ n ∧ Even n ∧ n % 2 = 0 ∧ (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 ∧ n ≤ 3 * u ∧ 3 * u ≤ 2 * n ∧ n ≤ 3 * (n - u) ∧ 3 * (n - u) ≤ 2 * n ∧ 22 ≤ u ∧ 22 ≤ n - u ∧ u < n ∧ n - u < n ∧ u + (n - u) = n ∧ Odd u ∧ Odd (n - u) ∧ u % 2 = 1 ∧ (n - u) % 2 = 1 ∧ u ≤ 2 * (n - u) ∧ n - u ≤ 2 * u ∧ 3 * Nat.dist u (n - u) ≤ n ∧ (Nat.dist u (n - u)) ^ 2 + 4 * u * (n - u) = n ^ 2 ∧ 4 * u * (n - u) ≤ n ^ 2 ∧ n ^ 2 ≤ 9 * (u * (n - u)) ∧ Nat.Coprime u (n - u) ∧ Nat.Coprime (n - u) u ∧ Nat.Coprime (n - u) n ∧ Nat.Prime (u * (n - u)).minFac ∧ Odd (u * (n - u)).minFac ∧ 3 ≤ (u * (n - u)).minFac ∧ (u * (n - u)).minFac % 2 = 1 ∧ (u * (n - u)).minFac ∣ u * (n - u) ∧ ¬ (u * (n - u)).minFac ∣ n ∧ (((u * (n - u)).minFac ∣ u ∧ ¬ (u * (n - u)).minFac ∣ n - u) ∨ ((u * (n - u)).minFac ∣ n - u ∧ ¬ (u * (n - u)).minFac ∣ u)) ∧ (u * (n - u)).minFac ^ 2 ≤ n ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < Nat.sqrt n ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ^ 2 < n ∧ (∀ p : ℕ, Nat.Prime p → p ∣ u → ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ∧ (u * (n - u)).minFac ≤ p) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ n - u → ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ∧ (u * (n - u)).minFac ≤ p) ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < n - u ∧ (u * (n - u)).minFac ≤ u ∧ (u * (n - u)).minFac ≤ n - u := by
  intro N₀ n u hN₀ hnN hneven humem hcop hz1 hsqrt
  have hu_lo : (n + 2) / 3 ≤ u := (Finset.mem_Icc.mp humem).1
  have hu_hi : u ≤ (2 * n) / 3 := (Finset.mem_Icc.mp humem).2
  have hn64 : 64 ≤ n := by omega
  set v := n - u with hv
  have hsum : u + v = n := by omega
  have hn3u : n ≤ 3 * u := by omega
  have h3u2n : 3 * u ≤ 2 * n := by omega
  have hn3v : n ≤ 3 * v := by omega
  have h3v2n : 3 * v ≤ 2 * n := by omega
  have hu22 : 22 ≤ u := by omega
  have hv22 : 22 ≤ v := by omega
  have hun : u < n := by omega
  have hvn : v < n := by omega
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hneven
  have huodd : Odd u := by
    rcases Nat.even_or_odd u with he | ho
    · have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he)
      have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn2
      have h21 : 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop h2u h2n
      omega
    · exact ho
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp huodd
  have hv2 : v % 2 = 1 := by omega
  have hvodd : Odd v := Nat.odd_iff.mpr hv2
  have hcop_uv : Nat.Coprime u v := by
    have h := hcop
    rw [← hsum] at h
    exact Nat.coprime_self_add_right.mp h
  have hcop_vu : Nat.Coprime v u := hcop_uv.symm
  have hcop_vn : Nat.Coprime v n := by
    have h : Nat.Coprime v (v + u) := Nat.coprime_self_add_right.mpr hcop_vu
    rw [add_comm v u, hsum] at h
    exact h
  have hprod_ge : 22 * 22 ≤ u * v := Nat.mul_le_mul hu22 hv22
  have hprod_ne : u * v ≠ 1 := by omega
  have hmprime : Nat.Prime (u * v).minFac := Nat.minFac_prime hprod_ne
  have hmdvd : (u * v).minFac ∣ u * v := Nat.minFac_dvd (u * v)
  have hm_or : (u * v).minFac ∣ u ∨ (u * v).minFac ∣ v :=
    hmprime.prime.dvd_or_dvd hmdvd
  have hmodd : Odd (u * v).minFac := by
    rcases hmprime.eq_two_or_odd with h2 | ho
    · rw [h2] at hm_or
      rcases hm_or with h | h
      · omega
      · omega
    · exact Nat.odd_iff.mpr ho
  have hm3 : 3 ≤ (u * v).minFac := by
    have h := hmprime.two_le
    have h2 : (u * v).minFac % 2 = 1 := Nat.odd_iff.mp hmodd
    omega
  have hm2mod : (u * v).minFac % 2 = 1 := Nat.odd_iff.mp hmodd
  have hm_not_dvd_n : ¬ (u * v).minFac ∣ n := by
    intro hmn
    rcases hm_or with h | h
    · have h1 : (u * v).minFac = 1 := Nat.eq_one_of_dvd_coprimes hcop h hmn
      omega
    · have h1 : (u * v).minFac = 1 := Nat.eq_one_of_dvd_coprimes hcop_vn h hmn
      omega
  have hm_excl : ((u * v).minFac ∣ u ∧ ¬ (u * v).minFac ∣ v) ∨
      ((u * v).minFac ∣ v ∧ ¬ (u * v).minFac ∣ u) := by
    rcases hm_or with h | h
    · left
      refine ⟨h, ?_⟩
      intro hv_dvd
      have h1 : (u * v).minFac = 1 := Nat.eq_one_of_dvd_coprimes hcop_uv h hv_dvd
      omega
    · right
      refine ⟨h, ?_⟩
      intro hu_dvd
      have h1 : (u * v).minFac = 1 := Nat.eq_one_of_dvd_coprimes hcop_uv hu_dvd h
      omega
  have hm_sq : (u * v).minFac ^ 2 ≤ n := by
    have h1 : (u * v).minFac * (u * v).minFac ≤ Nat.sqrt n * Nat.sqrt n :=
      Nat.mul_le_mul hsqrt hsqrt
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h3 : (u * v).minFac ^ 2 = (u * v).minFac * (u * v).minFac := by ring
    omega
  have hz1_sqrt : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < Nat.sqrt n := by omega
  have hz1_sq : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ^ 2 < n := by
    have hlt : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ^ 2 < (u * v).minFac ^ 2 :=
      pow_lt_pow_left₀ hz1 (Nat.zero_le _) (by norm_num)
    omega
  have hrough_u : ∀ p : ℕ, Nat.Prime p → p ∣ u →
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ∧ (u * v).minFac ≤ p := by
    intro p hp hpu
    have hle : (u * v).minFac ≤ p :=
      Nat.minFac_le_of_dvd hp.two_le (dvd_mul_of_dvd_left hpu v)
    exact ⟨by omega, hle⟩
  have hrough_v : ∀ p : ℕ, Nat.Prime p → p ∣ v →
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ∧ (u * v).minFac ≤ p := by
    intro p hp hpv
    have hle : (u * v).minFac ≤ p :=
      Nat.minFac_le_of_dvd hp.two_le (dvd_mul_of_dvd_right hpv u)
    exact ⟨by omega, hle⟩
  have hm_le_u : (u * v).minFac ≤ u := by
    by_contra hcon
    push_neg at hcon
    have hz : ((u * v).minFac : ℤ) ^ 2 ≤ 3 * (u : ℤ) := by
      have h1 : (u * v).minFac ^ 2 ≤ 3 * u := by omega
      exact_mod_cast h1
    have hlt : (u : ℤ) < ((u * v).minFac : ℤ) := by exact_mod_cast hcon
    have hge : (3 : ℤ) ≤ ((u * v).minFac : ℤ) := by exact_mod_cast hm3
    clear * - hz hlt hge
    nlinarith [hz, hlt, hge]
  have hm_le_v : (u * v).minFac ≤ v := by
    by_contra hcon
    push_neg at hcon
    have hz : ((u * v).minFac : ℤ) ^ 2 ≤ 3 * (v : ℤ) := by
      have h1 : (u * v).minFac ^ 2 ≤ 3 * v := by omega
      exact_mod_cast h1
    have hlt : (v : ℤ) < ((u * v).minFac : ℤ) := by exact_mod_cast hcon
    have hge : (3 : ℤ) ≤ ((u * v).minFac : ℤ) := by exact_mod_cast hm3
    clear * - hz hlt hge
    nlinarith [hz, hlt, hge]
  have hident : (Nat.dist u v) ^ 2 + 4 * u * v = n ^ 2 := by
    rcases le_total u v with huv | hvu
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, v = u + d := ⟨v - u, by omega⟩
      rw [hd]
      have hdist : Nat.dist u (u + d) = d := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      rw [hdist]
      have hn_eq : n = 2 * u + d := by omega
      rw [hn_eq]
      ring
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, u = v + d := ⟨u - v, by omega⟩
      rw [hd]
      have hdist : Nat.dist (v + d) v = d := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rw [hdist]
      have hn_eq : n = 2 * v + d := by omega
      rw [hn_eq]
      ring
  have hprod_le : 4 * u * v ≤ n ^ 2 := by omega
  have hprod_ge9 : n ^ 2 ≤ 9 * (u * v) := by
    have h1 : n * n ≤ (3 * u) * (3 * v) := Nat.mul_le_mul hn3u hn3v
    have h2 : n ^ 2 = n * n := by ring
    have h3 : (3 * u) * (3 * v) = 9 * (u * v) := by ring
    omega
  have hdist3 : 3 * Nat.dist u v ≤ n := by
    rcases le_total u v with huv | hvu
    · rw [Nat.dist_eq_sub_of_le huv]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hvu]
      omega
  refine ⟨hn64, hneven, hn2, hu_lo, hu_hi, hn3u, h3u2n, hn3v, h3v2n, hu22, hv22,
    hun, hvn, hsum, huodd, hvodd, hu2, hv2, by omega, by omega, hdist3, hident,
    hprod_le, hprod_ge9, hcop_uv, hcop_vu, hcop_vn, hmprime, hmodd, hm3, hm2mod,
    hmdvd, hm_not_dvd_n, hm_excl, hm_sq, hz1_sqrt, hz1_sq, hrough_u, hrough_v,
    by omega, by omega, hm_le_u, hm_le_v⟩
