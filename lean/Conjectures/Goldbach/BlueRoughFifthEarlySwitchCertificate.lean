import Mathlib

theorem Conjectures.Goldbach.BlueRoughFifthEarlySwitchCertificate : ∀ N₀ N u v w : ℕ, 4 ≤ N₀ → N₀ ≤ N → Even N → Nat.Prime u → Nat.Prime v → Nat.Prime w → u < v → v < w → N < u ^ 5 → u ^ 4 ≤ N → N ^ 5 < (u * v) ^ 12 → (u * v) ^ 2 ≤ N → Nat.Coprime (u * v) N → N < 3 * (u * v) * w → 3 * (u * v) * w < 2 * N → 81 ≤ N ∧ Even N ∧ N % 2 = 0 ∧ Odd u ∧ Odd v ∧ Odd w ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 ∧ 3 ≤ u ∧ 5 ≤ v ∧ 7 ≤ w ∧ u < w ∧ u ≤ N ∧ v ≤ N ∧ w ≤ N ∧ N < u ^ 5 ∧ u ^ 4 ≤ N ∧ u ^ 4 < u ^ 5 ∧ N < v ^ 5 ∧ N < w ^ 5 ∧ (u * v) ^ 2 ≤ N ∧ N ^ 5 < (u * v) ^ 12 ∧ (u * v) ^ 10 ≤ N ^ 5 ∧ 15 ≤ u * v ∧ Odd (u * v) ∧ (u * v) % 2 = 1 ∧ u ^ 2 < u * v ∧ u * v < v ^ 2 ∧ v ^ 2 < u ^ 3 ∧ u * v < 3 * w ∧ u ^ 3 < 3 * v * w ∧ N < 3 * (u * v * w) ∧ 3 * (u * v * w) < 2 * N ∧ u * v * w < N ∧ N - u * v * w < N ∧ u * v * w + (N - u * v * w) = N ∧ N < 3 * (N - u * v * w) ∧ 3 * (N - u * v * w) < 2 * N ∧ Odd (u * v * w) ∧ (u * v * w) % 2 = 1 ∧ Odd (N - u * v * w) ∧ (N - u * v * w) % 2 = 1 ∧ 29 ≤ N - u * v * w ∧ u * v * w < 2 * (N - u * v * w) ∧ N - u * v * w < 2 * (u * v * w) ∧ 3 * Nat.dist (u * v * w) (N - u * v * w) ≤ N ∧ 4 * (u * v * w) * (N - u * v * w) ≤ N ^ 2 ∧ N ^ 2 < 9 * ((u * v * w) * (N - u * v * w)) ∧ Nat.Coprime u N ∧ Nat.Coprime v N ∧ Nat.Coprime (u * v) (N - u * v * w) ∧ Nat.Coprime u (N - u * v * w) ∧ Nat.Coprime v (N - u * v * w) ∧ Nat.Coprime u v ∧ Nat.Coprime v u ∧ Nat.Coprime u w ∧ Nat.Coprime w u ∧ Nat.Coprime v w ∧ Nat.Coprime w v ∧ Nat.Coprime (u * v) w ∧ Nat.Coprime w (u * v) ∧ ¬ u ∣ N ∧ ¬ v ∣ N ∧ ¬ u ∣ N - u * v * w ∧ ¬ v ∣ N - u * v * w ∧ u ∣ u * v * w ∧ v ∣ u * v * w ∧ w ∣ u * v * w ∧ u * v ∣ u * v * w ∧ Nat.Prime (N - u * v * w).minFac ∧ Odd (N - u * v * w).minFac ∧ 3 ≤ (N - u * v * w).minFac ∧ (N - u * v * w).minFac % 2 = 1 ∧ (N - u * v * w).minFac ∣ N - u * v * w ∧ (N - u * v * w).minFac ≤ N - u * v * w ∧ (N - u * v * w).minFac ≠ u ∧ (N - u * v * w).minFac ≠ v ∧ (∀ p : ℕ, Nat.Prime p → p ∣ N - u * v * w → Odd p ∧ 3 ≤ p ∧ p ≠ u ∧ p ≠ v) := by
  intro N₀ N u v w hN₀ hNN hNeven hu hv hw huv hvw hu5 hu4 hN5 ha2 hcop hwin1 hwin2
  set a := u * v with ha
  have hn2 : N % 2 = 0 := Nat.even_iff.mp hNeven
  have h2N : 2 ∣ N := Nat.dvd_of_mod_eq_zero hn2
  have huodd : Odd u := by
    rcases hu.eq_two_or_odd with h2 | ho
    · have h2a : 2 ∣ a := by rw [ha, h2]; exact dvd_mul_right 2 v
      have h21 : 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop h2a h2N
      omega
    · exact Nat.odd_iff.mpr ho
  have hvod : Odd v := by
    rcases hv.eq_two_or_odd with h2 | ho
    · have h2a : 2 ∣ a := by rw [ha, h2]; exact dvd_mul_left 2 u
      have h21 : 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop h2a h2N
      omega
    · exact Nat.odd_iff.mpr ho
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp huodd
  have hv2 : v % 2 = 1 := Nat.odd_iff.mp hvod
  have hu3 : 3 ≤ u := by have := hu.two_le; omega
  have hv5 : 5 ≤ v := by omega
  have hwodd : Odd w := by
    rcases hw.eq_two_or_odd with h2 | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have hw2 : w % 2 = 1 := Nat.odd_iff.mp hwodd
  have hw7 : 7 ≤ w := by omega
  have huw : u < w := lt_trans huv hvw
  have hN81 : 81 ≤ N := by
    have h : 3 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu3 4
    norm_num at h
    omega
  have ha15 : 15 ≤ a := by
    rw [ha]
    calc 15 = 3 * 5 := by norm_num
    _ ≤ u * v := Nat.mul_le_mul hu3 hv5
  have haodd : Odd a := by rw [ha]; exact huodd.mul hvod
  have ha2mod : a % 2 = 1 := Nat.odd_iff.mp haodd
  have hwin1' : N < 3 * (a * w) := by
    have h : 3 * a * w = 3 * (a * w) := by ring
    omega
  have hwin2' : 3 * (a * w) < 2 * N := by
    have h : 3 * a * w = 3 * (a * w) := by ring
    omega
  have htodd : Odd (a * w) := haodd.mul hwodd
  have ht2 : (a * w) % 2 = 1 := Nat.odd_iff.mp htodd
  have htlt : a * w < N := by omega
  have hr2 : (N - a * w) % 2 = 1 := by omega
  have hrodd : Odd (N - a * w) := Nat.odd_iff.mpr hr2
  have hr29 : 29 ≤ N - a * w := by omega
  have hu4lt5 : u ^ 4 < u ^ 5 := by
    calc u ^ 4 = u ^ 4 * 1 := by ring
    _ < u ^ 4 * u := by gcongr; omega
    _ = u ^ 5 := by ring
  have hNv5 : N < v ^ 5 := lt_trans hu5 (by gcongr)
  have hNw5 : N < w ^ 5 := lt_trans hNv5 (by gcongr)
  have ha10 : a ^ 10 ≤ N ^ 5 := by
    have h : (a ^ 2) ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left ha2 5
    have h2 : (a ^ 2) ^ 5 = a ^ 10 := by ring
    omega
  have hu2lt : u ^ 2 < a := by
    rw [ha, pow_two]
    gcongr
  have haltv2 : a < v ^ 2 := by
    rw [ha, pow_two]
    gcongr
  have hv2ltu3 : v ^ 2 < u ^ 3 := by
    have h : a ^ 2 < u ^ 5 := lt_of_le_of_lt ha2 hu5
    rw [ha, show (u * v) ^ 2 = u ^ 2 * v ^ 2 by ring, show u ^ 5 = u ^ 2 * u ^ 3 by ring] at h
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have halt3w : a < 3 * w := by
    have h : a * a < a * (3 * w) := by
      have h1 : a ^ 2 < 3 * a * w := lt_of_le_of_lt ha2 hwin1
      have h2 : a ^ 2 = a * a := by ring
      have h3 : 3 * a * w = a * (3 * w) := by ring
      omega
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have hu3lt : u ^ 3 < 3 * v * w := by
    have h : u * u ^ 3 < u * (3 * v * w) := by
      have h1 : u ^ 4 < 3 * a * w := lt_of_le_of_lt hu4 hwin1
      have h2 : u ^ 4 = u * u ^ 3 := by ring
      have h3 : 3 * a * w = u * (3 * v * w) := by rw [ha]; ring
      omega
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have huN : u ≤ N := by
    have h1 : u ≤ a := by rw [ha]; exact Nat.le_mul_of_pos_right u (by omega)
    have h2 : a ≤ a ^ 2 := by
      calc a = a * 1 := by ring
      _ ≤ a * a := by gcongr; omega
      _ = a ^ 2 := by ring
    omega
  have hvN : v ≤ N := by
    have h1 : v ≤ a := by rw [ha]; exact Nat.le_mul_of_pos_left v (by omega)
    have h2 : a ≤ a ^ 2 := by
      calc a = a * 1 := by ring
      _ ≤ a * a := by gcongr; omega
      _ = a ^ 2 := by ring
    omega
  have hwN : w ≤ N := by
    have h1 : w ≤ a * w := Nat.le_mul_of_pos_left w (by omega)
    omega
  have hcop_uN : Nat.Coprime u N :=
    hcop.coprime_dvd_left (by rw [ha]; exact dvd_mul_right u v)
  have hcop_vN : Nat.Coprime v N :=
    hcop.coprime_dvd_left (by rw [ha]; exact dvd_mul_left v u)
  have hcop_ar : Nat.Coprime a (N - a * w) := by
    unfold Nat.Coprime
    apply Nat.eq_one_of_dvd_coprimes hcop (Nat.gcd_dvd_left a (N - a * w))
    have h1 : Nat.gcd a (N - a * w) ∣ N - a * w := Nat.gcd_dvd_right a (N - a * w)
    have h2 : Nat.gcd a (N - a * w) ∣ a * w :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left a (N - a * w)) w
    have h3 : Nat.gcd a (N - a * w) ∣ (N - a * w) + a * w := Nat.dvd_add h1 h2
    have h4 : (N - a * w) + a * w = N := by omega
    rwa [h4] at h3
  have hcop_ur : Nat.Coprime u (N - a * w) :=
    hcop_ar.coprime_dvd_left (by rw [ha]; exact dvd_mul_right u v)
  have hcop_vr : Nat.Coprime v (N - a * w) :=
    hcop_ar.coprime_dvd_left (by rw [ha]; exact dvd_mul_left v u)
  have hcop_uv : Nat.Coprime u v := (Nat.coprime_primes hu hv).mpr (ne_of_lt huv)
  have hcop_uw : Nat.Coprime u w := (Nat.coprime_primes hu hw).mpr (ne_of_lt huw)
  have hcop_vw : Nat.Coprime v w := (Nat.coprime_primes hv hw).mpr (ne_of_lt hvw)
  have hcop_aw : Nat.Coprime a w := by rw [ha]; exact hcop_uw.mul_left hcop_vw
  have hnuN : ¬ u ∣ N := by
    intro h
    have h1 : u = 1 := Nat.eq_one_of_dvd_coprimes hcop_uN dvd_rfl h
    omega
  have hnvN : ¬ v ∣ N := by
    intro h
    have h1 : v = 1 := Nat.eq_one_of_dvd_coprimes hcop_vN dvd_rfl h
    omega
  have hnur : ¬ u ∣ N - a * w := by
    intro h
    have h1 : u = 1 := Nat.eq_one_of_dvd_coprimes hcop_ur dvd_rfl h
    omega
  have hnvr : ¬ v ∣ N - a * w := by
    intro h
    have h1 : v = 1 := Nat.eq_one_of_dvd_coprimes hcop_vr dvd_rfl h
    omega
  have hmprime : Nat.Prime (N - a * w).minFac := Nat.minFac_prime (by omega)
  have hmdvd : (N - a * w).minFac ∣ N - a * w := Nat.minFac_dvd _
  have hmle : (N - a * w).minFac ≤ N - a * w :=
    Nat.le_of_dvd (by omega) hmdvd
  have hmodd : Odd (N - a * w).minFac := by
    rcases hmprime.eq_two_or_odd with h2 | ho
    · rw [h2] at hmdvd
      obtain ⟨k, hk⟩ := hmdvd
      omega
    · exact Nat.odd_iff.mpr ho
  have hm2 : (N - a * w).minFac % 2 = 1 := Nat.odd_iff.mp hmodd
  have hm3 : 3 ≤ (N - a * w).minFac := by have := hmprime.two_le; omega
  have hmneu : (N - a * w).minFac ≠ u := by
    intro h
    apply hnur
    rwa [← h]
  have hmnev : (N - a * w).minFac ≠ v := by
    intro h
    apply hnvr
    rwa [← h]
  have h4tr : 4 * (a * w) * (N - a * w) ≤ N ^ 2 := by
    have h1 : 2 * (a * w) * (N - a * w) ≤ (a * w) ^ 2 + (N - a * w) ^ 2 :=
      two_mul_le_add_sq _ _
    have h2 : N ^ 2 = (a * w) ^ 2 + 2 * (a * w) * (N - a * w) + (N - a * w) ^ 2 := by
      have hsum : a * w + (N - a * w) = N := by omega
      have hexp : (a * w + (N - a * w)) ^ 2 =
          (a * w) ^ 2 + 2 * (a * w) * (N - a * w) + (N - a * w) ^ 2 := by ring
      rwa [hsum] at hexp
    have h3 : 4 * (a * w) * (N - a * w) = 2 * (2 * (a * w) * (N - a * w)) := by ring
    omega
  have h9tr : N ^ 2 < 9 * ((a * w) * (N - a * w)) := by
    have h1 : N * N < (3 * (a * w)) * (3 * (N - a * w)) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : (3 * (a * w)) * (3 * (N - a * w)) = 9 * ((a * w) * (N - a * w)) := by ring
    have h3 : N ^ 2 = N * N := by ring
    omega
  have hdist : 3 * Nat.dist (a * w) (N - a * w) ≤ N := by
    rcases le_total (a * w) (N - a * w) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  refine ⟨hN81, hNeven, hn2, huodd, hvod, hwodd, hu2, hv2, hw2, hu3, hv5, hw7, huw,
    huN, hvN, hwN, hu5, hu4, hu4lt5, hNv5, hNw5, ha2, hN5, ha10, ha15, haodd, ha2mod,
    hu2lt, haltv2, hv2ltu3, halt3w, hu3lt, by omega, by omega, htlt, by omega, by omega,
    by omega, by omega, htodd, ht2, hrodd, hr2, hr29, by omega, by omega, hdist,
    h4tr, h9tr, hcop_uN, hcop_vN, hcop_ar, hcop_ur, hcop_vr, hcop_uv, hcop_uv.symm,
    hcop_uw, hcop_uw.symm, hcop_vw, hcop_vw.symm, hcop_aw, hcop_aw.symm, hnuN, hnvN,
    hnur, hnvr, ?_, ?_, ?_, ?_, hmprime, hmodd, hm3, hm2, hmdvd, hmle, hmneu, hmnev, ?_⟩
  · exact dvd_mul_of_dvd_left (by rw [ha]; exact dvd_mul_right u v) w
  · exact dvd_mul_of_dvd_left (by rw [ha]; exact dvd_mul_left v u) w
  · exact dvd_mul_left w a
  · exact dvd_mul_right a w
  · intro p hp hpdvd
    have hpodd : Odd p := by
      rcases hp.eq_two_or_odd with h2 | ho
      · rw [h2] at hpdvd
        obtain ⟨k, hk⟩ := hpdvd
        omega
      · exact Nat.odd_iff.mpr ho
    have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
    refine ⟨hpodd, by have := hp.two_le; omega, ?_, ?_⟩
    · intro h
      apply hnur
      rwa [← h]
    · intro h
      apply hnvr
      rwa [← h]
