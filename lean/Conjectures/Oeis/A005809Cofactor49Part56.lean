import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent


set_option maxHeartbeats 400000 in

theorem Conjectures.Oeis.A005809Cofactor49Part56 : (∀ n : ℕ, ((∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 7 ∧ n = 49 * q) ∨ (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ n = 56 * q)) → ¬ Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3) := by
  intro n hn
  have base : ∀ m q : ℕ, Nat.Prime q → 5 ≤ q → Nat.ModEq ((m*q)^3) (Nat.choose (3*(m*q)) (m*q)) 3 → Nat.ModEq (q^3) (Nat.choose (3*m) m) 3 := by
    intro m q hq hq5 hcon
    have hdvd3 : q ^ 3 ∣ (m * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q m) 3
    have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 :=
      hcon.of_dvd hdvd3
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q m hq hq5
    rw [mul_comm q m] at hdesc
    exact hdesc.symm.trans hmod
  rcases hn with ⟨q,hq,hq5,hqm,rfl⟩ | ⟨q,hq,hq5,rfl⟩
  · intro hcon
    have hbase := base 49 q hq hq5 hcon
    have e : Nat.choose (3 * 49) 49 = 3012179439602547459232394950891834843500 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 3012179439602547459232394950891834843497 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 3012179439602547459232394950891834843500)).mp hbase.symm
    have hd : q ∣ 3012179439602547459232394950891834843497 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp2616869 : Nat.Prime 2616869 := by
      apply lucas_primality _ (2 : ZMod 2616869)
      · decide +kernel
      · intro s hs hd
        rw [show (2616869 - 1 : ℕ) = 2 * 2 * 307 * 2131 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 307), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2131)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp7270903 : Nat.Prime 7270903 := by
      apply lucas_primality _ (3 : ZMod 7270903)
      · decide +kernel
      · intro s hs hd
        rw [show (7270903 - 1 : ℕ) = 2 * 3 * 3 * 149 * 2711 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 149), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2711)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp825421992173 : Nat.Prime 825421992173 := by
      apply lucas_primality _ (2 : ZMod 825421992173)
      · decide +kernel
      · intro s hs hd
        rw [show (825421992173 - 1 : ℕ) = 2 * 2 * 101 * 281 * 7270903 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 101), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 281), Nat.prime_dvd_prime_iff_eq hs hp7270903] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp61147527392503 : Nat.Prime 61147527392503 := by
      apply lucas_primality _ (13 : ZMod 61147527392503)
      · decide +kernel
      · intro s hs hd
        rw [show (61147527392503 - 1 : ℕ) = 2 * 3 * 3 * 53 * 53 * 263 * 1571 * 2927 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 53), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 263), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1571), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2927)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (3012179439602547459232394950891834843497 : ℕ) = 3 * 7 * 7 * 7 * 37 * 599 * 2616869 * 825421992173 * 61147527392503 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 599), Nat.prime_dvd_prime_iff_eq hq hp2616869, Nat.prime_dvd_prime_iff_eq hq hp825421992173, Nat.prime_dvd_prime_iff_eq hq hp61147527392503] at hd
    rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
  · intro hcon
    have hbase := base 56 q hq hq5 hcon
    have e : Nat.choose (3 * 56) 56 = 1799363822299435101766134108620363111079750360 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 1799363822299435101766134108620363111079750357 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 1799363822299435101766134108620363111079750360)).mp hbase.symm
    have hd : q ∣ 1799363822299435101766134108620363111079750357 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp664693 : Nat.Prime 664693 := by
      apply lucas_primality _ (2 : ZMod 664693)
      · decide +kernel
      · intro s hs hd
        rw [show (664693 - 1 : ℕ) = 2 * 2 * 3 * 7 * 41 * 193 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 193)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp8923 : Nat.Prime 8923 := by
      apply lucas_primality _ (2 : ZMod 8923)
      · decide +kernel
      · intro s hs hd
        rw [show (8923 - 1 : ℕ) = 2 * 3 * 1487 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1487)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp1536754753 : Nat.Prime 1536754753 := by
      apply lucas_primality _ (5 : ZMod 1536754753)
      · decide +kernel
      · intro s hs hd
        rw [show (1536754753 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 13 * 23 * 8923 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 23), Nat.prime_dvd_prime_iff_eq hs hp8923] at hd
        rcases hd with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp259321 : Nat.Prime 259321 := by
      apply lucas_primality _ (7 : ZMod 259321)
      · decide +kernel
      · intro s hs hd
        rw [show (259321 - 1 : ℕ) = 2 * 2 * 2 * 3 * 5 * 2161 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2161)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1272398940577 : Nat.Prime 1272398940577 := by
      apply lucas_primality _ (5 : ZMod 1272398940577)
      · decide +kernel
      · intro s hs hd
        rw [show (1272398940577 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 3 * 631 * 259321 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 631), Nat.prime_dvd_prime_iff_eq hs hp259321] at hd
        rcases hd with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp9041 : Nat.Prime 9041 := by
      apply lucas_primality _ (3 : ZMod 9041)
      · decide +kernel
      · intro s hs hd
        rw [show (9041 - 1 : ℕ) = 2 * 2 * 2 * 2 * 5 * 113 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 113)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp8623 : Nat.Prime 8623 := by
      apply lucas_primality _ (3 : ZMod 8623)
      · decide +kernel
      · intro s hs hd
        rw [show (8623 - 1 : ℕ) = 2 * 3 * 3 * 479 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 479)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp3362971 : Nat.Prime 3362971 := by
      apply lucas_primality _ (3 : ZMod 3362971)
      · decide +kernel
      · intro s hs hd
        rw [show (3362971 - 1 : ℕ) = 2 * 3 * 5 * 13 * 8623 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs hp8623] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp112253860034213 : Nat.Prime 112253860034213 := by
      apply lucas_primality _ (2 : ZMod 112253860034213)
      · decide +kernel
      · intro s hs hd
        rw [show (112253860034213 - 1 : ℕ) = 2 * 2 * 13 * 71 * 9041 * 3362971 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 71), Nat.prime_dvd_prime_iff_eq hs hp9041, Nat.prime_dvd_prime_iff_eq hs hp3362971] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (1799363822299435101766134108620363111079750357 : ℕ) = 3 * 4111 * 664693 * 1536754753 * 1272398940577 * 112253860034213 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4111), Nat.prime_dvd_prime_iff_eq hq hp664693, Nat.prime_dvd_prime_iff_eq hq hp1536754753, Nat.prime_dvd_prime_iff_eq hq hp1272398940577, Nat.prime_dvd_prime_iff_eq hq hp112253860034213] at hd
    rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> norm_num at h3
