import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent


set_option maxHeartbeats 400000 in

theorem Conjectures.Oeis.A005809Cofactor76Part83 : (∀ m q : ℕ, (m = 76 ∨ m = 83) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq hq5 hqm
  have base : ∀ m q : ℕ, Nat.Prime q → 5 ≤ q → Nat.ModEq ((m*q)^3) (Nat.choose (3*(m*q)) (m*q)) 3 → Nat.ModEq (q^3) (Nat.choose (3*m) m) 3 := by
    intro m q hq hq5 hcon
    have hdvd3 : q ^ 3 ∣ (m * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q m) 3
    have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 :=
      hcon.of_dvd hdvd3
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q m hq hq5
    rw [mul_comm q m] at hdesc
    exact hdesc.symm.trans hmod
  rcases hm with rfl | rfl
  · intro hcon
    have hbase := base 76 q hq hq5 hcon
    have e : Nat.choose (3 * 76) 76 = 59577197548649091865888542390844054254668673625945211061888852 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 59577197548649091865888542390844054254668673625945211061888849 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 59577197548649091865888542390844054254668673625945211061888852)).mp hbase.symm
    have hd : q ∣ 59577197548649091865888542390844054254668673625945211061888849 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp39971 : Nat.Prime 39971 := by
      apply lucas_primality _ (2 : ZMod 39971)
      · decide +kernel
      · intro s hs hd
        rw [show (39971 - 1 : ℕ) = 2 * 5 * 7 * 571 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 571)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp79943 : Nat.Prime 79943 := by
      apply lucas_primality _ (5 : ZMod 79943)
      · decide +kernel
      · intro s hs hd
        rw [show (79943 - 1 : ℕ) = 2 * 39971 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp39971] at hd
        rcases hd with (rfl | rfl) <;> decide +kernel
    have hp14437 : Nat.Prime 14437 := by
      apply lucas_primality _ (5 : ZMod 14437)
      · decide +kernel
      · intro s hs hd
        rw [show (14437 - 1 : ℕ) = 2 * 2 * 3 * 3 * 401 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 401)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1357079 : Nat.Prime 1357079 := by
      apply lucas_primality _ (11 : ZMod 1357079)
      · decide +kernel
      · intro s hs hd
        rw [show (1357079 - 1 : ℕ) = 2 * 47 * 14437 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 47), Nat.prime_dvd_prime_iff_eq hs hp14437] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp219846799 : Nat.Prime 219846799 := by
      apply lucas_primality _ (3 : ZMod 219846799)
      · decide +kernel
      · intro s hs hd
        rw [show (219846799 - 1 : ℕ) = 2 * 3 * 3 * 3 * 3 * 1357079 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp1357079] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp162907 : Nat.Prime 162907 := by
      apply lucas_primality _ (2 : ZMod 162907)
      · decide +kernel
      · intro s hs hd
        rw [show (162907 - 1 : ℕ) = 2 * 3 * 19 * 1429 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1429)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1559997433 : Nat.Prime 1559997433 := by
      apply lucas_primality _ (13 : ZMod 1559997433)
      · decide +kernel
      · intro s hs hd
        rw [show (1559997433 - 1 : ℕ) = 2 * 2 * 2 * 3 * 3 * 7 * 19 * 162907 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs hp162907] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp10288813262798009011 : Nat.Prime 10288813262798009011 := by
      apply lucas_primality _ (2 : ZMod 10288813262798009011)
      · decide +kernel
      · intro s hs hd
        rw [show (10288813262798009011 - 1 : ℕ) = 2 * 3 * 5 * 219846799 * 1559997433 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs hp219846799, Nat.prime_dvd_prime_iff_eq hs hp1559997433] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp6073 : Nat.Prime 6073 := by
      apply lucas_primality _ (10 : ZMod 6073)
      · decide +kernel
      · intro s hs hd
        rw [show (6073 - 1 : ℕ) = 2 * 2 * 2 * 3 * 11 * 23 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 23)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp49787 : Nat.Prime 49787 := by
      apply lucas_primality _ (2 : ZMod 49787)
      · decide +kernel
      · intro s hs hd
        rw [show (49787 - 1 : ℕ) = 2 * 11 * 31 * 73 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 73)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1623781 : Nat.Prime 1623781 := by
      apply lucas_primality _ (7 : ZMod 1623781)
      · decide +kernel
      · intro s hs hd
        rw [show (1623781 - 1 : ℕ) = 2 * 2 * 3 * 3 * 3 * 5 * 31 * 97 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 97)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp3094297 : Nat.Prime 3094297 := by
      apply lucas_primality _ (5 : ZMod 3094297)
      · decide +kernel
      · intro s hs hd
        rw [show (3094297 - 1 : ℕ) = 2 * 2 * 2 * 3 * 31 * 4159 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 4159)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp74263129 : Nat.Prime 74263129 := by
      apply lucas_primality _ (11 : ZMod 74263129)
      · decide +kernel
      · intro s hs hd
        rw [show (74263129 - 1 : ℕ) = 2 * 2 * 2 * 3 * 3094297 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp3094297] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp5519 : Nat.Prime 5519 := by
      apply lucas_primality _ (13 : ZMod 5519)
      · decide +kernel
      · intro s hs hd
        rw [show (5519 - 1 : ℕ) = 2 * 31 * 89 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 89)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp308576915137 : Nat.Prime 308576915137 := by
      apply lucas_primality _ (10 : ZMod 308576915137)
      · decide +kernel
      · intro s hs hd
        rw [show (308576915137 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 7 * 7 * 7 * 283 * 5519 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 283), Nat.prime_dvd_prime_iff_eq hs hp5519] at hd
        rcases hd with ((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp22501598279193359536618592152562927 : Nat.Prime 22501598279193359536618592152562927 := by
      apply lucas_primality _ (5 : ZMod 22501598279193359536618592152562927)
      · decide +kernel
      · intro s hs hd
        rw [show (22501598279193359536618592152562927 - 1 : ℕ) = 2 * 6073 * 49787 * 1623781 * 74263129 * 308576915137 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp6073, Nat.prime_dvd_prime_iff_eq hs hp49787, Nat.prime_dvd_prime_iff_eq hs hp1623781, Nat.prime_dvd_prime_iff_eq hs hp74263129, Nat.prime_dvd_prime_iff_eq hs hp308576915137] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (59577197548649091865888542390844054254668673625945211061888849 : ℕ) = 3 * 29 * 37 * 79943 * 10288813262798009011 * 22501598279193359536618592152562927 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37), Nat.prime_dvd_prime_iff_eq hq hp79943, Nat.prime_dvd_prime_iff_eq hq hp10288813262798009011, Nat.prime_dvd_prime_iff_eq hq hp22501598279193359536618592152562927] at hd
    rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
  · intro hcon
    have hbase := base 83 q hq hq5 hcon
    have e : Nat.choose (3 * 83) 83 = 36401651262301534069918805348660497232614174725487584226964343022884 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 36401651262301534069918805348660497232614174725487584226964343022881 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 36401651262301534069918805348660497232614174725487584226964343022884)).mp hbase.symm
    have hd : q ∣ 36401651262301534069918805348660497232614174725487584226964343022881 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp10771 : Nat.Prime 10771 := by
      apply lucas_primality _ (3 : ZMod 10771)
      · decide +kernel
      · intro s hs hd
        rw [show (10771 - 1 : ℕ) = 2 * 3 * 5 * 359 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 359)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp6991 : Nat.Prime 6991 := by
      apply lucas_primality _ (6 : ZMod 6991)
      · decide +kernel
      · intro s hs hd
        rw [show (6991 - 1 : ℕ) = 2 * 3 * 5 * 233 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 233)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp111857 : Nat.Prime 111857 := by
      apply lucas_primality _ (3 : ZMod 111857)
      · decide +kernel
      · intro s hs hd
        rw [show (111857 - 1 : ℕ) = 2 * 2 * 2 * 2 * 6991 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp6991] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp3579955991893 : Nat.Prime 3579955991893 := by
      apply lucas_primality _ (2 : ZMod 3579955991893)
      · decide +kernel
      · intro s hs hd
        rw [show (3579955991893 - 1 : ℕ) = 2 * 2 * 3 * 3 * 7 * 89 * 1427 * 111857 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 89), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1427), Nat.prime_dvd_prime_iff_eq hs hp111857] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp16033 : Nat.Prime 16033 := by
      apply lucas_primality _ (5 : ZMod 16033)
      · decide +kernel
      · intro s hs hd
        rw [show (16033 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 167 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 167)] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp468623288801 : Nat.Prime 468623288801 := by
      apply lucas_primality _ (6 : ZMod 468623288801)
      · decide +kernel
      · intro s hs hd
        rw [show (468623288801 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 5 * 5 * 23 * 179 * 263 * 541 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 23), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 179), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 263), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 541)] at hd
        rcases hd with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp45080623136078599 : Nat.Prime 45080623136078599 := by
      apply lucas_primality _ (3 : ZMod 45080623136078599)
      · decide +kernel
      · intro s hs hd
        rw [show (45080623136078599 - 1 : ℕ) = 2 * 3 * 16033 * 468623288801 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp16033, Nat.prime_dvd_prime_iff_eq hs hp468623288801] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp113453 : Nat.Prime 113453 := by
      apply lucas_primality _ (2 : ZMod 113453)
      · decide +kernel
      · intro s hs hd
        rw [show (113453 - 1 : ℕ) = 2 * 2 * 113 * 251 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 113), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 251)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp7034087 : Nat.Prime 7034087 := by
      apply lucas_primality _ (5 : ZMod 7034087)
      · decide +kernel
      · intro s hs hd
        rw [show (7034087 - 1 : ℕ) = 2 * 31 * 113453 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs hp113453] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp109279 : Nat.Prime 109279 := by
      apply lucas_primality _ (11 : ZMod 109279)
      · decide +kernel
      · intro s hs hd
        rw [show (109279 - 1 : ℕ) = 2 * 3 * 3 * 13 * 467 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 467)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp24466877 : Nat.Prime 24466877 := by
      apply lucas_primality _ (2 : ZMod 24466877)
      · decide +kernel
      · intro s hs hd
        rw [show (24466877 - 1 : ℕ) = 2 * 2 * 7 * 7 * 7 * 17 * 1049 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1049)] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp16042295110099 : Nat.Prime 16042295110099 := by
      apply lucas_primality _ (2 : ZMod 16042295110099)
      · decide +kernel
      · intro s hs hd
        rw [show (16042295110099 - 1 : ℕ) = 2 * 3 * 109279 * 24466877 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp109279, Nat.prime_dvd_prime_iff_eq hs hp24466877] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp64169180440397 : Nat.Prime 64169180440397 := by
      apply lucas_primality _ (2 : ZMod 64169180440397)
      · decide +kernel
      · intro s hs hd
        rw [show (64169180440397 - 1 : ℕ) = 2 * 2 * 16042295110099 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp16042295110099] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp13825512044793488388069571 : Nat.Prime 13825512044793488388069571 := by
      apply lucas_primality _ (2 : ZMod 13825512044793488388069571)
      · decide +kernel
      · intro s hs hd
        rw [show (13825512044793488388069571 - 1 : ℕ) = 2 * 3 * 5 * 1021 * 7034087 * 64169180440397 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1021), Nat.prime_dvd_prime_iff_eq hs hp7034087, Nat.prime_dvd_prime_iff_eq hs hp64169180440397] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (36401651262301534069918805348660497232614174725487584226964343022881 : ℕ) = 3 * 83 * 83 * 83 * 883 * 10771 * 3579955991893 * 45080623136078599 * 13825512044793488388069571 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 883), Nat.prime_dvd_prime_iff_eq hq hp10771, Nat.prime_dvd_prime_iff_eq hq hp3579955991893, Nat.prime_dvd_prime_iff_eq hq hp45080623136078599, Nat.prime_dvd_prime_iff_eq hq hp13825512044793488388069571] at hd
    rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
