import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent


set_option maxHeartbeats 400000 in

theorem Conjectures.Oeis.A005809Cofactor85Part120 : (∀ m q : ℕ, (m = 85 ∨ m = 120) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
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
    have hbase := base 85 q hq hq5 hcon
    have e : Nat.choose (3 * 85) 85 = 1638966901551711681258131394706480937134211849949090744913323221480475 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 1638966901551711681258131394706480937134211849949090744913323221480472 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 1638966901551711681258131394706480937134211849949090744913323221480475)).mp hbase.symm
    have hd : q ∣ 1638966901551711681258131394706480937134211849949090744913323221480472 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp9437 : Nat.Prime 9437 := by
      apply lucas_primality _ (2 : ZMod 9437)
      · decide +kernel
      · intro s hs hd
        rw [show (9437 - 1 : ℕ) = 2 * 2 * 7 * 337 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 337)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp795763 : Nat.Prime 795763 := by
      apply lucas_primality _ (3 : ZMod 795763)
      · decide +kernel
      · intro s hs hd
        rw [show (795763 - 1 : ℕ) = 2 * 3 * 3 * 11 * 4019 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 4019)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp3141269 : Nat.Prime 3141269 := by
      apply lucas_primality _ (2 : ZMod 3141269)
      · decide +kernel
      · intro s hs hd
        rw [show (3141269 - 1 : ℕ) = 2 * 2 * 13 * 193 * 313 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 193), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 313)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp197943924767 : Nat.Prime 197943924767 := by
      apply lucas_primality _ (5 : ZMod 197943924767)
      · decide +kernel
      · intro s hs hd
        rw [show (197943924767 - 1 : ℕ) = 2 * 7 * 7 * 643 * 3141269 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 643), Nat.prime_dvd_prime_iff_eq hs hp3141269] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp4095427736513417747 : Nat.Prime 4095427736513417747 := by
      apply lucas_primality _ (2 : ZMod 4095427736513417747)
      · decide +kernel
      · intro s hs hd
        rw [show (4095427736513417747 - 1 : ℕ) = 2 * 13 * 795763 * 197943924767 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs hp795763, Nat.prime_dvd_prime_iff_eq hs hp197943924767] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp158597 : Nat.Prime 158597 := by
      apply lucas_primality _ (2 : ZMod 158597)
      · decide +kernel
      · intro s hs hd
        rw [show (158597 - 1 : ℕ) = 2 * 2 * 31 * 1279 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1279)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1268777 : Nat.Prime 1268777 := by
      apply lucas_primality _ (3 : ZMod 1268777)
      · decide +kernel
      · intro s hs hd
        rw [show (1268777 - 1 : ℕ) = 2 * 2 * 2 * 158597 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp158597] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp5197 : Nat.Prime 5197 := by
      apply lucas_primality _ (7 : ZMod 5197)
      · decide +kernel
      · intro s hs hd
        rw [show (5197 - 1 : ℕ) = 2 * 2 * 3 * 433 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 433)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp62862913 : Nat.Prime 62862913 := by
      apply lucas_primality _ (10 : ZMod 62862913)
      · decide +kernel
      · intro s hs hd
        rw [show (62862913 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 7 * 5197 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs hp5197] at hd
        rcases hd with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp136033 : Nat.Prime 136033 := by
      apply lucas_primality _ (5 : ZMod 136033)
      · decide +kernel
      · intro s hs hd
        rw [show (136033 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 13 * 109 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 109)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp13603301 : Nat.Prime 13603301 := by
      apply lucas_primality _ (2 : ZMod 13603301)
      · decide +kernel
      · intro s hs hd
        rw [show (13603301 - 1 : ℕ) = 2 * 2 * 5 * 5 * 136033 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs hp136033] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp2852312947079 : Nat.Prime 2852312947079 := by
      apply lucas_primality _ (13 : ZMod 2852312947079)
      · decide +kernel
      · intro s hs hd
        rw [show (2852312947079 - 1 : ℕ) = 2 * 7 * 17 * 881 * 13603301 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 881), Nat.prime_dvd_prime_iff_eq hs hp13603301] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp8849 : Nat.Prime 8849 := by
      apply lucas_primality _ (3 : ZMod 8849)
      · decide +kernel
      · intro s hs hd
        rw [show (8849 - 1 : ℕ) = 2 * 2 * 2 * 2 * 7 * 79 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 79)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp31590931 : Nat.Prime 31590931 := by
      apply lucas_primality _ (2 : ZMod 31590931)
      · decide +kernel
      · intro s hs hd
        rw [show (31590931 - 1 : ℕ) = 2 * 3 * 5 * 7 * 17 * 8849 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hs hp8849] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp20817033528037 : Nat.Prime 20817033528037 := by
      apply lucas_primality _ (2 : ZMod 20817033528037)
      · decide +kernel
      · intro s hs hd
        rw [show (20817033528037 - 1 : ℕ) = 2 * 2 * 3 * 89 * 617 * 31590931 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 89), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 617), Nat.prime_dvd_prime_iff_eq hs hp31590931] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp499608804672889 : Nat.Prime 499608804672889 := by
      apply lucas_primality _ (17 : ZMod 499608804672889)
      · decide +kernel
      · intro s hs hd
        rw [show (499608804672889 - 1 : ℕ) = 2 * 2 * 2 * 3 * 20817033528037 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp20817033528037] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1766955935650803283791661684702432861677869527 : Nat.Prime 1766955935650803283791661684702432861677869527 := by
      apply lucas_primality _ (5 : ZMod 1766955935650803283791661684702432861677869527)
      · decide +kernel
      · intro s hs hd
        rw [show (1766955935650803283791661684702432861677869527 - 1 : ℕ) = 2 * 3 * 2591 * 1268777 * 62862913 * 2852312947079 * 499608804672889 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2591), Nat.prime_dvd_prime_iff_eq hs hp1268777, Nat.prime_dvd_prime_iff_eq hs hp62862913, Nat.prime_dvd_prime_iff_eq hs hp2852312947079, Nat.prime_dvd_prime_iff_eq hs hp499608804672889] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (1638966901551711681258131394706480937134211849949090744913323221480472 : ℕ) = 2 * 2 * 2 * 3 * 9437 * 4095427736513417747 * 1766955935650803283791661684702432861677869527 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq hp9437, Nat.prime_dvd_prime_iff_eq hq hp4095427736513417747, Nat.prime_dvd_prime_iff_eq hq hp1766955935650803283791661684702432861677869527] at hd
    rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | (norm_num at hq5 <;> norm_num at h3))
  · intro hcon
    have hbase := base 120 q hq hq5 hcon
    have e : Nat.choose (3 * 120) 120 = 146374678386436931960122356695823533385940389244440180784302246722700594853749129359059273035615600 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 146374678386436931960122356695823533385940389244440180784302246722700594853749129359059273035615597 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 146374678386436931960122356695823533385940389244440180784302246722700594853749129359059273035615600)).mp hbase.symm
    have hd : q ∣ 146374678386436931960122356695823533385940389244440180784302246722700594853749129359059273035615597 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp8087 : Nat.Prime 8087 := by
      apply lucas_primality _ (5 : ZMod 8087)
      · decide +kernel
      · intro s hs hd
        rw [show (8087 - 1 : ℕ) = 2 * 13 * 311 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 311)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp1520357 : Nat.Prime 1520357 := by
      apply lucas_primality _ (2 : ZMod 1520357)
      · decide +kernel
      · intro s hs hd
        rw [show (1520357 - 1 : ℕ) = 2 * 2 * 47 * 8087 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 47), Nat.prime_dvd_prime_iff_eq hs hp8087] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp4029457 : Nat.Prime 4029457 := by
      apply lucas_primality _ (10 : ZMod 4029457)
      · decide +kernel
      · intro s hs hd
        rw [show (4029457 - 1 : ℕ) = 2 * 2 * 2 * 2 * 3 * 127 * 661 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 127), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 661)] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp59957 : Nat.Prime 59957 := by
      apply lucas_primality _ (2 : ZMod 59957)
      · decide +kernel
      · intro s hs hd
        rw [show (59957 - 1 : ℕ) = 2 * 2 * 13 * 1153 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1153)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp364031 : Nat.Prime 364031 := by
      apply lucas_primality _ (13 : ZMod 364031)
      · decide +kernel
      · intro s hs hd
        rw [show (364031 - 1 : ℕ) = 2 * 5 * 59 * 617 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 59), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 617)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp87304826669 : Nat.Prime 87304826669 := by
      apply lucas_primality _ (2 : ZMod 87304826669)
      · decide +kernel
      · intro s hs hd
        rw [show (87304826669 - 1 : ℕ) = 2 * 2 * 59957 * 364031 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp59957, Nat.prime_dvd_prime_iff_eq hs hp364031] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp49559 : Nat.Prime 49559 := by
      apply lucas_primality _ (11 : ZMod 49559)
      · decide +kernel
      · intro s hs hd
        rw [show (49559 - 1 : ℕ) = 2 * 71 * 349 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 71), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 349)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp13913 : Nat.Prime 13913 := by
      apply lucas_primality _ (3 : ZMod 13913)
      · decide +kernel
      · intro s hs hd
        rw [show (13913 - 1 : ℕ) = 2 * 2 * 2 * 37 * 47 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 37), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 47)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp27827 : Nat.Prime 27827 := by
      apply lucas_primality _ (2 : ZMod 27827)
      · decide +kernel
      · intro s hs hd
        rw [show (27827 - 1 : ℕ) = 2 * 13913 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp13913] at hd
        rcases hd with (rfl | rfl) <;> decide +kernel
    have hp11075147 : Nat.Prime 11075147 := by
      apply lucas_primality _ (2 : ZMod 11075147)
      · decide +kernel
      · intro s hs hd
        rw [show (11075147 - 1 : ℕ) = 2 * 199 * 27827 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 199), Nat.prime_dvd_prime_iff_eq hs hp27827] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp44389189177 : Nat.Prime 44389189177 := by
      apply lucas_primality _ (13 : ZMod 44389189177)
      · decide +kernel
      · intro s hs hd
        rw [show (44389189177 - 1 : ℕ) = 2 * 2 * 2 * 3 * 167 * 11075147 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 167), Nat.prime_dvd_prime_iff_eq hs hp11075147] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1311130760548074029 : Nat.Prime 1311130760548074029 := by
      apply lucas_primality _ (2 : ZMod 1311130760548074029)
      · decide +kernel
      · intro s hs hd
        rw [show (1311130760548074029 - 1 : ℕ) = 2 * 2 * 149 * 49559 * 44389189177 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 149), Nat.prime_dvd_prime_iff_eq hs hp49559, Nat.prime_dvd_prime_iff_eq hs hp44389189177] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp179951 : Nat.Prime 179951 := by
      apply lucas_primality _ (7 : ZMod 179951)
      · decide +kernel
      · intro s hs hd
        rw [show (179951 - 1 : ℕ) = 2 * 5 * 5 * 59 * 61 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 59), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 61)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp199399 : Nat.Prime 199399 := by
      apply lucas_primality _ (7 : ZMod 199399)
      · decide +kernel
      · intro s hs hd
        rw [show (199399 - 1 : ℕ) = 2 * 3 * 167 * 199 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 167), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 199)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1247861 : Nat.Prime 1247861 := by
      apply lucas_primality _ (2 : ZMod 1247861)
      · decide +kernel
      · intro s hs hd
        rw [show (1247861 - 1 : ℕ) = 2 * 2 * 5 * 43 * 1451 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 43), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1451)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp2345041 : Nat.Prime 2345041 := by
      apply lucas_primality _ (17 : ZMod 2345041)
      · decide +kernel
      · intro s hs hd
        rw [show (2345041 - 1 : ℕ) = 2 * 2 * 2 * 2 * 3 * 3 * 5 * 3257 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3257)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp14070247 : Nat.Prime 14070247 := by
      apply lucas_primality _ (3 : ZMod 14070247)
      · decide +kernel
      · intro s hs hd
        rw [show (14070247 - 1 : ℕ) = 2 * 3 * 2345041 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp2345041] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp462714142843 : Nat.Prime 462714142843 := by
      apply lucas_primality _ (5 : ZMod 462714142843)
      · decide +kernel
      · intro s hs hd
        rw [show (462714142843 - 1 : ℕ) = 2 * 3 * 3 * 3 * 3 * 7 * 29 * 14070247 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hs hp14070247] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp449741 : Nat.Prime 449741 := by
      apply lucas_primality _ (2 : ZMod 449741)
      · decide +kernel
      · intro s hs hd
        rw [show (449741 - 1 : ℕ) = 2 * 2 * 5 * 113 * 199 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 113), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 199)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp963345223 : Nat.Prime 963345223 := by
      apply lucas_primality _ (5 : ZMod 963345223)
      · decide +kernel
      · intro s hs hd
        rw [show (963345223 - 1 : ℕ) = 2 * 3 * 3 * 7 * 17 * 449741 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hs hp449741] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp3853380893 : Nat.Prime 3853380893 := by
      apply lucas_primality _ (2 : ZMod 3853380893)
      · decide +kernel
      · intro s hs hd
        rw [show (3853380893 - 1 : ℕ) = 2 * 2 * 963345223 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp963345223] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp7706761787 : Nat.Prime 7706761787 := by
      apply lucas_primality _ (2 : ZMod 7706761787)
      · decide +kernel
      · intro s hs hd
        rw [show (7706761787 - 1 : ℕ) = 2 * 3853380893 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp3853380893] at hd
        rcases hd with (rfl | rfl) <;> decide +kernel
    have hp3459164614571377 : Nat.Prime 3459164614571377 := by
      apply lucas_primality _ (5 : ZMod 3459164614571377)
      · decide +kernel
      · intro s hs hd
        rw [show (3459164614571377 - 1 : ℕ) = 2 * 2 * 2 * 2 * 3 * 3 * 3 * 1039 * 7706761787 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1039), Nat.prime_dvd_prime_iff_eq hs hp7706761787] at hd
        rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp20754987687428263 : Nat.Prime 20754987687428263 := by
      apply lucas_primality _ (3 : ZMod 20754987687428263)
      · decide +kernel
      · intro s hs hd
        rw [show (20754987687428263 - 1 : ℕ) = 2 * 3 * 3459164614571377 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp3459164614571377] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp249059852249139157 : Nat.Prime 249059852249139157 := by
      apply lucas_primality _ (2 : ZMod 249059852249139157)
      · decide +kernel
      · intro s hs hd
        rw [show (249059852249139157 - 1 : ℕ) = 2 * 2 * 3 * 20754987687428263 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp20754987687428263] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp37147582608628825621304752304119308058163077253115787 : Nat.Prime 37147582608628825621304752304119308058163077253115787 := by
      apply lucas_primality _ (2 : ZMod 37147582608628825621304752304119308058163077253115787)
      · decide +kernel
      · intro s hs hd
        rw [show (37147582608628825621304752304119308058163077253115787 - 1 : ℕ) = 2 * 3 * 3 * 43 * 71 * 131 * 179951 * 199399 * 1247861 * 462714142843 * 249059852249139157 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 43), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 71), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 131), Nat.prime_dvd_prime_iff_eq hs hp179951, Nat.prime_dvd_prime_iff_eq hs hp199399, Nat.prime_dvd_prime_iff_eq hs hp1247861, Nat.prime_dvd_prime_iff_eq hs hp462714142843, Nat.prime_dvd_prime_iff_eq hs hp249059852249139157] at hd
        rcases hd with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (146374678386436931960122356695823533385940389244440180784302246722700594853749129359059273035615597 : ℕ) = 3 * 1873 * 1520357 * 4029457 * 87304826669 * 1311130760548074029 * 37147582608628825621304752304119308058163077253115787 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1873), Nat.prime_dvd_prime_iff_eq hq hp1520357, Nat.prime_dvd_prime_iff_eq hq hp4029457, Nat.prime_dvd_prime_iff_eq hq hp87304826669, Nat.prime_dvd_prime_iff_eq hq hp1311130760548074029, Nat.prime_dvd_prime_iff_eq hq hp37147582608628825621304752304119308058163077253115787] at hd
    rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | (norm_num at hq5 <;> norm_num at h3))
