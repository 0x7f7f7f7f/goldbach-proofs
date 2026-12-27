import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent


set_option maxHeartbeats 400000 in

theorem Conjectures.Oeis.A005809Cofactor71Part72 : (∀ m q : ℕ, (m = 71 ∨ m = 72) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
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
    have hbase := base 71 q hq hq5 hcon
    have e : Nat.choose (3 * 71) 71 = 4398450456113647047042303600390800824103610140665370590440 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 4398450456113647047042303600390800824103610140665370590437 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 4398450456113647047042303600390800824103610140665370590440)).mp hbase.symm
    have hd : q ∣ 4398450456113647047042303600390800824103610140665370590437 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp7457 : Nat.Prime 7457 := by
      apply lucas_primality _ (3 : ZMod 7457)
      · decide +kernel
      · intro s hs hd
        rw [show (7457 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 233 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 233)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp15823 : Nat.Prime 15823 := by
      apply lucas_primality _ (3 : ZMod 15823)
      · decide +kernel
      · intro s hs hd
        rw [show (15823 - 1 : ℕ) = 2 * 3 * 3 * 3 * 293 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 293)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp92717 : Nat.Prime 92717 := by
      apply lucas_primality _ (2 : ZMod 92717)
      · decide +kernel
      · intro s hs hd
        rw [show (92717 - 1 : ℕ) = 2 * 2 * 13 * 1783 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1783)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp25889 : Nat.Prime 25889 := by
      apply lucas_primality _ (3 : ZMod 25889)
      · decide +kernel
      · intro s hs hd
        rw [show (25889 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 809 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 809)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp983783 : Nat.Prime 983783 := by
      apply lucas_primality _ (10 : ZMod 983783)
      · decide +kernel
      · intro s hs hd
        rw [show (983783 - 1 : ℕ) = 2 * 19 * 25889 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs hp25889] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp9179900297 : Nat.Prime 9179900297 := by
      apply lucas_primality _ (5 : ZMod 9179900297)
      · decide +kernel
      · intro s hs hd
        rw [show (9179900297 - 1 : ℕ) = 2 * 2 * 2 * 7 * 7 * 31 * 409 * 1847 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 409), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1847)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp285101 : Nat.Prime 285101 := by
      apply lucas_primality _ (2 : ZMod 285101)
      · decide +kernel
      · intro s hs hd
        rw [show (285101 - 1 : ℕ) = 2 * 2 * 5 * 5 * 2851 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2851)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp5693 : Nat.Prime 5693 := by
      apply lucas_primality _ (2 : ZMod 5693)
      · decide +kernel
      · intro s hs hd
        rw [show (5693 - 1 : ℕ) = 2 * 2 * 1423 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1423)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp34159 : Nat.Prime 34159 := by
      apply lucas_primality _ (3 : ZMod 34159)
      · decide +kernel
      · intro s hs hd
        rw [show (34159 - 1 : ℕ) = 2 * 3 * 5693 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp5693] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp409909 : Nat.Prime 409909 := by
      apply lucas_primality _ (2 : ZMod 409909)
      · decide +kernel
      · intro s hs hd
        rw [show (409909 - 1 : ℕ) = 2 * 2 * 3 * 34159 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp34159] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp97505053831 : Nat.Prime 97505053831 := by
      apply lucas_primality _ (6 : ZMod 97505053831)
      · decide +kernel
      · intro s hs hd
        rw [show (97505053831 - 1 : ℕ) = 2 * 3 * 3 * 3 * 5 * 881 * 409909 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 881), Nat.prime_dvd_prime_iff_eq hs hp409909] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp41462337608027221437397 : Nat.Prime 41462337608027221437397 := by
      apply lucas_primality _ (5 : ZMod 41462337608027221437397)
      · decide +kernel
      · intro s hs hd
        rw [show (41462337608027221437397 - 1 : ℕ) = 2 * 2 * 3 * 3 * 13 * 3187 * 285101 * 97505053831 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3187), Nat.prime_dvd_prime_iff_eq hs hp285101, Nat.prime_dvd_prime_iff_eq hs hp97505053831] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (4398450456113647047042303600390800824103610140665370590437 : ℕ) = 3 * 71 * 71 * 71 * 7457 * 15823 * 92717 * 983783 * 9179900297 * 41462337608027221437397 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71), Nat.prime_dvd_prime_iff_eq hq hp7457, Nat.prime_dvd_prime_iff_eq hq hp15823, Nat.prime_dvd_prime_iff_eq hq hp92717, Nat.prime_dvd_prime_iff_eq hq hp983783, Nat.prime_dvd_prime_iff_eq hq hp9179900297, Nat.prime_dvd_prime_iff_eq hq hp41462337608027221437397] at hd
    rcases hd with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
  · intro hcon
    have hbase := base 72 q hq hq5 hcon
    have e : Nat.choose (3 * 72) 72 = 29483203013663884125060662682689502610286582542542788587725 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 29483203013663884125060662682689502610286582542542788587722 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 29483203013663884125060662682689502610286582542542788587725)).mp hbase.symm
    have hd : q ∣ 29483203013663884125060662682689502610286582542542788587722 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp12553 : Nat.Prime 12553 := by
      apply lucas_primality _ (5 : ZMod 12553)
      · decide +kernel
      · intro s hs hd
        rw [show (12553 - 1 : ℕ) = 2 * 2 * 2 * 3 * 523 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 523)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp91951 : Nat.Prime 91951 := by
      apply lucas_primality _ (3 : ZMod 91951)
      · decide +kernel
      · intro s hs hd
        rw [show (91951 - 1 : ℕ) = 2 * 3 * 5 * 5 * 613 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 613)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp3014813 : Nat.Prime 3014813 := by
      apply lucas_primality _ (2 : ZMod 3014813)
      · decide +kernel
      · intro s hs hd
        rw [show (3014813 - 1 : ℕ) = 2 * 2 * 31 * 41 * 593 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 593)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp182209 : Nat.Prime 182209 := by
      apply lucas_primality _ (14 : ZMod 182209)
      · decide +kernel
      · intro s hs hd
        rw [show (182209 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 2 * 3 * 13 * 73 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 73)] at hd
        rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp9839287 : Nat.Prime 9839287 := by
      apply lucas_primality _ (17 : ZMod 9839287)
      · decide +kernel
      · intro s hs hd
        rw [show (9839287 - 1 : ℕ) = 2 * 3 * 3 * 3 * 182209 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp182209] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp67882866013 : Nat.Prime 67882866013 := by
      apply lucas_primality _ (2 : ZMod 67882866013)
      · decide +kernel
      · intro s hs hd
        rw [show (67882866013 - 1 : ℕ) = 2 * 2 * 3 * 3 * 13 * 127 * 727 * 1571 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 127), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 727), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1571)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp23417 : Nat.Prime 23417 := by
      apply lucas_primality _ (3 : ZMod 23417)
      · decide +kernel
      · intro s hs hd
        rw [show (23417 - 1 : ℕ) = 2 * 2 * 2 * 2927 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2927)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp187337 : Nat.Prime 187337 := by
      apply lucas_primality _ (3 : ZMod 187337)
      · decide +kernel
      · intro s hs hd
        rw [show (187337 - 1 : ℕ) = 2 * 2 * 2 * 23417 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp23417] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp23827 : Nat.Prime 23827 := by
      apply lucas_primality _ (2 : ZMod 23827)
      · decide +kernel
      · intro s hs hd
        rw [show (23827 - 1 : ℕ) = 2 * 3 * 11 * 19 * 19 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp4670093 : Nat.Prime 4670093 := by
      apply lucas_primality _ (2 : ZMod 4670093)
      · decide +kernel
      · intro s hs hd
        rw [show (4670093 - 1 : ℕ) = 2 * 2 * 7 * 7 * 23827 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs hp23827] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp625792463 : Nat.Prime 625792463 := by
      apply lucas_primality _ (5 : ZMod 625792463)
      · decide +kernel
      · intro s hs hd
        rw [show (625792463 - 1 : ℕ) = 2 * 67 * 4670093 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 67), Nat.prime_dvd_prime_iff_eq hs hp4670093] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp26283283447 : Nat.Prime 26283283447 := by
      apply lucas_primality _ (5 : ZMod 26283283447)
      · decide +kernel
      · intro s hs hd
        rw [show (26283283447 - 1 : ℕ) = 2 * 3 * 7 * 625792463 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs hp625792463] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp39390651768885113 : Nat.Prime 39390651768885113 := by
      apply lucas_primality _ (3 : ZMod 39390651768885113)
      · decide +kernel
      · intro s hs hd
        rw [show (39390651768885113 - 1 : ℕ) = 2 * 2 * 2 * 187337 * 26283283447 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp187337, Nat.prime_dvd_prime_iff_eq hs hp26283283447] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp73672679662761145542202329849889 : Nat.Prime 73672679662761145542202329849889 := by
      apply lucas_primality _ (13 : ZMod 73672679662761145542202329849889)
      · decide +kernel
      · intro s hs hd
        rw [show (73672679662761145542202329849889 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 7 * 41 * 67882866013 * 39390651768885113 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hs hp67882866013, Nat.prime_dvd_prime_iff_eq hs hp39390651768885113] at hd
        rcases hd with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp294690718651044582168809319399557 : Nat.Prime 294690718651044582168809319399557 := by
      apply lucas_primality _ (2 : ZMod 294690718651044582168809319399557)
      · decide +kernel
      · intro s hs hd
        rw [show (294690718651044582168809319399557 - 1 : ℕ) = 2 * 2 * 73672679662761145542202329849889 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp73672679662761145542202329849889] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    rw [show (29483203013663884125060662682689502610286582542542788587722 : ℕ) = 2 * 3 * 487 * 12553 * 91951 * 3014813 * 9839287 * 294690718651044582168809319399557 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 487), Nat.prime_dvd_prime_iff_eq hq hp12553, Nat.prime_dvd_prime_iff_eq hq hp91951, Nat.prime_dvd_prime_iff_eq hq hp3014813, Nat.prime_dvd_prime_iff_eq hq hp9839287, Nat.prime_dvd_prime_iff_eq hq hp294690718651044582168809319399557] at hd
    rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
