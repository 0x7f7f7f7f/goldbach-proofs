import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent


set_option maxHeartbeats 400000 in

theorem Conjectures.Oeis.A005809Cofactor82Part87 : (∀ m q : ℕ, (m = 82 ∨ m = 87) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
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
    have hbase := base 82 q hq hq5 hcon
    have e : Nat.choose (3 * 82) 82 = 5425543228823511265155392007856705297991501489547173240044802987445 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 5425543228823511265155392007856705297991501489547173240044802987442 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 5425543228823511265155392007856705297991501489547173240044802987445)).mp hbase.symm
    have hd : q ∣ 5425543228823511265155392007856705297991501489547173240044802987442 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp9323 : Nat.Prime 9323 := by
      apply lucas_primality _ (2 : ZMod 9323)
      · decide +kernel
      · intro s hs hd
        rw [show (9323 - 1 : ℕ) = 2 * 59 * 79 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 59), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 79)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp81445729 : Nat.Prime 81445729 := by
      apply lucas_primality _ (11 : ZMod 81445729)
      · decide +kernel
      · intro s hs hd
        rw [show (81445729 - 1 : ℕ) = 2 * 2 * 2 * 2 * 2 * 3 * 7 * 13 * 9323 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs hp9323] at hd
        rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp403253 : Nat.Prime 403253 := by
      apply lucas_primality _ (2 : ZMod 403253)
      · decide +kernel
      · intro s hs hd
        rw [show (403253 - 1 : ℕ) = 2 * 2 * 73 * 1381 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 73), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1381)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp4518499 : Nat.Prime 4518499 := by
      apply lucas_primality _ (3 : ZMod 4518499)
      · decide +kernel
      · intro s hs hd
        rw [show (4518499 - 1 : ℕ) = 2 * 3 * 17 * 31 * 1429 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1429)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1942954571 : Nat.Prime 1942954571 := by
      apply lucas_primality _ (2 : ZMod 1942954571)
      · decide +kernel
      · intro s hs hd
        rw [show (1942954571 - 1 : ℕ) = 2 * 5 * 43 * 4518499 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 43), Nat.prime_dvd_prime_iff_eq hs hp4518499] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp69946364557 : Nat.Prime 69946364557 := by
      apply lucas_primality _ (5 : ZMod 69946364557)
      · decide +kernel
      · intro s hs hd
        rw [show (69946364557 - 1 : ℕ) = 2 * 2 * 3 * 3 * 1942954571 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp1942954571] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp308327 : Nat.Prime 308327 := by
      apply lucas_primality _ (5 : ZMod 308327)
      · decide +kernel
      · intro s hs hd
        rw [show (308327 - 1 : ℕ) = 2 * 31 * 4973 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 4973)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp154163501 : Nat.Prime 154163501 := by
      apply lucas_primality _ (2 : ZMod 154163501)
      · decide +kernel
      · intro s hs hd
        rw [show (154163501 - 1 : ℕ) = 2 * 2 * 5 * 5 * 5 * 308327 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs hp308327] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp4048025209259 : Nat.Prime 4048025209259 := by
      apply lucas_primality _ (2 : ZMod 4048025209259)
      · decide +kernel
      · intro s hs hd
        rw [show (4048025209259 - 1 : ℕ) = 2 * 19 * 691 * 154163501 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 691), Nat.prime_dvd_prime_iff_eq hs hp154163501] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp8389 : Nat.Prime 8389 := by
      apply lucas_primality _ (6 : ZMod 8389)
      · decide +kernel
      · intro s hs hd
        rw [show (8389 - 1 : ℕ) = 2 * 2 * 3 * 3 * 233 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 233)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp18793 : Nat.Prime 18793 := by
      apply lucas_primality _ (5 : ZMod 18793)
      · decide +kernel
      · intro s hs hd
        rw [show (18793 - 1 : ℕ) = 2 * 2 * 2 * 3 * 3 * 3 * 3 * 29 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp7629959 : Nat.Prime 7629959 := by
      apply lucas_primality _ (7 : ZMod 7629959)
      · decide +kernel
      · intro s hs hd
        rw [show (7629959 - 1 : ℕ) = 2 * 7 * 29 * 18793 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hs hp18793] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp512061808409 : Nat.Prime 512061808409 := by
      apply lucas_primality _ (3 : ZMod 512061808409)
      · decide +kernel
      · intro s hs hd
        rw [show (512061808409 - 1 : ℕ) = 2 * 2 * 2 * 8389 * 7629959 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs hp8389, Nat.prime_dvd_prime_iff_eq hs hp7629959] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp27560217279403235269 : Nat.Prime 27560217279403235269 := by
      apply lucas_primality _ (2 : ZMod 27560217279403235269)
      · decide +kernel
      · intro s hs hd
        rw [show (27560217279403235269 - 1 : ℕ) = 2 * 2 * 3 * 3 * 881 * 1697 * 512061808409 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 881), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1697), Nat.prime_dvd_prime_iff_eq hs hp512061808409] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp18880776443649130697113728857789966484404160515947 : Nat.Prime 18880776443649130697113728857789966484404160515947 := by
      apply lucas_primality _ (3 : ZMod 18880776443649130697113728857789966484404160515947)
      · decide +kernel
      · intro s hs hd
        rw [show (18880776443649130697113728857789966484404160515947 - 1 : ℕ) = 2 * 3 * 403253 * 69946364557 * 4048025209259 * 27560217279403235269 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp403253, Nat.prime_dvd_prime_iff_eq hs hp69946364557, Nat.prime_dvd_prime_iff_eq hs hp4048025209259, Nat.prime_dvd_prime_iff_eq hs hp27560217279403235269] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp904257204803918544192565334642784216331916914924528873340800497907 : Nat.Prime 904257204803918544192565334642784216331916914924528873340800497907 := by
      apply lucas_primality _ (2 : ZMod 904257204803918544192565334642784216331916914924528873340800497907)
      · decide +kernel
      · intro s hs hd
        rw [show (904257204803918544192565334642784216331916914924528873340800497907 - 1 : ℕ) = 2 * 3 * 3 * 3 * 3 * 947 * 3833 * 81445729 * 18880776443649130697113728857789966484404160515947 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 947), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3833), Nat.prime_dvd_prime_iff_eq hs hp81445729, Nat.prime_dvd_prime_iff_eq hs hp18880776443649130697113728857789966484404160515947] at hd
        rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (5425543228823511265155392007856705297991501489547173240044802987442 : ℕ) = 2 * 3 * 904257204803918544192565334642784216331916914924528873340800497907 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq hp904257204803918544192565334642784216331916914924528873340800497907] at hd
    rcases hd with ((rfl | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
  · intro hcon
    have hbase := base 87 q hq hq5 hcon
    have e : Nat.choose (3 * 87) 87 = 73814041494467434484592223259770401357182804155231839875837675321328000 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 73814041494467434484592223259770401357182804155231839875837675321327997 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 73814041494467434484592223259770401357182804155231839875837675321328000)).mp hbase.symm
    have hd : q ∣ 73814041494467434484592223259770401357182804155231839875837675321327997 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp89923 : Nat.Prime 89923 := by
      apply lucas_primality _ (3 : ZMod 89923)
      · decide +kernel
      · intro s hs hd
        rw [show (89923 - 1 : ℕ) = 2 * 3 * 7 * 2141 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2141)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp103900969 : Nat.Prime 103900969 := by
      apply lucas_primality _ (11 : ZMod 103900969)
      · decide +kernel
      · intro s hs hd
        rw [show (103900969 - 1 : ℕ) = 2 * 2 * 2 * 3 * 3 * 3 * 3 * 3 * 19 * 29 * 97 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 97)] at hd
        rcases hd with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp54877 : Nat.Prime 54877 := by
      apply lucas_primality _ (2 : ZMod 54877)
      · decide +kernel
      · intro s hs hd
        rw [show (54877 - 1 : ℕ) = 2 * 2 * 3 * 17 * 269 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 269)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1757929819 : Nat.Prime 1757929819 := by
      apply lucas_primality _ (2 : ZMod 1757929819)
      · decide +kernel
      · intro s hs hd
        rw [show (1757929819 - 1 : ℕ) = 2 * 3 * 19 * 281 * 54877 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 281), Nat.prime_dvd_prime_iff_eq hs hp54877] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp70111 : Nat.Prime 70111 := by
      apply lucas_primality _ (6 : ZMod 70111)
      · decide +kernel
      · intro s hs hd
        rw [show (70111 - 1 : ℕ) = 2 * 3 * 3 * 5 * 19 * 41 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 41)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp7307 : Nat.Prime 7307 := by
      apply lucas_primality _ (2 : ZMod 7307)
      · decide +kernel
      · intro s hs hd
        rw [show (7307 - 1 : ℕ) = 2 * 13 * 281 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 281)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp9294430931 : Nat.Prime 9294430931 := by
      apply lucas_primality _ (6 : ZMod 9294430931)
      · decide +kernel
      · intro s hs hd
        rw [show (9294430931 - 1 : ℕ) = 2 * 5 * 311 * 409 * 7307 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 311), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 409), Nat.prime_dvd_prime_iff_eq hs hp7307] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp43107570657979 : Nat.Prime 43107570657979 := by
      apply lucas_primality _ (7 : ZMod 43107570657979)
      · decide +kernel
      · intro s hs hd
        rw [show (43107570657979 - 1 : ℕ) = 2 * 3 * 773 * 9294430931 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 773), Nat.prime_dvd_prime_iff_eq hs hp9294430931] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp107141711491873905551 : Nat.Prime 107141711491873905551 := by
      apply lucas_primality _ (11 : ZMod 107141711491873905551)
      · decide +kernel
      · intro s hs hd
        rw [show (107141711491873905551 - 1 : ℕ) = 2 * 5 * 5 * 11 * 4519 * 43107570657979 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 4519), Nat.prime_dvd_prime_iff_eq hs hp43107570657979] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp55880123481839061843907301197 : Nat.Prime 55880123481839061843907301197 := by
      apply lucas_primality _ (2 : ZMod 55880123481839061843907301197)
      · decide +kernel
      · intro s hs hd
        rw [show (55880123481839061843907301197 - 1 : ℕ) = 2 * 2 * 3 * 7 * 13 * 151 * 3163 * 107141711491873905551 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 151), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3163), Nat.prime_dvd_prime_iff_eq hs hp107141711491873905551] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp571803835985761372007093592214455713196739 : Nat.Prime 571803835985761372007093592214455713196739 := by
      apply lucas_primality _ (2 : ZMod 571803835985761372007093592214455713196739)
      · decide +kernel
      · intro s hs hd
        rw [show (571803835985761372007093592214455713196739 - 1 : ℕ) = 2 * 3 * 3 * 79 * 197 * 521 * 70111 * 55880123481839061843907301197 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 79), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 197), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 521), Nat.prime_dvd_prime_iff_eq hs hp70111, Nat.prime_dvd_prime_iff_eq hs hp55880123481839061843907301197] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp79114728289890069115318567266634942505019082695854062031980359401209 : Nat.Prime 79114728289890069115318567266634942505019082695854062031980359401209 := by
      apply lucas_primality _ (11 : ZMod 79114728289890069115318567266634942505019082695854062031980359401209)
      · decide +kernel
      · intro s hs hd
        rw [show (79114728289890069115318567266634942505019082695854062031980359401209 - 1 : ℕ) = 2 * 2 * 2 * 3 * 3 * 3 * 3 * 13 * 89923 * 103900969 * 1757929819 * 571803835985761372007093592214455713196739 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs hp89923, Nat.prime_dvd_prime_iff_eq hs hp103900969, Nat.prime_dvd_prime_iff_eq hs hp1757929819, Nat.prime_dvd_prime_iff_eq hs hp571803835985761372007093592214455713196739] at hd
        rcases hd with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (73814041494467434484592223259770401357182804155231839875837675321327997 : ℕ) = 3 * 311 * 79114728289890069115318567266634942505019082695854062031980359401209 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 311), Nat.prime_dvd_prime_iff_eq hq hp79114728289890069115318567266634942505019082695854062031980359401209] at hd
    rcases hd with ((rfl | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
