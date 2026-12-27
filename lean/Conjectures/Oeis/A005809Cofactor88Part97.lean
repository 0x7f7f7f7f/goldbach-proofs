import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent


set_option maxHeartbeats 400000 in

theorem Conjectures.Oeis.A005809Cofactor88Part97 : (∀ m q : ℕ, (m = 88 ∨ m = 97) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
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
    have hbase := base 88 q hq hq5 hcon
    have e : Nat.choose (3 * 88) 88 = 495412046417315555902140753500429150251756977576662840112123784645268880 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 495412046417315555902140753500429150251756977576662840112123784645268877 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 495412046417315555902140753500429150251756977576662840112123784645268880)).mp hbase.symm
    have hd : q ∣ 495412046417315555902140753500429150251756977576662840112123784645268877 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp5879 : Nat.Prime 5879 := by
      apply lucas_primality _ (11 : ZMod 5879)
      · decide +kernel
      · intro s hs hd
        rw [show (5879 - 1 : ℕ) = 2 * 2939 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2939)] at hd
        rcases hd with (rfl | rfl) <;> decide +kernel
    have hp70549 : Nat.Prime 70549 := by
      apply lucas_primality _ (2 : ZMod 70549)
      · decide +kernel
      · intro s hs hd
        rw [show (70549 - 1 : ℕ) = 2 * 2 * 3 * 5879 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp5879] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp6301 : Nat.Prime 6301 := by
      apply lucas_primality _ (10 : ZMod 6301)
      · decide +kernel
      · intro s hs hd
        rw [show (6301 - 1 : ℕ) = 2 * 2 * 3 * 3 * 5 * 5 * 7 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7)] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp138661 : Nat.Prime 138661 := by
      apply lucas_primality _ (6 : ZMod 138661)
      · decide +kernel
      · intro s hs hd
        rw [show (138661 - 1 : ℕ) = 2 * 2 * 3 * 5 * 2311 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2311)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp10399 : Nat.Prime 10399 := by
      apply lucas_primality _ (6 : ZMod 10399)
      · decide +kernel
      · intro s hs hd
        rw [show (10399 - 1 : ℕ) = 2 * 3 * 1733 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1733)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp63901 : Nat.Prime 63901 := by
      apply lucas_primality _ (7 : ZMod 63901)
      · decide +kernel
      · intro s hs hd
        rw [show (63901 - 1 : ℕ) = 2 * 2 * 3 * 3 * 5 * 5 * 71 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 71)] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp35883350947 : Nat.Prime 35883350947 := by
      apply lucas_primality _ (2 : ZMod 35883350947)
      · decide +kernel
      · intro s hs hd
        rw [show (35883350947 - 1 : ℕ) = 2 * 3 * 3 * 3 * 10399 * 63901 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp10399, Nat.prime_dvd_prime_iff_eq hs hp63901] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp8693 : Nat.Prime 8693 := by
      apply lucas_primality _ (2 : ZMod 8693)
      · decide +kernel
      · intro s hs hd
        rw [show (8693 - 1 : ℕ) = 2 * 2 * 41 * 53 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 53)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp683269801 : Nat.Prime 683269801 := by
      apply lucas_primality _ (13 : ZMod 683269801)
      · decide +kernel
      · intro s hs hd
        rw [show (683269801 - 1 : ℕ) = 2 * 2 * 2 * 3 * 5 * 5 * 131 * 8693 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 131), Nat.prime_dvd_prime_iff_eq hs hp8693] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp18688795596953 : Nat.Prime 18688795596953 := by
      apply lucas_primality _ (3 : ZMod 18688795596953)
      · decide +kernel
      · intro s hs hd
        rw [show (18688795596953 - 1 : ℕ) = 2 * 2 * 2 * 13 * 263 * 683269801 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 263), Nat.prime_dvd_prime_iff_eq hs hp683269801] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp1233460509398899 : Nat.Prime 1233460509398899 := by
      apply lucas_primality _ (2 : ZMod 1233460509398899)
      · decide +kernel
      · intro s hs hd
        rw [show (1233460509398899 - 1 : ℕ) = 2 * 3 * 11 * 18688795596953 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hs hp18688795596953] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp17383 : Nat.Prime 17383 := by
      apply lucas_primality _ (5 : ZMod 17383)
      · decide +kernel
      · intro s hs hd
        rw [show (17383 - 1 : ℕ) = 2 * 3 * 2897 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2897)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp24623 : Nat.Prime 24623 := by
      apply lucas_primality _ (5 : ZMod 24623)
      · decide +kernel
      · intro s hs hd
        rw [show (24623 - 1 : ℕ) = 2 * 13 * 947 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 947)] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp39499 : Nat.Prime 39499 := by
      apply lucas_primality _ (2 : ZMod 39499)
      · decide +kernel
      · intro s hs hd
        rw [show (39499 - 1 : ℕ) = 2 * 3 * 29 * 227 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 227)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp58061 : Nat.Prime 58061 := by
      apply lucas_primality _ (3 : ZMod 58061)
      · decide +kernel
      · intro s hs hd
        rw [show (58061 - 1 : ℕ) = 2 * 2 * 5 * 2903 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2903)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp818238599071381531 : Nat.Prime 818238599071381531 := by
      apply lucas_primality _ (3 : ZMod 818238599071381531)
      · decide +kernel
      · intro s hs hd
        rw [show (818238599071381531 - 1 : ℕ) = 2 * 3 * 3 * 5 * 7 * 23 * 24623 * 39499 * 58061 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 23), Nat.prime_dvd_prime_iff_eq hs hp24623, Nat.prime_dvd_prime_iff_eq hs hp39499, Nat.prime_dvd_prime_iff_eq hs hp58061] at hd
        rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp6053024000891227709798751294973 : Nat.Prime 6053024000891227709798751294973 := by
      apply lucas_primality _ (13 : ZMod 6053024000891227709798751294973)
      · decide +kernel
      · intro s hs hd
        rw [show (6053024000891227709798751294973 - 1 : ℕ) = 2 * 2 * 3 * 3 * 3 * 7 * 7 * 29 * 47 * 59 * 17383 * 818238599071381531 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 47), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 59), Nat.prime_dvd_prime_iff_eq hs hp17383, Nat.prime_dvd_prime_iff_eq hs hp818238599071381531] at hd
        rcases hd with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp2340746839866927269945431560572222380906684137156032639782863847091 : Nat.Prime 2340746839866927269945431560572222380906684137156032639782863847091 := by
      apply lucas_primality _ (6 : ZMod 2340746839866927269945431560572222380906684137156032639782863847091)
      · decide +kernel
      · intro s hs hd
        rw [show (2340746839866927269945431560572222380906684137156032639782863847091 - 1 : ℕ) = 2 * 5 * 6301 * 138661 * 35883350947 * 1233460509398899 * 6053024000891227709798751294973 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs hp6301, Nat.prime_dvd_prime_iff_eq hs hp138661, Nat.prime_dvd_prime_iff_eq hs hp35883350947, Nat.prime_dvd_prime_iff_eq hs hp1233460509398899, Nat.prime_dvd_prime_iff_eq hs hp6053024000891227709798751294973] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (495412046417315555902140753500429150251756977576662840112123784645268877 : ℕ) = 3 * 70549 * 2340746839866927269945431560572222380906684137156032639782863847091 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq hp70549, Nat.prime_dvd_prime_iff_eq hq hp2340746839866927269945431560572222380906684137156032639782863847091] at hd
    rcases hd with ((rfl | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
  · intro hcon
    have hbase := base 97 q hq hq5 hcon
    have e : Nat.choose (3 * 97) 97 = 13727786139571972187109447461645728258488652538792927444666321712172156745911500 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have h3 : q ^ 3 ∣ 13727786139571972187109447461645728258488652538792927444666321712172156745911497 := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 13727786139571972187109447461645728258488652538792927444666321712172156745911500)).mp hbase.symm
    have hd : q ∣ 13727786139571972187109447461645728258488652538792927444666321712172156745911497 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
    have hp5642398693 : Nat.Prime 5642398693 := by
      apply lucas_primality _ (11 : ZMod 5642398693)
      · decide +kernel
      · intro s hs hd
        rw [show (5642398693 - 1 : ℕ) = 2 * 2 * 3 * 3 * 7 * 47 * 359 * 1327 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 47), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 359), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1327)] at hd
        rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp22469 : Nat.Prime 22469 := by
      apply lucas_primality _ (2 : ZMod 22469)
      · decide +kernel
      · intro s hs hd
        rw [show (22469 - 1 : ℕ) = 2 * 2 * 41 * 137 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 137)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp911171 : Nat.Prime 911171 := by
      apply lucas_primality _ (2 : ZMod 911171)
      · decide +kernel
      · intro s hs hd
        rw [show (911171 - 1 : ℕ) = 2 * 5 * 13 * 43 * 163 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 43), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 163)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp78360707 : Nat.Prime 78360707 := by
      apply lucas_primality _ (2 : ZMod 78360707)
      · decide +kernel
      · intro s hs hd
        rw [show (78360707 - 1 : ℕ) = 2 * 43 * 911171 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 43), Nat.prime_dvd_prime_iff_eq hs hp911171] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp977414099080477 : Nat.Prime 977414099080477 := by
      apply lucas_primality _ (2 : ZMod 977414099080477)
      · decide +kernel
      · intro s hs hd
        rw [show (977414099080477 - 1 : ℕ) = 2 * 2 * 3 * 23 * 43 * 1051 * 78360707 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 23), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 43), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1051), Nat.prime_dvd_prime_iff_eq hs hp78360707] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp26321 : Nat.Prime 26321 := by
      apply lucas_primality _ (3 : ZMod 26321)
      · decide +kernel
      · intro s hs hd
        rw [show (26321 - 1 : ℕ) = 2 * 2 * 2 * 2 * 5 * 7 * 47 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 47)] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp4421929 : Nat.Prime 4421929 := by
      apply lucas_primality _ (11 : ZMod 4421929)
      · decide +kernel
      · intro s hs hd
        rw [show (4421929 - 1 : ℕ) = 2 * 2 * 2 * 3 * 7 * 26321 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hs hp26321] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp27595901 : Nat.Prime 27595901 := by
      apply lucas_primality _ (2 : ZMod 27595901)
      · decide +kernel
      · intro s hs hd
        rw [show (27595901 - 1 : ℕ) = 2 * 2 * 5 * 5 * 163 * 1693 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 163), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1693)] at hd
        rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp2196488068434523 : Nat.Prime 2196488068434523 := by
      apply lucas_primality _ (13 : ZMod 2196488068434523)
      · decide +kernel
      · intro s hs hd
        rw [show (2196488068434523 - 1 : ℕ) = 2 * 3 * 3 * 4421929 * 27595901 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp4421929, Nat.prime_dvd_prime_iff_eq hs hp27595901] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp51551 : Nat.Prime 51551 := by
      apply lucas_primality _ (11 : ZMod 51551)
      · decide +kernel
      · intro s hs hd
        rw [show (51551 - 1 : ℕ) = 2 * 5 * 5 * 1031 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1031)] at hd
        rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel
    have hp35081 : Nat.Prime 35081 := by
      apply lucas_primality _ (3 : ZMod 35081)
      · decide +kernel
      · intro s hs hd
        rw [show (35081 - 1 : ℕ) = 2 * 2 * 2 * 5 * 877 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 877)] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp210487 : Nat.Prime 210487 := by
      apply lucas_primality _ (5 : ZMod 210487)
      · decide +kernel
      · intro s hs hd
        rw [show (210487 - 1 : ℕ) = 2 * 3 * 35081 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs hp35081] at hd
        rcases hd with ((rfl | rfl) | rfl) <;> decide +kernel
    have hp132976846147 : Nat.Prime 132976846147 := by
      apply lucas_primality _ (3 : ZMod 132976846147)
      · decide +kernel
      · intro s hs hd
        rw [show (132976846147 - 1 : ℕ) = 2 * 3 * 71 * 1483 * 210487 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 71), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 1483), Nat.prime_dvd_prime_iff_eq hs hp210487] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp9144689253895811999 : Nat.Prime 9144689253895811999 := by
      apply lucas_primality _ (11 : ZMod 9144689253895811999)
      · decide +kernel
      · intro s hs hd
        rw [show (9144689253895811999 - 1 : ℕ) = 2 * 23 * 29 * 51551 * 132976846147 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 23), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 29), Nat.prime_dvd_prime_iff_eq hs hp51551, Nat.prime_dvd_prime_iff_eq hs hp132976846147] at hd
        rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    have hp12172433678136532262197653648657851363755074084722277863862767 : Nat.Prime 12172433678136532262197653648657851363755074084722277863862767 := by
      apply lucas_primality _ (5 : ZMod 12172433678136532262197653648657851363755074084722277863862767)
      · decide +kernel
      · intro s hs hd
        rw [show (12172433678136532262197653648657851363755074084722277863862767 - 1 : ℕ) = 2 * 3319 * 4157 * 22469 * 977414099080477 * 2196488068434523 * 9144689253895811999 by norm_num] at hd
        simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 3319), Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 4157), Nat.prime_dvd_prime_iff_eq hs hp22469, Nat.prime_dvd_prime_iff_eq hs hp977414099080477, Nat.prime_dvd_prime_iff_eq hs hp2196488068434523, Nat.prime_dvd_prime_iff_eq hs hp9144689253895811999] at hd
        rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel
    rw [show (13727786139571972187109447461645728258488652538792927444666321712172156745911497 : ℕ) = 3 * 73 * 97 * 97 * 97 * 5642398693 * 12172433678136532262197653648657851363755074084722277863862767 by norm_num] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97), Nat.prime_dvd_prime_iff_eq hq hp5642398693, Nat.prime_dvd_prime_iff_eq hq hp12172433678136532262197653648657851363755074084722277863862767] at hd
    rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> (first | exact hqm rfl | norm_num at h3)
