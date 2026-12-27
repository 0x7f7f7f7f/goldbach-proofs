import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

theorem Conjectures.Oeis.A005809Cofactor26Part28 : (∀ m q : ℕ, (m = 26 ∨ m = 28) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq hq5 hqm hcon
  have hdvd3 : q ^ 3 ∣ (m * q) ^ 3 :=
    pow_dvd_pow_of_dvd (dvd_mul_left q m) 3
  have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 :=
    hcon.of_dvd hdvd3
  have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q m hq hq5
  rw [mul_comm q m] at hdesc
  have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * m) m) 3 :=
    hdesc.symm.trans hmod
  rcases hm with rfl | rfl
  · have e : Nat.choose (3 * 26) 26 = 348131422929868015284 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 348131422929868015281 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 348131422929868015284)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 348131422929868015281 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (348131422929868015281 : ℕ) = 3 * 117191 * 990210917589997 by norm_num] at hqdvd
    have hp202945343 : Nat.Prime 202945343 := by
      apply lucas_primality _ (5 : ZMod 202945343)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (202945343 - 1 : ℕ) = 2 * 47 * 2158993 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 47 ∨ s = 2158993 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 47)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2158993)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp40589068601 : Nat.Prime 40589068601 := by
      apply lucas_primality _ (3 : ZMod 40589068601)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (40589068601 - 1 : ℕ) = 2 ^ 3 * 5 ^ 2 * 202945343 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 5 ∨ s = 202945343 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              have hsr : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsr with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              have hsr : s ∣ 5 := hs.prime.dvd_of_dvd_pow hsdvd
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsr with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime hp202945343).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp990210917589997 : Nat.Prime 990210917589997 := by
      apply lucas_primality _ (5 : ZMod 990210917589997)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (990210917589997 - 1 : ℕ) = 2 ^ 2 * 3 * 19 * 107 * 40589068601 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 19 ∨ s = 107 ∨ s = 40589068601 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
                ·
                  have hsr : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsr with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inl hEq
                ·
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 107)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime hp40589068601).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hEq))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
        · omega
        · omega
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 117191)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (117191 ^ 3 ∣ 348131422929868015281)) hdvd
    ·
      rcases (Nat.dvd_prime hp990210917589997).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (990210917589997 ^ 3 ∣ 348131422929868015281)) hdvd
  · have e : Nat.choose (3 * 28) 28 = 15288835636069088887512 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 15288835636069088887509 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 15288835636069088887512)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 15288835636069088887509 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (15288835636069088887509 : ℕ) = 3 * 41108491 * 123971433185333 by norm_num] at hqdvd
    have hp41108491 : Nat.Prime 41108491 := by
      apply lucas_primality _ (2 : ZMod 41108491)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (41108491 - 1 : ℕ) = 2 * 3 ^ 2 * 5 * 73 * 6257 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 73 ∨ s = 6257 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
                ·
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inl hEq
                ·
                  have hsr : s ∣ 3 := hs.prime.dvd_of_dvd_pow hsdvd
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsr with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 73)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 6257)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hEq))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hp10538204113 : Nat.Prime 10538204113 := by
      apply lucas_primality _ (5 : ZMod 10538204113)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (10538204113 - 1 : ℕ) = 2 ^ 4 * 3 ^ 3 * 503 * 48497 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 503 ∨ s = 48497 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                have hsr : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsr with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inl hEq
              ·
                have hsr : s ∣ 3 := hs.prime.dvd_of_dvd_pow hsdvd
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsr with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 503)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 48497)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp123971433185333 : Nat.Prime 123971433185333 := by
      apply lucas_primality _ (2 : ZMod 123971433185333)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (123971433185333 - 1 : ℕ) = 2 ^ 2 * 17 * 173 * 10538204113 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 17 ∨ s = 173 ∨ s = 10538204113 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                have hsr : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsr with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inl hEq
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 173)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime hp10538204113).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
        · omega
        · omega
      ·
        rcases (Nat.dvd_prime hp41108491).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (41108491 ^ 3 ∣ 15288835636069088887509)) hdvd
    ·
      rcases (Nat.dvd_prime hp123971433185333).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (123971433185333 ^ 3 ∣ 15288835636069088887509)) hdvd
