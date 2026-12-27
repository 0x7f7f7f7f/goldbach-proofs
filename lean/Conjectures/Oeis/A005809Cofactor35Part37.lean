import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

theorem Conjectures.Oeis.A005809Cofactor35Part37 : (∀ n : ℕ, ((∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 35 ∧ n = 35 * q) ∨ (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 37 ∧ n = 37 * q)) → ¬ Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3) := by
  intro n hn hcon
  rcases hn with ⟨q, hq, hq5, hqm, rfl⟩ | ⟨q, hq, hq5, hqm, rfl⟩
  · have hdvd3 : q ^ 3 ∣ (35 * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q 35) 3
    have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (35 * q)) (35 * q)) 3 :=
      hcon.of_dvd hdvd3
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q 35 hq hq5
    rw [mul_comm q 35] at hdesc
    have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * 35) 35) 3 :=
      hdesc.symm.trans hmod
    have e : Nat.choose (3 * 35) 35 = 8736699116865489516967818780 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 8736699116865489516967818777 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 8736699116865489516967818780)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 8736699116865489516967818777 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (8736699116865489516967818777 : ℕ) = 3 * 1151 * 2530176402219950627560909 by norm_num] at hqdvd
    have hp35509 : Nat.Prime 35509 := by
      apply lucas_primality _ (2 : ZMod 35509)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (35509 - 1 : ℕ) = 2 ^ 2 * 3 * 11 * 269 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 11 ∨ s = 269 := by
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
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 269)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp80473 : Nat.Prime 80473 := by
      apply lucas_primality _ (5 : ZMod 80473)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (80473 - 1 : ℕ) = 2 ^ 3 * 3 * 7 * 479 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 7 ∨ s = 479 := by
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
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 479)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp34499 : Nat.Prime 34499 := by
      apply lucas_primality _ (2 : ZMod 34499)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (34499 - 1 : ℕ) = 2 * 47 * 367 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 47 ∨ s = 367 := by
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
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 367)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp4780898429060107 : Nat.Prime 4780898429060107 := by
      apply lucas_primality _ (2 : ZMod 4780898429060107)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (4780898429060107 - 1 : ℕ) = 2 * 3 ^ 2 * 29 * 3299 * 80473 * 34499 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 29 ∨ s = 3299 ∨ s = 80473 ∨ s = 34499 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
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
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inr (Or.inl hEq))
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3299)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
            ·
              rcases (Nat.dvd_prime hp80473).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
          ·
            rcases (Nat.dvd_prime hp34499).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq)))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hp28685390574360643 : Nat.Prime 28685390574360643 := by
      apply lucas_primality _ (2 : ZMod 28685390574360643)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (28685390574360643 - 1 : ℕ) = 2 * 3 * 4780898429060107 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 4780898429060107 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime hp4780898429060107).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp2530176402219950627560909 : Nat.Prime 2530176402219950627560909 := by
      apply lucas_primality _ (10 : ZMod 2530176402219950627560909)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (2530176402219950627560909 - 1 : ℕ) = 2 ^ 2 * 3 ^ 3 * 23 * 35509 * 28685390574360643 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 23 ∨ s = 35509 ∨ s = 28685390574360643 := by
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
                  have hsr : s ∣ 3 := hs.prime.dvd_of_dvd_pow hsdvd
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsr with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime hp35509).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime hp28685390574360643).mp hsdvd with h1 | hEq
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
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1151)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (1151 ^ 3 ∣ 8736699116865489516967818777)) hdvd
    ·
      rcases (Nat.dvd_prime hp2530176402219950627560909).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (2530176402219950627560909 ^ 3 ∣ 8736699116865489516967818777)) hdvd
  · have hdvd3 : q ^ 3 ∣ (37 * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q 37) 3
    have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (37 * q)) (37 * q)) 3 :=
      hcon.of_dvd hdvd3
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q 37 hq hq5
    rw [mul_comm q 37] at hdesc
    have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * 37) 37) 3 :=
      hdesc.symm.trans hmod
    have e : Nat.choose (3 * 37) 37 = 387215995962640891152850769025 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 387215995962640891152850769022 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 387215995962640891152850769025)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 387215995962640891152850769022 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (387215995962640891152850769022 : ℕ) = 2 * 3 * 37 ^ 3 * 271 * 12113 * 388128790687770023 by norm_num] at hqdvd
    have hp12113 : Nat.Prime 12113 := by
      apply lucas_primality _ (3 : ZMod 12113)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (12113 - 1 : ℕ) = 2 ^ 4 * 757 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 757 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            have hsr : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsr with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inl hEq
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 757)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (hEq)
        rcases hseq with rfl | rfl <;> decide +kernel
    have hp7951 : Nat.Prime 7951 := by
      apply lucas_primality _ (6 : ZMod 7951)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (7951 - 1 : ℕ) = 2 * 3 * 5 ^ 2 * 53 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 53 := by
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
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              have hsr : s ∣ 5 := hs.prime.dvd_of_dvd_pow hsdvd
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsr with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 53)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp185369 : Nat.Prime 185369 := by
      apply lucas_primality _ (3 : ZMod 185369)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (185369 - 1 : ℕ) = 2 ^ 3 * 17 * 29 * 47 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 17 ∨ s = 29 ∨ s = 47 := by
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
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 47)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp2595167 : Nat.Prime 2595167 := by
      apply lucas_primality _ (5 : ZMod 2595167)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (2595167 - 1 : ℕ) = 2 * 7 * 185369 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 7 ∨ s = 185369 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime hp185369).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp17642217758535001 : Nat.Prime 17642217758535001 := by
      apply lucas_primality _ (13 : ZMod 17642217758535001)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (17642217758535001 - 1 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 ^ 4 * 19 * 7951 * 2595167 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 19 ∨ s = 7951 ∨ s = 2595167 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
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
                    have hsr : s ∣ 3 := hs.prime.dvd_of_dvd_pow hsdvd
                    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsr with h1 | hEq
                    · have hs2 := hs.two_le; omega
                    · exact Or.inr (Or.inl hEq)
                ·
                  have hsr : s ∣ 5 := hs.prime.dvd_of_dvd_pow hsdvd
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsr with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inr (Or.inl hEq))
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
            ·
              rcases (Nat.dvd_prime hp7951).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
          ·
            rcases (Nat.dvd_prime hp2595167).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq)))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hp388128790687770023 : Nat.Prime 388128790687770023 := by
      apply lucas_primality _ (5 : ZMod 388128790687770023)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (388128790687770023 - 1 : ℕ) = 2 * 11 * 17642217758535001 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 11 ∨ s = 17642217758535001 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime hp17642217758535001).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (hq.prime.dvd_mul.mp h) with h | h
        ·
          rcases (hq.prime.dvd_mul.mp h) with h | h
          ·
            rcases (hq.prime.dvd_mul.mp h) with h | h
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h with h1 | hEq
              · omega
              · omega
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
              · omega
              · omega
          ·
            have hr : q ∣ 37 := hq.prime.dvd_of_dvd_pow h
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp hr with h1 | hEq
            · omega
            · exact hqm hEq
        ·
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 271)).mp h with h1 | hEq
          · omega
          · subst hEq
            exact (by norm_num : ¬ (271 ^ 3 ∣ 387215995962640891152850769022)) hdvd
      ·
        rcases (Nat.dvd_prime hp12113).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (12113 ^ 3 ∣ 387215995962640891152850769022)) hdvd
    ·
      rcases (Nat.dvd_prime hp388128790687770023).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (388128790687770023 ^ 3 ∣ 387215995962640891152850769022)) hdvd
