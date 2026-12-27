import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

theorem Conjectures.Oeis.A005809Cofactor41Part45 : (∀ n : ℕ, ((∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 41 ∧ n = 41 * q) ∨ (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 45 ∧ n = 45 * q)) → ¬ Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3) := by
  intro n hn hcon
  rcases hn with ⟨q, hq, hq5, hqm, rfl⟩ | ⟨q, hq, hq5, hqm, rfl⟩
  · have hcube : q ^ 3 ∣ (41 * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q 41) 3
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (41 * q)) (41 * q)) 3 :=
      hcon.of_dvd hcube
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q 41 hq hq5
    rw [mul_comm q 41] at hdesc
    have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * 41) 41) 3 :=
      hdesc.symm.trans hmodq
    have hchoose : Nat.choose (3 * 41) 41 = 763815805687522934372080835296593 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [hchoose] at hbase
    have hqdvd3 : q ^ 3 ∣ 763815805687522934372080835296590 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 763815805687522934372080835296593)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 763815805687522934372080835296590 := dvd_trans (dvd_pow_self q (by norm_num)) hqdvd3
    rw [show (763815805687522934372080835296590 : ℕ) = 2 * 3 * 5 * 31 * 41 ^ 3 * 9349 * 11839 * 66249749 * 1625135977 by norm_num] at hqdvd
    have hprime9349 : Nat.Prime 9349 := by
      refine lucas_primality 9349 (2 : ZMod 9349) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (9349 - 1 : ℕ) = 2 ^ 2 * 3 * 19 * 41 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 19 ∨ s = 41 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 41)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime11839 : Nat.Prime 11839 := by
      refine lucas_primality 11839 (3 : ZMod 11839) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (11839 - 1 : ℕ) = 2 * 3 * 1973 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 1973 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              have hdvdleaf := hleft
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inl heq
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inl heq)
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1973)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (heq))
        rcases hcase with rfl | rfl | rfl <;> decide +kernel
    have hprime6959 : Nat.Prime 6959 := by
      refine lucas_primality 6959 (7 : ZMod 6959) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (6959 - 1 : ℕ) = 2 * 7 ^ 2 * 71 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 7 ∨ s = 71 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              have hdvdleaf := hleft
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inl heq
            ·
              have hdvdleaf : s ∣ 7 := hs.prime.dvd_of_dvd_pow hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inl heq)
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 71)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (heq))
        rcases hcase with rfl | rfl | rfl <;> decide +kernel
    have hprime974261 : Nat.Prime 974261 := by
      refine lucas_primality 974261 (3 : ZMod 974261) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (974261 - 1 : ℕ) = 2 ^ 2 * 5 * 7 * 6959 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 5 ∨ s = 7 ∨ s = 6959 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime6959).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime66249749 : Nat.Prime 66249749 := by
      refine lucas_primality 66249749 (2 : ZMod 66249749) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (66249749 - 1 : ℕ) = 2 ^ 2 * 17 * 974261 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 17 ∨ s = 974261 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inl heq
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inl heq)
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime974261).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (heq))
        rcases hcase with rfl | rfl | rfl <;> decide +kernel
    have hprime21517 : Nat.Prime 21517 := by
      refine lucas_primality 21517 (5 : ZMod 21517) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (21517 - 1 : ℕ) = 2 ^ 2 * 3 * 11 * 163 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 11 ∨ s = 163 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime1625135977 : Nat.Prime 1625135977 := by
      refine lucas_primality 1625135977 (7 : ZMod 1625135977) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (1625135977 - 1 : ℕ) = 2 ^ 3 * 3 ^ 2 * 1049 * 21517 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 1049 ∨ s = 21517 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf : s ∣ 3 := hs.prime.dvd_of_dvd_pow hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1049)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime21517).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    rcases (hq.prime.dvd_mul.mp hqdvd) with hleft | hright
    ·
      rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
      ·
        rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
        ·
          rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
          ·
            rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
                ·
                  rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
                  ·
                    have hdvdleaf := hleft
                    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                    · omega
                    · omega
                  ·
                    have hdvdleaf := hright
                    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                    · omega
                    · omega
                ·
                  have hdvdleaf := hright
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvdleaf with hsmall | heq
                  · omega
                  · subst heq
                    exact (by norm_num : ¬ (5 ^ 3 ∣ 763815805687522934372080835296590)) hqdvd3
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp hdvdleaf with hsmall | heq
                · omega
                · subst heq
                  exact (by norm_num : ¬ (31 ^ 3 ∣ 763815805687522934372080835296590)) hqdvd3
            ·
              have hdvdleaf : q ∣ 41 := hq.prime.dvd_of_dvd_pow hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 41)).mp hdvdleaf with hsmall | heq
              · omega
              · exact hqm heq
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime9349).mp hdvdleaf with hsmall | heq
            · omega
            · subst heq
              exact (by norm_num : ¬ (9349 ^ 3 ∣ 763815805687522934372080835296590)) hqdvd3
        ·
          have hdvdleaf := hright
          rcases (Nat.dvd_prime hprime11839).mp hdvdleaf with hsmall | heq
          · omega
          · subst heq
            exact (by norm_num : ¬ (11839 ^ 3 ∣ 763815805687522934372080835296590)) hqdvd3
      ·
        have hdvdleaf := hright
        rcases (Nat.dvd_prime hprime66249749).mp hdvdleaf with hsmall | heq
        · omega
        · subst heq
          exact (by norm_num : ¬ (66249749 ^ 3 ∣ 763815805687522934372080835296590)) hqdvd3
    ·
      have hdvdleaf := hright
      rcases (Nat.dvd_prime hprime1625135977).mp hdvdleaf with hsmall | heq
      · omega
      · subst heq
        exact (by norm_num : ¬ (1625135977 ^ 3 ∣ 763815805687522934372080835296590)) hqdvd3
  · have hcube : q ^ 3 ∣ (45 * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q 45) 3
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (45 * q)) (45 * q)) 3 :=
      hcon.of_dvd hcube
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q 45 hq hq5
    rw [mul_comm q 45] at hdesc
    have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * 45) 45) 3 :=
      hdesc.symm.trans hmodq
    have hchoose : Nat.choose (3 * 45) 45 = 1513843358000051652071992705232221200 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [hchoose] at hbase
    have hqdvd3 : q ^ 3 ∣ 1513843358000051652071992705232221197 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 1513843358000051652071992705232221200)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 1513843358000051652071992705232221197 := dvd_trans (dvd_pow_self q (by norm_num)) hqdvd3
    rw [show (1513843358000051652071992705232221197 : ℕ) = 3 * 9130123 * 15200167 * 27790914793 * 130837384723 by norm_num] at hqdvd
    have hprime7459 : Nat.Prime 7459 := by
      refine lucas_primality 7459 (2 : ZMod 7459) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (7459 - 1 : ℕ) = 2 * 3 * 11 * 113 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 11 ∨ s = 113 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf := hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 113)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime29837 : Nat.Prime 29837 := by
      refine lucas_primality 29837 (2 : ZMod 29837) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (29837 - 1 : ℕ) = 2 ^ 2 * 7459 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 7459 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inl heq
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime7459).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (heq)
        rcases hcase with rfl | rfl <;> decide +kernel
    have hprime9130123 : Nat.Prime 9130123 := by
      refine lucas_primality 9130123 (3 : ZMod 9130123) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (9130123 - 1 : ℕ) = 2 * 3 ^ 2 * 17 * 29837 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 17 ∨ s = 29837 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf := hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf : s ∣ 3 := hs.prime.dvd_of_dvd_pow hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime29837).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime15200167 : Nat.Prime 15200167 := by
      refine lucas_primality 15200167 (5 : ZMod 15200167) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (15200167 - 1 : ℕ) = 2 * 3 * 977 * 2593 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 977 ∨ s = 2593 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf := hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 977)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2593)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime26929181 : Nat.Prime 26929181 := by
      refine lucas_primality 26929181 (2 : ZMod 26929181) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (26929181 - 1 : ℕ) = 2 ^ 2 * 5 * 43 * 173 * 181 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 5 ∨ s = 43 ∨ s = 173 ∨ s = 181 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
                ·
                  have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                  · have := hs.two_le; omega
                  · exact Or.inl heq
                ·
                  have hdvdleaf := hright
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvdleaf with hsmall | heq
                  · have := hs.two_le; omega
                  · exact Or.inr (Or.inl heq)
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl heq))
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 173)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 181)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (heq))))
        rcases hcase with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime27790914793 : Nat.Prime 27790914793 := by
      refine lucas_primality 27790914793 (13 : ZMod 27790914793) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (27790914793 - 1 : ℕ) = 2 ^ 3 * 3 * 43 * 26929181 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 43 ∨ s = 26929181 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inl heq
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inl heq)
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl heq))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime26929181).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (heq)))
        rcases hcase with rfl | rfl | rfl | rfl <;> decide +kernel
    have hprime5081 : Nat.Prime 5081 := by
      refine lucas_primality 5081 (3 : ZMod 5081) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (5081 - 1 : ℕ) = 2 ^ 3 * 5 * 127 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 5 ∨ s = 127 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              have hdvdleaf : s ∣ 2 := hs.prime.dvd_of_dvd_pow hleft
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inl heq
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inl heq)
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 127)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (heq))
        rcases hcase with rfl | rfl | rfl <;> decide +kernel
    have hprime10163 : Nat.Prime 10163 := by
      refine lucas_primality 10163 (2 : ZMod 10163) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (10163 - 1 : ℕ) = 2 * 5081 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 5081 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            have hdvdleaf := hleft
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inl heq
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime5081).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (heq)
        rcases hcase with rfl | rfl <;> decide +kernel
    have hprime130837384723 : Nat.Prime 130837384723 := by
      refine lucas_primality 130837384723 (2 : ZMod 130837384723) ?_ ?_
      · decide +kernel
      · intro s hs hsdvd
        have hsplit : (130837384723 - 1 : ℕ) = 2 * 3 * 11 * 131 * 1489 * 10163 := by norm_num
        rw [hsplit] at hsdvd
        have hcase : s = 2 ∨ s = 3 ∨ s = 11 ∨ s = 131 ∨ s = 1489 ∨ s = 10163 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hleft | hright
          ·
            rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
            ·
              rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
              ·
                rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
                ·
                  rcases (hs.prime.dvd_mul.mp hleft) with hleft | hright
                  ·
                    have hdvdleaf := hleft
                    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvdleaf with hsmall | heq
                    · have := hs.two_le; omega
                    · exact Or.inl heq
                  ·
                    have hdvdleaf := hright
                    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
                    · have := hs.two_le; omega
                    · exact Or.inr (Or.inl heq)
                ·
                  have hdvdleaf := hright
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hdvdleaf with hsmall | heq
                  · have := hs.two_le; omega
                  · exact Or.inr (Or.inr (Or.inl heq))
              ·
                have hdvdleaf := hright
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 131)).mp hdvdleaf with hsmall | heq
                · have := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
            ·
              have hdvdleaf := hright
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1489)).mp hdvdleaf with hsmall | heq
              · have := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime10163).mp hdvdleaf with hsmall | heq
            · have := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (heq)))))
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rcases (hq.prime.dvd_mul.mp hqdvd) with hleft | hright
    ·
      rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
      ·
        rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
        ·
          rcases (hq.prime.dvd_mul.mp hleft) with hleft | hright
          ·
            have hdvdleaf := hleft
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvdleaf with hsmall | heq
            · omega
            · omega
          ·
            have hdvdleaf := hright
            rcases (Nat.dvd_prime hprime9130123).mp hdvdleaf with hsmall | heq
            · omega
            · subst heq
              exact (by norm_num : ¬ (9130123 ^ 3 ∣ 1513843358000051652071992705232221197)) hqdvd3
        ·
          have hdvdleaf := hright
          rcases (Nat.dvd_prime hprime15200167).mp hdvdleaf with hsmall | heq
          · omega
          · subst heq
            exact (by norm_num : ¬ (15200167 ^ 3 ∣ 1513843358000051652071992705232221197)) hqdvd3
      ·
        have hdvdleaf := hright
        rcases (Nat.dvd_prime hprime27790914793).mp hdvdleaf with hsmall | heq
        · omega
        · subst heq
          exact (by norm_num : ¬ (27790914793 ^ 3 ∣ 1513843358000051652071992705232221197)) hqdvd3
    ·
      have hdvdleaf := hright
      rcases (Nat.dvd_prime hprime130837384723).mp hdvdleaf with hsmall | heq
      · omega
      · subst heq
        exact (by norm_num : ¬ (130837384723 ^ 3 ∣ 1513843358000051652071992705232221197)) hqdvd3
