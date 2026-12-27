import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

theorem Conjectures.Oeis.A005809Point125Cofactor29Part32 : (∀ n : ℕ, (n = 125 ∨ (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 29 ∧ n = 29 * q) ∨ (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 32 ∧ n = 32 * q)) → ¬ Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3) := by
  intro n hn hcon
  rcases hn with rfl | ⟨q, hq, hq5, hqm, rfl⟩ | ⟨q, hq, hq5, hqm, rfl⟩
  · have e : Nat.choose (3 * 125) 125 = 2009715161092769694287802863286538989521076966985058811473899735230265342195393228125987944313812956128 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    have hmod125 : 2009715161092769694287802863286538989521076966985058811473899735230265342195393228125987944313812956128 % (125 ^ 3) = 456128 := by decide +kernel
    rw [e] at hcon
    unfold Nat.ModEq at hcon
    rw [hmod125] at hcon
    norm_num at hcon
  · have hdvd3 : q ^ 3 ∣ (29 * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q 29) 3
    have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (29 * q)) (29 * q)) 3 :=
      hcon.of_dvd hdvd3
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q 29 hq hq5
    rw [mul_comm q 29] at hdesc
    have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * 29) 29) 3 :=
      hdesc.symm.trans hmod
    have e : Nat.choose (3 * 29) 29 = 101416867967028166758360 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 101416867967028166758357 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 101416867967028166758360)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 101416867967028166758357 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (101416867967028166758357 : ℕ) = 3 * 29 ^ 3 * 1386101220044940571 by norm_num] at hqdvd
    have hp2469629 : Nat.Prime 2469629 := by
      apply lucas_primality _ (11 : ZMod 2469629)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (2469629 - 1 : ℕ) = 2 ^ 2 * 7 * 193 * 457 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 7 ∨ s = 193 ∨ s = 457 := by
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
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 193)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 457)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp167934773 : Nat.Prime 167934773 := by
      apply lucas_primality _ (2 : ZMod 167934773)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (167934773 - 1 : ℕ) = 2 ^ 2 * 17 * 2469629 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 17 ∨ s = 2469629 := by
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
            rcases (Nat.dvd_prime hp2469629).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp343051 : Nat.Prime 343051 := by
      apply lucas_primality _ (2 : ZMod 343051)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (343051 - 1 : ℕ) = 2 * 3 * 5 ^ 2 * 2287 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 2287 := by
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
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2287)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp275126903 : Nat.Prime 275126903 := by
      apply lucas_primality _ (5 : ZMod 275126903)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (275126903 - 1 : ℕ) = 2 * 401 * 343051 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 401 ∨ s = 343051 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 401)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime hp343051).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp1386101220044940571 : Nat.Prime 1386101220044940571 := by
      apply lucas_primality _ (3 : ZMod 1386101220044940571)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (1386101220044940571 - 1 : ℕ) = 2 * 3 * 5 * 167934773 * 275126903 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 167934773 ∨ s = 275126903 := by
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
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime hp167934773).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime hp275126903).mp hsdvd with h1 | hEq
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
        have hr : q ∣ 29 := hq.prime.dvd_of_dvd_pow h
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp hr with h1 | hEq
        · omega
        · exact hqm hEq
    ·
      rcases (Nat.dvd_prime hp1386101220044940571).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (1386101220044940571 ^ 3 ∣ 101416867967028166758357)) hdvd
  · have hdvd3 : q ^ 3 ∣ (32 * q) ^ 3 :=
      pow_dvd_pow_of_dvd (dvd_mul_left q 32) 3
    have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (32 * q)) (32 * q)) 3 :=
      hcon.of_dvd hdvd3
    have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q 32 hq hq5
    rw [mul_comm q 32] at hdesc
    have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * 32) 32) 3 :=
      hdesc.symm.trans hmod
    have e : Nat.choose (3 * 32) 32 = 29701747773016666409906415 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 29701747773016666409906412 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 29701747773016666409906415)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 29701747773016666409906412 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (29701747773016666409906412 : ℕ) = 2 ^ 2 * 3 * 223 * 317 * 1021 * 34293427416833791 by norm_num] at hqdvd
    have hp18583 : Nat.Prime 18583 := by
      apply lucas_primality _ (3 : ZMod 18583)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (18583 - 1 : ℕ) = 2 * 3 * 19 * 163 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 19 ∨ s = 163 := by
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
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp2178257 : Nat.Prime 2178257 := by
      apply lucas_primality _ (3 : ZMod 2178257)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (2178257 - 1 : ℕ) = 2 ^ 4 * 109 * 1249 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 109 ∨ s = 1249 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              have hsr : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsr with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inl hEq
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 109)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inl hEq)
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1249)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp3238283986481 : Nat.Prime 3238283986481 := by
      apply lucas_primality _ (3 : ZMod 3238283986481)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (3238283986481 - 1 : ℕ) = 2 ^ 4 * 5 * 18583 * 2178257 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 5 ∨ s = 18583 ∨ s = 2178257 := by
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
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime hp18583).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime hp2178257).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp34293427416833791 : Nat.Prime 34293427416833791 := by
      apply lucas_primality _ (3 : ZMod 34293427416833791)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (34293427416833791 - 1 : ℕ) = 2 * 3 * 5 * 353 * 3238283986481 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 353 ∨ s = 3238283986481 := by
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
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 353)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime hp3238283986481).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hEq))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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
              have hr : q ∣ 2 := hq.prime.dvd_of_dvd_pow h
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hr with h1 | hEq
              · omega
              · omega
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
              · omega
              · omega
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 223)).mp h with h1 | hEq
            · omega
            · subst hEq
              exact (by norm_num : ¬ (223 ^ 3 ∣ 29701747773016666409906412)) hdvd
        ·
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 317)).mp h with h1 | hEq
          · omega
          · subst hEq
            exact (by norm_num : ¬ (317 ^ 3 ∣ 29701747773016666409906412)) hdvd
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1021)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (1021 ^ 3 ∣ 29701747773016666409906412)) hdvd
    ·
      rcases (Nat.dvd_prime hp34293427416833791).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (34293427416833791 ^ 3 ∣ 29701747773016666409906412)) hdvd
