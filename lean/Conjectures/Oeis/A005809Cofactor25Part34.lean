import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

theorem Conjectures.Oeis.A005809Cofactor25Part34 : (∀ m q : ℕ, (m = 25 ∨ m = 34) → Nat.Prime q → 5 ≤ q → q ≠ m → (m = 25 → q ≠ 5) → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq hq5 hqm h25 hcon
  have hdvd3 : q ^ 3 ∣ (m * q) ^ 3 :=
    pow_dvd_pow_of_dvd (dvd_mul_left q m) 3
  have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 :=
    hcon.of_dvd hdvd3
  have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q m hq hq5
  rw [mul_comm q m] at hdesc
  have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * m) m) 3 :=
    hdesc.symm.trans hmod
  rcases hm with rfl | rfl
  · have e : Nat.choose (3 * 25) 25 = 52588547141148893628 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 52588547141148893625 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 52588547141148893628)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 52588547141148893625 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (52588547141148893625 : ℕ) = 3 * 5 ^ 3 * 19 * 7380848721564757 by norm_num] at hqdvd
    have hp423958063 : Nat.Prime 423958063 := by
      apply lucas_primality _ (6 : ZMod 423958063)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (423958063 - 1 : ℕ) = 2 * 3 * 11 * 37 * 139 * 1249 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 11 ∨ s = 37 ∨ s = 139 ∨ s = 1249 := by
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
                    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hsdvd with h1 | hEq
                    · have hs2 := hs.two_le; omega
                    · exact Or.inr (Or.inl hEq)
                ·
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inr (Or.inl hEq))
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 139)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1249)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq)))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hp2543748379 : Nat.Prime 2543748379 := by
      apply lucas_primality _ (2 : ZMod 2543748379)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (2543748379 - 1 : ℕ) = 2 * 3 * 423958063 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 423958063 := by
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
            rcases (Nat.dvd_prime hp423958063).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (hEq))
        rcases hseq with rfl | rfl | rfl <;> decide +kernel
    have hp7380848721564757 : Nat.Prime 7380848721564757 := by
      apply lucas_primality _ (2 : ZMod 7380848721564757)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (7380848721564757 - 1 : ℕ) = 2 ^ 2 * 3 ^ 2 * 80599 * 2543748379 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 80599 ∨ s = 2543748379 := by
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
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 80599)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime hp2543748379).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (hq.prime.dvd_mul.mp h) with h | h
        ·
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
          · omega
          · omega
        ·
          have hr : q ∣ 5 := hq.prime.dvd_of_dvd_pow h
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hr with h1 | hEq
          · omega
          · exact h25 rfl hEq
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (19 ^ 3 ∣ 52588547141148893625)) hdvd
    ·
      rcases (Nat.dvd_prime hp7380848721564757).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (7380848721564757 ^ 3 ∣ 52588547141148893625)) hdvd
  · have e : Nat.choose (3 * 34) 34 = 1313114785115145455780264025 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 1313114785115145455780264022 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 1313114785115145455780264025)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 1313114785115145455780264022 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (1313114785115145455780264022 : ℕ) = 2 * 3 * 199 * 412857619331 * 2663778201173 by norm_num] at hqdvd
    have hp680229367 : Nat.Prime 680229367 := by
      apply lucas_primality _ (3 : ZMod 680229367)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (680229367 - 1 : ℕ) = 2 * 3 * 673 * 168457 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 673 ∨ s = 168457 := by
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
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 673)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 168457)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have hp412857619331 : Nat.Prime 412857619331 := by
      apply lucas_primality _ (2 : ZMod 412857619331)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (412857619331 - 1 : ℕ) = 2 * 5 * 13 * 7919 * 401039 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 5 ∨ s = 13 ∨ s = 7919 ∨ s = 401039 := by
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
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7919)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 401039)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hEq))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hp2663778201173 : Nat.Prime 2663778201173 := by
      apply lucas_primality _ (2 : ZMod 2663778201173)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (2663778201173 - 1 : ℕ) = 2 ^ 2 * 11 * 89 * 680229367 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 11 ∨ s = 89 ∨ s = 680229367 := by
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
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 89)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime hp680229367).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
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
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 199)).mp h with h1 | hEq
          · omega
          · subst hEq
            exact (by norm_num : ¬ (199 ^ 3 ∣ 1313114785115145455780264022)) hdvd
      ·
        rcases (Nat.dvd_prime hp412857619331).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (412857619331 ^ 3 ∣ 1313114785115145455780264022)) hdvd
    ·
      rcases (Nat.dvd_prime hp2663778201173).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (2663778201173 ^ 3 ∣ 1313114785115145455780264022)) hdvd
