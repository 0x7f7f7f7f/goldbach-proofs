import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

theorem Conjectures.Oeis.A005809Cofactor22Part31 : (∀ m q : ℕ, (m = 22 ∨ m = 31) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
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
  · have e : Nat.choose (3 * 22) 22 = 182183167981760400 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 182183167981760397 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 182183167981760400)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 182183167981760397 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (182183167981760397 : ℕ) = 3 * 439 * 138331942279241 by norm_num] at hqdvd
    have hp138331942279241 : Nat.Prime 138331942279241 := by
      apply lucas_primality _ (3 : ZMod 138331942279241)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (138331942279241 - 1 : ℕ) = 2 ^ 3 * 5 * 2027 * 80557 * 21179 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 5 ∨ s = 2027 ∨ s = 80557 ∨ s = 21179 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
                ·
                  have hs2 : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hs2 with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inl hEq
                ·
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2027)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 80557)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 21179)).mp hsdvd with h1 | hEq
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
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 439)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (439 ^ 3 ∣ 182183167981760397)) hdvd
    ·
      rcases (Nat.dvd_prime hp138331942279241).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (138331942279241 ^ 3 ∣ 182183167981760397)) hdvd
  · have e : Nat.choose (3 * 31) 31 = 4470229452064322469755232 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 4470229452064322469755229 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 4470229452064322469755232)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 4470229452064322469755229 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (4470229452064322469755229 : ℕ) = 3 * 31 ^ 3 * 2591401 * 19301402054873 by norm_num] at hqdvd
    have hp72822289 : Nat.Prime 72822289 := by
      apply lucas_primality _ (23 : ZMod 72822289)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (72822289 - 1 : ℕ) = 2 ^ 4 * 3 * 7 * 11 * 17 * 19 * 61 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 3 ∨ s = 7 ∨ s = 11 ∨ s = 17 ∨ s = 19 ∨ s = 61 := by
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
                    rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
                    ·
                      have hs2 : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hs2 with h1 | hEq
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
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 61)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq))))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hp19301402054873 : Nat.Prime 19301402054873 := by
      apply lucas_primality _ (3 : ZMod 19301402054873)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (19301402054873 - 1 : ℕ) = 2 ^ 3 * 7 * 4733 * 72822289 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 7 ∨ s = 4733 ∨ s = 72822289 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                have hs2 : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hs2 with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inl hEq
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 4733)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime hp72822289).mp hsdvd with h1 | hEq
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
          have h31 : q ∣ 31 := hq.prime.dvd_of_dvd_pow h
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp h31 with h1 | hEq
          · omega
          · exact hqm hEq
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2591401)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (2591401 ^ 3 ∣ 4470229452064322469755229)) hdvd
    ·
      rcases (Nat.dvd_prime hp19301402054873).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (19301402054873 ^ 3 ∣ 4470229452064322469755229)) hdvd
