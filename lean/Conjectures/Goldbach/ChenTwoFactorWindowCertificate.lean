import Mathlib

theorem Conjectures.Goldbach.ChenTwoFactorWindowCertificate : ∀ X n p q : ℕ, X ≤ n → n ≤ 2 * X → n % 6 = 4 → Nat.Prime p → Nat.Prime q → p + q = n → (∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a * b = p + 2 ∧ a ^ 5 ≤ p + 2 ∧ p + 2 ≤ a ^ 6) → (∃ c d : ℕ, Nat.Prime c ∧ Nat.Prime d ∧ c * d = q + 2 ∧ c ^ 5 ≤ q + 2 ∧ q + 2 ≤ c ^ 6) → ∃ a b c d : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ Nat.Prime d ∧ a * b = p + 2 ∧ c * d = q + 2 ∧ 5 ≤ a ∧ 5 ≤ b ∧ 5 ≤ c ∧ 5 ≤ d ∧ a < b ∧ c < d ∧ a ^ 4 ≤ b ∧ b ≤ a ^ 5 ∧ c ^ 4 ≤ d ∧ d ≤ c ^ 5 ∧ a ^ 5 ≤ p + 2 ∧ p + 2 ≤ a ^ 6 ∧ c ^ 5 ≤ q + 2 ∧ q + 2 ≤ c ^ 6 ∧ Odd p ∧ Odd q ∧ p % 6 = 5 ∧ q % 6 = 5 ∧ (p + 2) % 6 = 1 ∧ (q + 2) % 6 = 1 ∧ ¬ 3 ∣ p ∧ ¬ 3 ∣ q ∧ ¬ 3 ∣ p + 2 ∧ ¬ 3 ∣ q + 2 ∧ ((a % 6 = 1 ∧ b % 6 = 1) ∨ (a % 6 = 5 ∧ b % 6 = 5)) ∧ ((c % 6 = 1 ∧ d % 6 = 1) ∨ (c % 6 = 5 ∧ d % 6 = 5)) ∧ 3123 ≤ p ∧ 3123 ≤ q ∧ 6246 ≤ n ∧ 3123 ≤ X ∧ p < n ∧ q < n ∧ p < 2 * X ∧ q < 2 * X ∧ a ^ 5 ≤ 2 * X + 2 ∧ c ^ 5 ≤ 2 * X + 2 ∧ (p + 2).primeFactorsList.length = 2 ∧ (q + 2).primeFactorsList.length = 2 ∧ Nat.Coprime p (p + 2) ∧ Nat.Coprime q (q + 2) ∧ Nat.Coprime a b ∧ Nat.Coprime c d ∧ a ≠ b ∧ c ≠ d ∧ a < p ∧ b < p ∧ c < q ∧ d < q := by
  intro X n p q hXn hnX hn6 hp hq hsum hsplitp hsplitq
  obtain ⟨a, b, ha, hb, hab, ha5, ha6⟩ := hsplitp
  obtain ⟨c, d, hc, hd, hcd, hc5, hc6⟩ := hsplitq
  have h32a : 32 ≤ a ^ 5 := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha.two_le 5
  have h32c : 32 ≤ c ^ 5 := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ c ^ 5 := pow_le_pow_left₀ (by norm_num) hc.two_le 5
  have hp30 : 30 ≤ p := by omega
  have hq30 : 30 ≤ q := by omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hnot3p : ¬ 3 ∣ p := by
    intro hdv
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdv with h
    omega
  have hnot3q : ¬ 3 ∣ q := by
    intro hdv
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hdv with h
    omega
  have hp2mod : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hq2mod : q % 2 = 1 := Nat.odd_iff.mp hqodd
  have hp3mod : p % 3 ≠ 0 := fun h => hnot3p (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hq3mod : q % 3 ≠ 0 := fun h => hnot3q (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hp6 : p % 6 = 5 := by
    have hlt : p % 6 < 6 := Nat.mod_lt p (by norm_num)
    have hcases : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨
        p % 6 = 4 ∨ p % 6 = 5 := by omega
    have hqlt : q % 6 < 6 := Nat.mod_lt q (by norm_num)
    have hqcases : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨
        q % 6 = 4 ∨ q % 6 = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;>
      rcases hqcases with h' | h' | h' | h' | h' | h' <;> omega
  have hq6 : q % 6 = 5 := by
    have hlt : q % 6 < 6 := Nat.mod_lt q (by norm_num)
    have hcases : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨
        q % 6 = 4 ∨ q % 6 = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> omega
  have side : ∀ r x y : ℕ, Nat.Prime r → Nat.Prime x → Nat.Prime y →
      x * y = r + 2 → x ^ 5 ≤ r + 2 → r + 2 ≤ x ^ 6 → r % 6 = 5 →
      5 ≤ x ∧ 5 ≤ y ∧ x < y ∧ x ^ 4 ≤ y ∧ y ≤ x ^ 5 ∧
      ((x % 6 = 1 ∧ y % 6 = 1) ∨ (x % 6 = 5 ∧ y % 6 = 5)) ∧
      3123 ≤ r ∧ (r + 2).primeFactorsList.length = 2 ∧
      Nat.Coprime r (r + 2) ∧ Nat.Coprime x y ∧ x ≠ y ∧ x < r ∧ y < r ∧
      ¬ 3 ∣ r + 2 := by
    intro r x y hr hx hy hxy hx5 hx6 hr6
    have h32x : 32 ≤ x ^ 5 := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx.two_le 5
    have hr30 : 30 ≤ r := by omega
    have hrodd : Odd r := hr.odd_of_ne_two (by omega)
    have hr2mod : r % 2 = 1 := Nat.odd_iff.mp hrodd
    have hxne2 : x ≠ 2 := by
      intro h
      rw [h] at hxy
      omega
    have hyne2 : y ≠ 2 := by
      intro h
      rw [h] at hxy
      omega
    have hxne3 : x ≠ 3 := by
      intro h
      rw [h] at hxy
      omega
    have hyne3 : y ≠ 3 := by
      intro h
      rw [h] at hxy
      omega
    have hxne4 : x ≠ 4 := by
      intro h
      rw [h] at hx
      norm_num at hx
    have hyne4 : y ≠ 4 := by
      intro h
      rw [h] at hy
      norm_num at hy
    have hx5ge : 5 ≤ x := by
      have h1 := hx.two_le
      omega
    have hy5ge : 5 ≤ y := by
      have h1 := hy.two_le
      omega
    have hle1 : x ^ 4 ≤ y := by
      have h1 : x * x ^ 4 ≤ x * y := by
        calc x * x ^ 4 = x ^ 5 := by ring
          _ ≤ r + 2 := hx5
          _ = x * y := hxy.symm
      exact Nat.le_of_mul_le_mul_left h1 hx.pos
    have hle2 : y ≤ x ^ 5 := by
      have h2 : x * y ≤ x * x ^ 5 := by
        calc x * y = r + 2 := hxy
          _ ≤ x ^ 6 := hx6
          _ = x * x ^ 5 := by ring
      exact Nat.le_of_mul_le_mul_left h2 hx.pos
    have hx3ge : 125 ≤ x ^ 3 := by
      calc (125 : ℕ) = 5 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx5ge 3
    have hxlt : x < y := by
      have hmul : x * 125 ≤ x * x ^ 3 := Nat.mul_le_mul_left x hx3ge
      have heq : x * x ^ 3 = x ^ 4 := by ring
      omega
    have hxodd : Odd x := hx.odd_of_ne_two hxne2
    have hyodd : Odd y := hy.odd_of_ne_two hyne2
    have hx2mod : x % 2 = 1 := Nat.odd_iff.mp hxodd
    have hy2mod : y % 2 = 1 := Nat.odd_iff.mp hyodd
    have hx3mod : x % 3 ≠ 0 := by
      intro h
      have hdv : 3 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr h
      have hdv2 : 3 ∣ r + 2 := hxy ▸ Dvd.dvd.mul_right hdv y
      obtain ⟨k, hk⟩ := hdv2
      omega
    have hy3mod : y % 3 ≠ 0 := by
      intro h
      have hdv : 3 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr h
      have hdv2 : 3 ∣ r + 2 := hxy ▸ Dvd.dvd.mul_left hdv x
      obtain ⟨k, hk⟩ := hdv2
      omega
    have hprod3 : (x * y) % 3 = 1 := by
      rw [hxy]
      omega
    rw [Nat.mul_mod] at hprod3
    have hx3eqy3 : x % 3 = y % 3 := by
      have hltx : x % 3 < 3 := Nat.mod_lt x (by norm_num)
      have hlty : y % 3 < 3 := Nat.mod_lt y (by norm_num)
      have hcx : x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hcy : y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases hcx with h | h <;> rcases hcy with h' | h' <;>
        rw [h, h'] at hprod3
      · omega
      · norm_num at hprod3
      · norm_num at hprod3
      · omega
    have hpair : (x % 6 = 1 ∧ y % 6 = 1) ∨ (x % 6 = 5 ∧ y % 6 = 5) := by
      have hltx : x % 6 < 6 := Nat.mod_lt x (by norm_num)
      have hlty : y % 6 < 6 := Nat.mod_lt y (by norm_num)
      have hcx : x % 6 = 1 ∨ x % 6 = 5 := by
        have hcases : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨
            x % 6 = 4 ∨ x % 6 = 5 := by omega
        rcases hcases with h | h | h | h | h | h <;> omega
      have hcy : y % 6 = 1 ∨ y % 6 = 5 := by
        have hcases : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨
            y % 6 = 4 ∨ y % 6 = 5 := by omega
        rcases hcases with h | h | h | h | h | h <;> omega
      rcases hcx with h | h <;> rcases hcy with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · omega
      · omega
      · exact Or.inr ⟨h, h'⟩
    have hr3123 : 3123 ≤ r := by
      have h3125 : 3125 ≤ x ^ 5 := by
        calc (3125 : ℕ) = 5 ^ 5 := by norm_num
          _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx5ge 5
      omega
    have hcopr : Nat.Coprime r (r + 2) := by
      rw [hr.coprime_iff_not_dvd]
      intro hdv
      have hd2 : r ∣ 2 := by
        have h := Nat.dvd_sub hdv (dvd_refl r)
        simpa using h
      have hle := Nat.le_of_dvd (by norm_num) hd2
      omega
    have hcopxy : Nat.Coprime x y :=
      (Nat.coprime_primes hx hy).mpr (ne_of_lt hxlt)
    have hlen : (r + 2).primeFactorsList.length = 2 := by
      have hperm : List.Perm (x * y).primeFactorsList
          (x.primeFactorsList ++ y.primeFactorsList) :=
        Nat.perm_primeFactorsList_mul_of_coprime hcopxy
      have hlen2 := hperm.length_eq
      rw [Nat.primeFactorsList_prime hx, Nat.primeFactorsList_prime hy]
        at hlen2
      rw [← hxy]
      simpa using hlen2
    have hxlt_r : x < r := by
      have hmul : x * 2 ≤ x * y := Nat.mul_le_mul_left x hy.two_le
      omega
    have hylt_r : y < r := by
      have hmul : 2 * y ≤ x * y := Nat.mul_le_mul_right y hx.two_le
      omega
    have hnot3r2 : ¬ 3 ∣ r + 2 := by
      intro hdv
      obtain ⟨k, hk⟩ := hdv
      omega
    exact ⟨hx5ge, hy5ge, hxlt, hle1, hle2, hpair, hr3123, hlen, hcopr,
      hcopxy, ne_of_lt hxlt, hxlt_r, hylt_r, hnot3r2⟩
  obtain ⟨ha5ge, hb5ge, hablt, ha4leb, hblea5, hpair_ab, hp3123, hlenp,
    hcopp, hcopab, habne, haltp, hbltp, hnot3p2⟩ :=
    side p a b hp ha hb hab ha5 ha6 hp6
  obtain ⟨hc5ge, hd5ge, hcdlt, hc4led, hdlec5, hpair_cd, hq3123, hlenq,
    hcopq, hcopcd, hcdne, hcltq, hdltq, hnot3q2⟩ :=
    side q c d hq hc hd hcd hc5 hc6 hq6
  exact ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, ha5ge, hb5ge, hc5ge, hd5ge,
    hablt, hcdlt, ha4leb, hblea5, hc4led, hdlec5, ha5, ha6, hc5, hc6,
    hpodd, hqodd, hp6, hq6, by omega, by omega, hnot3p, hnot3q, hnot3p2,
    hnot3q2, hpair_ab, hpair_cd, hp3123, hq3123, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, hlenp,
    hlenq, hcopp, hcopq, hcopab, hcopcd, habne, hcdne, haltp, hbltp,
    hcltq, hdltq⟩
