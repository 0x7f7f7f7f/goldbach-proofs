import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumThreePrimeDivisors : (∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p * q * r ∣ n) := by
  have hsquare : ∀ p : ℕ, Nat.Prime p → (1 + ∑ j ∈ Finset.Ioo 0 (p ^ 2), j ^ (p ^ 2 - 1)) % (p ^ 2) ≠ 0 := by
    intro p hp hmod
    haveI : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hexp : p ^ 2 - 1 ≠ 0 := by
      have h4 : 4 ≤ p ^ 2 := by nlinarith
      omega
    have hdvd : p ∣ 1 + ∑ j ∈ Finset.Ioo 0 (p ^ 2), j ^ (p ^ 2 - 1) :=
      dvd_trans ⟨p, by ring⟩ (Nat.dvd_of_mod_eq_zero hmod)
    have hcast : ((1 + ∑ j ∈ Finset.Ioo 0 (p ^ 2), j ^ (p ^ 2 - 1) : ℕ) : ZMod p) = 0 := by
      obtain ⟨u, hu⟩ := hdvd
      rw [hu]
      push_cast
      simp
    have hsum_range : ∑ j ∈ Finset.Ioo 0 (p ^ 2), ((j : ZMod p)) ^ (p ^ 2 - 1)
        = ∑ j ∈ Finset.range (p ^ 2), ((j : ZMod p)) ^ (p ^ 2 - 1) := by
      apply Finset.sum_subset
      · intro x hx
        rw [Finset.mem_Ioo] at hx
        exact Finset.mem_range.mpr hx.2
      · intro x hx hxnot
        rw [Finset.mem_range] at hx
        rw [Finset.mem_Ioo] at hxnot
        push_neg at hxnot
        have hx0 : x = 0 := by
          by_contra h
          have hle := hxnot (Nat.pos_of_ne_zero h)
          omega
        rw [hx0]
        simp [hexp]
    have hblock : ∀ b : ℕ, ∑ j ∈ Finset.range (p * b), ((j : ZMod p)) ^ (p ^ 2 - 1)
        = b • ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (p ^ 2 - 1) := by
      intro b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        have hcast2 : ((p * b + a : ℕ) : ZMod p) = (a : ZMod p) := by
          push_cast
          simp
        rw [hcast2]
    have hsum0 : ∑ j ∈ Finset.range (p ^ 2), ((j : ZMod p)) ^ (p ^ 2 - 1) = 0 := by
      have hb := hblock p
      rw [show p * p = p ^ 2 by ring] at hb
      rw [hb]
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hcast
    simp only [Nat.cast_pow] at hcast
    rw [hsum_range, hsum0] at hcast
    exact one_ne_zero (α := ZMod p) (by simpa using hcast)
  have hsemi : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q → (1 + ∑ j ∈ Finset.Ioo 0 (p * q), j ^ (p * q - 1)) % (p * q) ≠ 0 := by
    intro p q hp hq hpq hmod
    have hkey : ∀ n r : ℕ, 2 ≤ n → Nat.Prime r → r ∣ n →
        (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0 → r - 1 ∣ n - 1 := by
      intro n r hn hr hdvd hmod
      by_contra hnot
      haveI : Fact r.Prime := ⟨hr⟩
      haveI : NeZero r := ⟨hr.pos.ne'⟩
      obtain ⟨t, ht⟩ := hdvd
      have hdvd2 : r ∣ n := ⟨t, ht⟩
      have hpdvd : r ∣ 1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) :=
        dvd_trans hdvd2 (Nat.dvd_of_mod_eq_zero hmod)
      have hcast : ((1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) : ℕ) : ZMod r) = 0 := by
        obtain ⟨u, hu⟩ := hpdvd
        rw [hu]
        push_cast
        simp
      -- The full residue sum vanishes since r - 1 does not divide n - 1.
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
      have hgord : orderOf g = r - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
          Nat.totient_prime hr]
      have hgne : (g : ZMod r) ^ (n - 1) ≠ 1 := by
        intro h1
        apply hnot
        rw [← hgord]
        apply orderOf_dvd_iff_pow_eq_one.mpr
        apply Units.ext
        exact h1
      have hS : ∑ a : ZMod r, a ^ (n - 1) = 0 := by
        have hperm : ∑ a : ZMod r, ((g : ZMod r) * a) ^ (n - 1)
            = ∑ a : ZMod r, a ^ (n - 1) :=
          Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod r) (Units.ne_zero g))
            (fun a : ZMod r => a ^ (n - 1))
        have hfactor : (g : ZMod r) ^ (n - 1) * ∑ a : ZMod r, a ^ (n - 1)
            = ∑ a : ZMod r, a ^ (n - 1) := by
          rw [Finset.mul_sum]
          rw [← hperm]
          apply Finset.sum_congr rfl
          intro a _
          rw [mul_pow]
        have hzero : ((g : ZMod r) ^ (n - 1) - 1) * ∑ a : ZMod r, a ^ (n - 1) = 0 := by
          rw [sub_mul, hfactor, one_mul, sub_self]
        rcases mul_eq_zero.mp hzero with h | h
        · exfalso
          apply hgne
          exact sub_eq_zero.mp h
        · exact h
      have hrange_univ : ∑ a ∈ Finset.range r, ((a : ZMod r)) ^ (n - 1)
          = ∑ a : ZMod r, a ^ (n - 1) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod r))
        · intro a _
          exact Finset.mem_univ _
        · intro a ha b hb hab
          rw [Finset.mem_range] at ha hb
          have hmodEq := (ZMod.natCast_eq_natCast_iff a b r).mp hab
          exact Nat.ModEq.eq_of_lt_of_lt hmodEq ha hb
        · intro z _
          refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
          simp [ZMod.natCast_val]
        · intro a _
          rfl
      have hsum : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod r)) ^ (n - 1) = 0 := by
        have hrange : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod r)) ^ (n - 1)
            = ∑ j ∈ Finset.range n, ((j : ZMod r)) ^ (n - 1) := by
          apply Finset.sum_subset
          · intro x hx
            rw [Finset.mem_Ioo] at hx
            exact Finset.mem_range.mpr hx.2
          · intro x hx hxnot
            rw [Finset.mem_range] at hx
            rw [Finset.mem_Ioo] at hxnot
            push_neg at hxnot
            have hx0 : x = 0 := by
              by_contra h
              have hle := hxnot (Nat.pos_of_ne_zero h); omega
            rw [hx0]
            simp [show n - 1 ≠ 0 by omega]
        rw [hrange]
        have hblock : ∀ m : ℕ, ∑ j ∈ Finset.range (r * m), ((j : ZMod r)) ^ (n - 1)
            = m • ∑ a ∈ Finset.range r, ((a : ZMod r)) ^ (n - 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have h1 : r * (m + 1) = r * m + r := by ring
            rw [h1, Finset.sum_range_add, ih]
            have h2 : ∑ i ∈ Finset.range r, (((r * m + i : ℕ) : ZMod r)) ^ (n - 1)
                = ∑ a ∈ Finset.range r, ((a : ZMod r)) ^ (n - 1) := by
              apply Finset.sum_congr rfl
              intro i _
              have hcast2 : ((r * m + i : ℕ) : ZMod r) = (i : ZMod r) := by
                push_cast
                simp
              rw [hcast2]
            rw [h2, succ_nsmul]
        have hblk := hblock t
        rw [← ht] at hblk
        rw [hblk, hrange_univ, hS, smul_zero]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hcast
      simp only [Nat.cast_pow] at hcast
      rw [hsum, add_zero] at hcast
      exact one_ne_zero hcast
    have hn : 2 ≤ p * q := by
      have h1 := hp.two_le
      have h2 := hq.two_le
      nlinarith
    have h1 : p - 1 ∣ p * q - 1 := hkey (p * q) p hn hp (dvd_mul_right p q) hmod
    have h2 : q - 1 ∣ q * p - 1 := by
      have h := hkey (p * q) q hn hq (dvd_mul_left q p) hmod
      rwa [mul_comm p q] at h
    have hstep : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → a - 1 ∣ a * b - 1 → a - 1 ∣ b - 1 := by
      intro a b ha hb hdvd
      have ha1 : 1 ≤ a := ha.one_le
      have hb1 : 1 ≤ b := hb.one_le
      have hab : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
      have eq1 : a * b - 1 = (a - 1) + a * (b - 1) := by
        rw [Nat.mul_sub, mul_one]
        omega
      have h_a : a - 1 ∣ a * (b - 1) := by
        have h := Nat.dvd_sub hdvd (dvd_refl (a - 1))
        rwa [eq1, Nat.add_sub_cancel_left] at h
      have hle : b - 1 ≤ a * (b - 1) := Nat.le_mul_of_pos_left (b - 1) (by omega)
      have eq2 : a * (b - 1) = (a - 1) * (b - 1) + (b - 1) := by
        rw [Nat.sub_mul, one_mul]
        omega
      have h := Nat.dvd_sub h_a (dvd_mul_right (a - 1) (b - 1))
      rwa [eq2, Nat.add_sub_cancel_left] at h
    have hpq1 : p - 1 ∣ q - 1 := hstep p q hp hq h1
    have hqp1 : q - 1 ∣ p - 1 := hstep q p hq hp h2
    have heq : p - 1 = q - 1 := Nat.dvd_antisymm hpq1 hqp1
    apply hpq
    have h1' := hp.two_le
    have h2' := hq.two_le
    omega
  intro n hn hnprime hmod
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨m, hm⟩ := hpdvd
  have hm1 : m ≠ 1 := by
    intro h
    apply hnprime
    rw [hm, h, mul_one]
    exact hp
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨k, hk⟩ := hqdvd
  by_cases hk1 : k = 1
  · exfalso
    have hn_eq : n = p * q := by rw [hm, hk, hk1, mul_one]
    by_cases hpq : p = q
    · apply hsquare p hp
      have hn2 : n = p ^ 2 := by rw [hn_eq, ← hpq]; ring
      rw [hn2] at hmod
      exact hmod
    · apply hsemi p q hp hq hpq
      rw [hn_eq] at hmod
      exact hmod
  · obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨t, ht⟩ := hrdvd
    refine ⟨p, q, r, hp, hq, hr, t, ?_⟩
    rw [hm, hk, ht]
    ring
