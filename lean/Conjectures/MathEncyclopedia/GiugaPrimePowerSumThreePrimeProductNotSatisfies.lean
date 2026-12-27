import Mathlib


-- Adapted from Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeDvdQuotientSubOne

private theorem gdiv0 : ∀ n p : ℕ, 2 ≤ n → Nat.Prime p → p ∣ n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0 → p - 1 ∣ n / p - 1 := by
  intro n p hn hp hdvd hmod
  have key : p - 1 ∣ n - 1 := by
    by_contra hnot
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    obtain ⟨t, ht⟩ := hdvd
    have hdvd2 : p ∣ n := ⟨t, ht⟩
    have hpdvd : p ∣ 1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) :=
      dvd_trans hdvd2 (Nat.dvd_of_mod_eq_zero hmod)
    have hcast : ((1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) : ℕ) : ZMod p) = 0 := by
      obtain ⟨u, hu⟩ := hpdvd
      rw [hu]
      push_cast
      simp
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hgord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]
    have hgne : (g : ZMod p) ^ (n - 1) ≠ 1 := by
      intro h1
      apply hnot
      rw [← hgord]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      apply Units.ext
      exact h1
    have hS : ∑ a : ZMod p, a ^ (n - 1) = 0 := by
      have hperm : ∑ a : ZMod p, ((g : ZMod p) * a) ^ (n - 1)
          = ∑ a : ZMod p, a ^ (n - 1) :=
        Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g))
          (fun a : ZMod p => a ^ (n - 1))
      have hfactor : (g : ZMod p) ^ (n - 1) * ∑ a : ZMod p, a ^ (n - 1)
          = ∑ a : ZMod p, a ^ (n - 1) := by
        rw [Finset.mul_sum]
        rw [← hperm]
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_pow]
      have hzero : ((g : ZMod p) ^ (n - 1) - 1) * ∑ a : ZMod p, a ^ (n - 1) = 0 := by
        rw [sub_mul, hfactor, one_mul, sub_self]
      rcases mul_eq_zero.mp hzero with h | h
      · exfalso
        apply hgne
        exact sub_eq_zero.mp h
      · exact h
    have hrange_univ : ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1)
        = ∑ a : ZMod p, a ^ (n - 1) := by
      apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod p))
      · intro a _
        exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have hmodEq := (ZMod.natCast_eq_natCast_iff a b p).mp hab
        exact Nat.ModEq.eq_of_lt_of_lt hmodEq ha hb
      · intro z _
        refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
        simp [ZMod.natCast_val]
      · intro a _
        rfl
    have hsum : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod p)) ^ (n - 1) = 0 := by
      have hrange : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod p)) ^ (n - 1)
          = ∑ j ∈ Finset.range n, ((j : ZMod p)) ^ (n - 1) := by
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
      have hblock : ∀ m : ℕ, ∑ j ∈ Finset.range (p * m), ((j : ZMod p)) ^ (n - 1)
          = m • ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 : p * (m + 1) = p * m + p := by ring
          rw [h1, Finset.sum_range_add, ih]
          have h2 : ∑ i ∈ Finset.range p, (((p * m + i : ℕ) : ZMod p)) ^ (n - 1)
              = ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1) := by
            apply Finset.sum_congr rfl
            intro i _
            have hcast2 : ((p * m + i : ℕ) : ZMod p) = (i : ZMod p) := by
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
  obtain ⟨t, ht⟩ := hdvd
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp at ht
      omega
    · exact h
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hdiv : n / p = s + 1 := by
    rw [ht]
    exact Nat.mul_div_cancel_left (s + 1) hp.pos
  rw [hdiv, Nat.add_sub_cancel]
  have heq : (p - 1) * (s + 1) + s = n - 1 := by
    rw [ht]
    have h : p * (s + 1) = (p - 1) * (s + 1) + (s + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le]
      rw [add_mul, one_mul]
    omega
  have key' : p - 1 ∣ (p - 1) * (s + 1) + s := heq ▸ key
  exact (Nat.dvd_add_iff_right (dvd_mul_right (p - 1) (s + 1))).mpr key'

-- Adapted from Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeFactorDvdQuotientSubOne

private theorem gdiv1 : ∀ n p : ℕ, 2 ≤ n → Nat.Prime p → p ∣ n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0 → p ∣ n / p - 1 := by
  intro n p hn hp hdvd hmod
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨t, ht⟩ := hdvd
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp at ht
      omega
    · exact h
  have hpdvd : p ∣ 1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) :=
    dvd_trans ⟨t, ht⟩ (Nat.dvd_of_mod_eq_zero hmod)
  have hcast : ((1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) : ℕ) : ZMod p) = 0 := by
    obtain ⟨u, hu⟩ := hpdvd
    rw [hu]
    push_cast
    simp
  have hcast2 : (1 : ZMod p) + ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod p)) ^ (n - 1) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hcast
    simp only [Nat.cast_pow] at hcast
    exact hcast
  have hsum_eq : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod p)) ^ (n - 1)
      = t • ∑ a : ZMod p, a ^ (n - 1) := by
    have hrange_univ : ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1)
        = ∑ a : ZMod p, a ^ (n - 1) := by
      apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod p))
      · intro a _
        exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have hmodEq := (ZMod.natCast_eq_natCast_iff a b p).mp hab
        exact Nat.ModEq.eq_of_lt_of_lt hmodEq ha hb
      · intro z _
        refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
        simp [ZMod.natCast_val]
      · intro a _
        rfl
    have hrange : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod p)) ^ (n - 1)
        = ∑ j ∈ Finset.range n, ((j : ZMod p)) ^ (n - 1) := by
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
    have hblock : ∀ m : ℕ, ∑ j ∈ Finset.range (p * m), ((j : ZMod p)) ^ (n - 1)
        = m • ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : p * (m + 1) = p * m + p := by ring
        rw [h1, Finset.sum_range_add, ih]
        have h2 : ∑ i ∈ Finset.range p, (((p * m + i : ℕ) : ZMod p)) ^ (n - 1)
            = ∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          have hcast2 : ((p * m + i : ℕ) : ZMod p) = (i : ZMod p) := by
            push_cast
            simp
          rw [hcast2]
        rw [h2, succ_nsmul]
    have hblk := hblock t
    rw [← ht] at hblk
    rw [hrange, hblk, hrange_univ]
  have key : p - 1 ∣ n - 1 := by
    by_contra hnot
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hgord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]
    have hgne : (g : ZMod p) ^ (n - 1) ≠ 1 := by
      intro h1
      apply hnot
      rw [← hgord]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      apply Units.ext
      exact h1
    have hS : ∑ a : ZMod p, a ^ (n - 1) = 0 := by
      have hperm : ∑ a : ZMod p, ((g : ZMod p) * a) ^ (n - 1)
          = ∑ a : ZMod p, a ^ (n - 1) :=
        Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g))
          (fun a : ZMod p => a ^ (n - 1))
      have hfactor : (g : ZMod p) ^ (n - 1) * ∑ a : ZMod p, a ^ (n - 1)
          = ∑ a : ZMod p, a ^ (n - 1) := by
        rw [Finset.mul_sum]
        rw [← hperm]
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_pow]
      have hzero : ((g : ZMod p) ^ (n - 1) - 1) * ∑ a : ZMod p, a ^ (n - 1) = 0 := by
        rw [sub_mul, hfactor, one_mul, sub_self]
      rcases mul_eq_zero.mp hzero with h | h
      · exfalso
        apply hgne
        exact sub_eq_zero.mp h
      · exact h
    rw [hsum_eq, hS, smul_zero, add_zero] at hcast2
    exact one_ne_zero hcast2
  have hterm : ∀ a : ZMod p, a ≠ 0 → a ^ (n - 1) = 1 := by
    intro a ha
    obtain ⟨k, hk⟩ := key
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow]
  have herase : ∑ a ∈ Finset.univ.erase (0 : ZMod p), a ^ (n - 1)
      = ((p - 1 : ℕ) : ZMod p) := by
    trans ∑ _a ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p)
    · apply Finset.sum_congr rfl
      intro a ha
      exact hterm a (Finset.mem_erase.mp ha).1
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card p]
      simp
  have hSval : ∑ a : ZMod p, a ^ (n - 1) = -1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun a : ZMod p => a ^ (n - 1))
      (Finset.mem_univ 0)
    have h0 : (0 : ZMod p) ^ (n - 1) = 0 := zero_pow (show n - 1 ≠ 0 by omega)
    rw [h0, zero_add, herase] at hsplit
    rw [← hsplit]
    have h1 : (((p - 1 : ℕ) : ZMod p) + 1) = 0 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self p]
      simp
    exact eq_neg_of_add_eq_zero_left h1
  rw [hsum_eq, hSval] at hcast2
  have htcast : (t : ZMod p) = 1 := by
    have hneg : t • (-1 : ZMod p) = -((t : ℕ) : ZMod p) := by
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [hneg] at hcast2
    have hsub : (1 : ZMod p) - (t : ZMod p) = 0 := by
      rw [sub_eq_add_neg]
      exact hcast2
    exact (sub_eq_zero.mp hsub).symm
  have hmodeq : t % p = 1 := by
    have htcast' : ((t : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact htcast
    have h := (ZMod.natCast_eq_natCast_iff t 1 p).mp htcast'
    rw [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by exact hp.one_lt)] at h
    exact h
  have hteq : t - 1 = p * (t / p) := by
    have h := Nat.div_add_mod t p
    omega
  rw [ht, Nat.mul_div_cancel_left t hp.pos, hteq]
  exact dvd_mul_right p (t / p)


theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumThreePrimeProductNotSatisfies : (∀ p q r : ℕ, Nat.Prime p → Nat.Prime q → Nat.Prime r → p ≠ q → p ≠ r → q ≠ r → (1 + ∑ j ∈ Finset.Ioo 0 (p * q * r), j ^ (p * q * r - 1)) % (p * q * r) ≠ 0) := by
  intro p q r hp hq hr hpq hpr hqr H
  have bad (a b c : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c)
      (ac : a < c) (bc : b < c) (e : p*q*r = a*b*c) : False := by
    rw [e] at H
    have hab := ha.two_le.trans (Nat.le_mul_of_pos_right a hb.pos)
    have hn := hab.trans (Nat.le_mul_of_pos_right _ hc.pos)
    have u := gdiv0 _ c hn hc (dvd_mul_left c (a*b)) H
    have v := gdiv1 _ c hn hc (dvd_mul_left c (a*b)) H
    rw [Nat.mul_div_cancel _ hc.pos] at u v
    have hcop : Nat.Coprime c (c-1) := hc.coprime_iff_not_dvd.mpr (by
      intro hx
      have ht := hc.two_le
      have := Nat.le_of_dvd (by omega) hx
      omega)
    have hl := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd v u)
    have hu := Nat.mul_le_mul ac.le (show b ≤ c-1 by omega)
    omega
  by_cases u : p < r
  · by_cases v : q < r
    · exact bad p q r hp hq hr u v rfl
    · exact bad p r q hp hr hq (by omega) (by omega) (by ring)
  · by_cases v : p < q
    · exact bad p r q hp hr hq v (by omega) (by ring)
    · exact bad q r p hq hr hp (by omega) (by omega) (by ring)
