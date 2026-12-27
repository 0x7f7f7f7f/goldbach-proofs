import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeSqLe : ∀ n p : ℕ, 2 ≤ n → Nat.Prime p → p ∣ n → p ≠ n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0 → p ^ 2 ≤ n := by
  intro n p hn hp hdvd hne hmod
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
  have heq : (p - 1) * (s + 1) + s = n - 1 := by
    rw [ht]
    have h : p * (s + 1) = (p - 1) * (s + 1) + (s + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le]
      rw [add_mul, one_mul]
    omega
  have key' : p - 1 ∣ (p - 1) * (s + 1) + s := heq ▸ key
  have hdvd_s : p - 1 ∣ s :=
    (Nat.dvd_add_iff_right (dvd_mul_right (p - 1) (s + 1))).mpr key'
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      apply hne
      rw [ht, h]
      simp
    · exact h
  have hple : p ≤ s + 1 := by
    have hle := Nat.le_of_dvd hspos hdvd_s
    have hp2 := hp.two_le
    omega
  calc p ^ 2 = p * p := by ring
    _ ≤ p * (s + 1) := Nat.mul_le_mul_left p hple
    _ = n := ht.symm
