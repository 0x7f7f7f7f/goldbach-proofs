import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeSqDvd : (∀ n p : ℕ, Nat.Prime p → p ^ 2 ∣ n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n ≠ 0) := by
  intro n p hp hdvd hmod
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨t, ht⟩ := hdvd
  have hn : n = p * (p * t) := by rw [ht]; ring
  have hnpos : 2 ≤ n := by
    rw [ht]
    have htpos : 1 ≤ t := by
      by_contra h
      push_neg at h
      interval_cases t
      rw [ht] at hmod
      simp at hmod
    calc 2 ≤ p ^ 2 := by
          have : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
          exact le_trans (by norm_num) this
      _ ≤ p ^ 2 * t := Nat.le_mul_of_pos_right _ htpos
  have hpdvd : p ∣ 1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) := by
    have hndvd : n ∣ 1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) :=
      Nat.dvd_of_mod_eq_zero hmod
    exact dvd_trans (by rw [hn]; exact Dvd.intro _ rfl) hndvd
  have hcast : ((1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) : ℕ) : ZMod p) = 0 := by
    obtain ⟨u, hu⟩ := hpdvd
    rw [hu]
    push_cast
    simp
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
          have : ((p * m + i : ℕ) : ZMod p) = (i : ZMod p) := by
            push_cast
            simp
          rw [this]
        rw [h2, succ_nsmul]
    have hblk := hblock (p * t)
    rw [← hn] at hblk
    rw [hblk]
    have : (p * t) • (∑ a ∈ Finset.range p, ((a : ZMod p)) ^ (n - 1)) = 0 := by
      rw [mul_nsmul]
      simp
    exact this
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hcast
  simp only [Nat.cast_pow] at hcast
  rw [hsum, add_zero] at hcast
  exact one_ne_zero hcast
