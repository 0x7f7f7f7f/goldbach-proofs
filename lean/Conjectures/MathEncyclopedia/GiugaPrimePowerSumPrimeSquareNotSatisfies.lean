import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeSquareNotSatisfies : (∀ p : ℕ, Nat.Prime p → (1 + ∑ j ∈ Finset.Ioo 0 (p ^ 2), j ^ (p ^ 2 - 1)) % (p ^ 2) ≠ 0) := by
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
