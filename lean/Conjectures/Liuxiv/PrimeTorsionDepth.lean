import Mathlib

theorem Conjectures.Liuxiv.PrimeTorsionDepth : (∀ (K : Type) [NormedField K] [CharZero K] [IsUltrametricDist K]
  (p : ℕ), Nat.Prime p → ‖(p : K)‖ < 1 →
  (∀ (r : ℕ) (z : K), Nat.Prime r → IsPrimitiveRoot z r →
    ‖z - 1‖ ^ (r - 1) = if r = p then ‖(p : K)‖ else 1) ∧
  ∀ (z : K) (n : ℕ), 0 < n → z ^ n = 1 → ‖z - 1‖ ≤ ‖(p : K)‖ ^ 2 → z = 1) := by
  intro K _ _ _ p hp hp1
  have un (z : K) (n : ℕ) (hn : 0 < n) (hz : z ^ n = 1) : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow, hz, norm_one, one_pow]
  have bound (z : K) (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ ‖z - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show z ^ (n+1) - 1 = (z ^ n - 1) * z + (z - 1) by rw [pow_succ]; ring]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_mul, hz, mul_one]
      exact max_le ih le_rfl
  have primeNorm (r : ℕ) (hr : r.Prime) (hne : r ≠ p) : ‖(r : K)‖ = 1 := by
    have cop := (Nat.coprime_primes hr hp).mpr hne
    have e := Nat.gcd_eq_gcd_ab r p
    rw [cop.gcd_eq_one] at e
    have e' := congrArg (fun t : ℤ => (t : K)) e
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Nat.cast_one, Int.cast_one] at e'
    apply le_antisymm (IsUltrametricDist.norm_natCast_le_one K r)
    by_contra! hr1
    have h := IsUltrametricDist.norm_add_le_max ((r : K) * (Nat.gcdA r p : K))
      ((p : K) * (Nat.gcdB r p : K))
    rw [← e', norm_one, norm_mul, norm_mul] at h
    exact (not_lt_of_ge h) (max_lt
      ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)).trans_lt hr1)
      ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)).trans_lt hp1))
  have main (r : ℕ) (z : K) (hr : r.Prime) (hz : IsPrimitiveRoot z r) :
      ‖z - 1‖ ^ (r-1) = if r = p then ‖(p : K)‖ else 1 := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    have u := un z r hr.pos hz.pow_eq_one
    have eq : ∏ i ∈ Finset.range (r-1), (1 - z ^ (i+1)) = (r : K) := by
      have j : IsPrimitiveRoot z (r - 1 + 1) := by rwa [Nat.sub_add_cancel hr.pos]
      simpa only [← Nat.cast_add_one, Nat.sub_add_cancel hr.pos] using j.prod_one_sub_pow_eq_order
    have same (i : ℕ) (hi : i ∈ Finset.range (r-1)) :
        ‖1 - z ^ (i+1)‖ = ‖z - 1‖ := by
      rw [norm_sub_rev]
      have lt := Finset.mem_range.mp hi
      have hc := (Nat.coprime_of_lt_prime (Nat.succ_ne_zero i) (by omega) hr).symm
      obtain ⟨j, _, hj⟩ := (hz.pow_of_coprime (i+1) hc).eq_pow_of_pow_eq_one hz.pow_eq_one
      refine le_antisymm (bound _ u _) ?_
      have hh := bound (z ^ (i+1)) (by rw [norm_pow,u,one_pow]) j
      rw [hj] at hh
      exact hh
    have he := congrArg norm eq
    rw [norm_prod, Finset.prod_congr rfl same, Finset.prod_const, Finset.card_range] at he
    rw [he]
    split
    · subst r; rfl
    · exact primeNorm r hr (by assumption)
  refine ⟨main, ?_⟩
  intro z n hn hz hs
  by_contra hne
  have ho : 0 < orderOf z := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hz) hn
  obtain ⟨r,hr,k,hk⟩ := Nat.exists_prime_and_dvd (show orderOf z ≠ 1 by simpa using hne)
  have hprim : IsPrimitiveRoot (z ^ k) r :=
    IsPrimitiveRoot.pow ho (IsPrimitiveRoot.orderOf z) (hk.trans (Nat.mul_comm _ _))
  have hl := main r _ hr hprim
  have hpos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have step := (bound z (un z n hn hz) k).trans hs
  have small : ‖z ^ k - 1‖ < ‖(p : K)‖ := step.trans_lt (by nlinarith)
  have lt := (pow_le_of_le_one (norm_nonneg _) (small.le.trans hp1.le)
    (show r - 1 ≠ 0 from Nat.sub_ne_zero_of_lt hr.one_lt)).trans_lt small
  rw [hl] at lt
  split at lt
  · exact lt_irrefl _ lt
  · exact (not_lt_of_ge hp1.le) lt
