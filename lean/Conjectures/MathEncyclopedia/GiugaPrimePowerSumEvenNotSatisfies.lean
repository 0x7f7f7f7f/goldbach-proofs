import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumEvenNotSatisfies : (∀ n : ℕ, 2 < n → Even n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n ≠ 0) := by
  intro n hn heven hmod
  haveI : NeZero n := ⟨by omega⟩
  have hcast : ((1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1) : ℕ) : ZMod n) = 0 := by
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [hu]
    push_cast
    simp
  have hsum_range : ∑ j ∈ Finset.Ioo 0 n, ((j : ZMod n)) ^ (n - 1)
      = ∑ j ∈ Finset.range n, ((j : ZMod n)) ^ (n - 1) := by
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
      simp [show n - 1 ≠ 0 by omega]
  have hsum_univ : ∑ j ∈ Finset.range n, ((j : ZMod n)) ^ (n - 1)
      = ∑ a : ZMod n, a ^ (n - 1) := by
    apply Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod n))
    · intro j _
      exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have hmodeq := (ZMod.natCast_eq_natCast_iff a b n).mp hab
      exact Nat.ModEq.eq_of_lt_of_lt hmodeq ha hb
    · intro z _
      refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
      simp [ZMod.natCast_val]
    · intro j _
      rfl
  set S : ZMod n := ∑ a : ZMod n, a ^ (n - 1) with hSdef
  have h1S : 1 + S = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hcast
    simp only [Nat.cast_pow] at hcast
    rw [hsum_range, hsum_univ] at hcast
    exact hcast
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := heven
    use k - 1
    omega
  have hneg : S = -S := by
    have hperm : ∑ a : ZMod n, (-a) ^ (n - 1) = S :=
      Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a : ZMod n => a ^ (n - 1))
    have hterm : ∑ a : ZMod n, (-a) ^ (n - 1) = -S := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      exact hodd.neg_pow a
    rw [hterm] at hperm
    exact hperm.symm
  have hSeq : S = -1 := eq_neg_of_add_eq_zero_right h1S
  have h11 : (-1 : ZMod n) = 1 := by
    rw [← hSeq, hneg, hSeq, neg_neg]
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h := congrArg (fun z : ZMod n => z + 1) h11
    simp only [neg_add_cancel] at h
    have h2' : (1 : ZMod n) + 1 = 0 := h.symm
    have hcast2 : ((2 : ℕ) : ZMod n) = 1 + 1 := by norm_num
    rw [hcast2, h2']
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt hn] at hval
  simp at hval
