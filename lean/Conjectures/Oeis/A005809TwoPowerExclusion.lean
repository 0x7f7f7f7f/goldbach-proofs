import Mathlib


-- Adapted from Conjectures.Oeis.A005809PrimePowerReduction
private theorem pc_cut (p n : ℕ) (hp : p.Prime) :
    Nat.choose (3 * (p * n)) (p * n) * (∏ i ∈ (Finset.Icc 1 (p*n)).filter (fun i => ¬ p ∣ i), i) =
    Nat.choose (3 * n) n * (∏ i ∈ (Finset.Icc 1 (p*n)).filter (fun i => ¬ p ∣ i), (2*(p*n)+i)) := by
  have prod (a m : ℕ) : (∏ i ∈ Finset.Icc 1 m, (a+i)) =
      m.factorial * (a+m).choose m := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    symm
    refine Finset.prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · simp
    · intros; omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b-1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros; omega
  have cut (a : ℕ) :
      p^n * (n.factorial * (a+n).choose n) *
        (∏ i ∈ (Finset.Icc 1 (p*n)).filter (fun i => ¬ p ∣ i), (p*a+i)) =
      (p*n).factorial * (p*a+p*n).choose (p*n) := by
    rw [← prod, ← prod, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p*n)) (fun i => p ∣ i)]
    congr 1
    have he : (∏ i ∈ Finset.Icc 1 n, p) = p^n := by simp
    rw [← he, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h
    · intro b hb
      obtain ⟨hb, i, rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hb
      exact ⟨i, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt h1)),
        Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
    · intro i hi; exact Nat.mul_add _ _ _
  have h0 := cut 0
  simp only [Nat.mul_zero,Nat.zero_add,Nat.choose_self,mul_one] at h0
  have h2 := cut (2*n)
  rw [show 2*n+n = 3*n by ring, show p*(2*n) = 2*(p*n) by ring,
    show 2*(p*n)+p*n = 3*(p*n) by ring, ← h0] at h2
  apply Nat.mul_left_cancel (Nat.mul_pos (pow_pos hp.pos n) (Nat.factorial_pos n))
  exact (show _ by convert h2.symm using 1 <;> ring)




theorem Conjectures.Oeis.A005809TwoPowerExclusion : (∀ a : ℕ, 2 ≤ a → ¬ Nat.ModEq ((2 ^ a) ^ 3) (Nat.choose (3 * 2 ^ a) (2 ^ a)) 3) := by
  intro a ha h
  have hd : 8 ∣ (2^a)^3 := pow_dvd_pow_of_dvd (dvd_pow_self 2 (by omega : a ≠ 0)) 3
  have aux : ∀ k : ℕ, 1 ≤ k → (3*2^k).choose (2^k) ≡ 7 [MOD 8] := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hc : Nat.Coprime 2 (∏ i ∈ (Finset.Icc 1 (2*2^n)).filter (fun i => ¬ 2 ∣ i), i) :=
        Nat.Coprime.prod_right fun i hi =>
          Nat.prime_two.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2
      have he : 8 ∣ 2*(2*2^n) := by
        rw [← pow_succ', ← pow_succ']
        exact pow_dvd_pow 2 (show 3 ≤ n+1+1 by omega)
      rw [pow_succ' 2 n]
      refine Nat.ModEq.trans ?_ ih
      apply Nat.ModEq.cancel_right_of_coprime (hc.pow_left 3)
      rw [pc_cut 2 (2^n) Nat.prime_two]
      apply (Nat.ModEq.refl _).mul
      apply Nat.ModEq.prod
      intro i hi
      simpa using (Nat.modEq_zero_iff_dvd.mpr he).add (Nat.ModEq.refl i)
  exact (by decide : ¬ (7 ≡ 3 [MOD 8])) ((aux a (by omega)).symm.trans (h.of_dvd hd))
