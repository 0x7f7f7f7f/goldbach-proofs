import Mathlib

theorem Conjectures.ArxivProblems.EvenBandPrimorialOmegaBound : ((∀ M K : ℕ, 0 < M → 2 ≤ K → K ^ M.primeFactors.card ≤ K ^ K * M) ∧ (∀ t : ℕ, 5 * (2 ^ (6 * t - 1) + 1).primeFactors.card ≤ 3 * t + 5120) ∧ (∀ c : ℕ, 0 < c → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → c * (2 ^ (6 * t - 1) + 1).primeFactors.card ≤ t)) := by
  have main (M K : ℕ) (hm : 0 < M) (hk : 2 ≤ K) :
      K ^ M.primeFactors.card ≤ K ^ K * M := by
    let s := M.primeFactors
    let a := s.filter (fun p => p < K)
    let b := s.filter (fun p => ¬p < K)
    have ha : a.card ≤ K := by
      rw [← Finset.card_range K]
      exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    have hb : K ^ b.card ≤ M := by
      calc
        _ = ∏ _p ∈ b, K := by simp
        _ ≤ ∏ p ∈ b, p := Finset.prod_le_prod (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
        _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
        _ ≤ M := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M)
    have h : M.primeFactors.card = a.card + b.card :=
      (Finset.card_filter_add_card_filter_not (s := s) (fun p => p < K)).symm
    rw [h, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha) hb
  have aux (t r : ℕ) (ht : 0 < t) (hr : 0 < r) :
      r * (2 ^ (6 * t - 1) + 1).primeFactors.card ≤ r * 2 ^ r + 6 * t := by
    have htail : 2 ^ (6*t-1) + 1 ≤ 2 ^ (6*t) := by
      have h := (Nat.pow_lt_pow_right (a := 2) (by decide : 1 < (2 : ℕ)) (show 6*t-1 < 6*t by omega))
      omega
    have hK : 2 ≤ 2 ^ r := by simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr)
    have h := (main _ _ (Nat.succ_pos _) hK).trans (Nat.mul_le_mul_left _ htail)
    rw [← pow_mul, ← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h
  refine ⟨main, ?_, ?_⟩
  · intro t
    by_cases h : t = 0
    · subst t
      change 5 * (Nat.primeFactors 2).card ≤ 5120
      norm_num [Nat.prime_two.primeFactors]
    have h' := aux t 10 (by omega) (by decide)
    norm_num at h'
    omega
  · intro c hc
    refine ⟨7*c * 2 ^ (7*c), ?_⟩
    intro t ht
    have hp : 0 < 7*c * 2 ^ (7*c) := by positivity
    have h := (aux t (7*c) (by omega) (by omega)).trans (Nat.add_le_add_right ht (6*t))
    rw [mul_assoc] at h
    omega
