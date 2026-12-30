import Mathlib

theorem Conjectures.Goldbach.SurplusAffineMarkedCardLeTwo : (by
  classical
  exact ∀ (δ : ℝ) (N n : ℕ), 0 < δ → δ < 1 / 20 → 0 < n → n ≤ N →
    let c : ℝ := 1 / 2 - δ
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r ^ 3 ∧ (r : ℝ) ≤ (N : ℝ) ^ c
    (A n).card ≤ 2) := by
  classical
  intro δ N n _ _ hn hnN c A
  by_contra! h
  have hs : A n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hp : ∏ r ∈ A n, r ≤ N := (Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset (A n) n.primeFactors id hs).trans n.prod_primeFactors_dvd)).trans hnN
  have ho : 0 < N := by omega
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp (show 0 < (A n).card by omega)
  have hh : (∏ _ ∈ A n, N) < ∏ r ∈ A n, r ^ 3 := by
    rw [← Finset.mul_prod_erase _ _ hp', ← Finset.mul_prod_erase (A n) (fun r => r ^ 3) hp']
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show N < p^3 from (Finset.mem_filter.mp hp').2.1) (by rw [Finset.prod_const]; positivity))
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun r hr => ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2.1).le))
  rw [Finset.prod_const, Finset.prod_pow] at hh
  exact (not_lt.mpr ((Nat.pow_le_pow_left hp 3).trans
    (Nat.pow_le_pow_right ho (by omega)))) hh
