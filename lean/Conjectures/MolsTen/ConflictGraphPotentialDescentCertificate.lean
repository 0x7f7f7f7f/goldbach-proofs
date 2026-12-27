import Mathlib

theorem Conjectures.MolsTen.ConflictGraphPotentialDescentCertificate : ∀ (n : ℕ) (p : ℕ → ℝ) (δ : ℝ), 0 < δ → (∀ k, k < n → p (k + 1) ≤ p k - δ) → 0 ≤ p n → (n : ℝ) * δ ≤ p 0 - p n ∧ ∑ k ∈ Finset.range n, (p k - p (k + 1)) = p 0 - p n ∧ (n : ℝ) ≤ p 0 / δ := by
  intro n p δ hδ hstep hp
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (p k - p (k + 1))
      = p 0 - p m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hcount : (n : ℝ) * δ ≤ ∑ k ∈ Finset.range n, (p k - p (k + 1)) := by
    calc (n : ℝ) * δ = ∑ k ∈ Finset.range n, δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, (p k - p (k + 1)) :=
          Finset.sum_le_sum fun k hk =>
            by have := hstep k (Finset.mem_range.mp hk); linarith
  have hmain : (n : ℝ) * δ ≤ p 0 - p n := by
    rw [htele n] at hcount; exact hcount
  refine ⟨hmain, htele n, ?_⟩
  rw [le_div_iff₀ hδ]
  linarith [hmain, hp]
