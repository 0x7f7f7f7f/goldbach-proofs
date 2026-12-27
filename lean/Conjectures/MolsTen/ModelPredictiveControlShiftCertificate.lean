import Mathlib

theorem Conjectures.MolsTen.ModelPredictiveControlShiftCertificate : ∀ (n : ℕ) (c : ℕ → ℝ) (B : ℝ), (∀ k, k ≤ n → c k ≤ B) → ∑ k ∈ Finset.range n, c (k + 1) = ∑ k ∈ Finset.range n, c k - c 0 + c n ∧ ∑ k ∈ Finset.range n, (c (k + 1) - c k) = c n - c 0 ∧ ∑ k ∈ Finset.range n, c (k + 1) ≤ (n : ℝ) * B := by
  intro n c B hc
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (c (k + 1) - c k)
      = c m - c 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hshift : ∀ m : ℕ, ∑ k ∈ Finset.range m, c (k + 1)
      = ∑ k ∈ Finset.range m, c k - c 0 + c m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hbound : ∑ k ∈ Finset.range n, c (k + 1) ≤ (n : ℝ) * B := by
    calc ∑ k ∈ Finset.range n, c (k + 1)
        ≤ ∑ k ∈ Finset.range n, B :=
          Finset.sum_le_sum fun k hk =>
            hc (k + 1) (by have := Finset.mem_range.mp hk; omega)
      _ = (n : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ⟨hshift n, htele n, hbound⟩
