import Mathlib

theorem Conjectures.MolsTen.SlidingWindowAttentionCountingBound : ∀ (n w : ℕ), 1 ≤ w → ∑ i ∈ Finset.range n, min w (n - i) ≤ n * w ∧ n ≤ ∑ i ∈ Finset.range n, min w (n - i) ∧ (∀ i, i < n → 1 ≤ min w (n - i)) ∧ (∀ i, min w (n - i) ≤ w) := by
  intro n w hw
  refine ⟨by
    calc ∑ i ∈ Finset.range n, min w (n - i)
        ≤ ∑ _i ∈ Finset.range n, w :=
          Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = n * w := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul],
    by
    calc n = ∑ _i ∈ Finset.range n, 1 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.range n, min w (n - i) :=
          Finset.sum_le_sum fun i hi => by
            have hi' : i < n := Finset.mem_range.mp hi
            omega,
    fun i hi => by omega, fun i => min_le_left _ _⟩
