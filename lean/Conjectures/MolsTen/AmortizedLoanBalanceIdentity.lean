import Mathlib

theorem Conjectures.MolsTen.AmortizedLoanBalanceIdentity : ∀ (n : ℕ) (B : ℕ → ℝ) (p r : ℝ), (∀ k, k < n → B (k + 1) = (1 + r) * B k - p) → B n = (1 + r) ^ n * B 0 - p * ∑ i ∈ Finset.range n, (1 + r) ^ i ∧ (p = r * B 0 → B n = B 0) ∧ (r = 0 → B n = B 0 - (n : ℝ) * p) := by
  intro n B p r hrec
  have hshift : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (1 + r) ^ i
      = 1 + (1 + r) * ∑ i ∈ Finset.range m, (1 + r) ^ i := by
    intro m
    rw [Finset.sum_range_succ']
    have hpoint : ∀ i : ℕ, (1 + r) ^ (i + 1) = (1 + r) * (1 + r) ^ i :=
      fun i => by rw [pow_succ]; ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i), ← Finset.mul_sum]
    simp
    ring
  have hformula : ∀ m : ℕ, m ≤ n →
      B m = (1 + r) ^ m * B 0 - p * ∑ i ∈ Finset.range m, (1 + r) ^ i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      rw [hrec m hmn, ih (le_of_lt hmn), hshift m]
      ring
  have hmain := hformula n le_rfl
  refine ⟨hmain, fun hp => ?_, fun hr => ?_⟩
  · have hconst : ∀ m : ℕ, m ≤ n → B m = B 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hmn : m < n := by omega
        rw [hrec m hmn, ih (le_of_lt hmn), hp]
        ring
    exact hconst n le_rfl
  · rw [hmain, hr]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
