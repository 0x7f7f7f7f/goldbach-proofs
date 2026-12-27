import Mathlib

theorem Conjectures.MolsTen.HomomorphicNoiseGrowthBound : ∀ (n : ℕ) (e : ℕ → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ e 0 → (∀ k, k < n → e (k + 1) ≤ a * e k + b) → e n ≤ a ^ n * e 0 + b * ∑ i ∈ Finset.range n, a ^ i ∧ 0 ≤ ∑ i ∈ Finset.range n, a ^ i ∧ (a - 1) * ∑ i ∈ Finset.range n, a ^ i = a ^ n - 1 := by
  intro n e a b ha hb he0 hrec
  have hbound : ∀ m : ℕ, m ≤ n →
      e m ≤ a ^ m * e 0 + b * ∑ i ∈ Finset.range m, a ^ i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      have h1 := hrec m hmn
      have h2 := ih (le_of_lt hmn)
      have h3 : a * e m ≤ a * (a ^ m * e 0
          + b * ∑ i ∈ Finset.range m, a ^ i) :=
        mul_le_mul_of_nonneg_left h2 ha
      rw [Finset.sum_range_succ]
      have hg2 : b * ((a - 1) * ∑ i ∈ Finset.range m, a ^ i) = b * (a ^ m - 1) := by rw [mul_geom_sum]
      nlinarith [h1, h3, hg2, pow_succ a m]
  have hgeom : (a - 1) * ∑ i ∈ Finset.range n, a ^ i = a ^ n - 1 := by
    have h := mul_geom_sum a n
    linear_combination h
  exact ⟨hbound n le_rfl,
    Finset.sum_nonneg fun i _ => pow_nonneg ha i, hgeom⟩
