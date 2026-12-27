import Mathlib

theorem Conjectures.MolsTen.SegmentTreeNodeCountingBound : ∀ (m : ℕ) (c : ℕ → ℝ), (∀ i, i ≤ m → c i ≤ (2 : ℝ) ^ i) → ∑ i ∈ Finset.range (m + 1), c i ≤ 2 ^ (m + 1) - 1 ∧ ∑ i ∈ Finset.range (m + 1), c i ≤ ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i ∧ c m ≤ 2 ^ m := by
  intro m c hc
  have hgeom : ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i
      = 2 ^ (m + 1) - 1 := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  have hle : ∑ i ∈ Finset.range (m + 1), c i
      ≤ ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i :=
    Finset.sum_le_sum fun i hi =>
      hc i (by have := Finset.mem_range.mp hi; omega)
  exact ⟨by rw [← hgeom]; exact hle, hle, hc m le_rfl⟩
