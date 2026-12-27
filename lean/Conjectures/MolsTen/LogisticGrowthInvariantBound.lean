import Mathlib

theorem Conjectures.MolsTen.LogisticGrowthInvariantBound : ∀ (n : ℕ) (x : ℕ → ℝ) (r K : ℝ), 0 < K → 0 ≤ r → r ≤ 1 → 0 ≤ x 0 → x 0 ≤ K → (∀ k, x (k + 1) = x k + r * x k * (1 - x k / K)) → 0 ≤ x n ∧ x n ≤ K ∧ x 0 ≤ x n := by
  intro n x r K hK hr0 hr1 hx0 hxK hstep
  have hK' : K ≠ 0 := ne_of_gt hK
  have hone : ∀ y : ℝ, 0 ≤ y → y ≤ K →
      y ≤ y + r * y * (1 - y / K)
        ∧ y + r * y * (1 - y / K) ≤ K := by
    intro y hy hyK
    have hfrac : 0 ≤ 1 - y / K := by
      rw [sub_nonneg, div_le_one hK]
      exact hyK
    have hinc : 0 ≤ r * y * (1 - y / K) := by positivity
    have hgap : K - (y + r * y * (1 - y / K))
        = (K - y) * (1 - r * y / K) := by
      field_simp <;> ring
    have hle1 : r * y / K ≤ 1 := by
      rw [div_le_one hK]
      calc r * y ≤ 1 * K :=
            mul_le_mul hr1 hyK hy (by norm_num)
        _ = K := one_mul K
    have hnonneg : 0 ≤ K - (y + r * y * (1 - y / K)) := by
      rw [hgap]
      exact mul_nonneg (by linarith) (by linarith)
    constructor <;> linarith
  have hinv : ∀ m : ℕ, 0 ≤ x m ∧ x m ≤ K ∧ x 0 ≤ x m := by
    intro m
    induction m with
    | zero => exact ⟨hx0, hxK, le_rfl⟩
    | succ m ih =>
      have h := hone (x m) ih.1 ih.2.1
      rw [hstep m]
      exact ⟨le_trans ih.1 h.1, h.2, le_trans ih.2.2 h.1⟩
  exact hinv n
