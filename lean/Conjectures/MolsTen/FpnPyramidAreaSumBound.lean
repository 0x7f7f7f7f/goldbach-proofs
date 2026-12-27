import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.MolsTen.FpnPyramidAreaSumBound : (∀ (A : ℝ) (n : ℕ), 0 ≤ A → ∑ i ∈ Finset.range n, A * (1 / 4) ^ i = A * (1 - (1 / 4) ^ n) / (1 - 1 / 4) ∧ ∑ i ∈ Finset.range n, A * (1 / 4) ^ i ≤ 4 * A / 3 ∧ A ≤ ∑ i ∈ Finset.range (n + 1), A * (1 / 4) ^ i) := by
  intro A n ha
  have e : ∑ i ∈ Finset.range n, A * (1/4:ℝ)^i = A * (1 - (1/4)^n)/(1-1/4) := by
    rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1),← neg_div_neg_eq ((1/4:ℝ)^n-1) (1/4-1),neg_sub,neg_sub,mul_div_assoc]
  have h : (0:ℝ) ≤ 1/4 := by norm_num
  refine ⟨e,?_,?_⟩
  · rw [e,div_le_iff₀ (by norm_num : (0:ℝ) < 1-1/4)]
    linarith [mul_nonneg ha (pow_nonneg h n)]
  · simpa only [pow_zero,mul_one] using (Finset.single_le_sum (f := fun i => A*(1/4:ℝ)^i) (fun i _ => mul_nonneg ha (pow_nonneg h i)) (Finset.mem_range.mpr (Nat.succ_pos n) : 0 ∈ Finset.range (n+1)))
