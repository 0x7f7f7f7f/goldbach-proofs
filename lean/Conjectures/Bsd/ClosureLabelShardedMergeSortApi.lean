import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelShardedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 19 * b ∧ b ≤ 19 * a + b ∧ 0 ≤ a * b ∧ (a + 19 * b) - 19 * b = a) ∧ ((268 : ℝ) * 3 = 804 ∧ (804 : ℝ) / 268 = 3 ∧ (804 : ℝ) - 3 = 801 ∧ (3 : ℝ) ≤ 804) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 262 * (a + b) = 262 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1663 * x) / w = 1663 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | exact mul_self_nonneg _ | exact mul_nonneg (by assumption) (by assumption) | ring
  · norm_num
  · intro a b n ha hb he
    exact ⟨by linarith, by linarith, by linarith, by rw [he]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
