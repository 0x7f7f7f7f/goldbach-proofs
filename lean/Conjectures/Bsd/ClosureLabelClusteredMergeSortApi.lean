import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelClusteredMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 20 → t / 21 ≤ 1 ∧ 0 ≤ t / 21 ∧ t + (20 - t) = 20 ∧ 0 ≤ 20 - t) ∧ ((267 : ℝ) * 4 = 1068 ∧ (1068 : ℝ) / 267 = 4 ∧ (1068 : ℝ) - 4 = 1064 ∧ (4 : ℝ) ≤ 1068) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 261 * (a + b) = 261 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1657 * x) / w = 1657 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | exact mul_self_nonneg _ | ring
  · norm_num
  · intro a b n ha hb he
    exact ⟨by linarith, by linarith, by linarith, by rw [he]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
