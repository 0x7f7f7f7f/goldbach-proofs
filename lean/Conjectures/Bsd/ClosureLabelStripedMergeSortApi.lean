import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelStripedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 19 * c) / 20 ∧ (a + 19 * c) / 20 ≤ c ∧ 0 ≤ c - a) ∧ ((269 : ℝ) * 4 = 1076 ∧ (1076 : ℝ) / 269 = 4 ∧ (1076 : ℝ) - 4 = 1072 ∧ (4 : ℝ) ≤ 1076) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 263 * (a + b) = 263 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1667 * x) / w = 1667 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | exact mul_self_nonneg _ | ring
  · norm_num
  · intro a b n ha hb he
    exact ⟨by linarith, by linarith, by linarith, by rw [he]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
