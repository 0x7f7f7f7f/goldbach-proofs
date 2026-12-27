import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelDrilledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 41 * c) / 42 ∧ (a + 41 * c) / 42 ≤ c ∧ 0 ≤ c - a) ∧ ((401 : ℝ) * 4 = 1604 ∧ (1604 : ℝ) / 401 = 4 ∧ (1604 : ℝ) - 4 = 1600 ∧ (4 : ℝ) ≤ 1604) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 395 * (a + b) = 395 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2699 * x) / w = 2699 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | nlinarith | positivity
  · norm_num
  · intro a b n ha hb hab
    exact ⟨by linarith, by linarith, by linarith, by rw [hab]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
