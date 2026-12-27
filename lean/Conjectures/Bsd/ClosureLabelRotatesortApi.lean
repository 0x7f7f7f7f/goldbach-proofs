import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelRotatesortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 6 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((181 : ℝ) * 4 = 724 ∧ (724 : ℝ) / 181 = 4 ∧ (724 : ℝ) - 4 = 720 ∧ (4 : ℝ) ≤ 724) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 175 * (a + b) = 175 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1033 * x) / w = 1033 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intros
    repeat' apply And.intro
    all_goals first | linarith | positivity | nlinarith | ring
  · intro a b n ha hb e
    exact ⟨by linarith, by linarith, by linarith, by rw [e]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', by ring, sub_self _, div_one _⟩
