import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelExtrudedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 93 → d / 94 ≤ 1 ∧ 0 ≤ d / 94 ∧ d ≤ 94 ∧ 0 ≤ 93 - d) ∧ ((420 : ℝ) * 3 = 1260 ∧ (1260 : ℝ) / 420 = 3 ∧ (1260 : ℝ) - 3 = 1257 ∧ (3 : ℝ) ≤ 1260) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 414 * (a + b) = 414 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2837 * x) / w = 2837 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    repeat' apply And.intro
    all_goals first | linarith | positivity | ring | nlinarith
  · norm_num
  · intro a b n ha hb hn
    subst n
    exact ⟨by linarith, by linarith, by ring, rfl⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
