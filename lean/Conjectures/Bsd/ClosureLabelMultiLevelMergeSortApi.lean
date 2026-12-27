import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelMultiLevelMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 26 * b ∧ b ≤ 26 * a + b ∧ 0 ≤ a * b ∧ (a + 26 * b) - 26 * b = a) ∧ ((310 : ℝ) * 4 = 1240 ∧ (1240 : ℝ) / 310 = 4 ∧ (1240 : ℝ) - 4 = 1236 ∧ (4 : ℝ) ≤ 1240) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 304 * (a + b) = 304 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1999 * x) / w = 1999 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨by nlinarith, by nlinarith, ?_, by ring⟩
    exact mul_nonneg ha hb
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
