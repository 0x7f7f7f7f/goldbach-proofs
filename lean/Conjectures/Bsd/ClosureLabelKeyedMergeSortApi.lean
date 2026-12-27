import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelKeyedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 29 ≤ b / 29 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 29 * a ≤ a + 28 * b) ∧ ((320 : ℝ) * 4 = 1280 ∧ (1280 : ℝ) / 320 = 4 ∧ (1280 : ℝ) - 4 = 1276 ∧ (4 : ℝ) ≤ 1280) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 314 * (a + b) = 314 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2081 * x) / w = 2081 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab
    refine ⟨div_le_div_of_nonneg_right hab (by norm_num), by linarith, by ring, by linarith⟩
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
