import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelPunchedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 45 → t / 46 ≤ 1 ∧ 0 ≤ t / 46 ∧ t + (45 - t) = 45 ∧ 0 ≤ 45 - t) ∧ ((417 : ℝ) * 4 = 1668 ∧ (1668 : ℝ) / 417 = 4 ∧ (1668 : ℝ) - 4 = 1664 ∧ (4 : ℝ) ≤ 1668) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 411 * (a + b) = 411 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2803 * x) / w = 2803 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht0 htN
    refine ⟨?_, ?_, by ring, by linarith⟩
    · rw [div_le_one (by norm_num : (0 : ℝ) < 46)]
      linarith
    · exact div_nonneg ht0 (by norm_num)
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
