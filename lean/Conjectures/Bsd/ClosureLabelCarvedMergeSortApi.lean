import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelCarvedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 71 → d / 72 ≤ 1 ∧ 0 ≤ d / 72 ∧ d ≤ 72 ∧ 0 ≤ 71 - d) ∧ ((354 : ℝ) * 3 = 1062 ∧ (1062 : ℝ) / 354 = 3 ∧ (1062 : ℝ) - 3 = 1059 ∧ (3 : ℝ) ≤ 1062) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 348 * (a + b) = 348 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2333 * x) / w = 2333 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd0 hdN
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · rw [div_le_one (by norm_num : (0 : ℝ) < 72)]
      linarith
    · exact div_nonneg hd0 (by norm_num)
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
