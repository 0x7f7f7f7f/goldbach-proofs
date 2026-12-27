import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelNineteenWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 22 → t / 23 ≤ 1 ∧ 0 ≤ t / 23 ∧ t + (22 - t) = 22 ∧ 0 ≤ 22 - t) ∧ ((279 : ℝ) * 4 = 1116 ∧ (1116 : ℝ) / 279 = 4 ∧ (1116 : ℝ) - 4 = 1112 ∧ (4 : ℝ) ≤ 1116) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 273 * (a + b) = 273 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1747 * x) / w = 1747 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht0 htN
    refine ⟨?_, ?_, by ring, by linarith⟩
    · rw [div_le_one (by norm_num : (0 : ℝ) < 23)]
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
