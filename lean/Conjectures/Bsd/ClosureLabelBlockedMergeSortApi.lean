import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBlockedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 21 * c) / 22 ∧ (a + 21 * c) / 22 ≤ c ∧ 0 ≤ c - a) ∧ ((281 : ℝ) * 4 = 1124 ∧ (1124 : ℝ) / 281 = 4 ∧ (1124 : ℝ) - 4 = 1120 ∧ (4 : ℝ) ≤ 1124) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 275 * (a + b) = 275 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1759 * x) / w = 1759 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c hac
    refine ⟨hac, ?_, ?_, by linarith⟩
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 22)]
      linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 22)]
      linarith
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
