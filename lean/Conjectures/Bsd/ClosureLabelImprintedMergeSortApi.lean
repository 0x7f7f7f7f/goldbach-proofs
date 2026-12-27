import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelImprintedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 34 * c) / 35 ∧ (a + 34 * c) / 35 ≤ c ∧ 0 ≤ c - a) ∧ ((359 : ℝ) * 4 = 1436 ∧ (1436 : ℝ) / 359 = 4 ∧ (1436 : ℝ) - 4 = 1432 ∧ (4 : ℝ) ≤ 1436) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 353 * (a + b) = 353 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2357 * x) / w = 2357 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c hac
    refine ⟨hac, ?_, ?_, by linarith⟩
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 35)]
      linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 35)]
      linarith
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
