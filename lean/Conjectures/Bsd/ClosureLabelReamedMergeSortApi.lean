import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelReamedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 101 → d / 102 ≤ 1 ∧ 0 ≤ d / 102 ∧ d ≤ 102 ∧ 0 ≤ 101 - d) ∧ ((444 : ℝ) * 3 = 1332 ∧ (1332 : ℝ) / 444 = 3 ∧ (1332 : ℝ) - 3 = 1329 ∧ (3 : ℝ) ≤ 1332) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 438 * (a + b) = 438 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (3041 * x) / w = 3041 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · first
    | (intro a b h1 h2
       refine ⟨?_, ?_, ?_, ?_⟩ <;> first
         | assumption
         | linarith
         | ring
         | norm_num
         | exact mul_self_nonneg _
         | exact div_mul_cancel₀ _ (ne_of_gt h2)
         | exact mul_div_assoc _ _ _
         | exact sub_self _
         | exact div_one _)
    | (intro a b h1
       refine ⟨?_, ?_, ?_, ?_⟩ <;> first
         | assumption
         | linarith
         | ring
         | norm_num
         | exact mul_self_nonneg _
         | exact div_mul_cancel₀ _ (ne_of_gt h1)
         | exact mul_div_assoc _ _ _
         | exact sub_self _
         | exact div_one _)
    | (intro a h1 h2
       refine ⟨?_, ?_, ?_, ?_⟩ <;> first
         | assumption
         | linarith
         | ring
         | norm_num
         | exact mul_self_nonneg _
         | exact sub_self _
         | exact div_one _)
  · norm_num
  · intro a b n ha hb h
    exact ⟨by linarith, by linarith, by linarith, by rw [h]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x (ne_of_gt hw), mul_div_assoc _ _ _, sub_self _, div_one _⟩
