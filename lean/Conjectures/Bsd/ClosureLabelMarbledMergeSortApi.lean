import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelMarbledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 77 → d / 78 ≤ 1 ∧ 0 ≤ d / 78 ∧ d ≤ 78 ∧ 0 ≤ 77 - d) ∧ ((372 : ℝ) * 3 = 1116 ∧ (1116 : ℝ) / 372 = 3 ∧ (1116 : ℝ) - 3 = 1113 ∧ (3 : ℝ) ≤ 1116) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 366 * (a + b) = 366 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2447 * x) / w = 2447 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first
      | assumption
      | (linarith; done)
      | (ring; done)
      | (norm_num; done)
      | (exact sq_nonneg _)
      | (exact mul_self_nonneg _)
      | (positivity; done)
      | (rw [div_le_iff₀ (by norm_num)]; linarith)
      | (rw [le_div_iff₀ (by norm_num)]; linarith)
      | (field_simp; linarith)
      | (field_simp; ring)
      | (nlinarith; done)
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intros
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    have hw0 : w ≠ 0 := ne_of_gt hw
    exact ⟨div_mul_cancel₀ x hw0, by rw [mul_div_assoc], sub_self _, div_one x⟩
