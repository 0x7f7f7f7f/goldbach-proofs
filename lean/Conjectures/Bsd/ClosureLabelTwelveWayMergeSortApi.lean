import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelTwelveWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 18 → t / 19 ≤ 1 ∧ 0 ≤ t / 19 ∧ t + (18 - t) = 18 ∧ 0 ≤ 18 - t) ∧ ((255 : ℝ) * 4 = 1020 ∧ (1020 : ℝ) / 255 = 4 ∧ (1020 : ℝ) - 4 = 1016 ∧ (4 : ℝ) ≤ 1020) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 249 * (a + b) = 249 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1571 * x) / w = 1571 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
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
