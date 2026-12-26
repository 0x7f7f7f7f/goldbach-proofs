import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBfgsQuasiNewtonApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {s y : ℝ}, 0 < s → 0 < y → 0 < s * y ∧ s * y / s = y ∧ s * y / y = s ∧ s * y / y ≤ s) ∧ ((26 : ℝ) * 4 = 104 ∧ (104 : ℝ) / 26 = 4 ∧ (104 : ℝ) - 4 = 100 ∧ (4 : ℝ) ≤ 104) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 20 * (a + b) = 20 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (71 * x) / w = 71 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro s y hs hy
    have h : s * y / y = s := mul_div_cancel_right₀ _ hy.ne'
    exact ⟨mul_pos hs hy, by rw [mul_comm, mul_div_cancel_right₀ _ hs.ne'], h, h.le⟩
  · intro a b n ha hb hn
    subst n
    exact ⟨le_add_of_nonneg_right hb, le_add_of_nonneg_left ha, add_sub_cancel_left _ _, rfl⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
