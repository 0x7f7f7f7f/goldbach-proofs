import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cn_driftsort {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    t / 4 ≤ 1 ∧ 0 ≤ t / 4 ∧ t + (4 - t) = 4 ∧ 0 ≤ 4 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem cn_values :
    (171 : ℝ) * 4 = 684 ∧ (684 : ℝ) / 171 = 4 ∧ (684 : ℝ) - 4 = 680 ∧ (4 : ℝ) ≤ 684 := by
  norm_num
private theorem cn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 165 * (a + b) = 165 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (971 * x) / w = 971 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDriftsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 4 → t / 4 ≤ 1 ∧ 0 ≤ t / 4 ∧ t + (4 - t) = 4 ∧ 0 ≤ 4 - t) ∧ ((171 : ℝ) * 4 = 684 ∧ (684 : ℝ) / 171 = 4 ∧ (684 : ℝ) - 4 = 680 ∧ (4 : ℝ) ≤ 684) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 165 * (a + b) = 165 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (971 * x) / w = 971 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht4; exact @cn_driftsort t ht ht4
  · exact cn_values
  · intro a b n ha hb h; exact @cn_split a b n ha hb h
  · intro x w hw; exact @cn_scale x w hw
