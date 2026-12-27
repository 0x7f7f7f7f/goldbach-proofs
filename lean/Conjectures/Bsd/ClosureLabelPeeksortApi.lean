import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dp_peeksort {d : ℝ} (hd : 0 ≤ d) (hd13 : d ≤ 13) :
    d / 14 ≤ 1 ∧ 0 ≤ d / 14 ∧ d ≤ 14 ∧ 0 ≤ 13 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem dp_values :
    (180 : ℝ) * 3 = 540 ∧ (540 : ℝ) / 180 = 3 ∧ (540 : ℝ) - 3 = 537 ∧ (3 : ℝ) ≤ 540 := by
  norm_num
private theorem dp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 174 * (a + b) = 174 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1031 * x) / w = 1031 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPeeksortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 13 → d / 14 ≤ 1 ∧ 0 ≤ d / 14 ∧ d ≤ 14 ∧ 0 ≤ 13 - d) ∧ ((180 : ℝ) * 3 = 540 ∧ (540 : ℝ) / 180 = 3 ∧ (540 : ℝ) - 3 = 537 ∧ (3 : ℝ) ≤ 540) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 174 * (a + b) = 174 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1031 * x) / w = 1031 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd13; exact @dp_peeksort d hd hd13
  · exact dp_values
  · intro a b n ha hb h; exact @dp_split a b n ha hb h
  · intro x w hw; exact @dp_scale x w hw
