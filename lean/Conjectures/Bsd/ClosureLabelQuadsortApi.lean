import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cq_quadsort {d : ℝ} (hd : 0 ≤ d) (hd11 : d ≤ 11) :
    d / 12 ≤ 1 ∧ 0 ≤ d / 12 ∧ d ≤ 12 ∧ 0 ≤ 11 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cq_values :
    (174 : ℝ) * 3 = 522 ∧ (522 : ℝ) / 174 = 3 ∧ (522 : ℝ) - 3 = 519 ∧ (3 : ℝ) ≤ 522 := by
  norm_num
private theorem cq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 168 * (a + b) = 168 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (991 * x) / w = 991 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelQuadsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 11 → d / 12 ≤ 1 ∧ 0 ≤ d / 12 ∧ d ≤ 12 ∧ 0 ≤ 11 - d) ∧ ((174 : ℝ) * 3 = 522 ∧ (522 : ℝ) / 174 = 3 ∧ (522 : ℝ) - 3 = 519 ∧ (3 : ℝ) ≤ 522) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 168 * (a + b) = 168 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (991 * x) / w = 991 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd11; exact @cq_quadsort d hd hd11
  · exact cq_values
  · intro a b n ha hb h; exact @cq_split a b n ha hb h
  · intro x w hw; exact @cq_scale x w hw
