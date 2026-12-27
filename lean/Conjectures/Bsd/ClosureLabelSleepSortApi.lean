import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cq_sleep {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (2 * a + c) / 3 ∧ (2 * a + c) / 3 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem cq_values :
    (162 : ℝ) * 3 = 486 ∧ (486 : ℝ) / 162 = 3 ∧ (486 : ℝ) - 3 = 483 ∧ (3 : ℝ) ≤ 486 := by
  norm_num
private theorem cq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 156 * (a + b) = 156 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (907 * x) / w = 907 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSleepSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (2 * a + c) / 3 ∧ (2 * a + c) / 3 ≤ c ∧ 0 ≤ c - a) ∧ ((162 : ℝ) * 3 = 486 ∧ (486 : ℝ) / 162 = 3 ∧ (486 : ℝ) - 3 = 483 ∧ (3 : ℝ) ≤ 486) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 156 * (a + b) = 156 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (907 * x) / w = 907 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @cq_sleep a c h
  · exact cq_values
  · intro a b n ha hb h; exact @cq_split a b n ha hb h
  · intro x w hw; exact @cq_scale x w hw
