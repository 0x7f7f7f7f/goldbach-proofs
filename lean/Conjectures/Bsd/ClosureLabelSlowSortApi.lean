import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cr_slow {d : ℝ} (hd : 0 ≤ d) (hd7 : d ≤ 7) :
    d / 8 ≤ 1 ∧ 0 ≤ d / 8 ∧ d ≤ 8 ∧ 0 ≤ 7 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cr_values :
    (163 : ℝ) * 4 = 652 ∧ (652 : ℝ) / 163 = 4 ∧ (652 : ℝ) - 4 = 648 ∧ (4 : ℝ) ≤ 652 := by
  norm_num
private theorem cr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 157 * (a + b) = 157 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (911 * x) / w = 911 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSlowSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 7 → d / 8 ≤ 1 ∧ 0 ≤ d / 8 ∧ d ≤ 8 ∧ 0 ≤ 7 - d) ∧ ((163 : ℝ) * 4 = 652 ∧ (652 : ℝ) / 163 = 4 ∧ (652 : ℝ) - 4 = 648 ∧ (4 : ℝ) ≤ 652) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 157 * (a + b) = 157 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (911 * x) / w = 911 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd7; exact @cr_slow d hd hd7
  · exact cr_values
  · intro a b n ha hb h; exact @cr_split a b n ha hb h
  · intro x w hw; exact @cr_scale x w hw
