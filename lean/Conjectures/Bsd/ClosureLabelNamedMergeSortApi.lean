import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ho_named {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 31 ≤ b / 31 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 31 * a ≤ a + 30 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem ho_values :
    (332 : ℝ) * 3 = 996 ∧ (996 : ℝ) / 332 = 3 ∧ (996 : ℝ) - 3 = 993 ∧ (3 : ℝ) ≤ 996 := by
  norm_num
private theorem ho_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 326 * (a + b) = 326 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ho_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2153 * x) / w = 2153 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelNamedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 31 ≤ b / 31 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 31 * a ≤ a + 30 * b) ∧ ((332 : ℝ) * 3 = 996 ∧ (996 : ℝ) / 332 = 3 ∧ (996 : ℝ) - 3 = 993 ∧ (3 : ℝ) ≤ 996) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 326 * (a + b) = 326 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2153 * x) / w = 2153 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @ho_named a b ha hab
  · exact ho_values
  · intro a b n ha hb h; exact @ho_split a b n ha hb h
  · intro x w hw; exact @ho_scale x w hw
