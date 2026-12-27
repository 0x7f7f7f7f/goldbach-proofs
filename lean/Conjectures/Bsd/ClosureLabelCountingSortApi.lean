import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem an_counting {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ b - a ∧ a + (b - a) = b ∧ a / 2 ≤ b / 2 ∧ 2 * a ≤ a + b := by
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

private theorem an_values :
    (128 : ℝ) * 3 = 384 ∧ (384 : ℝ) / 128 = 3 ∧ (384 : ℝ) - 3 = 381 ∧ (3 : ℝ) ≤ 384 := by
  norm_num
private theorem an_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 122 * (a + b) = 122 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem an_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (661 * x) / w = 661 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCountingSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ b - a ∧ a + (b - a) = b ∧ a / 2 ≤ b / 2 ∧ 2 * a ≤ a + b) ∧ ((128 : ℝ) * 3 = 384 ∧ (384 : ℝ) / 128 = 3 ∧ (384 : ℝ) - 3 = 381 ∧ (3 : ℝ) ≤ 384) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 122 * (a + b) = 122 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (661 * x) / w = 661 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @an_counting a b ha hab
  · exact an_values
  · intro a b n ha hb h; exact @an_split a b n ha hb h
  · intro x w hw; exact @an_scale x w hw
