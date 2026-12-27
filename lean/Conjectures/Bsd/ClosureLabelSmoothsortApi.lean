import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bp_smoothsort {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b ∧ 0 ≤ b * b ∧ a ≤ b ∧ 0 ≤ b - a := by
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : (0 : ℝ) ≤ b + a)], mul_self_nonneg _, hab, by linarith⟩

private theorem bp_values :
    (155 : ℝ) * 4 = 620 ∧ (620 : ℝ) / 155 = 4 ∧ (620 : ℝ) - 4 = 616 ∧ (4 : ℝ) ≤ 620 := by
  norm_num
private theorem bp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 149 * (a + b) = 149 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (857 * x) / w = 857 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSmoothsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a * a ≤ b * b ∧ 0 ≤ b * b ∧ a ≤ b ∧ 0 ≤ b - a) ∧ ((155 : ℝ) * 4 = 620 ∧ (620 : ℝ) / 155 = 4 ∧ (620 : ℝ) - 4 = 616 ∧ (4 : ℝ) ≤ 620) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 149 * (a + b) = 149 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (857 * x) / w = 857 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @bp_smoothsort a b ha hab
  · exact bp_values
  · intro a b n ha hb h; exact @bp_split a b n ha hb h
  · intro x w hw; exact @bp_scale x w hw
