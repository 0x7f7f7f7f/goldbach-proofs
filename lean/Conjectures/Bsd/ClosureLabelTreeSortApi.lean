import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bo_tree {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b ∧ a * a ≤ (a + b) * (a + b) ∧ 0 ≤ a * b ∧ (a + b) - a = b := by
  refine ⟨by ring, by nlinarith [mul_nonneg ha hb, mul_self_nonneg b], mul_nonneg ha hb, by ring⟩

private theorem bo_values :
    (154 : ℝ) * 3 = 462 ∧ (462 : ℝ) / 154 = 3 ∧ (462 : ℝ) - 3 = 459 ∧ (3 : ℝ) ≤ 462 := by
  norm_num
private theorem bo_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 148 * (a + b) = 148 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bo_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (853 * x) / w = 853 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTreeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a + b) * (a + b) = a * a + 2 * a * b + b * b ∧ a * a ≤ (a + b) * (a + b) ∧ 0 ≤ a * b ∧ (a + b) - a = b) ∧ ((154 : ℝ) * 3 = 462 ∧ (462 : ℝ) / 154 = 3 ∧ (462 : ℝ) - 3 = 459 ∧ (3 : ℝ) ≤ 462) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 148 * (a + b) = 148 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (853 * x) / w = 853 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @bo_tree a b ha hb
  · exact bo_values
  · intro a b n ha hb h; exact @bo_split a b n ha hb h
  · intro x w hw; exact @bo_scale x w hw
