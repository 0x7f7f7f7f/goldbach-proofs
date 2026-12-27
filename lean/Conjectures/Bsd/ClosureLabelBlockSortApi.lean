import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bn_block {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + b ∧ b ≤ a + b ∧ (a + b) - b = a ∧ 0 ≤ a * b := by
  refine ⟨by linarith, by linarith, by ring, mul_nonneg ha hb⟩

private theorem bn_values :
    (153 : ℝ) * 4 = 612 ∧ (612 : ℝ) / 153 = 4 ∧ (612 : ℝ) - 4 = 608 ∧ (4 : ℝ) ≤ 612 := by
  norm_num
private theorem bn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 147 * (a + b) = 147 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (839 * x) / w = 839 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBlockSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + b ∧ b ≤ a + b ∧ (a + b) - b = a ∧ 0 ≤ a * b) ∧ ((153 : ℝ) * 4 = 612 ∧ (612 : ℝ) / 153 = 4 ∧ (612 : ℝ) - 4 = 608 ∧ (4 : ℝ) ≤ 612) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 147 * (a + b) = 147 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (839 * x) / w = 839 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @bn_block a b ha hb
  · exact bn_values
  · intro a b n ha hb h; exact @bn_split a b n ha hb h
  · intro x w hw; exact @bn_scale x w hw
