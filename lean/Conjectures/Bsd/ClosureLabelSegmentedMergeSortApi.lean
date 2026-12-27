import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem go_segmented {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 17 * b ∧ b ≤ 17 * a + b ∧ 0 ≤ a * b ∧ (a + 17 * b) - 17 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem go_values :
    (256 : ℝ) * 3 = 768 ∧ (768 : ℝ) / 256 = 3 ∧ (768 : ℝ) - 3 = 765 ∧ (3 : ℝ) ≤ 768 := by
  norm_num
private theorem go_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 250 * (a + b) = 250 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem go_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1579 * x) / w = 1579 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSegmentedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 17 * b ∧ b ≤ 17 * a + b ∧ 0 ≤ a * b ∧ (a + 17 * b) - 17 * b = a) ∧ ((256 : ℝ) * 3 = 768 ∧ (768 : ℝ) / 256 = 3 ∧ (768 : ℝ) - 3 = 765 ∧ (3 : ℝ) ≤ 768) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 250 * (a + b) = 250 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1579 * x) / w = 1579 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @go_segmented a b ha hb
  · exact go_values
  · intro a b n ha hb h; exact @go_split a b n ha hb h
  · intro x w hw; exact @go_scale x w hw
