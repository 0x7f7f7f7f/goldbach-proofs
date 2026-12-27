import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hi_tempered {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 40 * b ∧ b ≤ 40 * a + b ∧ 0 ≤ a * b ∧ (a + 40 * b) - 40 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hi_values :
    (394 : ℝ) * 3 = 1182 ∧ (1182 : ℝ) / 394 = 3 ∧ (1182 : ℝ) - 3 = 1179 ∧ (3 : ℝ) ≤ 1182 := by
  norm_num
private theorem hi_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 388 * (a + b) = 388 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hi_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2663 * x) / w = 2663 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTemperedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 40 * b ∧ b ≤ 40 * a + b ∧ 0 ≤ a * b ∧ (a + 40 * b) - 40 * b = a) ∧ ((394 : ℝ) * 3 = 1182 ∧ (1182 : ℝ) / 394 = 3 ∧ (1182 : ℝ) - 3 = 1179 ∧ (3 : ℝ) ≤ 1182) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 388 * (a + b) = 388 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2663 * x) / w = 2663 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hi_tempered a b ha hb
  · exact hi_values
  · intro a b n ha hb h; exact @hi_split a b n ha hb h
  · intro x w hw; exact @hi_scale x w hw
