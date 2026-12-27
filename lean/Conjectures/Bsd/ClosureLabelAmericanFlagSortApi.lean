import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem co_american {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 2 * b ∧ b ≤ 2 * a + b ∧ 0 ≤ a * b ∧ (a + 2 * b) - 2 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem co_values :
    (166 : ℝ) * 3 = 498 ∧ (498 : ℝ) / 166 = 3 ∧ (498 : ℝ) - 3 = 495 ∧ (3 : ℝ) ≤ 498 := by
  norm_num
private theorem co_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 160 * (a + b) = 160 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem co_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (937 * x) / w = 937 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelAmericanFlagSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 2 * b ∧ b ≤ 2 * a + b ∧ 0 ≤ a * b ∧ (a + 2 * b) - 2 * b = a) ∧ ((166 : ℝ) * 3 = 498 ∧ (498 : ℝ) / 166 = 3 ∧ (498 : ℝ) - 3 = 495 ∧ (3 : ℝ) ≤ 498) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 160 * (a + b) = 160 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (937 * x) / w = 937 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @co_american a b ha hb
  · exact co_values
  · intro a b n ha hb h; exact @co_split a b n ha hb h
  · intro x w hw; exact @co_scale x w hw
