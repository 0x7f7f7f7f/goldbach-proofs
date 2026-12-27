import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem en_direct {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 10 * b ∧ b ≤ 10 * a + b ∧ 0 ≤ a * b ∧ (a + 10 * b) - 10 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem en_values :
    (214 : ℝ) * 3 = 642 ∧ (642 : ℝ) / 214 = 3 ∧ (642 : ℝ) - 3 = 639 ∧ (3 : ℝ) ≤ 642 := by
  norm_num
private theorem en_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 208 * (a + b) = 208 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem en_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1279 * x) / w = 1279 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDirectMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 10 * b ∧ b ≤ 10 * a + b ∧ 0 ≤ a * b ∧ (a + 10 * b) - 10 * b = a) ∧ ((214 : ℝ) * 3 = 642 ∧ (642 : ℝ) / 214 = 3 ∧ (642 : ℝ) - 3 = 639 ∧ (3 : ℝ) ≤ 642) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 208 * (a + b) = 208 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1279 * x) / w = 1279 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @en_direct a b ha hb
  · exact en_values
  · intro a b n ha hb h; exact @en_split a b n ha hb h
  · intro x w hw; exact @en_scale x w hw
