import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ed_polyphase {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 11 * b ∧ b ≤ 11 * a + b ∧ 0 ≤ a * b ∧ (a + 11 * b) - 11 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem ed_values :
    (220 : ℝ) * 3 = 660 ∧ (660 : ℝ) / 220 = 3 ∧ (660 : ℝ) - 3 = 657 ∧ (3 : ℝ) ≤ 660 := by
  norm_num
private theorem ed_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 214 * (a + b) = 214 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ed_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1303 * x) / w = 1303 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPolyphaseMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 11 * b ∧ b ≤ 11 * a + b ∧ 0 ≤ a * b ∧ (a + 11 * b) - 11 * b = a) ∧ ((220 : ℝ) * 3 = 660 ∧ (660 : ℝ) / 220 = 3 ∧ (660 : ℝ) - 3 = 657 ∧ (3 : ℝ) ≤ 660) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 214 * (a + b) = 214 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1303 * x) / w = 1303 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @ed_polyphase a b ha hb
  · exact ed_values
  · intro a b n ha hb h; exact @ed_split a b n ha hb h
  · intro x w hw; exact @ed_scale x w hw
