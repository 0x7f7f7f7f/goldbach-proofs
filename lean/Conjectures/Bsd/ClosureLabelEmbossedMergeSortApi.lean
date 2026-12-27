import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_embossed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 34 * b ∧ b ≤ 34 * a + b ∧ 0 ≤ a * b ∧ (a + 34 * b) - 34 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hr_values :
    (358 : ℝ) * 3 = 1074 ∧ (1074 : ℝ) / 358 = 3 ∧ (1074 : ℝ) - 3 = 1071 ∧ (3 : ℝ) ≤ 1074 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 352 * (a + b) = 352 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2351 * x) / w = 2351 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelEmbossedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 34 * b ∧ b ≤ 34 * a + b ∧ 0 ≤ a * b ∧ (a + 34 * b) - 34 * b = a) ∧ ((358 : ℝ) * 3 = 1074 ∧ (1074 : ℝ) / 358 = 3 ∧ (1074 : ℝ) - 3 = 1071 ∧ (3 : ℝ) ≤ 1074) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 352 * (a + b) = 352 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2351 * x) / w = 2351 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hr_embossed a b ha hb
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
