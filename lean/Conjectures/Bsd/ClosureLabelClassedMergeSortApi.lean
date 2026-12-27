import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_classed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 30 * b ∧ b ≤ 30 * a + b ∧ 0 ≤ a * b ∧ (a + 30 * b) - 30 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hq_values :
    (334 : ℝ) * 3 = 1002 ∧ (1002 : ℝ) / 334 = 3 ∧ (1002 : ℝ) - 3 = 999 ∧ (3 : ℝ) ≤ 1002 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 328 * (a + b) = 328 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2161 * x) / w = 2161 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelClassedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 30 * b ∧ b ≤ 30 * a + b ∧ 0 ≤ a * b ∧ (a + 30 * b) - 30 * b = a) ∧ ((334 : ℝ) * 3 = 1002 ∧ (1002 : ℝ) / 334 = 3 ∧ (1002 : ℝ) - 3 = 999 ∧ (3 : ℝ) ≤ 1002) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 328 * (a + b) = 328 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2161 * x) / w = 2161 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hq_classed a b ha hb
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
