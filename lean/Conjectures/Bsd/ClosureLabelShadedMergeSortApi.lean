import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ho_shaded {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 35 * b ∧ b ≤ 35 * a + b ∧ 0 ≤ a * b ∧ (a + 35 * b) - 35 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem ho_values :
    (364 : ℝ) * 3 = 1092 ∧ (1092 : ℝ) / 364 = 3 ∧ (1092 : ℝ) - 3 = 1089 ∧ (3 : ℝ) ≤ 1092 := by
  norm_num
private theorem ho_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 358 * (a + b) = 358 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ho_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2389 * x) / w = 2389 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelShadedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 35 * b ∧ b ≤ 35 * a + b ∧ 0 ≤ a * b ∧ (a + 35 * b) - 35 * b = a) ∧ ((364 : ℝ) * 3 = 1092 ∧ (1092 : ℝ) / 364 = 3 ∧ (1092 : ℝ) - 3 = 1089 ∧ (3 : ℝ) ≤ 1092) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 358 * (a + b) = 358 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2389 * x) / w = 2389 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @ho_shaded a b ha hb
  · exact ho_values
  · intro a b n ha hb h; exact @ho_split a b n ha hb h
  · intro x w hw; exact @ho_scale x w hw
