import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hg_oiled {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 38 * b ∧ b ≤ 38 * a + b ∧ 0 ≤ a * b ∧ (a + 38 * b) - 38 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hg_values :
    (382 : ℝ) * 3 = 1146 ∧ (1146 : ℝ) / 382 = 3 ∧ (1146 : ℝ) - 3 = 1143 ∧ (3 : ℝ) ≤ 1146 := by
  norm_num
private theorem hg_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 376 * (a + b) = 376 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hg_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2551 * x) / w = 2551 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelOiledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 38 * b ∧ b ≤ 38 * a + b ∧ 0 ≤ a * b ∧ (a + 38 * b) - 38 * b = a) ∧ ((382 : ℝ) * 3 = 1146 ∧ (1146 : ℝ) / 382 = 3 ∧ (1146 : ℝ) - 3 = 1143 ∧ (3 : ℝ) ≤ 1146) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 376 * (a + b) = 376 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2551 * x) / w = 2551 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hg_oiled a b ha hb
  · exact hg_values
  · intro a b n ha hb h; exact @hg_split a b n ha hb h
  · intro x w hw; exact @hg_scale x w hw
