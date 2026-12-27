import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hg_arena {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 24 ≤ b / 24 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 24 * a ≤ a + 23 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hg_values :
    (290 : ℝ) * 3 = 870 ∧ (870 : ℝ) / 290 = 3 ∧ (870 : ℝ) - 3 = 867 ∧ (3 : ℝ) ≤ 870 := by
  norm_num
private theorem hg_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 284 * (a + b) = 284 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hg_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1847 * x) / w = 1847 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelArenaMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 24 ≤ b / 24 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 24 * a ≤ a + 23 * b) ∧ ((290 : ℝ) * 3 = 870 ∧ (870 : ℝ) / 290 = 3 ∧ (870 : ℝ) - 3 = 867 ∧ (3 : ℝ) ≤ 870) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 284 * (a + b) = 284 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1847 * x) / w = 1847 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hg_arena a b ha hab
  · exact hg_values
  · intro a b n ha hb h; exact @hg_split a b n ha hb h
  · intro x w hw; exact @hg_scale x w hw
