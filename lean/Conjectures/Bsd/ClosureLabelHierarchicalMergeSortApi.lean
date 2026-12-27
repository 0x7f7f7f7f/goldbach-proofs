import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hh_hierarchical {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 20 ≤ b / 20 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 20 * a ≤ a + 19 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hh_values :
    (266 : ℝ) * 3 = 798 ∧ (798 : ℝ) / 266 = 3 ∧ (798 : ℝ) - 3 = 795 ∧ (3 : ℝ) ≤ 798 := by
  norm_num
private theorem hh_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 260 * (a + b) = 260 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hh_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1637 * x) / w = 1637 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelHierarchicalMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 20 ≤ b / 20 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 20 * a ≤ a + 19 * b) ∧ ((266 : ℝ) * 3 = 798 ∧ (798 : ℝ) / 266 = 3 ∧ (798 : ℝ) - 3 = 795 ∧ (3 : ℝ) ≤ 798) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 260 * (a + b) = 260 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1637 * x) / w = 1637 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hh_hierarchical a b ha hab
  · exact hh_values
  · intro a b n ha hb h; exact @hh_split a b n ha hb h
  · intro x w hw; exact @hh_scale x w hw
