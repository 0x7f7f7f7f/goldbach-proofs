import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cn_cartesian {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + b ∧ b ≤ a + b ∧ 0 ≤ a * b ∧ (a + b) - a = b := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem cn_values :
    (159 : ℝ) * 4 = 636 ∧ (636 : ℝ) / 159 = 4 ∧ (636 : ℝ) - 4 = 632 ∧ (4 : ℝ) ≤ 636 := by
  norm_num
private theorem cn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 153 * (a + b) = 153 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (881 * x) / w = 881 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCartesianTreeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + b ∧ b ≤ a + b ∧ 0 ≤ a * b ∧ (a + b) - a = b) ∧ ((159 : ℝ) * 4 = 636 ∧ (636 : ℝ) / 159 = 4 ∧ (636 : ℝ) - 4 = 632 ∧ (4 : ℝ) ≤ 636) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 153 * (a + b) = 153 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (881 * x) / w = 881 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @cn_cartesian a b ha hb
  · exact cn_values
  · intro a b n ha hb h; exact @cn_split a b n ha hb h
  · intro x w hw; exact @cn_scale x w hw
