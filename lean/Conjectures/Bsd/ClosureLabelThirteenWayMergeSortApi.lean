import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hb_thirteen {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 19 ≤ b / 19 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 19 * a ≤ a + 18 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hb_values :
    (260 : ℝ) * 3 = 780 ∧ (780 : ℝ) / 260 = 3 ∧ (780 : ℝ) - 3 = 777 ∧ (3 : ℝ) ≤ 780 := by
  norm_num
private theorem hb_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 254 * (a + b) = 254 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hb_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1607 * x) / w = 1607 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelThirteenWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 19 ≤ b / 19 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 19 * a ≤ a + 18 * b) ∧ ((260 : ℝ) * 3 = 780 ∧ (780 : ℝ) / 260 = 3 ∧ (780 : ℝ) - 3 = 777 ∧ (3 : ℝ) ≤ 780) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 254 * (a + b) = 254 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1607 * x) / w = 1607 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hb_thirteen a b ha hab
  · exact hb_values
  · intro a b n ha hb h; exact @hb_split a b n ha hb h
  · intro x w hw; exact @hb_scale x w hw
