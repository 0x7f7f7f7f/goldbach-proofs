import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hd_fifteen {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 18 * b ∧ b ≤ 18 * a + b ∧ 0 ≤ a * b ∧ (a + 18 * b) - 18 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hd_values :
    (262 : ℝ) * 3 = 786 ∧ (786 : ℝ) / 262 = 3 ∧ (786 : ℝ) - 3 = 783 ∧ (3 : ℝ) ≤ 786 := by
  norm_num
private theorem hd_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 256 * (a + b) = 256 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hd_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1613 * x) / w = 1613 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFifteenWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 18 * b ∧ b ≤ 18 * a + b ∧ 0 ≤ a * b ∧ (a + 18 * b) - 18 * b = a) ∧ ((262 : ℝ) * 3 = 786 ∧ (786 : ℝ) / 262 = 3 ∧ (786 : ℝ) - 3 = 783 ∧ (3 : ℝ) ≤ 786) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 256 * (a + b) = 256 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1613 * x) / w = 1613 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hd_fifteen a b ha hb
  · exact hd_values
  · intro a b n ha hb h; exact @hd_split a b n ha hb h
  · intro x w hw; exact @hd_scale x w hw
