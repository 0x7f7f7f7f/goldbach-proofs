import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem br_spreadsort {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ 2 * a + b ∧ b ≤ a + 2 * b ∧ (2 * a + b) - b = 2 * a ∧ 0 ≤ a * b := by
  refine ⟨by linarith, by linarith, by ring, mul_nonneg ha hb⟩

private theorem br_values :
    (157 : ℝ) * 4 = 628 ∧ (628 : ℝ) / 157 = 4 ∧ (628 : ℝ) - 4 = 624 ∧ (4 : ℝ) ≤ 628 := by
  norm_num
private theorem br_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 151 * (a + b) = 151 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem br_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (863 * x) / w = 863 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSpreadsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ 2 * a + b ∧ b ≤ a + 2 * b ∧ (2 * a + b) - b = 2 * a ∧ 0 ≤ a * b) ∧ ((157 : ℝ) * 4 = 628 ∧ (628 : ℝ) / 157 = 4 ∧ (628 : ℝ) - 4 = 624 ∧ (4 : ℝ) ≤ 628) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 151 * (a + b) = 151 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (863 * x) / w = 863 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @br_spreadsort a b ha hb
  · exact br_values
  · intro a b n ha hb h; exact @br_split a b n ha hb h
  · intro x w hw; exact @br_scale x w hw
