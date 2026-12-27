import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem aq_monotone {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    a ≤ c ∧ c - a = (c - b) + (b - a) ∧ 0 ≤ c - a ∧ b - a ≤ c - a := by
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

private theorem aq_values :
    (116 : ℝ) * 3 = 348 ∧ (348 : ℝ) / 116 = 3 ∧ (348 : ℝ) - 3 = 345 ∧ (3 : ℝ) ≤ 348 := by
  norm_num
private theorem aq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 110 * (a + b) = 110 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem aq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (599 * x) / w = 599 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelMonotoneChainApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b c : ℝ}, a ≤ b → b ≤ c → a ≤ c ∧ c - a = (c - b) + (b - a) ∧ 0 ≤ c - a ∧ b - a ≤ c - a) ∧ ((116 : ℝ) * 3 = 348 ∧ (348 : ℝ) / 116 = 3 ∧ (348 : ℝ) - 3 = 345 ∧ (3 : ℝ) ≤ 348) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 110 * (a + b) = 110 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (599 * x) / w = 599 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc; exact @aq_monotone a b c hab hbc
  · exact aq_values
  · intro a b n ha hb h; exact @aq_split a b n ha hb h
  · intro x w hw; exact @aq_scale x w hw
