import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem as_heapsort {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ b ∧ a + b ≤ 2 * b ∧ 0 ≤ b - a ∧ (a + b) / 2 ≤ b := by
  refine ⟨hab, by linarith, by linarith, by linarith⟩

private theorem as_values :
    (133 : ℝ) * 4 = 532 ∧ (532 : ℝ) / 133 = 4 ∧ (532 : ℝ) - 4 = 528 ∧ (4 : ℝ) ≤ 532 := by
  norm_num
private theorem as_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 127 * (a + b) = 127 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem as_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (701 * x) / w = 701 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelHeapsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ≤ b ∧ a + b ≤ 2 * b ∧ 0 ≤ b - a ∧ (a + b) / 2 ≤ b) ∧ ((133 : ℝ) * 4 = 532 ∧ (532 : ℝ) / 133 = 4 ∧ (532 : ℝ) - 4 = 528 ∧ (4 : ℝ) ≤ 532) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 127 * (a + b) = 127 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (701 * x) / w = 701 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @as_heapsort a b ha hab
  · exact as_values
  · intro a b n ha hb h; exact @as_split a b n ha hb h
  · intro x w hw; exact @as_scale x w hw
