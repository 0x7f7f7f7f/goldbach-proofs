import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ar_introsort {x p y : ℝ} (h1 : x ≤ p) (h2 : p ≤ y) :
    x ≤ y ∧ y - x = (y - p) + (p - x) ∧ 0 ≤ p - x ∧ 0 ≤ y - p := by
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

private theorem ar_values :
    (132 : ℝ) * 3 = 396 ∧ (396 : ℝ) / 132 = 3 ∧ (396 : ℝ) - 3 = 393 ∧ (3 : ℝ) ≤ 396 := by
  norm_num
private theorem ar_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 126 * (a + b) = 126 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ar_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (691 * x) / w = 691 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelIntrosortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {x p y : ℝ}, x ≤ p → p ≤ y → x ≤ y ∧ y - x = (y - p) + (p - x) ∧ 0 ≤ p - x ∧ 0 ≤ y - p) ∧ ((132 : ℝ) * 3 = 396 ∧ (396 : ℝ) / 132 = 3 ∧ (396 : ℝ) - 3 = 393 ∧ (3 : ℝ) ≤ 396) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 126 * (a + b) = 126 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (691 * x) / w = 691 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x p y h1 h2; exact @ar_introsort x p y h1 h2
  · exact ar_values
  · intro a b n ha hb h; exact @ar_split a b n ha hb h
  · intro x w hw; exact @ar_scale x w hw
