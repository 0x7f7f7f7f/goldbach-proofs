import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem co_glidesort {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 3 * b ∧ b ≤ 3 * a + b ∧ 0 ≤ a * b ∧ (a + 3 * b) - 3 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem co_values :
    (172 : ℝ) * 3 = 516 ∧ (516 : ℝ) / 172 = 3 ∧ (516 : ℝ) - 3 = 513 ∧ (3 : ℝ) ≤ 516 := by
  norm_num
private theorem co_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 166 * (a + b) = 166 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem co_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (977 * x) / w = 977 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelGlidesortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 3 * b ∧ b ≤ 3 * a + b ∧ 0 ≤ a * b ∧ (a + 3 * b) - 3 * b = a) ∧ ((172 : ℝ) * 3 = 516 ∧ (516 : ℝ) / 172 = 3 ∧ (516 : ℝ) - 3 = 513 ∧ (3 : ℝ) ≤ 516) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 166 * (a + b) = 166 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (977 * x) / w = 977 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @co_glidesort a b ha hb
  · exact co_values
  · intro a b n ha hb h; exact @co_split a b n ha hb h
  · intro x w hw; exact @co_scale x w hw
