import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_dotted {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 37 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hr_values :
    (367 : ℝ) * 4 = 1468 ∧ (1468 : ℝ) / 367 = 4 ∧ (1468 : ℝ) - 4 = 1464 ∧ (4 : ℝ) ≤ 1468 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 361 * (a + b) = 361 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2411 * x) / w = 2411 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDottedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 37 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((367 : ℝ) * 4 = 1468 ∧ (1468 : ℝ) / 367 = 4 ∧ (1468 : ℝ) - 4 = 1464 ∧ (4 : ℝ) ≤ 1468) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 361 * (a + b) = 361 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2411 * x) / w = 2411 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hr_dotted a g hg
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
