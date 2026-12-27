import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_threaded {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 43 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hr_values :
    (403 : ℝ) * 4 = 1612 ∧ (1612 : ℝ) / 403 = 4 ∧ (1612 : ℝ) - 4 = 1608 ∧ (4 : ℝ) ≤ 1612 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 397 * (a + b) = 397 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2711 * x) / w = 2711 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelThreadedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 43 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((403 : ℝ) * 4 = 1612 ∧ (1612 : ℝ) / 403 = 4 ∧ (1612 : ℝ) - 4 = 1608 ∧ (4 : ℝ) ≤ 1612) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 397 * (a + b) = 397 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2711 * x) / w = 2711 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hr_threaded a g hg
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
