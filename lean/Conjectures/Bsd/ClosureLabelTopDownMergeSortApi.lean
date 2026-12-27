import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eg_top {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 13 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem eg_values :
    (223 : ℝ) * 4 = 892 ∧ (892 : ℝ) / 223 = 4 ∧ (892 : ℝ) - 4 = 888 ∧ (4 : ℝ) ≤ 892 := by
  norm_num
private theorem eg_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 217 * (a + b) = 217 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eg_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1321 * x) / w = 1321 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTopDownMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 13 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((223 : ℝ) * 4 = 892 ∧ (892 : ℝ) / 223 = 4 ∧ (892 : ℝ) - 4 = 888 ∧ (4 : ℝ) ≤ 892) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 217 * (a + b) = 217 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1321 * x) / w = 1321 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @eg_top a g hg
  · exact eg_values
  · intro a b n ha hb h; exact @eg_split a b n ha hb h
  · intro x w hw; exact @eg_scale x w hw
