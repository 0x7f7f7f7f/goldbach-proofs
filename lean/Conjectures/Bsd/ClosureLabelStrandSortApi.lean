import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bi_strand {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ (a + g) - g = a ∧ g / 2 ≤ g ∧ 0 ≤ g * g := by
  refine ⟨by linarith, by ring, by linarith, mul_self_nonneg _⟩

private theorem bi_values :
    (148 : ℝ) * 3 = 444 ∧ (444 : ℝ) / 148 = 3 ∧ (444 : ℝ) - 3 = 441 ∧ (3 : ℝ) ≤ 444 := by
  norm_num
private theorem bi_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 142 * (a + b) = 142 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bi_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (811 * x) / w = 811 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStrandSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ (a + g) - g = a ∧ g / 2 ≤ g ∧ 0 ≤ g * g) ∧ ((148 : ℝ) * 3 = 444 ∧ (444 : ℝ) / 148 = 3 ∧ (444 : ℝ) - 3 = 441 ∧ (3 : ℝ) ≤ 444) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 142 * (a + b) = 142 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (811 * x) / w = 811 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @bi_strand a g hg
  · exact bi_values
  · intro a b n ha hb h; exact @bi_split a b n ha hb h
  · intro x w hw; exact @bi_scale x w hw
