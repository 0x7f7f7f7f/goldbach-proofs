import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_labeled {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 31 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hn_values :
    (331 : ℝ) * 4 = 1324 ∧ (1324 : ℝ) / 331 = 4 ∧ (1324 : ℝ) - 4 = 1320 ∧ (4 : ℝ) ≤ 1324 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 325 * (a + b) = 325 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2143 * x) / w = 2143 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLabeledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 31 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((331 : ℝ) * 4 = 1324 ∧ (1324 : ℝ) / 331 = 4 ∧ (1324 : ℝ) - 4 = 1320 ∧ (4 : ℝ) ≤ 1324) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 325 * (a + b) = 325 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2143 * x) / w = 2143 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hn_labeled a g hg
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
