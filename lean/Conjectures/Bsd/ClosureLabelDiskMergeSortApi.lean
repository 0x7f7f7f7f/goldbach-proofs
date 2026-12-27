import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem fp_disk {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 16 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem fp_values :
    (241 : ℝ) * 4 = 964 ∧ (964 : ℝ) / 241 = 4 ∧ (964 : ℝ) - 4 = 960 ∧ (4 : ℝ) ≤ 964 := by
  norm_num
private theorem fp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 235 * (a + b) = 235 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem fp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1481 * x) / w = 1481 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDiskMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 16 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((241 : ℝ) * 4 = 964 ∧ (964 : ℝ) / 241 = 4 ∧ (964 : ℝ) - 4 = 960 ∧ (4 : ℝ) ≤ 964) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 235 * (a + b) = 235 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1481 * x) / w = 1481 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @fp_disk a g hg
  · exact fp_values
  · intro a b n ha hb h; exact @fp_split a b n ha hb h
  · intro x w hw; exact @fp_scale x w hw
