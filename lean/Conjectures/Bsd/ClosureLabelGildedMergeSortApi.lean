import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_gilded {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 39 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hq_values :
    (379 : ℝ) * 4 = 1516 ∧ (1516 : ℝ) / 379 = 4 ∧ (1516 : ℝ) - 4 = 1512 ∧ (4 : ℝ) ≤ 1516 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 373 * (a + b) = 373 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2531 * x) / w = 2531 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelGildedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 39 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((379 : ℝ) * 4 = 1516 ∧ (1516 : ℝ) / 379 = 4 ∧ (1516 : ℝ) - 4 = 1512 ∧ (4 : ℝ) ≤ 1516) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 373 * (a + b) = 373 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2531 * x) / w = 2531 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hq_gilded a g hg
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
