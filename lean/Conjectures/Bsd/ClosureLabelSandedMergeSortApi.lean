import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hj_sanded {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 40 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hj_values :
    (385 : ℝ) * 4 = 1540 ∧ (1540 : ℝ) / 385 = 4 ∧ (1540 : ℝ) - 4 = 1536 ∧ (4 : ℝ) ≤ 1540 := by
  norm_num
private theorem hj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 379 * (a + b) = 379 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2591 * x) / w = 2591 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSandedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 40 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((385 : ℝ) * 4 = 1540 ∧ (1540 : ℝ) / 385 = 4 ∧ (1540 : ℝ) - 4 = 1536 ∧ (4 : ℝ) ≤ 1540) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 379 * (a + b) = 379 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2591 * x) / w = 2591 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hj_sanded a g hg
  · exact hj_values
  · intro a b n ha hb h; exact @hj_split a b n ha hb h
  · intro x w hw; exact @hj_scale x w hw
