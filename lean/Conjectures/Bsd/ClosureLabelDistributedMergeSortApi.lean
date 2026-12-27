import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hg_distributed {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 20 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hg_values :
    (265 : ℝ) * 4 = 1060 ∧ (1060 : ℝ) / 265 = 4 ∧ (1060 : ℝ) - 4 = 1056 ∧ (4 : ℝ) ≤ 1060 := by
  norm_num
private theorem hg_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 259 * (a + b) = 259 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hg_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1627 * x) / w = 1627 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDistributedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 20 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((265 : ℝ) * 4 = 1060 ∧ (1060 : ℝ) / 265 = 4 ∧ (1060 : ℝ) - 4 = 1056 ∧ (4 : ℝ) ≤ 1060) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 259 * (a + b) = 259 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1627 * x) / w = 1627 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hg_distributed a g hg
  · exact hg_values
  · intro a b n ha hb h; exact @hg_split a b n ha hb h
  · intro x w hw; exact @hg_scale x w hw
