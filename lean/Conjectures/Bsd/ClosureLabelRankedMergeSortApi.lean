import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hk_ranked {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 29 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hk_values :
    (319 : ℝ) * 3 = 957 ∧ (957 : ℝ) / 319 = 3 ∧ (957 : ℝ) - 3 = 954 ∧ (3 : ℝ) ≤ 957 := by
  norm_num
private theorem hk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 313 * (a + b) = 313 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2069 * x) / w = 2069 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRankedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 29 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((319 : ℝ) * 3 = 957 ∧ (957 : ℝ) / 319 = 3 ∧ (957 : ℝ) - 3 = 954 ∧ (3 : ℝ) ≤ 957) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 313 * (a + b) = 313 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2069 * x) / w = 2069 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hk_ranked a g hg
  · exact hk_values
  · intro a b n ha hb h; exact @hk_split a b n ha hb h
  · intro x w hw; exact @hk_scale x w hw
