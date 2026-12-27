import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem er_k {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 11 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem er_values :
    (211 : ℝ) * 4 = 844 ∧ (844 : ℝ) / 211 = 4 ∧ (844 : ℝ) - 4 = 840 ∧ (4 : ℝ) ≤ 844 := by
  norm_num
private theorem er_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 205 * (a + b) = 205 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem er_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1249 * x) / w = 1249 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelKWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 11 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((211 : ℝ) * 4 = 844 ∧ (844 : ℝ) / 211 = 4 ∧ (844 : ℝ) - 4 = 840 ∧ (4 : ℝ) ≤ 844) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 205 * (a + b) = 205 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1249 * x) / w = 1249 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @er_k a g hg
  · exact er_values
  · intro a b n ha hb h; exact @er_split a b n ha hb h
  · intro x w hw; exact @er_scale x w hw
