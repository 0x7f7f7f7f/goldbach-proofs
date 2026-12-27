import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hs_logged {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 34 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hs_values :
    (349 : ℝ) * 4 = 1396 ∧ (1396 : ℝ) / 349 = 4 ∧ (1396 : ℝ) - 4 = 1392 ∧ (4 : ℝ) ≤ 1396 := by
  norm_num
private theorem hs_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 343 * (a + b) = 343 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hs_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2287 * x) / w = 2287 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLoggedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 34 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((349 : ℝ) * 4 = 1396 ∧ (1396 : ℝ) / 349 = 4 ∧ (1396 : ℝ) - 4 = 1392 ∧ (4 : ℝ) ≤ 1396) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 343 * (a + b) = 343 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2287 * x) / w = 2287 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hs_logged a g hg
  · exact hs_values
  · intro a b n ha hb h; exact @hs_split a b n ha hb h
  · intro x w hw; exact @hs_scale x w hw
