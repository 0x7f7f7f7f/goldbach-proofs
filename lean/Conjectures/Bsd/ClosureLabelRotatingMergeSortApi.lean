import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_rotating {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 25 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hl_values :
    (295 : ℝ) * 4 = 1180 ∧ (1180 : ℝ) / 295 = 4 ∧ (1180 : ℝ) - 4 = 1176 ∧ (4 : ℝ) ≤ 1180 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 289 * (a + b) = 289 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1877 * x) / w = 1877 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRotatingMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 25 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((295 : ℝ) * 4 = 1180 ∧ (1180 : ℝ) / 295 = 4 ∧ (1180 : ℝ) - 4 = 1176 ∧ (4 : ℝ) ≤ 1180) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 289 * (a + b) = 289 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1877 * x) / w = 1877 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hl_rotating a g hg
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
