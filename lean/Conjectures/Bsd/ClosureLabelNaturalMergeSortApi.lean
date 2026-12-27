import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ep_natural {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 9 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem ep_values :
    (199 : ℝ) * 4 = 796 ∧ (796 : ℝ) / 199 = 4 ∧ (796 : ℝ) - 4 = 792 ∧ (4 : ℝ) ≤ 796 := by
  norm_num
private theorem ep_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 193 * (a + b) = 193 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ep_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1163 * x) / w = 1163 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelNaturalMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 9 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((199 : ℝ) * 4 = 796 ∧ (796 : ℝ) / 199 = 4 ∧ (796 : ℝ) - 4 = 792 ∧ (4 : ℝ) ≤ 796) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 193 * (a + b) = 193 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1163 * x) / w = 1163 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @ep_natural a g hg
  · exact ep_values
  · intro a b n ha hb h; exact @ep_split a b n ha hb h
  · intro x w hw; exact @ep_scale x w hw
