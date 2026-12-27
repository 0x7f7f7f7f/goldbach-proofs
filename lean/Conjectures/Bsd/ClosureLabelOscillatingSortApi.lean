import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ep_oscillating {d : ℝ} (hd : 0 ≤ d) (hd17 : d ≤ 17) :
    d / 18 ≤ 1 ∧ 0 ≤ d / 18 ∧ d ≤ 18 ∧ 0 ≤ 17 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ep_values :
    (192 : ℝ) * 3 = 576 ∧ (576 : ℝ) / 192 = 3 ∧ (576 : ℝ) - 3 = 573 ∧ (3 : ℝ) ≤ 576 := by
  norm_num
private theorem ep_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 186 * (a + b) = 186 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ep_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1103 * x) / w = 1103 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelOscillatingSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 17 → d / 18 ≤ 1 ∧ 0 ≤ d / 18 ∧ d ≤ 18 ∧ 0 ≤ 17 - d) ∧ ((192 : ℝ) * 3 = 576 ∧ (576 : ℝ) / 192 = 3 ∧ (576 : ℝ) - 3 = 573 ∧ (3 : ℝ) ≤ 576) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 186 * (a + b) = 186 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1103 * x) / w = 1103 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd17; exact @ep_oscillating d hd hd17
  · exact ep_values
  · intro a b n ha hb h; exact @ep_split a b n ha hb h
  · intro x w hw; exact @ep_scale x w hw
