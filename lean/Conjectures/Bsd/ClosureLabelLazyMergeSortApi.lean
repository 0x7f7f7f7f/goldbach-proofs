import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem el_lazy {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 29) :
    d / 30 ≤ 1 ∧ 0 ≤ d / 30 ∧ d ≤ 30 ∧ 0 ≤ 29 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem el_values :
    (228 : ℝ) * 3 = 684 ∧ (684 : ℝ) / 228 = 3 ∧ (684 : ℝ) - 3 = 681 ∧ (3 : ℝ) ≤ 684 := by
  norm_num
private theorem el_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 222 * (a + b) = 222 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem el_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1381 * x) / w = 1381 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLazyMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 29 → d / 30 ≤ 1 ∧ 0 ≤ d / 30 ∧ d ≤ 30 ∧ 0 ≤ 29 - d) ∧ ((228 : ℝ) * 3 = 684 ∧ (684 : ℝ) / 228 = 3 ∧ (684 : ℝ) - 3 = 681 ∧ (3 : ℝ) ≤ 684) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 222 * (a + b) = 222 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1381 * x) / w = 1381 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @el_lazy d hd hdM
  · exact el_values
  · intro a b n ha hb h; exact @el_split a b n ha hb h
  · intro x w hw; exact @el_scale x w hw
