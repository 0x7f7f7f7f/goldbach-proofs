import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_pooled {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 55) :
    d / 56 ≤ 1 ∧ 0 ≤ d / 56 ∧ d ≤ 56 ∧ 0 ≤ 55 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hn_values :
    (306 : ℝ) * 4 = 1224 ∧ (1224 : ℝ) / 306 = 4 ∧ (1224 : ℝ) - 4 = 1220 ∧ (4 : ℝ) ≤ 1224 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 300 * (a + b) = 300 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1979 * x) / w = 1979 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPooledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 55 → d / 56 ≤ 1 ∧ 0 ≤ d / 56 ∧ d ≤ 56 ∧ 0 ≤ 55 - d) ∧ ((306 : ℝ) * 4 = 1224 ∧ (1224 : ℝ) / 306 = 4 ∧ (1224 : ℝ) - 4 = 1220 ∧ (4 : ℝ) ≤ 1224) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 300 * (a + b) = 300 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1979 * x) / w = 1979 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hn_pooled d hd hdM
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
