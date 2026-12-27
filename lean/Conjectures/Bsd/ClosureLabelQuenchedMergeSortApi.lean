import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hk_quenched {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 85) :
    d / 86 ≤ 1 ∧ 0 ≤ d / 86 ∧ d ≤ 86 ∧ 0 ≤ 85 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hk_values :
    (396 : ℝ) * 3 = 1188 ∧ (1188 : ℝ) / 396 = 3 ∧ (1188 : ℝ) - 3 = 1185 ∧ (3 : ℝ) ≤ 1188 := by
  norm_num
private theorem hk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 390 * (a + b) = 390 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2677 * x) / w = 2677 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelQuenchedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 85 → d / 86 ≤ 1 ∧ 0 ≤ d / 86 ∧ d ≤ 86 ∧ 0 ≤ 85 - d) ∧ ((396 : ℝ) * 3 = 1188 ∧ (1188 : ℝ) / 396 = 3 ∧ (1188 : ℝ) - 3 = 1185 ∧ (3 : ℝ) ≤ 1188) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 390 * (a + b) = 390 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2677 * x) / w = 2677 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hk_quenched d hd hdM
  · exact hk_values
  · intro a b n ha hb h; exact @hk_split a b n ha hb h
  · intro x w hw; exact @hk_scale x w hw
