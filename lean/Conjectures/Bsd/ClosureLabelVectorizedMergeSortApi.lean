import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hp_vectorized {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 47) :
    d / 48 ≤ 1 ∧ 0 ≤ d / 48 ∧ d ≤ 48 ∧ 0 ≤ 47 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hp_values :
    (282 : ℝ) * 3 = 846 ∧ (846 : ℝ) / 282 = 3 ∧ (846 : ℝ) - 3 = 843 ∧ (3 : ℝ) ≤ 846 := by
  norm_num
private theorem hp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 276 * (a + b) = 276 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1777 * x) / w = 1777 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelVectorizedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 47 → d / 48 ≤ 1 ∧ 0 ≤ d / 48 ∧ d ≤ 48 ∧ 0 ≤ 47 - d) ∧ ((282 : ℝ) * 3 = 846 ∧ (846 : ℝ) / 282 = 3 ∧ (846 : ℝ) - 3 = 843 ∧ (3 : ℝ) ≤ 846) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 276 * (a + b) = 276 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1777 * x) / w = 1777 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hp_vectorized d hd hdM
  · exact hp_values
  · intro a b n ha hb h; exact @hp_split a b n ha hb h
  · intro x w hw; exact @hp_scale x w hw
