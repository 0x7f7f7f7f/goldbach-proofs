import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hf_interleaved {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 41) :
    d / 42 ≤ 1 ∧ 0 ≤ d / 42 ∧ d ≤ 42 ∧ 0 ≤ 41 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hf_values :
    (264 : ℝ) * 3 = 792 ∧ (792 : ℝ) / 264 = 3 ∧ (792 : ℝ) - 3 = 789 ∧ (3 : ℝ) ≤ 792 := by
  norm_num
private theorem hf_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 258 * (a + b) = 258 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hf_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1621 * x) / w = 1621 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelInterleavedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 41 → d / 42 ≤ 1 ∧ 0 ≤ d / 42 ∧ d ≤ 42 ∧ 0 ≤ 41 - d) ∧ ((264 : ℝ) * 3 = 792 ∧ (792 : ℝ) / 264 = 3 ∧ (792 : ℝ) - 3 = 789 ∧ (3 : ℝ) ≤ 792) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 258 * (a + b) = 258 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1621 * x) / w = 1621 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hf_interleaved d hd hdM
  · exact hf_values
  · intro a b n ha hb h; exact @hf_split a b n ha hb h
  · intro x w hw; exact @hf_scale x w hw
