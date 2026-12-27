import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem er_heap {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 31) :
    d / 32 ≤ 1 ∧ 0 ≤ d / 32 ∧ d ≤ 32 ∧ 0 ≤ 31 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem er_values :
    (234 : ℝ) * 3 = 702 ∧ (702 : ℝ) / 234 = 3 ∧ (702 : ℝ) - 3 = 699 ∧ (3 : ℝ) ≤ 702 := by
  norm_num
private theorem er_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 228 * (a + b) = 228 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem er_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1433 * x) / w = 1433 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelHeapMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 31 → d / 32 ≤ 1 ∧ 0 ≤ d / 32 ∧ d ≤ 32 ∧ 0 ≤ 31 - d) ∧ ((234 : ℝ) * 3 = 702 ∧ (702 : ℝ) / 234 = 3 ∧ (702 : ℝ) - 3 = 699 ∧ (3 : ℝ) ≤ 702) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 228 * (a + b) = 228 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1433 * x) / w = 1433 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @er_heap d hd hdM
  · exact er_values
  · intro a b n ha hb h; exact @er_split a b n ha hb h
  · intro x w hw; exact @er_scale x w hw
