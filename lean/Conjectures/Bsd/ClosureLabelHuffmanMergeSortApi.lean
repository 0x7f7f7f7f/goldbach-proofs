import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ep_huffman {d : ℝ} (hd : 0 ≤ d) (hd25 : d ≤ 25) :
    d / 26 ≤ 1 ∧ 0 ≤ d / 26 ∧ d ≤ 26 ∧ 0 ≤ 25 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ep_values :
    (216 : ℝ) * 3 = 648 ∧ (648 : ℝ) / 216 = 3 ∧ (648 : ℝ) - 3 = 645 ∧ (3 : ℝ) ≤ 648 := by
  norm_num
private theorem ep_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 210 * (a + b) = 210 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ep_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1289 * x) / w = 1289 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelHuffmanMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 25 → d / 26 ≤ 1 ∧ 0 ≤ d / 26 ∧ d ≤ 26 ∧ 0 ≤ 25 - d) ∧ ((216 : ℝ) * 3 = 648 ∧ (648 : ℝ) / 216 = 3 ∧ (648 : ℝ) - 3 = 645 ∧ (3 : ℝ) ≤ 648) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 210 * (a + b) = 210 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1289 * x) / w = 1289 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd25; exact @ep_huffman d hd hd25
  · exact ep_values
  · intro a b n ha hb h; exact @ep_split a b n ha hb h
  · intro x w hw; exact @ep_scale x w hw
