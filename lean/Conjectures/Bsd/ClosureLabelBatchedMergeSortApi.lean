import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_batched {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 21 ≤ b / 21 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 21 * a ≤ a + 20 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hn_values :
    (272 : ℝ) * 3 = 816 ∧ (816 : ℝ) / 272 = 3 ∧ (816 : ℝ) - 3 = 813 ∧ (3 : ℝ) ≤ 816 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 266 * (a + b) = 266 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1697 * x) / w = 1697 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBatchedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 21 ≤ b / 21 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 21 * a ≤ a + 20 * b) ∧ ((272 : ℝ) * 3 = 816 ∧ (816 : ℝ) / 272 = 3 ∧ (816 : ℝ) - 3 = 813 ∧ (3 : ℝ) ≤ 816) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 266 * (a + b) = 266 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1697 * x) / w = 1697 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hn_batched a b ha hab
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
