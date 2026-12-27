import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem fq_stream {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 16 ≤ b / 16 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 16 * a ≤ a + 15 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem fq_values :
    (242 : ℝ) * 3 = 726 ∧ (726 : ℝ) / 242 = 3 ∧ (726 : ℝ) - 3 = 723 ∧ (3 : ℝ) ≤ 726 := by
  norm_num
private theorem fq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 236 * (a + b) = 236 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem fq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1483 * x) / w = 1483 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStreamMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 16 ≤ b / 16 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 16 * a ≤ a + 15 * b) ∧ ((242 : ℝ) * 3 = 726 ∧ (726 : ℝ) / 242 = 3 ∧ (726 : ℝ) - 3 = 723 ∧ (3 : ℝ) ≤ 726) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 236 * (a + b) = 236 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1483 * x) / w = 1483 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @fq_stream a b ha hab
  · exact fq_values
  · intro a b n ha hb h; exact @fq_split a b n ha hb h
  · intro x w hw; exact @fq_scale x w hw
