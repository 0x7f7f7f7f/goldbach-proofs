import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem co_splay {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    t / 2 ≤ 1 ∧ 0 ≤ t / 2 ∧ t + (2 - t) = 2 ∧ 0 ≤ 2 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem co_values :
    (160 : ℝ) * 3 = 480 ∧ (480 : ℝ) / 160 = 3 ∧ (480 : ℝ) - 3 = 477 ∧ (3 : ℝ) ≤ 480 := by
  norm_num
private theorem co_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 154 * (a + b) = 154 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem co_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (883 * x) / w = 883 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSplaySortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 2 → t / 2 ≤ 1 ∧ 0 ≤ t / 2 ∧ t + (2 - t) = 2 ∧ 0 ≤ 2 - t) ∧ ((160 : ℝ) * 3 = 480 ∧ (480 : ℝ) / 160 = 3 ∧ (480 : ℝ) - 3 = 477 ∧ (3 : ℝ) ≤ 480) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 154 * (a + b) = 154 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (883 * x) / w = 883 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht2; exact @co_splay t ht ht2
  · exact co_values
  · intro a b n ha hb h; exact @co_split a b n ha hb h
  · intro x w hw; exact @co_scale x w hw
