import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_eighteen {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 22 ≤ b / 22 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 22 * a ≤ a + 21 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hl_values :
    (278 : ℝ) * 3 = 834 ∧ (834 : ℝ) / 278 = 3 ∧ (834 : ℝ) - 3 = 831 ∧ (3 : ℝ) ≤ 834 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 272 * (a + b) = 272 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1741 * x) / w = 1741 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelEighteenWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 22 ≤ b / 22 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 22 * a ≤ a + 21 * b) ∧ ((278 : ℝ) * 3 = 834 ∧ (834 : ℝ) / 278 = 3 ∧ (834 : ℝ) - 3 = 831 ∧ (3 : ℝ) ≤ 834) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 272 * (a + b) = 272 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1741 * x) / w = 1741 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hl_eighteen a b ha hab
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
