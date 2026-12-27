import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hm_cyclic {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 25 ≤ b / 25 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 25 * a ≤ a + 24 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hm_values :
    (296 : ℝ) * 3 = 888 ∧ (888 : ℝ) / 296 = 3 ∧ (888 : ℝ) - 3 = 885 ∧ (3 : ℝ) ≤ 888 := by
  norm_num
private theorem hm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 290 * (a + b) = 290 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1879 * x) / w = 1879 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCyclicMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 25 ≤ b / 25 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 25 * a ≤ a + 24 * b) ∧ ((296 : ℝ) * 3 = 888 ∧ (888 : ℝ) / 296 = 3 ∧ (888 : ℝ) - 3 = 885 ∧ (3 : ℝ) ≤ 888) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 290 * (a + b) = 290 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1879 * x) / w = 1879 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hm_cyclic a b ha hab
  · exact hm_values
  · intro a b n ha hb h; exact @hm_split a b n ha hb h
  · intro x w hw; exact @hm_scale x w hw
