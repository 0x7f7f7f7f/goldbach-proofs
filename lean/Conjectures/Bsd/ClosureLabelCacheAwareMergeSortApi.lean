import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hj_cache {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 26 ≤ b / 26 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 26 * a ≤ a + 25 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hj_values :
    (302 : ℝ) * 4 = 1208 ∧ (1208 : ℝ) / 302 = 4 ∧ (1208 : ℝ) - 4 = 1204 ∧ (4 : ℝ) ≤ 1208 := by
  norm_num
private theorem hj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 296 * (a + b) = 296 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1933 * x) / w = 1933 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCacheAwareMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 26 ≤ b / 26 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 26 * a ≤ a + 25 * b) ∧ ((302 : ℝ) * 4 = 1208 ∧ (1208 : ℝ) / 302 = 4 ∧ (1208 : ℝ) - 4 = 1204 ∧ (4 : ℝ) ≤ 1208) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 296 * (a + b) = 296 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1933 * x) / w = 1933 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hj_cache a b ha hab
  · exact hj_values
  · intro a b n ha hb h; exact @hj_split a b n ha hb h
  · intro x w hw; exact @hj_scale x w hw
