import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hz_lapped {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 48 ≤ b / 48 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 48 * a ≤ a + 47 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hz_values :
    (434 : ℝ) * 3 = 1302 ∧ (1302 : ℝ) / 434 = 3 ∧ (1302 : ℝ) - 3 = 1299 ∧ (3 : ℝ) ≤ 1302 := by
  norm_num
private theorem hz_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 428 * (a + b) = 428 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hz_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2957 * x) / w = 2957 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLappedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 48 ≤ b / 48 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 48 * a ≤ a + 47 * b) ∧ ((434 : ℝ) * 3 = 1302 ∧ (1302 : ℝ) / 434 = 3 ∧ (1302 : ℝ) - 3 = 1299 ∧ (3 : ℝ) ≤ 1302) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 428 * (a + b) = 428 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2957 * x) / w = 2957 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hz_lapped a b ha hab
  · exact hz_values
  · intro a b n ha hb h; exact @hz_split a b n ha hb h
  · intro x w hw; exact @hz_scale x w hw
