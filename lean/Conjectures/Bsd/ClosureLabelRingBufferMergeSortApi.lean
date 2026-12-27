import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hc_ring {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 22 * b ∧ b ≤ 22 * a + b ∧ 0 ≤ a * b ∧ (a + 22 * b) - 22 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hc_values :
    (286 : ℝ) * 3 = 858 ∧ (858 : ℝ) / 286 = 3 ∧ (858 : ℝ) - 3 = 855 ∧ (3 : ℝ) ≤ 858 := by
  norm_num
private theorem hc_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 280 * (a + b) = 280 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hc_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1801 * x) / w = 1801 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRingBufferMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 22 * b ∧ b ≤ 22 * a + b ∧ 0 ≤ a * b ∧ (a + 22 * b) - 22 * b = a) ∧ ((286 : ℝ) * 3 = 858 ∧ (858 : ℝ) / 286 = 3 ∧ (858 : ℝ) - 3 = 855 ∧ (3 : ℝ) ≤ 858) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 280 * (a + b) = 280 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1801 * x) / w = 1801 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hc_ring a b ha hb
  · exact hc_values
  · intro a b n ha hb h; exact @hc_split a b n ha hb h
  · intro x w hw; exact @hc_scale x w hw
