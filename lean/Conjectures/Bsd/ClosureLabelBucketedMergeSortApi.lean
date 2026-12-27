import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_bucketed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 28 * b ∧ b ≤ 28 * a + b ∧ 0 ≤ a * b ∧ (a + 28 * b) - 28 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hn_values :
    (322 : ℝ) * 4 = 1288 ∧ (1288 : ℝ) / 322 = 4 ∧ (1288 : ℝ) - 4 = 1284 ∧ (4 : ℝ) ≤ 1288 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 316 * (a + b) = 316 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2087 * x) / w = 2087 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBucketedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 28 * b ∧ b ≤ 28 * a + b ∧ 0 ≤ a * b ∧ (a + 28 * b) - 28 * b = a) ∧ ((322 : ℝ) * 4 = 1288 ∧ (1288 : ℝ) / 322 = 4 ∧ (1288 : ℝ) - 4 = 1284 ∧ (4 : ℝ) ≤ 1288) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 316 * (a + b) = 316 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2087 * x) / w = 2087 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hn_bucketed a b ha hb
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
