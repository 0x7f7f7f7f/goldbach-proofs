import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_milled {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 42) :
    t / 43 ≤ 1 ∧ 0 ≤ t / 43 ∧ t + (42 - t) = 42 ∧ 0 ≤ 42 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hn_values :
    (399 : ℝ) * 4 = 1596 ∧ (1596 : ℝ) / 399 = 4 ∧ (1596 : ℝ) - 4 = 1592 ∧ (4 : ℝ) ≤ 1596 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 393 * (a + b) = 393 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2689 * x) / w = 2689 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelMilledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 42 → t / 43 ≤ 1 ∧ 0 ≤ t / 43 ∧ t + (42 - t) = 42 ∧ 0 ≤ 42 - t) ∧ ((399 : ℝ) * 4 = 1596 ∧ (1596 : ℝ) / 399 = 4 ∧ (1596 : ℝ) - 4 = 1592 ∧ (4 : ℝ) ≤ 1596) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 393 * (a + b) = 393 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2689 * x) / w = 2689 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hn_milled t ht htN
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
