import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hm_frosted {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 38) :
    t / 39 ≤ 1 ∧ 0 ≤ t / 39 ∧ t + (38 - t) = 38 ∧ 0 ≤ 38 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hm_values :
    (375 : ℝ) * 4 = 1500 ∧ (1500 : ℝ) / 375 = 4 ∧ (1500 : ℝ) - 4 = 1496 ∧ (4 : ℝ) ≤ 1500 := by
  norm_num
private theorem hm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 369 * (a + b) = 369 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2473 * x) / w = 2473 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFrostedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 38 → t / 39 ≤ 1 ∧ 0 ≤ t / 39 ∧ t + (38 - t) = 38 ∧ 0 ≤ 38 - t) ∧ ((375 : ℝ) * 4 = 1500 ∧ (1500 : ℝ) / 375 = 4 ∧ (1500 : ℝ) - 4 = 1496 ∧ (4 : ℝ) ≤ 1500) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 369 * (a + b) = 369 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2473 * x) / w = 2473 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hm_frosted t ht htN
  · exact hm_values
  · intro a b n ha hb h; exact @hm_split a b n ha hb h
  · intro x w hw; exact @hm_scale x w hw
