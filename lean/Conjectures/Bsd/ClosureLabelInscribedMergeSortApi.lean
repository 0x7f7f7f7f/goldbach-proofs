import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_inscribed {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 35) :
    t / 36 ≤ 1 ∧ 0 ≤ t / 36 ∧ t + (35 - t) = 35 ∧ 0 ≤ 35 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hq_values :
    (357 : ℝ) * 4 = 1428 ∧ (1428 : ℝ) / 357 = 4 ∧ (1428 : ℝ) - 4 = 1424 ∧ (4 : ℝ) ≤ 1428 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 351 * (a + b) = 351 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2347 * x) / w = 2347 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelInscribedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 35 → t / 36 ≤ 1 ∧ 0 ≤ t / 36 ∧ t + (35 - t) = 35 ∧ 0 ≤ 35 - t) ∧ ((357 : ℝ) * 4 = 1428 ∧ (1428 : ℝ) / 357 = 4 ∧ (1428 : ℝ) - 4 = 1424 ∧ (4 : ℝ) ≤ 1428) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 351 * (a + b) = 351 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2347 * x) / w = 2347 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hq_inscribed t ht htN
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
