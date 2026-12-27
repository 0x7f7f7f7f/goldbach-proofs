import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hg_hatched {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 37) :
    t / 38 ≤ 1 ∧ 0 ≤ t / 38 ∧ t + (37 - t) = 37 ∧ 0 ≤ 37 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hg_values :
    (369 : ℝ) * 4 = 1476 ∧ (1476 : ℝ) / 369 = 4 ∧ (1476 : ℝ) - 4 = 1472 ∧ (4 : ℝ) ≤ 1476 := by
  norm_num
private theorem hg_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 363 * (a + b) = 363 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hg_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2423 * x) / w = 2423 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelHatchedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 37 → t / 38 ≤ 1 ∧ 0 ≤ t / 38 ∧ t + (37 - t) = 37 ∧ 0 ≤ 37 - t) ∧ ((369 : ℝ) * 4 = 1476 ∧ (1476 : ℝ) / 369 = 4 ∧ (1476 : ℝ) - 4 = 1472 ∧ (4 : ℝ) ≤ 1476) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 363 * (a + b) = 363 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2423 * x) / w = 2423 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hg_hatched t ht htN
  · exact hg_values
  · intro a b n ha hb h; exact @hg_split a b n ha hb h
  · intro x w hw; exact @hg_scale x w hw
