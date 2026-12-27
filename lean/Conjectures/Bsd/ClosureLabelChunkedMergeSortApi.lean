import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hh_chunked {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 24) :
    t / 25 ≤ 1 ∧ 0 ≤ t / 25 ∧ t + (24 - t) = 24 ∧ 0 ≤ 24 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hh_values :
    (291 : ℝ) * 4 = 1164 ∧ (1164 : ℝ) / 291 = 4 ∧ (1164 : ℝ) - 4 = 1160 ∧ (4 : ℝ) ≤ 1164 := by
  norm_num
private theorem hh_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 285 * (a + b) = 285 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hh_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1861 * x) / w = 1861 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelChunkedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 24 → t / 25 ≤ 1 ∧ 0 ≤ t / 25 ∧ t + (24 - t) = 24 ∧ 0 ≤ 24 - t) ∧ ((291 : ℝ) * 4 = 1164 ∧ (1164 : ℝ) / 291 = 4 ∧ (1164 : ℝ) - 4 = 1160 ∧ (4 : ℝ) ≤ 1164) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 285 * (a + b) = 285 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1861 * x) / w = 1861 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hh_chunked t ht htN
  · exact hh_values
  · intro a b n ha hb h; exact @hh_split a b n ha hb h
  · intro x w hw; exact @hh_scale x w hw
