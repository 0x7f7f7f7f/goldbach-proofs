import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ho_sealed {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 33) :
    t / 34 ≤ 1 ∧ 0 ≤ t / 34 ∧ t + (33 - t) = 33 ∧ 0 ≤ 33 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem ho_values :
    (345 : ℝ) * 4 = 1380 ∧ (1380 : ℝ) / 345 = 4 ∧ (1380 : ℝ) - 4 = 1376 ∧ (4 : ℝ) ≤ 1380 := by
  norm_num
private theorem ho_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 339 * (a + b) = 339 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ho_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2267 * x) / w = 2267 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSealedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 33 → t / 34 ≤ 1 ∧ 0 ≤ t / 34 ∧ t + (33 - t) = 33 ∧ 0 ≤ 33 - t) ∧ ((345 : ℝ) * 4 = 1380 ∧ (1380 : ℝ) / 345 = 4 ∧ (1380 : ℝ) - 4 = 1376 ∧ (4 : ℝ) ≤ 1380) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 339 * (a + b) = 339 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2267 * x) / w = 2267 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @ho_sealed t ht htN
  · exact ho_values
  · intro a b n ha hb h; exact @ho_split a b n ha hb h
  · intro x w hw; exact @ho_scale x w hw
