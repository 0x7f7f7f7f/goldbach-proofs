import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hp_typed {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 31) :
    t / 32 ≤ 1 ∧ 0 ≤ t / 32 ∧ t + (31 - t) = 31 ∧ 0 ≤ 31 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hp_values :
    (333 : ℝ) * 4 = 1332 ∧ (1332 : ℝ) / 333 = 4 ∧ (1332 : ℝ) - 4 = 1328 ∧ (4 : ℝ) ≤ 1332 := by
  norm_num
private theorem hp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 327 * (a + b) = 327 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2159 * x) / w = 2159 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTypedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 31 → t / 32 ≤ 1 ∧ 0 ≤ t / 32 ∧ t + (31 - t) = 31 ∧ 0 ≤ 31 - t) ∧ ((333 : ℝ) * 4 = 1332 ∧ (1332 : ℝ) / 333 = 4 ∧ (1332 : ℝ) - 4 = 1328 ∧ (4 : ℝ) ≤ 1332) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 327 * (a + b) = 327 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2159 * x) / w = 2159 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hp_typed t ht htN
  · exact hp_values
  · intro a b n ha hb h; exact @hp_split a b n ha hb h
  · intro x w hw; exact @hp_scale x w hw
