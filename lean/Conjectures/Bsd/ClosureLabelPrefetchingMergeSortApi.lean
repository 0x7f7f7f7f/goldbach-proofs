import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hk_prefetching {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 26) :
    t / 27 ≤ 1 ∧ 0 ≤ t / 27 ∧ t + (26 - t) = 26 ∧ 0 ≤ 26 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hk_values :
    (303 : ℝ) * 3 = 909 ∧ (909 : ℝ) / 303 = 3 ∧ (909 : ℝ) - 3 = 906 ∧ (3 : ℝ) ≤ 909 := by
  norm_num
private theorem hk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 297 * (a + b) = 297 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1949 * x) / w = 1949 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPrefetchingMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 26 → t / 27 ≤ 1 ∧ 0 ≤ t / 27 ∧ t + (26 - t) = 26 ∧ 0 ≤ 26 - t) ∧ ((303 : ℝ) * 3 = 909 ∧ (909 : ℝ) / 303 = 3 ∧ (909 : ℝ) - 3 = 906 ∧ (3 : ℝ) ≤ 909) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 297 * (a + b) = 297 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1949 * x) / w = 1949 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hk_prefetching t ht htN
  · exact hk_values
  · intro a b n ha hb h; exact @hk_split a b n ha hb h
  · intro x w hw; exact @hk_scale x w hw
