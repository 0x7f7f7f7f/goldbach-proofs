import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_two {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 27) :
    t / 28 ≤ 1 ∧ 0 ≤ t / 28 ∧ t + (27 - t) = 27 ∧ 0 ≤ 27 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hq_values :
    (309 : ℝ) * 3 = 927 ∧ (927 : ℝ) / 309 = 3 ∧ (927 : ℝ) - 3 = 924 ∧ (3 : ℝ) ≤ 927 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 303 * (a + b) = 303 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1997 * x) / w = 1997 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTwoLevelMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 27 → t / 28 ≤ 1 ∧ 0 ≤ t / 28 ∧ t + (27 - t) = 27 ∧ 0 ≤ 27 - t) ∧ ((309 : ℝ) * 3 = 927 ∧ (927 : ℝ) / 309 = 3 ∧ (927 : ℝ) - 3 = 924 ∧ (3 : ℝ) ≤ 927) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 303 * (a + b) = 303 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1997 * x) / w = 1997 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hq_two t ht htN
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
