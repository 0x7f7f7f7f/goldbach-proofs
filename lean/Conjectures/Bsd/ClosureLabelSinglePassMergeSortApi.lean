import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hb_single {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 23) :
    t / 24 ≤ 1 ∧ 0 ≤ t / 24 ∧ t + (23 - t) = 23 ∧ 0 ≤ 23 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hb_values :
    (285 : ℝ) * 4 = 1140 ∧ (1140 : ℝ) / 285 = 4 ∧ (1140 : ℝ) - 4 = 1136 ∧ (4 : ℝ) ≤ 1140 := by
  norm_num
private theorem hb_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 279 * (a + b) = 279 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hb_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1789 * x) / w = 1789 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSinglePassMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 23 → t / 24 ≤ 1 ∧ 0 ≤ t / 24 ∧ t + (23 - t) = 23 ∧ 0 ≤ 23 - t) ∧ ((285 : ℝ) * 4 = 1140 ∧ (1140 : ℝ) / 285 = 4 ∧ (1140 : ℝ) - 4 = 1136 ∧ (4 : ℝ) ≤ 1140) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 279 * (a + b) = 279 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1789 * x) / w = 1789 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hb_single t ht htN
  · exact hb_values
  · intro a b n ha hb h; exact @hb_split a b n ha hb h
  · intro x w hw; exact @hb_scale x w hw
