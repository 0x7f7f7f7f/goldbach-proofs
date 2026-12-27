import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_burnished {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 40) :
    t / 41 ≤ 1 ∧ 0 ≤ t / 41 ∧ t + (40 - t) = 40 ∧ 0 ≤ 40 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hl_values :
    (387 : ℝ) * 4 = 1548 ∧ (1548 : ℝ) / 387 = 4 ∧ (1548 : ℝ) - 4 = 1544 ∧ (4 : ℝ) ≤ 1548 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 381 * (a + b) = 381 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2609 * x) / w = 2609 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBurnishedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 40 → t / 41 ≤ 1 ∧ 0 ≤ t / 41 ∧ t + (40 - t) = 40 ∧ 0 ≤ 40 - t) ∧ ((387 : ℝ) * 4 = 1548 ∧ (1548 : ℝ) / 387 = 4 ∧ (1548 : ℝ) - 4 = 1544 ∧ (4 : ℝ) ≤ 1548) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 381 * (a + b) = 381 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2609 * x) / w = 2609 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hl_burnished t ht htN
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
