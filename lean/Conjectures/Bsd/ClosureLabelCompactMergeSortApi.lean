import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_compact {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 28 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hn_values :
    (313 : ℝ) * 3 = 939 ∧ (939 : ℝ) / 313 = 3 ∧ (939 : ℝ) - 3 = 936 ∧ (3 : ℝ) ≤ 939 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 307 * (a + b) = 307 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2017 * x) / w = 2017 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCompactMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 28 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((313 : ℝ) * 3 = 939 ∧ (939 : ℝ) / 313 = 3 ∧ (939 : ℝ) - 3 = 936 ∧ (3 : ℝ) ≤ 939) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 307 * (a + b) = 307 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2017 * x) / w = 2017 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hn_compact a g hg
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
