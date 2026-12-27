import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem am_stooge {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    a ≤ c ∧ c - a = (c - b) + (b - a) ∧ 0 ≤ c - b ∧ a + (c - a) = c := by
  refine ⟨by linarith, by ring, by linarith, by ring⟩

private theorem am_values :
    (140 : ℝ) * 3 = 420 ∧ (420 : ℝ) / 140 = 3 ∧ (420 : ℝ) - 3 = 417 ∧ (3 : ℝ) ≤ 420 := by
  norm_num
private theorem am_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 134 * (a + b) = 134 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem am_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (751 * x) / w = 751 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStoogeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b c : ℝ}, a ≤ b → b ≤ c → a ≤ c ∧ c - a = (c - b) + (b - a) ∧ 0 ≤ c - b ∧ a + (c - a) = c) ∧ ((140 : ℝ) * 3 = 420 ∧ (420 : ℝ) / 140 = 3 ∧ (420 : ℝ) - 3 = 417 ∧ (3 : ℝ) ≤ 420) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 134 * (a + b) = 134 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (751 * x) / w = 751 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h1 h2; exact @am_stooge a b c h1 h2
  · exact am_values
  · intro a b n ha hb h; exact @am_split a b n ha hb h
  · intro x w hw; exact @am_scale x w hw
