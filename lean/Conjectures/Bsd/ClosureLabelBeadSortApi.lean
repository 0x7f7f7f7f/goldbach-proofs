import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bk_bead {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    a ≤ c ∧ c - a = (c - b) + (b - a) ∧ 0 ≤ c - b ∧ a + (c - a) = c := by
  refine ⟨by linarith, by ring, by linarith, by ring⟩

private theorem bk_values :
    (150 : ℝ) * 3 = 450 ∧ (450 : ℝ) / 150 = 3 ∧ (450 : ℝ) - 3 = 447 ∧ (3 : ℝ) ≤ 450 := by
  norm_num
private theorem bk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 144 * (a + b) = 144 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (823 * x) / w = 823 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBeadSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b c : ℝ}, a ≤ b → b ≤ c → a ≤ c ∧ c - a = (c - b) + (b - a) ∧ 0 ≤ c - b ∧ a + (c - a) = c) ∧ ((150 : ℝ) * 3 = 450 ∧ (450 : ℝ) / 150 = 3 ∧ (450 : ℝ) - 3 = 447 ∧ (3 : ℝ) ≤ 450) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 144 * (a + b) = 144 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (823 * x) / w = 823 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h1 h2; exact @bk_bead a b c h1 h2
  · exact bk_values
  · intro a b n ha hb h; exact @bk_split a b n ha hb h
  · intro x w hw; exact @bk_scale x w hw
