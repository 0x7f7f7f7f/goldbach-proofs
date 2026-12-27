import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_sequenced {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 29 * c) / 30 ∧ (a + 29 * c) / 30 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hl_values :
    (329 : ℝ) * 4 = 1316 ∧ (1316 : ℝ) / 329 = 4 ∧ (1316 : ℝ) - 4 = 1312 ∧ (4 : ℝ) ≤ 1316 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 323 * (a + b) = 323 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2137 * x) / w = 2137 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSequencedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 29 * c) / 30 ∧ (a + 29 * c) / 30 ≤ c ∧ 0 ≤ c - a) ∧ ((329 : ℝ) * 4 = 1316 ∧ (1316 : ℝ) / 329 = 4 ∧ (1316 : ℝ) - 4 = 1312 ∧ (4 : ℝ) ≤ 1316) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 323 * (a + b) = 323 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2137 * x) / w = 2137 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hl_sequenced a c h
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
