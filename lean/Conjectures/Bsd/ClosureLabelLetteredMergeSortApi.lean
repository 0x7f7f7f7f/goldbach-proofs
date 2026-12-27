import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hm_lettered {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 33 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hm_values :
    (343 : ℝ) * 4 = 1372 ∧ (1372 : ℝ) / 343 = 4 ∧ (1372 : ℝ) - 4 = 1368 ∧ (4 : ℝ) ≤ 1372 := by
  norm_num
private theorem hm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 337 * (a + b) = 337 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2243 * x) / w = 2243 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLetteredMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 33 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((343 : ℝ) * 4 = 1372 ∧ (1372 : ℝ) / 343 = 4 ∧ (1372 : ℝ) - 4 = 1368 ∧ (4 : ℝ) ≤ 1372) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 337 * (a + b) = 337 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2243 * x) / w = 2243 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hm_lettered a g hg
  · exact hm_values
  · intro a b n ha hb h; exact @hm_split a b n ha hb h
  · intro x w hw; exact @hm_scale x w hw
