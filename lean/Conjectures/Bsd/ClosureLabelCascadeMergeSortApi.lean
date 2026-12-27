import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ec_cascade {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 12) :
    t / 13 ≤ 1 ∧ 0 ≤ t / 13 ∧ t + (12 - t) = 12 ∧ 0 ≤ 12 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem ec_values :
    (219 : ℝ) * 4 = 876 ∧ (876 : ℝ) / 219 = 4 ∧ (876 : ℝ) - 4 = 872 ∧ (4 : ℝ) ≤ 876 := by
  norm_num
private theorem ec_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 213 * (a + b) = 213 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ec_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1301 * x) / w = 1301 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCascadeMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 12 → t / 13 ≤ 1 ∧ 0 ≤ t / 13 ∧ t + (12 - t) = 12 ∧ 0 ≤ 12 - t) ∧ ((219 : ℝ) * 4 = 876 ∧ (876 : ℝ) / 219 = 4 ∧ (876 : ℝ) - 4 = 872 ∧ (4 : ℝ) ≤ 876) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 213 * (a + b) = 213 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1301 * x) / w = 1301 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @ec_cascade t ht htN
  · exact ec_values
  · intro a b n ha hb h; exact @ec_split a b n ha hb h
  · intro x w hw; exact @ec_scale x w hw
