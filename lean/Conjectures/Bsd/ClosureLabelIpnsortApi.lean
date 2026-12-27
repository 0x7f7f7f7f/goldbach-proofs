import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dn_ipnsort {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 4 * b ∧ b ≤ 4 * a + b ∧ 0 ≤ a * b ∧ (a + 4 * b) - 4 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem dn_values :
    (178 : ℝ) * 3 = 534 ∧ (534 : ℝ) / 178 = 3 ∧ (534 : ℝ) - 3 = 531 ∧ (3 : ℝ) ≤ 534 := by
  norm_num
private theorem dn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 172 * (a + b) = 172 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1019 * x) / w = 1019 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelIpnsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 4 * b ∧ b ≤ 4 * a + b ∧ 0 ≤ a * b ∧ (a + 4 * b) - 4 * b = a) ∧ ((178 : ℝ) * 3 = 534 ∧ (534 : ℝ) / 178 = 3 ∧ (534 : ℝ) - 3 = 531 ∧ (3 : ℝ) ≤ 534) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 172 * (a + b) = 172 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1019 * x) / w = 1019 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @dn_ipnsort a b ha hb
  · exact dn_values
  · intro a b n ha hb h; exact @dn_split a b n ha hb h
  · intro x w hw; exact @dn_scale x w hw
