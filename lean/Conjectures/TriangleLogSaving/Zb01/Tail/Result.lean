import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Zb01.Tail.Integral

noncomputable section
open MeasureTheory
namespace ZeroWindow

theorem exclude_positive : ∃ B : ℝ, 0 < B ∧ ∀ (T b : ℝ) (u : ℝ → ℝ),
    B ≤ T → 0 < T → 10 ≤ Real.log T → 0 < b → 2 * b ≤ Real.log T + 2 →
    Continuous u → sym u → Integrable (fun x => ZetaWindow.phi x * u x) →
    (∫ x : ℝ, ZetaWindow.phi x * u x) = 0 →
    IntegrableOn (tail u (T / (Real.pi * Real.log T)) b) (Set.Ici (-b)) →
    (∫ x in Set.Ici (-b), tail u (T / (Real.pi * Real.log T)) b x) ≤
      Real.exp (6 * T) * core u b →
    ∃ x : ℝ, |x| ≤ (Real.log T + 6) / 2 ∧ u x ≤ 0 := by
  obtain ⟨B, hB, hfar⟩ := Tail.phi_tail
  refine ⟨B, hB, ?_⟩
  intro T b u hBT hT hL hb hbL hc hs hi hz ht htail
  by_contra hno
  have hu : ∀ x : ℝ, |x| ≤ (Real.log T + 6) / 2 → 0 < u x :=
    fun x hx => lt_of_not_ge fun h => hno ⟨x, hx, h⟩
  have hbR : b ≤ (Real.log T + 6) / 2 := by linarith
  have hpos := Tail.core_pos hb hc (fun x hx => hu x (hx.trans hbR))
  have hcmp := Tail.compare_integrals hb hbR (Real.exp_pos _).le hc hs hu
    (Tail.phi_core hT hbL) (hfar T b hBT hT hL hbL) hi ht
  rw [hz, zero_add] at hcmp
  apply (not_lt_of_ge hcmp)
  calc
    _ ≤ Real.exp (-62 * T) * (Real.exp (6 * T) * core u b + Real.exp (6 * T) * core u b) :=
      mul_le_mul_of_nonneg_left (add_le_add htail htail) (Real.exp_pos _).le
    _ = Real.exp (-62 * T) * (Real.exp (6 * T) + Real.exp (6 * T)) * core u b := by ring
    _ < _ := mul_lt_mul_of_pos_right (Tail.strict_gap hT hL) hpos

end ZeroWindow
