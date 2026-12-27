import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Zb01.Shift.Comparison
import Conjectures.TriangleLogSaving.Zb01.Shift.Truncation

noncomputable section
open MeasureTheory Set Polynomial
namespace ZeroWindow
open Shift

theorem shift_bound {n p : ℕ} {P : ℂ[X]} {T h q α b δ : ℝ} {u : ℝ → ℝ}
    (hm : Matched δ (2*n*p) P ((X^(2*n)-1)^p)) (hd : 0 ≤ δ)
    (hh : 0 < h) (ha : 0 < α) (hq : q = Real.exp (-α*h))
    (hb : 2*b = (↑(2*n*p:ℕ):ℝ)*h) (hp : (p:ℝ) ≤ T)
    (hsmall : q^(2*n) ≤ 1/2) (hcost : (↑(2*n*p:ℕ):ℝ)*δ/(1-q) ≤ 2*T)
    (hu : Continuous u) (hi : IntegrableOn (tail u α b) (Set.Ici (-b)))
    (hz : act h 1 P (fun x => (u x:ℂ)) = 0) :
    (∫ x in Set.Ici (-b), tail u α b x) ≤ Real.exp (6*T) * core u b := by
  have hqp : 0 ≤ q := by rw [hq]; exact (Real.exp_pos _).le
  have hql : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hh
  obtain ⟨hfwd, hrev⟩ := norm_equiv h hm hd hqp hql hp hsmall hcost
  let g := (Ici (-b)).indicator (weighted u α b)
  let v := (Icc (-b) b).indicator (weighted u α b)
  have hw := integrable_weighted hu hi
  have hg : Integrable g := hw.integrable_indicator measurableSet_Ici
  have hv : Integrable v := (hw.mono_set Icc_subset_Ici_self).integrable_indicator measurableSet_Icc
  have hleft := hrev g hg
  have hright := hfwd v hv
  rw [act_one] at hleft hright
  have hmid : mass (act h q P g) ≤ mass (act h q P v) :=
    mass_mono (integrable_act h q P hg) (integrable_act h q P hv)
      (truncate_le (matched_degree hm) hh hq hb hz)
  calc
    (∫ x in Ici (-b), tail u α b x) = mass g := (mass_indicator measurableSet_Ici u α b).symm
    _ ≤ Real.exp (3*T) * mass (act h q P g) := hleft
    _ ≤ Real.exp (3*T) * (Real.exp (3*T) * mass v) :=
      mul_le_mul_of_nonneg_left (hmid.trans hright) (Real.exp_pos _).le
    _ = Real.exp (6*T) * mass v := by
      rw [← mul_assoc, ← Real.exp_add, show 3*T + 3*T = 6*T by ring]
    _ ≤ Real.exp (6*T) * core u b :=
      mul_le_mul_of_nonneg_left (weighted_core ha hu hi) (Real.exp_pos _).le

end ZeroWindow
