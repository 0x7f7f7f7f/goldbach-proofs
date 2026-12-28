import Conjectures.TriangleLogSaving.Rv01.CWindow

noncomputable section
namespace TriangleRv01.Low
open Osc MeasureTheory
open PrimeRows (X)

lemma log4_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.log r|^4 ≤ 1000000 * (r^2+r^(-(1/12):ℝ)) := by
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    simp
  have hp := Real.pow_div_factorial_le_exp (|Real.log r|/12) (by positivity) 4
  have hq : Real.exp (|Real.log r|/12) ≤ r^2+r^(-(1/12):ℝ) := by
    by_cases hl : 0 ≤ Real.log r
    · rw [abs_of_nonneg hl]
      apply le_add_of_le_of_nonneg _ (by positivity)
      have he : r^2 = Real.exp (2*Real.log r) := by
        rw [mul_comm,Real.exp_mul,Real.exp_log h]
        norm_num
      rw [he]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_neg (lt_of_not_ge hl),Real.rpow_def_of_pos h (-(1/12):ℝ),
      show Real.log r * (-(1/12):ℝ) = -Real.log r / 12 by ring]
    exact le_add_of_nonneg_left (sq_nonneg _)
  norm_num [Nat.factorial] at hp
  linarith only [hp,hq,Real.exp_pos (|Real.log r|/12)]

lemma fourth {K : ℕ} {F : X K → ℂ} {H : ℝ} (hh : 100 ≤ H)
    (hf : Continuous F)
    (hi : Integrable (fun x => ‖F x‖^(-(1/12):ℝ)) (law K))
    (hl : (∫ x, ‖F x‖^(-(1/12):ℝ) ∂law K) ≤ H^4)
    (hu : (∫ x, ‖F x‖^2 ∂law K) ≤ H^4) :
    Mom (law K) 4 (fun x => |Real.log ‖F x‖|) (H^4) := by
  have hpos : 0 < H := by linarith
  have hm : Measurable (fun x => |Real.log ‖F x‖|) :=
    continuous_abs.measurable.comp (Real.measurable_log.comp hf.norm.measurable)
  let B := fun x => 1000000 * (‖F x‖^2 + ‖F x‖^(-(1/12):ℝ))
  have hj : Integrable (fun x => ‖F x‖^2) (law K) := cube_int (hf.norm.pow _)
  have hb : Integrable B (law K) := (hj.add hi).const_mul _
  have hd : ∀ x, ‖|Real.log ‖F x‖|‖^4 ≤ B x := by
    intro x
    rw [Real.norm_eq_abs,abs_abs]
    exact log4_le (norm_nonneg _)
  have hc : Integrable (fun x => ‖|Real.log ‖F x‖|‖^4) (law K) :=
    hb.mono' (hm.norm.pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖|Real.log ‖F x‖|‖^4)]
        exact hd x)
  apply Mom.make (by decide) (by positivity) hm.aestronglyMeasurable hc
  refine (integral_mono hc hb hd).trans ?_
  unfold B
  rw [integral_const_mul,integral_add hj hi]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hh 4
  have h₂ : (H^4)^2 ≤ (H^4)^4 :=
    pow_le_pow_right₀ (by linarith only [h₁]) (by decide)
  refine le_trans ?_ h₂
  nlinarith only [hu,hl,h₁,pow_nonneg hpos.le 4]

end TriangleRv01.Low
