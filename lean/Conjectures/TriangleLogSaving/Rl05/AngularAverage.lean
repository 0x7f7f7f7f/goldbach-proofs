import Conjectures.TriangleLogSaving.Rl05.AngularIntegral
import Conjectures.TriangleLogSaving.Rl05.Quartic

noncomputable section
namespace Twist.RL
open Osc Real Finset MeasureTheory
open PrimeRows (X coord)

variable {D : Device} {b : Base} {K n : ℕ} {P : Arc D} {g h : Many.Grid K}
  {f : ℝ → ℝ → ℝ} {s : ℝ}

lemma coord_pair_ct (D : Device) (K : ℕ) (s : ℝ) (hf : Continuous f.uncurry) :
    Continuous fun x : X K => f (coord x 3) (offset D (coord x 2) s) := by
  have he : Continuous (fun x : X K => (coord x 3,offset D (coord x 2) s)) := by
    unfold coord offset
    fun_prop
  exact hf.comp he

lemma offset_average (D : Device) (s a : ℝ) {u : ℝ → ℝ}
    (hu : Function.Periodic u (2*π)) :
    (∫ t, u (offset D t s) ∂unitLaw) = (2*π)⁻¹ * ∫ t in a..a+2*π, u t := by
  let d := s*log 2 + D.A.germ 1
  have he (t : ℝ) : offset D t s = d - 2*π*t := by unfold offset d; ring
  simp_rw [he]
  rw [unitLaw,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_mul u (by positivity : 2*π ≠ 0) d,
    smul_eq_mul,mul_one,mul_zero,sub_zero,← hu.intervalIntegral_add_eq (d-2*π) a,
    sub_add_cancel]

lemma angular_pair_average (D : Device) (s a : ℝ) (hk : 3 ≤ K) (hf : Continuous f.uncurry)
    (hp : ∀ v, Function.Periodic (f v) (2*π)) :
    (∫ x, f (coord x 3) (offset D (coord x 2) s) ∂law K) =
      (2*π)⁻¹ * ∫ v, (∫ t in a..a+2*π, f v t) ∂unitLaw := by
  have he : ix K 3 ≠ ix K 2 := by
    intro e
    have h := congrArg Fin.val e
    rw [ix,ix,num_eq hk,num_eq (by omega : 2 ≤ K)] at h
    omega
  have hc : Continuous fun v => ∫ t in a..a+2*π, f v t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have hx := coord_pair_ct D K s hf
  have h2 (x : X K) (t : ℝ) : coord (Function.update x (ix K 2) t) 2 = t :=
    Function.update_self ..
  have h3 (x : X K) (t : ℝ) : coord (Function.update x (ix K 2) t) 3 = coord x 3 :=
    Function.update_of_ne he ..
  have h4 (x : X K) : (∫ t, f (coord (Function.update x (ix K 2) t) 3)
      (offset D (coord (Function.update x (ix K 2) t) 2) s) ∂unitLaw) =
      (2*π)⁻¹ * ∫ t in a..a+2*π, f (coord x 3) t := by
    simp_rw [h2,h3]
    exact offset_average D s a (hp (coord x 3))
  refine (resample (ix K 2) hx).trans ?_
  simp_rw [h4]
  rw [integral_const_mul]
  let I (v : ℝ) := ∫ t in a..a+2*π, f v t
  have eq : (∫ x, I (coord x 3) ∂law K) = ∫ t, I t ∂unitLaw :=
    integral_comp_eval (μ := fun _ => unitLaw) (i := ix K 3) (f := I) hc.aestronglyMeasurable
  exact congrArg (fun z => (2*π)⁻¹ * z) eq

lemma quartic_ct (D : Device) (b : Base) (h : Many.Grid K) (s r : ℝ) :
    Continuous fun v => quartic (mThree D b h s v r) := by
  have hg : Continuous (fun v : ℝ => (r,v)) := continuous_const.prodMk continuous_id'
  exact ((mThree_ct D b h s).comp hg).sqrt.sqrt

lemma Arc.loss_ct (P : Arc D) (b : Base) (h : Many.Grid K) (s : ℝ) :
    Continuous fun v => P.loss b (mThree D b h s v) :=
  continuous_finsetSum P.zeros fun r _ => (quartic_ct D b h s r).const_mul _

lemma Arc.strict (hp : P.Calibrated b) (hc : Coupled g h n) (hr : Many.Ready h b) (s : ℝ) :
    b.w (-600007) + P.loss b (mTwo D b g) ≤
      ∫ v, P.loss b (mThree D b h s v) ∂unitLaw := by
  have hi (r : ℝ) := unit_int ((quartic_ct D b h s r).const_mul (coeff D b r))
  unfold Arc.loss
  rw [integral_finsetSum _ (fun r _ => hi r)]
  have h0 := mul_le_mul_of_nonneg_right (coeff_origin hr.toRich hp) (b.nn (-5))
  rw [b.prod] at h0
  have hsum := single_le_sum (f := fun r => coeff D b r * b.w (-5))
    (fun r _ => mul_nonneg (coeff_nn ..) (b.nn _)) P.origin
  refine (add_le_add_left (h0.trans hsum) _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [← mul_add,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (quartic_gain hc hr (row_priced D b r) (row_zero D b r) s)
    (coeff_nn ..)

end Twist.RL
end
