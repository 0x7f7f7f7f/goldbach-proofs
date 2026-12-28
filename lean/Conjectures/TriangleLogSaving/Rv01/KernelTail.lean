import Conjectures.TriangleLogSaving.Rv01.KernelCircle

/-! Frullani's identity on a finite logarithmic interval.  Translating
    by log ‖z‖ leaves two short endpoint intervals. -/
noncomputable section
namespace TriangleRv01.LogKernel
open MeasureTheory Filter Set
open scoped Classical Interval

def Decay := ∀ s : ℝ, ‖circle s‖ ≤ 120/(1+Real.exp s)^(1/3:ℝ)

private lemma left_ray (s t : ℝ) : ‖1-ray s t‖ ≤ 2 * Real.exp (s/48) := by
  rcases le_total s 0 with h|h
  · rw [norm_sub_rev]
    apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=Real.exp s *
      Real.cos (2*Real.pi*t))).trans
    rw [Real.norm_eq_abs,abs_mul,Real.abs_exp]
    have he : Real.exp s ≤ Real.exp (s/48) := Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
      (he.trans (by linarith [Real.exp_pos (s/48)]))
  · apply (norm_sub_le ..).trans
    have he := Real.one_le_exp (show 0 ≤ s/48 by linarith)
    rw [norm_one,show ‖ray s t‖ = 1 from Complex.norm_exp_I_mul_ofReal _]
    linarith

private lemma left_circle (s : ℝ) : ‖1-circle s‖ ≤ 2 * Real.exp (s/48) := by
  have hr : Continuous (ray s) := by unfold ray;fun_prop
  have he : 1 - circle s = ∫ t in Icc (0:ℝ) 1, 1 - ray s t := by
    rw [integral_sub (integrable_const _) hr.integrableOn_Icc]
    simp [circle]
  rw [he]
  apply (norm_integral_le_of_norm_le_const (Eventually.of_forall (left_ray s))).trans
  simp

private lemma right_circle (hd : Decay) (s : ℝ) :
    ‖circle s‖ ≤ 120 * Real.exp (-s/48) := by
  have h1 : Real.exp (s/48) ≤ (1+Real.exp s)^(1/3:ℝ) := by
    rcases le_total s 0 with h|h
    · apply (Real.exp_le_one_iff.mpr (show s/48 ≤ 0 by linarith)).trans
      exact Real.one_le_rpow (by linarith [Real.exp_pos s]) (by norm_num)
    · apply le_trans _ (Real.rpow_le_rpow (Real.exp_pos s).le
        (show Real.exp s ≤ 1+Real.exp s by linarith) (by norm_num : (0:ℝ) ≤ 1/3))
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      exact Real.exp_le_exp.mpr (by linarith)
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact (hd _).trans (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) h1)

private lemma diff_endpoints (T l : ℝ) :
    (l:ℂ) - (∫ s in -T..T, circle s - circle (s+l)) =
      (∫ s in -T..-T+l, 1 - circle s) + ∫ s in T..T+l, circle s := by
  have hi (a b : ℝ) := continuous_circle.intervalIntegrable (μ:=volume) a b
  have hs : Continuous (fun s => circle (s+l)) := continuous_circle.comp
    (continuous_id.add continuous_const)
  have he : (∫ s in -T..T, circle s) - (∫ s in -T+l..T+l, circle s) =
      (∫ s in -T..-T+l, circle s) - (∫ s in T..T+l, circle s) := by
    rw [sub_eq_sub_iff_add_eq_add,
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [intervalIntegral.integral_sub (hi _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,he,
    intervalIntegral.integral_sub intervalIntegrable_const (hi _ _),
    intervalIntegral.integral_const,add_sub_cancel_left,Complex.real_smul,mul_one]
  abel

def size (z : ℂ) := Real.exp (|Real.log ‖z‖|/24)
def weight (z : ℂ) := 1 + ‖z‖^2 + ‖z‖^(-(1/12):ℝ)

lemma size_one (z : ℂ) : 1 ≤ size z :=
  Real.one_le_exp (by positivity)

lemma log_size (z : ℂ) : |Real.log ‖z‖| ≤ 24 * size z := by
  unfold size
  linarith [Real.add_one_le_exp (|Real.log ‖z‖|/24)]

lemma size_sq {z : ℂ} (hz : z ≠ 0) : size z ^ 2 ≤ weight z := by
  have hr := norm_pos_iff.mpr hz
  rw [size,weight,← Real.exp_nat_mul, Real.rpow_def_of_pos hr]
  rcases le_total (Real.log ‖z‖) 0 with h|h
  · rw [abs_of_nonpos h, show ↑(2:ℕ)*(-Real.log ‖z‖/24) =
        Real.log ‖z‖ * (-(1/12):ℝ) by push_cast;ring]
    exact le_add_of_nonneg_left (by positivity)
  · rw [abs_of_nonneg h]
    have he : Real.exp (↑(2:ℕ)*(Real.log ‖z‖/24)) ≤ ‖z‖^2 := by
      conv_rhs => rw [←Real.exp_log hr,← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast;linarith)
    linarith only [he,Real.exp_pos (Real.log ‖z‖ * (-(1/12):ℝ))]

lemma tail (hd : Decay) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ≠ 0) :
    ‖(Real.log ‖z‖ : ℂ) - smooth T z‖ ≤
      6000 * Real.exp (-T/48) * size z := by
  rw [smooth_circle hT hz,diff_endpoints]
  let l := Real.log ‖z‖
  have hu : ‖∫ s in -T..-T+l, 1 - circle s‖ ≤
      2 * Real.exp ((-T+|l|)/48) * |l| := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.exp ((-T+|l|)/48)) ?_) (by rw [add_sub_cancel_left])
    intro s hs
    apply (left_circle _).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    rcases mem_uIoc.mp hs with h|h <;> linarith [le_abs_self l,abs_nonneg l]
  have hv : ‖∫ s in T..T+l, circle s‖ ≤
      120 * Real.exp ((-T+|l|)/48) * |l| := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 120 * Real.exp ((-T+|l|)/48)) ?_) (by rw [add_sub_cancel_left])
    intro s hs
    apply (right_circle hd _).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    rcases mem_uIoc.mp hs with h|h <;> linarith [neg_le_abs l,abs_nonneg l]
  apply (norm_add_le ..).trans ((add_le_add hu hv).trans ?_)
  have hl : |l| ≤ 48 * Real.exp (|l|/48) := by linarith [Real.add_one_le_exp (|l|/48)]
  have he : Real.exp ((-T+|l|)/48) * Real.exp (|l|/48) = Real.exp (-T/48)*size z := by
    rw [←Real.exp_add,size,←Real.exp_add]
    unfold l
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos ((-T+|l|)/48)).le
  linarith only [hh,he,mul_pos (Real.exp_pos (-T/48)) (show 0 < size z from
    zero_lt_one.trans_le (size_one _))]

end TriangleRv01.LogKernel
end
