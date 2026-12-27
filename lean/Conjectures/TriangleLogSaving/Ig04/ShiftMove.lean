import Conjectures.TriangleLogSaving.Ig04.ShiftBox

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Set Filter GoldbachR581
open scoped Topology ComplexConjugate

variable {T a c x : ℝ} {z : ℂ}

lemma horizontal (hT : 0 ≤ T) (hp : Spectrum T a c z) (hx : 0 ≤ x)
    (u : ℝ → ℝ) (hu : ∀ R, 0 ≤ R → |u R| = R) :
    Tendsto (fun R => ∫ b in c..a, J T (-1) (verticalPoint b (u R)) *
      edge x (verticalPoint b (u R))) atTop (𝓝 0) := by
  have hca : c ≤ a := by linarith only [hp.hg,hp.ha]
  have hc : 0 < c := by linarith only [hp.hc]
  have hlim : Tendsto (fun R : ℝ => 4 * amp T / (1 + R)^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ?_)
    exact tendsto_atTop_mono (fun R => le_add_of_nonneg_left zero_le_one) tendsto_id
  have he := (((hlim.mul_const 2).mul_const (Real.exp (a*x) / c)).mul_const |a-c|)
  simp only [zero_mul] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop (2 * amp T)] with R hR
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro b hb
  rw [uIoc_of_le hca] at hb
  have h0 := hu R (le_trans (mul_nonneg (by norm_num) (amp_pos _).le) hR)
  have hbr := hc.trans hb.1
  have hi : 0 ≤ (verticalPoint b (u R)).re := by simpa using hbr.le
  have hs := seed_slope hT hi
  rw [verticalPoint_im,h0] at hs
  have hq := inv_large hT (by simp : ‖(-1:ℂ)‖ = 1) hi
    (by rw [verticalPoint_im,h0]; exact hR)
  have hw : ‖edge x (verticalPoint b (u R))‖ ≤ Real.exp (a*x) / c := by
    have hl : c ≤ (verticalPoint b (u R)).re := by simpa using hb.1.le
    refine (edge_le hl hc x).trans ?_
    rw [verticalPoint_re]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.2 hx)) hc.le
  rw [norm_mul, J, div_eq_mul_inv, norm_mul, norm_neg]
  have hA := amp_pos T
  exact mul_le_mul (mul_le_mul hs hq (norm_nonneg _) (by positivity)) hw
    (norm_nonneg _) (by positivity)

lemma shift_eq (hT : 0 ≤ T) (hp : Spectrum T a c z) (hx : 0 ≤ x) :
    integralJ T a x (-1) + (edge x z + edge x (conj z)) = integralJ T c x (-1) := by
  have hc : 0 < c := by linarith only [hp.hc]
  have ha : 0 < a := by linarith only [hp.hs,hp.ha]
  have hr : ‖(-1:ℂ)‖ = 1 := by simp
  let F (w : ℂ) := J T (-1) w * edge x w
  let U := ∫ t, F (verticalPoint a t)
  let V := ∫ t, F (verticalPoint c t)
  let P : ℂ := ↑(2 * Real.pi)
  let Z := edge x z + edge x (conj z)
  have hri := edge_int ha x (J_int hT hr ha (safe_right hp hr)) (J_cont (safe_right hp hr))
  have hli := edge_int hc x (J_int hT hr hc (safe_left hp)) (J_cont (safe_left hp))
  have hR := intervalIntegral_tendsto_integral hri tendsto_neg_atTop_atBot tendsto_id
  have hL := intervalIntegral_tendsto_integral hli tendsto_neg_atTop_atBot tendsto_id
  have h1 := horizontal hT hp hx (fun R => -R) (fun R h => by rw [abs_neg,abs_of_nonneg h])
  have h2 := horizontal hT hp hx (fun R => R) (fun _ h => abs_of_nonneg h)
  have hcont : Tendsto (fun R : ℝ => rectangleIntegral F c a (-R) R) atTop
      (𝓝 (I * U - I * V)) := by
    simpa only [rectangleIntegral, F, U, V, id_eq, zero_sub, sub_zero, zero_add] using
      (((h1.sub h2).add (hR.const_mul I)).sub (hL.const_mul I))
  have hres : I * U - I * V = -P * I * Z := by
    refine tendsto_nhds_unique_of_eventuallyEq hcont tendsto_const_nhds ?_
    filter_upwards [eventually_gt_atTop z.im] with R hR
    exact box_eq hp hR x
  have hUV : U - V = P * (-Z) := by
    apply mul_left_cancel₀ I_ne_zero
    rw [mul_sub, hres]
    ring
  have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  change P⁻¹ * U + Z = P⁻¹ * V
  have h : P⁻¹ * U - P⁻¹ * V = -Z := by
    rw [← mul_sub, hUV, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  linear_combination h

end Ig04Core.Mell
