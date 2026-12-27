import Conjectures.TriangleLogSaving.Zd04.Samples.Infinity
import Conjectures.TriangleLogSaving.Zd04.Contour.Result
import Conjectures.TriangleLogSaving.Zd04.Modular.Result

noncomputable section
open Filter Topology Set MeasureTheory Complex
namespace HalfLog.Samples

theorem arcInt_of_limit {g : ℂ → ℂ} {a : ℂ}
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, 0 < z.im → g (2+z) = g z)
    (hc : cusp g) (hl : Tendsto g high (𝓝 a)) : arcInt g = 2*a := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := (Metric.tendsto_nhds.mp hl) (ε/2) (by positivity)
  obtain ⟨Y, hbound, hs⟩ := ((eventually_comap.mp h).and (eventually_gt_atTop 0)).exists
  let f (x : ℝ) := g (x + I*Y)
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact ContinuousAt.comp (f := fun y : ℝ => (y:ℂ)+I*Y) (g := g) (x := x)
      (hd _ (by simpa using hs)).continuousAt (by fun_prop)
  have he : arcInt g - 2*a = ∫ x : ℝ in (-1:ℝ)..1, f x - a := by
    rw [arcInt_horizontal hd hp hc hs,
      intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul]
    norm_num [f]
  rw [he]
  have h1 : ∀ x : ℝ, ‖f x - a‖ ≤ ε/2 := by
    intro x
    rw [← dist_eq_norm]
    exact le_of_lt (hbound (x + I*Y) (by simp))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => h1 x)).trans ?_
  norm_num

theorem arcInt_form_zero : arcInt (form 0) = 2 := by
  have h : Tendsto (form 0) high (𝓝 1) := by simpa using form_lead 0
  simpa using arcInt_of_limit (form_diff 0) (form_period 0) (form_cusp 0) h

private theorem theta_period_multiple (n : ℕ) (z : ℂ) :
    jacobiTheta ((2+z)*n) = jacobiTheta (z*n) := by
  have ha (j : ℕ) (u : ℂ) : jacobiTheta (2*j+u) = jacobiTheta u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (2:ℂ)*(j+1:ℕ)+u = 2+(2*j+u) by push_cast; ring, jacobiTheta_two_add, ih]
  rw [add_mul, ha]

private theorem theta_crude {z : ℂ} (hz : 0 < z.im) :
    ‖jacobiTheta z - 1‖ * z.im ≤ 2 := by
  have hpos : 0 < Real.pi * z.im := mul_pos Real.pi_pos hz
  have h1 : 0 < 1 - Real.exp (-Real.pi*z.im) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine (mul_le_mul_of_nonneg_right (norm_jacobiTheta_sub_one_le hz) hz.le).trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ h1]
  have h : (1+z.im)*Real.exp (-Real.pi*z.im) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    nlinarith [Real.add_one_le_exp (Real.pi*z.im), Real.pi_gt_three]
  linarith

theorem twisted_diff {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (twisted n (form k)) z := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  have hz' : 0 < (z*n).im := by simpa using mul_pos hz hn0
  have hh : DifferentiableAt ℂ (fun v : ℂ => v*n) z :=
    (differentiableAt_id (x := z)).mul_const (n:ℂ)
  have hh' : DifferentiableAt ℂ (fun v : ℂ => jacobiTheta (v*n)) z :=
    DifferentiableAt.comp (f := fun v : ℂ => v*n) (g := jacobiTheta) z
      (differentiableAt_jacobiTheta hz') hh
  unfold twisted
  exact (form_diff k z hz).fun_mul (hh'.sub_const 1)

theorem twisted_cusp {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : cusp (twisted n (form k)) := by
  intro m
  obtain ⟨C, hc, h⟩ := form_cusp k (m+1)
  refine ⟨2*C, by positivity, fun z hz hz' hu => ?_⟩
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : z.im ≤ (z*n).im := by
    simpa using le_mul_of_one_le_right hz.le hn1
  have ht := (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans
    (theta_crude (hz.trans_le hl))
  rw [twisted, norm_mul]
  refine (mul_le_mul_of_nonneg_right (h z hz hz' hu) (norm_nonneg _)).trans ?_
  rw [pow_succ]
  calc
    _ = (C*z.im^m) * (‖jacobiTheta (z*n) - 1‖*z.im) := by ring
    _ ≤ (C*z.im^m) * 2 := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem arcInt_twisted (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    arcInt (twisted n (form k)) = 2 * (if k=n then 2 else 0) := by
  refine arcInt_of_limit (twisted_diff hn k) ?_ (twisted_cusp hn k) (twisted_lead n k hn hk)
  intro z hz
  rw [twisted, twisted, form_period k z hz, theta_period_multiple]

end HalfLog.Samples
