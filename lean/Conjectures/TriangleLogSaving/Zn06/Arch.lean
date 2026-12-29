import Conjectures.TriangleLogSaving.Zn06.Division

/- The right and left vertical integrals agree after cancellation of all
   poles in the intervening strip. We use the Xi bounds from ZE02. -/
noncomputable section
open MeasureTheory ZE GridStability ZetaWindow
open scoped Real
open private GridStability.Axis.gamma_uniform from Conjectures.TriangleLogSaving.Ze02.Axis.Factors
open private GridStability.xi_order_at_zero from Conjectures.TriangleLogSaving.Ze02.Vertical.Quotient
namespace OneSide

def arch (s : ℂ) := (π : ℂ) * (s-1) * Complex.Gammaℝ (s+2)

lemma arch_analytic : AnalyticOnNhd ℂ arch band := by
  intro s hs
  have h := (abs_lt.mp (show |s.re-1/2| < 1 from hs)).1
  have hg : AnalyticAt ℂ Complex.Gammaℝ (s+2) := by
    have hr : 0 < (s+2).re := by norm_num; linarith
    simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt (s+2)).fun_inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hr))
  unfold arch
  have h := hg.fun_comp (f := fun s : ℂ => s+2) (x := s) (by fun_prop)
  have h1 : AnalyticAt ℂ (fun s => (π:ℂ)*(s-1)) s := by fun_prop
  exact h1.mul h

lemma arch_bound {Q : ℂ → ℂ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 → ‖Q s‖ ≤ Real.exp (B*(1+s.im^2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖arch s * Q s‖ ≤ Real.exp (C*(1+s.im^2)) := by
  obtain ⟨D,hD,hg⟩ := GridStability.Axis.gamma_uniform
  refine ⟨2*π*D+B,by positivity,?_⟩
  intro s hs
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  have hG := hg (s+2) (by norm_num; constructor <;> linarith)
  have h : ‖s-1‖ ≤ 2*(1+s.im^2) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
    have hr : |s.re-1| ≤ 5/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [sq_abs s.im, sq_nonneg (|s.im| - 1/2)]
  have hA : ‖arch s‖ ≤ Real.exp (2*π*D*(1+s.im^2)) := by
    rw [arch,norm_mul,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left h Real.pi_pos.le) hG (norm_nonneg _)
      (by positivity)).trans
    linarith [Real.add_one_le_exp (2*π*D*(1+s.im^2))]
  rw [norm_mul,add_mul (2*π*D),Real.exp_add]
  exact mul_le_mul hA (hb _ hs) (norm_nonneg _) (Real.exp_pos _).le

lemma arch_identity {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hs : 0 < (s+2).re) :
    xi s = arch s * riemannZeta s := by
  have hg : Complex.Gammaℝ s ≠ 0 := by
    have hh := Complex.Gammaℝ_ne_zero_of_re_pos hs
    rw [Complex.Gammaℝ_add_two h0] at hh
    exact fun h => hh (by simp [h])
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub := sub_ne_zero.mpr h1.symm
  rw [xi, arch, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq,
    Complex.Gammaℝ_add_two h0]
  field_simp
  ring

lemma side_eq {F Q : ℂ → ℂ} {f : ℝ → ℝ}
    (he : ∀ s ∈ band, num f F s = Q s * xi s) (s : ℂ) (hs : s.re = 5/4 ∨ s.re = -1/4) :
    arch s * Q s = freq f F s := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hx : xi s ≠ 0 := by
    rcases hs with hh|hh
    · exact xi_ne (by linarith)
    · rw [← xi_sym]
      exact xi_ne (by simp [hh]; norm_num)
  have hr : 0 < (s+2).re := by rcases hs with hh|hh <;> norm_num <;> linarith
  have hm : s ∈ band := by rcases hs with hh|hh <;> norm_num [band,hh]
  have hz : riemannZeta s ≠ 0 := by
    intro h
    exact hx ((arch_identity h0 h1 hr).trans (by simp [h]))
  change _ = num f F s / riemannZeta s
  rw [eq_div_iff hz, he _ hm, arch_identity h0 h1 hr]
  ring

lemma num_bound {F : ℂ → ℂ} {f : ℝ → ℝ} (hf : fast 2 f) (hs : ∀ x, x < 0 → f x = 0)
    (hF : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re-1/2| ≤ 19/20 → ‖F s‖ ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, |s.re-1/2| ≤ 19/20 → ‖num f F s‖ ≤ M := by
  obtain ⟨C,hC,hc⟩ := hF
  let m : ℂ := 19/20
  have hi := (lap_int (z := m) hf (by norm_num [m])).norm
  let E := ∫ x : ℝ, ‖Complex.exp (m*x) * (f x:ℂ)‖
  refine ⟨3*C*(|E|+1),by positivity,fun s h => ?_⟩
  have hl : ‖lap f (1/2-s)‖ ≤ |E|+1 := by
    apply (norm_integral_le_of_norm_le hi (f := fun x : ℝ => Complex.exp ((1/2-s)*x) * (f x:ℂ))
      (ae_of_all _ fun x => ?_)).trans (by change E ≤ _; linarith [le_abs_self E])
    rcases lt_or_ge x 0 with hx|hx
    · simp [hs _ hx]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_le_exp,Complex.mul_re,Complex.mul_re]
    norm_num [m]
    nlinarith [(abs_le.mp h).1]
  have hx : ‖1 - ix s (Real.log 2)‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, ix, Complex.norm_exp]
    have he : (-s * Real.log 2).re ≤ Real.log 2 := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,mul_zero,sub_zero]
      nlinarith [(abs_le.mp h).1, Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    linarith [(Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (show (0:ℝ) < 2 by norm_num))]
  rw [num, mult, norm_mul, norm_mul, mul_comm (3:ℝ) C]
  exact mul_le_mul (mul_le_mul (hc _ h) hx (norm_nonneg _) hC.le) hl (norm_nonneg _) (by positivity)

end OneSide
