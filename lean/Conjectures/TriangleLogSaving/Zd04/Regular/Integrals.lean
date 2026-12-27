import Conjectures.TriangleLogSaving.Zd04.Regular.Density

noncomputable section
open Real Set Filter MeasureTheory ZetaWindow
open scoped Topology
namespace HalfLog.Regular

def integralTerm (g : ℂ → ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  ∫ t : ℝ in Ioo (-1) 1, density g l x t

def moment (g : ℂ → ℂ) (l : ℕ) (x : ℝ) : ℝ :=
  exp (x/2) * (integralTerm g l x).re

def rate (l : ℕ) : ℝ := 1/2 + 2 * (l : ℝ)

lemma packet_eq (g : ℂ → ℂ) : packet g = moment g 0 := by
  funext x
  simp only [packet, moment, integralTerm, density, pow_zero, one_mul, iteratedDeriv_zero,
    kernel, scale, wave]

variable {g : ℂ → ℂ}

lemma integralTerm_deriv (hg : flat g) (l : ℕ) (x : ℝ) :
    HasDerivAt (integralTerm g l)
      (2*(l:ℂ) * integralTerm g l x + 2 * integralTerm g (l+1) x) x := by
  have h0 := density_integrable hg l x
  have h1 := density_integrable hg (l+1) x
  have ha := Integrable.const_mul h0 (2*(l:ℂ))
  have hb := Integrable.const_mul h1 (2:ℂ)
  have hc : IntegrableOn (slope g l x) (Ioo (-1) 1) := ha.add hb
  obtain ⟨C, hC⟩ := slope_bound hg l (x-1)
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioo (-1) 1) := integrableOn_const measure_Ioo_lt_top.ne
  have hs : Ioi (x-1) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hsum : (∫ t : ℝ in Ioo (-1) 1, slope g l x t) =
      2*(l:ℂ) * integralTerm g l x + 2 * integralTerm g (l+1) x := by
    unfold slope integralTerm
    rw [integral_add ha hb, integral_const_mul, integral_const_mul]
  rw [← hsum]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := density g l) (F' := slope g l)
    hs (Eventually.of_forall fun y => (density_cont hg l y).aestronglyMeasurable measurableSet_Ioo)
    h0 (Integrable.aestronglyMeasurable hc) ?_ hi ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun y _ => density_deriv g l y ht

lemma moment_deriv (hg : flat g) (l : ℕ) (x : ℝ) :
    HasDerivAt (moment g l) (rate l * moment g l x + 2 * moment g (l+1) x) x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (integralTerm_deriv hg l x)
  convert! ((hasDerivAt_id' x).div_const 2).exp.fun_mul hr using 1
  simp [Complex.mul_re, Complex.mul_im, rate, moment]
  ring

lemma deriv_moment (hg : flat g) (l : ℕ) :
    deriv (moment g l) = fun x => rate l * moment g l x + 2 * moment g (l+1) x :=
  funext fun x => (moment_deriv hg l x).deriv

lemma moment_smooth (hg : flat g) (k l : ℕ) : ContDiff ℝ k (moment g l) := by
  induction k generalizing l with
  | zero =>
    simpa using (show Continuous (moment g l) from
      continuous_iff_continuousAt.mpr fun x => (moment_deriv hg l x).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, deriv_moment hg]
    refine ⟨fun x => (moment_deriv hg l x).differentiableAt, by simp, ?_⟩
    exact (contDiff_const.mul (ih l)).add (contDiff_const.mul (ih (l+1)))

lemma moment_bound (hg : flat g) (n l : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |moment g l x| ≤ C * exp ((1/2-2*(n:ℝ))*x) := by
  obtain ⟨C, hC, hb⟩ := density_bound hg n l hn
  refine ⟨2*C, by positivity, fun x => ?_⟩
  have hi : ‖integralTerm g l x‖ ≤ C * exp (-(n:ℝ) * (2*x)) * 2 := by
    have h := norm_setIntegral_le_of_norm_le_const
      (μ := volume) (f := density g l x) measure_Ioo_lt_top (hb x)
    rw [Real.volume_real_Ioo, show max ((1:ℝ) - (-1)) 0 = 2 by norm_num] at h
    exact h
  rw [moment, abs_mul, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hi)
    (exp_pos (x/2)).le).trans_eq ?_
  rw [show (1/2 - 2*(n:ℝ))*x = x/2 + -(n:ℝ)*(2*x) by ring, exp_add]
  ring

end HalfLog.Regular
