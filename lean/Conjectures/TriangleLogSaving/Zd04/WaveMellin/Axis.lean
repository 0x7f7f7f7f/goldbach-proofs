import Conjectures.TriangleLogSaving.Zd04.Basic

noncomputable section
open MeasureTheory Complex HurwitzZeta ZetaWindow
namespace HalfLog.WaveMellin

def phase (s z : ℂ) : ℂ := Complex.exp (Complex.log (-(I * z)) * (-(s / 2)))

def scaled (s z : ℂ) (x : ℝ) := Complex.exp (s * x) * wave z x

lemma rotate_mem {z : ℂ} (hz : 0 < z.im) : -(I * z) ∈ slitPlane := by
  exact mem_slitPlane_iff.mpr (Or.inl (by simpa [mul_re] using hz))

lemma phase_diff {z : ℂ} (hz : 0 < z.im) (s : ℂ) :
    DifferentiableAt ℂ (phase s) z := by
  have hl : DifferentiableAt ℂ (fun w => Complex.log (-(I * w))) z :=
    (differentiableAt_id.const_mul I).neg.clog (rotate_mem hz)
  exact (hl.mul_const (-(s / 2))).cexp

private lemma axis_cos (y : ℝ) :
    (cosKernel 0 y : ℂ) = jacobiTheta (I * y) := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  simpa only [AddCircle.coe_zero, ofReal_zero] using cosKernel_def 0 y

private lemma axis_change (y x : ℝ) (s : ℂ) :
    Real.exp x • ((Real.exp x : ℂ) ^ (s - 1) •
      ((cosKernel 0 (y * Real.exp x ^ (2 : ℝ)) : ℂ) - 1)) = scaled s (I * y) x := by
  rw [Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'), ← Complex.ofReal_log (Real.exp_pos x).le,
    Real.log_exp, ← Real.exp_mul, mul_comm x (2 : ℝ), axis_cos, scaled, wave]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add, show (x : ℂ) + x * (s - 1) = s * x by ring,
    mul_assoc I]

/- The factor two in the theta series cancels the Jacobian of the square. -/
theorem axis_integral {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, scaled s (I * y) x) = completedRiemannZeta s * phase s (I * y) := by
  let K : ℝ → ℂ := fun t => (cosKernel 0 t : ℂ) - 1
  have hcos := (hurwitzEvenFEPair 0).symm.hasMellin
    (show 1 / 2 < (s / 2).re by rw [div_ofNat_re]; linarith)
  have hm : mellin K (s / 2) = (hurwitzEvenFEPair 0).symm.Λ (s / 2) := hcos.2
  have hchange : (∫ x : ℝ, scaled s (I * y) x) =
      mellin (fun t : ℝ => K (y * t ^ (2 : ℝ))) s := by
    rw [mellin, ← integral_comp_exp]
    exact integral_congr_ae (ae_of_all _ fun x => (axis_change y x s).symm)
  have hrot : -(I * (I * y)) = (y : ℂ) := by rw [← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
  rw [hchange, mellin_comp_rpow (fun t => K (y * t)) s 2, ofReal_ofNat, mellin_comp_mul_left K _ hy,
    hm, ← completedCosZeta_zero, completedCosZeta, phase, hrot,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), abs_of_pos two_pos,
    Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end HalfLog.WaveMellin
