import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open scoped ComplexConjugate

namespace GridStability.Strip

/-- The squared norm difference for the numerator and denominator of a
disk automorphism factors into two radial terms. -/
private lemma disk_identity (R : ℝ) (a w : ℂ) :
    ‖((R^2 : ℝ) : ℂ) - conj a * w‖^2 - R^2 * ‖w - a‖^2 =
      (R^2 - ‖w‖^2) * (R^2 - ‖a‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma boundary_norm {R : ℝ} (hR : 0 < R) (a w : ℂ) (hw : ‖w‖ = R) :
    ‖((R^2 : ℝ) : ℂ) - conj a * w‖ = R * ‖w - a‖ := by
  have he := disk_identity R a w
  rw [hw, sub_self, zero_mul, sub_eq_zero, ← mul_pow] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he

/-- Uniform gain at the reference point for every zero in the smaller disk. -/
private lemma interior_gain {a p : ℂ} (ha : ‖a‖ ≤ 17/20) (hp : ‖p‖ ≤ 3/4) :
    101/100 * (19/20) * ‖p - a‖ ≤ ‖((((19/20)^2 : ℝ)) : ℂ) - conj a * p‖ := by
  have hd : ‖p - a‖ ≤ 8/5 := by linarith [norm_sub_le p a]
  have hp' : (17:ℝ)/50 ≤ (19/20)^2 - ‖p‖^2 := by
    linarith [(sq_le_sq₀ (norm_nonneg p) (by norm_num)).mpr hp]
  have ha' : (9:ℝ)/50 ≤ (19/20)^2 - ‖a‖^2 := by
    linarith [(sq_le_sq₀ (norm_nonneg a) (by norm_num)).mpr ha]
  have hlo := mul_le_mul hp' ha' (by norm_num) (by linarith)
  have hhi := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hd
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow]
  linarith only [disk_identity (19/20) a p, hlo, hhi]

/-- Remove one zero by division by a disk automorphism. The resulting
function is entire and has the same boundary norms. -/
theorem erase_zero {g : ℂ → ℂ} {a p : ℂ} (hg : Differentiable ℂ g)
    (ha : ‖a‖ ≤ 17/20) (hp : ‖p‖ ≤ 3/4) (hga : g a = 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ 101/100 * ‖g p‖ ≤ ‖k p‖ ∧
      ∀ w : ℂ, ‖w‖ = 19/20 → ‖k w‖ = ‖g w‖ := by
  let R : ℝ := 19/20
  have hR : 0 < R := by unfold R; norm_num
  have hd : Differentiable ℂ (dslope g a) :=
    fun w => ((hg.analyticAt w).dslope a).differentiableAt
  let k := fun w => (((R^2 : ℝ) : ℂ) - conj a * w) * dslope g a w / (R : ℂ)
  have hk (w : ℂ) :
      ‖k w‖ = ‖((R^2 : ℝ) : ℂ) - conj a * w‖ * ‖dslope g a w‖ / R := by
    unfold k
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hR.le]
  have he (w : ℂ) : ‖g w‖ = ‖w - a‖ * ‖dslope g a w‖ := by
    simpa [norm_smul, hga] using (congrArg norm (sub_smul_dslope g a w)).symm
  refine ⟨k, ?_, ?_, ?_⟩
  · unfold k
    fun_prop
  · rw [hk, he, le_div_iff₀ hR]
    calc
      _ = (101/100 * R * ‖p - a‖) * ‖dslope g a p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (interior_gain ha hp) (norm_nonneg _)
  · intro w hw
    rw [hk, he, boundary_norm hR a w hw, mul_assoc, mul_div_cancel_left₀ _ hR.ne']

end GridStability.Strip
