import Conjectures.TriangleLogSaving.Zl04.Uniform

/- Use xiao-qiu-qiu's Za01 formula for the transform of phi. Fourier
inversion is applied to the difference, whose transform vanishes. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology FourierTransform Convolution
namespace PhiCone

private lemma int_of_decay {f : ℝ → ℝ} (hf : Continuous f) {a C : ℝ} (ha : 0 < a)
    (hb : ∀ x, |f x| ≤ C * Real.exp (-a * |x|)) : Integrable f := by
  have hi : Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    apply IntegrableOn.union
    · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun x hx => ?_) measurableSet_Iic
      simp [abs_of_nonpos (Set.mem_Iic.mp hx)]
    · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
        (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  exact (hi.const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private lemma fourier_trans (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (fun x => (f x : ℂ)) t = trans f (Complex.I * ((-2 * π * t : ℝ) : ℂ) + 1/2) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ZetaWindow.trans]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul, add_sub_cancel_right]
  push_cast
  ring_nf

private lemma fourier_inj {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (if' : Integrable f) (ig : Integrable g) (he : ∀ t : ℝ, 𝓕 f t = 𝓕 g t) :
    f = g := by
  have hz : 𝓕 (f - g) = 0 := by
    funext t
    let u := fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I)
    have hu : AEStronglyMeasurable u volume :=
      (by unfold u; fun_prop : Continuous u).aestronglyMeasurable
    have hb : ∀ᵐ x ∂(volume : Measure ℝ), ‖u x‖ ≤ 1 :=
      Eventually.of_forall fun x => by simp [u, Complex.norm_exp]
    have ht := he t
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul] at ht
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub, Pi.zero_apply] at ht ⊢
    rw [integral_sub (if'.bdd_mul hu hb) (ig.bdd_mul hu hb)]
    exact sub_eq_zero.mpr ht
  have hi : Integrable (𝓕 (f-g)) := by rw [hz]; exact integrable_zero _ _ _
  have h := (hf.sub hg).fourierInv_fourier_eq (if'.sub ig) hi
  rw [hz] at h
  have hzero : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by
    funext t
    rw [Real.fourierInv_eq_fourier_neg]
    simp [Real.fourier_eq]
  rw [hzero] at h
  exact sub_eq_zero.mp h.symm

theorem uniqueConv (g r : ℝ → ℝ) (hg : Continuous g) (hr : Continuous r)
    (bg : ∃ C : ℝ, 0 < C ∧ ∀ x, |g x| ≤ C * Real.exp (-|x|))
    (br : ∃ C : ℝ, 0 < C ∧ ∀ x, |r x| ≤ C * Real.exp (-(2/3)*|x|))
    (he : ∀ t : ℝ, trans g (Complex.I*t + 1/2) =
      xi (Complex.I*t + 1/2) * trans r (Complex.I*t + 1/2)) :
    ∀ x : ℝ, g x = ∫ y : ℝ, r y * phi (x-y) := by
  obtain ⟨C, _, bc⟩ := bg
  obtain ⟨D, _, bd⟩ := br
  obtain ⟨P, hp, bp⟩ := uniform
  have hphi (x : ℝ) : |phi x| ≤ P * Real.exp (-|x|) := by simpa using bp 0 x
  let g' := fun x => (g x : ℂ)
  let r' := fun x => (r x : ℂ)
  let p' := fun x => (phi x : ℂ)
  have ig : Integrable g' := (int_of_decay hg (C := C) (by norm_num : (0:ℝ) < 1)
    (fun x => by simpa using bc x)).ofReal
  have ir : Integrable r' := (int_of_decay hr (by norm_num : (0:ℝ) < 2/3) bd).ofReal
  have ip : Integrable p' := (int_of_decay phi_cont (C := P) (by norm_num : (0:ℝ) < 1)
    (fun x => by simpa using hphi x)).ofReal
  have hb : BddAbove (Set.range fun x => ‖p' x‖) := by
    refine ⟨P, ?_⟩
    rintro _ ⟨x, rfl⟩
    change ‖(phi x : ℂ)‖ ≤ P
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hphi x).trans (mul_le_of_le_one_right hp.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hc := hb.continuous_convolution_right_of_integrable L ir
    (Complex.continuous_ofReal.comp phi_cont)
  have eq : g' = r' ⋆[L, volume] p' := by
    refine fourier_inj (Complex.continuous_ofReal.comp hg) hc ig
      (ir.integrable_convolution L ip) ?_
    intro t
    rw [Real.fourier_mul_convolution_eq ir ip]
    unfold g' r' p'
    rw [fourier_trans, fourier_trans, fourier_trans, phi_transform, he, mul_comm]
  intro x
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [g', convolution, L, ContinuousLinearMap.mul_apply', r', p', Complex.ofReal_mul]
    using congrFun eq x

end PhiCone
