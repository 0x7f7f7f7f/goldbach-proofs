import Conjectures.TriangleLogSaving.Ze02.Wrap.Spectral

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal
namespace GridStability
namespace Wrap

/- Compare a period with its finite Fourier average, in integral norm. -/
private def defect (D : ℝ → ℂ) (n : ℕ) (x y : ℝ) : ℝ :=
  kernel n y * ‖wrap D x - wrap D (x+y)‖

private lemma defect_nonneg (D : ℝ → ℂ) (n : ℕ) (x y : ℝ) :
    0 ≤ defect D n x y :=
  mul_nonneg (kernel_nonneg n y) (norm_nonneg _)

private lemma defect_meas {D : ℝ → ℂ}
    (hd : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ D x) (n : ℕ) :
    StronglyMeasurable (Function.uncurry (defect D n)) := by
  have hm : Measurable D := measurable_of_continuousOn_compl_singleton 0
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have hp : Measurable (wrap D) :=
    Measurable.tsum (fun k : ℤ => hm.comp (measurable_id.add (measurable_const (a := (2:ℝ)*k))))
  exact (((kernel_cont n).measurable.comp measurable_snd).mul
    ((hp.comp measurable_fst).sub (hp.comp (measurable_fst.add measurable_snd))).norm).stronglyMeasurable

private lemma defect_estimate {D : ℝ → ℂ} {A : ℝ} (ha : 0 < A) (hi : Integrable D)
    (ht : ∀ y : ℝ, (∫ x, ‖D x - D (x+y)‖) ≤ A * |y|^((1:ℝ)/4))
    (n : ℕ) {η : ℝ} (hη : 0 < η) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    (∫ x in Icc (-1:ℝ) 1, defect D n x y) ≤
      kernel n y * (A * η^((1:ℝ)/4)) + (η⁻¹)^2 * A := by
  unfold defect
  rw [integral_const_mul]
  have hk := kernel_nonneg n y
  refine (mul_le_mul_of_nonneg_left ((period_diff hi y).trans (ht y)) hk).trans ?_
  rcases le_total |y| η with h | h
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg y) h (by norm_num)) ha.le) hk) (by positivity)
  · have hy' : |y| ≤ 1 := abs_le.mpr hy
    have hr : A * |y|^((1:ℝ)/4) ≤ A :=
      mul_le_of_le_one_right ha.le (Real.rpow_le_one (abs_nonneg y) hy' (by norm_num))
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul (kernel_far n hη hy' h) hr (by positivity) (by positivity))

private lemma defect_int {D : ℝ → ℂ} {A : ℝ} (ha : 0 < A) (hi : Integrable D)
    (hd : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ D x)
    (ht : ∀ y : ℝ, (∫ x, ‖D x - D (x+y)‖) ≤ A * |y|^((1:ℝ)/4))
    (n : ℕ) :
    Integrable (Function.uncurry (defect D n))
      ((volume.restrict (Icc (-1:ℝ) 1)).prod (volume.restrict (Icc (-1:ℝ) 1))) := by
  have hm := defect_meas hd n
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun y => ?_
    have hy : IntegrableOn (fun x => wrap D (x+y)) (Icc (-1:ℝ) 1) := by
      simpa only [add_comm y] using period_shift hi y
    exact ((period_int hi).sub hy).integrable.norm.const_mul (kernel n y)
  · have hj := ((kernel_int n).integrable.mul_const (A * (1:ℝ)^((1:ℝ)/4))).add
      (integrable_const ((1:ℝ)⁻¹^2*A))
    refine hj.mono' hm.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (defect_nonneg _ _ _ _),
      Pi.add_apply, abs_of_nonneg (integral_nonneg fun x => defect_nonneg D n x y)]
    exact defect_estimate ha hi ht n zero_lt_one hy

private lemma compare {D : ℝ → ℂ} (hi : Integrable D) (n : ℕ) (x : ℝ) :
    2*(n:ℝ) * ‖wrap D x‖ ≤
      ‖∫ y in Icc (-1:ℝ) 1, (kernel n y : ℂ) * wrap D (x+y)‖ +
      ∫ y in Icc (-1:ℝ) 1, defect D n x y := by
  let f (y : ℝ) := (kernel n y : ℂ) * wrap D x
  let g (y : ℝ) := (kernel n y : ℂ) * wrap D (x+y)
  have hc : Continuous (fun y => (kernel n y : ℂ)) :=
    Complex.continuous_ofReal.comp (kernel_cont n)
  have hf : IntegrableOn f (Icc (-1:ℝ) 1) :=
    (hc.mul continuous_const).integrableOn_Icc
  have hg : IntegrableOn g (Icc (-1:ℝ) 1) :=
    IntegrableOn.continuousOn_mul hc.continuousOn (period_shift hi x) isCompact_Icc
  have hn : ‖∫ y in Icc (-1:ℝ) 1, f y‖ = 2*n * ‖wrap D x‖ := by
    unfold f
    rw [integral_mul_const, integral_complex_ofReal, kernel_mass, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let a := ∫ y in Icc (-1:ℝ) 1, f y
  let b := ∫ y in Icc (-1:ℝ) 1, g y
  have hb : ‖a - b‖ ≤ ∫ y in Icc (-1:ℝ) 1, defect D n x y := by
    unfold a b
    rw [← integral_sub hf hg]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [f, g, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (kernel_nonneg n y), defect]
  rw [← hn]
  have hab := norm_add_le b (a-b)
  rw [show b + (a-b) = a by abel] at hab
  exact hab.trans (add_le_add le_rfl hb)

lemma average_estimate {D : ℝ → ℂ} {A C δ η : ℝ} (ha : 0 < A) (hc : 0 < C)
    (hδ : 0 < δ) (hη : 0 < η) (hi : Integrable D)
    (hd : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ D x)
    (ht : ∀ y : ℝ, (∫ x, ‖D x - D (x+y)‖) ≤ A * |y|^((1:ℝ)/4))
    (hzero : ∀ u : ℝ, u ≤ 0 → spectrum D u = 0)
    (hgrid : ∀ n : ℕ, 1 ≤ n → ‖spectrum D n‖ ≤ C * (n:ℝ) * δ)
    (n : ℕ) :
    2*n * (∫ x in Icc (0:ℝ) 1, ‖wrap D x‖) ≤
      2 * (C * (n:ℝ)^3 * δ) + (2*n * (A * η^((1:ℝ)/4)) + 2*((η⁻¹)^2*A)) := by
  have hj := defect_int ha hi hd ht n
  have h₁ : (∫ x in Icc (0:ℝ) 1, ‖wrap D x‖) ≤
      ∫ x in Icc (-1:ℝ) 1, ‖wrap D x‖ :=
    integral_mono_measure (Measure.restrict_mono (Icc_subset_Icc (by norm_num) le_rfl) le_rfl)
      (ae_of_all _ fun _ => norm_nonneg _) (period_int hi).integrable.norm
  have h₂ : (∫ x in Icc (-1:ℝ) 1, ∫ y in Icc (-1:ℝ) 1, defect D n x y) ≤
      2*n * (A * η^((1:ℝ)/4)) + 2*((η⁻¹)^2*A) := by
    rw [integral_integral_swap hj]
    have hm := (kernel_int n).integrable.mul_const (A * η^((1:ℝ)/4))
    have hconst : IntegrableOn (fun _ => (η⁻¹)^2*A) (Icc (-1:ℝ) 1) := integrable_const _
    refine (setIntegral_mono_on hj.integral_prod_right (hm.add hconst) measurableSet_Icc
      (fun y hy => defect_estimate ha hi ht n hη hy)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add hm hconst, integral_mul_const, kernel_mass, setIntegral_const,
      Real.volume_real_Icc, smul_eq_mul]
    norm_num
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(n:ℝ))).trans ?_
  rw [← integral_const_mul]
  have hk : IntegrableOn (fun _ => C * (n:ℝ)^3 * δ) (Icc (-1:ℝ) 1) := integrable_const _
  refine (integral_mono ((period_int hi).integrable.norm.const_mul (2*(n:ℝ)))
    (hk.integrable.add hj.integral_prod_left) (fun x => (compare hi n x).trans
      (add_le_add (smooth_bound hi hc hδ hzero hgrid n x) le_rfl))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hk hj.integral_prod_left, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  norm_num
  simpa only [inv_pow] using h₂

end Wrap
end GridStability
