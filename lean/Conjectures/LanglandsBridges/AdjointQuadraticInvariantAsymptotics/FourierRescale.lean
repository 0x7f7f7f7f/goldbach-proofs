import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierWeight

noncomputable section
open scoped Classical
open Filter Topology ACG EIC MeasureTheory
namespace AQ.Walk

def baseFn (n : ℕ) : Ang → ℝ :=
  box.indicator (fun t => (Matrix.trace (twist t ^ n)).re * delta t)

def scaled (n : ℕ) (x : Ang) := ((n : ℝ) ^ 120 / R ^ n) * baseFn n (scale n • x)

theorem scaled_meas (n : ℕ) : Measurable (scaled n) := by
  have htrace : Continuous (fun t => (Matrix.trace (twist t ^ n)).re * delta t) :=
    (Complex.continuous_re.comp (continuous_twist.pow n).matrix_trace).mul continuous_delta
  have hbase : Measurable (baseFn n) := htrace.measurable.indicator measurableSet_Icc
  have hsmul : Measurable (fun x : Ang => scale n • x) := by fun_prop
  exact (measurable_const (a := ((n : ℝ) ^ 120 / R ^ n))).mul (hbase.comp hsmul)

theorem scaled_inside (n : ℕ) (x : Ang) (hx : scale n • x ∈ box) :
    scaled n x = (Matrix.trace (tilted (scale n • x) ^ n)).re *
      ((n : ℝ) ^ 120 * delta (scale n • x)) := by
  rw [scaled, baseFn, Set.indicator_of_mem hx, tilted_trace]
  ring

theorem scaled_outside (n : ℕ) (x : Ang) (hx : scale n • x ∉ box) : scaled n x = 0 := by
  rw [scaled, baseFn, Set.indicator_of_notMem hx, mul_zero]

theorem into_box (x : Ang) : ∀ᶠ n : ℕ in atTop, scale n • x ∈ box := by
  have h : Tendsto (fun n => scale n • x) atTop (𝓝 (0 : Ang)) := by
    simpa only [zero_smul] using scale_zero.smul_const x
  have he := h.norm
  rw [norm_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds Real.pi_pos)] with n hn
  have ha (i : I) : |(scale n • x) i| ≤ Real.pi := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans hn.le
  exact ⟨fun i => (abs_le.mp (ha i)).1, fun i => (abs_le.mp (ha i)).2⟩

theorem scaled_limit (x : Ang) : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => scaled n x) atTop (𝓝 (c * weightPoly x)) := by
  obtain ⟨c, hc, ht⟩ := scaled_trace_limit x
  refine ⟨c, hc, (ht.mul (density_limit x)).congr' ?_⟩
  filter_upwards [into_box x] with n hn
  exact (scaled_inside n x hn).symm

theorem ang_dim : Module.finrank ℝ Ang = 8 := by
  unfold Ang
  rw [Module.finrank_pi]
  exact Fintype.card_fin _

theorem scaled_integral (n : ℕ) :
    (∫ x, scaled n x) = (n : ℝ)^124 * W (fun t => Matrix.trace (twist t ^ n)) / R ^ n := by
  have hpow : Real.sqrt n ^ 8 = (n : ℝ) ^ 4 := by
    rw [show 8 = 2*4 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold scaled scale
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (baseFn n)
    (Real.sqrt_nonneg _), ang_dim, hpow, smul_eq_mul, baseFn, integral_indicator (show MeasurableSet box from measurableSet_Icc), W]
  ring

def majorant (κ : ℝ) (x : Ang) :=
  ((Fintype.card Node : ℝ) * weightCoeff) * (‖x‖ ^ 240 * Real.exp (-κ * ‖x‖ ^ 2))

theorem majorant_int {κ : ℝ} (hκ : 0 < κ) : Integrable (majorant κ) := by
  apply Integrable.const_mul
  apply (integrable_fun_norm_addHaar (volume : Measure Ang)
    (f := fun y => y ^ 240 * Real.exp (-κ * y ^ 2))).mpr
  have hs := integrableOn_rpow_mul_exp_neg_mul_sq hκ
    (show (-1 : ℝ) < ((247 : ℕ) : ℝ) by norm_num)
  simp only [Real.rpow_natCast] at hs
  simp only [ang_dim, smul_eq_mul, ← mul_assoc, ← pow_add]
  exact hs

theorem bound : ∃ b : Ang → ℝ, Integrable b ∧ ∀ᶠ n : ℕ in atTop, ∀ x, ‖scaled n x‖ ≤ b x := by
  obtain ⟨κ, hκ, h⟩ := gaussian
  refine ⟨majorant κ, majorant_int hκ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n hn hp x
  by_cases hx : scale n • x ∈ box
  · rw [scaled_inside n x hx, norm_mul, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (delta_nn _))]
    refine (mul_le_mul (hn x hx) ((density_le x hp).trans (poly_le x))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (delta_nn _)) (by positivity)).trans_eq ?_
    unfold majorant
    ring
  · rw [scaled_outside n x hx, norm_zero]
    have hnn := coeff_nn
    unfold majorant
    positivity

end AQ.Walk
