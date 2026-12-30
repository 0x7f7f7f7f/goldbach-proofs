import Conjectures.EdgePublic.GeoPotentialRangeGeometry.SpatialLimits

/-!
# Uniform growth of the localized energy

Control both terms by the integral of the cutoff itself. Its exact scaling
gives order R^d, sufficient for the weaker normalization by R^(2d).
-/

noncomputable section
open MeasureTheory

namespace PotentialRange

variable {d : ℕ} {M V R : ℝ} {f v A : Flat d → ℝ}

theorem fr_cut_cont (χ : Window d) (R : ℝ) : Continuous (χ.cut R) :=
  χ.smooth.continuous.comp
    (show Continuous (fun x : Flat d => R⁻¹ • x) by fun_prop)

theorem fr_cut_compact (χ : Window d) (hR : 1 ≤ R) : HasCompactSupport (χ.cut R) := by
  have hR' := zero_lt_one.trans_le hR
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Flat d) (2*R)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  apply χ.outer
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR'), inv_mul_eq_div,
      le_div_iff₀ hR']
  exact hx.le

theorem fr_cut_inner (χ : Window d) (hR : 1 ≤ R) {x : Flat d} (hx : x ∈ frBall d R) :
    χ.cut R x = 1 := by
  have hR' := zero_lt_one.trans_le hR
  apply χ.inner
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR'), inv_mul_eq_div,
      div_le_iff₀ hR', one_mul]
  simpa [frBall] using hx

theorem fr_cut_int (χ : Window d) (hR : 1 ≤ R) : Integrable (χ.cut R) :=
  (fr_cut_cont χ R).integrable_of_hasCompactSupport (fr_cut_compact χ hR)

theorem fr_cut_integral (χ : Window d) (hR : 1 ≤ R) :
    (∫ z, χ.cut R z) = R^d * ∫ z, χ.f z := by
  have hd : Module.finrank ℝ (Flat d) = d := by simp [Flat]
  simpa only [Window.cut, hd, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg volume χ.f (zero_le_one.trans hR)

theorem fr_cut_abs (χ : Window d) (R : ℝ) (hf0 : ∀ z, 0 ≤ f z) (hfM : ∀ z, f z ≤ M)
    (z : Flat d) : |χ.cut R z * f z| ≤ M := by
  have hc : 0 ≤ χ.cut R z := χ.nonneg _
  rw [abs_of_nonneg (mul_nonneg hc (hf0 z))]
  exact (mul_le_of_le_one_left (hf0 z) (χ.bound _)).trans (hfM z)

theorem fr_cut_test (χ : Window d) (hR : 1 ≤ R) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfM : ∀ z, f z ≤ M) : FrTest (fun z => χ.cut R z * f z) :=
  ⟨(fr_cut_cont χ R).measurable.mul hf, (fr_cut_compact χ hR).mul_right,
    M, fr_cut_abs χ R hf0 hfM⟩

theorem fr_cut_sq_int (χ : Window d) (hR : 1 ≤ R) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfM : ∀ z, f z ≤ M) : Integrable (fun z => χ.cut R z ^ 2 * f z) := by
  simp only [sq, mul_assoc]
  refine (fr_cut_int χ hR).mul_bdd ((fr_cut_cont χ R).measurable.mul hf).aestronglyMeasurable
    (c := M) (ae_of_all _ fun z => ?_)
  exact (Real.norm_eq_abs _).trans_le (fr_cut_abs χ R hf0 hfM z)

theorem fr_conv_abs (hvV : ∀ z, |v z| ≤ V) (hi : Integrable A) (z : Flat d) :
    |frConv A v z| ≤ (∫ y, |A y|) * V := by
  rw [← integral_sub_left_eq_self (fun y => |A y|) volume z, ← integral_mul_const,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi.abs.comp_sub_left z).mul_const V) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hvV y) (abs_nonneg _)

theorem fr_conv_measurable (hv : Measurable v) (hc : Continuous A) : Measurable (frConv A v) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  unfold Function.uncurry
  exact Measurable.stronglyMeasurable (by fun_prop)

theorem fr_cut_sq_conv_int (χ : Window d) (hR : 1 ≤ R)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfM : ∀ z, f z ≤ M)
    (hv : Measurable v) (hvV : ∀ z, |v z| ≤ V) (hc : Continuous A) (hi : Integrable A) :
    Integrable (fun z => χ.cut R z ^ 2 * f z * frConv A v z) := by
  refine (fr_cut_sq_int χ hR hf hf0 hfM).mul_bdd (fr_conv_measurable hv hc).aestronglyMeasurable
    (c := (∫ y, |A y|) * V) (ae_of_all _ fun z => ?_)
  exact (Real.norm_eq_abs _).trans_le (fr_conv_abs hvV hi z)

theorem fr_cut_sq_lower (χ : Window d) (hR : 1 ≤ R)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfM : ∀ z, f z ≤ M) :
    (∫ z in frBall d R, f z) ≤ ∫ z, χ.cut R z ^ 2 * f z := by
  calc
    _ = ∫ z in frBall d R, χ.cut R z ^ 2 * f z := by
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet ?_
      intro z hz
      simp only [fr_cut_inner χ hR hz, one_pow, one_mul]
    _ ≤ _ := setIntegral_le_integral (fr_cut_sq_int χ hR hf hf0 hfM)
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hf0 z))

theorem fr_cut_sq_upper (χ : Window d) (hR : 1 ≤ R)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfM : ∀ z, f z ≤ M) :
    (∫ z, χ.cut R z ^ 2 * f z) ≤ (∫ z, χ.cut R z) * M := by
  rw [← integral_mul_const]
  refine integral_mono (fr_cut_sq_int χ hR hf hf0 hfM) ((fr_cut_int χ hR).mul_const M) ?_
  intro z
  dsimp only
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (fr_cut_abs χ R hf0 hfM z)) (χ.nonneg _)

theorem fr_form_upper (χ : Window d) (hR : 1 ≤ R)
    (hf0 : ∀ z, 0 ≤ f z) (hfM : ∀ z, f z ≤ M) (hi : Integrable A) :
    frForm A (fun z => χ.cut R z * f z) ≤
      (∫ z, χ.cut R z) * M * ((∫ z, |A z|) * M) := by
  let D := (∫ z, |A z|) * M
  rw [← integral_mul_const, ← integral_mul_const]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((fr_cut_int χ hR).mul_const M).mul_const D) ?_
  filter_upwards with z
  have hnonneg : 0 ≤ χ.cut R z := χ.nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hnonneg (hf0 z))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfM z) hnonneg)
    (fr_conv_abs (fr_cut_abs χ R hf0 hfM) hi z) (abs_nonneg _)
    (mul_nonneg hnonneg ((hf0 z).trans (hfM z)))

/-- The growth constant depends on the frequency index, but is uniform
in the measurable function and all expanding spatial windows. -/
theorem fr_energy_bounds {s a M : ℝ} (hd : 2 ≤ d) (χ : Window d) (hdec : Decay s χ)
    (hlo : Localization s χ) (ha : 0 < a) (hM : 0 < M) (j : ℕ) :
    ∃ G : ℝ, ∀ (f : Flat d → ℝ), Measurable f → (∀ z, 0 ≤ f z) → (∀ z, f z ≤ M) →
      ∀ R : ℝ, 1 ≤ R → a * (∫ z in frBall d R, f z) ≤ frEnergy χ s a f j R ∧
        frEnergy χ s a f j R ≤ G * R^(2*d) := by
  let B := ∫ z, χ.f z
  let D := ∫ z, |χ.A s j z|
  let G := 1/2 * (B*M*(D*M)) + a*(B*M)
  have hB : 0 ≤ B := integral_nonneg χ.nonneg
  have hD : 0 ≤ D := integral_nonneg fun z => abs_nonneg _
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨G, ?_⟩
  intro f hf hf0 hfM R hR
  constructor
  · have hform := hlo.1 j _ (fr_cut_test χ hR hf hf0 hfM)
    exact (mul_le_mul_of_nonneg_left (fr_cut_sq_lower χ hR hf hf0 hfM) ha.le).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) hform))
  calc
    _ ≤ 1/2 * ((∫ z, χ.cut R z) * M * (D*M)) + a*((∫ z, χ.cut R z) * M) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (fr_form_upper χ hR hf0 hfM (hdec.intA j))
        (by norm_num)) (mul_le_mul_of_nonneg_left (fr_cut_sq_upper χ hR hf hf0 hfM) ha.le)
    _ = G * R^d := by
      rw [fr_cut_integral χ hR]
      unfold G B
      ring
    _ ≤ G * R^(2*d) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (show d < 2*d by omega).le) hG

end PotentialRange
end
