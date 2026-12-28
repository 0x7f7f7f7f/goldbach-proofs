import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Zagier
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Shimura1975ThetaIntegralReflection, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
open MeasureTheory Set Filter Topology
namespace ThetaReflection

def tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
def delta (z : ℂ) := ∑' n : ℕ, (tau (n+1) : ℂ) *
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
def summand (z : ℂ) (u : ℝ) (w : ℤ × ℤ) :=
  if w = (0,0) then (0 : ℝ) else
    Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))
def theta (z : ℂ) (u : ℝ) := ∑' w, summand z u w
def J (z s : ℂ) (u : ℝ) := (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s))
def E (z s : ℂ) := (1 + s * (s-1) * (∫ u : ℝ in Ioi 1, J z s u)) / 2
def dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}
def kernel (s z : ℂ) := ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s
def R (s : ℂ) := (2 : ℂ)^13 * (∫ z in dom, kernel s z)
def growth (c : ℝ) (s : ℂ) := Real.exp (c * (1 + ‖s‖)^2)

lemma dom_meas : MeasurableSet dom := by
  unfold dom
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) Complex.measurable_im).inter
    ((measurableSet_le Complex.measurable_re.abs (measurable_const (a := (1/2 : ℝ)))).inter
      (measurableSet_le (measurable_const (a := (1 : ℝ))) measurable_id.norm))

lemma height {z : ℂ} (hz : z ∈ dom) : 1 / 2 ≤ z.im := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hz.1] at h
  linarith [hz.2.1, hz.2.2]

lemma integrate_entire {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℂ → α → ℂ) (g : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : Integrable g μ) (hm : ∀ s, Measurable (F s))
    (hd : ∀ᵐ a ∂μ, Differentiable ℂ (fun s => F s a))
    (hb : ∀ᵐ a ∂μ, ∀ s, ‖F s a‖ ≤ growth c s * g a) :
    (∀ s, Integrable (F s) μ) ∧ Differentiable ℂ (fun s => ∫ a, F s a ∂μ) ∧
      ∀ s, ‖∫ a, F s a ∂μ‖ ≤ growth c s * ∫ a, g a ∂μ := by
  have hi (s : ℂ) : Integrable (F s) μ :=
    (hg.const_mul (growth c s)).mono' (hm s).aestronglyMeasurable (hb.mono fun _ ha => ha s)
  refine ⟨hi, ?_, fun s => ?_⟩
  · intro s
    let D (z : ℂ) (a : α) := deriv (fun w => F w a) z
    have md : AEStronglyMeasurable (D s) μ := by
      refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
        (f := fun t a => t⁻¹ • (F (s+t) a - F s a)) ?_ ?_
      · intro t
        exact ((measurable_const (a := t⁻¹)).smul ((hm (s+t)).sub (hm s))).aestronglyMeasurable
      · exact hd.mono fun a ha => (ha s).hasDerivAt.tendsto_slope_zero
    let B := Real.exp (c * (1 + (‖s‖ + 2))^2)
    have hD : ∀ᵐ a ∂μ, ∀ z ∈ Metric.ball s 1, ‖D z a‖ ≤ B * g a := by
      filter_upwards [hb, hd] with a ha da
      intro z hz
      have ga : 0 ≤ g a := nonneg_of_mul_nonneg_right
        ((norm_nonneg _).trans (ha s)) (Real.exp_pos _)
      have hball : ∀ w ∈ Metric.sphere z 1, ‖F w a‖ ≤ B * g a := by
        intro w hw
        have nw : ‖w‖ ≤ ‖s‖ + 2 := by
          linarith [norm_sub_norm_le w s, dist_eq_norm w s, dist_triangle w z s, Metric.mem_ball.mp hz,
            Metric.mem_sphere.mp hw]
        apply (ha w).trans
        unfold growth B
        gcongr
      simpa only [D, div_one] using
        (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (f := fun w => F w a)
          one_pos da.diffContOnCl hball)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
      (hi s) md hD (hg.const_mul B)
      (hd.mono fun a ha z _ => (ha z).hasDerivAt)).2.differentiableAt
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hg.const_mul _) (hb.mono fun _ ha => ha s)

lemma delta_meas : Measurable delta := by
  unfold delta
  apply Measurable.tsum
  intro n
  fun_prop

lemma theta_meas : Measurable (fun p : ℂ × ℝ => theta p.1 p.2) := by
  unfold theta
  apply Measurable.tsum
  intro w
  unfold summand
  by_cases h : w = (0,0)
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    fun_prop

lemma joint (s : ℂ) : Measurable (fun p : ℂ × ℝ => J p.1 s p.2) := by
  unfold J
  apply (Complex.measurable_ofReal.comp theta_meas).mul
  fun_prop

lemma kernel_meas (s : ℂ) : Measurable (kernel s) := by
  have h : Measurable (fun z => ∫ u : ℝ in Ioi 1, J z s u) :=
    ((joint s).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (1 : ℝ)))).measurable
  unfold kernel E
  have := delta_meas
  fun_prop

lemma cusp : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ dom, ‖delta z‖ ≤ C * Real.exp (-3 * z.im) := by
  let q := Complex.exp (-1)
  have hq : ‖q‖ < 1 := by simp [q, Complex.norm_exp]
  let a (n : ℕ) := ‖(tau (n+1) : ℂ) * q^(n+1)‖
  have ha : Summable a := by
    have h := (summable_nat_add_iff 1).mpr
      (GoldbachShortDisplacements.frozenPentagonalHasSum q hq).summable.norm
    simpa only [a, tau, Polynomial.coeff_X_mul, Nat.add_sub_cancel] using h
  refine ⟨∑' n, a n, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro z hz
  let f (n : ℕ) := (tau (n+1) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
  have hb (n : ℕ) : ‖f n‖ ≤ a n * Real.exp (-3*z.im) := by
    unfold f a q
    rw [norm_mul, norm_mul, ← Complex.exp_nat_mul, Complex.norm_exp, Complex.norm_exp,
      mul_assoc (‖(tau (n+1) : ℂ)‖), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    simp [Complex.mul_re, Complex.mul_im]
    have h1 : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z.im from hz.1.le)
    have h3 := mul_le_mul_of_nonneg_left
      (show 1 ≤ 2 * Real.pi * z.im by linarith [height hz]) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith [height hz]
  have hs := ha.mul_right (Real.exp (-3*z.im))
  have hf := hs.of_nonneg_of_le (fun n => norm_nonneg (f n)) hb
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum hb hs).trans_eq (tsum_mul_right))

def radius (w : ℤ × ℤ) := ‖![w.1, w.2]‖
def weight (w : ℤ × ℤ) := (radius w ^ 4)⁻¹

lemma weight_sum : Summable weight := by
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
    (EisensteinSeries.summable_one_div_norm_rpow (k := (4 : ℕ)) (by norm_num))
  simpa only [Function.comp_def, finTwoArrowEquiv_symm_apply, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, weight, radius] using! h

lemma radius_eq (w : ℤ × ℤ) : radius w = max |(w.1 : ℝ)| |(w.2 : ℝ)| := by
  simp [radius, EisensteinSeries.norm_eq_max_natAbs]

lemma radius_ge {w : ℤ × ℤ} (hw : w ≠ (0,0)) : 1 ≤ radius w := by
  rw [radius_eq]
  by_cases h : w.1 = 0
  · have hn : w.2 ≠ 0 := fun he => hw (Prod.ext h he)
    exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs hn)
  · exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs h)

lemma quad {z : ℂ} (hz : z ∈ dom) (w : ℤ × ℤ) :
    (radius w)^2 ≤ 2 * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 := by
  let m : ℝ := w.1
  let n : ℝ := w.2
  have hr : radius w ^ 2 ≤ m^2 + n^2 := by
    rw [radius_eq]
    rcases max_choice |m| |n| with h | h <;>
      rw [show max |(w.1 : ℝ)| |(w.2 : ℝ)| = _ from h, sq_abs] <;>
      dsimp [m,n] <;> nlinarith [sq_nonneg (w.1 : ℝ), sq_nonneg (w.2 : ℝ)]
  have h1 : 1 ≤ z.re*z.re + z.im*z.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [hz.2.2]
  have h2 : 0 ≤ m^2 + n^2 + 4*m*n*z.re := by
    rcases le_total 0 (m*n) with h | h
    · nlinarith [sq_nonneg (m-n), mul_le_mul_of_nonneg_left (abs_le.mp hz.2.1).1 h]
    · nlinarith [sq_nonneg (m+n), mul_le_mul_of_nonpos_left (abs_le.mp hz.2.1).2 h]
  apply hr.trans
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
  change m^2 + n^2 ≤ 2 * ((m*z.re+n)*(m*z.re+n) + m*z.im*(m*z.im))
  nlinarith only [h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg m)]

lemma gaussian {y u r : ℝ} (hy : 0 < y) (hu : 0 < u) (hr : 1 ≤ r) :
    Real.exp (-(u*r^2/y)) ≤ 2 * y^2 * (u^2)⁻¹ * (r^4)⁻¹ := by
  have hr' : 0 < r := by linarith
  have h := Real.pow_div_factorial_le_exp (u*r^2/y) (by positivity) 2
  rw [Real.exp_neg]
  calc
    _ ≤ ((u*r^2/y)^2 / (↑(Nat.factorial 2) : ℝ))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr h
    _ = _ := by norm_num [Nat.factorial]; field_simp

lemma term_bound {z : ℂ} (hz : z ∈ dom) {u : ℝ} (hu : 0 < u) (w : ℤ × ℤ) :
    ‖summand z u w‖ ≤ Real.exp (-(u/z.im)/2) * (2*z.im^2*(u^2)⁻¹) * weight w := by
  have hy := hz.1
  unfold summand weight
  split
  · rw [norm_zero]
    have : 0 ≤ radius w := norm_nonneg _
    positivity
  next hw =>
    have hr := radius_ge hw
    have h : (radius w)^2 + 1/2 ≤ Real.pi * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 := by
      nlinarith [quad hz w, mul_le_mul_of_nonneg_right Real.pi_gt_three.le
        (sq_nonneg ‖(w.1 : ℂ)*z + (w.2 : ℂ)‖)]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc (Real.exp _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gaussian hy hu hr) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h hu.le]

def mass := ∑' w, weight w

lemma mass_pos : 0 ≤ mass := by
  apply tsum_nonneg
  intro w
  unfold weight
  positivity

lemma theta_bound {z : ℂ} (hz : z ∈ dom) {u : ℝ} (hu : 0 < u) :
    ‖theta z u‖ ≤ Real.exp (-(u/z.im)/2) * (2*z.im^2*(u^2)⁻¹) * mass := by
  have hs := weight_sum.mul_left (Real.exp (-(u/z.im)/2) * (2*z.im^2*(u^2)⁻¹))
  have hf := hs.of_nonneg_of_le (fun w => norm_nonneg _) (term_bound hz hu)
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum (term_bound hz hu) hs).trans_eq (tsum_mul_left))

lemma log_estimate {t X : ℝ} (ht : 0 < t) (hX : 0 ≤ X) :
    Real.log t * X ≤ t / 2 + 2 * X^2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h
  nlinarith [Real.sq_sqrt ht.le, sq_nonneg (Real.sqrt t - 2*X),
    mul_le_mul_of_nonneg_right h hX]

lemma cpow_bound {u y : ℝ} (hu : 1 < u) (hy : 0 < y) (s a : ℂ) (ha : a.re ≤ 1 + ‖s‖) :
    ‖(u : ℂ)^a‖ ≤ Real.exp (u/y/2) * Real.exp y * growth 4 s := by
  have h0 : 0 < u := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Real.rpow_def_of_pos h0, growth,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hx : 0 ≤ 1 + ‖s‖ := by positivity
  have h := log_estimate (div_pos h0 hy) hx
  rw [Real.log_div h0.ne' hy.ne'] at h
  linarith [log_estimate hy hx, mul_le_mul_of_nonneg_left ha (Real.log_nonneg hu.le)]

def coef (z : ℂ) := 4 * mass * z.im^2 * Real.exp z.im
lemma coef_pos (z : ℂ) : 0 ≤ coef z := by
  unfold coef
  have := mass_pos
  positivity

lemma J_bound {z : ℂ} (hz : z ∈ dom) {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖J z s u‖ ≤ growth 4 s * (coef z * (u^2)⁻¹) := by
  have h0 : 0 < u := by linarith
  have h1 := cpow_bound hu hz.1 s (s-1) (by simp; linarith [Complex.re_le_norm s])
  have h2 := cpow_bound hu hz.1 s (-s) (by linarith [Complex.re_le_norm (-s), norm_neg s])
  unfold J
  rw [norm_mul, Complex.norm_real]
  refine (mul_le_mul (theta_bound hz h0)
    ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
    ((norm_nonneg _).trans (theta_bound hz h0))).trans ?_
  rw [neg_div, Real.exp_neg]
  unfold coef
  have he : Real.exp (u/z.im/2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  exact le_of_eq (by ring)

lemma inv_square : IntegrableOn (fun u : ℝ => (u^2)⁻¹) (Ioi 1) ∧
    (∫ u : ℝ in Ioi 1, (u^2)⁻¹) = 1 := by
  have h : (fun u : ℝ => u ^ (-(2 : ℝ))) =ᵐ[volume.restrict (Ioi 1)]
      (fun u => (u^2)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp : 0 ≤ u := le_trans zero_le_one (le_of_lt hu)
    rw [Real.rpow_neg hp, Real.rpow_two]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).congr h
  · rw [← integral_congr_ae h, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num

lemma inner {z : ℂ} (hz : z ∈ dom) :
    Differentiable ℂ (fun s => ∫ u : ℝ in Ioi 1, J z s u) ∧
    ∀ s, ‖∫ u : ℝ in Ioi 1, J z s u‖ ≤ growth 4 s * coef z := by
  have hj (s : ℂ) : Measurable (J z s) := by
    have hm : Measurable (fun u : ℝ => (z,u)) := measurable_prodMk_left
    have h := (joint s).comp hm
    simp only [Function.comp_def] at h
    exact h
  have hd : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)), Differentiable ℂ (fun s => J z s u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := lt_trans zero_lt_one hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    unfold J
    apply Differentiable.const_mul
    exact
      (((differentiable_id.sub (differentiable_const (1 : ℂ))).const_cpow (.inl hu0)).add
        (differentiable_id.neg.const_cpow (.inl hu0)))
  have H := integrate_entire (J z) (fun u : ℝ => coef z * (u^2)⁻¹) 4
    (by norm_num) (inv_square.1.const_mul (coef z)) hj hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => J_bound hz hu)
  refine ⟨H.2.1, fun s => ?_⟩
  simpa only [integral_const_mul, inv_square.2, mul_one] using H.2.2 s

lemma growth_pos (c : ℝ) (s : ℂ) : 0 ≤ growth c s := (Real.exp_pos _).le

lemma E_bound {z : ℂ} (hz : z ∈ dom) (s : ℂ) :
    ‖E z s‖ ≤ growth 5 s * (1 + coef z) := by
  have hs : ‖s * (s - 1)‖ ≤ growth 1 s := by
    rw [norm_mul]
    have h : ‖s-1‖ ≤ 1 + ‖s‖ := by
      simpa [add_comm] using norm_sub_le s (1 : ℂ)
    calc
      _ ≤ (1 + ‖s‖)^2 := by
        rw [sq]
        gcongr
        linarith
      _ ≤ growth 1 s := by
        unfold growth
        rw [one_mul]
        linarith [Real.add_one_le_exp ((1 + ‖s‖)^2)]
  have h5 : growth 1 s * growth 4 s = growth 5 s := by
    unfold growth
    rw [← Real.exp_add]
    ring_nf
  have hge : 1 ≤ growth 5 s := Real.one_le_exp_iff.mpr (by positivity)
  unfold E
  rw [norm_div, Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, mul_add (growth 5 s), mul_one, ← h5, mul_assoc]
  exact add_le_add (h5.symm ▸ hge) (mul_le_mul hs ((inner hz).2 s)
    (norm_nonneg _) (growth_pos _ _))

lemma kernel_diff {z : ℂ} (hz : z ∈ dom) : Differentiable ℂ (fun s => kernel s z) := by
  have h := (inner hz).1
  unfold kernel E
  fun_prop

def tail (z : ℂ) := (1 + ‖z‖) ^ (-(4 : ℝ))

lemma tail_int : IntegrableOn tail dom := by
  apply Integrable.integrableOn
  exact integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])

lemma moment {z : ℂ} (hz : z ∈ dom) (n : ℕ) :
    z.im^n * Real.exp (-5*z.im) ≤ (↑(n+4).factorial : ℝ) * tail z := by
  have hy := hz.1
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hy] at h
  have hz' : 1 + ‖z‖ ≤ 5*z.im := by linarith [height hz, hz.2.1]
  unfold tail
  rw [neg_mul, Real.exp_neg, Real.rpow_neg (by positivity),
    show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (5*z.im)^(n+4) := by
      rw [pow_add]
      gcongr
      linarith
    _ ≤ _ := by
      rw [mul_comm (↑(n+4).factorial : ℝ)]
      exact (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp _ (by positivity) _)

def coeff (C : ℝ) :=
  C^2 * ((↑(10+4 : ℕ).factorial : ℝ) + 4*mass*↑(12+4 : ℕ).factorial)

lemma envelope {z : ℂ} (hz : z ∈ dom) (C : ℝ) (_hc : 0 ≤ C)
    (hd : ‖delta z‖ ≤ C * Real.exp (-3*z.im)) :
    (z.im^10 * ‖delta z‖^2) * (1 + coef z) ≤ coeff C * tail z := by
  have hy := hz.1
  have hm := mass_pos
  have hc' := coef_pos z
  have he : Real.exp (-3*z.im)^2 * Real.exp z.im = Real.exp (-5*z.im) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hl : Real.exp (-3*z.im)^2 ≤ Real.exp (-5*z.im) := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    _ ≤ (z.im^10 * (C * Real.exp (-3*z.im))^2) * (1 + coef z) := by gcongr
    _ = C^2 * (z.im^10 * Real.exp (-3*z.im)^2 +
          4*mass*(z.im^12*(Real.exp (-3*z.im)^2 * Real.exp z.im))) := by
      unfold coef
      ring
    _ ≤ C^2 * (↑(10+4 : ℕ).factorial * tail z +
          4*mass*(↑(12+4 : ℕ).factorial * tail z)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ z.im^10)).trans (moment hz 10))
        (mul_le_mul_of_nonneg_left (moment hz 12) (by positivity))) (sq_nonneg C)
    _ = _ := by unfold coeff; ring

lemma kernel_bound {z : ℂ} (hz : z ∈ dom) (C : ℝ) (hc : 0 ≤ C)
    (hd : ‖delta z‖ ≤ C * Real.exp (-3*z.im)) (s : ℂ) :
    ‖kernel s z‖ ≤ growth 5 s * (coeff C * tail z) := by
  have hy := hz.1
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (z.im^10 * ‖delta z‖^2) * (growth 5 s * (1 + coef z)) :=
      mul_le_mul_of_nonneg_left (E_bound hz s) (by positivity)
    _ = growth 5 s * ((z.im^10 * ‖delta z‖^2) * (1 + coef z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (envelope hz C hc hd) (growth_pos _ _)

lemma reflection (s : ℂ) : R (1-s) = R s := by
  have h (z : ℂ) : J z (1-s) = J z s := by
    funext u
    unfold J
    rw [show 1-s-1 = -s by ring, show -(1-s) = s-1 by ring, add_comm]
  have hE (z : ℂ) : E z (1-s) = E z s := by
    unfold E
    rw [h, show (1-s)*(1-s-1) = s*(s-1) by ring]
  unfold R kernel
  simp_rw [hE]

lemma finish :
    (∀ s : ℂ, IntegrableOn (kernel s) dom) ∧
    Differentiable ℂ R ∧ (∀ s : ℂ, R (1-s) = R s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖R s‖ ≤ Real.exp (B * (1 + ‖s‖)^2)) := by
  obtain ⟨C,hc,hd⟩ := cusp
  have H := integrate_entire kernel (fun z => coeff C * tail z) 5 (by norm_num)
    (tail_int.const_mul (coeff C)) kernel_meas
    ((ae_restrict_mem dom_meas).mono fun z hz => kernel_diff hz)
    ((ae_restrict_mem dom_meas).mono fun z hz => kernel_bound hz C hc (hd z hz))
  let A := ‖(2 : ℂ)^13‖ * ∫ z in dom, coeff C * tail z
  refine ⟨H.1, H.2.1.const_mul ((2 : ℂ)^13), reflection, 5 + |A|, by positivity, ?_⟩
  intro s
  rw [R, norm_mul]
  calc
    _ ≤ ‖(2 : ℂ)^13‖ * (growth 5 s * ∫ z in dom, coeff C * tail z) :=
      mul_le_mul_of_nonneg_left (H.2.2 s) (norm_nonneg _)
    _ = growth 5 s * A := by unfold A; ring
    _ ≤ growth 5 s * Real.exp (|A| * (1 + ‖s‖)^2) := by
      apply mul_le_mul_of_nonneg_left _ (growth_pos _ _)
      have h : 1 ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
      linarith [le_abs_self A, mul_le_mul_of_nonneg_left h (abs_nonneg A),
        Real.add_one_le_exp (|A| * (1 + ‖s‖)^2)]
    _ = _ := by rw [growth, ← Real.exp_add, add_mul]

end ThetaReflection
end

theorem Conjectures.Goldbach.Shimura1975ThetaIntegralReflection : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let delta := fun z : ℂ => ∑' n : ℕ, (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
    let theta := fun (z : ℂ) (u : ℝ) => ∑' w : ℤ × ℤ,
      if w = (0,0) then (0 : ℝ) else
        Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))
    let E := fun (z s : ℂ) => (1 + s * (s-1) *
      (∫ u : ℝ in Set.Ioi 1, (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s)))) / 2
    let dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}
    let kernel := fun (s z : ℂ) => ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s
    let R := fun s : ℂ => (2 : ℂ)^13 * (∫ z in dom, kernel s z)
    (∀ s : ℂ, MeasureTheory.IntegrableOn (kernel s) dom) ∧
    Differentiable ℂ R ∧ (∀ s : ℂ, R (1-s) = R s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖R s‖ ≤ Real.exp (B * (1 + ‖s‖)^2))) := by
  exact ThetaReflection.finish
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux
open Complex Set Filter Topology
noncomputable section

def Z : ℂ → ℂ := Function.update (fun z => (z-1) * riemannZeta z) 1 1

lemma Z_eq {z : ℂ} (h : z ≠ 1) : Z z = (z-1) * riemannZeta z :=
  Function.update_of_ne h _ _

lemma diffZ : Differentiable ℂ Z := by
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := 1) univ_mem).mp
  constructor
  · apply DifferentiableOn.congr (f := fun z : ℂ => (z-1) * riemannZeta z)
    · exact (differentiableOn_id.sub_const _).mul
        (differentiableOn_riemannZeta.mono fun _ hz => hz.2)
    · exact fun _ hz => Z_eq hz.2
  · exact continuousAt_update_same.mpr riemannZeta_residue_one

def S := {s : ℂ | 0 < s.re ∧ s.re < 2}

lemma openS : IsOpen S :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter (isOpen_lt continuous_re (continuous_const (y := (2 : ℝ))))

def N (s : ℂ) : ℂ :=
  4 * (Real.pi : ℂ) * cos ((Real.pi : ℂ) * s / 2) *
    Gamma (s-1/2+1) * Gamma (12-s) * (2 : ℂ)^(s-12) * Z (2*s-1) /
    (Gamma 12 * Gamma (1/2)) +
  (s-1) * Gamma (s+11) * Z (2*s) /
    ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Gamma 12)

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

lemma gaDiff {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  apply differentiableAt_Gamma
  intro m he
  rw [he, neg_re, natCast_re] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) h

set_option maxHeartbeats 800000 in
lemma diffN : DifferentiableOn ℂ N S := by
  rintro s ⟨hl, hu⟩
  have a : DifferentiableAt ℂ (fun z : ℂ => Gamma (z-1/2+1)) s :=
    (gaDiff (s := s-1/2+1) (by norm_num; linarith)).comp s (by fun_prop)
  have b : DifferentiableAt ℂ (fun z : ℂ => Gamma (12-z)) s :=
    (gaDiff (s := 12-s) (by norm_num; linarith)).comp s (by fun_prop)
  have c : DifferentiableAt ℂ (fun z : ℂ => Gamma (z+11)) s :=
    (gaDiff (s := s+11) (by norm_num; linarith)).comp s (by fun_prop)
  have e : DifferentiableAt ℂ (fun z : ℂ => Z (2*z-1)) s :=
    (diffZ _).comp s (by fun_prop)
  have f : DifferentiableAt ℂ (fun z : ℂ => Z (2*z)) s :=
    (diffZ _).comp s (by fun_prop)
  have g : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ)^(z-12)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))
  have j : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ)^(2*z+9)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))
  have k : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ)^(z-1)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl pi_ne)
  have l : DifferentiableAt ℂ (fun z : ℂ =>
      4 * (Real.pi : ℂ) * cos ((Real.pi : ℂ) * z / 2)) s := by fun_prop
  have m : DifferentiableAt ℂ (fun z : ℂ => z-1) s := by fun_prop
  have hn : (2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Gamma 12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
        (cpow_ne_zero_iff.mpr (Or.inl pi_ne))) (Gamma_ne_zero_of_re_pos (by norm_num))
  exact ((((((l.mul a).mul b).mul g).mul e).div_const (Gamma 12 * Gamma (1/2))).add
    (((m.mul c).mul f).div ((j.mul k).mul_const (Gamma 12)) hn)).differentiableWithinAt

lemma atOne : N 1 = 0 := by
  simp [N, Complex.cos_pi_div_two]

lemma cosHalf : cos ((Real.pi : ℂ) * (1/2) / 2) = (2 : ℂ)^(1/2 : ℂ) / 2 := by
  have h := congrArg Complex.ofReal Real.cos_pi_div_four
  rw [Real.sqrt_eq_rpow, ofReal_div, ofReal_cpow (by norm_num), ofReal_cos] at h
  push_cast at h
  rw [show (Real.pi : ℂ) * (1/2) / 2 = (Real.pi : ℂ) / 4 by ring]
  exact h

lemma atHalf : N (1/2) = 0 := by
  have hz : Z 0 = 1/2 := by rw [Z_eq zero_ne_one, riemannZeta_zero]; ring
  have ho : Z 1 = 1 := by simp [Z]
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 : ℂ)^(1/2 : ℂ) * 2^(1/2-12 : ℂ) =
      ((2 : ℂ)^(2*(1/2)+9 : ℂ))⁻¹ / 2 := by
    rw [← cpow_add _ _ htwo, show (1/2 : ℂ)+(1/2-12) = -(2*(1/2)+9) + (-1) by ring,
      cpow_add _ _ htwo, cpow_neg, cpow_neg, cpow_one]
    simp only [div_eq_mul_inv]
  have hpi : (Real.pi : ℂ) / Gamma (1/2) = ((Real.pi : ℂ)^(1/2-1 : ℂ))⁻¹ := by
    rw [Gamma_one_half_eq, ← cpow_neg, show -((1/2 : ℂ)-1) = 1 - 1/2 by ring,
      cpow_sub _ _ pi_ne, cpow_one]
  unfold N
  rw [cosHalf, show (2 : ℂ)*(1/2)-1 = 0 by ring, hz,
    show (2 : ℂ)*(1/2) = 1 by ring, ho, sub_self, zero_add, Gamma_one,
    show (12 : ℂ)-1/2 = 1/2+11 by ring]
  rw [show (2 : ℂ)*(1/2)+9 = 1+9 by ring] at hpow
  calc
    _ = ((Real.pi : ℂ) / Gamma (1/2)) * Gamma (1/2+11) *
         ((2 : ℂ)^(1/2 : ℂ) * 2^(1/2-12 : ℂ)) / Gamma 12 +
        ((1/2 : ℂ)-1) * Gamma (1/2+11) /
         ((2 : ℂ)^(1+9 : ℂ) * (Real.pi : ℂ)^(1/2-1 : ℂ) * Gamma 12) := by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = 0 := by rw [hpow, hpi]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

def V (s : ℂ) := dslope (dslope N (1/2)) 1 s / 2

lemma diffV : DifferentiableOn ℂ V S := by
  have ha : S ∈ 𝓝 (1/2 : ℂ) := openS.mem_nhds (by norm_num [S])
  have hb : S ∈ 𝓝 (1 : ℂ) := openS.mem_nhds (by norm_num [S])
  exact ((Complex.differentiableOn_dslope hb).mpr
    ((Complex.differentiableOn_dslope ha).mpr diffN)).div_const _

def P (s : ℂ) : ℂ :=
      4 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (s-1/2) * Complex.Gamma (12-s) * (2 : ℂ)^(s-12) * riemannZeta (2*s-1) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) +
      Complex.Gamma (s+11) * riemannZeta (2*s) /
        ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12)

set_option maxHeartbeats 800000 in
lemma Veq (s : ℂ) (ha : s ≠ 1/2) (hb : s ≠ 1) : V s = P s := by
  have h1 : 2*s-1 ≠ 1 := fun e => hb (by linear_combination e / 2)
  have h2 : 2*s ≠ 1 := fun e => ha (by linear_combination e / 2)
  have he : N s = (s-1/2) * ((s-1) * (2 * P s)) := by
    unfold N P
    rw [Gamma_add_one _ (sub_ne_zero.mpr ha), Z_eq h1, Z_eq h2]
    simp only [div_eq_mul_inv]
    ring
  have h : dslope N (1/2) 1 = 0 := by
    rw [dslope_of_ne _ (by norm_num : (1 : ℂ) ≠ 1/2), slope_def_field, atOne, atHalf,
      sub_zero, zero_div]
  unfold V
  rw [dslope_of_ne _ hb, slope_def_field, h, sub_zero, dslope_of_ne _ ha,
    slope_def_field, atHalf, sub_zero, he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hb), mul_div_cancel_left₀ _ (by norm_num)]

end
end Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux

open Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux in
theorem Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation : (by
  classical
  exact
    let xi := fun s : ℂ => 1 + s * (s-1) * completedRiemannZeta₀ s
    let P := fun s : ℂ =>
      4 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (s-1/2) * Complex.Gamma (12-s) * (2 : ℂ)^(s-12) * riemannZeta (2*s-1) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) +
      Complex.Gamma (s+11) * riemannZeta (2*s) /
        ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12)
    let strip := {s : ℂ | 0 < s.re ∧ s.re < 2}
    (∃ V : ℂ → ℂ, DifferentiableOn ℂ V strip ∧
      ∀ s ∈ strip, s ≠ 1/2 → s ≠ 1 → V s = P s) ∧
    (∀ R W U : ℂ → ℂ, DifferentiableOn ℂ R strip → DifferentiableOn ℂ W strip →
      DifferentiableOn ℂ U strip →
      (∀ s : ℂ, 1 < s.re → s.re < 2 → R s = xi s * W s * (U s + P s)) →
      ∃ V : ℂ → ℂ, DifferentiableOn ℂ V strip ∧ ∀ s ∈ strip, R s = xi s * V s)) := by
  classical
  intro xi p strip
  constructor
  · exact ⟨V, diffV, fun s _ ha hb => Veq s ha hb⟩
  intro R W U hR hW hU h
  have hd : DifferentiableOn ℂ (fun s => W s * (U s + V s)) strip :=
    hW.mul (hU.add diffV)
  refine ⟨_, hd, ?_⟩
  have hx : Differentiable ℂ xi := by
    have hz := differentiable_completedZeta₀
    unfold xi
    fun_prop
  have hc : Convex ℝ strip := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 2)
  have ho : IsOpen strip := openS
  apply (hR.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hx.differentiableOn.mul hd).analyticOnNhd ho) hc.isPreconnected
    (z₀ := (3/2 : ℂ)) (by norm_num [strip])
  have hright : ∀ᶠ s : ℂ in nhds (3/2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hright, ho.mem_nhds (by norm_num [strip] : (3/2 : ℂ) ∈ strip)] with s hs ht
  have ha : s ≠ 1/2 := by intro he; rw [he] at hs; norm_num at hs
  have hb : s ≠ 1 := by intro he; rw [he] at hs; norm_num at hs
  change R s = xi s * (W s * (U s + V s))
  rw [h s hs ht.2, mul_assoc, Veq s ha hb]
  rfl
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975EntireQuotientGrowth, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Shim08

noncomputable def xi (s : ℂ) := 1 + s * (s-1) * completedRiemannZeta₀ s

theorem xi_growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖xi z‖ ≤ Real.exp (B * (1 + ‖z‖)^2) := by
  obtain ⟨C, hC, hΛ⟩ := Complex.completedRiemannZeta₀_order_one 1 one_pos
  refine ⟨1 + C, by positivity, fun z => ?_⟩
  let R := (1 + ‖z‖)^2
  have hR : 0 ≤ R := sq_nonneg _
  have hΛz : ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * R) := by
    simpa only [R, one_add_one_eq_two, Real.rpow_two] using hΛ z
  have hz : ‖z * (z - 1)‖ ≤ R := by
    rw [norm_mul, show R = (1 + ‖z‖) * (1 + ‖z‖) from sq _]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (Complex.norm_sub_one_le_one_add_norm z) (norm_nonneg _) (by positivity)
  calc
    ‖xi z‖ ≤ ‖(1 : ℂ)‖ + ‖z * (z - 1) * completedRiemannZeta₀ z‖ := norm_add_le _ _
    _ ≤ Real.exp (C * R) + R * Real.exp (C * R) := by
      rw [norm_one, norm_mul]
      exact add_le_add (Real.one_le_exp_iff.mpr (by positivity))
        (mul_le_mul hz hΛz (norm_nonneg _) hR)
    _ = (R + 1) * Real.exp (C * R) := by ring
    _ ≤ Real.exp R * Real.exp (C * R) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp R) (Real.exp_pos _).le
    _ = Real.exp ((1 + C) * (1 + ‖z‖)^2) := by rw [← Real.exp_add, add_mul, one_mul]

theorem xi_symm (s : ℂ) : xi (1-s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

theorem xi_ne (s : ℂ) (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h1 : s = 1
  · simp [h1, xi]
  have h0 : s ≠ 0 := by
    intro h
    norm_num [h] at hs
  have hn := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero h0] at hn
  have hΛ : completedRiemannZeta s ≠ 0 := fun h => hn (by rw [h, zero_div])
  have h : xi s = s * (s - 1) * completedRiemannZeta s := by
    rw [xi, completedRiemannZeta_eq]
    have : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hΛ

end Shim08

namespace Shim08

open Filter

noncomputable def G (s : ℂ) :=
  Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)

-- Apply a uniform exponential estimate to the factors of the Euler limit.
theorem factor_estimate (z : ℂ) :
    ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [pow_two (Real.exp _), ← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  exact le_of_eq (by ring)

theorem recip_square_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, ((↑(j+1) : ℝ)⁻¹)^2 ≤ 2 - 2 / (n+1 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem prod_estimate (z : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, ‖1 + z / (↑(j+1) : ℂ)‖) ≤
      Real.exp (z.re * harmonic n + ‖z‖^2) := by
  let q := fun j : ℕ => (↑(j+1) : ℝ)⁻¹
  have hq : ∑ j ∈ Finset.range n, q j = (harmonic n : ℝ) := by
    simp only [q, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hs : ∑ j ∈ Finset.range n, (q j)^2 ≤ 2 :=
    (recip_square_sum n).trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∏ j ∈ Finset.range n, Real.exp (z.re * q j + ‖z‖^2 / 2 * (q j)^2) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      refine (factor_estimate _).trans_eq ?_
      rw [Complex.div_natCast_re, norm_div, Complex.norm_natCast]
      unfold q
      simp only [div_eq_mul_inv, mul_pow]
      congr 1
      ring
    _ ≤ _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hq, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖z‖)]

theorem seq_formula (z : ℂ) (n : ℕ) :
    (Complex.GammaSeq z n)⁻¹ =
      z * ((n : ℂ)^z)⁻¹ * ∏ j ∈ Finset.range n, (1 + z / (↑(j+1) : ℂ)) := by
  have he (j : ℕ) : 1 + z / (↑(j+1) : ℂ) =
      (z + (↑(j+1) : ℂ)) / (↑(j+1) : ℂ) := by
    have hj : (↑(j+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [add_div, div_self hj, add_comm]
  simp_rw [he]
  rw [Complex.GammaSeq, inv_div, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem reciprocal_estimate (z : ℂ) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp ((1 + ‖z‖)^2) := by
  by_cases hg : Complex.Gamma z = 0
  · rw [hg, inv_zero, norm_zero]
    exact (Real.exp_pos _).le
  apply le_of_tendsto ((Complex.GammaSeq_tendsto_Gamma z).inv₀ hg).norm
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ (harmonic n : ℝ) - Real.log n := by
    apply sub_nonneg.mpr
    refine le_trans (Real.log_le_log hn' ?_) (log_add_one_le_harmonic n)
    exact_mod_cast Nat.le_succ n
  have h₂ : (harmonic n : ℝ) - Real.log n ≤ 1 := by linarith [harmonic_le_one_add_log n]
  have hm := (mul_le_mul_of_nonneg_right (Complex.re_le_norm z) h₁).trans
    (mul_le_of_le_one_right (norm_nonneg z) h₂)
  change ‖(Complex.GammaSeq z n)⁻¹‖ ≤ _
  rw [seq_formula, norm_mul, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos hn,
    Real.rpow_def_of_pos hn', ← Real.exp_neg, norm_prod]
  have hz : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)
    (prod_estimate z n) (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hm]

theorem gammaR_estimate (z : ℂ) :
    ‖(Complex.Gammaℝ z)⁻¹‖ ≤ Real.exp (4 * (1 + ‖z‖)^2) := by
  rw [Complex.Gammaℝ_def, mul_inv, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos,
    ← Real.exp_neg, Complex.div_ofNat_re, Complex.neg_re]
  refine le_trans (mul_le_mul_of_nonneg_left (reciprocal_estimate (z / 2))
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_exp, norm_div, Complex.norm_two]
  have hp : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hp' : Real.log Real.pi ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_le_four]
  have hb := (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hp).trans
    (mul_le_mul_of_nonneg_right hp' (norm_nonneg z))
  nlinarith only [hb, norm_nonneg z, sq_nonneg ‖z‖]

theorem G_inv_growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
    ‖(G z)⁻¹‖ ≤ Real.exp (B * (1 + ‖z‖)^2) := by
  refine ⟨2028, by norm_num, ?_⟩
  intro z
  have h (a : ℂ) (ha : ‖a‖ ≤ 12) :
      ‖(Complex.Gammaℝ (z+a))⁻¹‖ ≤ Real.exp (4 * (13 * (1 + ‖z‖))^2) := by
    refine (gammaR_estimate _).trans (Real.exp_le_exp.mpr ?_)
    have hb : 1 + ‖z+a‖ ≤ 13 * (1 + ‖z‖) := by
      linarith [norm_add_le z a, norm_nonneg z]
    gcongr
  rw [G, mul_inv, mul_inv, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul (h 1 (by norm_num)) (h 11 (by norm_num))
    (norm_nonneg _) (Real.exp_pos _).le) (h 12 (by norm_num)) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  exact le_of_eq (by ring)

end Shim08

namespace Shim08
open Set Filter Topology

noncomputable def strip := {s : ℂ | 0 < s.re ∧ s.re < 2}

theorem open_strip : IsOpen strip :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := (2 : ℝ))))

-- Extend the strip quotient using the two half planes where the divisor has no zeros.
theorem glue (R g V : ℂ → ℂ) (hR : Differentiable ℂ R) (hg : Differentiable ℂ g)
    (eR : ∀ s : ℂ, R (1-s) = R s) (eg : ∀ s : ℂ, g (1-s) = g s)
    (hn : ∀ s : ℂ, 1 ≤ s.re → g s ≠ 0)
    (hV : DifferentiableOn ℂ V strip) (he : ∀ s ∈ strip, R s = g s * V s) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ s, R s = g s * H s) ∧
      ∀ s : ℂ, H (1-s) = H s := by
  classical
  have outside (s : ℂ) (hs : s ∉ strip) : g s ≠ 0 := by
    by_cases e : 1 ≤ s.re
    · exact hn s e
    rw [← eg]
    apply hn
    simp only [Complex.sub_re, Complex.one_re]
    change ¬ (0 < s.re ∧ s.re < 2) at hs
    by_contra! h
    exact hs ⟨by linarith, by linarith⟩
  let H := fun s => if s ∈ strip then V s else R s / g s
  have eid (s : ℂ) : R s = g s * H s := by
    dsimp only [H]
    split
    · exact he s ‹_›
    · exact (mul_div_cancel₀ _ (outside s ‹_›)).symm
  have hd : Differentiable ℂ H := by
    intro s
    by_cases h : s ∈ strip
    · refine (hV.differentiableAt (open_strip.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [open_strip.mem_nhds h] with t ht using ite_eq_left ht
    · refine ((hR s).div (hg s) (outside s h)).congr_of_eventuallyEq ?_
      filter_upwards [(hg s).continuousAt.eventually_ne (outside s h)] with t ht
      exact (eq_div_iff ht).mpr ((mul_comm _ _).trans (eid t).symm)
  refine ⟨H, hd, eid, ?_⟩
  have hl : Differentiable ℂ (fun s : ℂ => H (1-s)) :=
    hd.comp (differentiable_const 1 |>.sub differentiable_id)
  have heq : (fun s : ℂ => H (1-s)) =ᶠ[𝓝 2] H := by
    have hs : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hs] with s hs
    apply mul_left_cancel₀ (hn s hs.le)
    exact (congrArg (fun t => t * H (1-s)) (eg s).symm).trans
      (((eid (1-s)).symm.trans (eR s)).trans (eid s))
  exact congrFun ((hl.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hd.differentiableOn.analyticOnNhd isOpen_univ) heq)

theorem combine (A B : ℂ → ℂ)
    (ha : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖A z‖ ≤ Real.exp (c * (1 + ‖z‖)^2))
    (hb : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖B z‖ ≤ Real.exp (c * (1 + ‖z‖)^2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖A z‖ + ‖B z‖ ≤ Real.exp (c * (1 + ‖z‖)^2) := by
  obtain ⟨a, ha, ea⟩ := ha
  obtain ⟨b, hb, eb⟩ := hb
  refine ⟨1+a+b, by positivity, fun z => ?_⟩
  let r := (1 + ‖z‖)^2
  have hr : 1 ≤ r := by unfold r; nlinarith [norm_nonneg z]
  have hc : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have h1 : ‖A z‖ ≤ Real.exp ((a+b)*r) :=
    (ea z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  have h2 : ‖B z‖ ≤ Real.exp ((a+b)*r) :=
    (eb z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  change _ ≤ Real.exp ((1+a+b)*r)
  rw [show (1+a+b)*r = r + (a+b)*r by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right hc (Real.exp_pos ((a+b)*r)).le]

end Shim08

namespace Shim08

open Metric Set Real MeromorphicOn InnerProductSpace

theorem safe_radius {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfin : ∀ x, meromorphicOrderAt g x ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 2*r < R ∧ R < 3*r ∧ ∀ w ∈ sphere (0 : ℂ) R, g w ≠ 0 := by
  let U := closedBall (0 : ℂ) (3*r)
  have hm : MeromorphicOn g U := fun x _ => (hg.analyticAt x).meromorphicAt
  have hs := (divisor g U).finiteSupport (isCompact_closedBall ..)
  obtain ⟨R, hR, hn⟩ := (Set.Ioo_infinite (show 2*r < 3*r by linarith)).exists_notMem_finite
    (hs.image (fun x => ‖x‖))
  refine ⟨R, hR.1, hR.2, ?_⟩
  intro w hw
  have hwR : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
  have hwU : w ∈ U := mem_closedBall_zero_iff.mpr (hwR.le.trans hR.2.le)
  apply (hg.analyticAt w).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
  have hd : divisor g U w = 0 := by
    by_contra h
    exact hn ⟨w, h, hwR⟩
  rw [hm.divisor_apply hwU, WithTop.untop₀_eq_zero] at hd
  exact hd.resolve_right (hfin w)

theorem same_boundary_norm {g G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hbd : ∀ w ∈ sphere (0 : ℂ) R, g w ≠ 0)
    (D : Complex.ECanonicalDecomp g G R) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) :
    ‖G w‖ = ‖g w‖ := by
  have hw' := sphere_subset_closedBall hw
  have h₀ (x : ℂ) (hx : x ∈ sphere (0 : ℂ) R) : meromorphicOrderAt g x = 0 :=
    (hg.analyticAt x).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hbd x hx)
  have h₁ : (∑ᶠ i : ℂ, (divisor g (ball 0 R) i : ℝ) *
      Real.log ‖Complex.canonicalFactor R i w‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : i ∈ ball (0 : ℂ) R
    · rw [Complex.norm_canonicalFactor_eval_circle_eq_one hi hw, log_one, mul_zero]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi, Int.cast_zero, zero_mul]
  have h₂ : (∑ᶠ i : ℂ, (divisor g (sphere 0 R) i : ℝ) * Real.log ‖w-i‖) = 0 := by
    have hm : MeromorphicOn g (sphere 0 R) := fun i _ => (hg.analyticAt i).meromorphicAt
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : i ∈ sphere (0 : ℂ) R
    · simp [hm.divisor_apply hi, h₀ i hi]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi, Int.cast_zero, zero_mul]
  have hl : Real.log ‖G w‖ = Real.log ‖g w‖ := by
    rw [D.log_norm_eq hw' (h₀ w hw) hR, h₁, h₂, sub_zero, zero_add,
      (hg.analyticAt w).meromorphicTrailingCoeffAt_of_ne_zero (hbd w hw)]
  rw [← Real.exp_log (norm_pos_iff.mpr (D.ne_zero w hw')),
    ← Real.exp_log (norm_pos_iff.mpr (hbd w hw)), hl]

theorem half_harnack {u : ℂ → ℝ} {z : ℂ} {R : ℝ}
    (hu : HarmonicOnNhd u (closedBall 0 R)) (hpos : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ u w)
    (hz : 2*‖z‖ < R) : u z ≤ 3 * u 0 := by
  have hr : ‖z‖ < R := by linarith [norm_nonneg z]
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hr
  have hb : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hr
  have hn : z ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR, mem_sphere_zero_iff_norm]
    exact hr.ne
  have hc : ContinuousOn u (sphere (0 : ℂ) |R|) := by
    rw [abs_of_pos hR]
    exact hu.continuousOn.mono sphere_subset_closedBall
  have hK := Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hn)
  have he : circleAverage u 0 R = u 0 :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])
  calc
    u z = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • u) 0 R :=
      (hu.circleAverage_re_herglotzRieszKernel_smul hb).symm
    _ ≤ circleAverage ((3 : ℝ) • u) 0 R := by
      refine Real.circleAverage_mono (hK.smul hc).circleIntegrable'
        (continuousOn_const.smul hc).circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hR] at hw
      apply mul_le_mul_of_nonneg_right _ (hpos w hw)
      refine (re_herglotzRieszKernel_le hw hb).trans ?_
      rw [sub_zero, div_le_iff₀ (sub_pos.mpr hr)]
      linarith
    _ = 3 * u 0 := by rw [circleAverage_smul, he, smul_eq_mul]

theorem boundary_max {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ F (closedBall 0 R))
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖F w‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ‖F z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) R) isBounded_closedBall ?_ ?_ (subset_closure hz)
  · apply DifferentiableOn.diffContOnCl
    rwa [isClosed_closedBall.closure_eq]
  · rwa [frontier_closedBall _ hR.ne']

-- Remove zeros from the denominator while retaining its boundary norm.
-- Harnack controls the remaining denominator on the smaller disk.
theorem quotient_disk {g h G : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (hg0 : g 0 = 1)
    (hbd : ∀ w ∈ sphere (0 : ℂ) R, g w ≠ 0)
    (D : Complex.ECanonicalDecomp g G R)
    (bd : ∀ w ∈ sphere (0 : ℂ) R, ‖g w * h w‖ + ‖g w‖ ≤ Real.exp M)
    (z : ℂ) (hz : 2*‖z‖ < R) : ‖h z‖ ≤ Real.exp (3*M) := by
  have hd := D.analyticOnNhd.differentiableOn
  have eq := same_boundary_norm hR hg hbd D
  have h0 : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have h0G : 1 ≤ ‖G 0‖ := by
    have hb : ∀ w ∈ sphere (0 : ℂ) R, ‖(g / G) w‖ ≤ 1 := by
      intro w hw
      rw [Pi.div_apply, norm_div, eq w hw, div_self (norm_ne_zero_iff.mpr (hbd w hw))]
    have h₁ := boundary_max hR (hg.differentiableOn.div hd D.ne_zero) hb h0
    rwa [Pi.div_apply, norm_div, hg0, norm_one, div_le_iff₀ (norm_pos_iff.mpr (D.ne_zero 0 h0)),
      one_mul] at h₁
  have hz' : z ∈ closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z])
  have hprod : ‖G z * h z‖ ≤ Real.exp M := by
    apply boundary_max hR (hd.mul hh.differentiableOn) _ hz'
    intro w hw
    rw [Pi.mul_apply, norm_mul, eq w hw, ← norm_mul]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (bd w hw)
  let u := fun w => M - Real.log ‖G w‖
  have hu : HarmonicOnNhd u (closedBall 0 R) := fun w hw =>
    (harmonicAt_const M).sub ((D.analyticOnNhd w hw).harmonicAt_log_norm (D.ne_zero w hw))
  have hb : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ u w := by
    intro w hw
    apply sub_nonneg.mpr
    rw [eq w hw, Real.log_le_iff_le_exp (norm_pos_iff.mpr (hbd w hw))]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (bd w hw)
  have hu' := half_harnack hu hb hz
  by_cases hzero : h z = 0
  · rw [hzero, norm_zero]
    exact (Real.exp_pos _).le
  have hp := norm_pos_iff.mpr (D.ne_zero z hz')
  have hq := norm_pos_iff.mpr hzero
  rw [norm_mul, ← Real.log_le_iff_le_exp (mul_pos hp hq), Real.log_mul hp.ne' hq.ne'] at hprod
  rw [← Real.log_le_iff_le_exp hq]
  dsimp [u] at hu'
  linarith only [hprod, hu', Real.log_nonneg h0G]

theorem quot_growth (f g h : ℂ → ℂ) (_hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (hg0 : g 0 = 1) (he : ∀ z, f z = g z * h z)
    (bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖f z‖ + ‖g z‖ ≤ Real.exp (B * (1 + ‖z‖)^2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖h z‖ ≤ Real.exp (B * (1 + ‖z‖)^2) := by
  obtain ⟨B,hB,hbound⟩ := bd
  have hm : Meromorphic g := fun w => (hg.analyticAt w).meromorphicAt
  have hfin : ∀ w, meromorphicOrderAt g w ≠ ⊤ := by
    apply hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    refine ⟨0, ?_⟩
    rw [(hg.analyticAt 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp [hg0])]
    simp
  refine ⟨48 * B, by positivity, ?_⟩
  intro z
  obtain ⟨R,hz,hr,hbd⟩ := safe_radius hg hfin (show 0 < 1 + ‖z‖ by positivity)
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hmR : MeromorphicOn g (closedBall 0 R) := fun w _ => hm w
  obtain ⟨G, D⟩ := hmR.exists_ecanonicalDecomp fun w => hfin w
  have hb : ∀ w ∈ sphere (0 : ℂ) R, ‖g w * h w‖ + ‖g w‖ ≤ Real.exp (B * (1 + R)^2) := by
    intro w hw
    simpa only [he w, mem_sphere_zero_iff_norm.mp hw] using hbound w
  refine (quotient_disk hR hg hh hg0 hbd D hb z (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ 3 * (B * (4 * (1 + ‖z‖))^2) := by gcongr; linarith [norm_nonneg z]
    _ = _ := by ring

end Shim08

namespace Shim08
open ThetaReflection
open Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux

theorem invG_diff : Differentiable ℂ (fun s => (G s)⁻¹) := by
  have ha (a : ℂ) : Differentiable ℂ (fun z => (Complex.Gammaℝ (z+a))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)
  simp only [G, mul_inv]
  exact ((ha 1).mul (ha 11)).mul (ha 12)

theorem both_bounds (H : ℂ → ℂ)
    (hh : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖H z‖ ≤ Real.exp (c * (1 + ‖z‖)^2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖H z‖ + ‖H z * (G z)⁻¹‖ ≤ Real.exp (c * (1 + ‖z‖)^3) := by
  have hL : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ,
      ‖H z * (G z)⁻¹‖ ≤ Real.exp (c * (1 + ‖z‖)^2) := by
    obtain ⟨a,ha,ea⟩ := hh
    obtain ⟨b,hb,eb⟩ := G_inv_growth
    refine ⟨a+b, by positivity, fun z => ?_⟩
    rw [norm_mul, add_mul, Real.exp_add]
    exact mul_le_mul (ea z) (eb z) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨c,hc,ec⟩ := combine H (fun z => H z * (G z)⁻¹) hh hL
  refine ⟨c,hc,fun z => (ec z).trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) (by decide : 2 ≤ 3)) hc

-- Compare the two expressions on the overlap, divide by xi, and reflect.
theorem assemble
    (rankin : ∀ s : ℂ, 1 < s.re → ∃ l : ℂ,
      HasProd (ShimuraSS.fac s) l ∧ R s = xi s * G s * l)
    (W : ℂ → ℂ) (hW : DifferentiableOn ℂ W strip)
    (cmp : ∀ s : ℂ, 1 < s.re → s.re < 2 → ∀ l : ℂ,
      HasProd (ShimuraSS.fac s) l → G s * l = W s * (Shim.U s + P s)) :
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (ShimuraSS.fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖H s‖ + ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3)) := by
  obtain ⟨_,hR,hr,hb⟩ := ThetaReflection.finish
  have hxi : Differentiable ℂ xi := by
    have hz := differentiable_completedZeta₀
    unfold xi
    fun_prop
  have hu : DifferentiableOn ℂ Shim.U strip :=
    fun _ hs => (Shim.diff_U hs.1 hs.2).differentiableWithinAt
  have hc : ∀ s : ℂ, 1 < s.re → s.re < 2 → R s = xi s * W s * (Shim.U s + P s) := by
    intro s hs ht
    obtain ⟨l,hl,h⟩ := rankin s hs
    rw [h, mul_assoc, cmp s hs ht l hl, mul_assoc]
  obtain ⟨V,hV,hv⟩ := Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation.2
    R W Shim.U hR.differentiableOn hW hu hc
  obtain ⟨H,hH,he,hsym⟩ := glue R xi V hR hxi hr xi_symm xi_ne hV hv
  have hh := quot_growth R xi H hR hxi hH (by simp [xi]) he (combine R xi hb xi_growth)
  refine ⟨fun s => H s * (G s)⁻¹, H, hH.mul invG_diff, hH, ?_, hsym, both_bounds H hh⟩
  intro s hs
  obtain ⟨l,hl,heq⟩ := rankin s hs
  have hG : G s ≠ 0 := by
    unfold G
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    all_goals apply Complex.Gammaℝ_ne_zero_of_re_pos; simp; linarith
  have h : H s = G s * l := by
    apply mul_left_cancel₀ (xi_ne s hs.le)
    rw [← he, heq, mul_assoc]
  have eq : H s * (G s)⁻¹ = l := by rw [h, mul_comm (G s), mul_assoc, mul_inv_cancel₀ hG, mul_one]
  dsimp only
  rw [eq]
  exact ⟨hl,h⟩

noncomputable def W (a s : ℂ) :=
  G s * (4 * (Real.pi : ℂ))^(s+11) / (a * Complex.Gamma (s+11))

theorem W_diff (a : ℂ) (ha : a ≠ 0) : DifferentiableOn ℂ (W a) strip := by
  intro s hs
  have hp := hs.1
  have hg : G s ≠ 0 := by
    unfold G
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    all_goals apply Complex.Gammaℝ_ne_zero_of_re_pos; simp; linarith
  have hG : DifferentiableAt ℂ G s := by
    have hd : DifferentiableAt ℂ (G⁻¹)⁻¹ s := (invG_diff s).inv (inv_ne_zero hg)
    rwa [inv_inv] at hd
  have hc : DifferentiableAt ℂ (fun z : ℂ => (4 * (Real.pi : ℂ))^(z+11)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact mul_ne_zero (by norm_num) pi_ne))
  have hn : 0 < (s+11).re := by simp; linarith
  have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z+11)) s :=
    (gaDiff (s := s+11) hn).comp s (by fun_prop)
  exact ((hG.mul hc).div (hd.const_mul a)
    (mul_ne_zero ha (Complex.Gamma_ne_zero_of_re_pos hn))).differentiableWithinAt

theorem compare_factor (a : ℂ) (ha : a ≠ 0) (s : ℂ) (hs : 1 < s.re)
    (l : ℂ) (h : Shim.U s + P s =
      a * Complex.Gamma (s+11) / (4 * (Real.pi : ℂ))^(s+11) * l) :
    G s * l = W a s * (Shim.U s + P s) := by
  have hp : (4 * (Real.pi : ℂ))^(s+11) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) pi_ne))
  have hn : Complex.Gamma (s+11) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [W, h]
  field_simp

end Shim08

theorem Conjectures.Goldbach.Shimura1975EntireQuotientGrowth : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖H s‖ + ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3))) := by
  obtain ⟨a,ha,h⟩ := Conjectures.Goldbach.Shimura1975ZagierFirstCoefficient
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply Shim08.assemble (fun s hs => (Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding s hs).2) (Shim08.W a) (Shim08.W_diff a ha')
  intro s hs ht l hl
  obtain ⟨l',hl',hc⟩ := h s hs ht
  have hu : HasSum (Shim.original s) (Shim.U s) := by
    rw [Shim.orig_eq hs]
    exact Shim.has_W (zero_lt_one.trans hs) ht
  have he : l = l' := hl.unique hl'
  subst l'
  apply Shim08.compare_factor a ha' s hs l
  exact eq_sub_iff_add_eq.mp (hu.unique hc)
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975CompletedVerticalDecay, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
open Complex Filter Set Topology Asymptotics
open scoped Real BigOperators ComplexConjugate
noncomputable section
namespace CV
lemma quad (u : ℂ) (b : ℝ) (hb : -2 ≤ b) (r : ℝ) (hr : ‖u‖ = r) (hs : r ≤ 1/4) :
    ‖1 - (b : ℂ) * r + (r : ℂ)^2‖ ≤ (1 + 32*r) * ‖1 - (b : ℂ)*u + u^2‖ := by
  have hp : 0 ≤ r := hr ▸ norm_nonneg _
  have hx : u.re ≤ r := (re_le_norm u).trans_eq hr
  by_cases h : 1 ≤ b
  · apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have hu : u.re^2 + u.im^2 = r^2 := by rw [← hr,← normSq_eq_norm_sq, normSq_apply];ring
    have he : normSq (1 - (b : ℂ)*u + u^2) - normSq (1 - (b : ℂ)*r + (r : ℂ)^2) =
        2*(r-u.re)*(b*(1+r^2)-2*(u.re+r)) := by
      simp only [normSq_apply, sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
        ofReal_re, ofReal_im, one_re, one_im]
      linear_combination (b^2 - 2*b*u.re + u.re^2 + u.im^2 + r^2 - 2) * hu
    exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ 2*(r-u.re)*(b*(1+r^2)-2*(u.re+r)) from
      mul_nonneg (by linarith) (by nlinarith [mul_nonneg (by linarith : 0 ≤ b) (sq_nonneg r)])))
  · have bound : ∀ z : ℂ, ‖z‖ = r → ‖(b:ℂ)*z-z^2‖ ≤ 3*r := by
      intro z hz
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow,hz,norm_real,Real.norm_eq_abs]
      nlinarith [(abs_le.mpr (show -2 ≤ b ∧ b ≤ 2 from ⟨hb,by linarith⟩))]
    have a := bound r (by simp [abs_of_nonneg hp])
    have c := bound u hr
    have key (x y : ℂ) : 1-x+y = 1-(x-y) := by ring
    rw [key,key]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    have d := norm_sub_norm_le (1:ℂ) ((b:ℂ)*u-u^2)
    rw [norm_one] at d
    nlinarith
def factor (b : ℕ → ℝ) (s : ℂ) (p : ℕ) :=
  if p.Prime then
    let u := (p:ℂ)^(-s)
    ((1-u)*(1-(b p:ℂ)*u+u^2))⁻¹
  else (1:ℂ)
def err (p : ℕ) : ℝ := 40 * (1 / (p:ℝ)^2)

lemma cmp (b : ℕ → ℝ) (hb : ∀ p, -2 ≤ b p) (s : ℂ) (hs : 2 ≤ s.re)
    (p : ℕ) (hne : factor b s.re p ≠ 0) :
    ‖factor b s p‖ ≤ Real.exp (err p) * ‖factor b s.re p‖ := by
  have he : 1 ≤ Real.exp (err p) := Real.one_le_exp (by unfold err; positivity)
  unfold factor at *
  split_ifs at * with hp
  · let r := (p:ℝ)^(-s.re)
    let u := (p:ℂ)^(-s)
    have hr : ‖u‖ = r := norm_natCast_cpow_of_pos hp.pos _
    have hq : (p:ℝ) ≥ 2 := by exact_mod_cast hp.two_le
    have hr' : r ≤ 1/(p:ℝ)^2 := by
      rw [one_div,← Real.rpow_two,← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hs' : r ≤ 1/4 := hr'.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    have hn : 0 ≤ r := hr ▸ norm_nonneg _
    have ha : (p:ℂ)^(-(s.re:ℂ)) = (r:ℂ) := by
      rw [← ofReal_neg,← ofReal_natCast,← ofReal_cpow (by positivity)]
    dsimp only at *
    rw [ha] at hne ⊢
    rw [norm_inv,norm_inv]
    let d := (1-u)*(1-(b p:ℂ)*u+u^2)
    let D := (1-(r:ℂ))*(1-(b p:ℂ)*r+(r:ℂ)^2)
    change ‖d‖⁻¹ ≤ _ * ‖D‖⁻¹
    by_cases hz : d = 0
    · rw [hz,norm_zero,inv_zero];positivity
    have hD : D ≠ 0 := fun e => hne (by rw [show (1-(r:ℂ))*(1-(b p:ℂ)*r+(r:ℂ)^2) = 0 from e,inv_zero])
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hD),one_mul]
    have h1 : ‖1-(r:ℂ)‖ ≤ ‖1-u‖ := by
      have hh := norm_sub_norm_le (1:ℂ) u
      rw [norm_one,hr] at hh
      rwa [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have h2 : 1+32*r ≤ Real.exp (err p) := by
      apply le_trans _ (Real.add_one_le_exp _)
      unfold err;linarith
    unfold D d
    rw [norm_mul,norm_mul,mul_left_comm]
    exact mul_le_mul h1 ((quad u _ (hb p) r hr hs').trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
  · simpa using he
lemma right (b : ℕ → ℝ) (hb : ∀ p, -2 ≤ b p) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (prod : ∀ s : ℂ, 1 < s.re → HasProd (factor b s) (L s)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s : ℂ, s.re = 5/2 → ‖L s‖ ≤ M := by
  let K := Real.exp (∑' p, err p)
  have comp (s : ℂ) (hs : 2 ≤ s.re) (hn : L s.re ≠ 0) : ‖L s‖ ≤ K * ‖L s.re‖ := by
    have h := prod s (by linarith)
    have h' := prod s.re (by rw [ofReal_re];linarith)
    have hu : Summable err := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 40
    have hk : Tendsto (fun n => Real.exp (∑ p ∈ Finset.range n, err p)) atTop (𝓝 K) :=
      Real.continuous_exp.continuousAt.tendsto.comp hu.hasSum.tendsto_sum_nat
    refine le_of_tendsto_of_tendsto' h.norm.tendsto_prod_nat (hk.mul h'.norm.tendsto_prod_nat) ?_
    intro i
    rw [Real.exp_sum,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => cmp b hb s hs p ?_)
    intro e
    exact hn (h'.tprod_eq.symm.trans (tprod_of_exists_eq_zero ⟨p,e⟩))
  let a : ℝ := 5/2
  refine ⟨max 1 (K * ‖L a‖),le_max_left _ _,?_⟩
  intro s hs
  have ha : AnalyticOnNhd ℂ L univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  rcases (ha (a:ℂ) (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have he : L = fun _ => 0 := ha.eq_of_eventuallyEq analyticOnNhd_const h
    rw [he,norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
  have t : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] a) (𝓝 (a:ℂ)) :=
    continuous_ofReal.continuousWithinAt
  have tn : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] a) (𝓝[≠] (a:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨t,by filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_injective.ne (ne_of_gt (show a < x from hx))⟩
  have ts : Tendsto (fun x : ℝ => (x:ℂ) + (s - a)) (𝓝[>] a) (𝓝 s) := by
    simpa using t.add_const (s - a)
  apply le_trans _ (le_max_right _ _)
  refine le_of_tendsto_of_tendsto (hL.continuous.continuousAt.tendsto.comp ts).norm
    (tendsto_const_nhds.mul (hL.continuous.continuousAt.tendsto.comp t).norm) ?_
  filter_upwards [tn.eventually h, self_mem_nhdsWithin] with x hx hxa
  have he : ((x:ℂ) + (s-a)).re = x := by simp [hs,a]
  change ‖L (↑x + (s-a))‖ ≤ K * ‖L x‖
  simpa only [he] using comp ((x:ℂ) + (s-a))
    (by rw [he];change 5/2 < x at hxa;linarith) (by rwa [he])
def G (s : ℂ) := Gammaℝ (s+1) * Gammaℝ (s+11) * Gammaℝ (s+12)
lemma gpos {s : ℂ} (hs : 0 < s.re) : G s ≠ 0 := by
  unfold G
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  all_goals apply Gammaℝ_ne_zero_of_re_pos; simp;linarith

lemma extend (L H : ℂ → ℂ) (hL : Differentiable ℂ L) (hH : Differentiable ℂ H)
    (hr : ∀ s : ℂ, 1 < s.re → H s = G s * L s) :
    ∀ s, L s = H s * (G s)⁻¹ := by
  have hh (a : ℂ) : Differentiable ℂ (fun z => (Gammaℝ (z+a))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)
  have hg : Differentiable ℂ (fun z => (G z)⁻¹) := by
    simp only [G,mul_inv]
    exact ((hh 1).mul (hh 11)).mul (hh 12)
  suffices L = (fun z => H z * (G z)⁻¹) from congrFun this
  apply (hL.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((hH.mul hg).differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2)
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
  change 1 < z.re at hz
  change L z = H z * (G z)⁻¹
  rw [hr z hz,mul_comm (G z),mul_inv_cancel_right₀ (gpos (by linarith : 0 < z.re))]

lemma shiftLe (z : ℂ) (hz : -3/2 ≤ z.re) (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 20) :
    ‖z + a‖ ≤ ‖z + 20‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ 20-a) (by linarith : 0 ≤ 2*z.re+20+a)]

lemma gammaShift (z : ℂ) (hz : z.re = -3/2) (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 18)
    (hn : z + a ≠ 0) :
    ‖Gammaℝ (z+a+2)‖ ≤ ‖Gammaℝ (z+a)‖ * ‖z+20‖ := by
  rw [Gammaℝ_add_two hn,norm_div,norm_div,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_ofNat]
  apply le_trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ π))
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_left (shiftLe z hz.ge a ha (by linarith)) (norm_nonneg _))

lemma gammaBound (z : ℂ) (hz : z.re = -3/2) (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 16)
    (hne : a ≠ 3/2) :
    ‖Gammaℝ (1-z+a)‖ ≤ ‖Gammaℝ (z+a)‖ * ‖z+20‖^2 := by
  have he : 1-z+(a:ℂ) = conj (z+a+2+2) := by apply Complex.ext <;> simp; linarith
  have ne : z + a ≠ 0 := by intro h; apply hne;have := congrArg re h;simp at this;linarith
  have nu : z + ((a+2:ℝ):ℂ) ≠ 0 := by intro h;have := congrArg re h;simp at this;linarith
  have h := gammaShift z hz (a+2) (by linarith) (by linarith) nu
  rw [ofReal_add,ofReal_ofNat,← add_assoc] at h
  rw [he,Gammaℝ_conj,RCLike.norm_conj]
  exact h.trans ((mul_le_mul_of_nonneg_right (gammaShift z hz a ha (by linarith) ne)
    (norm_nonneg _)).trans_eq (by ring))
lemma left (L H : ℂ → ℂ) (he : ∀ s, L s = H s * (G s)⁻¹)
    (hr : ∀ s : ℂ, 1 < s.re → H s = G s * L s) (hf : ∀ s, H (1-s) = H s)
    (M : ℝ) (hm : 1 ≤ M) (hM : ∀ s : ℂ, s.re = 5/2 → ‖L s‖ ≤ M)
    (z : ℂ) (hz : z.re = -3/2) : ‖L z‖ ≤ M * ‖z+20‖^6 := by
  have h1 := gammaBound z hz 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := gammaBound z hz 11 (by norm_num) (by norm_num) (by norm_num)
  have h3 := gammaBound z hz 12 (by norm_num) (by norm_num) (by norm_num)
  norm_num only [ofReal_one,ofReal_ofNat] at h1 h2 h3
  have h : ‖G (1-z)‖ ≤ ‖G z‖ * ‖z+20‖^6 := by
    unfold G
    simp only [norm_mul]
    exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)).trans_eq (by ring)
  have ht : (1-z).re = 5/2 := by simp [hz];norm_num
  have hm0 : 0 ≤ M := by linarith
  rw [he z,← hf z,hr _ (by linarith),norm_mul,norm_mul,norm_inv]
  by_cases hn : G z = 0
  · rw [hn,norm_zero,inv_zero,mul_zero];positivity
  calc
    _ ≤ ‖G z‖ * ‖z+20‖^6 * M * ‖G z‖⁻¹ := by gcongr;exact hM _ ht
    _ = _ := by field_simp

lemma den (z : ℂ) (hz : -3/2 ≤ z.re) : 1 ≤ ‖z+20‖ := by
  apply le_trans _ (re_le_norm _)
  simp;linarith

lemma stripBound (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hg : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖L z‖ ≤ Real.exp (B * (1 + ‖z‖)^3))
    (M : ℝ) (_hm : 1 ≤ M) (hM : ∀ s : ℂ, s.re = 5/2 → ‖L s‖ ≤ M)
    (hl : ∀ z : ℂ, z.re = -3/2 → ‖L z‖ ≤ M * ‖z+20‖^6)
    (z : ℂ) (ha : -1 ≤ z.re) (hb : z.re ≤ 2) :
    ‖L z‖ ≤ M * ‖z+20‖^6 := by
  let f : ℂ → ℂ := fun w => L w / (w+20)^6
  let S : Set ℂ := re ⁻¹' Ioo (-3/2) (5/2)
  have close : closure S ⊆ re ⁻¹' Icc (-3/2) (5/2) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  have hd : DiffContOnCl ℂ f S := by
    apply DifferentiableOn.diffContOnCl
    apply hL.differentiableOn.div ((differentiable_id.add_const (20:ℂ)).pow 6).differentiableOn
    intro w hw
    exact pow_ne_zero 6 (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (den w (close hw).1)))
  have bd (w : ℂ) (hw : -3/2 ≤ w.re) : ‖f w‖ ≤ ‖L w‖ := by
    unfold f
    rw [norm_div,norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (den w hw))
  have hz := den z (by linarith)
  rw [← div_le_iff₀ (show 0 < ‖z+20‖^6 from pow_pos (by linarith) _),← norm_pow,← norm_div]
  refine PhragmenLindelof.vertical_strip (z := z) (f := f) (a := -3/2) (b := 5/2) hd ?_ ?_ ?_ (by linarith) (by linarith)
  · obtain ⟨B,hB,hg⟩ := hg
    refine ⟨1/2,by linarith [Real.pi_gt_three],B*384,IsBigO.of_bound 1 ?_⟩
    rw [eventually_inf_principal,eventually_comap]
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx w hw hw'
    change |w.im| = x at hw
    subst x
    change -3/2 < w.re ∧ w.re < 5/2 at hw'
    rw [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (bd w hw'.1.le).trans
    apply (hg w).trans
    rw [Real.exp_le_exp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB
    have h1 : 1 + ‖w‖ ≤ 2 * |w.im| := by
      have hr : |w.re| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [norm_le_abs_re_add_abs_im w]
    apply (pow_le_pow_left₀ (by positivity) h1 3).trans
    have hh := Real.pow_div_factorial_le_exp (1/2*|w.im|) (by positivity) 3
    norm_num [Nat.factorial] at hh
    linarith
  · intro w hw
    unfold f
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (den w hw.ge)) _)]
    exact hl _ hw
  · intro w hw
    exact (bd w (by linarith)).trans (hM w hw)
open MeasureTheory
lemma gammaReal (z : ℂ) (h : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral h,Complex.GammaIntegral,Real.Gamma_eq_integral h]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]

lemma baseGamma (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ b → ‖Gammaℝ z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc (1/2) b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply DifferentiableAt.continuousAt (𝕜 := ℝ)
    apply Real.differentiableAt_Gamma
    intro m
    have := hx.1
    exact ne_of_gt (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro z hl hu
  have hh : (z/2).re = z.re/2 := by simp
  have hp : 0 < (z/2).re := by linarith
  rw [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  · exact (gammaReal _ hp).trans ((hC ⟨_,show (z/2).re ∈ Icc (1/2) b from
      ⟨by linarith,by linarith⟩,rfl⟩).trans (le_max_right _ _))
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by rw [neg_div,neg_re];linarith)
lemma decay (k : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ b →
    ‖Gammaℝ z‖ * (1 + |z.im|)^k ≤ C := by
  induction k generalizing b with
  | zero => simpa using baseGamma b
  | succ k ih =>
    obtain ⟨C,hc,hC⟩ := ih (b+2)
    refine ⟨C*(4*π),by positivity,?_⟩
    intro z hz hb
    have hn : z ≠ 0 := by intro e; norm_num [e] at hz
    have h := hC (z+2) (by simp;linarith) (by simp;linarith)
    have hu := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*π)
    rw [Gammaℝ_add_two hn,norm_div,norm_div,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_ofNat,add_im,im_ofNat,add_zero] at hu
    have hs : 1+|z.im| ≤ 2*‖z‖ := by linarith [re_le_norm z,abs_im_le_norm z]
    rw [pow_succ,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
    apply le_trans _ hu
    exact le_of_eq (by field_simp; ring)

lemma decayG : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → z.re ≤ 2 →
    ‖G z‖ * (1+|z.im|)^8 ≤ C := by
  obtain ⟨C,hc,hC⟩ := decay 8 3
  obtain ⟨D,hd,hD⟩ := baseGamma 14
  refine ⟨C*D*D, by positivity,?_⟩
  intro z hl hu
  have h1 := hC (z+1) (by simp;linarith) (by simp;linarith)
  have h2 := hD (z+11) (by simp;linarith) (by simp;linarith)
  have h3 := hD (z+12) (by simp;linarith) (by simp;linarith)
  rw [add_im,one_im,add_zero] at h1
  unfold G
  rw [norm_mul,norm_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul (mul_le_mul h1 h2
    (by positivity) hc) h3 (by positivity) (by positivity))
lemma conclude (L H : ℂ → ℂ) (he : ∀ s, L s = H s * (G s)⁻¹)
    (hf : ∀ s, H (1-s) = H s)
    (M : ℝ) (hm : 1 ≤ M)
    (h : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → ‖L z‖ ≤ M * ‖z+20‖^6) :
    (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹) := by
  let K := M * 22^6
  have hp : 0 ≤ M := by linarith
  have hk : 0 ≤ K := by unfold K; positivity
  have poly (s : ℂ) (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2) :
      ‖L s‖ ≤ K * (1+|s.im|)^6 := by
    have hh : ‖s+20‖ ≤ 22 * (1+|s.im|) := by
      apply (norm_le_abs_re_add_abs_im _).trans
      rw [add_re,re_ofNat,add_im,im_ofNat,add_zero,abs_of_nonneg (by linarith : (0:ℝ) ≤ s.re+20)]
      linarith [abs_nonneg s.im]
    apply (h s h1 h2).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 6) hp).trans_eq
      (by unfold K;ring)
  constructor
  · refine ⟨max K 6, by have := le_max_right K 6;linarith,?_⟩
    intro s h1 h2
    apply (poly s h1 h2).trans
    apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
    norm_num
  · obtain ⟨C,hc,hC⟩ := decayG
    refine ⟨C*K,by positivity,?_⟩
    have aux (s : ℂ) (h1 : 0 < s.re) (h2 : s.re ≤ 2) :
        ‖H s‖ ≤ C*K * (1+s.im^2)⁻¹ := by
      have eq : H s = G s * L s := by
        rw [he s,mul_comm (H s),← mul_assoc,mul_inv_cancel₀ (gpos h1),one_mul]
      rw [eq,norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      have ht : 1+s.im^2 ≤ (1+|s.im|)^2 := by nlinarith [sq_abs s.im,abs_nonneg s.im]
      calc
        _ ≤ ‖G s‖ * (K * (1+|s.im|)^6) * (1+|s.im|)^2 := by
          gcongr;exact poly s (by linarith) h2
        _ = ‖G s‖ * (1+|s.im|)^8 * K := by ring
        _ ≤ C*K := mul_le_mul_of_nonneg_right (hC s h1 h2) hk
    intro s h1 h2
    by_cases hs : 0 < s.re
    · exact aux s hs h2
    simpa [hf] using aux (1-s) (by simp;linarith) (by simp;linarith)

end CV
end

theorem Conjectures.Goldbach.Shimura1975CompletedVerticalDecay : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∀ L H : ℂ → ℂ, Differentiable ℂ L → Differentiable ℂ H →
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) →
      (∀ s : ℂ, H (1-s) = H s) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3)) →
      (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹)) := by
  classical
  intro tau fac G L H hL hH prod hf hg
  let b : ℕ → ℝ := fun p => (tau p : ℝ)^2 / (p:ℝ)^11 - 2
  have hb (p : ℕ) : -2 ≤ b p := by
    unfold b
    have : 0 ≤ (tau p:ℝ)^2 / (p:ℝ)^11 := by positivity
    linarith
  have hfac : ∀ s : ℂ, 1 < s.re → HasProd (CV.factor b s) (L s) := by
    intro s hs
    have eq : CV.factor b s = fac s := by
      funext p
      simp [CV.factor,fac,b]
    rw [eq]
    exact (prod s hs).1
  obtain ⟨M,hm,hM⟩ := CV.right b hb L hL hfac
  have hr : ∀ s : ℂ, 1 < s.re → H s = CV.G s * L s := fun s hs => (prod s hs).2
  have he := CV.extend L H hL hH hr
  have hl := CV.left L H he hr hf M hm hM
  exact CV.conclude L H he hf M hm (CV.stripBound L hL hg M hm hM hl)
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975LogarithmicZeroFreeStrip, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
open Filter Topology Complex
set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.Shimura1975LogarithmicZeroFreeStrip : (by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β)) →
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0)) := by
  intro L hL hn F A hp he
  obtain ⟨C,hC,H⟩ := he
  let G := Function.update (fun s : ℂ => (s-1)*F s) 1 (L 1)
  have dF (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ F s :=
    (differentiableAt_riemannZeta hs).mul (hL s)
  have eqG (s : ℂ) (hs : s ≠ 1) : G =ᶠ[𝓝 s] fun z => (z-1)*F z := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact Function.update_of_ne hz _ _
  have dG (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ G s :=
    (((differentiableAt_id.sub_const (1 : ℂ)).mul (dF s hs))).congr_of_eventuallyEq (eqG s hs)
  have ag : AnalyticAt ℂ G 1 := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using dG z hz
    · simpa only [G, continuousAt_update_same, F, mul_assoc, one_mul] using
        riemannZeta_residue_one.mul ((hL 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have gn : G 1 ≠ 0 := by simpa [G] using hn 1 (by simp)
  let R := fun x : ℝ => -(deriv G x / G x).re
  have cr : ContinuousAt R 1 := by
    have h := (continuous_re.continuousAt.comp (ag.deriv.continuousAt.div ag.continuousAt gn)).neg.tendsto
    exact h.comp (show Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 1) (𝓝 1) by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)))
  let B := |R 1| + 1
  have b : 0 < B := by unfold B; positivity
  obtain ⟨δ,hd,hd'⟩ := Metric.mem_nhds_iff.mp
    (cr.eventually (gt_mem_nhds (show R 1 < B by unfold B; linarith [le_abs_self (R 1)])))
  have pole (x : ℝ) (hx : 1 < x) (hδ : x-1 < δ) : A x ≤ 1/(x-1)+B := by
    have hR : R x < B := hd' (show x ∈ Metric.ball (1 : ℝ) δ by
      rwa [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx)])
    have ne : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
    have nz : F x ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hx.le) (hn _ hx.le)
    have e : deriv G x / G x = ((1/(x-1) : ℝ) : ℂ) + deriv F x / F x := by
      rw [(eqG x ne).deriv_eq, (eqG x ne).eq_of_nhds,
        deriv_fun_mul (c := fun z : ℂ => z-1) (by fun_prop) (dF x ne)]
      simp only [deriv_sub_const, deriv_id'', one_mul, ofReal_div, ofReal_one, ofReal_sub]
      field_simp [sub_ne_zero.mpr ne]
    unfold R at hR
    rw [e, add_re, ofReal_re] at hR
    unfold A
    linarith
  let U := {p : ℝ × ℝ | L (p.1 + p.2 * I) ≠ 0}
  have ou : IsOpen U := isOpen_ne_fun (hL.continuous.comp (by fun_prop)) continuous_const
  obtain ⟨u,v,hu,_,su,sv,uv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ))) (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) ou (by
      intro p h
      apply hn
      simp [show p.1 = 1 from h.1])
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (su (Set.mem_singleton (1 : ℝ))))
  let a := min (min (δ/2) (r/2)) (min (1/8) (1/(32*(B+C))))
  have ha : 0 < a := by unfold a; positivity
  have hab : a * (32*(B+C)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 32*(B+C))).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a/8, by positivity, ?_⟩
  intro s hs hz
  have lt : s.re < 1 := lt_of_not_ge fun h => hn s h hz
  let T := Real.log (12*(1+|s.im|))
  have ht : 1 ≤ T := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9, abs_nonneg s.im])
  have tp : 0 < T := by linarith
  let x := a/T
  have xp : 0 < x := by unfold x; positivity
  have xa : x ≤ a := div_le_self ha.le ht
  have xs : 1 - s.re ≤ x/8 := by
    change 1 - a/8/T ≤ s.re at hs
    unfold x
    rw [div_right_comm] at hs
    linarith
  have xd : x ≤ δ/2 := xa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have xr : x ≤ r/2 := xa.trans ((min_le_left _ _).trans (min_le_right _ _))
  have xm : x ≤ 1/8 := xa.trans ((min_le_right _ _).trans (min_le_left _ _))
  by_cases low : |s.im| ≤ 4
  · have hu' : s.re ∈ u := hr' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr lt)]
      linarith)
    have h : L (s.re + s.im * I) ≠ 0 := uv (a := (s.re,s.im)) ⟨hu', sv (abs_le.mp low)⟩
    exact h (by rwa [re_add_im])
  have hi : 4 ≤ |s.im| := le_of_not_ge low
  have j : 1 < 1+x := by linarith
  have k : 1+x ≤ 9/8 := by linarith
  have h1 := pole _ j (by linarith)
  rw [add_sub_cancel_left] at h1
  have h2 := (H _ _ hi j k).2 s.re (by linarith) lt.le (by rwa [re_add_im])
  have h3 := (H (2*s.im) _ (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith) j k).1
  rw [ofReal_mul, ofReal_ofNat] at h3
  have lg : Real.log (12*(1+|2*s.im|)) ≤ 2*T := by
    unfold T
    rw [two_mul (Real.log _), ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_nonneg s.im]
  have key : 4*(1/(1+x-s.re)) ≤ 3*(1/x)+3*B+6*(C*T) := by
    unfold T
    linarith only [hp _ s.im j,h1,h2,h3,mul_le_mul_of_nonneg_left lg hC.le]
  have cost : 8/9 ≤ 1/(1+x-s.re)*x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1+x-s.re)]
    linarith
  have bx := mul_le_mul_of_nonneg_left xa b.le
  have tx : T*x = a := by unfold x; field_simp
  have aux : C*T*x = C*a := by rw [mul_assoc, tx]
  have fin := mul_le_mul_of_nonneg_right key xp.le
  simp only [add_mul, mul_assoc (3 : ℝ) (1/x) x, one_div_mul_cancel xp.ne'] at fin
  nlinarith only [fin,cost,aux,bx,hab,mul_pos ha b]
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975RamanujanDeltaSymmetricSquare, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
private theorem assembleShimuraDelta : ((by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖H s‖ + ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3))) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I))) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0)) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β))) →
(by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β)) →
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0)) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∀ L H : ℂ → ℂ, Differentiable ℂ L → Differentiable ℂ H →
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) →
      (∀ s : ℂ, H (1-s) = H s) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3)) →
      (∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖L s‖ ≤ B * (1 + |s.im|) ^ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹)) →
(by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹))) := by
  intro quotient positive boundary localEstimate strip decay
  obtain ⟨L, H, hL, hH, hEuler, hsym, hgrowth⟩ := quotient
  have hprod := fun s hs => (hEuler s hs).1
  obtain ⟨B, hB, hbound⟩ := hgrowth
  have hLbound := fun s => le_trans (le_add_of_nonneg_left (norm_nonneg (H s))) (hbound s)
  obtain ⟨hpoly, hdecay⟩ := decay L H hL hH hEuler hsym
    ⟨B, hB, hLbound⟩
  have hpos := (positive L hprod).2
  have hboundary := boundary L hL hprod hpos
  have hlocal := localEstimate L hL hprod hpoly
  obtain ⟨c,hc, hstrip⟩ := strip L hL hboundary hpos hlocal
  exact ⟨L,H,hL,hH,hEuler,hsym,⟨c,hc,hstrip⟩,hdecay⟩

theorem Conjectures.Goldbach.Shimura1975RamanujanDeltaSymmetricSquare : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
        ‖H s‖ ≤ B * (1 + s.im^2)⁻¹)) :=
  assembleShimuraDelta
    Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
    Conjectures.Goldbach.Shimura1975PositiveLogDerivative
    Conjectures.Goldbach.Shimura1975BoundaryNonvanishing
    Conjectures.Goldbach.Shimura1975LocalZeroContribution
    Conjectures.Goldbach.Shimura1975LogarithmicZeroFreeStrip
    Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
end SignedDelta
