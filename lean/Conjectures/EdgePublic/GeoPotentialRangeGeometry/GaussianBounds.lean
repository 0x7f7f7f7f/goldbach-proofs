import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core

/-!
Integrability for the two response convolutions. At infinity a negative power
parameter contributes growth of order -s, canceling the s in the response bound.
For the logarithm we spend one power at each end, valid in dimension at least two.
-/

noncomputable section

open MeasureTheory Metric

namespace PotentialRange
namespace ResponseInt

variable {d : ℕ} {s h t : ℝ}

private def growth (s : ℝ) := if s = 0 then 1 else max (-s) 0
private def singular (s : ℝ) := if s = 0 then 1 else s

private theorem growth_nn (s : ℝ) : 0 ≤ growth s := by
  unfold growth
  split
  · exact zero_le_one
  · exact le_max_right _ _

private theorem growth_lt (hd : 2 ≤ d) (hsd : s < (d : ℝ)) :
    -2*(d:ℝ)+s+growth s < -(d:ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold growth
  split
  · linarith
  · rcases le_total (-s) 0 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith

private theorem singular_lt (hd : 2 ≤ d) (hsd : s < (d : ℝ)) : singular s < (d:ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold singular
  split <;> linarith

private theorem kernel_power (hs : s ≠ 0) (ht : 0 ≤ t) : |kernel s t| = t^(-s) := by
  simp only [kernel, hs, ite_false]
  split <;> simp [abs_of_nonneg (Real.rpow_nonneg ht (-s))]

private theorem kernel_large (s : ℝ) (ht : 1 ≤ t) : |kernel s t| ≤ t ^ growth s := by
  by_cases hs : s = 0
  · subst s
    simp only [growth, kernel, lt_self_iff_false, ite_false, ite_true, abs_neg,
      abs_of_nonneg (Real.log_nonneg ht), Real.rpow_one]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)]
  · rw [kernel_power hs (zero_le_one.trans ht), growth, ite_eq_right hs]
    exact Real.rpow_le_rpow_of_exponent_le ht (le_max_left _ _)

private theorem kernel_small (s : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    |kernel s t| ≤ t ^ (-singular s) := by
  by_cases hs : s = 0
  · subst s
    simp only [singular, kernel, lt_self_iff_false, ite_false, ite_true, abs_neg,
      abs_of_nonpos (Real.log_nonpos ht.le ht'), Real.rpow_neg_one]
    rw [← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht)]
  · rw [kernel_power hs ht.le, singular, ite_eq_right hs]

private theorem integrable_power {e : ℝ} (he : e < -(d:ℝ)) :
    Integrable (fun z : Flat d => (1+‖z‖)^e) := by
  have h : (Module.finrank ℝ (Flat d) : ℝ) < -e := by
    rw [finrank_euclideanSpace_fin]
    linarith
  simpa only [neg_neg] using (integrable_one_add_norm (μ := volume) h)

private theorem bias_low (h : ℝ) (z : Flat d) : 1 ≤ bias h z := by
  unfold bias
  apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg ‖z‖)]

private theorem bias_high (hh : 0 < h) (z : Flat d) : bias h z ≤ (1+h)*(1+‖z‖) := by
  have h1 : bias h z ≤ 1+h*‖z‖ := by
    unfold bias
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hh.le (norm_nonneg z), sq_nonneg (h*‖z‖)]
  linarith [norm_nonneg z]

private theorem bias_tail (hh : 0 < h) (z : Flat d) :
    (1 + 2/h)⁻¹ * (1+‖z‖) ≤ bias h z := by
  have hn : h * ‖z‖ / 2 ≤ bias h z := by
    unfold bias
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hn' : ‖z‖ ≤ 2/h * bias h z := by
    field_simp
    linarith
  rw [inv_mul_le_iff₀ (by positivity), add_mul, one_mul]
  exact add_le_add (bias_low h z) hn'

private theorem rho_integrable (hsd : s < (d : ℝ)) (hh : 0 < h) :
    Integrable (frRho s h : Flat d → ℝ) := by
  have he : s - 2*(d : ℝ) < -(d : ℝ) := by linarith
  refine ((integrable_power he).const_mul ((1+2/h)⁻¹ ^ (s-2*(d:ℝ)))).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · unfold frRho bias
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, frRho,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (bias_low h z)) _),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (bias_tail hh z)
      (he.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _)))

private theorem kernel_meas (s : ℝ) : Measurable (kernel s) := by
  unfold kernel
  split_ifs <;> fun_prop

private theorem meas {χ : Window d} (decay : Decay s χ) (j : ℕ) (v : Flat d)
    {g : Flat d → ℝ} (hg : Measurable g) :
    Measurable (fun z => χ.A s j (v-z) * kernel s (g z)) :=
  ((decay.contA j).measurable.comp (measurable_const.sub measurable_id)).mul
    ((kernel_meas s).comp hg)

private theorem shifted (v z : Flat d) :
    1 + ‖z‖ ≤ (1+‖v‖)*(1+‖v-z‖) := by
  have h := norm_sub_le v (v-z)
  rw [sub_sub_cancel] at h
  nlinarith only [h, mul_nonneg (norm_nonneg v) (norm_nonneg (v-z))]

private theorem far_integrable (hd : 2 ≤ d) (hsd : s < (d:ℝ)) {χ : Window d}
    (decay : Decay s χ) (j : ℕ) (v : Flat d) {S : Set (Flat d)} (hS : MeasurableSet S)
    {g : Flat d → ℝ} (hg : Measurable g) (hg1 : ∀ z ∈ S, 1 ≤ g z)
    {D : ℝ} (hD : 0 < D) (hg2 : ∀ z, g z ≤ D * (1+‖z‖)) :
    IntegrableOn (fun z => χ.A s j (v-z) * kernel s (g z)) S := by
  obtain ⟨C, hC, hA⟩ := decay.boundA j
  let L := D * (1+‖v‖)
  have hL : 0 < L := by unfold L; positivity
  have hi := ((integrable_power (growth_lt hd hsd)).comp_sub_left v).const_mul (C * L^growth s)
  refine Integrable.mono' hi.integrableOn (meas decay j v hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  have hzt : g z ≤ L * (1+‖v-z‖) := by
    unfold L
    rw [mul_assoc]
    exact (hg2 z).trans (mul_le_mul_of_nonneg_left (shifted v z) hD.le)
  have hk := (kernel_large s (hg1 z hz)).trans (Real.rpow_le_rpow
    (zero_le_one.trans (hg1 z hz)) hzt (growth_nn s))
  rw [Real.mul_rpow hL.le (by positivity)] at hk
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (C * frWeight s (v-z)) * (L^growth s * (1+‖v-z‖)^growth s) :=
      mul_le_mul (hA _) hk (abs_nonneg _) (le_trans (abs_nonneg _) (hA _))
    _ = C * L^growth s * (1+‖v-z‖)^(-2*(d:ℝ)+s+growth s) := by
      rw [frWeight, Real.rpow_add (by positivity) (-2*(d:ℝ)+s) (growth s)]
      ring

private theorem near_integrable (hd : 2 ≤ d) (hsd : s < (d:ℝ)) {χ : Window d}
    (decay : Decay s χ) (j : ℕ) (v : Flat d) :
    IntegrableOn (fun z => χ.A s j (v-z) * kernel s ‖z‖) (ball 0 1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hA⟩ := decay.boundA j
  refine integrableOn_ball_of_norm_le_rpow (C := C) (α := singular s) ?_ ?_ ?_
    (meas decay j v measurable_norm).aestronglyMeasurable
  · rw [finrank_euclideanSpace_fin]
    omega
  · rw [finrank_euclideanSpace_fin]
    exact singular_lt hd hsd
  · filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne 0)] with z hz hz0
    have hs : -2 * (d:ℝ) + s ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hw : frWeight s (v-z) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _)) hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hA _).trans (mul_le_of_le_one_right hC.le hw))
      (kernel_small s (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz).le)
      (abs_nonneg _) hC.le

end ResponseInt

open ResponseInt in
theorem response_integrable {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (_hs : -2 < s) (hsd : s < (d:ℝ))
    (χ : Window d) (decay : Decay s χ) (j : ℕ) (v : Flat d) :
    Integrable (fun z => χ.A s j (v-z) * frKernel s z) ∧
    ∀ h : ℝ, 0 < h → Integrable (fun z => χ.A s j (v-z) * frBack s h z) ∧
      Integrable (frRho s h : Flat d → ℝ) := by
  constructor
  · rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : Flat d) 1), integrableOn_union]
    refine ⟨near_integrable hd hsd decay j v, far_integrable hd hsd decay j v
      measurableSet_ball.compl measurable_norm ?_ zero_lt_one ?_⟩
    · intro z hz
      exact le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h)
    · intro z
      rw [one_mul]
      exact le_add_of_nonneg_left zero_le_one
  · intro h hh
    refine ⟨integrableOn_univ.mp (far_integrable hd hsd decay j v MeasurableSet.univ
      (g := bias h) ?_ (fun z _ => bias_low h z) (by positivity) (bias_high hh)),
      rho_integrable hsd hh⟩
    unfold bias
    fun_prop

end PotentialRange

end

/-!
A Gaussian integral for the kernel difference. Integrating first over the
scale between 1 and r² keeps the cancellation at zero for every s > -2.
-/

noncomputable section
open MeasureTheory Set
namespace PotentialRange

private theorem kg_integrable {q R : ℝ} (hq : -1 < q) (hR : 0 < R) :
    Integrable (Function.uncurry (fun u t : ℝ => t ^ q * Real.exp (-(u * t))))
      ((volume.restrict (uIoc 1 R)).prod (volume.restrict (Ioi 0))) := by
  have hm : 0 < min 1 R := lt_min zero_lt_one hR
  have hmin : Integrable (fun t : ℝ => t ^ q * Real.exp (-(min 1 R * t)))
      (volume.restrict (Ioi 0)) := by
    simpa only [Real.rpow_one, neg_mul, IntegrableOn] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hq (zero_lt_one : (0 : ℝ) < 1) hm
  let : IsFiniteMeasure (volume.restrict (uIoc 1 R)) := by
    unfold uIoc
    infer_instance
  refine (hmin.comp_snd (volume.restrict (uIoc 1 R))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop
  · rw [Measure.prod_restrict]
    filter_upwards [self_mem_ae_restrict (measurableSet_uIoc.prod measurableSet_Ioi)] with z hz
    have ht : 0 < z.2 := hz.2
    have hu : min 1 R < z.1 := hz.1.1
    have htq := Real.rpow_nonneg ht.le q
    change ‖z.2 ^ q * Real.exp (-(z.1 * z.2))‖ ≤ z.2 ^ q * Real.exp (-(min 1 R * z.2))
    rw [Real.norm_of_nonneg (mul_nonneg htq (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hu.le ht.le))) htq

private theorem kg_scale {q R t : ℝ} (ht : 0 < t) :
    (∫ u in (1 : ℝ)..R, t ^ q * Real.exp (-(u * t))) =
      -(t ^ (q - 1) * (Real.exp (-(R * t)) - Real.exp (-t))) := by
  have h : (∫ u in (1 : ℝ)..R, Real.exp (-(u * t))) =
      (-t)⁻¹ * (Real.exp (-(R * t)) - Real.exp (-t)) := by
    simpa only [mul_neg, one_mul, smul_eq_mul, integral_exp] using
      intervalIntegral.integral_comp_mul_right (a := 1) (b := R) Real.exp (neg_ne_zero.mpr ht.ne')
  rw [intervalIntegral.integral_const_mul, h, Real.rpow_sub_one ht.ne', inv_neg]
  ring

private theorem kg_identity {q R : ℝ} (hq : -1 < q) (hR : 0 < R) :
    let f := fun t : ℝ => t ^ (q - 1) * (Real.exp (-(R * t)) - Real.exp (-t))
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi 0, f t) = -(∫ u in (1 : ℝ)..R, u ^ (-(q + 1))) * Real.Gamma (q + 1) := by
  intro f
  let g := fun u t : ℝ => t ^ q * Real.exp (-(u * t))
  have h := kg_integrable hq hR
  have he : (fun t => ∫ u in (1 : ℝ)..R, g u t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => -f t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact kg_scale (q := q) (R := R) ht
  constructor
  · apply integrable_fun_neg_iff.mp
    refine Integrable.congr ?_ he
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
    exact h.integral_prod_right.const_mul _
  · have hl : (∫ u in (1 : ℝ)..R, ∫ t in Ioi 0, g u t) =
        ∫ u in (1 : ℝ)..R, u ^ (-(q + 1)) * Real.Gamma (q + 1) := by
      refine intervalIntegral.integral_congr ?_
      intro u hu
      have hu' : 0 < u := lt_of_lt_of_le (lt_min zero_lt_one hR) hu.1
      simpa only [g, add_sub_cancel_right, one_div, Real.rpow_neg_eq_inv_rpow] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < q + 1 by linarith) hu'
    have hswap := intervalIntegral_integral_swap (f := g) h
    rw [hl, intervalIntegral.integral_mul_const, integral_congr_ae he, integral_neg] at hswap
    rw [neg_mul, hswap, neg_neg]

/-- The same positive scale works for all strictly positive radii, including both
sides of the reference radius 1 and the logarithmic kernel at s = 0. -/
theorem kernel_gamma {s : ℝ} (hs : -2 < s) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r →
      let f := fun t : ℝ => t ^ (s / 2 - 1) * (Real.exp (-(r ^ 2 * t)) - Real.exp (-t))
      IntegrableOn f (Ioi 0) ∧ kernel s r - kernel s 1 = a * ∫ t in Ioi 0, f t := by
  have hq : -1 < s / 2 := by linarith
  have hΓ := Real.Gamma_pos_of_pos (show 0 < s / 2 + 1 by linarith)
  refine ⟨(if s = 0 then 1 / 2 else |s / 2|) / Real.Gamma (s / 2 + 1), ?_, ?_⟩
  · apply div_pos _ hΓ
    split
    · norm_num
    · exact abs_pos.mpr (div_ne_zero (by assumption) (by norm_num))
  intro r hr f
  have hR : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨hf, he⟩ := kg_identity hq hR
  refine ⟨hf, ?_⟩
  unfold f
  rw [he, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hΓ.ne']
  by_cases hzero : s = 0
  · subst s
    simp only [kernel, lt_self_iff_false, ↓reduceIte, Real.log_one, zero_div, zero_add,
      Real.rpow_neg_one, integral_inv_of_pos zero_lt_one hR, div_one,
      Real.log_pow, Nat.cast_ofNat]
    ring
  have hpow : (r ^ 2) ^ (-(s / 2)) = r ^ (-s) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le, show 2 * -(s / 2) = -s by ring]
  have hne : -(s / 2 + 1) ≠ -1 := by
    intro heq
    exact hzero (by linarith)
  rw [integral_rpow (Or.inr ⟨hne, notMem_uIcc_of_lt zero_lt_one hR⟩),
    show -(s / 2 + 1) + 1 = -(s / 2) by ring, hpow, Real.one_rpow, ite_eq_right hzero]
  rcases lt_or_gt_of_ne hzero with hneg | hpos
  · rw [abs_of_neg (by linarith : s / 2 < 0)]
    simp only [kernel, ite_eq_right hneg.not_gt, ite_eq_right hzero, Real.one_rpow]
    field_simp
    ring
  · rw [abs_of_pos (by linarith : 0 < s / 2)]
    simp only [kernel, ite_eq_left hpos, Real.one_rpow]
    field_simp

end PotentialRange
end

/-!
The dyadic estimate uses one difference of two nested windows. At radius
at least two, a weighted norm plus a reciprocal error decreases on doubling.
This avoids summing a two-sided sequence of Fourier transforms.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff SchwartzMap
namespace PotentialRange
namespace WindowDecay
variable {d : ℕ}

theorem cut_smooth (χ : Window d) (R : ℝ) :
    ContDiff ℝ ∞ (χ.cut R) :=
  χ.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Flat d => R⁻¹ • z))

theorem cut_vanish (χ : Window d) {R : ℝ} (hR : 0 < R)
    (ξ : Flat d) (hξ : 2*R ≤ ‖ξ‖) : χ.cut R ξ = 0 := by
  apply χ.outer
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    inv_mul_eq_div, le_div_iff₀ hR]
  exact hξ

theorem inv_cont {g : Flat d → ℂ} (hg : Integrable g) : Continuous (𝓕⁻ g) := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  change Continuous (fun z => 𝓕⁻ g z)
  simp_rw [Real.fourierInv_eq_fourier_neg]
  exact hc.comp continuous_neg

theorem inv_mass {g : Flat d → ℂ} (hc : Continuous g) (hg : Integrable g)
    (hi : Integrable (𝓕⁻ g)) :
    (∫ z, (𝓕⁻ g z).re) = (g 0).re := by
  have hf : Integrable (𝓕 g) := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hi.comp_neg
  have h := congrFun (hc.fourier_fourierInv_eq hg hf) 0
  simp [Real.fourier_eq] at h
  exact (integral_re hi).trans (congrArg Complex.re h)

theorem inv_scale (g : Flat d → ℂ) {R : ℝ} (hR : 0 < R) (z : Flat d) :
    𝓕⁻ (fun ξ => g (R⁻¹ • ξ)) z = R^d • 𝓕⁻ g (R • z) := by
  have hd : Module.finrank ℝ (Flat d) = d := by simp [Flat]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  conv_rhs => lhs; rw [← hd]
  rw [← Measure.integral_comp_inv_smul_of_nonneg volume _ hR.le]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_smul_left, mul_inv_cancel_left₀ hR.ne']

theorem inv_sub {g f : Flat d → ℂ} (hg : Integrable g) (hf : Integrable f) (z : Flat d) :
    𝓕⁻ (g - f) z = 𝓕⁻ g z - 𝓕⁻ f z := by
  simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Pi.sub_apply, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff _).mpr hg)
    ((Real.fourierIntegral_convergent_iff _).mpr hf)

theorem inv_rapid {g : Flat d → ℂ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z, (1+‖z‖)^k * ‖𝓕⁻ g z‖ ≤ C := by
  let f := hc.toSchwartzMap hs
  let M := (2 : ℝ) ^ k *
    (Finset.Iic ((k, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕⁻ f)
  refine ⟨1 + |M|, by positivity, fun z => ?_⟩
  have h : (1+‖z‖)^k * ‖𝓕⁻ f z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
        (le_refl k) (le_refl 0) (𝓕⁻ f) z
  rw [SchwartzMap.fourierInv_coe] at h
  exact h.trans ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))

/-- The full complex multiplier at an arbitrary positive frequency scale. -/
def mult (χ : Window d) (α R : ℝ) (ξ : Flat d) : ℂ :=
  ((‖ξ‖^α * (χ.cut R ξ)^(d+4) : ℝ) : ℂ)

theorem mult_cont (χ : Window d) {α : ℝ} (hα : 0 ≤ α) (R : ℝ) :
    Continuous (mult χ α R) :=
  Complex.continuous_ofReal.comp
    ((continuous_norm.rpow_const (p := α) (fun _ => Or.inr hα)).mul
      ((cut_smooth χ R).continuous.pow _))

theorem mult_compact (χ : Window d) (α : ℝ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (mult χ α R) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : Flat d) (2*R))
    Metric.isClosed_closedBall
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  simp [mult, cut_vanish χ hR ξ hξ.le]

theorem mult_int (χ : Window d) {α R : ℝ} (hα : 0 ≤ α) (hR : 0 < R) :
    Integrable (mult χ α R) :=
  (mult_cont χ hα R).integrable_of_hasCompactSupport (mult_compact χ α hR)

theorem inv_mult_scale (χ : Window d) (α : ℝ) {R : ℝ} (hR : 0 < R) (z : Flat d) :
    𝓕⁻ (mult χ α R) z = R^((d:ℝ)+α) • 𝓕⁻ (mult χ α 1) (R • z) := by
  rw [Real.rpow_add hR, Real.rpow_natCast, mul_comm (R^d), mul_smul,
    ← inv_scale _ hR, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [smul_comm (R^α)]
  congr 1
  have h : R^α * ‖R⁻¹ • ξ‖^α = ‖ξ‖^α := by
    rw [← Real.mul_rpow hR.le (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), mul_inv_cancel_left₀ hR.ne']
  simp only [mult, Window.cut, inv_one, one_smul, Complex.real_smul,
    ← Complex.ofReal_mul, ← mul_assoc, h]

/-- The difference is smooth even though its two terms need not be smooth at zero. -/
theorem annulus_smooth (χ : Window d) (α : ℝ) :
    ContDiff ℝ ∞ (mult χ α 1 - mult χ α (2:ℝ)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h : ξ = 0
  · subst ξ
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ))) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Flat d) (show (0:ℝ) < 1/2 by norm_num)]
      with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have h1 : χ.cut 1 v = 1 := by simpa [Window.cut] using χ.inner v (by linarith)
    have h2 : χ.cut (2:ℝ)⁻¹ v = 1 := by
      apply χ.inner
      rw [inv_inv, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    simp [mult, h1, h2]
  have hm (R : ℝ) : ContDiffAt ℝ ∞ (mult χ α R) ξ := by
    have hn : ContDiffAt ℝ ∞ (fun v : Flat d => ‖v‖^α) ξ :=
      (contDiffAt_norm ℝ h).rpow_const_of_ne (norm_ne_zero_iff.mpr h)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      (hn.mul ((cut_smooth χ R).pow _).contDiffAt)
  exact (hm _).sub (hm _)

/-- A single dyadic difference gains one power of decay. -/
theorem annulus_estimate (χ : Window d) {α : ℝ} (hα : 0 ≤ α) :
    let β := (d:ℝ) + α
    let A := 𝓕⁻ (mult χ α 1)
    ∃ D : ℝ, 0 < D ∧ ∀ z, 1 ≤ ‖z‖ →
      ‖z‖^β * ‖A z - (2:ℝ)⁻¹^β • A ((2:ℝ)⁻¹ • z)‖ ≤ D / ‖z‖ := by
  intro β A
  obtain ⟨k,hk⟩ := exists_nat_gt (β + 1)
  have hhalf : 0 < (2 : ℝ)⁻¹ := by norm_num
  obtain ⟨D, hD, hb⟩ := inv_rapid (annulus_smooth χ α)
    ((mult_compact χ α zero_lt_one).sub (mult_compact χ α hhalf)) k
  refine ⟨D, hD, fun z hz => ?_⟩
  have h := hb z
  rw [inv_sub (mult_int χ hα zero_lt_one) (mult_int χ hα hhalf),
    inv_mult_scale χ α hhalf] at h
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hpow : ‖z‖^β * ‖z‖ ≤ (1+‖z‖)^k := by
    rw [← Real.rpow_add_one hp.ne', ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hz hk.le).trans
      (Real.rpow_le_rpow hp.le (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [le_div_iff₀ hp, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h

/-- If the error in dyadic homogeneity gains one power, then the weighted
norm plus D/r decreases under doubling outside the unit ball. -/
theorem dyadic_bound (A : Flat d → ℂ) {β M D : ℝ}
    (hβ : 0 ≤ β) (hM : 0 < M) (hD : 0 < D) (hb : ∀ z, ‖A z‖ ≤ M)
    (hs : ∀ z, 1 ≤ ‖z‖ →
      ‖z‖^β * ‖A z - (2:ℝ)⁻¹^β • A ((2:ℝ)⁻¹ • z)‖ ≤ D / ‖z‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, 1 ≤ ‖z‖ → ‖z‖^β * ‖A z‖ ≤ C := by
  let C := (2:ℝ)^β * M + D
  have hbase (z : Flat d) (hz : 1 ≤ ‖z‖) (ht : ‖z‖ ≤ 2) :
      ‖z‖^β * ‖A z‖ + D / ‖z‖ ≤ C := by
    exact add_le_add (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) ht hβ) (hb z)
      (norm_nonneg _) (by positivity)) (div_le_self hD.le hz)
  have hstep (z : Flat d) (hz : 2 ≤ ‖z‖) :
      let y := (2:ℝ)⁻¹ • z
      ‖z‖^β * ‖A z‖ + D / ‖z‖ ≤ ‖y‖^β * ‖A y‖ + D / ‖y‖ := by
    intro y
    have hy : ‖y‖ = (2:ℝ)⁻¹ * ‖z‖ := by
      unfold y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    have hdiff := (mul_le_mul_of_nonneg_left
      (norm_sub_norm_le (A z) ((2:ℝ)⁻¹^β • A y)) (Real.rpow_nonneg (norm_nonneg z) β)).trans
        (hs z (by linarith))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹^β)] at hdiff
    rw [hy, Real.mul_rpow (by norm_num) (norm_nonneg z),
      show D / ((2:ℝ)⁻¹ * ‖z‖) = 2 * (D / ‖z‖) by ring]
    linarith only [hdiff]
  have main (n : ℕ) (z : Flat d) (hz : 1 ≤ ‖z‖) (ht : ‖z‖ ≤ (2:ℝ)^n) :
      ‖z‖^β * ‖A z‖ + D / ‖z‖ ≤ C := by
    induction n generalizing z with
    | zero => exact hbase z hz (by simpa using ht.trans (by norm_num : (2:ℝ)^0 ≤ 2))
    | succ n ih =>
      rcases le_or_gt ‖z‖ 2 with h | h
      · exact hbase z hz h
      refine (hstep z h.le).trans (ih _ ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
        linarith only [h]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
        rw [pow_succ] at ht
        linarith only [ht]
  refine ⟨C, by unfold C; positivity, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z‖ (by norm_num : (1:ℝ) < 2)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ D / ‖z‖)).trans (main n z hz hn.le)

theorem inv_bdd (g : Flat d → ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, ‖𝓕⁻ g z‖ ≤ M := by
  refine ⟨1 + ∫ ξ, ‖g ξ‖, by positivity, fun z => ?_⟩
  rw [Real.fourierInv_eq_fourier_neg]
  exact (Real.norm_fourier_le_integral_norm g (-z)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem tail (χ : Window d) {α : ℝ} (hα : 0 ≤ α) :
    let β := (d:ℝ) + α
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z, 1 ≤ ‖z‖ →
      ‖𝓕⁻ (mult χ α R) z‖ ≤ C * (1+‖z‖)^(-β) := by
  intro β
  have hβ : 0 ≤ β := add_nonneg (Nat.cast_nonneg _) hα
  obtain ⟨M, hM, hm⟩ := inv_bdd (mult χ α 1)
  obtain ⟨D, hD, hd⟩ := annulus_estimate χ hα
  obtain ⟨C, hC, hc⟩ := dyadic_bound _ hβ hM hD hm hd
  refine ⟨(2:ℝ)^β * C, by positivity, fun R hR z hz => ?_⟩
  have hp := zero_lt_one.trans_le hR
  have hr : ‖R • z‖ = R * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  have h := hc (R • z) (by rw [hr]; exact one_le_mul_of_one_le_of_one_le hR hz)
  rw [hr, Real.mul_rpow hp.le (norm_nonneg z)] at h
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mult_scale χ α hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1+‖z‖)^β ≤ (2:ℝ)^β * ‖z‖^β := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg z)]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hz]) hβ
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
    (by convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^β) using 1; ring)

theorem full_bound (g : Flat d → ℂ) {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 < C)
    (ht : ∀ z, 1 ≤ ‖z‖ → ‖𝓕⁻ g z‖ ≤ C * (1+‖z‖)^(-β)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z, ‖𝓕⁻ g z‖ ≤ K * (1+‖z‖)^(-β) := by
  obtain ⟨M, hM, hm⟩ := inv_bdd g
  refine ⟨max C (M * (2:ℝ)^β), lt_of_lt_of_le hC (le_max_left _ _), fun z => ?_⟩
  rcases le_or_gt 1 ‖z‖ with h | h
  · exact (ht z h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul (hm z) (Real.rpow_le_rpow (by positivity) (by linarith only [h]) hβ)
    (by positivity) hM.le).trans (le_max_right _ _)

theorem inv_int {g : Flat d → ℂ} {β C : ℝ} (hβ : (d:ℝ) < β) (hg : Integrable g)
    (hb : ∀ z, ‖𝓕⁻ g z‖ ≤ C * (1+‖z‖)^(-β)) : Integrable (𝓕⁻ g) := by
  have h : Integrable (fun z : Flat d => (1+‖z‖)^(-β)) := by
    apply integrable_one_add_norm
    simpa [Flat] using hβ
  exact (h.const_mul C).mono' (inv_cont hg).aestronglyMeasurable (ae_of_all _ hb)

theorem zero_smooth (χ : Window d) (R : ℝ) : ContDiff ℝ ∞ (mult χ 0 R) := by
  unfold mult
  simp only [Real.rpow_zero, one_mul]
  exact Complex.ofRealCLM.contDiff.comp ((cut_smooth χ R).pow _)

theorem zero_integrable (χ : Window d) {R : ℝ} (hR : 0 < R) :
    Integrable (𝓕⁻ (mult χ 0 R)) := by
  let f := (mult_compact χ 0 hR).toSchwartzMap (zero_smooth χ R)
  have h : Integrable (fun z => 𝓕⁻ f z) := (𝓕⁻ f).integrable
  rw [SchwartzMap.fourierInv_coe] at h
  exact h

theorem j_eq (χ : Window d) (j : ℕ) :
    χ.J j = fun z => (𝓕⁻ (mult χ 0 ((2:ℝ)^j)) z).re := by
  unfold Window.J mult Window.low
  simp only [Real.rpow_zero, one_mul]

theorem j_bound (χ : Window d) :
    ∃ C : ℝ, 0 < C ∧ ∀ j z, |χ.J j z| ≤ C * frEnv j z := by
  obtain ⟨C, hC, hc⟩ := inv_rapid (zero_smooth χ 1)
    (mult_compact χ 0 zero_lt_one) (4*d+10)
  refine ⟨C, hC, fun j z => ?_⟩
  have hp : 0 < (2:ℝ)^j := by positivity
  rw [j_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [inv_mult_scale χ 0 hp, add_zero, Real.rpow_natCast, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hp d), frEnv, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h := hc ((2:ℝ)^j • z)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h
  convert mul_le_mul_of_nonneg_right h (pow_nonneg hp.le d) using 1
  ring

theorem low_eq (χ : Window d) (j : ℕ) :
    (fun ξ => (χ.low j ξ : ℂ)) = mult χ 0 ((2:ℝ)^j) := by
  funext ξ
  simp [mult, Window.low]

theorem low_cont (χ : Window d) (j : ℕ) : Continuous (χ.low j) :=
  (cut_smooth χ _).continuous.pow _

theorem low_int (χ : Window d) (j : ℕ) : Integrable (χ.low j) := by
  have h : Integrable (fun ξ => (χ.low j ξ : ℂ)) := by
    rw [low_eq]
    exact mult_int χ le_rfl (by positivity)
  exact h.re

theorem inv_low_int (χ : Window d) (j : ℕ) :
    Integrable (𝓕⁻ (fun ξ => (χ.low j ξ : ℂ))) := by
  rw [low_eq]
  exact zero_integrable χ (by positivity)

variable {s : ℝ}

theorem symbol_cont (hsd : s < (d:ℝ)) (χ : Window d) (j : ℕ) :
    Continuous (χ.symbol s j) :=
  Complex.continuous_re.comp (mult_cont χ (sub_pos.mpr hsd).le ((2:ℝ)^j))

theorem symbol_int (hsd : s < (d:ℝ)) (χ : Window d) (j : ℕ) :
    Integrable (χ.symbol s j) :=
  (mult_int χ (sub_pos.mpr hsd).le (by positivity : 0 < (2:ℝ)^j)).re

theorem inv_symbol_int (hsd : s < (d:ℝ)) (χ : Window d) (j : ℕ) :
    Integrable (𝓕⁻ (fun ξ => (χ.symbol s j ξ : ℂ))) := by
  have hα := sub_pos.mpr hsd
  have hβ := lt_add_of_pos_right (d:ℝ) hα
  have hR : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  obtain ⟨C, hC, hc⟩ := tail χ hα.le
  obtain ⟨K, _, hk⟩ := full_bound (mult χ ((d:ℝ)-s) ((2:ℝ)^j))
    ((Nat.cast_nonneg d).trans hβ.le) hC (hc _ hR)
  exact inv_int hβ (mult_int χ hα.le (by positivity)) hk

end WindowDecay
open WindowDecay

/-- Decay only uses the upper restriction on the exponent. -/
theorem decay_of_lt {d : ℕ} {s : ℝ} (hsd : s < (d:ℝ)) (χ : Window d) : Decay s χ := by
  let α := (d:ℝ) - s
  let β := (d:ℝ) + α
  have hα : 0 < α := sub_pos.mpr hsd
  have hβ : (d:ℝ) < β := lt_add_of_pos_right _ hα
  have he : -2 * (d:ℝ) + s = -β := by unfold β α; ring
  obtain ⟨C, hC, hc⟩ := tail χ hα.le
  have hR (j : ℕ) : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hpos (j : ℕ) : 0 < (2:ℝ)^j := zero_lt_one.trans_le (hR j)
  have hb (j : ℕ) := full_bound (mult χ α ((2:ℝ)^j))
    ((Nat.cast_nonneg d).trans hβ.le) hC (hc _ (hR j))
  have hi (j : ℕ) : Integrable (𝓕⁻ (mult χ α ((2:ℝ)^j))) := inv_symbol_int hsd χ j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, j_bound χ, ?_, ?_⟩
  · intro j
    rw [j_eq]
    exact Complex.continuous_re.comp (inv_cont (mult_int χ le_rfl (hpos j)))
  · intro j
    exact Complex.continuous_re.comp (inv_cont (mult_int χ hα.le (hpos j)))
  · intro j
    rw [j_eq]
    exact (zero_integrable χ (hpos j)).re
  · intro j
    exact (hi j).re
  · intro j
    rw [j_eq, inv_mass (mult_cont χ le_rfl _) (mult_int χ le_rfl (hpos j))
      (zero_integrable χ (hpos j))]
    simp [mult, Window.cut, χ.inner 0 (by simp)]
  · intro j
    change (∫ z, (𝓕⁻ (mult χ α ((2:ℝ)^j)) z).re) = 0
    rw [inv_mass (mult_cont χ hα.le _) (mult_int χ hα.le (hpos j)) (hi j)]
    simp [mult, Real.zero_rpow hα.ne']
  · intro j
    obtain ⟨K,hK,hk⟩ := hb j
    refine ⟨K,hK,fun z => ?_⟩
    rw [frWeight, he]
    exact (Complex.abs_re_le_norm _).trans (hk z)
  · refine ⟨C,hC,fun j z hz => ?_⟩
    rw [frWeight, he]
    exact (Complex.abs_re_le_norm _).trans (hc _ (hR j) z hz)

theorem decay_general {d : ℕ} {s : ℝ} (_hd : 2 ≤ d) (_hs : -2 < s)
    (hsd : s < (d:ℝ)) (χ : Window d) : Decay s χ :=
  decay_of_lt hsd χ

end PotentialRange
end

noncomputable section
open MeasureTheory Set
namespace PotentialRange.GaussianPair

def tail (a b u t : ℝ) := t ^ (a - 1) * Real.exp (-(b * t)) * Real.exp (-u / t)

/-- The reciprocal substitution t ↦ u / t interchanges the two exponential weights. -/
theorem flip_tail (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), tail (-a) b u t) =
      (1 / u) ^ a * ∫ t in Ioi (0 : ℝ), tail a 1 (b * u) t := by
  have hscale := integral_comp_mul_left_Ioi' (tail (-a) b u) 0 hu
  rw [mul_zero, smul_eq_mul] at hscale
  have hinv : (∫ t in Ioi (0 : ℝ), tail (-a) b u (u * t)) =
      u ^ (-a - 1) * ∫ t in Ioi (0 : ℝ), tail a 1 (b * u) t := by
    rw [← integral_comp_rpow_Ioi _ (show (-1 : ℝ) ≠ 0 by norm_num), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : 0 < t := ht
    simp only [tail, abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
    rw [Real.mul_rpow hu.le (inv_nonneg.mpr ht'.le), ← Real.rpow_neg_eq_inv_rpow,
      show -(b * (u * t⁻¹)) = -(b * u) / t by ring,
      show -u / (u * t⁻¹) = -t by field_simp]
    have hp : t ^ ((-1 : ℝ) - 1) * t ^ (-(-a - 1)) = t ^ (a - 1) := by
      rw [← Real.rpow_add ht', show (-1 : ℝ) - 1 + -(-a - 1) = a - 1 by ring]
    rw [← hp]
    ring
  rw [← hscale, hinv, ← mul_assoc, Real.rpow_sub_one hu.ne', mul_div_cancel₀ _ hu.ne',
    one_div, Real.rpow_neg_eq_inv_rpow]

end PotentialRange.GaussianPair
end
