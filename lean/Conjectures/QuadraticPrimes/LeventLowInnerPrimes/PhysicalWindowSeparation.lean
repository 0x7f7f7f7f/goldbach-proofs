import Mathlib

noncomputable section

open MeasureTheory Set
open scoped Topology Classical

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 3 Module (R4 Section 1 & Referee Minor #4):
  Exact C^1 multiplicative-variable separation identity
    F(s * z) = F(z) + integral_1^2 1_{v <= s} * z * F'(v * z) dv
  for s in [1, 2], its bilinear norm transfer lemma (eliminating u/U coupling from both
  smooth row weights w and smooth modulus weights Phi), and the affine-shift Lipschitz
  replacement error |w((u*k + r)/x) - w(u*k/x)| <= M_1 * (u / x).
  Zero community dependencies; uses only Mathlib.
-/

/-! ### 1. Exact C^1 multiplicative-variable separation on s in [1, 2] (R4 Section 1, Minor #4) -/

/-- Fundamental theorem of calculus for v |-> F(v * z) on [1, s] with 1 <= s <= 2. -/
theorem smooth_scale_sub_eq_intervalIntegral {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (z : ℝ) {s : ℝ} (hs1 : 1 ≤ s) :
    F (s * z) - F z = ∫ v in (1 : ℝ)..s, z * deriv F (v * z) := by
  have hderiv : ∀ v ∈ Set.uIcc (1 : ℝ) s,
      HasDerivAt (fun t : ℝ => F (t * z)) (z * deriv F (v * z)) v := by
    intro v _
    have hF' : HasDerivAt F (deriv F (v * z)) (v * z) :=
      (hF.differentiable (by norm_num) (v * z)).hasDerivAt
    have hm : HasDerivAt (fun t : ℝ => t * z) z v := by
      simpa using (hasDerivAt_id v).mul_const z
    have hcomp := hF'.comp v hm
    simpa [Function.comp_def, mul_comm] using hcomp
  have hcont : Continuous (fun v : ℝ => z * deriv F (v * z)) :=
    continuous_const.mul ((hF.continuous_deriv (by norm_num)).comp (continuous_id.mul continuous_const))
  have hint : IntervalIntegrable (fun v : ℝ => z * deriv F (v * z)) volume 1 s :=
    hcont.intervalIntegrable 1 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc.symm

/-- Exact separation identity over the fixed interval [1, 2] (R4 Eq. between (7) and (8)):
    for any C^1 function F : R -> R, any z : R, and any s in [1, 2],
    F(s * z) = F(z) + integral_{v in (1, 2]} (if v <= s then z * deriv F (v * z) else 0) dv. -/
theorem smooth_scale_separation_Ioc {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (z : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    F (s * z) = F z + ∫ v in Set.Ioc (1 : ℝ) 2,
      (if v ≤ s then z * deriv F (v * z) else 0) := by
  have hcont : Continuous (fun v : ℝ => z * deriv F (v * z)) :=
    continuous_const.mul ((hF.continuous_deriv (by norm_num)).comp (continuous_id.mul continuous_const))
  have hftc := smooth_scale_sub_eq_intervalIntegral hF z hs1
  rw [intervalIntegral.integral_of_le hs1] at hftc
  have hind : (∫ v in Set.Ioc (1 : ℝ) 2, (if v ≤ s then z * deriv F (v * z) else 0))
      = ∫ v in Set.Ioc (1 : ℝ) s, z * deriv F (v * z) := by
    have hEq : (fun v : ℝ => if v ≤ s then z * deriv F (v * z) else 0) =
        (Set.Iic s).indicator (fun v : ℝ => z * deriv F (v * z)) := by
      funext v
      simp [Set.indicator, Set.mem_Iic]
    rw [hEq, setIntegral_indicator measurableSet_Iic]
    have hinter : Set.Ioc (1 : ℝ) 2 ∩ Set.Iic s = Set.Ioc (1 : ℝ) s := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hs2⟩, h2⟩
    rw [hinter]
  linarith

/-- Complex-valued version of the scale separation identity for C^1 real functions cast to C. -/
theorem smooth_scale_separation_complex {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (z : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    ((F (s * z) : ℝ) : ℂ) = ((F z : ℝ) : ℂ) +
      ∫ v in Set.Ioc (1 : ℝ) 2,
        ((if v ≤ s then z * deriv F (v * z) else 0 : ℝ) : ℂ) := by
  have hreal := smooth_scale_separation_Ioc hF z hs1 hs2
  have hcast : ((F (s * z) : ℝ) : ℂ) =
      ((F z : ℝ) : ℂ) + ((∫ v in Set.Ioc (1 : ℝ) 2,
        if v ≤ s then z * deriv F (v * z) else 0 : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hcast]
  congr 1
  have hcont : Continuous (fun v : ℝ => z * deriv F (v * z)) :=
    continuous_const.mul ((hF.continuous_deriv (by norm_num)).comp (continuous_id.mul continuous_const))
  have hintR : IntegrableOn (fun v : ℝ => if v ≤ s then z * deriv F (v * z) else 0) (Set.Ioc (1 : ℝ) 2) volume := by
    have hEq : (fun v : ℝ => if v ≤ s then z * deriv F (v * z) else 0) =
        (Set.Iic s).indicator (fun v => z * deriv F (v * z)) := by
      funext v; simp [Set.indicator, Set.mem_Iic]
    rw [hEq]
    exact ((hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Iic
  exact (Complex.ofRealCLM.integral_comp_comm hintR).symm

/-! ### 2. Bilinear separation bound eliminating u-dependent scale factor s(u) in [1, 2] -/

/-- If a bilinear kernel depends on u through F(s(u) * z(k)) with s(u) in [1, 2] and F in C^1,
    and both the base weight F(z(k)) and every shifted-derivative slice z(k) * F'(v * z(k))
    (for v in (1, 2] with indicator 1_{v <= s(u)} absorbed into alpha_u) satisfy norm <= E0,
    then the coupled bilinear sum has norm <= 2 * E0. -/
theorem bilinear_smooth_scale_separation
    {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (s : ι → ℝ) (hs : ∀ u ∈ I, 1 ≤ s u ∧ s u ≤ 2)
    (z : κ → ℝ) (g : ι → κ → ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hbase : ‖∑ u ∈ I, ∑ k ∈ K, ((F (z k) : ℝ) : ℂ) * g u k‖ ≤ E₀)
    (hslice : ∀ v ∈ Set.Ioc (1 : ℝ) 2,
      ‖∑ u ∈ I, ∑ k ∈ K,
        (if v ≤ s u then (1 : ℂ) else 0) * ((z k * deriv F (v * z k) : ℝ) : ℂ) * g u k‖ ≤ E₀) :
    ‖∑ u ∈ I, ∑ k ∈ K, ((F (s u * z k) : ℝ) : ℂ) * g u k‖ ≤ 2 * E₀ := by
  let hfun : ι → κ → ℝ → ℂ := fun u k v =>
    ((if v ≤ s u then z k * deriv F (v * z k) else 0 : ℝ) : ℂ) * g u k
  have hint : ∀ u ∈ I, ∀ k ∈ K, IntegrableOn (hfun u k) (Set.Ioc (1 : ℝ) 2) volume := by
    intro u _ k _
    have hEq : hfun u k = (Set.Iic (s u)).indicator (fun v => ((z k * deriv F (v * z k) : ℝ) : ℂ) * g u k) := by
      funext v
      unfold hfun
      by_cases hv : v ≤ s u
      · simp [Set.indicator, Set.mem_Iic, hv]
      · simp [Set.indicator, Set.mem_Iic, hv]
    rw [hEq]
    have hbaseInt : IntegrableOn (fun v : ℝ => ((z k * deriv F (v * z k) : ℝ) : ℂ) * g u k)
        (Set.Ioc (1 : ℝ) 2) volume := by
      have hc : ContinuousOn (fun v : ℝ => ((z k * deriv F (v * z k) : ℝ) : ℂ) * g u k) (Set.Icc (1 : ℝ) 2) :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((hF.continuous_deriv (by norm_num)).comp (continuous_id.mul continuous_const)))).mul
          continuous_const).continuousOn
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hbaseInt.indicator measurableSet_Iic
  have hsplit :
      (∑ u ∈ I, ∑ k ∈ K, ((F (s u * z k) : ℝ) : ℂ) * g u k) =
      (∑ u ∈ I, ∑ k ∈ K, ((F (z k) : ℝ) : ℂ) * g u k) +
      ∫ v in Set.Ioc (1 : ℝ) 2, ∑ u ∈ I, ∑ k ∈ K, hfun u k v := by
    have hterm :
        (∑ u ∈ I, ∑ k ∈ K, ((F (s u * z k) : ℝ) : ℂ) * g u k) =
        (∑ u ∈ I, ∑ k ∈ K, ((F (z k) : ℝ) : ℂ) * g u k) +
        ∑ u ∈ I, ∑ k ∈ K, ∫ v in Set.Ioc (1 : ℝ) 2, hfun u k v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rcases hs u hu with ⟨hs1, hs2⟩
      rw [smooth_scale_separation_complex hF (z k) hs1 hs2, add_mul, ← integral_mul_const]
    rw [hterm]
    congr 1
    rw [MeasureTheory.integral_finsetSum I (fun u hu => MeasureTheory.integrable_finsetSum K (fun k hk => hint u hu k hk))]
    apply Finset.sum_congr rfl
    intro u hu
    exact (MeasureTheory.integral_finsetSum K (fun k hk => hint u hu k hk)).symm
  rw [hsplit]
  have hint_bound : ‖∫ v in Set.Ioc (1 : ℝ) 2, ∑ u ∈ I, ∑ k ∈ K, hfun u k v‖ ≤ E₀ := by
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (C := E₀)
      (μ := volume.restrict (Set.Ioc (1 : ℝ) 2))
      (f := fun v => ∑ u ∈ I, ∑ k ∈ K, hfun u k v) ?_
    · have hvol : (volume.restrict (Set.Ioc (1 : ℝ) 2)).real Set.univ = 1 := by
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
        norm_num
      rw [hvol, mul_one] at hnorm
      exact hnorm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hrew : (∑ u ∈ I, ∑ k ∈ K, hfun u k v) =
          ∑ u ∈ I, ∑ k ∈ K,
            (if v ≤ s u then (1 : ℂ) else 0) * ((z k * deriv F (v * z k) : ℝ) : ℂ) * g u k := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro k _
        unfold hfun
        split_ifs <;> simp
      rw [hrew]
      exact hslice v hv
  calc ‖(∑ u ∈ I, ∑ k ∈ K, ((F (z k) : ℝ) : ℂ) * g u k) +
          ∫ v in Set.Ioc (1 : ℝ) 2, ∑ u ∈ I, ∑ k ∈ K, hfun u k v‖
      ≤ ‖∑ u ∈ I, ∑ k ∈ K, ((F (z k) : ℝ) : ℂ) * g u k‖ +
          ‖∫ v in Set.Ioc (1 : ℝ) 2, ∑ u ∈ I, ∑ k ∈ K, hfun u k v‖ := norm_add_le _ _
    _ ≤ E₀ + E₀ := add_le_add hbase hint_bound
    _ = 2 * E₀ := by ring

/-! ### 3. Affine-shift Lipschitz error for row weight w((u*k + r)/x) -> w(u*k/x) (R4 Eq. (6)) -/

/-- Exact Lipschitz error bound for dropping the affine residue shift r in [0, u):
    if |w'(t)| <= M1 globally, then |w((u*k + r)/x) - w((u*k)/x)| <= M1 * (u / x). -/
theorem row_weight_affine_shift_error {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {M₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hderiv : ∀ t, ‖deriv w t‖ ≤ M₁)
    {x : ℝ} (hx : 0 < x) (u k r : ℝ) (hr0 : 0 ≤ r) (hru : r ≤ u) :
    |w ((u * k + r) / x) - w (u * k / x)| ≤ M₁ * (u / x) := by
  have hlip : LipschitzWith (Real.toNNReal M₁) w :=
    lipschitzWith_of_nnNorm_deriv_le (hw.differentiable (by norm_num))
      (fun t => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₁ hM₁]
        exact hderiv t)
  have hdist := hlip.dist_le_mul ((u * k + r) / x) (u * k / x)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M₁ hM₁] at hdist
  have hsub : (u * k + r) / x - u * k / x = r / x := by ring
  rw [hsub, abs_of_nonneg (div_nonneg hr0 hx.le)] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hru hx.le) hM₁)

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
