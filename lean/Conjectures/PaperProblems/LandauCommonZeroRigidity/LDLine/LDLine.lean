import Mathlib

/-!
# Fock decay and the constant-coefficient line obstruction

The ODE step only needs the first q derivatives to tend to zero along two
sequences symmetric about a fixed point. A differentiation-invariant span
replaces the factorization of the characteristic polynomial.
-/

noncomputable section
namespace LandauLine

open Filter Finset Topology MeasureTheory Metric
open scoped ComplexConjugate Real

variable {q : ℕ} {α : ℝ} {F G : ℂ → ℂ} {S : Set ℂ} {p : ℂ}

section Ordinary

def Decays (x : ℕ → ℂ) (f : ℂ → ℂ) : Prop := Tendsto (fun n => f (x n)) atTop (𝓝 0)

def MonicODE (q : ℕ) (b : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z, iteratedDeriv q f z = ∑ j ∈ range q, b j * iteratedDeriv j f z

private theorem exponential {f : ℂ → ℂ} {c : ℂ} (hf : Differentiable ℂ f)
    (hd : deriv f = c • f) (z : ℂ) : f z = f 0 * Complex.exp (c*z) := by
  let h := fun t => f t * Complex.exp (-(c*t))
  have h' (t : ℂ) : deriv h t = 0 := by
    have h₁ := ((hasDerivAt_id' t).const_mul c).neg.cexp
    have h₂ := (hf t).hasDerivAt.mul h₁
    refine h₂.deriv.trans ?_
    rw [hd, Pi.smul_apply, smul_eq_mul]
    ring
  have he := is_const_of_deriv_eq_zero (show Differentiable ℂ h by unfold h; fun_prop) h' z 0
  simpa [h, Complex.exp_neg, ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _)] using he

/-- A two-sided uniqueness principle for any constant-coefficient complex ODE.
The points need not be real, and no diagram of roots or multiplicities is required. -/
theorem ode_zero {b : ℕ → ℂ} (hg : Differentiable ℂ G) (he : MonicODE q b G)
    (x y : ℕ → ℂ) (a : ℂ) (hsym : ∀ n, x n + y n = a)
    (hx : ∀ j < q, Decays x (iteratedDeriv j G))
    (hy : ∀ j < q, Decays y (iteratedDeriv j G)) : G = 0 := by
  let v := fun j : Fin q => iteratedDeriv j.val G
  let U := Submodule.span ℂ (Set.range v)
  have hmem (j : ℕ) (hj : j ≤ q) : iteratedDeriv j G ∈ U := by
    rcases hj.eq_or_lt with rfl | hj'
    · have hsum : iteratedDeriv j G = ∑ i ∈ range j, b i • iteratedDeriv i G := by
        funext z
        simpa using he z
      rw [hsum]
      exact U.sum_mem fun i hi => U.smul_mem _ (Submodule.subset_span ⟨⟨i,mem_range.mp hi⟩,rfl⟩)
    · exact Submodule.subset_span ⟨⟨j,hj'⟩,rfl⟩
  have hprop (f : ℂ → ℂ) (hf : f ∈ U) :
      Differentiable ℂ f ∧ deriv f ∈ U ∧ Decays x f ∧ Decays y f := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j,rfl⟩ := hf
      exact ⟨hg.contDiff.differentiable_iteratedDeriv' _, by
        unfold v
        rw [← iteratedDeriv_succ]
        exact hmem _ j.isLt, hx _ j.isLt, hy _ j.isLt⟩
    | zero => simp [Decays]
    | add f g _ _ ihf ihg =>
      have hd : deriv (f+g) = deriv f + deriv g :=
        funext fun z => deriv_add (ihf.1 z) (ihg.1 z)
      unfold Decays at *
      refine ⟨ihf.1.add ihg.1, hd.symm ▸ U.add_mem ihf.2.1 ihg.2.1, ?_, ?_⟩
      · simpa using ihf.2.2.1.add ihg.2.2.1
      · simpa using ihf.2.2.2.add ihg.2.2.2
    | smul c f _ ih =>
      have hd : deriv (c • f) = c • deriv f := funext fun z => deriv_const_smul c (ih.1 z)
      unfold Decays at *
      refine ⟨ih.1.const_smul c, hd.symm ▸ U.smul_mem c ih.2.1, ?_, ?_⟩
      · simpa using ih.2.2.1.const_mul c
      · simpa using ih.2.2.2.const_mul c
  by_contra hne
  have hG : G ∈ U := by simpa using hmem 0 (Nat.zero_le q)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have : Nontrivial U := ⟨⟨⟨G,hG⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩
  let D : Module.End ℂ U := {
    toFun := fun f => ⟨deriv f.val, (hprop _ f.property).2.1⟩
    map_add' := fun f g => Subtype.ext (funext fun z =>
      deriv_add ((hprop _ f.property).1 z) ((hprop _ g.property).1 z))
    map_smul' := fun c f => Subtype.ext (funext fun z =>
      deriv_const_smul c ((hprop _ f.property).1 z)) }
  obtain ⟨c,hc⟩ := D.exists_eigenvalue
  obtain ⟨f,hf⟩ := hc.exists_hasEigenvector
  obtain ⟨hf',_,hfx,hfy⟩ := hprop _ f.property
  have hd : deriv f.val = c • f.val := congrArg Subtype.val hf.apply_eq_smul
  have hconst (n : ℕ) : f.val (x n) * f.val (y n) = f.val 0 ^ 2 * Complex.exp (c*a) := by
    rw [exponential hf' hd (x n), exponential hf' hd (y n), mul_mul_mul_comm,
      ← Complex.exp_add, ← mul_add, hsym, sq]
  unfold Decays at hfx hfy
  have hlim : Tendsto (fun _ : ℕ => f.val 0 ^ 2 * Complex.exp (c*a)) atTop (𝓝 (0*0 : ℂ)) :=
    (hfx.mul hfy).congr' (Eventually.of_forall hconst)
  have hz : f.val 0 = 0 := by
    simpa [Complex.exp_ne_zero] using tendsto_nhds_unique tendsto_const_nhds hlim
  apply hf.2
  exact Subtype.ext (funext fun z => by
    change f.val z = 0
    rw [exponential hf' hd, hz, zero_mul])

end Ordinary

section Gauge

/-- The two-variable equation uses the normalization of the Landau jets. -/
def ZeroAt (q : ℕ) (α : ℝ) (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  (∑ j ∈ range (q+1), (-(α:ℂ)*w)^(q-j) * (q.choose j : ℂ) * iteratedDeriv j F z) = 0

def phase (b c z : ℂ) : ℂ := b*z + c*z^2/2

def gauged (b c : ℂ) (F : ℂ → ℂ) (z : ℂ) := F z * Complex.exp (phase b c z)

theorem gauged_entire (b c : ℂ) (hf : Differentiable ℂ F) :
    Differentiable ℂ (gauged b c F) := by unfold gauged phase; fun_prop

def kernel (c z : ℂ) : ℂ := Complex.exp (-c*z^2/2)

def odeCoeff (q : ℕ) (c : ℂ) (j : ℕ) : ℂ :=
  -(q.choose j : ℂ) * iteratedDeriv (q-j) (kernel c) 0

private theorem gauge_step {b c z w : ℂ} (hf : Differentiable ℂ F)
    (hline : b+c*z = -(α:ℂ)*w) (hz : ZeroAt q α F z w) :
    iteratedDeriv q (gauged b c F) z =
      ∑ j ∈ range q, odeCoeff q c j * iteratedDeriv j (gauged b c F) z := by
  have he : (fun t => gauged b c F (t+z) * kernel c t) =
      fun t => Complex.exp (phase b c z) * (F (t+z) * Complex.exp (-(α:ℂ)*w*t)) := by
    funext t
    unfold gauged kernel
    rw [mul_assoc, mul_left_comm (Complex.exp (phase b c z)), ← Complex.exp_add,
      ← Complex.exp_add, ← hline]
    congr 2
    unfold phase
    ring
  have hzero : iteratedDeriv q (fun t => gauged b c F (t+z) * kernel c t) 0 = 0 := by
    have hF : Differentiable ℂ (fun t => F (t+z)) := by fun_prop
    rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hF.contDiff.contDiffAt (by fun_prop)]
    apply mul_eq_zero_of_right
    unfold ZeroAt at hz
    refine Eq.trans ?_ hz
    refine sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_comp_add_const, iteratedDeriv_cexp_const_mul]
    simp only [zero_add, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hG := gauged_entire b c hf
  have hGt : Differentiable ℂ (fun t => gauged b c F (t+z)) := by fun_prop
  rw [iteratedDeriv_fun_mul hGt.contDiff.contDiffAt (by unfold kernel; fun_prop), sum_range_succ] at hzero
  simp only [iteratedDeriv_comp_add_const, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, iteratedDeriv_zero] at hzero
  rw [show kernel c 0 = 1 by simp [kernel], mul_one] at hzero
  rw [eq_neg_of_add_eq_zero_right hzero, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold odeCoeff
  ring

/-- Along any affine Schwarz graph the diagonal equation becomes a constant-coefficient ODE.
No regular parametrization of the prescribed zero set is needed. -/
theorem line_ode {b c : ℂ} (hf : Differentiable ℂ F)
    (hz : ∃ᶠ z in 𝓝[≠] p, ∃ w : ℂ, b+c*z = -(α:ℂ)*w ∧ ZeroAt q α F z w) :
    MonicODE q (odeCoeff q c) (gauged b c F) := by
  have hd (j : ℕ) : Differentiable ℂ (iteratedDeriv j (gauged b c F)) :=
    (gauged_entire b c hf).contDiff.differentiable_iteratedDeriv' _
  let H := fun z => ∑ j ∈ range q, odeCoeff q c j * iteratedDeriv j (gauged b c F) z
  have hH : Differentiable ℂ H := by unfold H; fun_prop
  have ha : AnalyticOnNhd ℂ (iteratedDeriv q (gauged b c F)) Set.univ :=
    fun z _ => (hd q).analyticAt z
  have hb : AnalyticOnNhd ℂ H Set.univ := fun z _ => hH.analyticAt z
  have h := ha.eq_of_frequently_eq hb (hz.mono fun z h => by
    obtain ⟨w, hw, hwz⟩ := h
    exact gauge_step hf hw hwz)
  exact congrFun h

end Gauge

section MeanValue

private theorem rotate_disk (f : ℂ → ℂ) (v : ℂ) (hv : ‖v‖ = 1) :
    (∫ y in closedBall (0:ℂ) 1, f (v*y)) = ∫ y in closedBall (0:ℂ) 1, f y := by
  let u : Circle := ⟨v, by change v ∈ Metric.sphere (0:ℂ) 1; rwa [mem_sphere, dist_zero_right]⟩
  let R := rotation u
  have hpre : R ⁻¹' closedBall (0:ℂ) 1 = closedBall (0:ℂ) 1 := by
    ext z
    simp [Metric.mem_closedBall]
  have h := R.measurePreserving.setIntegral_preimage_emb
    R.toHomeomorph.toMeasurableEquiv.measurableEmbedding f (closedBall (0:ℂ) 1)
  rw [hpre] at h
  exact h

/-- The area mean follows by averaging the disk over its rotations and
applying the ordinary complex circle mean inside the Fubini integral. -/
theorem disk_mean_zero (hf : Differentiable ℂ F) :
    (∫ y in closedBall (0:ℂ) 1, F y) = volume.real (closedBall (0:ℂ) 1) • F 0 := by
  let D := closedBall (0:ℂ) 1
  let I := Set.Ioc (0:ℝ) (2*π)
  let g := fun y (θ : ℝ) => F (circleMap 0 1 θ * y)
  have hπ : 0 < 2*π := by positivity
  have him (y : ℂ) : (2*π)⁻¹ • (∫ θ in I, g y θ) = F 0 := by
    have hd : Differentiable ℂ (fun w => F (w*y)) := by fun_prop
    have h := DiffContOnCl.circleAverage (R := 1) (c := 0) hd.diffContOnCl
    simpa only [Real.circleAverage_def, intervalIntegral.integral_of_le hπ.le, zero_mul, I, g]
      using h
  have hrot (θ : ℝ) : (∫ y in D, g y θ) = ∫ y in D, F y :=
    rotate_disk F _ (by simp)
  have hint : Integrable (Function.uncurry g) ((volume.restrict D).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry g) := by
      have := hf.continuous
      unfold Function.uncurry g circleMap
      fun_prop
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Subset.rfl Set.Ioc_subset_Icc_self)
  have hswap := integral_integral_swap hint
  have hI : volume.real I = 2 * π := by simp [I, Real.volume_real_Ioc, hπ.le]
  calc
    (∫ y in D, F y) = (2*π)⁻¹ • (∫ θ in I, ∫ y in D, g y θ) := by
      simp_rw [hrot]
      rw [setIntegral_const, hI, inv_smul_smul₀ hπ.ne']
    _ = volume.real D • F 0 := by
      rw [← hswap, ← integral_smul]
      simp_rw [him]
      rw [setIntegral_const]

/-- The square estimate uses the mean of F², with no smoothness assumption
on the real function |F|. -/
theorem disk_square_bound (hf : Differentiable ℂ F) (w : ℂ) :
    volume.real (closedBall (0:ℂ) 1) * ‖F w‖^2 ≤
      ∫ y in closedBall w 1, ‖F y‖^2 := by
  have h := disk_mean_zero (show Differentiable ℂ (fun y => F (y+w)^2) by fun_prop)
  rw [zero_add] at h
  have hpre : (fun y => y+w) ⁻¹' closedBall w 1 = closedBall (0:ℂ) 1 := by
    ext z
    simp [mem_closedBall, dist_eq_norm]
  have ht := (measurePreserving_add_right (volume : Measure ℂ) w).setIntegral_preimage_emb
    (Homeomorph.addRight w).toMeasurableEquiv.measurableEmbedding (fun y => F y^2) (closedBall w 1)
  rw [hpre] at ht
  have hb := norm_integral_le_integral_norm (μ := volume.restrict (closedBall w 1))
    (fun y => F y^2)
  rw [← ht, h, norm_smul, Real.norm_of_nonneg measureReal_nonneg] at hb
  simpa only [norm_pow] using hb

end MeanValue

section Decay

/-- Gaussian square density, without the constant normalization. -/
def density (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖F z‖^2 * Real.exp (-α*‖z‖^2)

theorem density_nonneg (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : 0 ≤ density α F z :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private def logRatio (α : ℝ) (b c z : ℂ) : ℝ := α*‖z‖^2 + 2*(phase b c z).re

private theorem gauged_square (α : ℝ) (b c z : ℂ) (F : ℂ → ℂ) :
    ‖gauged b c F z‖^2 = Real.exp (logRatio α b c z) * density α F z := by
  rw [gauged, norm_mul, mul_pow, Complex.norm_exp, sq (Real.exp _), ← Real.exp_add,
    density, mul_left_comm (Real.exp _), ← Real.exp_add]
  unfold logRatio
  congr 2
  ring

private theorem logRatio_add {b c z : ℂ} (hz : b+c*z = -(α:ℂ)*conj z) (y : ℂ) :
    logRatio α b c (z+y) = logRatio α b c z + α*‖y‖^2 + (c*y^2).re := by
  have he : phase b c (z+y) = phase b c z - (α:ℂ)*conj z*y + c*y^2/2 := by
    unfold phase
    rw [show b = -(α:ℂ)*conj z - c*z by linear_combination hz]
    ring
  unfold logRatio
  rw [he]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem logRatio_eq {b c z a : ℂ} (hz : b+c*z = -(α:ℂ)*conj z)
    (ha : b+c*a = -(α:ℂ)*conj a) : logRatio α b c z = logRatio α b c a := by
  have he : c * (z-a) = -(α:ℂ)*conj (z-a) := by
    rw [map_sub]
    linear_combination hz - ha
  have h := logRatio_add ha (z-a)
  rw [add_sub_cancel, sq (z-a), ← mul_assoc, he, mul_assoc, Complex.conj_mul'] at h
  rw [h]
  simp only [neg_mul, Complex.neg_re, Complex.ofReal_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private theorem logRatio_bound {b c a z : ℂ} (ha : b+c*a = -(α:ℂ)*conj a)
    (hz : b+c*z = -(α:ℂ)*conj z) (y : ℂ) (hy : y ∈ closedBall z 2) :
    logRatio α b c y ≤ logRatio α b c a + (|α| + ‖c‖)*4 := by
  have h := logRatio_add hz (y-z)
  rw [add_sub_cancel, logRatio_eq hz ha] at h
  have hr : ‖y-z‖ ≤ 2 := by rwa [mem_closedBall, dist_eq_norm] at hy
  have hr' : ‖y-z‖^2 ≤ 4 := by nlinarith [norm_nonneg (y-z)]
  have hm := Complex.re_le_norm (c * (y-z)^2)
  rw [norm_mul, norm_pow] at hm
  rw [h]
  linarith only [hm, mul_le_mul_of_nonneg_right (le_abs_self α) (sq_nonneg ‖y-z‖),
    mul_le_mul_of_nonneg_left hr' (abs_nonneg α), mul_le_mul_of_nonneg_left hr' (norm_nonneg c)]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- The Gaussian mass of fixed-radius disks tends to zero as their centers escape. -/
theorem mass_decay (hi : Integrable (density α F)) {x : ι → ℂ}
    (hx : Tendsto (fun i => ‖x i‖) l atTop) :
    Tendsto (fun i => ∫ y in closedBall (x i) 2, density α F y) l (𝓝 0) := by
  let H := fun i => (closedBall (x i) 2).indicator (density α F)
  have hmeas (i : ι) : AEStronglyMeasurable (H i) volume :=
    hi.aestronglyMeasurable.indicator measurableSet_closedBall
  have hb (i : ι) (y : ℂ) : ‖H i y‖ ≤ density α F y := by
    by_cases h : y ∈ closedBall (x i) 2
    · simp [H, h, Real.norm_of_nonneg (density_nonneg α F y)]
    · simpa [H,h] using density_nonneg α F y
  have hlim (y : ℂ) : Tendsto (fun i => H i y) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop (‖y‖+2))] with i hi'
    have hne : y ∉ closedBall (x i) 2 := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      linarith only [hi', norm_sub_norm_le (x i) y]
    simp [H, hne]
  have hd := tendsto_integral_filter_of_dominated_convergence (F := H) (f := fun _ => 0)
    (density α F) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun i => Eventually.of_forall (hb i)) hi (Eventually.of_forall hlim)
  simpa only [H, integral_indicator measurableSet_closedBall, integral_zero] using hd

private theorem disk_pos : 0 < volume.real (closedBall (0:ℂ) 1) := by
  simp [Measure.real, Real.pi_pos]

private theorem on_sphere {b c a z : ℂ} (hf : Differentiable ℂ F)
    (hi : Integrable (density α F)) (ha : b+c*a = -(α:ℂ)*conj a)
    (hz : b+c*z = -(α:ℂ)*conj z) (w : ℂ) (hw : w ∈ sphere z 1) :
    ‖gauged b c F w‖^2 ≤
      (Real.exp (logRatio α b c a + (|α| + ‖c‖)*4) / volume.real (closedBall (0:ℂ) 1)) *
        ∫ y in closedBall z 2, density α F y := by
  let K := Real.exp (logRatio α b c a + (|α| + ‖c‖)*4)
  have hsub : closedBall w 1 ⊆ closedBall z 2 := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    rw [mem_sphere] at hw
    linarith only [hy, hw, dist_triangle y w z]
  have hG := gauged_entire b c hf
  have hg : IntegrableOn (fun y => ‖gauged b c F y‖^2) (closedBall w 1) :=
    (hG.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ disk_pos, mul_comm _ (volume.real _)]
  refine (disk_square_bound hG w).trans ?_
  have hbound (y : ℂ) (hy : y ∈ closedBall w 1) :
      ‖gauged b c F y‖^2 ≤ K * density α F y := by
    rw [gauged_square α]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (logRatio_bound ha hz y (hsub hy)))
      (density_nonneg α F y)
  refine (setIntegral_mono_on hg (hi.const_mul K).integrableOn
    measurableSet_closedBall hbound).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall (density_nonneg α F)) (Eventually.of_forall fun _ h => hsub h))
    (Real.exp_pos _).le

/-- Every jet of the gauged function vanishes at infinity along the line. -/
theorem jet_decay {b c a : ℂ} (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (ha : b+c*a = -(α:ℂ)*conj a) {x : ι → ℂ} (hx : ∀ i, b+c*x i = -(α:ℂ)*conj (x i))
    (ht : Tendsto (fun i => ‖x i‖) l atTop) (j : ℕ) :
    Tendsto (fun i => iteratedDeriv j (gauged b c F) (x i)) l (𝓝 0) := by
  let K := Real.exp (logRatio α b c a + (|α| + ‖c‖)*4) / volume.real (closedBall (0:ℂ) 1)
  let mass := fun i => ∫ y in closedBall (x i) 2, density α F y
  have hm : Tendsto mass l (𝓝 0) := mass_decay hi ht
  have hbound (i : ι) :
      ‖iteratedDeriv j (gauged b c F) (x i)‖ ≤ j.factorial * Real.sqrt (K * mass i) := by
    have hsup (w : ℂ) (hw : w ∈ sphere (x i) 1) : ‖gauged b c F w‖ ≤ Real.sqrt (K * mass i) :=
      Real.le_sqrt_of_sq_le (on_sphere hf hi ha (hx i) w hw)
    simpa only [one_pow, div_one] using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      j zero_lt_one (gauged_entire b c hf).diffContOnCl hsup
  exact squeeze_zero_norm hbound (by simpa using ((hm.const_mul K).sqrt.const_mul (j.factorial : ℝ)))

end Decay

section Application

/-- In the real-axis normalization G(z) = F(z) exp(-αz²/2). -/
theorem real_decay (hf : Differentiable ℂ F) (hi : Integrable (density α F)) (j : ℕ) :
    Tendsto (fun t : ℝ => iteratedDeriv j (gauged 0 (-(α:ℂ)) F) t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => iteratedDeriv j (gauged 0 (-(α:ℂ)) F) t) atBot (𝓝 0) := by
  have ha : (0 : ℂ) + (-(α:ℂ))*0 = -(α:ℂ) * conj 0 := by simp
  have hx (t : ℝ) : (0 : ℂ) + (-(α:ℂ))*t = -(α:ℂ) * conj (t:ℂ) := by simp
  constructor
  · exact jet_decay hf hi ha hx (by simpa using tendsto_abs_atTop_atTop) j
  · exact jet_decay hf hi ha hx (by
      simpa [Function.comp_def] using tendsto_norm_atTop_atTop.comp tendsto_neg_atBot_atTop) j

private theorem escapes (a : ℂ) {d : ℂ} (hd : d ≠ 0) :
    Tendsto (fun n : ℕ => ‖a + n*d‖) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((r + ‖a‖)/‖d‖))] with n hn
  have h := (div_le_iff₀ (norm_pos_iff.mpr hd)).mp hn
  have hl := norm_sub_norm_le ((n:ℂ)*d) (-a)
  rw [norm_mul, norm_natCast, norm_neg, sub_neg_eq_add, add_comm _ a] at hl
  linarith only [h,hl]

/-- The ODE and two distinct points on the real trace suffice. No change
of variables for two-dimensional Lebesgue measure is required. -/
theorem zero_of_gauged_ode {b c : ℂ} {coeff : ℕ → ℂ}
    (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (he : MonicODE q coeff (gauged b c F))
    {u v : ℂ} (hu : b+c*u = -(α:ℂ)*conj u) (hv : b+c*v = -(α:ℂ)*conj v) (hne : u ≠ v) :
    F = 0 := by
  let d := v-u
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs : c*d = -(α:ℂ)*conj d := by
    unfold d
    rw [map_sub]
    linear_combination hv - hu
  let x := fun n : ℕ => u + n*d
  let y := fun n : ℕ => u + n*(-d)
  have hx (n : ℕ) : b+c*x n = -(α:ℂ)*conj (x n) := by
    simp only [x, map_add, map_mul, map_natCast]
    linear_combination hu + (n:ℂ) * hs
  have hy (n : ℕ) : b+c*y n = -(α:ℂ)*conj (y n) := by
    simp only [y, map_add, map_mul, map_natCast, map_neg]
    linear_combination hu - (n:ℂ) * hs
  have hg := ode_zero (gauged_entire b c hf) he x y (u+u) (fun n => by unfold x y; ring)
    (fun j _ => jet_decay hf hi hu hx (escapes u hd) j)
    (fun j _ => jet_decay hf hi hu hy (escapes u (neg_ne_zero.mpr hd)) j)
  funext z
  simpa [gauged, Complex.exp_ne_zero] using congrFun hg z

/-- A local affine analytic branch of the zero equation is impossible if
it meets the diagonal in two distinct points, even far from the initial germ. -/
theorem no_affine_germ {m t : ℂ} (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (htrace : Set.Nontrivial {z : ℂ | conj z = m*z+t})
    (he : ∃ᶠ z in 𝓝[≠] p, ZeroAt q α F z (m*z+t)) : F = 0 := by
  let b := -(α:ℂ)*t
  let c := -(α:ℂ)*m
  have heq (z : ℂ) : b+c*z = -(α:ℂ)*(m*z+t) := by unfold b c; ring
  have ho := line_ode hf (he.mono fun z hz => ⟨m*z+t, heq z, hz⟩)
  obtain ⟨u,hu,v,hv,hne⟩ := htrace
  exact zero_of_gauged_ode hf hi ho ((heq u).trans (congrArg (-(α:ℂ) * ·) hu.symm))
    ((heq v).trans (congrArg (-(α:ℂ) * ·) hv.symm)) hne

theorem no_affine_identity {m t : ℂ} (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (htrace : Set.Nontrivial {z : ℂ | conj z = m*z+t})
    (he : ∀ z : ℂ, ZeroAt q α F z (m*z+t)) : F = 0 :=
  no_affine_germ (p := 0) hf hi htrace (Eventually.of_forall he).frequently

theorem no_affine_accumulation {m t : ℂ} (hp : AccPt p (𝓟 S))
    (hline : ∀ z ∈ S, conj z = m*z+t)
    (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (hz : ∀ z ∈ S, ZeroAt q α F z (conj z)) : F = 0 := by
  have hclosed : IsClosed {z : ℂ | conj z = m*z+t} :=
    isClosed_eq Complex.continuous_conj (by fun_prop)
  have htrace : Set.Nontrivial {z : ℂ | conj z = m*z+t} := by
    obtain ⟨u,hu,hs⟩ := (accPt_iff_frequently.mp hp).exists
    exact ⟨u,hline u hs,p,closure_minimal (fun z h => hline z h) hclosed
      hp.clusterPt.mem_closure,hu⟩
  exact no_affine_germ hf hi htrace ((accPt_iff_frequently_nhdsNE.mp hp).mono
    fun z h => by rw [← hline z h]; exact hz z h)

/-- An arbitrary accumulating subset of a line, with arbitrary nonzero direction. -/
theorem no_line {a η : ℂ} (hp : AccPt p (𝓟 S)) (hη : η ≠ 0)
    (hl : ∀ z ∈ S, ∃ t : ℝ, z = a + t • η)
    (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (hz : ∀ z ∈ S, ZeroAt q α F z (conj z)) : F = 0 := by
  refine no_affine_accumulation (m := conj η / η) (t := conj a - conj η / η * a)
    hp ?_ hf hi hz
  intro z h
  obtain ⟨t,rfl⟩ := hl z h
  rw [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
  field_simp
  ring

/-- A nonzero Fock state has only finitely many zeros on any compact part of a line. -/
theorem finite_line_section {K : Set ℂ} (hk : IsCompact K) {a η : ℂ} (hη : η ≠ 0)
    (hf : Differentiable ℂ F) (hi : Integrable (density α F)) (hne : F ≠ 0) (q : ℕ) :
    {z ∈ K | (∃ t : ℝ, z = a + t • η) ∧ ZeroAt q α F z (conj z)}.Finite := by
  by_contra h
  have hinf : {z ∈ K | (∃ t : ℝ, z = a + t • η) ∧ ZeroAt q α F z (conj z)}.Infinite := h
  obtain ⟨_,_,hp⟩ := hinf.exists_accPt_of_subset_isCompact hk (fun _ hz => hz.1)
  exact hne (no_line (a := a) hp hη (fun _ hz => hz.2.1) hf hi (fun _ hz => hz.2.2))

/-- Interface for an affine component of a bivariate polynomial. The diagonal
trace can escape to infinity as long as the factor is carried by the analytic
zero equation at a set of parameters with a finite accumulation point. -/
theorem no_affine_factor {P : Polynomial (Polynomial ℂ)} {E : Set ℂ}
    (hf : Differentiable ℂ F) (hi : Integrable (density α F))
    (hgraph : ∃ a b : ℂ, ∀ z w : ℂ, P.evalEval z w = 0 ↔ w = a*z+b)
    (htrace : {z ∈ E | P.evalEval z (conj z) = 0}.Infinite)
    (hzero : ∃ᶠ z in 𝓝[≠] p, ∀ w, P.evalEval z w = 0 → ZeroAt q α F z w) :
    F = 0 := by
  obtain ⟨a,b,hab⟩ := hgraph
  have ht : {z : ℂ | conj z = a*z+b}.Infinite :=
    htrace.mono (by intro z hz; exact (hab z (conj z)).mp hz.2)
  exact no_affine_germ hf hi ht.nontrivial
    (hzero.mono fun z hz => hz (a*z+b) ((hab z _).mpr rfl))

end Application

end LandauLine
