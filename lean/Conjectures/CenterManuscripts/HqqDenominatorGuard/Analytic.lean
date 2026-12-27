import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Laurent

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach port of MerelAllDimensions and the abc-lean
library. We select the prerequisites for the CM argument, regroup the
theorems and adjust the scopes. The source module and original file for
each extract are marked below. Author and copyright information appears
in ArithmeticBase. The Apache license is reproduced in Lattices. -/

-- MerelAllDimensions.M013
-- Lib.Complex.Uniformization.Surface
section
open Complex Filter Set Topology
open scoped ContDiff Manifold
variable {S E T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace E]
    [ChartedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace ℂ T] {s : S} {f : S → T}
omit [ChartedSpace ℂ S] in
theorem OpenPartialHomeomorph.map_nhdsNE (e : OpenPartialHomeomorph S ℂ) (mem : s ∈ e.source) :
    map e (𝓝[≠] s) = 𝓝[≠] (e s) :=
  IsImage.map_nhdsWithin_eq (fun _ hx ↦ (e.injOn.eq_iff hx mem).not) mem
instance : (𝓝[≠] s).NeBot := by
  rw [← map_neBot_iff (chartAt ℂ s), (chartAt ℂ s).map_nhdsNE (mem_chart_source ℂ s)]
  infer_instance
instance (priority := low) : T1Space S := ChartedSpace.t1Space ℂ S
instance (priority := low) : LocallyPathConnectedSpace S :=
  ChartedSpace.locallyPathConnectedSpace ℂ S
instance (priority := low) : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
theorem contMDiffAt_iff_analyticAt : CMDiffAt ω f s ↔ ContinuousAt f s ∧
    AnalyticAt ℂ (chartAt ℂ (f s) ∘ f ∘ (chartAt ℂ s).symm) (chartAt ℂ s s) := by
  simp [contMDiffAt_iff, contDiffWithinAt_omega_iff_analyticWithinAt]
theorem MDifferentiable.contMDiff [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℂ) ω T] (hf : MDiff f) :
    CMDiff ω f := by
  refine contMDiff_iff.2 ⟨hf.continuous, fun x y ↦ ((mdifferentiable_iff.1 hf).2 x y).contDiffOn ?_⟩
  exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
    ((isOpen_extChartAt_source y).preimage hf.continuous)
variable [IsManifold 𝓘(ℂ) ω S]
section Order
variable {p : S} {f g : S → ℂ} {K : Set S}
noncomputable def orderAt (f : S → ℂ) (s : S) : ℕ∞ :=
  analyticOrderAt (f ∘ (chartAt ℂ s).symm) (chartAt ℂ s s)
omit [IsManifold 𝓘(ℂ) ω S]
theorem orderAt_congr (eq : f =ᶠ[𝓝 s] g) : orderAt f s = orderAt g s :=
  analyticOrderAt_congr (eq.comp_tendsto ((chartAt ℂ s).tendsto_symm (mem_chart_source ℂ s)))
theorem orderAt_eq_top : orderAt f s = ⊤ ↔ f =ᶠ[𝓝 s] 0 :=
  analyticOrderAt_eq_top.trans ((chartAt ℂ s).eventually_nhds' (f · = 0) (mem_chart_source ℂ s))
theorem orderAt_of_ne_zero (ne : f s ≠ 0) : orderAt f s = 0 := by
  simp [orderAt, analyticOrderAt_eq_zero, ne]
namespace ContMDiffAt
variable (hf : CMDiffAt ω f s)
include hf
theorem analyticAt_comp_symm : AnalyticAt ℂ (f ∘ (chartAt ℂ s).symm) (chartAt ℂ s s) :=
  (contMDiffAt_iff_analyticAt.1 hf).2
theorem orderAt_eq_zero_iff : orderAt f s = 0 ↔ f s ≠ 0 := by
  simp [orderAt, hf.analyticAt_comp_symm.analyticOrderAt_eq_zero]
theorem exists_div_eq_of_orderAt_le (hg : CMDiffAt ω g s) (le : orderAt g s ≤ orderAt f s) :
    ∃ k : S → ℂ, CMDiffAt ω k s ∧ f / g =ᶠ[𝓝[≠] s] k := by
  have mem := mem_chart_source ℂ s
  obtain ⟨hF, hG⟩ := And.intro hf.analyticAt_comp_symm hg.analyticAt_comp_symm
  set e := chartAt ℂ s
  replace le : meromorphicOrderAt (g ∘ e.symm) (e s) ≤ meromorphicOrderAt (f ∘ e.symm) (e s) := by
    rw [hF.meromorphicOrderAt_eq, hG.meromorphicOrderAt_eq]
    exact ENat.monotone_map_iff.2 Nat.mono_cast le
  have no_pole : 0 ≤ meromorphicOrderAt (f ∘ e.symm / g ∘ e.symm) (e s) := by
    grw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, sub_eq_add_neg, ← le]
    simp [← sub_eq_add_neg]
  obtain ⟨k, hk, eq⟩ :=
    (hF.meromorphicAt.div hG.meromorphicAt).meromorphicOrderAt_nonneg_iff.1 no_pole
  refine ⟨k ∘ e, hk.contDiffAt.comp_contMDiffAt contMDiffAt_extChartAt, ?_⟩
  filter_upwards [(e.map_nhdsNE mem).le eq,
    nhdsWithin_le_nhds (e.eventually_left_inverse mem)] with x eq inverse
  simpa [inverse] using eq
end ContMDiffAt
variable [IsManifold 𝓘(ℂ) ω S]
theorem exists_forall_eq_mul_of_orderAt_le (hf : ∀ s ∈ K, CMDiffAt ω f s)
    (hg : ∀ s ∈ K, CMDiffAt ω g s) (le : ∀ s ∈ K, orderAt g s ≤ orderAt f s) :
    ∃ k : S → ℂ, ∀ s ∈ K, CMDiffAt ω k s ∧ f s = g s * k s := by
  refine ⟨fun x ↦ limUnder (𝓝[≠] x) (f / g), fun s hs ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj, quotient⟩ := (hf s hs).exists_div_eq_of_orderAt_le (hg s hs) (le s hs)
    refine hj.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_setOfPred_eventually_nhdsWithin.mem_nhds quotient,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hj] with x (near : f / g =ᶠ[𝓝[≠] x] j) hx
    exact (hx.continuousAt.continuousWithinAt.tendsto.congr' near.symm).limUnder_eq
  obtain zero | ne := eq_or_ne (g s) 0
  ·
    have f_zero : f s = 0 := by_contra fun ne ↦ by
      simpa [orderAt_of_ne_zero ne, (hg s hs).orderAt_eq_zero_iff, zero] using le s hs
    simp [f_zero, zero]
  ·
    have continuous : ContinuousAt (f / g) s := (hf s hs).continuousAt.div (hg s hs).continuousAt ne
    simp [continuous.continuousWithinAt.limUnder_eq, field]
end Order
end

-- MerelAllDimensions.M024
-- Lib.Analysis.Fourier.Torus
section
open Complex Matrix MeasureTheory
open scoped FourierTransform Real
noncomputable section
variable {ι : Type*} [Fintype ι]
section
namespace TorusFourier
end TorusFourier
open TorusFourier
open UnitAddTorus
variable {F : (ι → ℝ) → ℂ}
def TorusFourier.IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)
def TorusFourier.coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t
theorem TorusFourier.mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ I, Finset.mul_sum, exp_sum, mul_assoc]
section Integral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem TorusFourier.integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm
end Integral
theorem TorusFourier.coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x
section Series
variable {A : Type*} {e : A → ι → ℤ} (injective : e.Injective) {c : A → ℂ}
include injective
theorem TorusFourier.exists_mFourierCoeff_eq (hc : Summable c) :
    ∃ G : C(UnitAddTorus ι, ℂ), mFourierCoeff G ∘ e = c ∧
      ∀ t : ι → ℝ, ∑' a, c a * 𝐞 (∑ i, e a i * t i) = G fun i ↦ t i := by
  classical
  obtain ⟨G, series⟩ : Summable fun a ↦ c a • mFourier (e a) :=
    .of_norm (by simpa [norm_smul, mFourier_norm] using hc.norm)
  refine ⟨G, funext fun b ↦ ?_, fun t ↦ by
    simpa [← mFourier_coe] using (series.mapL (ContinuousMap.evalCLM ℂ _)).tsum_eq⟩
  let toL2 := ContinuousMap.toLp (E := ℂ) 2 (.pi fun _ : ι ↦ AddCircle.haarAddCircle (T := 1)) ℂ
  let φ := innerSL ℂ (mFourierLp 2 (e b)) ∘L toL2
  calc mFourierCoeff G (e b) = φ G := by
        simpa [HilbertBasis.repr_apply_apply, ← mFourierCoeff_toLp] using!
          (mFourierBasis_repr (toL2 G) _).symm
    _ = ∑' a, inner ℂ (mFourierLp 2 (e b)) (c a • mFourierLp 2 (e a)) :=
        (series.mapL φ).tsum_eq.symm
    _ = c b := by
        simp [inner_smul_right, orthonormal_iff_ite.1 orthonormal_mFourier, injective.eq_iff]
theorem TorusFourier.coeff_tsum (hc : Summable c) :
    coeff (fun t ↦ ∑' a, c a * 𝐞 (∑ i, e a i * t i)) ∘ e = c := by
  obtain ⟨G, rfl, value⟩ := exists_mFourierCoeff_eq injective hc
  rw [funext value, coeff_comp_coe]
theorem TorusFourier.norm_le_of_hasSum {B : ℝ}
    (series : ∀ t : ι → ℝ, ∃ b, HasSum (fun a ↦ c a * 𝐞 (∑ i, e a i * t i)) b ∧ ‖b‖ ≤ B) (a : A) :
    ‖c a‖ ≤ B := by
  choose F sum le using series
  obtain rfl : coeff F ∘ e = c := by
    simpa only [(sum _).tsum_eq] using
      coeff_tsum injective (c := c) (by simpa using (sum 0).summable)
  calc ‖coeff F (e a)‖ ≤ B * volume.real (Set.Icc (0 : ι → ℝ) 1) :=
        norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top (by simp [le])
    _ = B := by simp [Measure.real, Real.volume_Icc_pi]
end Series
end
end
end

-- MerelAllDimensions.M027
-- Lib.LaurentSeries.Convergent
section
open Metric Set Filter Topology
open scoped LaurentSeries
noncomputable section
section
namespace LaurentSeries
end LaurentSeries
open LaurentSeries
variable {r : ℝ} {f g : ℂ⸨X⸩} {s : ℂ}
theorem LaurentSeries.hasSum_coeff_single_mul_zpow (k : ℤ) (c s : ℂ) :
    HasSum (fun n : ℤ ↦ (HahnSeries.single k c).coeff n * s ^ n) (c * s ^ k) := by
  convert hasSum_single k _ <;> simp +contextual
theorem LaurentSeries.hasSum_coeff_mul_zpow_iff_nat {m : ℤ} (hf : m ≤ f.orderTop) {a : ℂ} :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a ↔
      HasSum (fun n : ℕ ↦ f.coeff (m + n) * s ^ (m + n)) a := by
  refine (Function.Injective.hasSum_iff (fun _ _ ↦ by simp) fun n hn ↦ ?_).symm
  rw [le_orderTop_iff.1 hf n (not_le.mp fun le ↦ hn ⟨(n - m).toNat, by grind⟩), zero_mul]
theorem LaurentSeries.hasSum_coeff_mul_mul_zpow_of_summable_norm {K : Type*} [NormedField K] [CompleteSpace K]
    {f g : K⸨X⸩} {s : K} (hs : s ≠ 0) (hf : Summable fun n : ℤ ↦ ‖f.coeff n * s ^ n‖)
    (hg : Summable fun n : ℤ ↦ ‖g.coeff n * s ^ n‖) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n)
      ((∑' n : ℤ, f.coeff n * s ^ n) * ∑' n : ℤ, g.coeff n * s ^ n) := by
  have double := hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)
  let degrees : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.prodComm ..).trans (.prodShear (.refl _) .subRight)
  refine (degrees.hasSum_iff.2 double).prod_fiberwise fun n ↦
    ((hasSum_coeff_mul f g n).mul_right _).congr_fun fun k ↦ ?_
  simp [degrees, zpow_sub₀ hs, field]
theorem LaurentSeries.hasSum_coeff_mul_mul_zpow {a b : ℂ} (hs : s ≠ 0)
    (hf : HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a)
    (hg : HasSum (fun n : ℤ ↦ g.coeff n * s ^ n) b) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n) (a * b) := by
  simpa only [hf.tsum_eq, hg.tsum_eq] using
    hasSum_coeff_mul_mul_zpow_of_summable_norm hs hf.summable.norm hg.summable.norm
def LaurentSeries.convergent (r : ℝ) : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {f | ∀ s ∈ ball (0 : ℂ) r \ {0}, Summable fun n : ℤ ↦ f.coeff n * s ^ n}
  mul_mem' hf hg s hs := (hasSum_coeff_mul_mul_zpow hs.2 (hf s hs).hasSum (hg s hs).hasSum).summable; add_mem' hf hg s hs := by simpa [add_mul] using (hf s hs).add (hg s hs)
  algebraMap_mem' c s _ := by
    rw [algebraMap_apply]
    exact (hasSum_coeff_single_mul_zpow 0 c s).summable
def LaurentSeries.eval (f : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, f.coeff n * s ^ n
theorem LaurentSeries.hasSum_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) (f.eval s) :=
  (hf s hs).hasSum
@[simp]
theorem LaurentSeries.eval_single (k : ℤ) (c s : ℂ) : eval (HahnSeries.single k c) s = c * s ^ k :=
  (hasSum_coeff_single_mul_zpow k c s).tsum_eq
@[simp]
theorem LaurentSeries.eval_zero_right (f : ℂ⸨X⸩) : f.eval 0 = f.coeff 0 := by
  simp [eval, zero_zpow_eq]
theorem LaurentSeries.eval_mul (hf : f ∈ convergent r) (hg : g ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    (f * g).eval s = f.eval s * g.eval s :=
  (hasSum_coeff_mul_mul_zpow hs.2 (hasSum_eval hf hs) (hasSum_eval hg hs)).tsum_eq
def LaurentSeries.evalHom (hs : s ∈ ball 0 r \ {0}) : convergent r →ₐ[ℂ] ℂ where
  toFun f := f.1.eval s
  map_one' := by simpa using eval_single 0 1 s
  map_mul' f g := eval_mul f.2 g.2 hs
  map_zero' := by simp [eval]
  map_add' f g := by simpa [eval, add_mul] using (f.2 s hs).tsum_add (g.2 s hs)
  commutes' c := by simp [algebraMap_apply]
open scoped FourierTransform in
theorem LaurentSeries.norm_coeff_mul_le {M : ℝ} (le : ∀ w ∈ sphere (0 : ℂ) ‖s‖,
    ∃ a, HasSum (fun n : ℤ ↦ f.coeff n * w ^ n) a ∧ ‖a‖ ≤ M) (n : ℤ) : ‖f.coeff n * s ^ n‖ ≤ M := by
  refine TorusFourier.norm_le_of_hasSum (e := fun n (_ : Unit) ↦ n)
    (c := fun n : ℤ ↦ f.coeff n * s ^ n) (fun _ _ eq ↦ congrFun eq ()) (fun t ↦ ?_) n
  simpa [mul_zpow, mul_assoc, Real.fourierChar_apply, ← Complex.exp_int_mul, mul_left_comm] using
    le (s * 𝐞 (t ())) (by simp)
theorem LaurentSeries.summableLocallyUniformlyOn_ball (hf : f ∈ convergent r) :
    SummableLocallyUniformlyOn (fun (n : ℤ) s ↦ f.coeff n * s ^ n) (ball 0 r) := by
  refine summableLocallyUniformlyOn_of_of_forall_exists_nhds fun s hs ↦ ?_
  obtain ⟨ρ, above, below⟩ := exists_between (mem_ball_zero_iff.1 hs)
  have pos : 0 < ρ := (norm_nonneg s).trans_lt above
  have majorant : Summable fun n : ℤ ↦ ‖f.coeff n‖ * ρ ^ n := by
    simpa [abs_of_pos pos] using (hf ρ (by simpa [abs_of_pos pos, pos.ne'])).norm
  refine ⟨ball 0 ρ, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by simpa)),
    (HasSumUniformlyOn.of_norm_le_summable_eventually majorant ?_).summableUniformlyOn⟩
  filter_upwards [(finite_Ico f.order 0).eventually_cofinite_notMem] with n hn t ht
  obtain low | nonneg : n < f.order ∨ 0 ≤ n := by grind
  · simp [HahnSeries.coeff_eq_zero_of_lt_order low]
  · grw [norm_mul, norm_zpow, zpow_le_zpow_left₀ nonneg (norm_nonneg t) (mem_ball_zero_iff.1 ht).le]
theorem LaurentSeries.analyticOnNhd_eval (hf : f ∈ convergent r) : AnalyticOnNhd ℂ f.eval (ball 0 r \ {0}) := by
  have isOpen : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine DifferentiableOn.analyticOnNhd ?_ isOpen
  exact ((summableLocallyUniformlyOn_ball hf).mono sdiff_subset).differentiableOn isOpen
    fun _ _ hs ↦ (differentiableAt_zpow.2 (.inl hs.2)).const_mul _
theorem LaurentSeries.differentiableOn_eval_of_zero_le_orderTop (hf : f ∈ convergent r)
    (regular : 0 ≤ f.orderTop) : DifferentiableOn ℂ f.eval (ball 0 r) := by
  refine (summableLocallyUniformlyOn_ball hf).differentiableOn isOpen_ball fun n s _ ↦ ?_
  obtain neg | nonneg := lt_or_ge n 0
  · simp [le_orderTop_iff.1 regular n neg]
  · exact (differentiableAt_zpow.2 (.inr nonneg)).const_mul _
theorem LaurentSeries.hasSum_deriv_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ (derivative ℂ f).coeff n * s ^ n) (deriv f.eval s) := by
  have partialSums (S : Finset ℤ) :
      DifferentiableOn ℂ (fun t ↦ ∑ n ∈ S, f.coeff n * t ^ n) (ball 0 r \ {0}) :=
    .fun_sum fun n _ ↦ (differentiableOn_zpow n _ (by simp)).const_mul _
  have termwise : HasSum (fun n : ℤ ↦ deriv (fun t ↦ f.coeff n * t ^ n) s) (deriv f.eval s) :=
    ((TendstoLocallyUniformlyOn.deriv
      ((summableLocallyUniformlyOn_ball hf).mono sdiff_subset).hasSumLocallyUniformlyOn
      (.of_forall partialSums) (isOpen_ball.sdiff isClosed_singleton)).tendsto_at hs).congr
      fun _ ↦ deriv_fun_sum fun _ _ ↦ (differentiableAt_zpow.2 (.inl hs.2)).const_mul _
  refine ((Equiv.addRight 1).hasSum_iff.mpr termwise).congr_fun fun n ↦ ?_
  simp [deriv_zpow, mul_assoc, mul_left_comm]
theorem LaurentSeries.derivative_mem_convergent (hf : f ∈ convergent r) : derivative ℂ f ∈ convergent r :=
  fun _ hs ↦ (hasSum_deriv_eval hf hs).summable
theorem LaurentSeries.hasDerivAt_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasDerivAt f.eval ((derivative ℂ f).eval s) s :=
  (analyticOnNhd_eval hf s hs).differentiableAt.hasDerivAt.congr_deriv
    (hasSum_deriv_eval hf hs).tsum_eq.symm
section NearZero
variable {f g : ℂ → ℂ} {φ ψ : ℂ⸨X⸩}
def LaurentSeries.HasSumNearZero (φ : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ s in 𝓝[≠] 0, HasSum (fun n : ℤ ↦ φ.coeff n * s ^ n) (f s)
theorem LaurentSeries.hasSumNearZero_single (n : ℤ) (c : ℂ) : HasSumNearZero (.single n c) (c * · ^ n) :=
  .of_forall (hasSum_coeff_single_mul_zpow n c)
theorem LaurentSeries.hasSumNearZero_const (c : ℂ) : (algebraMap ℂ ℂ⸨X⸩ c).HasSumNearZero fun _ ↦ c := by
  simpa [algebraMap_eq_hahnSeriesC] using hasSumNearZero_single 0 c
theorem LaurentSeries.hasSumNearZero_eval (mem : φ ∈ convergent 1) : φ.HasSumNearZero φ.eval :=
  eventually_of_mem (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) _) fun _ ↦ hasSum_eval mem
section
namespace LaurentSeries.HasSumNearZero
end LaurentSeries.HasSumNearZero
open LaurentSeries.HasSumNearZero
variable (h : φ.HasSumNearZero f)
include h
theorem LaurentSeries.HasSumNearZero.congr (eq : f =ᶠ[𝓝[≠] 0] g) : φ.HasSumNearZero g := (h.and eq).mono fun _ h ↦ h.2 ▸ h.1
theorem LaurentSeries.HasSumNearZero.add (hg : ψ.HasSumNearZero g) : (φ + ψ).HasSumNearZero fun s ↦ f s + g s :=
  (h.and hg).mono fun s h ↦ by simpa [add_mul] using h.1.add h.2
theorem LaurentSeries.HasSumNearZero.sub (hg : ψ.HasSumNearZero g) : (φ - ψ).HasSumNearZero fun s ↦ f s - g s :=
  (h.and hg).mono fun s h ↦ by simpa [sub_mul] using h.1.sub h.2
theorem LaurentSeries.HasSumNearZero.mul (hg : ψ.HasSumNearZero g) : (φ * ψ).HasSumNearZero fun s ↦ f s * g s := by
  filter_upwards [h, hg, self_mem_nhdsWithin] with s hf hg ne
  exact hasSum_coeff_mul_mul_zpow ne hf hg
theorem LaurentSeries.HasSumNearZero.pow (n : ℕ) : (φ ^ n).HasSumNearZero fun s ↦ f s ^ n := by
  induction n with
  | zero => simpa using hasSumNearZero_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem LaurentSeries.HasSumNearZero.zpow_mul (n : ℤ) : HasSumNearZero (.single n 1 * φ) fun s ↦ s ^ n * f s := by
  simpa only [one_mul] using (hasSumNearZero_single n 1).mul h
theorem LaurentSeries.HasSumNearZero.eval_eq : φ.eval =ᶠ[𝓝[≠] 0] f := h.mono fun _ ↦ HasSum.tsum_eq
theorem LaurentSeries.HasSumNearZero.analyticAt_eval (regular : 0 ≤ φ.orderTop) : AnalyticAt ℂ φ.eval 0 := by
  obtain ⟨r, pos, disc⟩ := mem_nhdsWithin_iff.1 h
  exact (differentiableOn_eval_of_zero_le_orderTop (fun s hs ↦ (disc hs).summable)
    regular).analyticAt (ball_mem_nhds 0 pos)
theorem LaurentSeries.HasSumNearZero.tendsto_coeff_zero (regular : 0 ≤ φ.orderTop) : Tendsto f (𝓝[≠] 0) (𝓝 (φ.coeff 0)) :=
  eval_zero_right φ ▸ (h.analyticAt_eval regular).continuousAt.continuousWithinAt.congr' h.eval_eq
theorem LaurentSeries.HasSumNearZero.tendsto_zpow_mul {n : ℤ} {c : ℂ} (start : StartsWith φ n c) :
    Tendsto (fun s ↦ s ^ (-n) * f s) (𝓝[≠] 0) (𝓝 c) := by
  have shifted : StartsWith (.single (-n) 1 * φ) 0 c := by
    simpa using (startsWith_single (-n) 1).mul start
  exact shifted.coeff_eq ▸ (h.zpow_mul _).tendsto_coeff_zero shifted.le
end
end NearZero
end
end
end
