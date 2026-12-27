import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RegionCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/-! Local rectangles for multiplication. The coordinates for the exponential
and for the output use the same integral basis, so the derivative of the
exponential at zero has determinant one. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
namespace Quartic5.LogGrid
open Semi

def solid (v : Space) : Prop := (∀ i, (evaluate v).1 i ≠ 0) ∧ (evaluate v).2 ≠ 0

def unity : Space := evaluate.symm 1

@[simp] lemma ev_unity : evaluate unity = 1 := evaluate.apply_symm_apply _

lemma solid_one : solid unity := by simp [solid]

def times (v : Space) : Space →ₗ[ℝ] Space :=
  evaluate.symm.toLinearEquiv.toLinearMap.comp ((LinearMap.mulLeft ℝ (evaluate v)).comp evaluate.toLinearEquiv.toLinearMap)

lemma ev_times (v w : Space) : evaluate (times v w) = evaluate v * evaluate w := evaluate.apply_symm_apply _

lemma times_comm (v w : Space) : times v w = times w v := by
  apply evaluate.injective
  rw [ev_times,ev_times,mul_comm]

lemma times_assoc (v w u : Space) : times (times v w) u = times v (times w u) := by
  apply evaluate.injective
  rw [ev_times,ev_times,ev_times,ev_times,mul_assoc]

lemma times_one (v : Space) : times v unity = v := by
  apply evaluate.injective
  rw [ev_times,ev_unity,mul_one]

lemma one_times (v : Space) : times unity v = v := by rw [times_comm,times_one]

lemma solid_mul {v w : Space} (hv : solid v) (hw : solid w) : solid (times v w) := by
  rw [solid, ev_times]
  exact ⟨fun i => mul_ne_zero (hv.1 i) (hw.1 i), mul_ne_zero hv.2 hw.2⟩

lemma solid_size {v : Space} (hv : solid v) : size v ≠ 0 :=
  mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr (hv.1 0)) (abs_ne_zero.mpr (hv.1 1)))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hv.2))

lemma times_inj {v : Space} (hv : solid v) : Function.Injective (times v) := by
  intro x y h
  have he := congrArg evaluate h
  rw [ev_times,ev_times] at he
  apply evaluate.injective
  exact Prod.ext (funext fun i => mul_left_cancel₀ (hv.1 i) (congrFun (congrArg Prod.fst he) i))
    (mul_left_cancel₀ hv.2 (congrArg Prod.snd he))

def linear {v : Space} (hv : solid v) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective (times v)
    ⟨times_inj hv,LinearMap.surjective_of_injective (times_inj hv)⟩).toContinuousLinearEquiv

def jac (v : Space) : ℝ := |LinearMap.det (times v)|

lemma jac_pos {v : Space} (hv : solid v) : 0 < jac v := by
  apply abs_pos.mpr
  exact (linear hv).toLinearEquiv.isUnit_det'.ne_zero

lemma jac_unity : jac unity = 1 := by
  have h : times unity = LinearMap.id := LinearMap.ext (one_times)
  rw [jac,h,LinearMap.det_id,abs_one]

def expA (x : Target) : Target := (fun i => Real.exp (x.1 i), Complex.exp x.2)

lemma expA_eq : expA = NormedSpace.exp := by
  funext x
  apply Prod.ext
  · funext i
    simp only [expA,Prod.fst_exp,Pi.coe_exp,Real.exp_eq_exp_ℝ]
  · simp only [expA,Prod.snd_exp,Complex.exp_eq_exp_ℂ]

lemma expA_open : IsOpenMap expA := by
  have h : ∀ᶠ _i : Rank.RayAxis in cofinite, Function.Surjective Real.exp := by
    rw [Filter.cofinite_eq_bot]; simp
  have hr : IsOpenMap Real.exp := fun _ hs =>
    Real.expPartialHomeomorph.isOpen_image_of_subset_source hs (Set.subset_univ _)
  exact (IsOpenMap.piMap (A:=fun _ : Rank.RayAxis => ℝ) (B:=fun _ => ℝ)
    (f:=fun _ => Real.exp) (fun _ => hr) h).prodMap Complex.isOpenMap_exp

lemma expA_smooth : ContDiff ℝ 1 expA := by
  unfold expA
  fun_prop

def pilot (x : Space) := evaluate.symm (expA (evaluate x))

lemma ev_pilot (x : Space) : evaluate (pilot x) = expA (evaluate x) := evaluate.apply_symm_apply _

lemma pilot_zero : pilot 0 = unity := by
  apply evaluate.injective
  rw [ev_pilot,ev_unity,map_zero,expA_eq,NormedSpace.exp_zero]

lemma pilot_solid (x : Space) : solid (pilot x) := by
  rw [solid,ev_pilot]
  exact ⟨fun _ => (Real.exp_pos _).ne', Complex.exp_ne_zero _⟩

lemma pilot_add (x y : Space) : pilot (x+y) = times (pilot x) (pilot y) := by
  apply evaluate.injective
  rw [ev_times,ev_pilot,ev_pilot,ev_pilot,map_add]
  exact Prod.ext (funext fun _ => Real.exp_add _ _) (Complex.exp_add _ _)

lemma pilot_open : IsOpenMap pilot :=
  evaluate.symm.isOpenMap.comp (expA_open.comp evaluate.isOpenMap)

lemma pilot_smooth : ContDiff ℝ 1 pilot :=
  evaluate.symm.contDiff.comp (expA_smooth.comp evaluate.contDiff)

lemma pilot_derivative : fderiv ℝ pilot 0 = 1 := by
  have h : HasFDerivAt expA (1 : Target →L[ℝ] Target) (evaluate 0) := by
    rw [map_zero,expA_eq]
    exact hasFDerivAt_exp_zero
  have hd := (evaluate.symm.hasFDerivAt.comp 0 (h.comp 0 evaluate.hasFDerivAt)).fderiv
  refine hd.trans ?_
  ext x i
  simp

def chart (v : Space) (x : Space) := times v (pilot x)

lemma ev_chart (v x : Space) : evaluate (chart v x) = evaluate v * expA (evaluate x) := by
  rw [chart,ev_times,ev_pilot]

lemma chart_zero (v : Space) : chart v 0 = v := by rw [chart,pilot_zero,times_one]

lemma chart_unity : chart unity = pilot := funext fun _ => one_times _

lemma chart_solid {v : Space} (hv : solid v) (x : Space) : solid (chart v x) :=
  solid_mul hv (pilot_solid _)

lemma chart_add (v x y : Space) : chart v (x+y) = chart (chart v x) y := by
  rw [chart,chart,chart,pilot_add,times_assoc]

lemma chart_mul (v w x y : Space) :
    times (chart v x) (chart w y) = chart (times v w) (x+y) := by
  apply evaluate.injective
  rw [ev_times,ev_chart,ev_chart,ev_chart,ev_times,map_add]
  rw [← ev_pilot,← ev_pilot,← map_add,← ev_pilot,pilot_add,ev_times]
  ring

lemma chart_smooth (v : Space) : ContDiff ℝ 1 (chart v) :=
  (times v).toContinuousLinearMap.contDiff.comp pilot_smooth

lemma chart_cont (v : Space) : Continuous (chart v) := (chart_smooth v).continuous

lemma chart_open {v : Space} (hv : solid v) : IsOpenMap (chart v) :=
  (linear hv).isOpenMap.comp pilot_open

def strip : Set Space := {x | |(evaluate x).2.im| < Real.pi}

lemma strip_open : IsOpen strip :=
  isOpen_lt (by fun_prop) continuous_const

lemma log_pilot {x : Space} (hx : x ∈ strip) :
    Complex.log (evaluate (pilot x)).2 = (evaluate x).2 := by
  rw [ev_pilot]
  exact Complex.log_exp (abs_lt.mp hx).1 (abs_lt.mp hx).2.le

lemma pilot_inj : Set.InjOn pilot strip := by
  intro x hx y hy h
  apply evaluate.injective
  apply Prod.ext
  · have he := congrArg evaluate h
    rw [ev_pilot,ev_pilot] at he
    exact funext fun i => Real.exp_injective (congrFun (congrArg Prod.fst he) i)
  · rw [← log_pilot hx,← log_pilot hy,h]

lemma chart_inj {v : Space} (hv : solid v) : Set.InjOn (chart v) strip :=
  fun _ hx _ hy h => pilot_inj hx hy (times_inj hv h)

lemma chart_vol (v : Space) (S : Set Space) :
    vol (chart v '' S) = jac v * vol (pilot '' S) := by
  rw [show chart v = times v ∘ pilot by rfl,Set.image_comp,vol,measureReal_def,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end Quartic5.LogGrid
end
