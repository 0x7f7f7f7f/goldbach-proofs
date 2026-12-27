import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RegionCM

/-! Local rectangles for multiplication. The coordinates for the exponential
and for the output use the same integral basis, so the derivative of the
exponential at zero has determinant one. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
namespace NineCM.LogGrid
open Semi

def solid (v : Space) : Prop := ∀ i, ev v i ≠ 0

def unity : Space := ev.symm 1

@[simp] lemma ev_unity : ev unity = 1 := ev.apply_symm_apply _

lemma solid_one : solid unity := by intro i; simp

def times (v : Space) : Space →ₗ[ℝ] Space :=
  ev.symm.toLinearEquiv.toLinearMap.comp ((LinearMap.mulLeft ℝ (ev v)).comp ev.toLinearEquiv.toLinearMap)

lemma ev_times (v w : Space) : ev (times v w) = ev v * ev w := ev.apply_symm_apply _

lemma times_comm (v w : Space) : times v w = times w v := by
  apply ev.injective
  rw [ev_times,ev_times,mul_comm]

lemma times_assoc (v w u : Space) : times (times v w) u = times v (times w u) := by
  apply ev.injective
  rw [ev_times,ev_times,ev_times,ev_times,mul_assoc]

lemma times_one (v : Space) : times v unity = v := by
  apply ev.injective
  rw [ev_times,ev_unity,mul_one]

lemma one_times (v : Space) : times unity v = v := by rw [times_comm,times_one]

lemma solid_mul {v w : Space} (hv : solid v) (hw : solid w) : solid (times v w) := by
  intro i
  rw [ev_times,Pi.mul_apply]
  exact mul_ne_zero (hv i) (hw i)

lemma times_inj {v : Space} (hv : solid v) : Function.Injective (times v) := by
  intro x y h
  have he := congrArg ev h
  rw [ev_times,ev_times] at he
  exact ev.injective (funext fun i => mul_left_cancel₀ (hv i) (congrFun he i))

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

def expA (x : Target) : Target := fun i => Complex.exp (x i)

lemma expA_eq : expA = NormedSpace.exp := by
  funext x i
  rw [expA,Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp (Pi.evalRingHom (fun _ : Places => ℂ) i)
    (continuous_apply i) x).symm

lemma expA_open : IsOpenMap expA := by
  have h : ∀ᶠ _i : Places in cofinite, Function.Surjective Complex.exp := by
    rw [Filter.cofinite_eq_bot]; simp
  exact IsOpenMap.piMap (A:=fun _ : Places => ℂ) (B:=fun _ => ℂ)
    (f:=fun _ => Complex.exp) (fun _ => Complex.isOpenMap_exp) h

lemma expA_smooth : ContDiff ℝ 1 expA := by
  apply contDiff_pi.mpr
  intro i
  exact Complex.contDiff_exp.comp (contDiff_apply ℝ (fun _ => ℂ) i)

def pilot (x : Space) := ev.symm (expA (ev x))

lemma ev_pilot (x : Space) : ev (pilot x) = expA (ev x) := ev.apply_symm_apply _

lemma pilot_zero : pilot 0 = unity := by
  apply ev.injective
  ext i
  simp [ev_pilot,expA]

lemma pilot_solid (x : Space) : solid (pilot x) := by
  intro i
  rw [ev_pilot]
  exact Complex.exp_ne_zero _

lemma pilot_add (x y : Space) : pilot (x+y) = times (pilot x) (pilot y) := by
  apply ev.injective
  rw [ev_times,ev_pilot,ev_pilot,ev_pilot,map_add]
  funext i
  exact Complex.exp_add _ _

lemma pilot_open : IsOpenMap pilot :=
  ev.symm.isOpenMap.comp (expA_open.comp ev.isOpenMap)

lemma pilot_smooth : ContDiff ℝ 1 pilot :=
  ev.symm.contDiff.comp (expA_smooth.comp ev.contDiff)

lemma pilot_derivative : fderiv ℝ pilot 0 = 1 := by
  have h : HasFDerivAt expA (1 : Target →L[ℝ] Target) (ev 0) := by
    rw [map_zero,expA_eq]
    exact hasFDerivAt_exp_zero
  have hd := (ev.symm.hasFDerivAt.comp 0 (h.comp 0 ev.hasFDerivAt)).fderiv
  refine hd.trans ?_
  ext x i
  simp

def chart (v : Space) (x : Space) := times v (pilot x)

lemma ev_chart (v x : Space) (i : Places) :
    ev (chart v x) i = ev v i * Complex.exp (ev x i) := by
  rw [chart,ev_times,ev_pilot]
  rfl

lemma chart_zero (v : Space) : chart v 0 = v := by rw [chart,pilot_zero,times_one]

lemma chart_unity : chart unity = pilot := funext fun _ => one_times _

lemma chart_solid {v : Space} (hv : solid v) (x : Space) : solid (chart v x) :=
  solid_mul hv (pilot_solid _)

lemma chart_add (v x y : Space) : chart v (x+y) = chart (chart v x) y := by
  rw [chart,chart,chart,pilot_add,times_assoc]

lemma chart_mul (v w x y : Space) :
    times (chart v x) (chart w y) = chart (times v w) (x+y) := by
  apply ev.injective
  funext i
  rw [ev_times,Pi.mul_apply,ev_chart,ev_chart,ev_chart,ev_times,Pi.mul_apply,map_add,
    Pi.add_apply,Complex.exp_add]
  ring

lemma chart_smooth (v : Space) : ContDiff ℝ 1 (chart v) :=
  (times v).toContinuousLinearMap.contDiff.comp pilot_smooth

lemma chart_cont (v : Space) : Continuous (chart v) := (chart_smooth v).continuous

lemma chart_open {v : Space} (hv : solid v) : IsOpenMap (chart v) :=
  (linear hv).isOpenMap.comp pilot_open

def strip : Set Space := {x | ∀ i, |(ev x i).im| < Real.pi}

lemma strip_open : IsOpen strip := by
  simp only [strip,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma log_pilot {x : Space} (hx : x ∈ strip) (i : Places) :
    Complex.log (ev (pilot x) i) = ev x i := by
  rw [ev_pilot]
  exact Complex.log_exp (abs_lt.mp (hx i)).1 (abs_lt.mp (hx i)).2.le

lemma pilot_inj : Set.InjOn pilot strip := by
  intro x hx y hy h
  exact ev.injective (funext fun i => by rw [← log_pilot hx,← log_pilot hy,h])

lemma chart_inj {v : Space} (hv : solid v) : Set.InjOn (chart v) strip :=
  fun _ hx _ hy h => pilot_inj hx hy (times_inj hv h)

lemma chart_vol (v : Space) (S : Set Space) :
    vol (chart v '' S) = jac v * vol (pilot '' S) := by
  rw [show chart v = times v ∘ pilot by rfl,Set.image_comp,vol,measureReal_def,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end NineCM.LogGrid
end
