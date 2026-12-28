import Conjectures.Goldbach.Bsd386Dispersion.Volume006
import Conjectures.Goldbach.Bsd386Dispersion.Volume015
import Conjectures.Goldbach.Bsd386Dispersion.Volume023
import Conjectures.Goldbach.Bsd386Dispersion.Volume025
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
universe v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
variable {D:Type u'} [Category.{v'} D] [Abelian D]
def push (f:X ⟶ Y) (S:Subobject X):Subobject Y:=
 imageSubobject (S.arrow ≫ f)
def pull (f:X ⟶ Y) (S:Subobject Y):Subobject X:=
 (Subobject.pullback f).obj S
abbrev quot (S:Subobject X):C:=cokernel S.arrow
abbrev proj (S:Subobject X):X ⟶ S.quot:=cokernel.π S.arrow
def fmap (F:C ⥤ D) (S:Subobject X):Subobject (F.obj X):=
 imageSubobject (F.map S.arrow)
end CurveBSD.CategoryTheory.Subobject
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
def grade (S T:Subobject X):C:=T.push S.proj
def gradeι (S T:Subobject X):grade S T ⟶ S.quot:=(T.push S.proj).arrow
def gradeπ (S T:Subobject X):(T:C) ⟶ grade S T:=
 factorThruImageSubobject (T.arrow ≫ S.proj)
instance (S T:Subobject X):Mono (gradeι S T):=
 show Mono (T.push S.proj).arrow from inferInstance
instance (S T:Subobject X):Epi (gradeπ S T):=
 show Epi (factorThruImageSubobject (T.arrow ≫ S.proj)) from inferInstance
@[simp]
lemma gradeπ_gradeι (S T:Subobject X):
  gradeπ S T ≫ gradeι S T=T.arrow ≫ S.proj:=
 imageSubobject_arrow_comp (T.arrow ≫ S.proj)
@[simp] lemma gradeπ_gradeι_assoc (S T:Subobject X)
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeπ S T ≫ gradeι S T ≫ BXw=T.arrow ≫ S.proj ≫ BXw:=by
 apply BX.Follow.two
 apply gradeπ_gradeι <;> assumption
end CurveBSD.CategoryTheory.Subobject
end
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open CategoryTheory Limits MonoidalCategory
open BSD.SharedCat
variable {C:Type*} [Category* C] [MonoidalCategory C] [HasImages C]
protected def tensor {X Y:C} (A:Subobject X) (B:Subobject Y):
  Subobject (X ⊗ Y):=
 imageSubobject (A.arrow ⊗ₘ B.arrow)
lemma tensor_mono {X Y:C} {A A':Subobject X} {B B':Subobject Y}
  (h₁:A≤A') (h₂:B≤B'):
  A.tensor B≤A'.tensor B':=by
 unfold Subobject.tensor
 simpa using imageSubobject_comp_le
  (ofLE _ _ h₁ ⊗ₘ ofLE _ _ h₂) (A'.arrow ⊗ₘ B'.arrow)
variable {ι:Type*} [Finite ι] {X:ι → C}
def tensorAll (A : ∀ i,Subobject (X i)):
  Subobject (tensorPi X):=
 imageSubobject (tensorPi.map (fun i => (A i).arrow))
lemma tensorAll_mono {A B : ∀ i,Subobject (X i)} (h : ∀ i,A i≤B i):
  tensorAll A≤tensorAll B:=by
 unfold tensorAll
 simpa using imageSubobject_comp_le
  (tensorPi.map (fun i => ofLE _ _ (h i))) (tensorPi.map (fun i => (B i).arrow))
end CurveBSD.CategoryTheory.Subobject
end
section
open Filter
namespace CurveBSD.BSD.P1
open MeasureTheory Set Filter Complex
open scoped Topology
def gammaNoise (z:ℂ) (t:ℝ):ℂ:=
 (exp (-2*t)-exp (-z*t))/(1-exp (-2*t))
private def fr (w z:ℂ) (t:ℝ):ℂ:=
 (exp (-w*t)-exp (-z*t))/t
private lemma exp_le {δ t:ℝ} (ht:0<t) {z:ℂ} (hz:δ≤z.re):
  ‖exp (-z*t)‖ ≤ Real.exp (-δ*t):=by
 simp only [norm_exp,mul_re,ofReal_re,neg_re,ofReal_im,mul_zero,sub_zero]
 gcongr
private lemma deriv_fr (w z:ℂ) {t:ℝ} (ht:0<t):
  HasDerivAt (fun y => fr w y t) (exp (-z*t)) z:=by
 have hne:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
 unfold fr
 convert! (((hasDerivAt_id' z).neg.mul_const (t:ℂ)).cexp.const_sub _).div_const (t:ℂ)
  using 1
 simp only [Pi.neg_apply]
 field_simp
private lemma fr_le {δ:ℝ} {w z:ℂ} (hw:δ≤w.re) (hz:δ≤z.re)
  {t:ℝ} (ht:0<t):
  ‖fr w z t‖ ≤ ‖z-w‖ * Real.exp (-δ*t):=by
 have hc:Convex ℝ {y:ℂ | δ≤y.re}:=
  convex_halfSpace_ge reLm.isLinear _
 simpa only [show fr w w t=0 by simp [fr],sub_zero,mul_comm] using
  hc.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun y _ => (deriv_fr w y ht).hasDerivWithinAt)
   (fun _ hy => exp_le ht hy) hw hz
private lemma fr_meas (w z:ℂ):Measurable (fr w z):=by unfold fr; fun_prop
private lemma fr_int {w z:ℂ} (hw:0<w.re) (hz:0<z.re):
  Integrable (fr w z) (volume.restrict (Ioi 0)):=
 ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr <| lt_min hw hz) 0).integrable.const_mul _).mono'
  (fr_meas ..).aestronglyMeasurable
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => fr_le (min_le_left ..) (min_le_right ..) h)
private lemma integral_fr {w z:ℂ} (hw:0<w.re) (hz:0<z.re):
  (∫ t:ℝ in Ioi 0,fr w z t)=log z-log w:=by
 let F y := ∫ t:ℝ in Ioi 0,fr w y t
 have op (a:ℝ):IsOpen {y:ℂ | a<y.re}:=continuous_re.isOpen_preimage _ isOpen_Ioi
 have hF (y:ℂ) (hy:0<y.re):HasDerivAt F y⁻¹ y:=by
  have e:(∫ t:ℝ in Ioi 0,exp (-y*t))=y⁻¹:=by
   rw [integral_exp_mul_complex_Ioi (by simpa using hy)]
   simp
  rw [← e]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fr w)
   ((op _).mem_nhds (half_lt_self hy))
   (Eventually.of_forall fun _ => (fr_meas ..).aestronglyMeasurable)
   (fr_int hw hy) (F':=fun u t => exp (-u*t)) (by fun_prop)
   ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht _ hu => exp_le ht (le_of_lt hu))
   (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hy)) 0)
   ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht u _ => deriv_fr w u ht)).2
 have hG (y:ℂ) (hy:0<y.re):HasDerivAt (fun u => log u-log w) y⁻¹ y:=
  (hasDerivAt_log (Or.inl hy)).sub_const _
 exact (op 0).eqOn_of_deriv_eq (convex_halfSpace_gt reLm.isLinear _).isPreconnected
  (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
  (fun y hy => (hG y hy).differentiableAt.differentiableWithinAt)
  (fun y hy => (hF y hy).deriv.trans (hG y hy).deriv.symm)
  hw (by simp [F,fr]) hz
private lemma fr_norm_majorant {δ:ℝ} {w z:ℂ}
  (hw:δ≤w.re) (hz:δ≤z.re) {D:ℝ} (hD : ‖z-w‖ ≤ D)
  {t:ℝ} (ht:0<t):
  ‖fr w z t‖ ≤ 3*(fr δ (δ+D) t).re:=by
 have hD0:0≤D:=(norm_nonneg _).trans hD
 let u:=D*t
 have hu:0≤u:=mul_nonneg hD0 ht.le
 have h1:=(fr_le hw hz ht).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
 have h2 : ‖fr w z t‖ * t≤2*Real.exp (-δ*t):=by
  rw [fr,norm_div,norm_real,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ ht.ne',two_mul]
  exact (norm_sub_le ..).trans (add_le_add (exp_le ht hw) (exp_le ht hz))
 have h3:u≤(u+1)*(1-Real.exp (-u)):=by
  rw [mul_sub,mul_one,Real.exp_neg]
  linarith [show (u+1)*(Real.exp u)⁻¹≤1 by
   rw [← div_eq_mul_inv]
   exact (div_le_one (Real.exp_pos _)).mpr (Real.add_one_le_exp u)]
 have e:fr δ (δ+D) t=(((1-Real.exp (-u))*Real.exp (-δ*t)/t:ℝ):ℂ):=by
  dsimp [u,fr]
  push_cast
  rw [show -(δ+D:ℂ)*t = -(D*(t:ℂ))+(-δ:ℂ)*t by ring,exp_add]
  ring
 rw [e,ofReal_re, ← mul_div_assoc,le_div_iff₀ ht]
 apply le_of_mul_le_mul_left _ (show 0<u+1 by positivity)
 calc
  _≤3*u*Real.exp (-δ*t):=by
   linear_combination t*h1+u*h2
  _≤_:=by linear_combination 3*Real.exp (-δ*t)*h3
private lemma integral_norm_fr_le {δ:ℝ} {w z:ℂ} (hδ:0<δ)
  (hw:δ≤w.re) (hz:δ≤z.re) {D:ℝ} (hD : ‖z-w‖ ≤ D):
  (∫ t:ℝ in Ioi 0, ‖fr w z t‖)≤3*(Real.log (δ+D)-Real.log δ):=by
 have hD0:0≤D:=(norm_nonneg _).trans hD
 have h1:0<(δ:ℂ).re:=hδ
 have h2:0<(δ+D:ℂ).re:=by simpa using add_pos_of_pos_of_nonneg hδ hD0
 refine (integral_mono_ae (fr_int (hδ.trans_le hw) (hδ.trans_le hz)).norm
  ((fr_int h1 h2).re.const_mul _)
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ => fr_norm_majorant hw hz hD)).trans ?_
 rw [integral_const_mul,integral_re (fr_int h1 h2),integral_fr h1 h2,
  ← ofReal_add, ← ofReal_log hδ.le, ← ofReal_log (by positivity),
  ← ofReal_sub]
 exact le_rfl
lemma gammaNoise_measurable:Measurable (Function.uncurry gammaNoise):=by
 unfold Function.uncurry gammaNoise
 fun_prop
private lemma inv_bound {x:ℝ} (hx:0<x):
  |1/(1-Real.exp (-x))-1/x| ≤ 1:=by
 have p:0<1-Real.exp (-x):=by simpa using hx
 rw [div_sub_div _ _ p.ne' hx.ne',abs_div,abs_of_pos (mul_pos p hx),
  div_le_one (mul_pos p hx)]
 have hn:0≤1*x-(1-Real.exp (-x))*1:=by
  linarith [Real.add_one_le_exp (-x)]
 rw [abs_of_nonneg hn]
 have e:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
 rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at e
 linarith
private lemma kernel_error {δ:ℝ} (hδ:δ≤2) {z:ℂ} (hz:δ≤z.re)
  {t:ℝ} (ht:0<t):
  ‖2*gammaNoise z t-fr 2 z t‖ ≤ 4*Real.exp (-δ*t):=by
 have e:2*gammaNoise z t-fr 2 z t =
   2*(exp (-2*t)-exp (-z*t)) *
   ((1/(1-Real.exp (-(2*t)))-1/(2*t):ℝ):ℂ):=by
  unfold gammaNoise fr
  push_cast
  rw [← neg_mul]
  rw [← div_div]
  ring
 rw [e,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,norm_ofNat]
 calc
  _≤2*(Real.exp (-δ*t)+Real.exp (-δ*t))*1:=by
   gcongr
   · exact (norm_sub_le ..).trans (add_le_add (exp_le ht (by simpa using hδ)) (exp_le ht hz))
   · exact inv_bound (by positivity)
  _=_:=by ring
private lemma kernel_le {δ:ℝ} (hδ:δ≤2) {z:ℂ} (hz:δ≤z.re)
  {t:ℝ} (ht:0<t):
  ‖gammaNoise z t‖ ≤ 4*Real.exp (-δ*t) + ‖fr 2 z t‖ := by
 have h:=norm_add_le (2*gammaNoise z t-fr 2 z t) (fr 2 z t)
 rw [sub_add_cancel,norm_mul,norm_ofNat] at h
 linarith [kernel_error hδ hz ht,norm_nonneg (gammaNoise z t)]
lemma integrableOn_gammaNoise {z:ℂ} (hz:0<z.re):
  IntegrableOn (gammaNoise z) (Ioi 0):=by
 have hm:Measurable (gammaNoise z):=by unfold gammaNoise; fun_prop
 exact (((integrableOn_exp_mul_Ioi
  (neg_lt_zero.mpr <| lt_min (by norm_num:(0:ℝ)<2) hz) 0).integrable.const_mul
  4).add (fr_int (by norm_num:0<(2:ℂ).re) hz).norm).mono' hm.aestronglyMeasurable
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ =>
   kernel_le (min_le_left ..) (min_le_right ..))
private lemma half_re_pos {z:ℂ} (hz:0<z.re):0<(z/2).re:=by
 simpa using half_pos hz
private lemma one_sub_exp_pos {t:ℝ} (ht:0<t):0<1-Real.exp (-2*t):=by
 simpa using show -2*t<0 by linarith
private lemma beta_sub {z:ℂ} (hz:0<z.re) {h:ℝ} (hh:0<h):
  betaIntegral 1 h-betaIntegral (z/2) h =
   ∫ t:ℝ in Ioi 0,(2*gammaNoise z t)*(((1-Real.exp (-2*t))^h:ℝ):ℂ):=by
 have hh':0<(h:ℂ).re:=hh
 rw [betaIntegral,betaIntegral, ← intervalIntegral.integral_sub
  (betaIntegral_convergent (by simp) hh') (betaIntegral_convergent (half_re_pos hz) hh'),
  intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 let f (t:ℝ):=Real.exp (-2*t)
 have him:f '' Ioi 0=Ioo 0 1:=by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨Real.exp_pos _,sub_pos.mp (one_sub_exp_pos ht)⟩
  · rintro ⟨hy,hy1⟩
    refine ⟨-Real.log y/2,half_pos (neg_pos.mpr (Real.log_neg hy hy1)), ?_⟩
    unfold f
    rw [show -2*(-Real.log y/2)=Real.log y by ring,Real.exp_log hy]
 have hinj:InjOn f (Ioi 0):=by intro x _ y _; simp [f]
 rw [← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
  (f':=fun t => f t*(-2)) _ hinj]
 · apply setIntegral_congr_fun measurableSet_Ioi
   intro t ht
   have ft:0<f t:=Real.exp_pos _
   have ft':0<1-f t:=one_sub_exp_pos ht
   have hn:(f t:ℂ)≠0:=by exact_mod_cast ft.ne'
   have hn':1-(f t:ℂ)≠0:=by exact_mod_cast ft'.ne'
   have e1:(f t:ℂ)^(z/2)=exp (-z*t):=by
    rw [cpow_def_of_ne_zero hn, ← ofReal_log ft.le]
    simp only [f,Real.log_exp]
    push_cast
    congr 1
    ring
   dsimp only
   rw [real_smul,abs_of_neg (mul_neg_of_pos_of_neg ft (by norm_num)),sub_self,cpow_zero,
    cpow_sub _ _ hn',cpow_sub _ _ hn,e1,cpow_one,cpow_one,
    ofReal_cpow ft'.le,gammaNoise,
    ← show (f t:ℂ)=exp (-2*t) by unfold f; push_cast; rfl]
   push_cast
   field_simp
 · intro t _
   exact ((by simpa [f] using (((hasDerivAt_id' t).const_mul (-2)).exp)):
    HasDerivAt f (f t*(-2)) t).hasDerivWithinAt
private lemma beta_tendsto_integral {z:ℂ} (hz:0<z.re):
  Tendsto (fun h:ℝ => betaIntegral 1 h-betaIntegral (z/2) h) (𝓝[>] 0)
   (𝓝 (2 * ∫ t:ℝ in Ioi 0,gammaNoise z t)):=by
 rw [← integral_const_mul]
 refine Tendsto.congr' (EventuallyEq.symm <|
  eventually_nhdsWithin_of_forall fun _ hh => beta_sub hz hh) ?_
 refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
  ((integrableOn_gammaNoise hz).integrable.const_mul 2).norm ?_
 · exact Eventually.of_forall fun h => by unfold gammaNoise; fun_prop
 · filter_upwards [self_mem_nhdsWithin] with h hh
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (one_sub_exp_pos ht).le _)]
   exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (one_sub_exp_pos ht).le
    (sub_le_self _ (Real.exp_pos _).le) (le_of_lt hh))
 · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have h:ContinuousAt (fun x:ℝ => (1-Real.exp (-2*t))^x) 0:=
    continuousAt_const.rpow continuousAt_id (Or.inl (one_sub_exp_pos ht).ne')
   simpa [Function.comp_def] using (continuous_ofReal.continuousAt.comp h).tendsto.mono_left
    (show 𝓝[>] 0≤_ from nhdsWithin_le_nhds) |>.const_mul (2*gammaNoise z t)
private lemma diff_gamma {z:ℂ} (hz:0<z.re):DifferentiableAt ℂ Gamma z:=by
 apply differentiableAt_Gamma
 rintro m rfl
 simp at hz
 exact not_lt_of_ge (Nat.cast_nonneg _) hz
private lemma gamma_sub_beta_tendsto {z:ℂ} (hz:0<z.re):
  Tendsto (fun h:ℝ => Gamma h-betaIntegral z h) (𝓝[>] 0) (𝓝 (logDeriv Gamma z)):=by
 have p:Tendsto (ofReal:ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using (continuous_ofReal.tendsto 0).mono_left (show 𝓝[>] 0≤_ from nhdsWithin_le_nhds)
  · exact eventually_nhdsWithin_of_forall fun x hx => ofReal_ne_zero.mpr (ne_of_gt hx)
 have c:Tendsto (fun h => Gamma (z+h)) (𝓝[≠] 0) (𝓝 (Gamma z)):=
  (diff_gamma hz).continuousAt.tendsto.comp
   (by simpa using (tendsto_id'.mpr (show 𝓝[≠] (0:ℂ)≤_ from nhdsWithin_le_nhds)).const_add z)
 rw [logDeriv_apply, ← one_mul (_/_)]
 refine ((tendsto_self_mul_Gamma_nhds_zero.mul
  ((diff_gamma hz).hasDerivAt.tendsto_slope_zero.div c (Gamma_ne_zero_of_re_pos hz))).comp p).congr' ?_
 filter_upwards [self_mem_nhdsWithin] with h hh
 have hh':0<(h:ℂ).re:=hh
 have hn:(h:ℂ)≠0:=ofReal_ne_zero.mpr (ne_of_gt hh)
 have hn':Gamma (z+h)≠0:=Gamma_ne_zero_of_re_pos (by simpa using add_pos hz hh')
 dsimp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,smul_eq_mul]
 rw [betaIntegral_eq_Gamma_mul_div _ _ hz hh']
 field_simp
private lemma digamma_eq {z:ℂ} (hz:0<z.re):
  logDeriv Gamma (z/2)-logDeriv Gamma 1 =
   2 * ∫ t:ℝ in Ioi 0,gammaNoise z t:=by
 refine tendsto_nhds_unique ?_ (beta_tendsto_integral hz)
 refine ((gamma_sub_beta_tendsto (half_re_pos hz)).sub
  (gamma_sub_beta_tendsto (by simp))).congr' (Eventually.of_forall fun h => ?_)
 dsimp only
 ring
lemma logDeriv_Gammaℝ {z:ℂ} (hz:0<z.re):
  logDeriv Gammaℝ z=(logDeriv Gamma (z/2)-log Real.pi)/2:=by
 have hd:HasDerivAt (fun w:ℂ => w/2) (1/2) z:=(hasDerivAt_id' z).div_const 2
 have hΓ:=((diff_gamma (half_re_pos hz)).hasDerivAt.comp z hd)
 have hπ:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
 have hne:(Real.pi:ℂ)^(-z/2)≠0:=by
  rw [cpow_def_of_ne_zero hπ]; exact exp_ne_zero _
 have hp:=((hasDerivAt_id' z).neg.div_const 2).const_cpow (Or.inl hπ)
 have hΓne:=Gamma_ne_zero_of_re_pos (half_re_pos hz)
 rw [logDeriv_apply,logDeriv_apply]
 unfold Gammaℝ
 rw [show deriv (fun w:ℂ => (Real.pi:ℂ)^(-w/2)*Gamma (w/2)) z=_
  from (hp.mul hΓ).deriv]
 dsimp only [Pi.neg_apply,Function.comp_apply]
 field_simp
 ring
lemma logDeriv_Gammaℝ_eq_integral {z:ℂ} (hz:0<z.re):
  logDeriv Gammaℝ z=logDeriv Gammaℝ 2 + ∫ t:ℝ in Ioi 0,gammaNoise z t:=by
 rw [logDeriv_Gammaℝ hz,logDeriv_Gammaℝ (by simp),div_self (by norm_num:(2:ℂ)≠0)]
 linear_combination (digamma_eq hz)/2
lemma norm_logDeriv_Gammaℝ_sub_log_le (a:ℝ) (ha:0<a):
  ∃ C>(0:ℝ), ∀ z:ℂ,a≤z.re → ‖2*logDeriv Gammaℝ z-log z‖ ≤ C:=by
 let δ:=min a 2
 have hδ:0<δ:=lt_min ha (by norm_num)
 refine ⟨‖2*logDeriv Gammaℝ 2-log 2‖ + 4*(1/δ),by positivity, ?_⟩
 intro z hz
 have hz':=ha.trans_le hz
 rw [logDeriv_Gammaℝ_eq_integral hz',mul_add,
  show ∀ x:ℂ,2*logDeriv Gammaℝ 2+x-log z =
   2*logDeriv Gammaℝ 2-log 2+(x-(log z-log 2)) by intro; ring]
 refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
 have hw:0<(2:ℂ).re:=by simp
 rw [← integral_fr hw hz', ← integral_const_mul,
  ← integral_sub ((integrableOn_gammaNoise hz').integrable.const_mul 2) (fr_int hw hz')]
 refine (norm_integral_le_of_norm_le
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).integrable.const_mul 4)
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ =>
   kernel_error (min_le_right ..) ((min_le_left ..).trans hz))).trans ?_
 rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hδ)]
 simp
private lemma log_shift {x y k:ℝ} (hx:0<x) (hy:0<y) (h:x≤y+k*y):
  Real.log x-Real.log y≤k:=by
 rw [← Real.log_div hx.ne' hy.ne']
 refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
 rw [sub_le_iff_le_add,div_le_iff₀ hy]
 linarith
lemma norm_logDeriv_Gammaℝ_sub_le (a b:ℝ) (ha:0<a):
  ∃ C>(0:ℝ), ∀ z:ℂ,z.re∈Icc a b →
   ‖2*logDeriv Gammaℝ z-Real.log (2 + |z.im|)‖ ≤ C:=by
 obtain ⟨C,hC,H⟩:=norm_logDeriv_Gammaℝ_sub_log_le a ha
 refine ⟨C+(|b| + 2/a+Real.pi),by positivity, ?_⟩
 rintro z ⟨hz,hb⟩
 rw [← sub_add_sub_cancel (2*logDeriv Gammaℝ z) (log z)]
 refine (norm_add_le ..).trans (add_le_add (H _ hz) ?_)
 refine (norm_le_abs_re_add_abs_im _).trans ?_
 rw [sub_re,ofReal_re,log_re,sub_im,ofReal_im,log_im,sub_zero]
 have hn:a ≤ ‖z‖ := hz.trans (re_le_norm _)
 have hn':=ha.trans_le hn
 refine add_le_add (abs_sub_le_iff.mpr ⟨log_shift hn' (by positivity) ?_,
  log_shift (by positivity) hn' ?_⟩) (abs_arg_le_pi _)
 · refine (norm_le_abs_re_add_abs_im _).trans ?_
   rw [abs_of_pos (ha.trans_le hz)]
   have : |b| * 1≤(|b| + 2/a)*(2 + |z.im|):=by
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · linarith [abs_nonneg z.im]
   linarith [le_abs_self b]
 · have:2≤(|b| + 2/a) * ‖z‖ := by
    calc
     _=(2/a)*a:=(div_mul_cancel₀ _ ha.ne').symm
     _≤_:=by gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
   linarith [abs_im_le_norm z]
private lemma noise_majorant (a b:ℝ) (ha:0<a):
  ∃ C>(0:ℝ), ∀ z:ℂ,a≤z.re → ∀ X:ℝ,2≤X → ‖z‖ ≤ X+b →
   ‖logDeriv Gammaℝ 2‖ + (∫ t:ℝ in Ioi 0, ‖gammaNoise z t‖)≤C*Real.log X:=by
 let δ:=min a 2
 have hδ:0<δ:=lt_min ha (by norm_num)
 let A := ‖logDeriv Gammaℝ 2‖ + 4*(1/δ)+3*(|b| + 4 + |Real.log δ|)
 have hA:0≤A:=by unfold A; positivity
 have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
 refine ⟨A/Real.log 2+3,by positivity, ?_⟩
 intro z hz X hX hn
 have hz':=ha.trans_le hz
 have hzδ:δ≤z.re:=(min_le_left ..).trans hz
 have h2:δ≤2:=min_le_right ..
 have h:=integral_mono_ae (integrableOn_gammaNoise hz').integrable.norm
  (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).integrable.const_mul 4).add
   (fr_int (by norm_num:0<(2:ℂ).re) hz').norm)
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ => kernel_le h2 hzδ)
 dsimp only [Pi.add_apply] at h
 rw [integral_add ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).integrable.const_mul 4)
   (fr_int (by norm_num:0<(2:ℂ).re) hz').norm,
  integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hδ),
  mul_zero,Real.exp_zero,neg_div_neg_eq] at h
 have hf:=integral_norm_fr_le hδ (by simpa using h2:δ≤(2:ℂ).re) hzδ
  (show ‖z-2‖ ≤ ‖z‖ + 2 by simpa using norm_sub_le z 2)
 have hx:Real.log (δ+(‖z‖ + 2))-Real.log X ≤ |b| + 4:=by
  apply log_shift (by positivity) (by linarith)
  nlinarith [le_abs_self b,abs_nonneg b]
 calc
  _≤A+3*Real.log X:=by
   dsimp only [A]
   linarith [neg_le_abs (Real.log δ)]
  _≤_:=by
   rw [add_mul]
   refine add_le_add ?_ le_rfl
   rw [div_mul_eq_mul_div,le_div_iff₀ hlog]
   exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hX) hA
private lemma strip_majorant (a b:ℝ) (ha:0<a):
  ∃ C>(0:ℝ), ∀ z:ℂ,z.re∈Icc a b →
   ‖logDeriv Gammaℝ 2‖ + (∫ t:ℝ in Ioi 0, ‖gammaNoise z t‖) ≤
    C*Real.log (2 + |z.im|):=by
 obtain ⟨C,hC,H⟩:=noise_majorant a b ha
 refine ⟨C,hC,fun z hz => H z hz.1 _ (le_add_of_nonneg_right (abs_nonneg _)) ?_⟩
 refine (norm_le_abs_re_add_abs_im _).trans ?_
 rw [abs_of_pos (ha.trans_le hz.1)]
 linarith [hz.2]
private lemma logDeriv_le {z:ℂ} (hz:0<z.re):
  ‖logDeriv Gammaℝ z‖ ≤ ‖logDeriv Gammaℝ 2‖ + (∫ t:ℝ in Ioi 0, ‖gammaNoise z t‖):=by
 rw [logDeriv_Gammaℝ_eq_integral hz]
 exact (norm_add_le ..).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))
lemma norm_logDeriv_Gammaℝ_le (a b:ℝ) (ha:0<a):
  ∃ C>(0:ℝ), ∀ z:ℂ,z.re∈Icc a b →
   ‖logDeriv Gammaℝ z‖ ≤ C*Real.log (2 + |z.im|):=by
 obtain ⟨C,hC,H⟩:=strip_majorant a b ha
 exact ⟨C,hC,fun z hz => (logDeriv_le (ha.trans_le hz.1)).trans (H z hz)⟩
lemma integral_norm_gammaNoise_le (a b:ℝ) (ha:0<a):
  ∃ C>(0:ℝ), ∀ z:ℂ,z.re∈Icc a b →
   (∫ t:ℝ in Ioi 0, ‖gammaNoise z t‖)≤C*Real.log (2 + |z.im|):=by
 obtain ⟨C,hC,H⟩:=strip_majorant a b ha
 exact ⟨C,hC,fun z hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (H z hz)⟩
end CurveBSD.BSD.P1
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.P1
open scoped Matrix Matrix.Norms.Frobenius
variable {m n:Type*} [Fintype m] [Fintype n]
lemma matrix_norm_sq_sum (A:Matrix m n ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2:=by
 rw [Matrix.frobenius_norm_def]
 simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
 exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
lemma trace_mul_conjTranspose (A:Matrix m n ℂ):
  (A*Aᴴ).trace = ↑(‖A‖ ^ 2:ℝ):=by
 rw [matrix_norm_sq_sum]
 simp [Matrix.trace,Matrix.mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]
lemma matrix_norm_sq (A:Matrix m n ℂ):
  ‖A‖ ^ 2=(A*Aᴴ).trace.re:=by
 rw [trace_mul_conjTranspose,Complex.ofReal_re]
namespace HilbertSchmidt
scoped instance:InnerProductSpace ℂ (Matrix m n ℂ) :=
 { inner A B:=(B*Aᴴ).trace
 , norm_sq_eq_re_inner:=matrix_norm_sq
 , conj_inner_symm A B:=by
    change star (A*Bᴴ).trace=(B*Aᴴ).trace
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
     Matrix.conjTranspose_conjTranspose]
 , add_left A B C:=by
    change (C*(A+B)ᴴ).trace=(C*Aᴴ).trace+(C*Bᴴ).trace
    rw [Matrix.conjTranspose_add,Matrix.mul_add,Matrix.trace_add]
 , smul_left A B r:=by
    change (B*(r•A)ᴴ).trace=star r*(B*Aᴴ).trace
    rw [Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] }
end HilbertSchmidt
open scoped HilbertSchmidt
lemma norm_trace_mul_conjTranspose_le (A B:Matrix m n ℂ):
  ‖(B*Aᴴ).trace‖ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm (𝕜:=ℂ) A B
variable {k:Type*} [Fintype k]
lemma norm_mul_of_unitary [DecidableEq n] (A:Matrix m n ℂ)
  (U:Matrix n k ℂ) (hU:U*Uᴴ=1) : ‖A*U‖ = ‖A‖ := by
 apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw [matrix_norm_sq,matrix_norm_sq,Matrix.conjTranspose_mul,Matrix.mul_assoc,
   ← Matrix.mul_assoc U,hU,Matrix.one_mul]
lemma norm_mul_of_unitary_left [DecidableEq m] (A:Matrix m n ℂ)
  (U:Matrix k m ℂ) (hU:Uᴴ*U=1) : ‖U*A‖ = ‖A‖ := by
 rw [← Matrix.frobenius_norm_conjTranspose,Matrix.conjTranspose_mul,
   norm_mul_of_unitary,Matrix.frobenius_norm_conjTranspose]
 rw [Matrix.conjTranspose_conjTranspose]
 exact hU
lemma norm_sq_of_unitary [DecidableEq m] (A:Matrix m n ℂ) (hA:A*Aᴴ=1):
  ‖A‖ ^ 2=(Fintype.card m:ℝ):=by
 rw [matrix_norm_sq,hA]
 simp
end CurveBSD.BSD.P1
end
end
end
namespace CurveBSD.BSD.P1
open MeasureTheory
lemma integrable_weight:Integrable (fun y:ℝ => 1/(1 + |y|)^2):=by
 have h:Integrable (fun y:ℝ => (1 + ‖y‖)^(-(2:ℝ))):=
  integrable_one_add_norm (by simp)
 refine h.congr (ae_of_all _ fun y => ?_)
 dsimp only
 rw [Real.rpow_neg (by positivity)]
 norm_num
lemma integrable_log_weight:
  Integrable (fun y:ℝ => Real.log (2 + |y|)/(1 + |y|)^2):=by
 have h:Integrable (fun y:ℝ => (1 + ‖y‖)^(-(2-1/2:ℝ))):=
  integrable_one_add_norm (by norm_num)
 refine ((integrable_weight.const_mul (Real.log 2)).add (h.div_const (1/2))).mono'
  (by apply Continuous.aestronglyMeasurable; fun_prop (disch:=intro; positivity))
  (ae_of_all _ fun y => ?_)
 have he:Real.log (2 + |y|)≤Real.log 2+(1 + |y|)^(1/2:ℝ)/(1/2):=by
  refine le_trans (Real.log_le_log (by positivity)
   (show 2 + |y| ≤ 2*(1 + |y|) by linarith [abs_nonneg y])) ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  gcongr
  exact Real.log_le_rpow_div (by positivity) (by norm_num)
 have hp:0≤Real.log (2 + |y|):=Real.log_nonneg (by linarith [abs_nonneg y])
 rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 refine (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_
 rw [Pi.add_apply,Real.norm_eq_abs,neg_sub,Real.rpow_sub (by positivity),
  Real.rpow_two]
 ring
variable {ι α E:Type*} [MeasurableSpace α] {μ:Measure α}
 [NormedAddCommGroup E] [CompleteSpace E]
 {F:ι → α → E} {f:α → E} {c:ι → ℝ} {g:α → ℝ}
open scoped ENNReal
lemma integrable_tsum [Countable ι] (hF : ∀ i,Integrable (F i) μ)
  (hs:Summable fun i => ∫ x, ‖F i x‖ ∂μ):
  Integrable (fun x => ∑' i,F i x) μ:=by
 refine ⟨AEStronglyMeasurable.tsum (fun i => (hF i).1), ?_⟩
 calc
  ∫⁻ x, ‖∑' i,F i x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ:=
   lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
  _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ:=lintegral_tsum fun i => (hF i).1.enorm
  _=ENNReal.ofReal (∑' i, ∫ x, ‖F i x‖ ∂μ):=by
   rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
   exact tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
  _<⊤:=ENNReal.ofReal_lt_top
variable [NormedSpace ℝ E]
lemma integrable_hasSum_integral_norm [Countable ι]
  (hF : ∀ i,Integrable (F i) μ)
  (hs : ∀ᵐ x ∂μ,HasSum (fun i => F i x) (f x))
  (h:Summable fun i => ∫ x, ‖F i x‖ ∂μ):
  Integrable f μ∧HasSum (fun i => ∫ x,F i x ∂μ) (∫ x,f x ∂μ):=by
 have he:(fun x => ∑' i,F i x) =ᵐ[μ] f:=hs.mono fun _ hx => hx.tsum_eq
 refine ⟨(integrable_tsum hF h).congr he, ?_⟩
 rw [← integral_congr_ae he]
 exact hasSum_integral_of_summable_integral_norm hF h
lemma integrable_hasSum_integral
  (hF : ∀ i,AEStronglyMeasurable (F i) μ)
  (hs : ∀ᵐ x ∂μ,HasSum (fun i => F i x) (f x))
  (hc:Summable c) (hg:Integrable g μ)
  (hle : ∀ᵐ x ∂μ, ∀ i, ‖F i x‖ ≤ c i*g x):
  Integrable f μ∧HasSum (fun i => ∫ x,F i x ∂μ) (∫ x,f x ∂μ):=by
 let s:=Function.support c
 have:Countable s:=hc.countable_support.to_subtype
 have hi (i):Integrable (F i) μ:=
  (hg.const_mul (c i)).mono' (hF i) (hle.mono fun _ h => h i)
 have hz : ∀ᵐ x ∂μ, ∀ i,c i=0 → F i x=0:=
  hle.mono fun x h i hi => by simpa [hi] using h i
 have hsub:Function.support (fun i => ∫ x,F i x ∂μ)⊆s:=by
  intro i h hi
  have:F i =ᵐ[μ] (fun _ => 0):=hz.mono fun _ hx => hx i hi
  exact h ((integral_congr_ae this).trans (integral_zero _ _))
 rw [← hasSum_subtype_iff_of_support_subset hsub]
 refine integrable_hasSum_integral_norm (F:=fun i:s => F i) (fun i => hi i) ?_ ?_
 · filter_upwards [hs,hz] with x hs hz
   have h':Function.support (fun i => F i x)⊆s:=by
    intro i h hi
    exact h (hz i hi)
   exact (hasSum_subtype_iff_of_support_subset h').mpr hs
 · refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((hc.subtype (fun i => i∈s)).mul_right (∫ x,g x ∂μ))
   intro i
   rw [← integral_const_mul]
   exact integral_mono_ae (hi i).norm (hg.const_mul _) (hle.mono fun _ h => h i)
end CurveBSD.BSD.P1
section
noncomputable section
open Filter
namespace CurveBSD.BSD.P1.Location
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology ComplexOrder
namespace Landau
private def tilt (u:ℝ → ℂ) (z:ℂ) (t:ℝ):=u t*exp (-z*t)
private abbrev m:Measure ℝ:=volume.restrict (Ioi 0)
private def Conv (u:ℝ → ℂ) (a:ℝ) := ∀ z:ℂ,a<z.re → Integrable (tilt u z) m
private def Lap (u:ℝ → ℂ) (z:ℂ) := ∫ t,tilt u z t ∂m
private structure Pos (u:ℝ → ℂ):Prop where
 meas:AEMeasurable u m
 nonneg : ∀ᵐ t ∂m,0≤u t
private def μ (u:ℝ → ℂ):=m.withDensity fun t => ‖u t‖₊
private abbrev X (t:ℝ) := -t
variable {a b c:ℝ} {u:ℝ → ℂ}
private lemma ae_pos : ∀ᵐ t ∂m,0<t:=
 ae_restrict_mem measurableSet_Ioi
private lemma neg_ae : ∀ᵐ t ∂μ u,X t≤0:=
 (ae_pos.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono
  fun _ ht => neg_nonpos.mpr ht.le
private lemma Pos.tilt_ae (p:Pos u) (z:ℂ):
  (fun t => ‖u t‖₊ • exp (z*X t)) =ᵐ[m] tilt u z:=by
 filter_upwards [p.nonneg] with t ht
 rw [NNReal.smul_def,coe_nnnorm,real_smul,norm_of_nonneg' ht]
 simp [tilt,X]
private lemma Pos.lap (p:Pos u):Lap u=complexMGF X (μ u):=by
 ext1 z
 rw [complexMGF,μ,integral_withDensity_eq_integral_smul₀ p.meas.nnnorm]
 exact integral_congr_ae (p.tilt_ae z).symm
private lemma Pos.int (p:Pos u) (z:ℂ):
  Integrable (tilt u z) m ↔ z.re∈integrableExpSet X (μ u):=by
 rw [← integrable_congr (p.tilt_ae z),
  ← integrable_withDensity_iff_integrable_smul₀ p.meas.nnnorm,
  ← integrable_norm_iff (by dsimp [X]; fun_prop)]
 simp [norm_exp,integrableExpSet,μ]
private lemma Pos.right (p:Pos u) (h:Conv u a) (hc:a<c):
  c∈interior (integrableExpSet X (μ u)):=
 interior_maximal (t:=Ioi a)
  (fun x hx => (p.int x).mp (h x hx)) isOpen_Ioi hc
private lemma Pos.analytic (p:Pos u) (h:Conv u a) {z:ℂ} (hz:a<z.re):
  AnalyticAt ℂ (Lap u) z:=by
 rw [p.lap]
 exact analyticAt_complexMGF (p.right h hz)
private lemma cross (p:Pos u) (h:Conv u a) (hc:a<c) (hb:b<a)
  {R:ℝ} {L:ℂ → ℂ} (he:L =ᶠ[𝓝 (c:ℂ)] Lap u)
  (ha:DifferentiableOn ℂ L (Metric.ball c R)) (hm:(b:ℂ)∈Metric.ball (c:ℂ) R):
  Conv u b:=by
 have hci:=p.right h hc
 suffices b∈integrableExpSet X (μ u) by
  intro z hz
  rcases lt_or_ge a z.re with hz'|hz'
  · exact h z hz'
  · exact (p.int z).mpr (convex_integrableExpSet.ordConnected.out
     this (interior_subset hci) ⟨hz.le,hz'.trans hc.le⟩)
 let F (n:ℕ) (t:ℝ):=
  (n.factorial:ℝ)⁻¹*(b-c)^n*(X t^n*Real.exp (c*X t))
 have hF (n):Integrable (F n) (μ u):=
  (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hci n).const_mul _
 refine (integrable_hasSum_integral_norm hF (.of_forall fun t => ?_) ?_).1
 · rw [show b*X t=(b-c)*X t+c*X t by ring,Real.exp_add]
   have hs:=NormedSpace.expSeries_div_hasSum_exp ((b-c)*X t)
   rw [← Real.exp_eq_exp_ℝ] at hs
   exact (hs.mul_right _).congr_fun fun n => by dsimp [F]; rw [mul_pow]; ring
 ·
  apply summable_ofReal.mp
  refine (hasSum_taylorSeries_on_ball ha hm).summable.congr fun n => ?_
  rw [he.iteratedDeriv_eq,p.lap,
   iteratedDeriv_complexMGF (z:=(c:ℂ)) hci,
   smul_eq_mul,smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
   ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [neg_ae] with t ht
  have hpos:0≤F n t:=by
   dsimp [F]
   rw [← mul_assoc,mul_assoc _ ((b-c)^n), ← mul_pow]
   have:0≤(b-c)*X t:=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
   positivity
  rw [Real.norm_of_nonneg hpos]
  simp [F,mul_assoc]
variable {L:ℂ → ℂ} {A:ℝ}
private lemma continuation {Z:ℂ → ℂ}
  (hL : ∀ z:ℂ,0<z.re → MeromorphicAt L z)
  (hinit : ∀ z:ℂ,A<z.re → L z=Z z)
  (h : ∀ z:ℂ,a<z.re → AnalyticAt ℂ Z z) (ha:0≤a) (z:ℂ) (hz:a<z.re):
  L =ᶠ[𝓝[≠] z] Z:=by
 have hm:MeromorphicOn (L-Z) {w | a<w.re}:=fun w hw =>
  (hL w (ha.trans_lt hw)).sub (h w hw).meromorphicAt
 obtain ⟨y,hy⟩:=exists_gt (max a A)
 obtain ⟨hay,hAy⟩:=max_lt_iff.mp hy
 have htop:meromorphicOrderAt (L-Z) y=⊤:=by
  apply meromorphicOrderAt_eq_top_iff.mpr
  filter_upwards [continuous_re.continuousAt.continuousWithinAt
   (lt_mem_nhds (show A<(y:ℂ).re from hAy))] with w hw
  exact sub_eq_zero.mpr (hinit w hw)
 have ht:meromorphicOrderAt (L-Z) z=⊤:=by
  by_contra hne
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
   (convex_halfSpace_re_gt a).isPreconnected hz (y:=(y:ℂ)) hay hne htop
 exact (meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ => sub_eq_zero.mp
private lemma abscissa (p:Pos u)
  (hL : ∀ z:ℂ,0<z.re → MeromorphicAt L z)
  (hreal : ∀ x:ℝ,0<x → AnalyticAt ℂ L x)
  (hinit : ∀ z:ℂ,A<z.re → L z=Lap u z)
  (h:Conv u A):Conv u 0:=by
 intro z hz
 by_contra hd
 let S:={x | Conv u x}
 let a:=sInf S
 have hS:S.Nonempty:=⟨A,h⟩
 have hlo (x) (hx:Conv u x):z.re≤x:=not_lt.mp fun hxz => hd (hx z hxz)
 have ha:0<a:=hz.trans_le (le_csInf hS hlo)
 have hcv:Conv u a:=by
  intro w hw
  obtain ⟨x,hx,hxw⟩:=exists_lt_of_csInf_lt hS hw
  exact hx w hxw
 obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hreal a ha).eventually_analyticAt
 obtain ⟨c,hc,hc'⟩:=exists_between (show a<a+δ/4 by linarith)
 obtain ⟨b,hb',hb⟩:=exists_between (show a-δ/4<a by linarith)
 apply not_lt_of_ge _ hb
 apply csInf_le (s:=S) ⟨z.re,hlo⟩
 refine cross p hcv hc hb (R:=δ/2) (L:=L) ?_ ?_ ?_
 · exact ((hreal c (ha.trans hc)).frequently_eq_iff_eventually_eq
    (p.analytic hcv hc)).mp (continuation hL hinit
     (fun _ hw => p.analytic hcv hw) ha.le c hc).frequently
 · intro w hw
   refine (hball (Metric.ball_subset_ball' ?_ hw)).differentiableAt.differentiableWithinAt
   rw [isometry_ofReal.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hc)]
   linarith
 · rw [Metric.mem_ball,isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
   constructor <;> linarith
private def Regular (L f:ℂ → ℂ):=
 ∀ s:ℂ,0<s.re → AnalyticAt ℂ (fun z => L z-f s/(z-s)) s
section
variable {f:ℂ → ℂ}
set_option maxHeartbeats 680000 in
private lemma Regular.mero (h:Regular L f) (s:ℂ) (hs:0<s.re):
  MeromorphicAt L s:=by
 let pole:=fun z => f s/(z-s)
 have hp:MeromorphicAt pole s:=
  (show AnalyticAt ℂ (fun _:ℂ => f s) s from analyticAt_const).meromorphicAt.div
   (show AnalyticAt ℂ (fun z => z-s) s from analyticAt_id.sub analyticAt_const).meromorphicAt
 have hr:MeromorphicAt (L-pole) s:=(h s hs).meromorphicAt
 simpa using hr.add hp
private lemma vanishing (h:Regular L f)
  {Z:ℂ → ℂ} (hi : ∀ z:ℂ,A<z.re → L z=Z z)
  (ha : ∀ z:ℂ,0<z.re → AnalyticAt ℂ Z z)
  (s:ℂ) (hs:0<s.re):f s=0:=by
 have he:=continuation h.mero hi ha le_rfl s hs
 let g (z):=Z z-(L z-f s/(z-s))
 have hg:ContinuousAt g s:=
  ((ha s hs).sub (h s hs)).continuousAt
 have hlim:Tendsto (fun z => g z*(z-s)) (𝓝[≠] s) (𝓝 0):=by
  simpa using hg.continuousWithinAt (s:={s}ᶜ) |>.tendsto.mul
   ((continuousWithinAt_id.tendsto).sub_const s)
 refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
 filter_upwards [he,self_mem_nhdsWithin] with z hz hne
 unfold g
 rw [hz,sub_sub_cancel,div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
end
private structure Continues (u:ℝ → ℂ) (A:ℝ) (L f:ℂ → ℂ):Prop where
 nonneg : ∀ᵐ t ∂m,0≤u t
 conv:Conv u A
 initial : ∀ z:ℂ,A<z.re → L z=Lap u z
 regular:Regular L f
namespace Continues
variable {f:ℂ → ℂ}
private lemma pos (h:Continues u A L f):Pos u:=by
 obtain ⟨y,hy⟩:=exists_gt A
 refine ⟨?_,h.nonneg⟩
 have hm:=(h.conv y hy).aemeasurable.div
  (show AEMeasurable (fun t:ℝ => exp (-(y:ℂ)*t)) m by fun_prop)
 exact hm.congr (.of_forall fun t => by simp [tilt,exp_ne_zero])
variable {H:Type*} [Fintype H] {U:H → ℝ → ℂ} {M F:H → ℂ → ℂ}
private lemma total (h : ∀ i,Continues (U i) A (M i) (F i)):
  Continues (fun t => ∑ i,U i t) A (fun z => ∑ i,M i z) (fun z => ∑ i,F i z):=by
 have e (z:ℂ):
   tilt (fun t => ∑ i,U i t) z=fun t => ∑ i,tilt (U i) z t:=
  funext fun _ => Finset.sum_mul ..
 constructor
 · filter_upwards [ae_all_iff.mpr fun i => (h i).nonneg] with t ht
   exact Finset.sum_nonneg fun i _ => ht i
 · intro z hz
   rw [e]
   exact integrable_finsetSum _ fun i _ => (h i).conv z hz
 · intro z hz
   rw [Lap,e,integral_finsetSum _ (fun i _ => (h i).conv z hz)]
   exact Finset.sum_congr rfl fun i _ => (h i).initial z hz
 · intro s hs
   simp_rw [Finset.sum_div, ← Finset.sum_sub_distrib]
   exact Finset.analyticAt_fun_sum _ fun i _ => (h i).regular s hs
private lemma family (h : ∀ i,Continues (U i) A (M i) (F i))
  (hreal : ∀ x:ℝ,0<x → ∑ i,F i x=0)
  (i:H):Conv (U i) 0:=by
 have ht:=total h
 have hc:Conv (fun t => ∑ j,U j t) 0:=by
  refine abscissa ht.pos ht.regular.mero ?_ ht.initial ht.conv
  intro x hx
  simpa [hreal x hx] using ht.regular x hx
 intro z hz
 refine (hc z hz).mono ?_ ?_
 · exact ((h i).pos.meas.mul (by fun_prop)).aestronglyMeasurable
 · filter_upwards [ht.nonneg,ae_all_iff.mpr fun j => (h j).nonneg] with t ht0 hu
   simp only [tilt,norm_mul]
   refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
   rw [← real_le_real,norm_of_nonneg' ht0,norm_of_nonneg' (hu i)]
   exact Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)
end Continues
private def V (f:ℂ → ℂ) (t:ℝ) := ∑' s,f s*exp (s*t)
private def J (f:ℂ → ℂ) (z:ℂ) := ∑' s,f s/(z-s)
variable {f:ℂ → ℂ}
set_option maxHeartbeats 680000 in
private lemma J_regular (hf:Summable f)
  (hl : ∀ R:ℝ,{s | ‖s‖ ≤ R∧f s≠0}.Finite) (s:ℂ):
  AnalyticAt ℂ (fun z => J f z-f s/(z-s)) s:=by
 classical
 have he : ∀ᶠ w in 𝓝 s,f w≠0 → w=s:=by
  have hm:=((hl (‖s‖+1)).sdiff (t:={s})).isClosed.isOpen_compl.mem_nhds
   (x:=s) (fun h => h.2 rfl)
  filter_upwards [hm,continuous_norm.continuousAt
   (gt_mem_nhds (show ‖s‖ < ‖s‖+1 by linarith))] with w hw hw' hn
  by_contra hne
  exact hw ⟨⟨le_of_lt hw',hn⟩,hne⟩
 obtain ⟨δ,hδ,hd⟩:=Metric.mem_nhds_iff.mp he
 let D:=Metric.ball s (δ/2)
 let F (w z:ℂ):=if w=s then 0 else f w/(z-w)
 have hF (w:ℂ):
   DifferentiableOn ℂ (F w) D ∧ ∀ z∈D, ‖F w z‖ ≤ ‖f w‖ / (δ/2):=by
  by_cases hb:w∈Metric.ball s δ
  · have h:w=s∨f w=0:=or_iff_not_imp_right.mpr (hd hb)
    have e:F w=fun _ => 0:=by rcases h with h|h <;> simp [F,h]
    rw [e]
    exact ⟨differentiableOn_const _,fun _ _ => by rw [norm_zero]; positivity⟩
  have hne:w≠s:=by rintro rfl; exact hb (Metric.mem_ball_self hδ)
  simp only [F,ite_eq_right hne]
  have hd' (z) (hz:z∈D):δ/2 ≤ ‖z-w‖ := by
   rw [← dist_eq_norm,dist_comm]
   linarith [Metric.mem_ball.mp hz,mt Metric.mem_ball.mpr hb,dist_triangle w z s]
  constructor
  · exact (show DifferentiableOn ℂ (fun _:ℂ => f w) D from differentiableOn_const _).div (differentiableOn_id.sub_const w)
     (fun z hz => norm_pos_iff.mp ((half_pos hδ).trans_le (hd' z hz)))
  · intro z hz
    rw [norm_div]
    gcongr
    exact hd' z hz
 have hu:=hf.norm.div_const (δ/2)
 have hsum:=differentiableOn_tsum_of_summable_norm hu (fun w => (hF w).1)
  Metric.isOpen_ball (fun w => (hF w).2)
 have hD:D∈𝓝 s:=Metric.ball_mem_nhds s (half_pos hδ)
 refine (hsum.analyticAt hD).congr ?_
 filter_upwards [hD] with z hz
 rw [eq_sub_iff_add_eq]
 symm
 have hs:Summable (fun w => F w z):=hu.of_norm_bounded fun w => (hF w).2 z hz
 refine HasSum.tsum_eq ((hs.hasSum.add (hasSum_ite_eq s _)).congr_fun fun w => ?_)
 by_cases hw:w=s <;> simp [F,hw]
variable {B:ℝ}
private lemma V_sum (hf:Summable f)
  (hb : ∀ s,f s≠0 → s.re≤B) {t:ℝ} (ht:0≤t):
  HasSum (fun s => f s*exp (s*t)) (V f t):=by
 refine ((hf.norm.mul_right (Real.exp (B*t))).of_norm_bounded fun s => ?_).hasSum
 by_cases hs:f s=0
 · simp [hs]
 simp only [norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
 gcongr
 exact hb s hs
private lemma V_lap (hf:Summable f)
  (hb : ∀ s,f s≠0 → s.re≤B) (z:ℂ) (hz:B<z.re):
  Integrable (tilt (V f) z) m∧HasSum (fun s => f s/(z-s)) (Lap (V f) z):=by
 let F (s:ℂ) (t:ℝ):=f s*exp ((s-z)*t)
 have hi (s:ℂ) : ∫ t,F s t ∂m=f s/(z-s):=by
  by_cases hs:f s=0
  · simp [F,hs]
  unfold F
  rw [integral_const_mul,integral_exp_mul_complex_Ioi
   (by simpa using (hb s hs).trans_lt hz)]
  rw [ofReal_zero,mul_zero,exp_zero, ← neg_sub z,neg_div_neg_eq, ← mul_div_assoc,mul_one]
 simp_rw [← hi]
 refine (integrable_hasSum_integral (fun s => by unfold F; fun_prop) ?_ hf.norm
  (integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).integrable ?_)
 · filter_upwards [ae_pos] with t ht
   refine ((V_sum hf hb ht.le).mul_right _).congr_fun fun s => ?_
   simp [F,sub_eq_add_neg,add_mul,exp_add,mul_assoc]
 · filter_upwards [ae_pos] with t ht s
   by_cases hs:f s=0
   · simp [F,hs]
   simp only [F,norm_mul,norm_exp,mul_re,sub_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
   gcongr
   exact hb s hs
private lemma continues_V (hf:Summable f)
  (hl : ∀ R:ℝ,{s | ‖s‖ ≤ R∧f s≠0}.Finite)
  (hb : ∀ s,f s≠0 → s.re≤B)
  (pu:Pos u) (cu:Conv u 0)
  (hp : ∀ t≥(0:ℝ), - u t≤V f t):
  Continues (V f+u) (max B 0) (J f+Lap u) f:=by
 have he (z):tilt (V f+u) z=tilt (V f) z+tilt u z:=
  funext fun _ => add_mul ..
 constructor
 · filter_upwards [ae_pos] with t ht
   exact neg_le_iff_add_nonneg.mp (hp t ht.le)
 · intro z hz
   rw [he]
   obtain ⟨hz,hz0⟩:=max_lt_iff.mp hz
   exact (V_lap hf hb z hz).1.add (cu z hz0)
 · intro z hz
   obtain ⟨hz,hz0⟩:=max_lt_iff.mp hz
   obtain ⟨hi,hj⟩:=V_lap hf hb z hz
   rw [Lap,he,integral_add' hi (cu z hz0),Pi.add_apply,J,hj.tsum_eq]
   rfl
 · intro s hs
   simp_rw [Pi.add_apply,add_sub_right_comm]
   exact (J_regular hf hl s).add (pu.analytic cu hs)
private lemma linear_error (C:ℝ):
  ∃ u,Pos u∧Conv u 0 ∧
   ∀ t≥(0:ℝ), - u t≤((-C*(1+t):ℝ):ℂ):=by
 let u (t:ℝ):ℂ := ↑(|C| * (1+t))
 refine ⟨u,⟨by unfold u; fun_prop, ?_⟩, ?_, ?_⟩
 · filter_upwards [ae_pos] with t ht
   unfold u
   rw [← ofReal_zero,real_le_real]
   positivity
 · intro z hz
   have hr:(-z).re∈interior (integrableExpSet id m):=
    interior_maximal (t:=Iio 0)
     (fun x hx => (integrableOn_exp_mul_Ioi hx 0).integrable)
     isOpen_Iio (by simpa)
   have hn:=integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hr
   refine (((hn 0).add (hn 1)).const_mul (|C| : ℝ)).congr ?_
   refine .of_forall fun t => ?_
   simp [tilt,u]
   ring
 · intro t ht
   unfold u
   rw [← ofReal_neg,real_le_real,neg_mul,neg_le_neg_iff]
   gcongr
   exact le_abs_self _
private lemma lap_sub {v:ℝ → ℂ} (pu:Pos u) (cu:Conv u 0)
  (p:Pos (v+u)) (c:Conv (v+u) 0):
  Conv v 0 ∧ ∀ s:ℂ,0<s.re → AnalyticAt ℂ (Lap v) s:=by
 have hv (z):tilt v z=tilt (v+u) z-tilt u z:=by
  ext1; simp [tilt,add_mul]
 constructor
 · intro z hz
   rw [hv]
   exact (c z hz).sub (cu z hz)
 intro s hs
 refine ((p.analytic c hs).sub (pu.analytic cu hs)).congr ?_
 filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
 rw [Pi.sub_apply,Lap,Lap,Lap,hv,integral_sub' (c z hz) (cu z hz)]
end Landau
variable {B:ℝ}
open Landau
lemma landau {H:Type*} [Fintype H] (f:H → ℂ → ℂ)
  (hc : ∀ h,Summable (f h))
  (hb : ∀ h s,f h s≠0 → s.re≤B)
  (hf : ∀ R:ℝ,{s:ℂ | ‖s‖ ≤ R ∧ ∃ h,f h s≠0}.Finite)
  (hr : ∀ x:ℝ,0<x → ∑ h,f h x=0)
  {C:ℝ}
  (hp : ∀ h, ∀ t:ℝ,0≤t →
   ((- C*(1+t):ℝ):ℂ) ≤ ∑' s,f h s*exp (s*t))
  (w:H → ℂ) (k:ℂ → ℂ) (hk : ∀ z, ∑ h,w h*f h z=k z)
  (s:ℂ) (hs:0<s.re):k s=0:=by
 obtain ⟨u,pu,cu,hu⟩:=linear_error C
 have Hc (i):=continues_V (hc i)
  (fun R => (hf R).subset fun z hz => ⟨hz.1,i,hz.2⟩)
  (hb i) pu cu (fun t ht => (hu t ht).trans (hp i t ht))
 have HL (i):=lap_sub pu cu (Hc i).pos (Continues.family Hc hr i)
 have ha (z:ℂ) (hz:0<z.re):
   AnalyticAt ℂ (fun y => ∑ i,w i*Lap (V (f i)) y) z:=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((HL i).2 z hz)
 have hi (z:ℂ) (hz:B<z.re):
   J k z = ∑ i,w i*Lap (V (f i)) z:=by
  have h:=hasSum_sum fun i (_:i∈Finset.univ) =>
   (V_lap (hc i) (hb i) z hz).2.mul_left (w i)
  simp_rw [← mul_div_assoc, ← Finset.sum_div,hk] at h
  exact h.tsum_eq
 have hk':Summable k:=by
  have h:=hasSum_sum fun i (_:i∈Finset.univ) =>
   (hc i).hasSum.mul_left (w i)
  simp_rw [hk] at h
  exact h.summable
 refine vanishing (fun z _ => J_regular hk' (fun R => (hf R).subset ?_) z) hi ha s hs
 rintro z ⟨hm,hn⟩
 refine ⟨hm, ?_⟩
 by_contra! h
 exact hn (by simp [← hk,h])
end CurveBSD.BSD.P1.Location
end
end
section
open Filter
namespace CurveBSD.BSD.P1.Recurrence
open Filter
open scoped Topology
variable {E G:Type*} [NormedAddCommGroup E]
def Recurrent (z:ℝ → E):Prop:=
 ∀ u ε:ℝ,0<ε → ∃ L>(0:ℝ), ∀ a:ℝ,
  ∃ t∈Set.Icc a (a+L), ‖z t-z u‖ < ε
lemma Recurrent.of_compact_group
  {H:Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (φ:ℝ → H) (hφ : ∀ x y,φ (x+y)=φ x*φ y)
  (v:H → E) (hv:Continuous v):
  Recurrent (fun t => v (φ t)):=by
 intro u ε hε
 let U (i:ℝ):={x | ‖v (x/φ i*φ u)-v (φ u)‖ < ε}
 have ho (i:ℝ):IsOpen (U i):=isOpen_lt (by fun_prop) continuous_const
 have hc:closure (Set.range φ) ⊆ ⋃ i,U i:=by
  intro x hx
  let S:={y | ‖v (x/y*φ u)-v (φ u)‖ < ε}
  have hs:IsOpen S:=isOpen_lt (by fun_prop) continuous_const
  obtain ⟨_,hy,i,rfl⟩:=mem_closure_iff.mp hx S hs (by simpa [S])
  exact Set.mem_iUnion.mpr ⟨i,hy⟩
 obtain ⟨s,hs⟩:=isClosed_closure.isCompact.elim_finite_subcover U ho hc
 obtain ⟨B,hB⟩:=s.finite_toSet.bddAbove
 obtain ⟨C,hC⟩:=s.finite_toSet.bddBelow
 refine ⟨max 1 (B-C),lt_of_lt_of_le zero_lt_one (le_max_left ..),fun a ↦ ?_⟩
 let b:=a+B-u
 obtain ⟨i,hi,hbi⟩:=Set.mem_iUnion₂.mp (hs (subset_closure ⟨b,rfl⟩))
 refine ⟨b-i+u,⟨by dsimp [b]; linarith [hB hi], ?_⟩, ?_⟩
 · dsimp [b]; linarith [hC hi,le_max_right 1 (B-C)]
 · dsimp only
   rw [hφ,show φ (b-i)=φ b/φ i by rw [eq_div_iff_mul_eq', ← hφ,sub_add_cancel]]
   exact hbi
open Set (Ici)
open MeasureTheory
open scoped NNReal
structure Weight (W:ℝ → ℝ):Prop where
 lower : ∀ t≥1,1≤W t
 mono:MonotoneOn W (Ici 1)
 diverges:Tendsto (fun u:ℝ ↦ ∫ t in (1:ℝ)..u,1/W t) atTop atTop
lemma Weight.harmonic:Weight (fun t ↦ t):=by
 refine ⟨fun _ h ↦ h,monotone_id.monotoneOn _,Real.tendsto_log_atTop.congr' ?_⟩
 filter_upwards [eventually_gt_atTop 0] with x hx
 simp only [integral_one_div_of_pos zero_lt_one hx,div_one]
variable {W:ℝ → ℝ}
private lemma Weight.pos (h:Weight W) {t} (ht:1≤t):0<W t:=
 lt_of_lt_of_le zero_lt_one (h.lower _ ht)
private lemma Weight.invAnti (h:Weight W):
  AntitoneOn (fun t ↦ 1/W t) (Ici 1):=
 fun _ hs _ ht hst ↦ one_div_le_one_div_of_le (h.pos hs) (h.mono hs ht hst)
private lemma Weight.integrable (h:Weight W) {a b} (ha:1≤a) (hb:1≤b):
  IntervalIntegrable (fun t ↦ 1/W t) volume a b:=by
 have hsub:Set.uIcc a b⊆Ici 1:=fun _ hx ↦ (le_min ha hb).trans hx.1
 exact (h.invAnti.mono hsub).intervalIntegrable
open Finset
private lemma Weight.grid (h:Weight W) {Δ D:ℝ} (hΔ:0<Δ)
  (x:ℕ → ℝ) (hl : ∀ i,1≤x i)
  (hlo : ∀ i,Δ≤x (i+1)-x i) (hhi : ∀ i,x (i+1)-x i≤D) (c:ℝ):
  ∃ n:ℕ,c ≤ ∑ i∈range n,1/W (x i):=by
 let I t := ∫ z in (1:ℝ)..t,1/W z
 have hD:=hΔ.trans_le ((hlo 0).trans (hhi 0))
 have hx:Tendsto x atTop atTop:=by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hΔ)
  intro i
  induction i with
  | zero => simpa using zero_le_one.trans (hl 0)
  | succ i ih => rw [Nat.cast_succ]; linarith [hlo i]
 obtain ⟨n,hn⟩:=((h.diverges.comp hx).eventually
  (eventually_ge_atTop (D*c+I (x 0)))).exists
 change _≤I (x n) at hn
 refine ⟨n,(mul_le_mul_iff_right₀ hD).mp ((le_sub_iff_add_le.mpr hn).trans ?_)⟩
 rw [← Finset.sum_range_sub (fun i ↦ I (x i)),Finset.mul_sum]
 refine Finset.sum_le_sum fun i _ ↦ ?_
 have hd:=h.integrable (hl i) (hl (i+1))
 dsimp only [I]
 rw [← intervalIntegral.integral_add_adjacent_intervals (h.integrable le_rfl (hl i)) hd, add_sub_cancel_left]

 have hh:x i≤x (i+1):=by linarith [hlo i]
 refine (intervalIntegral.integral_mono_on (g:=fun _ ↦ 1/W (x i)) hh hd
  intervalIntegrable_const (fun _ ht ↦ h.invAnti (hl i) ((hl i).trans ht.1) ht.1)).trans ?_
 rw [intervalIntegral.integral_const,smul_eq_mul]
 exact mul_le_mul_of_nonneg_right (hhi i) (one_div_pos.mpr (h.pos (hl i))).le
private lemma accumulate (P:ℝ → Prop) (hP : ∃ L>(0:ℝ), ∀ a:ℝ,
  ∃ t∈Set.Icc a (a+L),P t)
  (Δ R:ℝ) (hΔ:0<Δ) (hR:1≤R) (hw:Weight W) (b:ℝ → ℝ)
  (hb : ∀ t,R≤t → 1/W t≤b t∧b t≤2)
  (c:ℝ) (hc:0≤c):
  ∃ s:Finset ℝ,(∀ t∈s,R≤t∧P t) ∧
   (s:Set ℝ).Pairwise (fun x y => Δ ≤ |x-y|) ∧
   (∑ t∈s,b t)∈Set.Icc c (c+2):=by
 obtain ⟨L,hL,hP⟩:=hP
 choose g hg hp using hP
 let t:=Nat.rec (motive:=fun _ => ℝ) (g R) (fun _ x => g (x+Δ))
 have lo (i):t i+Δ≤t (i+1):=(hg _).1
 have hi (i):t (i+1)≤t i+Δ+L:=(hg _).2
 have hm:StrictMono t:=
  strictMono_nat_of_lt_succ fun i => (lt_add_of_pos_right _ hΔ).trans_le (lo i)
 have hr (i):R≤t i:=(hg R).1.trans (hm.monotone (Nat.zero_le i))
 have he : ∃ n:ℕ,c ≤ ∑ i∈range n,b (t i):=by
  obtain ⟨n,hn⟩:=hw.grid (D:=Δ+L) hΔ t (fun i => hR.trans (hr i))
   (fun i => by linarith [lo i]) (fun i => by linarith [hi i]) c
  exact ⟨n,hn.trans (sum_le_sum (fun i _ ↦ (hb _ (hr i)).1))⟩
 obtain ⟨n,hn,hmin⟩:=Nat.findX he
 refine ⟨(range n).image t, ?_, ?_, ?_⟩
 · intro x hx
   obtain ⟨i,_,rfl⟩:=mem_image.mp hx
   refine ⟨hr i, ?_⟩
   cases i with
   | zero => exact hp R
   | succ i => exact hp (t i+Δ)
 · intro x hx y hy hne
   obtain ⟨i,_,rfl⟩:=mem_image.mp hx
   obtain ⟨j,_,rfl⟩:=mem_image.mp hy
   have gap {k l:ℕ} (h:k<l):t k+Δ≤t l:=
    (lo k).trans (hm.monotone h)
   rcases lt_or_gt_of_ne (ne_of_apply_ne t hne) with h | h
   · exact le_trans (by linarith only [gap h]) (neg_le_abs (t i-t j))
   · exact le_trans (by linarith only [gap h]) (le_abs_self (t i-t j))
 · rw [sum_image hm.injective.injOn]
   refine ⟨hn, ?_⟩
   cases n with
   | zero => simp; linarith
   | succ n =>
     rw [sum_range_succ]
     exact add_le_add (le_of_not_ge (hmin n (Nat.lt_succ_self n))) (hb _ (hr n)).2
variable [NormedSpace ℝ E]
variable {Δ T:ℝ} {b:ℝ → ℝ} {z:ℝ → G → E} {e:ℝ → G → ℝ}
private def Collect (Δ:ℝ) (b:ℝ → ℝ) (z:ℝ → G → E) (e:ℝ → G → ℝ) (Y:E):Prop:=
 ∃ c n d:ℝ, ∀ A a δ:ℝ,0≤a → 0<δ →
  ∃ (s:Finset ℝ) (g:ℝ → G),(∀ t∈s,A≤t) ∧
   (s:Set ℝ).Pairwise (fun x y => Δ ≤ |x-y|) ∧
   (∑ t∈s,b t)≤a*c+2*n ∧
   ∀ f:ℝ → E,(∀ t∈s, ‖f t-z t (g t)‖ ≤ e t (g t)) →
    ‖(∑ t∈s,b t•f t)-a•Y‖ ≤ 2*δ*(a*c+2*n)+d
private lemma Collect.add (hΔ:0<Δ)
  {Y X:E} (hY:Collect Δ b z e Y) (hX:Collect Δ b z e X):
  Collect Δ b z e (Y+X):=by
 obtain ⟨c,n,d,hY⟩:=hY
 obtain ⟨c',n',d',hX⟩:=hX
 refine ⟨c+c',n+n',d+d',fun A a δ ha hδ ↦ ?_⟩
 obtain ⟨s,g,hs,ps,cs,es⟩:=hY A a δ ha hδ
 obtain ⟨B,hB⟩:=s.finite_toSet.bddAbove
 obtain ⟨t,f,ht,pt,ct,et⟩:=hX (max A (B+Δ)) a δ ha hδ
 have hgap (x) (hx:x∈s) (y) (hy:y∈t):x+Δ≤y:=
  (add_le_add (hB hx) le_rfl).trans ((le_max_right ..).trans (ht y hy))
 have hd:Disjoint s t:=disjoint_left.mpr fun {x} hx hy ↦ by linarith [hgap x hx x hy]
 let g' x:=if x∈s then g x else f x
 refine ⟨s∪t,g', ?_, ?_, ?_, ?_⟩
 · intro x hx
   exact (mem_union.mp hx).elim (hs x) (fun h ↦ (le_max_left ..).trans (ht x h))
 · rw [coe_union,Set.pairwise_union]
   refine ⟨ps,pt,fun x hx y hy _ ↦ ?_⟩
   have:Δ ≤ |y-x| :=
    (show Δ≤y-x by linarith [hgap x hx y hy]).trans (le_abs_self _)
   exact ⟨by rwa [abs_sub_comm],this⟩
 · rw [sum_union hd]
   exact (add_le_add cs ct).trans (by apply le_of_eq; ring)
 · intro F hF
   rw [sum_union hd,smul_add,add_sub_add_comm]
   refine (norm_add_le ..).trans
    ((add_le_add (es F ?_) (et F ?_)).trans (by apply le_of_eq; ring))
   · intro x hx
     simpa [g',hx] using hF x (mem_union_left _ hx)
   · intro x hx
     simpa [g',disjoint_right.mp hd hx] using hF x (mem_union_right _ hx)
private lemma Collect.smul (r:ℝ≥0) {Y:E} (hY:Collect Δ b z e Y):
  Collect Δ b z e (r•Y):=by
 obtain ⟨c,n,d,hY⟩:=hY
 refine ⟨r*c,n,d,fun A a δ ha hδ ↦ ?_⟩
 rw [NNReal.smul_def,smul_smul, ← mul_assoc a]
 exact hY A (a*r) δ (mul_nonneg ha r.coe_nonneg) hδ
private lemma collect_orbit (hΔ:0<Δ) (hw:Weight W)
  (hb : ∀ t,T≤t → 1≤W t*b t∧W t*b t≤2)
  (u:ℝ) (g:G) (hz:Recurrent (fun t ↦ z t g))
  (he:Tendsto (fun t ↦ e t g) atTop (𝓝 0)):
  Collect Δ b z e (z u g):=by
 refine ⟨1,1,2 * ‖z u g‖, fun A a δ ha hδ ↦ ?_⟩
 have hev : ∀ᶠ t in atTop,1≤t∧A≤t∧T≤t∧e t g≤δ:=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
   ((eventually_ge_atTop _).and (he.eventually (ge_mem_nhds hδ))))
 obtain ⟨R,hR⟩:=eventually_atTop.mp hev
 have hb' (t) (ht:R≤t):1/W t≤b t∧b t≤2:=by
  obtain ⟨hl,hu⟩:=hb t (hR t ht).2.2.1
  have ht':=(hR t ht).1
  refine ⟨(div_le_iff₀' (hw.pos ht')).mpr hl,
   le_of_mul_le_mul_left (hu.trans ?_) (hw.pos ht')⟩
  linarith [hw.lower t ht']
 rw [mul_one,mul_one]
 obtain ⟨s,hs,ps,cs⟩:=accumulate (fun t ↦ ‖z t g-z u g‖ < δ)
  (hz u _ hδ) Δ R hΔ (hR R le_rfl).1 hw b hb' a ha
 refine ⟨s,fun _ ↦ g,fun t ht ↦ (hR t (hs t ht).1).2.1,
  ps,cs.2,fun f hf ↦ ?_⟩
 refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ t∈s,b t)•z u g) _).trans
  (add_le_add ?_ ?_)
 · rw [sum_smul, ← sum_sub_distrib]
   rw [mul_comm (2*δ)]
   refine le_trans ?_ (mul_le_mul_of_nonneg_right cs.2 (by positivity))
   rw [sum_mul]
   refine norm_sum_le_of_le s (fun t ht ↦ ?_)
   obtain ⟨htr,ht'⟩:=hs t ht
   have hn:0≤b t:=
    (one_div_pos.mpr (hw.pos (hR t htr).1)).le.trans (hb' t htr).1
   rw [← smul_sub,norm_smul,Real.norm_of_nonneg hn]
   refine mul_le_mul_of_nonneg_left ?_ hn
   exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add ((hf t ht).trans (hR t htr).2.2.2) ht'.le).trans (two_mul δ).symm.le)
 · rw [← sub_smul,norm_smul,Real.norm_eq_abs]
   apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
   exact abs_le.mpr ⟨by linarith [cs.1],by linarith [cs.2]⟩
private lemma scale
  (q:E → ℝ) (hq:Continuous q)
  (hqs : ∀ (a:ℝ) x,q (a•x)=a^2*q x)
  (X Y:E) (C c n d:ℝ)
  (h : ∀ a:ℝ,0<a →
   ∃ y, ‖y-a•Y‖ ≤ 2*a⁻¹*(a*c+2*n)+d ∧
    -C*(1+2*(a*c+2*n))≤q (X+y)):
  0≤q Y:=by
 choose! y hy hy' using h
 have hi:Tendsto (fun a:ℝ ↦ a⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
 have ty:Tendsto (fun a ↦ a⁻¹•y a) atTop (𝓝 Y):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have td:Tendsto (fun a:ℝ ↦ a⁻¹*(2*(c+a⁻¹*(2*n))+d)) atTop (𝓝 0):=by
   simpa using hi.mul ((((hi.mul_const (2*n)).const_add c).const_mul 2).add_const d)
  refine squeeze_zero' (.of_forall (fun _ ↦ norm_nonneg _)) ?_ td
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [← inv_smul_smul₀ ha.ne' Y, ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((hy a ha).trans (by apply le_of_eq; field_simp)) (by positivity)
 have tl:Tendsto (fun a:ℝ ↦ -C*(a⁻¹*(a⁻¹+2*(c+a⁻¹*(2*n))))) atTop (𝓝 0):=by
  simpa using ((hi.mul (hi.add (((hi.mul_const (2*n)).const_add c).const_mul 2))).const_mul (-C))
 have tr:Tendsto (fun a:ℝ ↦ q (a⁻¹•X+a⁻¹•y a)) atTop (𝓝 (q Y)):=by
  apply (hq.tendsto Y).comp
  simpa using ((hi.smul_const X).add ty)
 refine le_of_tendsto_of_tendsto tl tr ?_
 filter_upwards [eventually_gt_atTop 0] with a ha
 rw [← smul_add,hqs]
 exact le_trans (by apply le_of_eq; field_simp)
  (mul_le_mul_of_nonneg_left (hy' a ha) (sq_nonneg _))
lemma positive
  (q:E → ℝ) (hq:Continuous q)
  (hqs : ∀ (a:ℝ) x,q (a•x)=a^2*q x)
  (hz : ∀ g,Recurrent (fun t ↦ z t g))
  (he : ∀ g,Tendsto (fun t ↦ e t g) atTop (𝓝 0))
  (hΔ:0<Δ) (hw:Weight W)
  (hb : ∀ t,T≤t → 1≤W t*b t∧W t*b t≤2)
  (X:E) {C:ℝ} (hC:0≤C)
  (hl : ∀ s:Finset ℝ,(∀ t∈s,T≤t) →
   (s:Set ℝ).Pairwise (fun x y => Δ ≤ |x-y|) → ∀ g:ℝ → G,
   ∃ f:ℝ → E,(∀ t∈s, ‖f t-z t (g t)‖ ≤ e t (g t)) ∧
    -C*(1 + ∑ t∈s,W t*b t^2)≤q (X + ∑ t∈s,b t•f t)):
  closure (Submodule.span ℝ≥0 (Set.range (Function.uncurry z)):Set E) ⊆
   {Y | 0≤q Y}:=by
 refine closure_minimal ?_ (isClosed_le continuous_const hq)
 intro Y hY
 change Y∈Submodule.span ℝ≥0 _ at hY
 change 0≤q Y
 cases isEmpty_or_nonempty G
 · have:Y=0:=by simpa [Set.range_eq_empty] using hY
   subst Y
   exact le_of_eq (by simpa using (hqs 0 0).symm)
 have hc:Collect Δ b z e Y:=by
  induction hY using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨u,g⟩,rfl⟩:=h
    exact collect_orbit hΔ hw hb u g (hz g) (he g)
  | zero =>
    exact ⟨0,0,0,fun _ _ _ _ _ ↦ ⟨∅, fun _ ↦ Classical.ofNonempty,by simp⟩⟩
  | add _ _ _ _ ih ih' => exact Collect.add hΔ ih ih'
  | smul r _ _ ih => exact ih.smul r
 obtain ⟨c,n,d,h⟩:=hc
 refine scale q hq hqs X Y C c n d (fun a ha ↦ ?_)
 obtain ⟨s,g,hA,hp,hc',hd⟩:=h (max 1 T) a a⁻¹ ha.le (by positivity)
 have ht t ht:=(le_max_right ..).trans (hA t ht)
 obtain ⟨f,hf,hf'⟩:=hl s ht hp g
 refine ⟨_,hd f hf,le_trans ?_ hf'⟩
 refine mul_le_mul_of_nonpos_left (add_le_add le_rfl ?_) (neg_nonpos.mpr hC)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hc' (by norm_num))
 rw [mul_sum]
 refine sum_le_sum fun t hts ↦ ?_
 obtain ⟨hb₁,hb₂⟩:=hb t (ht t hts)
 have hw':=hw.pos ((le_max_left ..).trans (hA t hts))
 have hb':0≤b t:=le_of_mul_le_mul_left (by simpa using zero_le_one.trans hb₁) hw'
 rw [pow_two, ← mul_assoc]
 exact mul_le_mul_of_nonneg_right hb₂ hb'
end CurveBSD.BSD.P1.Recurrence
end
noncomputable section
open Filter
namespace CurveBSD.BSD.P1
namespace Interpolation
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
variable {ι Ω:Type} [MeasurableSpace Ω]
namespace Coin
private structure Family (μ:Measure Ω) (d:ι → ℝ) where
 term:ι → Ω → ℝ
 meas (i):Measurable (term i)
 abs (i w) : |term i w| = |d i|
 mean (i) : ∫ w,term i w ∂μ=0
 mgf (i) (z:ℂ):complexMGF (term i) μ z=Complex.cosh (z*d i)
 indep:iIndepFun term μ
private lemma exists_family (d:ι → ℝ):
  ∃ (Ω:Type) (_:MeasurableSpace Ω) (μ:Measure Ω),
   IsProbabilityMeasure μ∧Nonempty (Family μ d):=by
 let p:unitInterval:=⟨1/2,by constructor <;> norm_num⟩
 obtain ⟨Ω,m,μ,S,hS,hlaw,hi,hμ⟩:=exists_iid ι Ber(true,false,p)
 let f i (x:Bool):=if x then d i else -d i
 have hf i:Measurable (f i):=measurable_of_finite _
 refine ⟨Ω,m,μ,hμ,⟨fun i => f i∘S i,fun i => (hf i).comp (hS i),
  ?_,?_,?_,hi.comp f hf⟩⟩
 · intro i w; simp only [Function.comp_apply,f]; split <;> simp
 · intro i
   rw [(hlaw i).integral_comp (hf i).aestronglyMeasurable,integral_bernoulliMeasure]
   simp [f,p]; ring
 · intro i z
   let g x:=Complex.exp (z*f i x)
   change ∫ w,(g∘S i) w ∂μ=_
   rw [(hlaw i).integral_comp (measurable_of_finite g).aestronglyMeasurable,
    integral_bernoulliMeasure]
   simp [f,p,g,Complex.real_smul,Complex.cosh]
   ring
variable {μ:Measure Ω} {d:ι → ℝ}
private lemma mgf_add {X Y:Ω → ℝ} (hx:Measurable X) (hy:Measurable Y)
  (hi:IndepFun X Y μ) (z:ℂ):
  complexMGF (X+Y) μ z=complexMGF X μ z*complexMGF Y μ z:=by
 have he:Measurable (fun t:ℝ => Complex.exp (z*t)):=by fun_prop
 simp only [complexMGF,Pi.add_apply,Complex.ofReal_add,mul_add,Complex.exp_add]
 exact (hi.comp he he).integral_fun_mul_eq_mul_integral
  (he.comp hx).aestronglyMeasurable (he.comp hy).aestronglyMeasurable
namespace Family
variable (r:Family μ d)
private def front (s:Finset ι) := ∑ i∈s,r.term i
private lemma front_meas (s):Measurable (r.front s):=by
 rw [front,Finset.sum_fn]
 exact Finset.measurable_sum _ (fun i _ => r.meas i)
private lemma front_mgf [IsProbabilityMeasure μ] (s:Finset ι) (z:ℂ):
  complexMGF (r.front s) μ z = ∏ i∈s,Complex.cosh (z*d i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [front,complexMGF]
 | insert i s hi ih =>
   have hei:IndepFun (r.term i) (r.front s) μ:=
    (r.indep.indepFun_finsetSum_of_notMem r.meas hi).symm
   rw [show r.front (insert i s)=r.term i+r.front s from Finset.sum_insert hi,
    mgf_add (r.meas i) (r.front_meas _) hei,r.mgf,ih,Finset.prod_insert hi]
private abbrev seen (I:Set ι):MeasurableSpace Ω:=
 ⨆ i∈I,MeasurableSpace.comap (r.term i) inferInstance
private lemma front_seen {s:Finset ι} {I:Set ι} (h:(s:Set ι)⊆I):
  Measurable[r.seen I] (r.front s):=by
 rw [front,Finset.sum_fn]
 exact Finset.measurable_sum _ (fun i hi => .of_comap_le (le_iSup₂_of_le i (h hi) le_rfl))
private lemma front_indep {s:Finset ι} {v:ℕ → Finset ι} {Y:Ω → ℝ}
  (hv : ∀ n,(v n:Set ι)⊆(s:Set ι)ᶜ)
  (hy : ∀ᵐ w ∂μ,Tendsto (fun n => r.front (v n) w) atTop (𝓝 (Y w))):
  IndepFun (r.front s) Y μ:=by
 let Z w:=limsup (fun n => r.front (v n) w) atTop
 have hz:Measurable[r.seen (s:Set ι)ᶜ] Z := .limsup fun n => r.front_seen (hv n)
 have hi:Indep (r.seen s) (r.seen (s:Set ι)ᶜ) μ:=
  indep_iSup_of_disjoint (fun i => (r.meas i).comap_le) r.indep.iIndep disjoint_compl_right
 have h:IndepFun (r.front s) Z μ:=
  indep_of_indep_of_le_right
   (indep_of_indep_of_le_left hi (r.front_seen le_rfl).comap_le) hz.comap_le
 exact h.congr .rfl (hy.mono fun _ hw => hw.limsup_eq)
variable [IsProbabilityMeasure μ]
private lemma mem (i:ι):MemLp (r.term i) 2 μ:=
 .of_bound (r.meas i).aestronglyMeasurable |d i| (.of_forall fun w => by
  rw [Real.norm_eq_abs,r.abs])
private def step (i:ι):Lp ℝ 2 μ:=(r.mem i).toLp _
private lemma recover (i:ι):(r.step i:Ω → ℝ) =ᵐ[μ] r.term i:=(r.mem i).coeFn_toLp
private lemma step_sq (s:Finset ι):
  ‖∑ i∈s,r.step i‖ ^ 2 = ∑ i∈s,d i^2:=by
 have cross (i j:ι):inner ℝ (r.step i) (r.step j) =
   ∫ w,r.term i w*r.term j w ∂μ:=by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [r.recover i,r.recover j] with w hi hj
  simp [hi,hj,mul_comm]
 rw [← real_inner_self_eq_norm_sq,sum_inner]
 refine Finset.sum_congr rfl (fun i hi => ?_)
 rw [inner_sum,Finset.sum_eq_single_of_mem i hi,cross]
 · simp_rw [← sq, ← sq_abs (r.term i _),r.abs,sq_abs]
   simp
 · intro j _ hij
   rw [cross,(r.indep.indepFun hij.symm).integral_fun_mul_eq_mul_integral
    (r.meas i).aestronglyMeasurable (r.meas j).aestronglyMeasurable,
    r.mean,zero_mul]
private lemma limit [Countable ι] (hd:Summable fun i => d i^2):
  ∃ (X:Lp ℝ 2 μ) (u:ℕ → Finset ι),
   ‖X‖ = Real.sqrt (∑' i,d i^2)∧Tendsto u atTop atTop ∧
   ∀ᵐ w ∂μ,Tendsto (fun n => r.front (u n) w) atTop (𝓝 (X w)):=by
 have hs:Summable r.step:=by
  refine summable_iff_vanishing_norm.mpr (fun ε hε => ?_)
  obtain ⟨s,h⟩:=summable_iff_vanishing_norm.mp hd (ε^2) (by positivity)
  exact ⟨s,fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le (by
   rw [r.step_sq]; exact lt_of_le_of_lt (le_abs_self _) (h t ht))⟩
 have hsq : ‖∑' i,r.step i‖ ^ 2 = ∑' i,d i^2:=
  tendsto_nhds_unique_of_eventuallyEq (hs.hasSum.norm.pow 2) hd.hasSum (.of_forall r.step_sq)
 have ht:=tendstoInMeasure_of_tendsto_Lp hs.hasSum
 have ht':TendstoInMeasure μ r.front atTop (∑' i,r.step i:Lp ℝ 2 μ):=by
  refine ht.congr (fun s => (Lp.coeFn_finsetSum ..).trans ?_) .rfl
  filter_upwards [ae_all_iff.mpr r.recover] with w hw
  simp [front,hw]
 obtain ⟨u,hu,h⟩:=ht'.exists_seq_tendsto_ae'
 exact ⟨_,u,by rw [← hsq,Real.sqrt_sq (norm_nonneg _)],hu,h⟩
end Family
end Coin
structure CoinLaw (d:ι → ℝ) (M:ℝ → ℝ) (μ:Measure Ω) (X:Ω → ℝ):Prop where
 meas:Measurable X
 integrable:Integrable X μ
 abs_le : ∫ w, |X w| ∂μ≤Real.sqrt (∑' i,d i^2)
 moments (t:ℝ):
  Integrable (fun w => Real.exp (t*X w)) μ ∧ ∫ w,Real.exp (t*X w) ∂μ≤M t
 factor (s:Finset ι) : ∃ G:ℂ → ℂ,(∀ z,AnalyticAt ℂ G z) ∧
  complexMGF X μ=fun z => (∏ i∈s,Complex.cosh (z*d i))*G z
namespace Coin.Family
variable {μ:Measure Ω} [IsProbabilityMeasure μ] {d:ι → ℝ} {M:ℝ → ℝ}
variable (r:Family μ d)
open Real
private lemma front_exp (s:Finset ι) (t:ℝ):
  Integrable (fun w => exp (t*r.front s w)) μ ∧
  ∫ w,exp (t*r.front s w) ∂μ = ∏ i∈s,cosh (t*d i):=by
 have h:=r.front_mgf s (t:ℂ)
 rw [complexMGF_ofReal,ProbabilityTheory.mgf] at h
 norm_cast at h
 refine ⟨?_,h⟩
 by_contra hn
 rw [integral_undef hn] at h
 exact (Finset.prod_pos fun _ _ => Real.cosh_pos _).ne h
variable (hM : ∀ (s:Finset ι) t, ∏ i∈s,cosh (t*d i)≤M t)
include hM
private lemma fatou {u:ℕ → Finset ι} {Y:Ω → ℝ} (hy:Measurable Y)
  (ht : ∀ᵐ w ∂μ,Tendsto (fun n => r.front (u n) w) atTop (𝓝 (Y w))) (t:ℝ):
  Integrable (fun w => exp (t*Y w)) μ ∧ ∫ w,exp (t*Y w) ∂μ≤M t:=by
 let f n w:=ENNReal.ofReal (exp (t*r.front (u n) w))
 have hb : ∫⁻ w,ENNReal.ofReal (exp (t*Y w)) ∂μ≤ENNReal.ofReal (M t):=by
  have hf n:Measurable (f n):=
   (measurable_const.mul (r.front_meas _)).exp.ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le (u:=atTop) (μ:=μ) hf).trans ?_)
  · refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [ht] with w hw
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw.const_mul t).rexp).liminf_eq.symm
  · refine le_trans (liminf_le_liminf (.of_forall fun n => ?_)) tendsto_const_nhds.liminf_eq.le
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (r.front_exp _ t).1
     (.of_forall fun _ => exp_nonneg _),(r.front_exp _ t).2]
    exact ENNReal.ofReal_le_ofReal (hM ..)
 have nn:0 ≤ᵐ[μ] fun w => exp (t*Y w) := .of_forall fun _ => exp_nonneg _
 have hi:Integrable (fun w => exp (t*Y w)) μ:=⟨by fun_prop,
  (hasFiniteIntegral_iff_ofReal nn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
 have hm:1≤M t:=by simpa using hM ∅ t
 rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at hb
 exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hm)).mp hb⟩
private lemma split {u:ℕ → Finset ι} {X:Ω → ℝ} (hx:Measurable X)
  (hu:Tendsto u atTop atTop)
  (ht : ∀ᵐ w ∂μ,Tendsto (fun n => r.front (u n) w) atTop (𝓝 (X w))) (s:Finset ι):
  ∃ G:ℂ → ℂ,(∀ z,AnalyticAt ℂ G z) ∧
   complexMGF X μ=fun z => (∏ i∈s,Complex.cosh (z*d i))*G z:=by
 classical
 let Y:=X-r.front s
 have hy:=hx.sub (r.front_meas s)
 have ht' : ∀ᵐ w ∂μ,Tendsto (fun n => r.front (u n \ s) w) atTop (𝓝 (Y w)):=by
  filter_upwards [ht] with w hw
  refine (hw.sub_const (r.front s w)).congr' ?_
  filter_upwards [hu.eventually (eventually_ge_atTop s)] with n hn
  rw [front,front,front,Finset.sum_sdiff_eq_sub hn,Pi.sub_apply]
 have hi:=r.front_indep (s:=s)
  (fun n i hi => (Finset.mem_sdiff.mp hi).2) ht'
 refine ⟨complexMGF Y μ,fun z => analyticOnNhd_complexMGF z ?_, ?_⟩
 · have he:integrableExpSet Y μ=Set.univ:=Set.eq_univ_of_forall fun t =>
    (r.fatou hM hy ht' t).1
   simp [he]
 · funext z
   have h:=mgf_add (r.front_meas s) hy hi z
   rw [show r.front s+Y=X from add_sub_cancel .., r.front_mgf] at h
   exact h
include r in
private lemma law [Countable ι] (hd:Summable fun i => d i^2):
  ∃ X,CoinLaw d M μ X:=by
 obtain ⟨X,u,hs,hu,ht⟩:=r.limit hd
 have hx:=(Lp.stronglyMeasurable X).measurable
 have hp:=Lp.memLp X
 refine ⟨X,hx,hp.integrable (by norm_num),?_,r.fatou hM hx ht,r.split hM hx hu ht⟩
 simp_rw [← Real.norm_eq_abs]
 rw [integral_norm_eq_lintegral_enorm hp.aestronglyMeasurable,
  ← eLpNorm_one_eq_lintegral_enorm hp.aestronglyMeasurable,
  ← hs,Lp.norm_def]
 exact ENNReal.toReal_mono hp.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
end Coin.Family
lemma exists_coinLaw [Countable ι] {d:ι → ℝ} {M:ℝ → ℝ}
  (hd:Summable fun i => d i^2)
  (hM : ∀ (s:Finset ι) t, ∏ i∈s,Real.cosh (t*d i)≤M t):
  ∃ (Ω:Type) (_:MeasurableSpace Ω) (μ:Measure Ω),
   IsProbabilityMeasure μ ∧ ∃ X,CoinLaw d M μ X:=by
 obtain ⟨Ω,m,μ,hμ,⟨r⟩⟩:=Coin.exists_family d
 exact ⟨Ω,m,μ,hμ,r.law hM hd⟩
end Interpolation
end CurveBSD.BSD.P1
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.P1
namespace Interpolation
open Filter Topology
def iy (t:ℝ):ℂ:=Complex.I*t
@[simp] lemma iy_re (t:ℝ):(iy t).re=0:=by simp [iy]
@[simp] lemma iy_im (t:ℝ):(iy t).im=t:=by simp [iy]
@[simp] lemma iy_zero:iy 0=0:=by simp [iy]
@[simp] lemma iy_neg (t:ℝ):iy (-t) = -iy t:=by simp [iy]
lemma dist_iy (s t:ℝ):dist (iy s) (iy t) = |s-t| := by simp [dist_eq_norm,iy, ← mul_sub, ← Complex.ofReal_sub]
def pitch (b:ℝ):ℝ:=4*(b+1)
def poleCost (b:ℝ):ℝ:=2*pitch b^2
def post (b y:ℝ):ℂ:=pitch b/2+iy y
def phase (b y:ℝ):ℂ:=if y=0 then 1 else -(post b (-y))/post b y
def denominator (b y:ℝ) (z:ℂ):ℂ:=z-iy y+pitch b
def unitPart (b y:ℝ) (z:ℂ):ℂ:=phase b y/denominator b y z
def factor (b y:ℝ) (z:ℂ):ℂ:=(z-iy y)*unitPart b y z
def blaschke (m:ℝ → ℕ) (b:ℝ) (z:ℂ):ℂ:=
 ∏' y,factor b y z^m y
open Complex
variable {b:ℝ} {z:ℂ}
section Factor
variable (hb:0≤b)
include hb
lemma pitch_ge:4≤pitch b:=by unfold pitch; linarith
lemma poleCost_pos:0<poleCost b:=by unfold poleCost pitch; positivity
lemma post_ge (y:ℝ):W y≤2 * ‖post b y‖ := by
 have hr:=re_le_norm (post b y)
 have hi:=abs_im_le_norm (post b y)
 simp [post] at *
 unfold W
 linarith [pitch_ge hb]
lemma post_ne (y:ℝ):post b y≠0:=
 norm_pos_iff.mp (by linarith [W_pos y,post_ge hb y])
lemma norm_phase (y:ℝ) : ‖phase b y‖ = 1:=by
 have he:post b (-y)=(starRingEnd ℂ) (post b y):=by simp [post,iy,map_ofNat]
 unfold phase
 split
 · exact norm_one
 · rw [he,norm_div,norm_neg,norm_conj,div_self (norm_ne_zero_iff.mpr (post_ne hb y))]
variable (hz : |z.re| ≤ b+2)
include hz
lemma denominator_ge (y:ℝ):W (z.im-y)≤2 * ‖denominator b y z‖ := by
 have hr:=re_le_norm (denominator b y z)
 have hi:=abs_im_le_norm (denominator b y z)
 simp [denominator,pitch,W] at *
 linarith [(abs_le.mp hz).1]
lemma den_one (y:ℝ):1 ≤ ‖denominator b y z‖ := by
 have:=denominator_ge hb hz y
 unfold W at this
 linarith [abs_nonneg (z.im-y)]
lemma denominator_ne (y:ℝ):denominator b y z≠0:=
 norm_pos_iff.mp (zero_lt_one.trans_le (den_one hb hz y))
omit hb hz in
lemma denominator_sq (y:ℝ) : ‖denominator b y z‖^2 =
  ‖z-iy y‖^2+pitch b*(pitch b+2*z.re):=by
 simp [denominator,Complex.sq_norm,normSq_apply]; ring
set_option maxHeartbeats 620000 in
lemma unitPart_analytic (y:ℝ):AnalyticAt ℂ (unitPart b y) z:=
 (show AnalyticAt ℂ (fun _:ℂ => phase b y) z from analyticAt_const).div
  (show AnalyticAt ℂ (fun w => w-iy y+pitch b) z from (analyticAt_id.sub analyticAt_const).add analyticAt_const)
  (denominator_ne hb hz y)
lemma unitPart_ne (y:ℝ):unitPart b y z≠0:=
 div_ne_zero (norm_ne_zero_iff.mp (by rw [norm_phase hb]; norm_num)) (denominator_ne hb hz y)
lemma factor_analytic (y:ℝ):AnalyticAt ℂ (factor b y) z:=
 (analyticAt_id.sub analyticAt_const).mul (unitPart_analytic hb hz y)
omit hz in
lemma norm_factor (y:ℝ) : ‖factor b y z‖ = ‖z-iy y‖ / ‖denominator b y z‖ := by
 rw [factor,unitPart,norm_mul,norm_div,norm_phase hb,mul_one_div]
lemma norm_factor_le (y:ℝ) : ‖factor b y z‖ ≤ 1:=by
 rw [norm_factor hb,div_le_one (norm_pos_iff.mpr (denominator_ne hb hz y)),
  ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),denominator_sq]
 exact le_add_of_nonneg_right (mul_nonneg (by unfold pitch; positivity)
  (by unfold pitch; linarith [(abs_le.mp hz).1]))
lemma factor_ne {y:ℝ} (hy:z≠iy y):factor b y z≠0:=
 mul_ne_zero (sub_ne_zero.mpr hy) (unitPart_ne hb hz y)
def phaseCost (b N:ℝ):=8+pitch b*(N+pitch b)*(4*N)
lemma factor_sub_one {N:ℝ} (hN:2 + ‖z‖ ≤ N) (y:ℝ):
  ‖factor b y z-1‖ ≤ phaseCost b N/W (0-y)^2:=by
 have hn:0<N:=by linarith [norm_nonneg z]
 have hp:0<pitch b:=by unfold pitch; positivity
 by_cases hy:y=0
 · refine (norm_sub_le ..).trans ?_
   subst y
   have h:8≤phaseCost b N:=le_add_of_nonneg_right (by positivity)
   norm_num [W]
   linarith [norm_factor_le hb hz 0]
 have hw:W (0-y)^2≤4*N*(‖post b y‖ * ‖denominator b y z‖):=by
  rw [sq,show 4*N*_=(2 * ‖post b y‖)*(N*(2 * ‖denominator b y z‖)) by ring]
  refine mul_le_mul (by simpa [W] using post_ge hb y) ?_ (W_pos _).le (by positivity)
  rw [show 0-y = -z.im+(z.im-y) by ring]
  refine (W_add ..).trans (mul_le_mul ?_ (denominator_ge hb hz y) (W_pos _).le hn.le)
  unfold W
  rw [abs_neg]
  linarith [abs_im_le_norm z]
 have hu : ‖z+pitch b/2‖ ≤ N+pitch b:=by
  refine (norm_add_le ..).trans ?_
  rw [norm_div,norm_real,Real.norm_of_nonneg hp.le]
  norm_num
  linarith
 have he:factor b y z-1 = -(pitch b*(z+pitch b/2)) /
   (post b y*denominator b y z):=by
  rw [factor,unitPart,phase,ite_eq_right hy]
  field_simp [post_ne hb,denominator_ne hb hz]
  unfold post denominator
  rw [iy_neg]
  ring
 rw [he,norm_div,norm_neg,norm_mul,norm_real,Real.norm_of_nonneg hp.le,norm_mul,
  div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr (post_ne hb y))
   (norm_pos_iff.mpr (denominator_ne hb hz y))) (by positivity)]
 refine (mul_le_mul (mul_le_mul_of_nonneg_left hu hp.le) hw (sq_nonneg _) (by positivity)).trans ?_
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
lemma factor_inv_le {y:ℝ} (hy:z≠iy y):
  ‖factor b y z‖⁻¹≤1+poleCost b / ‖z-iy y‖ ^ 2:=by
 refine (le_self_pow₀ (one_le_inv₀ (norm_pos_iff.mpr (factor_ne hb hz hy)) |>.mpr
  (norm_factor_le hb hz y)) (by decide:2≠0)).trans ?_
 have h:=pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) 2
 rw [norm_factor hb,inv_div,div_pow,div_le_iff₀ h,denominator_sq,add_mul,one_mul,
  div_mul_cancel₀ _ h.ne',add_le_add_iff_left,poleCost,sq,
  mul_left_comm 2]
 exact mul_le_mul_of_nonneg_left (by unfold pitch; linarith [(abs_le.mp hz).2])
  (by unfold pitch; positivity)
lemma factor_pow_sub_one {N:ℝ} (ht:2 + ‖z‖ ≤ N) (y:ℝ) (n:ℕ):
  ‖factor b y z^n-1‖ ≤ phaseCost b N*(n/W (0-y)^2):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ]
   set u:=factor b y z
   rw [show u^n*u-1=(u^n-1)*u+(u-1) by ring]
   refine (norm_add_le ..).trans ?_
   rw [norm_mul,Nat.cast_succ]
   exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (norm_factor_le hb hz y)).trans ih)
    (factor_sub_one hb hz ht y)).trans_eq (by ring)
end Factor
namespace Blaschke
variable {m:ℝ → ℕ} {D:ℝ} (hm:LogSparse m D) (hb:0≤b)
include hm hb
section
variable (hz : |z.re| ≤ b+2)
include hz
lemma summable:Summable (fun y => ‖factor b y z^m y-1‖):=
 ((hm.summable_kernel 0).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _)
  (fun y => factor_pow_sub_one hb hz le_rfl y (m y))
lemma multipliable:Multipliable (fun y => factor b y z^m y):=by
 simpa using multipliable_one_add_of_summable (summable hm hb hz)
lemma hasProd:HasProd (fun y => factor b y z^m y) (blaschke m b z):=
 (multipliable hm hb hz).hasProd
lemma ne_zero (h : ∀ y,m y≠0 → z≠iy y):blaschke m b z≠0:=by
 simpa [blaschke] using tprod_one_add_ne_zero_of_summable (fun y => by
  rw [add_sub_cancel]
  by_cases hy:m y=0
  · simp [hy]
  · exact pow_ne_zero _ (factor_ne hb hz (h y hy))) (summable hm hb hz)
lemma norm_le : ‖blaschke m b z‖ ≤ 1:=by
 refine le_of_tendsto' (hasProd hm hb hz).norm ?_
 intro s
 dsimp only
 refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
 intro y _
 rw [norm_pow]
 exact pow_le_one₀ (norm_nonneg _) (norm_factor_le hb hz y)
end
lemma analytic (hz : |z.re| < b+2):AnalyticAt ℂ (blaschke m b) z:=by
 let S:={w:ℂ | |w.re| < b+2}∩{w:ℂ | 2 + ‖w‖ < 3 + ‖z‖}
 have ho:IsOpen S:=(isOpen_lt (by fun_prop) continuous_const).inter
  (isOpen_lt (by fun_prop) continuous_const)
 have hzS:z∈S:=⟨hz,add_lt_add_of_lt_of_le (show (2:ℝ)<3 by norm_num) (le_refl ‖z‖)⟩
 have ha (y):DifferentiableOn ℂ (fun w => factor b y w^m y) S:=
  fun _ hw => ((factor_analytic hb hw.1.le y).pow _).differentiableAt.differentiableWithinAt
 have hu:HasProdLocallyUniformlyOn (fun y w => factor b y w^m y) (blaschke m b) S:=by
  unfold blaschke
  simpa using ((hm.summable_kernel 0).mul_left (phaseCost b (3 + ‖z‖)))
   |>.hasProdLocallyUniformlyOn_one_add (f:=fun y w => factor b y w^m y-1) ho
    (.of_forall fun y _ hw => factor_pow_sub_one hb hw.1.le hw.2.le y (m y))
    (fun y => (ha y).continuousOn.sub continuousOn_const)
 rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hu
 exact (hu.differentiableOn
  (.of_forall (fun s => .fun_finsetProd (fun y _ => ha y))) ho).analyticAt (ho.mem_nhds hzS)
def omitAt (m:ℝ → ℕ) (y:ℝ) (x:ℝ):ℕ:=if x=y then 0 else m x
omit hb in
lemma sparse_omitAt (y:ℝ):LogSparse (omitAt m y) D:=
 hm.mono (fun x => by unfold omitAt; split <;> simp)
lemma split (hz : |z.re| ≤ b+2) (y:ℝ):
  blaschke m b z=factor b y z^m y*blaschke (omitAt m y) b z:=by
 unfold blaschke
 rw [Multipliable.tprod_eq_mul_tprod_ite' y]
 · congr 1
   refine tprod_congr fun x => ?_
   unfold omitAt
   split <;> simp
 · exact (multipliable (sparse_omitAt hm y) hb hz).congr (fun x => by
    rw [Function.update_apply]
    unfold omitAt
    split <;> simp_all)
lemma omit_ne_zero (y:ℝ):blaschke (omitAt m y) b (iy y)≠0:=by
 refine ne_zero (sparse_omitAt hm y) hb (by rw [iy_re,abs_zero]; positivity)
  fun t ht he => ht ?_
 have:t=y:=by simpa using congrArg im he.symm
 simp [omitAt,this]
lemma peel (hz : |z.re| ≤ b+2) (y:ℝ):
  blaschke m b z =
   (z-iy y)^m y*(blaschke (omitAt m y) b z*unitPart b y z^m y):=by
 rw [split hm hb hz y,factor,mul_pow,mul_assoc,mul_comm (_^_) (blaschke ..)]
lemma order (y:ℝ):analyticOrderAt (blaschke m b) (iy y)=m y:=by
 have hy : |(iy y).re| < b+2:=by rw [iy_re,abs_zero]; positivity
 refine (analytic hm hb hy).analyticOrderAt_eq_natCast.mpr
  ⟨_,(analytic (sparse_omitAt hm y) hb hy).mul ((unitPart_analytic hb hy.le y).pow (m y)),
   mul_ne_zero (omit_ne_zero hm hb y) (pow_ne_zero _ (unitPart_ne hb hy.le y)), ?_⟩
 filter_upwards [continuous_re.abs.continuousAt.eventually (gt_mem_nhds hy)]
  with w hw using peel hm hb (le_of_lt hw) y
lemma zero {y:ℝ} (hy:m y≠0):blaschke m b (iy y)=0:=by
 rw [split hm hb (by rw [iy_re,abs_zero]; positivity) y]
 simp [factor,hy]
end Blaschke
end Interpolation
end CurveBSD.BSD.P1
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1
namespace Interpolation
open Set
section
structure Boxes (a b:ℝ) (m:ℝ → ℕ) (M:ℕ) where
 pos:0<a
 le:a≤b
 h:ℤ → ℝ
 bound (n:ℤ):h n∈Icc (n:ℝ) (n+1/2)
 lower n : ∀ z∈rectBoundary (-(a/2)) (a/2) (h n) (h (n+1)),(W n^M)⁻¹ ≤ ‖blaschke m b z‖
 unique y:m y≠0 → ∃! n,y∈Ioo (h n) (h (n+1))
 free n:m (h n)=0
end
namespace Contours
open MeasureTheory Filter Topology Real Set
private def penalty:=(Icc (-1) 1).indicator (fun x => -log x)
private def loss (b x:ℝ):=log (1+poleCost b/x^2)
private lemma penalty_nonneg (x:ℝ):0≤penalty x:=
 indicator_nonneg (fun y hy => neg_nonneg.mpr (by
  rw [← log_abs]
  exact log_nonpos (abs_nonneg _) (abs_le.mpr hy))) x
private lemma integrable_penalty:Integrable penalty:=
 (integrable_indicator_iff measurableSet_Icc).mpr
  (((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
   intervalIntegral.intervalIntegrable_log'.1).neg)
private lemma loss_le {b:ℝ} (hb:0<b) (x:ℝ):
  loss b x≤9*poleCost b/W x^2+2*penalty x:=by
 have hp:=poleCost_pos hb.le
 have h:=penalty_nonneg x
 by_cases hx:x=0
 · rw [loss,hx,zero_pow (by decide),div_zero,add_zero,log_one]
   subst x
   positivity
 have hxp:=sq_pos_of_ne_zero hx
 rcases le_total 1 |x| with hx' | hx'
 · refine le_add_of_le_of_nonneg ?_ (by positivity)
   calc
    _≤1+poleCost b/x^2-1:=log_le_sub_one_of_pos (by positivity)
    _≤_:=by
     rw [add_sub_cancel_left,div_le_div_iff₀ hxp (by positivity),mul_comm 9,mul_assoc]
     refine mul_le_mul_of_nonneg_left ?_ hp.le
     unfold W
     nlinarith [sq_abs x]
 · rw [loss,one_add_div hxp.ne',log_div (by positivity) hxp.ne',log_pow,
    penalty,indicator_of_mem (show x∈Icc (-1) 1 from abs_le.mp hx'),mul_neg, ← sub_eq_add_neg]
   norm_num
   have hs:x^2≤1:=by nlinarith [sq_abs x,abs_nonneg x]
   calc
    log _≤x^2+poleCost b-1:=log_le_sub_one_of_pos (by positivity)
    _≤poleCost b:=by linarith
    _≤_:=by
     rw [le_div_iff₀ (by positivity),mul_comm 9]
     exact mul_le_mul_of_nonneg_left (by unfold W; nlinarith [abs_nonneg x]) hp.le
private def total:ℝ := ∫ x,penalty x
private lemma total_nonneg:0≤total:=integral_nonneg penalty_nonneg
variable {m:ℝ → ℕ} {D b d:ℝ}
private lemma choose_penalty (hm:LogSparse m D) (hd:0<d) (hd':d≤1) (t:ℝ):
  ∃ x∈Icc t (t+d),m x=0 ∧ ∀ s:Finset ℝ,
   ∑ y∈s,(m y:ℝ)*penalty (x-y) ≤
   d⁻¹*total*16*(LogSparse.kernelC*D*log (W t)):=by
 let w:=(hm.finite t 2).toFinset
 let f (x:ℝ) := ∑ y∈w,(m y:ℝ)*penalty (x-y)
 have hi (y:ℝ):Integrable (fun x => (m y:ℝ)*penalty (x-y)):=
  (integrable_penalty.comp_sub_right y).const_mul _
 have hf:Integrable f:=integrable_finsetSum _ (fun _ _ => hi _)
 have hnn (x:ℝ):0≤f x:=Finset.sum_nonneg (fun _ _ =>
  mul_nonneg (by positivity) (penalty_nonneg _))
 let S:=Icc t (t+d) \ {x | m x≠0}
 have hS:volume S=ENNReal.ofReal d:=by
  unfold S
  rw [measure_sdiff_null (hm.countable.measure_zero volume),
   Real.volume_Icc,add_sub_cancel_left]
 obtain ⟨x,⟨hx,hx'⟩,h⟩:=exists_le_setAverage (s:=S) (by rw [hS]; positivity)
  (by rw [hS]; exact ENNReal.ofReal_ne_top) hf.integrableOn
 rw [setAverage_eq,Measure.real,hS,ENNReal.toReal_ofReal hd.le,smul_eq_mul] at h
 refine ⟨x,hx,not_not.mp hx',fun s => ?_⟩
 have hoff (y:ℝ) (hy:y∉w):(m y:ℝ)*penalty (x-y)=0:=by
  by_cases hy':m y=0
  · simp [hy']
  · rw [penalty,indicator_of_notMem,mul_zero]
    intro hc
    exact hy ((Set.Finite.mem_toFinset _).mpr ⟨hy',abs_le.mpr
     ⟨by linarith [hx.2,hc.1],by linarith [hx.1,hc.2]⟩⟩)
 calc
  _ ≤ ∑ y∈s∪w,(m y:ℝ)*penalty (x-y):=
   Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (by positivity) (penalty_nonneg _))
  _=f x:=(Finset.sum_subset Finset.subset_union_right (fun y _ => hoff y)).symm
  _≤d⁻¹ * ∫ x,f x:=h.trans (mul_le_mul_of_nonneg_left
   (setIntegral_le_integral hf (.of_forall hnn)) (by positivity))
  _=d⁻¹*total * ∑ y∈w,(m y:ℝ):=by
   simp only [f,integral_finsetSum w (fun y _ => hi y),integral_const_mul,
    integral_sub_right_eq_self, ← Finset.sum_mul,total]
   ring
  _≤_:=by
   rw [mul_assoc _ 16]
   refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) total_nonneg)
   refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm.sum_kernel t w) (by norm_num))
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun y hy => ?_
   have h' : |t-y| ≤ 2:=((Set.Finite.mem_toFinset _).mp hy).2
   rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm 16]
   exact mul_le_mul_of_nonneg_left
    (by unfold W; nlinarith [abs_nonneg (t-y)]) (by positivity)
private def heightCost (b d D:ℝ):=
 (18*poleCost b+32*d⁻¹*total)*(LogSparse.kernelC*D)
private lemma heightCost_pos (hb:0<b) (hd:0<d) (hD:0<D):0<heightCost b d D:=by
 unfold heightCost
 have:=LogSparse.kernelC_pos
 have:=poleCost_pos hb.le
 have:=total_nonneg
 positivity
private lemma log_compare {s t:ℝ} (h:W s≤2*W t):log (W s)≤2*log (W t):=by
 rw [two_mul, ← log_mul (W_pos _).ne' (W_pos _).ne']
 exact Real.log_le_log (W_pos _) (h.trans (mul_le_mul_of_nonneg_right
  (by simp [W]) (W_pos _).le))
private lemma choose_height (hm:LogSparse m D) (hb:0<b)
  (hd:0<d) (hd':d≤1) (t:ℝ):
  ∃ x∈Icc t (t+d),m x=0 ∧ ∀ s:Finset ℝ,
   ∑ y∈s,(m y:ℝ)*loss b (x-y)≤heightCost b d D*log (W t):=by
 obtain ⟨x,hx,hx',h⟩:=choose_penalty hm hd hd' t
 have hl:=log_compare (s:=x) (t:=t) (W_close (abs_le.mpr
  ⟨by linarith [hx.1],by linarith [hx.2]⟩))
 have hp:=poleCost_pos hb.le
 refine ⟨x,hx,hx',fun s => ?_⟩
 calc
  _≤9*poleCost b*(∑ y∈s,(m y:ℝ)/W (x-y)^2) +
    2 * ∑ y∈s,(m y:ℝ)*penalty (x-y):=by
   rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
   refine Finset.sum_le_sum fun y _ => ?_
   exact (mul_le_mul_of_nonneg_left (loss_le hb _) (Nat.cast_nonneg _)).trans_eq (by ring)
  _≤_:=(add_le_add
   (mul_le_mul_of_nonneg_left ((hm.sum_kernel x s).trans (mul_le_mul_of_nonneg_left hl
     (mul_nonneg LogSparse.kernelC_pos.le hm.pos.le))) (by positivity))
   (mul_le_mul_of_nonneg_left (h s) (by norm_num))).trans_eq (by unfold heightCost; ring)
variable {z:ℂ} {y a:ℝ}
private lemma factor_lower (hb:0<b) {x:ℝ} (hz : |z.re| < b+2)
  (hx:x≠y) (hd : |x-y| ≤ ‖z-iy y‖):
  exp (-loss b (x-y)) ≤ ‖factor b y z‖ := by
 have hxp:=abs_pos.mpr (sub_ne_zero.mpr hx)
 have hne:z≠iy y:=
  sub_ne_zero.mp (norm_pos_iff.mp (hxp.trans_le hd))
 rw [exp_neg,inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (factor_ne hb.le hz.le hne))]
 have hp:=poleCost_pos hb.le
 rw [loss,exp_log (by positivity), ← sq_abs (x-y)]
 exact (factor_inv_le hb.le hz.le hne).trans (add_le_add_right
  (div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_left₀ hxp.le hd _)) _)
private lemma lower (hm:LogSparse m D) (hb:0<b) (hz : |z.re| < b+2)
  {M:ℕ} {t:ℝ} (f:ℝ → ℝ)
  (hf : ∀ y,m y≠0 → exp (-f y) ≤ ‖factor b y z‖)
  (hs : ∀ s:Finset ℝ, ∑ y∈s,(m y:ℝ)*f y≤M*log (W t)):
  (W t^M)⁻¹ ≤ ‖blaschke m b z‖ := by
 rw [← exp_log (pow_pos (W_pos _) M), ← exp_neg,log_pow]
 refine ge_of_tendsto' (Tendsto.norm (Blaschke.hasProd hm hb.le hz.le)) fun s => ?_
 refine (Real.exp_le_exp.mpr (neg_le_neg (hs s))).trans ?_
 rw [← Finset.sum_neg_distrib,Real.exp_sum,norm_prod]
 refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun y _ => ?_
 rw [← mul_neg,Real.exp_nat_mul,norm_pow]
 by_cases hy:m y=0
 · simp [hy]
 exact pow_le_pow_left₀ (exp_pos _).le (hf y hy) _
private def wallCost (a b:ℝ):=poleCost b*(1+4/a)^2
private lemma wall (ha:0<a) (hb:0<b) (hz : |z.re| < b+2) (hw : |z.re| = a/2) (y:ℝ):
  exp (-(wallCost a b/W (z.im-y)^2)) ≤ ‖factor b y z‖ := by
 have hd:a/2 ≤ ‖z-iy y‖ := by
  rw [← hw]
  simpa using Complex.abs_re_le_norm (z-iy y)
 have hp:=(by positivity:0<a/2).trans_le hd
 have hne:=sub_ne_zero.mp (norm_pos_iff.mp hp)
 rw [exp_neg,inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (factor_ne hb.le hz.le hne))]
 refine (factor_inv_le hb.le hz.le hne).trans ?_
 rw [add_comm]
 refine (add_le_add_left ?_ _).trans (Real.add_one_le_exp _)
 rw [div_le_div_iff₀ (by positivity) (by positivity),wallCost,mul_assoc, ← mul_pow]
 refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le ?_ 2) (poleCost_pos hb.le).le
 have hi : |z.im-y| ≤ ‖z-iy y‖ := by simpa using Complex.abs_im_le_norm (z-iy y)
 unfold W
 have ht:2≤4/a * ‖z-iy y‖ := by rw [div_mul_eq_mul_div,le_div_iff₀ ha]; linarith
 linarith
private lemma unique_interval {h:ℤ → ℝ}
  (hx : ∀ n:ℤ,h n∈Icc (n:ℝ) (n+1/2))
  (y:ℝ) (hy : ∀ n,y≠h n):
  ∃! n,y∈Ioo (h n) (h (n+1)):=by
 have hf (i j:ℤ) (hij:i<j):h i<h j:=by
  have:(i:ℝ)+1≤j:=by exact_mod_cast (by omega:i+1≤j)
  nlinarith [(hx i).2,(hx j).1]
 have hm:=(show StrictMono h from fun _ _ => hf _ _).monotone
 obtain ⟨n,hn⟩ : ∃ n,y∈Ioo (h n) (h (n+1)):=by
  let n := ⌊y⌋
  rcases lt_or_gt_of_ne (hy n) with he | he
  · refine ⟨n-1, ?_,by simpa⟩
    have hi:(n:ℝ)≤y:=Int.floor_le _
    have hx':=(hx (n-1)).2
    push_cast at hx'
    linarith
  · refine ⟨n,he,lt_of_lt_of_le ?_ (hx (n+1)).1⟩
    push_cast
    exact Int.lt_floor_add_one _
 refine ⟨n,hn,fun i hi => ?_⟩
 rcases lt_trichotomy i n with h|h|h
 · exact (not_lt_of_ge (hm (show i+1≤n by omega)) (hn.1.trans hi.2)).elim
 · exact h
 · exact (not_lt_of_ge (hm (show n+1 ≤ i by omega)) (hi.1.trans hn.2)).elim
end Contours
open Contours Real Set
lemma choose_boxes {a b D:ℝ} (ha:0<a) (hab:a≤b) (hD:0<D):
  ∃ M:ℕ, ∀ m,LogSparse m D → Nonempty (Boxes a b m M):=by
 have hb:=ha.trans_le hab
 let C:=heightCost b (1/2) D
 have hC:0<C:=heightCost_pos hb (by norm_num) hD
 obtain ⟨M,hM⟩:=exists_nat_gt (max (C*2) (wallCost a b*(LogSparse.kernelC*D)*2))
 rw [max_lt_iff] at hM
 refine ⟨M,fun m hm => ?_⟩
 choose h hx hm' hl using fun n:ℤ => choose_height hm hb
  (by norm_num:(0:ℝ)<1/2) (by norm_num) n
 refine ⟨⟨ha,hab,h,hx,?_,fun y hy =>
  unique_interval hx y (by rintro n rfl; exact hy (hm' n)),hm'⟩⟩
 intro n z hz
 obtain ⟨h₁,h₂⟩:=hx n
 obtain ⟨h₃,h₄⟩:=hx (n+1)
 push_cast at h₃ h₄
 obtain ⟨hr,hlow,hup⟩:=rectBoundary_subset (by linarith) (by linarith) hz
 have hz' : |z.re| < b+2:=(abs_le.mpr hr).trans_lt (by linarith)
 rcases hz with ⟨-,he⟩ | ⟨he,-⟩
 · obtain ⟨j,hj,hj'⟩ : ∃ j:ℤ,z.im=h j ∧ |(j:ℝ)-n| ≤ 2:=by
    rcases (show z.im=_∨z.im=_ from he) with e|e <;> exact ⟨_,e,by push_cast; norm_num⟩
   refine lower hm hb hz' (fun y => loss b (h j-y)) (fun y hy =>
    factor_lower hb hz' (by rintro rfl; exact hy (hm' j)) ?_) ?_
   · rw [← hj]
     simpa using Complex.abs_im_le_norm (z-iy y)
   intro s
   refine (hl j s).trans ((mul_le_mul_of_nonneg_left
    (log_compare (W_close hj')) hC.le).trans ?_)
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right hM.1.le (log_W_pos _).le
 · have hw : |z.re| = a/2:=by
    rcases (show z.re=_∨z.re=_ from he) with e|e <;>
     simp [e,abs_of_pos (half_pos ha)]
   have hp:0≤wallCost a b:=mul_nonneg (poleCost_pos hb.le).le (sq_nonneg _)
   refine lower hm hb hz' (fun y => wallCost a b/W (z.im-y)^2)
    (fun y _ => wall ha hb hz' hw y) ?_
   intro s
   have hi : |z.im-n| ≤ 2:=abs_le.mpr ⟨by linarith,by linarith⟩
   calc
    _=wallCost a b * ∑ y∈s,(m y:ℝ)/W (z.im-y)^2:=by
     rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _≤_:=by
     refine (mul_le_mul_of_nonneg_left ((hm.sum_kernel z.im s).trans
      (mul_le_mul_of_nonneg_left (log_compare (W_close hi))
       (mul_nonneg LogSparse.kernelC_pos.le hD.le))) hp).trans ?_
     rw [← mul_assoc, ← mul_assoc]
     exact mul_le_mul_of_nonneg_right hM.2.le (log_W_pos _).le
end Interpolation
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.P1
open Set
def Room (E:Set ℝ) (T C:ℝ):Prop:=
 ∀ L:ℝ,1≤L → ∃ u, |u-T| ≤ C*L∧Icc (u-L/2) (u+L/2)⊆E
namespace Room
variable {E E':Set ℝ} {T C C':ℝ}
lemma shift (h:Room E T C) (t:ℝ):
  Room {x | x+t∈E} (T-t) C:=by
 intro L hL
 obtain ⟨u,hu,h'⟩:=h L hL
 refine ⟨u-t,by simpa,fun x hx => h' ⟨?_, ?_⟩⟩
 · linarith [hx.1]
 · linarith [hx.2]
variable {n:ℕ}
def bank (T:ℝ) (i:Fin n) (upper:Bool):Set ℝ:=
 {x | (if upper then x≤T-1 else T+1≤x) ∧ |T|/2+1 ≤ |x| ∧
  ∃ m:ℕ,m % n=i.val ∧ |x-T| ∈ Icc (16^m) (2*16^m)}
private lemma scale_gap {m k:ℕ} (h:m<k):(16:ℝ)*16^m≤16^k:=by
 rw [← pow_succ']
 exact pow_le_pow_right₀ (by norm_num) h
lemma bank_near {i:Fin n} {u:Bool} {x:ℝ} (hx:x∈bank T i u):
  (if u then x≤T-1 else T+1≤x) ∧ |T|/2+1 ≤ |x| := ⟨hx.1,hx.2.1⟩
private lemma base_scale (i:Fin n) {L:ℝ} (hL:1≤L):
  ∃ m:ℕ,m % n=i.val∧L≤(16:ℝ)^m∧(16:ℝ)^m≤16^n*16^n*L:=by
 have hn:0<n:=Nat.zero_le _ |>.trans_lt i.isLt
 obtain ⟨k,hk,hk'⟩:=exists_nat_pow_near hL
  (one_lt_pow₀ (by norm_num:(1:ℝ)<16) hn.ne')
 refine ⟨i.val+n*(k+1), ?_, ?_, ?_⟩
 · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
 · rw [← pow_mul] at hk'
   exact hk'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
 · rw [pow_add,pow_mul,pow_succ', ← mul_assoc]
   exact mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.isLt.le)
     (pow_nonneg (by norm_num) _))
    hk (pow_nonneg (pow_nonneg (by norm_num) _) _)
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
def bankConst (n:ℕ):ℝ:=2*(16^n*(16^n*16^n))
lemma bankConst_ge (n:ℕ):1≤bankConst n:=by
 have h:(1:ℝ)≤16^n:=one_le_pow₀ (by norm_num)
 exact one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_mul_of_one_le_of_one_le h (one_le_mul_of_one_le_of_one_le h h))
private lemma good_scale (T:ℝ) (i:Fin n) {L:ℝ} (hL:1≤L):
  ∃ m:ℕ,m % n=i.val∧L≤(16:ℝ)^m∧2*16^m≤bankConst n*L ∧
   (∀ x, |x-T| ∈ Icc (16^m) (2*16^m) → |T|/2+1 ≤ |x|):=by
 obtain ⟨m,hm,hml,hmb⟩:=base_scale i hL
 have hn:0<n:=Nat.zero_le _ |>.trans_lt i.isLt
 have hmn:=scale_gap (show m<n+m by omega)
 have hu:2*16^(n+m)≤bankConst n*L:=by
  rw [pow_add,bankConst,mul_assoc,mul_assoc (16^n:ℝ)]
  exact mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hmb (pow_nonneg (by norm_num) _)) (by norm_num)
 by_cases h:6*16^m ≤ |T|
 · refine ⟨m,hm,hml,by linarith,fun x hx => ?_⟩
   linarith [hx.2,show |T| ≤ |x-T| + |x| from
    (by simpa [abs_sub_comm T x] using abs_sub_le T x 0)]
 · refine ⟨n+m,by simpa using hm,by linarith,hu,fun x hx => ?_⟩
   linarith [hx.1,show |x-T| ≤ |x| + |T| from (by simpa using abs_sub_le x 0 T)]
lemma room_bank (T:ℝ) (i:Fin n) (upper:Bool):
  Room (bank T i upper) T (bankConst n):=by
 intro L hL
 obtain ⟨m,hm,hml,hmb,g⟩:=good_scale T i hL
 cases upper
 · refine ⟨T+3*16^m/2,abs_le.mpr ⟨by linarith,by linarith⟩,
    fun x ⟨hx,hx'⟩ => ?_⟩
   have h : |x-T| ∈ Icc (16^m) (2*16^m):=by
    rw [abs_of_nonneg (by linarith:0≤x-T)]
    exact ⟨by linarith,by linarith⟩
   exact ⟨show T+1≤x by linarith,g x h,m,hm,h⟩
 · refine ⟨T-3*16^m/2,abs_le.mpr ⟨by linarith,by linarith⟩,
    fun x ⟨hx,hx'⟩ => ?_⟩
   have h : |x-T| ∈ Icc (16^m) (2*16^m):=by
    rw [abs_of_nonpos (by linarith:x-T≤0)]
    exact ⟨by linarith,by linarith⟩
   exact ⟨show x≤T-1 by linarith,g x h,m,hm,h⟩
end Room
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD
section
structure Obs (α:Type) where
 rel:α → α → Prop
 equivalence:Equivalence rel
 balanced : ∀ a b,Nat.card {c // rel a c}=Nat.card {c // rel b c}
lemma Obs.ext {α:Type} {a₁ a₂:Obs α}
  (h1:a₁.rel=a₂.rel):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Obs.mk.injEq]
 exact h1
namespace Obs
variable {α β:Type}
instance:CoeFun (Obs α) (fun _ => α → α → Prop):=⟨rel⟩
variable (o p:Obs α)
lemma refl (a:α):o a a:=o.equivalence.refl a
lemma symm {a b:α} (h:o a b):o b a:=o.equivalence.symm h
lemma trans {a b c:α} (h:o a b) (g:o b c):o a c:=o.equivalence.trans h g
def ListBound (d:ℕ):Prop:=
 ∀ a, ∃ s:Finset α,s.card≤d ∧ ∀ b,p a b → ∃ c∈s,o b c
lemma ListBound.mono {o p:Obs α} {d d':ℕ} (h:o.ListBound p d) (h':d≤d'):
  o.ListBound p d':=fun a => by
 obtain ⟨s,hs,hcov⟩:=h a
 exact ⟨s,hs.trans h',hcov⟩
lemma listBound_of_forall (h : ∀ a b,p a b → o a b):o.ListBound p 1:=
 fun a => ⟨{a},by simp,fun b hab => ⟨a,by simp,o.symm (h a b hab)⟩⟩
def comap (e:β ≃ α):Obs β where
 rel a b:=o (e a) (e b)
 equivalence:=⟨fun _ => o.refl _,o.symm,o.trans⟩
 balanced a b:=
  (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans <|
  (o.balanced (e a) (e b)).trans (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).symm
@[simp] theorem comap_rel (e:β ≃ α) (a b:β):(o.comap e) a b ↔ o (e a) (e b) := .rfl
private lemma card_fst (a:α):
  Nat.card {b:α×β // o a b.1}=Nat.card {c // o a c}*Nat.card β:=
 (Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd).trans (Nat.card_prod _ _)
def fst:Obs (α×β) where
 rel a b:=o a.1 b.1
 equivalence:=⟨fun _ => o.refl _,o.symm,o.trans⟩
 balanced a b:=by rw [card_fst,card_fst,o.balanced a.1 b.1]
@[simp] theorem fst_rel (a b:α×β):o.fst a b ↔ o a.1 b.1 := .rfl
lemma ListBound.fst {o p:Obs α} {d:ℕ} (h:o.ListBound p d):
  (o.fst (β:=β)).ListBound p.fst d:=by
 classical
 intro a
 obtain ⟨s,hsize,hcov⟩:=h a.1
 refine ⟨s.image (fun c => (c,a.2)),Finset.card_image_le.trans hsize, ?_⟩
 intro b hab
 obtain ⟨c,hc,h'⟩:=hcov _ hab
 exact ⟨(c,a.2),Finset.mem_image.mpr ⟨c,hc,rfl⟩,h'⟩
variable {δ:Sort*}
def ofFun (f:α → δ) (num:ℕ) (h : ∀ a,Nat.card {b // f a=f b}=num):Obs α where
 rel a b:=f a=f b
 equivalence:=⟨fun _ => rfl,Eq.symm,Eq.trans⟩
 balanced a b:=(h a).trans (h b).symm
@[simp] theorem ofFun_rel (f:α → δ) (num:ℕ) (h) (a b:α):
  ofFun f num h a b ↔ f a=f b := .rfl
lemma listBound_of_cover {δ:Type*} (d:ℕ) (f:α → δ)
  (hf : ∀ a b,f a=f b → o a b)
  (h : ∀ a, ∃ s:Finset δ,s.card≤d ∧ ∀ b,p a b → f b∈s):
  o.ListBound p d:=by
 classical
 intro a
 have:Nonempty α:=⟨a⟩
 obtain ⟨s,hsize,hcov⟩:=h a
 refine ⟨s.image (Function.invFun f),Finset.card_image_le.trans hsize, ?_⟩
 intro b hab
 exact ⟨_,Finset.mem_image.mpr ⟨_,hcov b hab,rfl⟩,
  hf _ _ (Function.invFun_eq (by exact ⟨b,rfl⟩)).symm⟩
def full:Obs α:=ofFun id 1 (fun a => by simp)
@[simp] theorem full_rel (a b:α):full a b ↔ a=b := .rfl
end Obs
end
namespace Obs
variable {α β:Type} (o:Obs α) {δ:Sort*} {q:ℕ}
def Digits (q k:ℕ):Prop:=
 ∀ a,Nat.card {b // o a b}*q^k=Nat.card α
lemma Digits.comap {o:Obs α} {k:ℕ} (h:o.Digits q k) (e:β ≃ α):(o.comap e).Digits q k:=
 fun a => by
  simp only [comap_rel]
  rw [Nat.card_congr e,
   Nat.card_congr (e.subtypeEquiv (q:=o (e a)) (fun _ => Iff.rfl)),h (e a)]
lemma Digits.fst {o:Obs α} {k:ℕ} (h:o.Digits q k):(o.fst (β:=β)).Digits q k:=
 fun a => by
  simp only [fst_rel]
  rw [Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd,Nat.card_prod,
   mul_right_comm,h a.1,Nat.card_prod]
lemma digits_ofFun (f:α → δ) (num q k:ℕ) (h)
  (hk:num*q^k=Nat.card α):(ofFun f num h).Digits q k:=fun a => by
 simpa only [ofFun_rel,h a] using hk
lemma digits_full {k:ℕ} (h:Nat.card α=q^k):(full (α:=α)).Digits q k:=
 digits_ofFun _ _ _ _ _ (by rw [one_mul,h])
abbrev DigitCode (α ι:Type) (q:ℕ):=α ≃ (ι → Fin q)
def DigitEncoded {ι:Type} (base:DigitCode α ι q) (time:ι → ℕ) (o:Obs α) (S:Finset ι):
  Prop:=
 (∀ i j,time i=time j → i∈S → j∈S) ∧
 ∃ e:DigitCode α ι q,
  (∀ a b,o a b ↔ ∀ i∈S,e a i=e b i) ∧
  ∀ t a b,(∀ i,time i<t → e a i=e b i) ↔
   ∀ i,time i<t → base a i=base b i
end CurveBSD.BSD.Obs
noncomputable section
namespace CurveBSD.BSD.Obs
section
class BitSpace (α:Type):Prop where
 pow2 : ∃ n:ℕ,Nat.card α=2^n
namespace BitSpace
variable {α β:Type} [BitSpace α]
lemma card_pos (α:Type) [BitSpace α]:0<Nat.card α:=by
 obtain ⟨n,hn⟩:=BitSpace.pow2 (α:=α)
 rw [hn]
 exact pow_pos (by decide) _
instance [BitSpace β]:BitSpace (α×β):=by
 obtain ⟨n,hn⟩:=BitSpace.pow2 (α:=α)
 obtain ⟨m,hm⟩:=BitSpace.pow2 (α:=β)
 exact ⟨n+m,by rw [Nat.card_prod,hn,hm,pow_add]⟩
instance:BitSpace Unit:=⟨0,by simp⟩
instance:BitSpace Bool:=⟨1,by simp⟩
end BitSpace
class FinAlphabet (α:Type):Prop where
 pos:0<Nat.card α
namespace FinAlphabet
instance (priority:=low) {α:Type} [BitSpace α]:FinAlphabet α:=⟨BitSpace.card_pos α⟩
lemma card_pos (α:Type) [FinAlphabet α]:0<Nat.card α:=pos
lemma finite {α:Type} [FinAlphabet α]:Finite α:=(Nat.card_pos_iff.mp (card_pos α)).2
lemma nonempty (α:Type) [FinAlphabet α]:Nonempty α:=
 (Nat.card_pos_iff.mp (card_pos α)).1
lemma of (α:Type) [Nonempty α] [Finite α]:FinAlphabet α:=⟨Nat.card_pos⟩
instance {α β:Type} [FinAlphabet α] [FinAlphabet β]:FinAlphabet (α×β):=
 ⟨by rw [Nat.card_prod]; exact mul_pos pos pos⟩
end FinAlphabet
variable {α β:Type} (o:Obs α) (p:Obs β)
lemma card_prod (a:α) (b:β):
  Nat.card {x:α×β // o a x.1∧p b x.2} =
  Nat.card {a' // o a a'}*Nat.card {b' // p b b'}:=by
 rw [← Nat.card_prod]
 exact Nat.card_congr Equiv.subtypeProdEquivProd
def prod:Obs (α×β) where
 rel a b:=o a.1 b.1∧p a.2 b.2
 equivalence:=⟨fun _ => ⟨o.refl _,p.refl _⟩,fun h => ⟨o.symm h.1,p.symm h.2⟩,
  fun h k => ⟨o.trans h.1 k.1,p.trans h.2 k.2⟩⟩
 balanced a b:=by rw [card_prod,card_prod,o.balanced a.1 b.1,p.balanced a.2 b.2]
@[simp] theorem prod_rel (a b:α×β):o.prod p a b ↔ o a.1 b.1∧p a.2 b.2 := .rfl
lemma Digits.prod {o:Obs α} {p:Obs β} {q m n:ℕ} (ho:o.Digits q m)
  (hp:p.Digits q n):(o.prod p).Digits q (m+n):=fun a => by
 simp only [prod_rel,card_prod]
 rw [pow_add,mul_mul_mul_comm,ho,hp,Nat.card_prod]
abbrev Output:=Quotient (⟨o.rel,o.equivalence⟩:Setoid α)
def out:α → o.Output:=Quotient.mk _
@[simp] theorem out_eq (a b:α):o.out a=o.out b ↔ o a b:=Quotient.eq
def entropy:ℝ:=Real.log (Nat.card o.Output)
end
section
variable {α β:Type}
def blank:Obs α where
 rel _ _:=True
 equivalence:=by constructor <;> simp
 balanced _ _:=rfl
@[simp] theorem blank_rel (a b:α):blank a b:=trivial
lemma digits_blank (q:ℕ):(blank (α:=α)).Digits q 0:=fun _ => by simp
lemma prod_blank (o:Obs α):
  o.prod blank=o.fst (β:=β):=by apply Obs.ext; funext x y; apply propext; simp
noncomputable local instance projection2483L41p1:BsdAux.TypeOf (@FinAlphabet.finite) := @FinAlphabet.finite
noncomputable local instance projection2483L41p2:BsdAux.TypeOf (@FinAlphabet.nonempty) := @FinAlphabet.nonempty
lemma FinAlphabet.of_dvd [FinAlphabet α] (h:Nat.card β∣Nat.card α):FinAlphabet β:=
 ⟨Nat.pos_of_dvd_of_pos h pos⟩
variable (o:Obs α)
lemma out_surj:Function.Surjective o.out:=Quotient.mk_surjective
variable [FinAlphabet α]
lemma ListBound.pos {o p:Obs α} {d:ℕ} (h:o.ListBound p d):0<d:=by
 obtain ⟨a⟩:=FinAlphabet.nonempty α
 obtain ⟨s,hs,h⟩:=h a
 obtain ⟨b,hb, -⟩:=h a (p.refl a)
 exact (Finset.card_pos.mpr ⟨_,hb⟩).trans_le hs
private lemma split_out (a:α):
  ∃ e:α ≃ o.Output×{b // o a b}, ∀ x,(e x).1=o.out x:=by
 have h (y:o.Output):Nonempty ({b // o.out b=y} ≃ {b // o a b}):=by
  apply Finite.card_eq.mp
  obtain ⟨c,rfl⟩:=o.out_surj y
  rw [o.balanced a c]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => eq_comm.trans (o.out_eq ..)))
 exact ⟨(Equiv.sigmaFiberEquiv o.out).symm.trans
  ((Equiv.sigmaCongrRight (fun y => (h y).some)).trans (Equiv.sigmaEquivProd ..)),
  fun _ => rfl⟩
lemma card_output (a:α):
  Nat.card α=Nat.card o.Output*Nat.card {b // o a b}:=
 (Nat.card_congr (o.split_out a).choose).trans (Nat.card_prod ..)
lemma finAlphabet_output:FinAlphabet o.Output:=
 FinAlphabet.of_dvd (α:=α) ⟨_,o.card_output (Classical.ofNonempty)⟩
lemma exists_split:
  ∃ (U V:Type) (_:FinAlphabet U) (_:FinAlphabet V) (e:α ≃ U×V),
   o=full.fst.comap e:=by
 obtain ⟨a⟩:=FinAlphabet.nonempty α
 obtain ⟨e,he⟩:=o.split_out a
 refine ⟨_,_,o.finAlphabet_output,FinAlphabet.of_dvd (α:=α)
  ⟨_,(o.card_output a).trans (mul_comm ..)⟩,e, ?_⟩
 apply Obs.ext; funext x y; apply propext
 simp [he]
lemma digits_iff (q k:ℕ):o.Digits q k ↔ Nat.card o.Output=q^k:=by
 constructor
 · obtain ⟨a⟩:=FinAlphabet.nonempty α
   intro h
   have:Nonempty {b // o a b}:=⟨a,o.refl a⟩
   exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (((o.card_output a).trans (mul_comm ..)).symm.trans (h a).symm)
 · intro h a
   rw [← h,mul_comm, ← card_output]
lemma length:o.Digits (Nat.card o.Output) 1:=
 (o.digits_iff _ _).mpr (by simp)
lemma output_pos:0<Nat.card o.Output := @FinAlphabet.card_pos _ o.finAlphabet_output
lemma Digits.entropy {o:Obs α} {q k:ℕ} (h:o.Digits q k):
  o.entropy=k*Real.log q:=by
 simp [Obs.entropy,(o.digits_iff q k).mp h]
@[simp] theorem entropy_blank:(blank (α:=α)).entropy=0:=by
 simp [(digits_blank 2).entropy]
lemma entropy_nonneg:0≤o.entropy:=by
 exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr o.output_pos)
lemma entropy_le:o.entropy≤Real.log (Nat.card α):=by
 apply Real.log_le_log
 · exact_mod_cast @FinAlphabet.card_pos _ o.finAlphabet_output
 · exact_mod_cast Nat.card_le_card_of_surjective _ o.out_surj
lemma entropy_full:(full (α:=α)).entropy=Real.log (Nat.card α):=by
 simpa using (digits_full (pow_one (Nat.card α)).symm).entropy
variable [FinAlphabet β]
@[simp] theorem entropy_comap (e:β ≃ α):(o.comap e).entropy=o.entropy:=by
 exact ((o.length.comap e).entropy).trans o.length.entropy.symm
@[simp] theorem entropy_prod (p:Obs β):
  (o.prod p).entropy=o.entropy+p.entropy:=by
 have h:(o.prod p).Digits (Nat.card o.Output*Nat.card p.Output) 1:=fun a => by
  simp only [prod_rel,card_prod]
  conv_rhs => rw [Nat.card_prod]
  rw [pow_one,mul_mul_mul_comm,mul_comm _ (Nat.card o.Output),
   mul_comm _ (Nat.card p.Output), ← card_output, ← card_output]
 rw [h.entropy,Nat.cast_one,one_mul,Nat.cast_mul,
  Real.log_mul (by exact_mod_cast o.output_pos.ne') (by exact_mod_cast p.output_pos.ne')]
 rfl
@[simp] theorem entropy_fst:(o.fst (β:=β)).entropy=o.entropy:=by
 rw [← prod_blank,entropy_prod,entropy_blank,add_zero]
omit [FinAlphabet α] in
lemma exists_fst (p:Obs (α×β)) (h : ∀ x y,x.1=y.1 → p x y):
  ∃ q:Obs α,p=q.fst:=by
 obtain ⟨b⟩:=FinAlphabet.nonempty β
 let r (x y:α):=p (x,b) (y,b)
 have w (x y:α×β):p x y ↔ r x.1 y.1:=
  ⟨fun e => p.trans (h _ x rfl) (p.trans e (h _ _ rfl)),
   fun e => p.trans (h x (x.1,b) rfl) (p.trans e (h _ _ rfl))⟩
 have card (x:α):
   Nat.card {y // r x y}*Nat.card β=Nat.card {y // p (x,b) y}:=by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
   (Equiv.subtypeEquivRight (fun y => (w (x,b) y).symm)))
 have bal (x y:α):Nat.card {z // r x z}=Nat.card {z // r y z}:=by
  apply Nat.eq_of_mul_eq_mul_right (FinAlphabet.card_pos β)
  rw [card,card,p.balanced (x,b) (y,b)]
 exact ⟨⟨r,⟨fun _ => p.refl _,p.symm,p.trans⟩,bal⟩,by apply Obs.ext; funext x y; apply propext; exact w ..⟩
end
end CurveBSD.BSD.Obs
end
namespace CurveBSD.BSD.Obs
variable {α ι:Type} {q:ℕ}
noncomputable def ofCode (e:DigitCode α ι q) (S:Finset ι):Obs α:=by
 classical
 exact full.fst.comap (e.trans (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin q)))
@[simp] theorem ofCode_rel (e:DigitCode α ι q) (S:Finset ι) (a b:α):
  ofCode e S a b ↔ ∀ i∈S,e a i=e b i:=by
 classical
 simp [ofCode,funext_iff]
lemma digits_ofCode (e:DigitCode α ι q) (S:Finset ι):(ofCode e S).Digits q S.card:=by
 classical
 unfold ofCode
 apply Digits.comap
 apply Digits.fst
 apply digits_full
 rw [Nat.card_fun]
 simp [Nat.card_eq_fintype_card]
variable {base:DigitCode α ι q} {time:ι → ℕ} {o:Obs α} {S:Finset ι}
lemma DigitEncoded.exists_eq_ofCode (h:DigitEncoded base time o S):
  ∃ e:DigitCode α ι q,o=ofCode e S ∧
   ∀ t a b,(∀ i,time i<t → e a i=e b i) ↔
    ∀ i,time i<t → base a i=base b i:=by
 obtain ⟨_,e,h,hpre⟩:=h
 refine ⟨e, ?_,hpre⟩
 apply Obs.ext; funext a b; apply propext
 rw [ofCode_rel,h]
lemma DigitEncoded.digits (h:DigitEncoded base time o S):o.Digits q S.card:=by
 obtain ⟨e,rfl,_⟩:=h.exists_eq_ofCode
 exact digits_ofCode _ _
lemma digitEncoded_full [Fintype ι] (base:DigitCode α ι q) (time:ι → ℕ):
  DigitEncoded base time full Finset.univ:=by
 refine ⟨by simp,base, ?_,by simp⟩
 simp [← funext_iff]
end Obs
section
open NumberField
variable {K:Type} [Field K] [NumberField K] [Places K]
private lemma not_dvd_discr_aux (v:FPlace K) (h : ¬ (v.p:ℤ)∣discr K):
  v.asIdeal.ramificationIdx ℤ=1:=by
 rw [Ideal.ramificationIdx_eq_one_iff]
 refine (not_dvd_discr_iff_forall_mem K (𝓞 K)
  (Nat.prime_iff_prime_int.mp v.p.prop)).mp h _ (by infer_instance) ?_
 rw [Int.cast_natCast]
 exact v.p_mem
lemma FPlace.ramificationIdx_int (v:FPlace K):
  v.asIdeal.ramificationIdx ℤ=v.ramificationIdx ℚ:=by
 rw [Ideal.ramificationIdx_tower (v.below ℚ).asIdeal,not_dvd_discr_aux,one_mul]
 rw [discr_rat]
 exact_mod_cast (v.below ℚ).p.prop.not_dvd_one
lemma FPlace.ramificationIdx_eq_one_of_not_dvd_discr (v:FPlace K)
  (h : ¬ (v.p:ℤ)∣discr K):
  v.ramificationIdx ℚ=1:=
 v.ramificationIdx_int ▸ not_dvd_discr_aux v h
variable (K) in
lemma not_dvd_discr_iff_ramificationIdx (p:Nat.Primes):
  ¬ (p:ℤ)∣discr K ↔ ∀ v:FPlace K,v.p=p → v.ramificationIdx ℚ=1:=by
 constructor
 · rintro h v rfl
   exact v.ramificationIdx_eq_one_of_not_dvd_discr h
 · intro h
   refine (not_dvd_discr_iff_forall_mem K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.prop)).mpr ?_
   intro P hP hp
   rw [Int.cast_natCast] at hp
   have hne:P≠⊥:=by
    rintro rfl
    exact (Nat.cast_ne_zero.mpr p.prop.ne_zero) (show ((p:ℕ):𝓞 K)=0 from hp)
   obtain ⟨v,hv⟩:=(FPlace.equivPrime (K:=K)).surjective ⟨P,hP,hne⟩
   have:v.asIdeal=P:=congrArg _ hv
   subst P
   rw [← Ideal.ramificationIdx_eq_one_iff,FPlace.ramificationIdx_int]
   exact h v (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop p.prop).mp
    ((v.natCast_mem _).mp hp)))
variable [IsGalois ℚ K]
open scoped Pointwise
omit [Places K] in
private lemma le_of_trace (I P:Ideal (𝓞 K)) [P.IsPrime] (m:ℤ)
  (hm:(m:𝓞 K)∈P)
  (ht : ∀ x∈I, ↑(Module.finrank ℚ K)*m∣Algebra.trace ℤ _ x):
  I≤P:=by
 let d:ℤ:=Module.finrank ℚ K
 let J:Ideal (𝓞 K):=
  { carrier:={x | ∀ y,d*m∣Algebra.trace ℤ _ (y*x)}
    , zero_mem':=fun y => by simp
    , add_mem':=fun {x z} hx hz y => by
       rw [mul_add,map_add]
       exact dvd_add (hx _) (hz _)
    , smul_mem':=fun z x hx y => by
       rw [smul_eq_mul, ← mul_assoc]
       exact hx _ }
 have le:J.under ℤ≤P.under ℤ:=by
  intro x hx
  have h:=(show algebraMap ℤ (𝓞 K) x∈J from hx) 1
  rw [one_mul,Algebra.trace_algebraMap,RingOfIntegers.rank,nsmul_eq_mul] at h
  have hd:d≠0:=Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [mul_dvd_mul_iff_left hd] at h
  obtain ⟨z,rfl⟩:=h
  rw [Ideal.mem_under,map_mul,algebraMap_int_eq]
  exact Ideal.mul_mem_right _ _ hm
 obtain ⟨Q,leQ,_,hQ⟩:=
  Ideal.exists_ideal_over_prime_of_isIntegral (P.under ℤ) J le
 have:Q.LiesOver (P.under ℤ):=⟨hQ.symm⟩
 obtain ⟨σ,hσ⟩:=
  Ideal.exists_smul_eq_of_isGaloisGroup (P.under ℤ) P Q Gal(K/ℚ)
 intro x hx
 rw [← Ideal.smul_mem_pointwise_smul_iff (a:=σ),hσ]
 apply leQ
 let e:=MulSemiringAction.toAlgEquiv ℤ (𝓞 K) σ
 intro y
 obtain ⟨z,rfl⟩:=e.surjective y
 change d*m∣Algebra.trace ℤ _ (e z*e x)
 rw [← map_mul,Algebra.trace_eq_of_algEquiv]
 exact ht _ (Ideal.mul_mem_left _ _ hx)
omit [Places K] in
private lemma different_dvd (m:ℤ)
  (hm : ∀ P:Ideal (𝓞 K),P.IsMaximal → differentIdeal ℤ (𝓞 K)≤P →
   (m:𝓞 K)∈P):
  differentIdeal ℤ (𝓞 K)∣Ideal.map (algebraMap ℤ (𝓞 K))
   (Ideal.span {↑(Module.finrank ℚ K)*m}):=by
 let D:=differentIdeal ℤ (𝓞 K)
 let I:=Ideal.map (algebraMap ℤ (𝓞 K))
  (Ideal.span {↑(Module.finrank ℚ K)*m})
 let g:=D⊔I
 have hg:g≠0:=by
  intro h
  exact differentIdeal_ne_bot (le_bot_iff.mp ((show D≤g from le_sup_left).trans h.le))
 have hd:g∣D:=Ideal.dvd_iff_le.mpr le_sup_left
 obtain ⟨Q,hQ⟩:g∣I:=Ideal.dvd_iff_le.mpr le_sup_right
 obtain ⟨R,hR⟩:=hd
 have hsup:R⊔Q=1:=by
  apply mul_left_cancel₀ hg
  rw [Ideal.mul_sup, ← hR, ← hQ,mul_one]
 suffices R=1 by
  change D∣I
  rw [hR,this,mul_one]
  exact ⟨Q,hQ⟩
 by_contra hne
 obtain ⟨P,hP,hp⟩:=Ideal.exists_le_maximal R (by simpa using hne)
 have hPD:D≤P:=hR.trans_le (Ideal.mul_le_right.trans hp)
 have hPQ:Q≤P:=by
  apply le_of_trace Q P m (hm P hP hPD)
  intro x hx
  rw [← Algebra.intTrace_eq_trace, ← Ideal.mem_span_singleton]
  by_contra he
  exact not_dvd_differentIdeal_of_intTrace_not_mem ℤ g Q hQ.symm x hx he ⟨R,hR⟩
 have:(⊤:Ideal (𝓞 K))≤P:=by simpa [hsup] using sup_le hp hPQ
 exact hP.ne_top (top_le_iff.mp this)
variable (K) in
omit [Places K] in
lemma natAbs_discr_dvd_pow (m:ℕ)
  (hm : ∀ p:Nat.Primes,(p:ℤ)∣discr K → (p:ℕ)∣m):
  (discr K).natAbs∣(Module.finrank ℚ K * m)^Module.finrank ℚ K:=by
 have hpm (P:Ideal (𝓞 K)) (hmax:P.IsMaximal) (hp:differentIdeal ℤ (𝓞 K)≤P):
   ((m:ℤ):𝓞 K)∈P:=by
  have hn:(discr K).natAbs≠0:=Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  have h:=hp (Ideal.absNorm_mem _)
  rw [absNorm_differentIdeal K, ← Nat.prod_factorization_pow_eq_self hn,
   Finsupp.prod,Nat.cast_prod,Ideal.IsPrime.prod_mem_iff] at h
  obtain ⟨p,hp,h⟩:=h
  rw [Nat.support_factorization,Nat.mem_primeFactors] at hp
  have hdiv:p∣m:=
   hm ⟨p,hp.1⟩ (by rw [← Int.dvd_natAbs]; exact_mod_cast hp.2.1)
  rw [Nat.cast_pow] at h
  obtain ⟨z,rfl⟩:=hdiv
  rw [Int.cast_natCast,Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (hmax.isPrime.mem_of_pow_mem _ h)
 have h:=map_dvd Ideal.absNorm (different_dvd (m:ℤ) hpm)
 rwa [absNorm_differentIdeal K,Ideal.map_span,Set.image_singleton,
  Ideal.absNorm_span_singleton,Algebra.norm_algebraMap,RingOfIntegers.rank,
  ← Nat.cast_mul, ← Nat.cast_pow,Int.natAbs_natCast] at h
end
end CurveBSD.BSD
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Packet.Sector
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
variable (s:Sector)
lemma measurableSet_region:MeasurableSet s.region:=by
 unfold region
 simp only [Set.ofPred_and,Set.ofPred_forall]
 exact (measurableSet_lt measurable_const (horizontal s.axis).measurable).inter
  (MeasurableSet.biInter s.dirs.finite_toSet.countable
   (fun _ _ => measurableSet_le (by fun_prop) measurable_const))
def weight:Plane → ℝ:=s.region.indicator (horizontal s.axis)
lemma weight_nonneg (q : Plane) : 0 ≤ s.weight q :=
 by
  by_cases h:q∈s.region
  · rw [weight,Set.indicator_of_mem h]
    exact h.1.le
  · rw [weight,Set.indicator_of_notMem h]
lemma integrable_weight:Integrable s.weight (stdGaussian Plane):=
 (IsGaussian.integrable_dual _ _).indicator s.measurableSet_region
lemma share_eq:s.share =
  Real.sqrt (2*Real.pi) * ∫ q,s.weight q ∂stdGaussian Plane:=by
 rw [share,weight,integral_indicator s.measurableSet_region]
lemma share_nonneg : 0 ≤ s.share := by
 rw [s.share_eq]
 exact mul_nonneg (by positivity) (integral_nonneg s.weight_nonneg)
lemma share_mono {s t:Sector} (h : ∀ q∈s.region,q∈t.region ∧
  horizontal s.axis q≤horizontal t.axis q):s.share≤t.share:=by
 rw [s.share_eq,t.share_eq]
 refine mul_le_mul_of_nonneg_left
  (integral_mono s.integrable_weight t.integrable_weight (fun q => ?_)) (by positivity)
 rw [weight]
 by_cases hq:q∈s.region
 · rw [weight,Set.indicator_of_mem hq,Set.indicator_of_mem (h q hq).1]
   exact (h q hq).2
 · rw [Set.indicator_of_notMem hq]
   exact t.weight_nonneg q
lemma share_pos_region (h:0<s.share):s.region.Nonempty:=by
 by_contra! rem
 rw [share,rem] at h
 simp at h
lemma gaussian_ae_ne_zero {d:Base} (hd:d≠0):
  ∀ᵐ q ∂stdGaussian Plane,⟪Base.plane d,q⟫≠0:=by
 let f:StrongDual ℝ Plane:=innerSL ℝ (Base.plane d)
 have hf:0 < ‖f‖ := by simpa [f] using hd
 have:NeZero (‖f‖ ^ 2).toNNReal:=⟨by positivity⟩
 rw [ae_iff]
 simp only [ne_eq,not_not]
 change stdGaussian Plane (f ⁻¹' {0})=0
 rw [← Measure.map_apply f.measurable (measurableSet_singleton _),
  IsGaussian.map_eq_gaussianReal,variance_dual_stdGaussian]
 exact (nullSingletonClass_gaussianReal this.out).measure_singleton _
open scoped Classical in
def cut (d:Base):Sector:=⟨s.axis,insert d s.dirs⟩
@[simp] lemma axis_cut (d:Base):(s.cut d).axis=s.axis:=rfl
@[simp] lemma mem_dirs_cut (d c:Base):c∈(s.cut d).dirs ↔ c=d∨c∈s.dirs:=by
 simp [cut]
lemma mem_cut {d:Base} {q:Plane}:
  q∈(s.cut d).region ↔ q∈s.region∧⟪Base.plane d,q⟫≤0:=by
 simp [region]
 tauto
lemma share_cut_add {d:Base} (hd:d≠0):
  (s.cut d).share+(s.cut (-d)).share=s.share:=by
 simp only [share_eq,← mul_add]
 congr 1
 rw [← integral_add (integrable_weight _) (integrable_weight _)]
 refine integral_congr_ae ?_
 filter_upwards [gaussian_ae_ne_zero hd] with q hq
 classical
 rcases hq.lt_or_gt with h|h <;>
  simp only [weight,Set.indicator,mem_cut,axis_cut,map_neg,
   inner_neg_left,neg_nonpos,h.le,h.not_ge] <;> simp
lemma mem_full {e:Axis} {q:Plane}:
  q∈(full e).region ↔ 0<horizontal e q:=by simp [region]
lemma mem_slab {e z:Axis} {l r:ℝ} {q:Plane}:
  q∈(slab e z l r).region ↔
   0<horizontal e q∧horizontal z q/horizontal e q∈Set.Icc l r:=by
 simp only [region,Set.mem_ofPred_eq,axis_slab,mem_dirs_slab]
 apply and_congr_right
 intro h
 rw [Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
 simp only [forall_eq_or_imp,forall_eq,map_sub,map_smul,inner_sub_left,
  real_inner_smul_left,sub_nonpos,horizontal_apply]
open Set Topology
private def error (q:Plane) := ∑ d∈s.dirs,⟪Base.plane d,q⟫⁺
private def approx (n:ℕ) (q:Plane):=(horizontal s.axis q-n*error s q)⁺
private lemma err_nonneg (q : Plane) : 0 ≤ s.error q :=
 Finset.sum_nonneg fun _ _ => posPart_nonneg _
private lemma approx_cont (n:ℕ):Continuous (s.approx n):=by
 unfold approx error
 fun_prop
private lemma approx_hom (n:ℕ) (c:ℝ) (q:Plane) (hc:0≤c):
  s.approx n (c•q)=c*s.approx n q:=by
 have hp (x):(c*x)⁺ = c*x⁺ := by simp [posPart,mul_max_of_nonneg _ _ hc]
 simp only [approx,error,map_smul,real_inner_smul_right,hp, ← Finset.mul_sum,
  smul_eq_mul,mul_left_comm (n:ℝ) c, ← mul_sub]
private lemma approx_tendsto (q:Plane):
  Tendsto (fun n => s.approx n q) atTop (𝓝 (s.weight q)):=by
 rcases (s.err_nonneg q).eq_or_lt with h | h
 · have h':q∈s.region ↔ 0<horizontal s.axis q:=by
    have:=(Finset.sum_eq_zero_iff_of_nonneg
     (fun _ _ => posPart_nonneg _)).mp h.symm
    simpa only [region,Set.mem_ofPred,and_iff_left_iff_imp]
     using (fun (_:0<horizontal s.axis q) d hd => posPart_eq_zero.mp (this d hd))
   refine tendsto_const_nhds.congr (fun n => ?_)
   simp only [weight,approx,← h,mul_zero,sub_zero]
   rcases lt_or_ge 0 (horizontal s.axis q) with hq | hq
   · rw [indicator_of_mem (h'.mpr hq),posPart_eq_self.mpr hq.le]
   · rw [indicator_of_notMem (mt h'.mp hq.not_gt),posPart_eq_zero.mpr hq]
 · have h':q∉s.region:=fun hm => h.ne' (Finset.sum_eq_zero
    (fun d hd => posPart_eq_zero.mpr (hm.2 d hd)))
   rw [weight,indicator_of_notMem h']
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const' h).eventually
    (eventually_ge_atTop (horizontal s.axis q))] with n hn
   exact (posPart_eq_zero.mpr (sub_nonpos.mpr hn)).symm
private lemma approx_integral (μ:Measure Plane) (hi:Integrable (horizontal s.axis) μ):
  Tendsto (fun n => ∫ q,s.approx n q ∂μ) atTop (𝓝 (∫ q,s.weight q ∂μ)):=by
 apply tendsto_integral_of_dominated_convergence _
  (fun n => (s.approx_cont n).aestronglyMeasurable) hi.pos_part _
  (Eventually.of_forall s.approx_tendsto)
 intro n
 refine Eventually.of_forall (fun q => ?_)
 rw [approx,Real.norm_of_nonneg (posPart_nonneg _)]
 exact max_le_max (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (s.err_nonneg q))) le_rfl
lemma mp (e:Axis):MeasurePreserving (horizontal e) Lam Lam:=by
 have h : ‖Base.plane e.val‖ = 1:=(Base.plane.norm_map _).trans e.prop
 rw [show horizontal e=adj (rayIso h) by ext; rw [adj_rayIso,horizontal_apply]]
 exact mp_Lam _
lemma shell_share (I:Band):
  ∫ q in {q | |horizontal s.axis q| ∈ Ioc I.a I.b},s.weight q ∂Lam =
   I.len*s.share:=by
 let v:Plane:=Base.plane s.axis.val
 have hv : ‖v‖ = 1:=(Base.plane.norm_map _).trans s.axis.prop
 rw [share_eq, ← mul_assoc]
 refine tendsto_nhds_unique (s.approx_integral _ ?_)
  (((s.approx_integral _ (IsGaussian.integrable_dual _ _)).const_mul _).congr ?_)
 · refine ((shell_integrable (b:=I.b) I.pos v).mono_set
    (fun q h => Ioc_subset_Icc_self h)).mono'
    (horizontal s.axis).continuous.aestronglyMeasurable (Eventually.of_forall (fun q => ?_))
   exact (norm_inner_le_norm v q).trans_eq (by rw [hv,one_mul])
 · intro n
   exact (shell_integral I.pos I.lt.le (e:=v) (by intro h; simp [h] at hv)
    (s.approx_cont n) (s.approx_hom n)).symm
local instance:NullSingletonClass (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
lemma share_formula (I:Band):
  ∫ q in s.region∩(horizontal s.axis ⁻¹' I.range),horizontal s.axis q ∂Lam =
   I.len*s.share:=by
 rw [← shell_share]
 rw [weight,setIntegral_indicator s.measurableSet_region]
 have he : ∀ᵐ q ∂Lam,horizontal s.axis q∈I.range ↔ horizontal s.axis q∈Ioc I.a I.b:=
  (mp s.axis).quasiMeasurePreserving.ae
   (show ∀ᵐ x:ℝ ∂Lam,x∈I.range ↔ x∈Ioc I.a I.b from
    (show I.range =ᵐ[Lam] (Ioc I.a I.b) from Ioo_ae_eq_Ioc))
 refine setIntegral_congr_set ?_
 filter_upwards [he] with q hq
 change (q∈s.region∧horizontal s.axis q∈I.range) ↔
  (|horizontal s.axis q| ∈ Ioc I.a I.b∧q∈s.region)
 rw [and_comm (b:=q∈s.region),hq]
 exact and_congr_right fun h => by rw [abs_of_pos h.1]
lemma integral_lam_len (I:Band):(∫ x in I.range,x ∂Lam)=I.len:=
 (setIntegral_congr_set Ioo_ae_eq_Ioc).trans I.lam_len
@[simp] lemma share_full (e:Axis):(full e).share=1:=by
 let I:Band:=default
 have M:=((mp e).restrict_preimage (show MeasurableSet I.range from measurableSet_Ioo)).map_eq
 apply mul_left_cancel₀ I.len_pos.ne'
 rw [mul_one,← share_formula,axis_full,inter_eq_self_of_subset_right _,
  ← integral_lam_len,← M,
  integral_map (horizontal e).measurable.aemeasurable measurable_id'.aestronglyMeasurable]
 intro q hq
 exact mem_full.mpr (I.pos.trans hq.1)
end CurveBSD.BSD.H.Packet.Sector
end
namespace CurveBSD.BSD.H.Packet
section
def Stamp.Sub (s t:Stamp):Prop:=
 s.band.sub t.band∧s.m≤t.m
namespace Request
def Regular (r:Request):Prop:=
 0<r.side ∧ ∃ p:ℕ,p.Prime ∧
  p^r.stamp.m∣r.side∧r.stamp.band.b≤p*r.stamp.band.a
def cut (r:Request) (v:Base):Request:={ r with sector:=r.sector.cut v }
def resize (r:Request) (N:ℕ):Request:={ r with side:=N }
end Request
structure Surface where
 d:ℝ
 feasible:Request → Quote → Prop
 one_le_d:1≤d
 zero (r:Request) (h:0<r.side):feasible r ⟨0,0⟩
 E_nonneg {r q} (h:feasible r q):0≤q.E
 E_le {r q} (h:feasible r q) (hn:0<r.side):
  q.E≤r.sector.share*(d*r.width)
 X_nonneg {r q} (h:feasible r q):0≤r.X d q
 D_nonneg {r q} (h:feasible r q) (hr:r.Regular):0≤r.D d q
 restamp {r q} (h:feasible r q) {s:Stamp} (hs:s.Sub r.stamp):
  feasible {r with stamp:=s} q
 enlarge {r q} (h:feasible r q) {N} (hN:r.side≤N):feasible (r.resize N) q
 restrict_wide {r q} (h:feasible r q) {s:Sector} (he:s.axis=r.sector.axis)
  (hdirs : ∀ v∈s.dirs,v≠0 → v∈r.sector.dirs):
  feasible {r with sector:=s} q
 cut {r q} (h:feasible r q) (v) {ε:ℝ} (hε:0<ε):
  ∃ q₁ q₂,feasible (r.cut v) q₁∧feasible (r.cut (-v)) q₂ ∧
   q₁.E+q₂.E=q.E∧q₁.h+q₂.h≤q.h+ε
 merge_cut {r v q₁ q₂} (hv:v≠0)
  (h₁:feasible (Request.cut r v) q₁) (h₂:feasible (r.cut (-v)) q₂)
  {ε:ℝ} (hε:0<ε):
  ∃ q,feasible (r.resize (2*r.side)) q ∧
   q.E=q₁.E+q₂.E∧q.h≤q₁.h+q₂.h+ε
 descend {r q} (h:feasible r q) {b n:ℕ} (hb:2≤b)
  (hr:0<r.side) (hn:r.side≤(b-1)*n)
  {ε:ℝ} (hε:0<ε):
  ∃ p,feasible (r.resize n) p ∧
   (r.resize n).X d p≤r.X d q+ε ∧
   q.E≤p.E+r.sector.share*(d*Real.log b)+ε
 merge_band {S n m I J p q}
  (hp:feasible ⟨S,⟨I,m⟩,n⟩ p) (hq:feasible ⟨S,⟨J,m⟩,n⟩ q)
  {V U:Band} (hI:V.sub I) (hJ:V.sub J) (ha:I.a≤U.a) (hb:U.b≤J.b)
  {ε:ℝ} (hε:0<ε):
  ∃ p' q',feasible ⟨S,⟨V,m⟩,2*n⟩ p'∧feasible ⟨S,⟨U,m⟩,n⟩ q' ∧
   p'.E+q'.E=p.E+q.E∧p'.h+q'.h≤p.h+q.h+ε
 turn {S n m I q} (hq:feasible ⟨S,⟨I,m⟩,n⟩ q)
  {T:Sector} (ht:T.dirs⊆S.dirs) {l u:ℝ} (hl:0<l) (hu:l≤u)
  (h₁:l•T.axis.val-S.axis.val∈S.dirs)
  (h₂:S.axis.val-u•T.axis.val∈S.dirs)
  {J:Band} (ha:I.a≤l*J.a) (hb:u*J.b≤I.b):
  ∃ p,feasible ⟨T,⟨J,m⟩,n⟩ p∧q.E≤u*p.E∧p.h≤q.h
end
section
def Φ (a P:ℝ) (q:Quote):=a*q.h-P*q.E
structure Spool (C:ℕ) (R:ℝ) (p s:ℕ) where
 e:Axis
 m:ℕ
 v:ℕ
 b:ℕ
 I:Band
 J:Band
 N:ℝ
 prime:p=2∨p=3
 power : ∃ k:ℕ,m=p^k
 base:10000*Real.exp R≤N
 cost:C≤N
 ternary:p=3 → v*Real.log p+R≤N
 width:(4:ℝ)*N^C≤p^b
 left:m*I.a<(1-1/N)*J.a
 right : (1+1/N) * J.b < m * I.b
variable {C:ℕ} {R:ℝ} {p s:ℕ}
namespace Spool
variable (w:Spool C R p s)
def side:=p^(w.m*(w.v+w.b))
def slot:Request:=⟨.full w.e,⟨w.I,s⟩,p^w.v⟩
def target:Request:=⟨.full w.e,⟨w.J,w.m*s⟩,w.side⟩
include w in
lemma prime_pos:0<p:=by have:=w.prime; omega
lemma m_pos:0<w.m:=by
 obtain ⟨k,e⟩:=w.power
 exact e.symm ▸ pow_pos w.prime_pos _
lemma side_pos:0<w.side:=pow_pos w.prime_pos _
end Spool
structure Mild (I:Band):Prop where
 lower:0.3≤I.a
 upper:I.b≤3
 ratio:I.b≤1.95*I.a
def stretch (a:ℝ) (I:Band):Band:=
 if h:0<a then
  ⟨a*I.a,a*I.b,mul_pos h I.pos,mul_lt_mul_of_pos_left I.lt h⟩
 else I
structure Spin (C:ℕ) (R:ℝ) extends Spool C R 2 1 where
 a:ℝ
 pos:0<a
 mild : ∃ K:Band,Mild K∧J=stretch (m*a) K
 r:ℕ
 rp:0<r
 fine:C≤(2:ℝ)^r
 precision:(2:ℝ)^r≤N
 P:ℝ
 P':ℝ
 prices:0≤P∧P≤P'
 n:ℕ
 limit : n ≤ m * b + r
 earn:0<n → C*r≤v∧C*r≤P
namespace Spin
variable (w:Spin C R)
def Q:ℕ:=2^w.r
lemma qval:(w.Q:ℝ)=2^w.r:=by simp [Q]
lemma qpos:0<w.Q:=pow_pos (by decide) _
def enlarged:=w.target.resize ((w.Q+10)*w.side)
def loss (d:ℝ):=C*(w.m+d*w.n)*(1+w.P')/w.Q
def saving (d:ℝ):=d*w.n*(w.P'-w.P)*Real.log 2
end Spin
structure Rig (S:Surface) (C:ℕ) (R:ℝ):Prop where
 big:10000≤C
 grain:1≤R
 unit (e:Axis) (I:Band) (hn:I.b≤2*I.a) (n:ℕ) (npos:0<n):
  let r:Request:=⟨.full e,⟨I,1⟩,n⟩
  ∃ q,S.feasible r q∧r.D S.d q≤0∧I.a*r.X S.d q≤4*R
 raise {p s:ℕ} (w:Spool C R p s) {q} (hq:S.feasible w.slot q):
  ∃ t,S.feasible w.target t∧t.h≤w.m*q.h∧w.m*q.E-w.m/w.N≤t.E
 round (w:Spin C R) {q t} (hq:S.feasible w.slot q) (ht:S.feasible w.target t):
  ∃ y z,S.feasible w.enlarged y∧S.feasible w.slot z ∧
   Φ w.a w.P' y+w.m*Φ w.a w.P z ≤
    Φ w.a w.P t+w.m*Φ w.a w.P' q+w.loss S.d-w.saving S.d
section
variable {a:ℝ} {I J:Band}
lemma stretch_a (ha:0<a) (I:Band):(stretch a I).a=a*I.a:=by simp [stretch,ha]
lemma stretch_b (ha:0<a) (I:Band):(stretch a I).b=a*I.b:=by simp [stretch,ha]
lemma stretch_ratio (ha:0<a) (I:Band):
  (stretch a I).b/(stretch a I).a=I.b/I.a:=by
 rw [stretch_a ha,stretch_b ha,mul_div_mul_left _ _ ha.ne']
lemma stretch_len (ha:0<a) (I:Band):
  (stretch a I).len=I.len:=by rw [Band.len,Band.len,stretch_ratio ha]
lemma stretch_mass (ha:0<a) (I:Band):
  (stretch a I).mass=I.mass/a:=by
 rw [Band.mass,Band.mass,stretch_a ha,stretch_b ha]
 ring
lemma stretch_sub (ha:0<a):(stretch a I).sub (stretch a J) ↔ I.sub J:=by
 simp [Band.sub,stretch_a ha,stretch_b ha,mul_le_mul_iff_right₀ ha]
namespace Mild
variable (h:Mild I)
include h
lemma two:I.b≤2*I.a:=by linarith [h.ratio,I.pos]
lemma stretch_two (ha:0<a):(stretch a I).b≤2*(stretch a I).a:=by
 rw [stretch_a ha,stretch_b ha,mul_left_comm]
 exact mul_le_mul_of_nonneg_left h.two ha.le
lemma mass_le:I.mass≤4:=calc
 _≤1/I.a:=sub_le_self _ (one_div_nonneg.mpr I.pos_b.le)
 _≤4:=(div_le_iff₀ I.pos).mpr (by linarith [h.lower])
lemma len_le:I.len≤1:=by
 have ratio:=(div_le_iff₀ I.pos).mpr h.two
 apply (Real.log_le_sub_one_of_pos (div_pos I.pos_b I.pos)).trans
 linarith
omit h in
private lemma tip {x y δ:ℝ} (hx:0.3≤x) (hy:0.3≤y)
  (hδ:0≤δ) (hd:y≤x+δ):
  1/x-1/y≤12*δ∧Real.log y-Real.log x≤4*δ:=by
 have xp:0<x:=by linarith
 have yp:0<y:=by linarith
 constructor
 · rw [div_sub_div _ _ xp.ne' yp.ne',div_le_iff₀ (by positivity)]
   linarith [show 12*δ*(0.3*0.3)≤12*δ*(x*y) from by gcongr]
 · rw [← Real.log_div yp.ne' xp.ne']
   apply (Real.log_le_sub_one_of_pos (by positivity)).trans
   rw [sub_le_iff_le_add,div_le_iff₀ xp]
   nlinarith
lemma widen (g:Mild J) {δ:ℝ} (hδ:0≤δ)
  (l:I.a≤J.a+δ) (r:J.b≤I.b+δ):
  J.mass≤I.mass+24*δ∧J.len≤I.len+8*δ:=by
 obtain ⟨e,f⟩:=tip g.lower h.lower hδ l
 obtain ⟨u,v⟩:=tip (h.lower.trans I.lt.le) (g.lower.trans J.lt.le) hδ r
 rw [Band.mass,Band.mass,Band.len,Band.len,Real.log_div J.pos_b.ne' J.pos.ne',
  Real.log_div I.pos_b.ne' I.pos.ne']
 constructor <;> linarith
end Mild
end
end
end H.Packet
namespace P1
open Common
open scoped ComplexConjugate
variable {G:Type} [Group G]
def demod (r:Irr G) (v t:ℝ) (g:G):ℂ:=
 Complex.exp (-Complex.I*v*t)*r.char g
variable [Finite G] (r:Irr G) (v t:ℝ) (g:G)
lemma norm_demod : ‖demod r v t g‖ ≤ r.d:=by
 simpa [demod,Complex.norm_exp] using r.norm_char_le g
lemma demod_one:demod 1 0 t g=1:=by simp [demod]
lemma demod_star:demod (star r) (-v) t g=conj (demod r v t g):=by
 simp [demod, ← Complex.exp_conj]
end CurveBSD.BSD.P1
end
