import Conjectures.Goldbach.Bsd386Dispersion.Volume010
import Conjectures.Goldbach.Bsd386Dispersion.Volume017
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open MeasureTheory
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace Ray
variable (m:Ray K) (D:Standard.Differentials K)
def twist : ∀ v:Place K,v.Completionˣ
 | .finite v => D.d v*DVR.π v^m.exponent v
 | .infinite _ => 1
lemma twist_tail : ∀ᶠ v in cofinite,m.twist D v∈U v:=by
 apply Place.eventually_cofinite_iff.mpr
 filter_upwards [D.tail,m.unr_tail] with v d u
 rw [twist,(m.exp_zero v).mpr u,pow_zero,mul_one]
 exact (U_finite _ _).mpr d
def b:Ide K:=⟨m.twist D,m.twist_tail D⟩
lemma size_b:logSize (q (m.b D)) = -m.logConductor:=by
 let d (v):=modAt (.finite v) (D.d v)
 let p (v):=((v.q:ℝ)⁻¹)^m.exponent v
 have fs:Function.HasFiniteMulSupport d:=by
  change ∀ᶠ v in cofinite,d v=1
  filter_upwards [D.tail] with v hv
  change ‖(D.d v:v.Completion)‖ ^ _=1
  rw [hv,one_pow]
 have gs:Function.HasFiniteMulSupport p:=by
  change ∀ᶠ v in cofinite,p v=1
  filter_upwards [m.unr_tail] with v hv
  unfold p; rw [(m.exp_zero _).mpr hv,pow_zero]
 have pd : ∏ᶠ v,d v = |(NumberField.discr K:ℝ)|⁻¹:=D.prod
 have e (v):modAt (.finite v) ((m.b D) _)=d v*p v:=by
  change modAt (.finite v) (D.d v*DVR.π v^m.exponent v)=_
  rw [map_mul,map_pow,DVR.mod v (DVR.π v),DVR.ord_pi,zpow_neg,zpow_one]
 have pp (v):0<p v:=pow_pos (inv_pos.mpr (by exact_mod_cast v.q_pos)) _
 rw [logSize,modulus_q,Place.finprod_split _ (modAt_finite _),
  finprod_eq_one_of_forall_eq_one (f:=fun v => modAt (.infinite v) (m.b D _))
   (fun v => map_one (modAt (.infinite v))),mul_one,
  finprod_congr e,finprod_mul_distrib fs gs,
  Real.log_mul (finprod_ne_zero (fun _ => (modAt_pos _ _).ne')) (finprod_ne_zero fun v => (pp v).ne'),
  pd,Real.log_inv,Real.log_finprod pp,logConductor]
 simp only [p,Real.log_pow,Real.log_inv,mul_neg,finsum_neg_distrib,neg_add]
def weight (v:Place K) (s:ℂ) (x:v.Completionˣ):ℂ:=
 Complex.exp (s*Real.log (modAt v x))*m.atV v x
def melland (v:Place K) (f:v.Completion → ℂ) (s:ℂ) (x:v.Completionˣ):ℂ:=
 m.weight v s x*f x
lemma weight_tail : ∀ᶠ v in cofinite, ∀ (s) (x),x∈U v → m.weight v s x=1:=by
 filter_upwards [modAt_tail,m.tail] with v h g s x hx
 simp [weight,h x hx,g x hx]
lemma weight_prod (s) (x:Ide K):
  ∏ᶠ v,m.weight v s (x v)=Complex.exp (s*logSize (q x))*m.χ (q x):=by
 have fs:{v | modAt v (x v)≠1}.Finite:=modAt_finite x
 let S:=fs.toFinset
 have gs:Function.mulSupport (fun v => Complex.exp (s*Real.log (modAt v (x v))))⊆S:=
  fun v h => fs.mem_toFinset.mpr (fun e => h (by simp [e]))
 rw [logSize,modulus_q,finprod_eq_prod_of_mulSupport_subset (s:=S) (fun v => modAt v (x v)) (by
  exact fun _ h => fs.mem_toFinset.mpr h)]
 unfold weight
 rw [finprod_mul_distrib (S.finite_toSet.subset gs) (m.tail_one x),m.product,
  finprod_eq_prod_of_mulSupport_subset _ gs,Real.log_prod (fun _ _ => (modAt_pos _ _).ne'),
  Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
def regular:Place K → Prop
 | .finite v => m.Unr v
 | _ => False
lemma regular_tail : ∀ᶠ v in cofinite,m.regular v:=Place.eventually_cofinite_iff.mpr m.unr_tail
structure Wave (v:Place K) [MeasurableSpace v.Completion]
  [MeasurableSpace v.Completionˣ] where
 f:v.Completion → ℂ
 μ:Measure v.Completion
 ν:Measure v.Completionˣ
 scalar:ℂ
 g:v.Completion → ℂ
 haar:TranslationHaar (· + ·) μ
 haar':TranslationHaar (· * ·) ν
 cont:Continuous f
 int_g:Integrable g μ
 dom : ∀ x y:v.Completion, ‖x-y‖ ≤ 1 → ‖f x‖ ≤ ‖g y‖
 zero:m.χ=1 → f 0=1
 pos:f 0≠0 → f 0=1 ∧ ∀ x, ∃ r:ℝ,0≤r∧f x=(r:ℂ)
 fourier (y):
  ∫ x,f x*Standard.ψ v (x*y) ∂μ=scalar*conj (f ((m.twist D v:v.Completion)*y))
 mellin : ∀ s:ℂ,1<s.re → Integrable (m.melland v f s) ν ∧
  ∫ x,m.melland v f s x ∂ν=m.factor v s
 μ_reg:m.regular v → μ (O v)=1
 ν_reg:m.regular v → ν (U v)=1
 scalar_reg:m.regular v → scalar=1
 f_reg:m.regular v → f=(O v:Set v.Completion).indicator (fun _ => 1)
 g_reg:m.regular v → g=f
 abs_reg:m.regular v → ∀ s:ℂ,1<s.re →
  ∫ x, ‖m.melland v f s x‖ ∂ν = ‖(1:Ray K).factor v s.re‖
namespace Wave
noncomputable instance projection625L134p1:BsdAux.TypeOf (@haar) := @haar
noncomputable instance projection625L134p2:BsdAux.TypeOf (@haar') := @haar'
variable {m D} {v:Place K}
  [MeasurableSpace v.Completion] [MeasurableSpace v.Completionˣ]
  (W:m.Wave D v)
instance:W.μ.IsAddHaarMeasure where
 __:=W.haar.finite
 __:=W.haar.positive
 map_add_left_eq_self:=W.haar.map_eq
instance:W.ν.IsHaarMeasure where
 __:=W.haar'.finite
 __:=W.haar'.positive
 map_mul_left_eq_self:=W.haar'.map_eq
lemma on_O (h:m.regular v) (x) (hx:x∈O v):W.f x=1:=by
 rw [W.f_reg h,Set.indicator_of_mem hx]
def four (a:v.Completionˣ) (y x:v.Completion):ℂ:=
 W.f (a*x)*Standard.ψ v (x*y)
lemma norm_four (a:v.Completionˣ) (y x):
  ‖W.four a y x‖ = ‖W.f (a*x)‖ := by
 rw [four,norm_mul,show ‖Standard.ψ v _‖ = 1 from Standard.phases.norm v _,mul_one]
variable [BorelSpace v.Completion]
lemma int_four (a) (y):Integrable (W.four a y) W.μ:=
 (int_scale v _ W.int_g a).mono
  ((W.cont.comp (continuous_const.mul continuous_id')).mul
   ((Standard.phases.cont _).comp (continuous_id'.mul continuous_const))).aestronglyMeasurable
  (.of_forall fun x => by rw [W.norm_four]; exact W.dom _ _ (by simp))
lemma four_scale (a:v.Completionˣ) (y):
  ∫ x,W.four a y x ∂W.μ =
   (modAt v a:ℂ)⁻¹*(W.scalar*conj (W.f (((m.twist D v/a:_ˣ):v.Completion)*y))):=by
 rw [Units.val_div_eq_div_val,div_mul_eq_mul_div,mul_div_assoc, ← W.fourier]
 rw [← integral_scale v W.μ a (fun z => W.f z*Standard.ψ v (z*_))]
 refine integral_congr_ae (.of_forall fun x => ?_)
 dsimp only
 rw [mul_assoc, ← mul_div_assoc,mul_div_cancel₀ _ a.ne_zero]
 rfl
omit [BorelSpace v.Completion] in
lemma regular_g (h:m.regular v) {a:v.Completionˣ} (ha:a∈U v):
  (fun x:v.Completion => W.g (a*x))=(O v:Set v.Completion).indicator (fun _ => 1):=by
 rw [W.g_reg h,W.f_reg h]
 funext x
 by_cases k:x∈O v
 · rw [Set.indicator_of_mem k,Set.indicator_of_mem ((O v).mul_mem ha.1 k)]
 · have l : ↑a*x∉O v:=fun e => k (by simpa using (O v).mul_mem ha.2 e)
   rw [Set.indicator_of_notMem k,Set.indicator_of_notMem l]
lemma regular_g_int (h:m.regular v) {a:v.Completionˣ} (ha:a∈U v):
  ∫ x:v.Completion,W.g (a*x) ∂W.μ=1:=by
 rw [W.regular_g h ha,integral_indicator (O_open v).measurableSet,setIntegral_const]
 simp [measureReal_def,W.μ_reg h]
lemma regular_g_abs (h:m.regular v) {a:v.Completionˣ} (ha:a∈U v):
  ∫ x:v.Completion, ‖W.g (a*x)‖ ∂W.μ=1:=by
 change ∫ x, ‖(fun x:v.Completion => W.g (a*x)) x‖ ∂W.μ=_
 rw [W.regular_g h ha]
 simp only [norm_indicator_eq_indicator_norm,norm_one]
 rw [integral_indicator (O_open v).measurableSet,setIntegral_const]
 simp [measureReal_def,W.μ_reg h]
end Wave
end Ray
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT.Ray.ArchTest
open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
variable {K:Type} [Field K] [NumberField K] [Places K]
section Gaussian
variable (v:IPlace K)
private def d:ℝ:=Real.pi*v.localDegree
private lemma d_one:1≤d v:=one_le_mul_of_one_le_of_one_le
 (by linarith [Real.pi_gt_three]) (by exact_mod_cast v.localDegree_pos)
private def cross (x y:(v.Completion)):ℝ:=2*d v*((v.complexCompletion) (x*y)).re
private def G (n:ℕ) (y:(v.Completion)) (z:ℂ) (x:(v.Completion)):ℂ:=
 (v.complexCompletion) x^n*Complex.exp (-d v*(‖x‖:ℂ)^2+z*cross v x y)
private def f (n:ℕ) (x:(v.Completion)):ℂ:=
 (v.complexCompletion) x^n*Complex.exp (-d v*(‖x‖:ℂ)^2)
private lemma trace (x:(v.Completion)):Algebra.trace ℝ _ x=v.localDegree*((v.complexCompletion) x).re:=by
 by_cases h:v.IsReal
 · obtain ⟨a,rfl⟩:=(v.isReal_iff_bijective.mp h).2 x
   rw [Algebra.trace_algebraMap,nsmul_eq_mul,AlgHom.commutes]
   rfl
 · rw [← Algebra.trace_eq_of_algEquiv (v.equivComplex h),Algebra.trace_complex_apply,
    v.localDegree_eq_two_iff.mpr h,Nat.cast_ofNat,v.equivComplex_apply]
private lemma wave_eq (n) (y x):
  f v n x*Standard.ψ (Place.infinite v) (x*y)=G v n y Complex.I x:=by
 rw [Standard.arch,trace,f,G,wave,cross,d,mul_assoc, ← Complex.exp_add]
 push_cast
 ring_nf
private lemma bar (y:(v.Completion)) : ∃ y',(v.complexCompletion) y'=conj ((v.complexCompletion) y):=by
 by_cases h:v.IsReal
 · refine ⟨y,?_⟩
   rw [← v.ofReal_equivReal h,Complex.conj_ofReal]
 · exact (v.equivComplex h).surjective _
private lemma shifted (y y':(v.Completion)) (e:(v.complexCompletion) y'=conj ((v.complexCompletion) y)) (z:ℝ) (x:(v.Completion)):
  -d v * ‖x‖^2+z*cross v x y =
   -d v * ‖x-z•y'‖^2+d v*z^2 * ‖y‖^2:=by
 simp only [cross, ← v.norm_complexCompletion,map_sub,Algebra.smul_def,AlgHom.commutes,map_mul,e,
  ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
 simp
 ring
private lemma G_cont (n) (y) (z):Continuous (G v n y z):=by
 have:=v.isometry_complexCompletion.continuous
 unfold G cross; fun_prop
private lemma bound (n:ℕ) (y) (A:ℝ) : ∃ C:ℝ, ∀ z:ℂ, |z.re| ≤ A → ∀ x,
  ‖G v n y z x‖ * Real.exp |cross v x y| ≤ C*Real.exp (-‖x‖):=by
 let B:=2*d v * ‖y‖
 let H:=n+(A+1)*B+1
 refine ⟨Real.exp ((H/2)^2),fun z hz x => ?_⟩
 have d1:0≤2*d v:=by linarith [d_one v]
 have k : |cross v x y| ≤ B * ‖x‖ := by
  unfold cross B
  rw [abs_mul,abs_of_nonneg d1,mul_assoc _ ‖y‖, mul_comm ‖y‖, ← norm_mul,
   ← v.norm_complexCompletion]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) d1
 have l:z.re*cross v x y≤A*(B * ‖x‖):=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hz k (abs_nonneg _) ((abs_nonneg _).trans hz))
 have p : ‖(v.complexCompletion) x‖ ^ n≤Real.exp (n * ‖x‖):=by
  rw [Real.exp_nat_mul,v.norm_complexCompletion]
  gcongr
  linarith [Real.add_one_le_exp ‖x‖]
 rw [G,norm_mul,norm_pow,Complex.norm_exp,mul_assoc, ← Real.exp_add, ← Real.exp_add]
 refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans ?_
 rw [← Real.exp_add,Real.exp_le_exp]
 simp [pow_two]
 have s:=sq_nonneg (‖x‖-H/2)
 unfold H at *
 linarith [mul_le_mul_of_nonneg_right (d_one v) (sq_nonneg ‖x‖)]
variable [MeasurableSpace v.Completion] [BorelSpace v.Completion]
  (μ:Measure v.Completion) [μ.IsAddHaarMeasure]
private lemma radial (C:ℝ):Integrable (fun x => C*Real.exp (-‖x‖)) μ:=by
 apply Integrable.const_mul
 apply (integrable_fun_norm_addHaar μ (f:=fun x => Real.exp (-x))).mpr
 let n:=Module.finrank ℝ (v.Completion)-1
 have h:=Real.GammaIntegral_convergent (show 0<(n:ℝ)+1 by positivity)
 simp only [add_sub_cancel_right,Real.rpow_natCast] at h
 simpa [n,smul_eq_mul,mul_comm] using h
private lemma int_G (n) (y) (z):Integrable (G v n y z) μ:=by
 obtain ⟨C,h⟩:=bound v n y |z.re|
 refine (radial v μ C).mono' (G_cont ..).aestronglyMeasurable (.of_forall (fun x => ?_))
 exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (abs_nonneg _))).trans
  (h z le_rfl x)
private lemma diff (n) (y):Differentiable ℂ (fun z => ∫ x,G v n y z x ∂μ):=by
 intro z
 obtain ⟨A,hA⟩:=exists_gt |z.re|
 obtain ⟨C,h⟩:=bound v n y A
 have mem:{w:ℂ | |w.re| ≤ A}∈𝓝 z:=
  Complex.continuous_re.abs.continuousAt (ge_mem_nhds hA)
 have c:Continuous (fun x:(v.Completion) => (cross v x y:ℂ)):=by
  have:=v.isometry_complexCompletion.continuous
  unfold cross; fun_prop
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=G v n y)
  (F':=fun z x => G v n y z x*cross v x y)
  mem (.of_forall fun _ => (G_cont v n y _).aestronglyMeasurable)
  (int_G v μ n y z) (((G_cont ..).mul c).aestronglyMeasurable)
  (.of_forall ?_) (radial v μ C) (.of_forall ?_)).2.differentiableAt
 · intro x w hw
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |cross v x y|])
    (norm_nonneg _)).trans (h w hw x)
 · intro x w _
   unfold G
   convert! (((hasDerivAt_id' w).mul_const _).const_add _).cexp.const_mul _ using 1
   ring
private lemma transform {n:ℕ} (hn:n≤1) (y):
  (fun z => ∫ x,G v n y z x ∂μ) =
   fun z => (z*conj ((v.complexCompletion) y))^n*Complex.exp (d v*z^2*(‖y‖:ℂ)^2) *
    ∫ x,f v 0 x ∂μ:=by
 have t:Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (Complex.ofReal 0)):=
  tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds,
   (by filter_upwards [self_mem_nhdsWithin] with x hx using fun h => hx (Complex.ofReal_injective h))⟩
 refine AnalyticOnNhd.eq_of_frequently_eq
  (fun z _ => (diff v μ n y).analyticAt z)
  (fun z _ => by fun_prop) (t.frequently (Frequently.of_forall (fun z => ?_)))
 obtain ⟨u,e⟩:=bar v y
 have formula (x:(v.Completion)):G v n y z (x+z•u) =
   ((v.complexCompletion) x+z*conj ((v.complexCompletion) y))^n*Complex.exp (d v*(z:ℂ)^2*(‖y‖:ℂ)^2)*f v 0 x:=by
  rw [G,map_add,Algebra.smul_def,map_mul,AlgHom.commutes,e, ← Algebra.smul_def _ u,f]
  have s:=congrArg Complex.ofReal (shifted v y u e z (x+z•u))
  rw [add_sub_cancel_right] at s
  push_cast at s
  rw [s,Complex.exp_add,Complex.coe_algebraMap]
  ring
 let g (x):=G v n y z (x+z•u)
 have ig:Integrable g μ:=(int_G v μ n y z).comp_add_right _
 rw [← integral_add_right_eq_self _ (z•u)]
 apply mul_left_cancel₀ (show (2:ℂ)≠0 by norm_num)
 calc
  _=(∫ x,g x ∂μ) + ∫ x,g (-x) ∂μ:=by rw [integral_neg_eq_self,two_mul]
  _=_:=by
   rw [← integral_add ig ig.comp_neg, ← mul_assoc 2, ← integral_const_mul]
   refine integral_congr_ae (.of_forall (fun x => ?_))
   dsimp only [g]
   rw [formula,formula,map_neg]
   simp only [f,pow_zero,norm_neg]
   interval_cases n <;> ring
private lemma fourier {n:ℕ} (hn:n≤1):
  ∃ c:ℂ, ∀ y, ∫ x,f v n x*Standard.ψ (Place.infinite v) (x*y) ∂μ=c*conj (f v n y):=by
 refine ⟨Complex.I^n * ∫ x,f v 0 x ∂μ,fun y => ?_⟩
 refine (integral_congr_ae (.of_forall (wave_eq v n y))).trans ?_
 refine (congrFun (transform v μ hn y) _).trans ?_
 simp only [f,mul_pow,map_mul,map_pow, ← Complex.exp_conj,map_neg,Complex.conj_ofReal,
  Complex.I_sq,mul_neg_one]
 ring
private lemma dom (n:ℕ):
  ∃ g:(v.Completion) → ℂ,Integrable g μ ∧
   ∀ x y, ‖x-y‖ ≤ 1 → ‖f v n x‖ ≤ ‖g y‖ := by
 obtain ⟨C,h⟩:=bound v n 0 0
 refine ⟨_,(radial v μ (|C| * Real.exp 1)).ofReal,fun x y hy => ?_⟩
 calc
  _≤C*Real.exp (-‖x‖):=by simpa [G,f,cross] using h 0 (by simp) x
  _ ≤ |C| * Real.exp 1*Real.exp (-‖y‖):=by
   rw [mul_assoc, ← Real.exp_add]
   apply mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
   linarith [(abs_norm_sub_norm_le x y),neg_le_abs (‖x‖-‖y‖)]
  _≤_:=by change _ ≤ ‖Complex.ofReal _‖; rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
end Gaussian
private def kernel (s:ℂ) (t:ℝ):ℂ:=
 Complex.exp (-Real.exp t+t*s)
private lemma gamma (s:ℂ) (h:0<s.re):
  Integrable (kernel s) ∧ ∫ t,kernel s t=Complex.Gamma s:=by
 let g (x:ℝ):=(Real.exp (-x):ℂ)*(x:ℂ)^(s-1)
 have p : ∀ x∈Set.univ,HasDerivWithinAt Real.exp (Real.exp x) Set.univ x:=
  fun x _ => (Real.hasDerivAt_exp _).hasDerivWithinAt
 have e:(fun x => |Real.exp x| • g (Real.exp x))=kernel s:=by
  funext x
  unfold g kernel
  rw [abs_of_pos (Real.exp_pos _),Complex.cpow_def_of_ne_zero
   (by exact_mod_cast (Real.exp_pos _).ne'),
   ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,Complex.real_smul,
   Complex.ofReal_exp,Complex.ofReal_exp, ←Complex.exp_add, ←Complex.exp_add]
  push_cast
  ring_nf
 have t:=integrableOn_image_iff_integrableOn_abs_deriv_smul
  .univ p Real.exp_injective.injOn g
 have j:=integral_image_eq_integral_abs_deriv_smul .univ p Real.exp_injective.injOn g
 rw [e,Set.image_univ,Real.range_exp] at t j
 rw [integrableOn_univ] at t
 rw [setIntegral_univ] at j
 rw [Complex.Gamma_eq_integral h]
 exact ⟨t.mp (Complex.GammaIntegral_convergent h),j.symm⟩
variable (v:IPlace K)
private def size (x:(v.Completion)ˣ):ℝ:=Real.log (d v)+2*Real.log ‖(x:(v.Completion))‖
private lemma cont_size:Continuous (size v):=continuous_const.add
 (continuous_const.mul (Units.continuous_val.norm.log fun x => norm_ne_zero_iff.mpr x.ne_zero))
private lemma scale (t:ℝ) : ∃ a:(v.Completion)ˣ,2*Real.log ‖(a:(v.Completion))‖ = t:=by
 refine ⟨Units.mk0 (algebraMap ℝ _ (Real.exp (t/2)))
  ((map_ne_zero _).mpr (Real.exp_pos _).ne'),?_⟩
 rw [Units.val_mk0,norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp]
 ring
private lemma compact_size (r:ℝ):IsCompact (size v ⁻¹' Set.Icc 0 r):=by
 let k t:=Real.exp ((t-Real.log (d v))/2)
 rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
 suffices Units.val '' (size v ⁻¹' Set.Icc 0 r)=Metric.closedBall 0 (k r)∩{x:(v.Completion) | k 0 ≤ ‖x‖} by
  rw [this]
  exact (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
 have h (x:(v.Completion)ˣ):size v x∈Set.Icc 0 r ↔ ‖(x:(v.Completion))‖ ≤ k r∧k 0 ≤ ‖(x:(v.Completion))‖ := by
  unfold k size
  have p:=norm_pos_iff.mpr x.ne_zero
  rw [← Real.log_le_iff_le_exp p,← Real.le_log_iff_exp_le p,Set.mem_Icc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
 ext x
 rw [Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
 exact ⟨by rintro ⟨y,hy,rfl⟩; exact (h _).mp hy,
  fun hx => ⟨Units.mk0 x (norm_pos_iff.mp ((Real.exp_pos _).trans_le hx.2)),(h _).mpr hx,rfl⟩⟩
private lemma haar [MeasurableSpace (v.Completion)ˣ] [BorelSpace (v.Completion)ˣ] (c:ℝ≥0) (pc:0<c):
  ∃ ν:Measure (v.Completion)ˣ,ν.IsHaarMeasure∧ν.map (size v)=c•volume:=by
 let r:=(c:ℝ)⁻¹
 have pr:0<r:=by unfold r; positivity
 have i:(interior (size v ⁻¹' Set.Icc 0 r)).Nonempty:=by
  obtain ⟨a,e⟩:=scale v (r/2-Real.log (d v))
  have mid:size v a=r/2:=by unfold size; linarith
  exact ⟨a,mem_interior_iff_mem_nhds.mpr ((cont_size v).continuousAt
   (Icc_mem_nhds (by linarith) (by linarith)))⟩
 let ν:=Measure.haarMeasure ⟨⟨_,compact_size v r⟩,i⟩
 have m:=(cont_size v).measurable
 have:(ν.map (size v)).IsAddLeftInvariant:=by
  constructor; intro t
  obtain ⟨a,e⟩:=scale v t
  have eq:(t + ·)∘size v=size v∘(a * ·):=by
   funext x
   simp only [Function.comp_apply,size,Units.val_mul,norm_mul]
   rw [Real.log_mul (norm_ne_zero_iff.mpr a.ne_zero) (norm_ne_zero_iff.mpr x.ne_zero)]
   linarith
  rw [Measure.map_map (by fun_prop) m,eq, ←Measure.map_map m (by fun_prop),
   (measurePreserving_mul_left ν a).map_eq]
 have s:ν.map (size v) (Set.Icc 0 r)=1:=
  (Measure.map_apply m measurableSet_Icc).trans Measure.haarMeasure_self
 have:(ν.map (size v)).IsAddHaarMeasure:=Measure.isAddHaarMeasure_of_isCompact_nonempty_interior
  _ (Set.Icc 0 r) isCompact_Icc (by simp [pr]) (by rw [s]; simp) (by rw [s]; simp)
 let d:=(ν.map (size v)).addHaarScalarFactor volume
 have eq:ν.map (size v)=d•volume:=Measure.isAddLeftInvariant_eq_smul _ _
 rw [eq,Measure.smul_apply,Real.volume_Icc,sub_zero] at s
 have de:d=c:=by
  have:=congrArg ENNReal.toReal s
  change ENNReal.toReal ((d:ℝ≥0∞)*_)=_ at this
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal pr.le,
   ENNReal.toReal_one] at this
  exact NNReal.eq (by
   have h:(c:ℝ)≠0:=by positivity
   exact (mul_inv_eq_one₀ h).mp this)
 exact ⟨ν,inferInstance,eq.trans (by rw [de])⟩
variable (m:Ray K)
open Classical in
private def parity:ℕ:=if v.localDegree=1∧m.atV (Place.infinite v) (-1)≠1 then 1 else 0
private lemma phase (x:(v.Completion)ˣ):
  m.atV (Place.infinite v) x*((v.complexCompletion) x)^parity v m=(‖(x:(v.Completion))‖:ℂ)^parity v m:=by
 obtain ⟨N,p,w⟩:=m.finite
 have root (x:(v.Completion)ˣ) (a:(v.Completion)) (h:a^N=x):m.atV (Place.infinite v) x=1:=by
  lift a to (v.Completion)ˣ using isUnit_iff_ne_zero.mpr (fun e => x.ne_zero (by rw [← h,e,zero_pow p.ne']))
  rw [← (Units.ext h:a^N=x),map_pow]
  exact w _
 by_cases h:v.localDegree=1
 · have aux (x:(v.Completion)ˣ) (r:ℝ) (hr:0≤r) (e:algebraMap ℝ _ r=(x:(v.Completion))):
     m.atV (Place.infinite v) x*((v.complexCompletion) x)^parity v m=(‖(x:(v.Completion))‖:ℂ)^parity v m:=by
    rw [root x (algebraMap ℝ _ (r^(N:ℝ)⁻¹))
     (by rw [←map_pow,Real.rpow_inv_natCast_pow hr p.ne',e]),one_mul,
     ← e,AlgHom.commutes,norm_algebraMap',Real.norm_of_nonneg hr]
    rfl
   obtain ⟨r,e⟩:=(v.isReal_iff_bijective.mp (v.localDegree_eq_one_iff.mp h)).2 (x:(v.Completion))
   rcases le_total 0 r with hr|hr
   · exact aux x r hr e
   have t:m.atV (Place.infinite v) (-1)*(-1)^parity v m=1:=by
    have s:m.atV (Place.infinite v) (-1)^2=1:=by rw [← map_pow,neg_one_sq,map_one]
    rcases sq_eq_one_iff.mp s with s|s <;> simp [parity,h,s]
   have l:=aux (-1*x) (-r) (by linarith) (by rw [map_neg,e]; simp)
   rwa [map_mul,Units.val_mul,map_mul,Units.val_neg,Units.val_one,map_neg,map_one,
    mul_pow,mul_mul_mul_comm,t,one_mul,neg_one_mul,norm_neg] at l
 · let e:=v.equivComplex (mt v.localDegree_eq_one_iff.mpr h)
   obtain ⟨a,t⟩:=IsAlgClosed.exists_pow_nat_eq (e x) p
   rw [root x (e.symm a) (by rw [←map_pow,t,e.symm_apply_apply])]
   simp [parity,h]
private def arg (s:ℂ):=(v.localDegree*s+parity v m)/2
private lemma factor (s:ℂ):
  (v.localDegree:ℂ)*((d v:ℂ)^(-(arg v m s))*Complex.Gamma (arg v m s)) =
   m.factor (Place.infinite v) s:=by
 by_cases h:v.localDegree=1
 · by_cases t:m.atV (Place.infinite v) (-1)=1 <;>
    simp [Ray.factor,pos,neg,parity,h,t,d,arg,Complex.Gammaℝ_def,neg_div]
   left; ring_nf
 · have hd:=v.localDegree_eq_two_iff.mpr (mt v.localDegree_eq_one_iff.mpr h)
   have a:arg v m s=s:=by simp [arg,hd,parity]
   rw [a]
   simp [Ray.factor,hd,pos,neg,d,Complex.Gammaℝ_mul_Gammaℝ_add_one,Complex.Gammaℂ_def]
   rw [mul_comm _ (2:ℂ),mul_assoc]
private lemma melland (s:ℂ) (x:(v.Completion)ˣ):
  m.melland (Place.infinite v) (f v (parity v m)) s x =
   (d v:ℂ)^(-(arg v m s))*kernel (arg v m s) (size v x):=by
 have p:=norm_pos_iff.mpr x.ne_zero
 have pd:=lt_of_lt_of_le zero_lt_one (d_one v)
 have e:Real.exp (size v x)=d v * ‖(x:(v.Completion))‖^2:=by
  rw [size,Real.exp_add,Real.exp_log pd,two_mul,Real.exp_add,Real.exp_log p,pow_two]
 have k:Complex.exp (parity v m*Real.log ‖(x:(v.Completion))‖)=(‖(x:(v.Completion))‖:ℂ)^parity v m:=by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp,Real.exp_log p]
 rw [Ray.melland,weight,f,mul_assoc, ← mul_assoc (m.atV (Place.infinite v) x),phase, ← k,
  ← Complex.exp_add, ← Complex.exp_add,Complex.cpow_def_of_ne_zero
   (by exact_mod_cast pd.ne'), ← Complex.ofReal_log pd.le,kernel,e, ← Complex.exp_add]
 rw [show modAt (Place.infinite v) x = ‖(x:(v.Completion))‖ ^ v.localDegree from rfl,Real.log_pow,size,arg]
 push_cast
 ring_nf
lemma exists_wave [MeasurableSpace (v.Completion)] [BorelSpace (v.Completion)] [MeasurableSpace (v.Completion)ˣ] [BorelSpace (v.Completion)ˣ]
  (D:Standard.Differentials K):Nonempty (m.Wave D (Place.infinite v)):=by
 obtain ⟨ν,hn,hn'⟩:=haar v v.localDegree (by exact_mod_cast v.localDegree_pos)
 let μ:=Measure.addHaar (G:=(v.Completion))
 obtain ⟨c,hc⟩:=fourier v μ (show parity v m≤1 by unfold parity; split <;> decide)
 obtain ⟨g,ig,hg⟩:=dom v μ (parity v m)
 refine ⟨{
  f:=f v (parity v m)
  μ:=μ,ν:=ν
  scalar:=c
  g:=g
  haar:=TranslationHaar.of_measurable (fun g ↦ measurable_const_add g)
   (map_add_left_eq_self μ)
  haar':=TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g)
   (map_mul_left_eq_self ν)
  cont:=show Continuous (f v _) by
   have:=v.isometry_complexCompletion.continuous
   unfold f; fun_prop
  int_g:=ig
  dom:=hg
  zero := ?_
  pos := ?_
  fourier := ?_
  mellin := ?_
  μ_reg:=False.elim
  ν_reg:=False.elim
  scalar_reg:=False.elim
  f_reg:=False.elim
  g_reg:=False.elim
  abs_reg:=False.elim }⟩
 · intro h
   have t:m.atV (Place.infinite v) (-1)=1:=by
    change m.χ _=_
    rw [h]
    rfl
   change f v _ 0=_
   simp [f,parity,t]
 · intro h
   have e:parity v m=0:=by
    change f v _ 0≠0 at h
    contrapose! h
    simp [f,zero_pow h]
   rw [e]
   refine ⟨show f v 0 0=1 by simp [f], ?_⟩
   intro (x:(v.Completion))
   exact ⟨Real.exp (-d v * ‖x‖^2),by positivity,by simp [f]⟩
 · intro y
   rw [show m.twist D (Place.infinite v)=1 from rfl,Units.val_one,one_mul]
   exact hc y
 · intro s hs
   change Integrable (fun x:(v.Completion)ˣ => m.melland (Place.infinite v) _ s x) ν ∧
    ∫ x:(v.Completion)ˣ,m.melland (Place.infinite v) _ s x ∂ν=_
   simp_rw [melland]
   have p:0<(arg v m s).re:=by
    have hv:=v.localDegree_pos
    have:0<s.re:=by linarith
    simp [arg]
    positivity
   obtain ⟨k,l⟩:=gamma _ p
   have i:Integrable (kernel (arg v m s)) (ν.map (size v)):=by
    rw [hn']
    exact k.smul_measure ENNReal.coe_ne_top
   have me:=(cont_size v).measurable.aemeasurable (μ:=ν)
   refine ⟨(i.comp_aemeasurable me).const_mul _, ?_⟩
   rw [integral_const_mul, ← integral_map me i.aestronglyMeasurable,
    hn',integral_smul_nnreal_measure,l, ← factor]
   rw [NNReal.smul_def,NNReal.coe_natCast,Complex.real_smul,Complex.ofReal_natCast]
   ring
end CurveBSD.BSD.CFT.Ray.ArchTest
end
section
open Filter
namespace CurveBSD.BSD.CFT.Ray
open MeasureTheory Filter Topology DVR
open scoped ComplexConjugate ENNReal
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace FiniteTest
variable (m:Ray K) (v:FPlace K)
open Classical in
private def f (x:(v.Completion)):ℂ:=
 if m.Unr v then (O (Place.finite v):Set (v.Completion)).indicator (fun _ => 1) x
 else if h : ‖x‖ = 1 then
  conj (m.atV (Place.finite v) (Units.mk0 x (norm_pos_iff.mp (h.symm ▸ zero_lt_one))))
 else 0
private lemma f_unr (h:m.Unr v):f m v=(O (Place.finite v):Set (v.Completion)).indicator (fun _ => 1):=
 funext fun _ => ite_eq_left h
private lemma f_unit (x:(v.Completion)ˣ) (hx:x∈U (Place.finite v)):
  f m v x=conj (m.atV (Place.finite v) x):=by
 unfold f
 split
 · rename_i h
   rw [Set.indicator_of_mem hx.1,h x hx,map_one]
 rw [dite_eq_left ((U_finite v _).mp hx)]
 exact congrArg _ (congrArg _ (Units.ext rfl))
private lemma f_off (h : ¬ m.Unr v) (x:(v.Completion)) (hx : ‖x‖ ≠ 1):f m v x=0:=by
 simp [f,h,hx]
private lemma f_nonzero {x} (hx:f m v x≠0) : ‖x‖ ≤ 1:=by
 contrapose! hx
 by_cases h:m.Unr v
 · rw [f_unr m v h,Set.indicator_of_notMem (show x∉O (Place.finite v) from hx.not_ge)]
 · exact f_off _ _ h _ hx.ne'
private lemma norm_f (x) : ‖f m v x‖ ≤ 1:=by
 unfold f
 split
 · by_cases h:x∈(O (Place.finite v):Set (v.Completion)) <;> simp [Set.indicator,h]
 · split <;> simp [m.norm_at]
private lemma f_add (t:(v.Completion)) (ht : ‖t‖ ≤ ‖(π v:(v.Completion))‖ ^ m.exponent v) (x:(v.Completion)):
  f m v (x+t)=f m v x:=by
 by_cases h:m.Unr v
 · rw [(m.exp_zero _).mpr h,pow_zero] at ht
   have e:x+t∈(O (Place.finite v):Set (v.Completion)) ↔ x∈(O (Place.finite v):Set (v.Completion)):=
    (O (Place.finite v)).add_mem_cancel_right (show t∈O (Place.finite v) from ht)
   rw [f_unr m v h]
   by_cases k:x∈(O (Place.finite v):Set (v.Completion))
   · rw [Set.indicator_of_mem k,Set.indicator_of_mem (e.mpr k)]
   · rw [Set.indicator_of_notMem k,Set.indicator_of_notMem (mt e.mp k)]
 have nz:=mt (m.exp_zero _).mp h
 have s:dist (x+t) x<1:=
  (by simpa using ht:dist (x+t) x≤_).trans_lt
   (pow_lt_one₀ (norm_nonneg _) (pi_lt v) nz)
 by_cases k : ‖x‖ = 1
 · have l : ‖x+t‖ = 1:=(LocalFld.norm_eq_of_close (v.Completion) (by rwa [k])).trans k
   let a:=Units.mk0 x (norm_pos_iff.mp (by rw [k]; exact zero_lt_one))
   let b:=Units.mk0 (x+t) (norm_pos_iff.mp (by rw [l]; exact zero_lt_one))
   have ha:a∈U (Place.finite v):=(U_finite v _).mpr k
   have hb:b∈U (Place.finite v):=(U_finite v _).mpr l
   have e:m.atV (Place.finite v) (b/a)=1:=by
    refine (m.kills_iff v _).mpr le_rfl _ ((U (Place.finite v)).div_mem hb ha) ?_
    rw [Units.val_div_eq_div_val,div_sub_one a.ne_zero,norm_div]
    change ‖x+t-x‖ / ‖x‖ ≤ _
    simpa [k]
   change f m v b=f m v a
   rw [f_unit m v b hb,f_unit m v a ha, ← div_mul_cancel b a,map_mul,e,one_mul]
 · have l : ‖x+t‖ ≠ 1:=fun e =>
    k ((LocalFld.norm_eq_of_close (v.Completion) (by rwa [dist_comm,e])).trans e)
   rw [f_off m v h _ k,f_off m v h _ l]
private lemma f_cont:Continuous (f m v):=by
 refine continuous_iff_continuousAt.mpr (fun x => tendsto_const_nhds.congr' ?_)
 filter_upwards [Metric.closedBall_mem_nhds x
  (pow_pos (norm_pos_iff.mpr (π v).ne_zero) (m.exponent v))] with y hy
 rw [Metric.mem_closedBall,dist_eq_norm] at hy
 exact (f_add m v _ hy x).symm.trans (by rw [add_sub_cancel])
private lemma f_mul (h : ¬ m.Unr v) (a:(v.Completion)ˣ) (ha:a∈U (Place.finite v)) (x:(v.Completion)):
  f m v (a*x)=conj (m.atV (Place.finite v) a)*f m v x:=by
 by_cases k : ‖x‖ = 1
 · lift x to (v.Completion)ˣ using isUnit_iff_ne_zero.mpr (by rintro rfl; simp at k)
   have hx:=(U_finite v x).mpr k
   rw [← Units.val_mul,f_unit _ _ _ ((U (Place.finite v)).mul_mem ha hx),f_unit _ _ _ hx,map_mul,map_mul]
 · rw [f_off _ _ h _ k,mul_zero,f_off _ _ h _ (by rwa [norm_mul,(U_finite v _).mp ha,one_mul])]
private lemma char_unit (a):m.atV (Place.finite v) a*conj (m.atV (Place.finite v) a)=1:=by
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,m.norm_at]
 norm_num
section Fourier
variable [MeasurableSpace v.Completion] [BorelSpace v.Completion]
 (μ:Measure v.Completion) [μ.IsAddHaarMeasure]
 (D:Standard.Differentials K)
private def ft (y:(v.Completion)) := ∫ x,f m v x*Standard.ψ (Place.finite v) (x*y) ∂μ
private lemma bound {y} (hy:ft m v μ y≠0):
  ‖(m.twist D (Place.finite v):(v.Completion))*y‖ ≤ 1:=by
 let p:=(π v:(v.Completion))^m.exponent v
 change ‖(↑(D.d v*π v^m.exponent v):(v.Completion))*y‖ ≤ 1
 rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc, ← D.iff]
 intro t ht
 apply mul_left_cancel₀ hy
 rw [mul_one]
 change ft m v μ y*Standard.ψ (Place.finite v) (p*y*t)=_
 unfold ft
 rw [← integral_mul_const, ← integral_add_right_eq_self (fun x => f m v x*Standard.ψ (Place.finite v) (x*y)) (p*t)]
 refine integral_congr_ae (.of_forall (fun x => ?_))
 have k : ‖p*t‖ ≤ ‖(π v:(v.Completion))‖ ^ m.exponent v:=by
  rw [norm_mul, ← norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) ht
 dsimp only
 rw [f_add m v _ k,mul_assoc, ← AddChar.map_add_eq_mul,show x*y+p*y*t=(x+p*t)*y by ring]
private lemma cov (h : ¬ m.Unr v) (y) (a:(v.Completion)ˣ) (ha:a∈U (Place.finite v)):
  ft m v μ (y*a)=m.atV (Place.finite v) a*ft m v μ y:=by
 have one:modAt (Place.finite v) a=1:=by
  rw [DVR.mod,(ord_zero _ _).mpr ha,neg_zero,zpow_zero]
 have t:=integral_scale (Place.finite v) μ a (fun x => f m v x*Standard.ψ (Place.finite v) (x*y))
 rw [one,Complex.ofReal_one,inv_one,one_mul] at t
 unfold ft
 rw [← t, ← integral_const_mul]
 refine integral_congr_ae (.of_forall (fun x => ?_))
 dsimp only
 rw [f_mul m v h a ha,show x*(y*a)=↑a*x*y by ring,
  ←mul_assoc, ←mul_assoc,char_unit,one_mul]
omit [BorelSpace v.Completion] [μ.IsAddHaarMeasure] in
private lemma congr_ft (y z) (e : ‖(D.d v:(v.Completion))*(z-y)‖ ≤ 1):
  ft m v μ z=ft m v μ y:=by
 refine integral_congr_ae (.of_forall (fun x => ?_))
 dsimp only
 by_cases h:f m v x=0
 · simp [h]
 rw [show x*z=x*y+(z-y)*x by ring,AddChar.map_add_eq_mul,
  (D.iff v _).mpr e x (f_nonzero m v h),mul_one]
private lemma exact_bound (h : ¬ m.Unr v) {y} (hy:ft m v μ y≠0):
  ‖(m.twist D (Place.finite v):(v.Completion))*y‖ = 1:=by
 by_contra ne
 have low:=(bound m v μ D hy).lt_of_ne ne
 obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (mt (m.exp_zero _).mp h)
 suffices m.Kills v k by have:=(m.kills_iff v k).mp this; omega
 intro a ha d
 apply mul_right_cancel₀ hy
 rw [one_mul, ← cov m v μ h y a ha]
 apply congr_ft m v μ D
 have small : ‖(m.twist D (Place.finite v):(v.Completion))*y‖ ≤ ‖(π v:(v.Completion))‖ := by
  simpa using (pi_succ v ((m.twist D (Place.finite v):(v.Completion))*y) 1).mp (by simpa using low)
 change ‖(↑(D.d v*π v^m.exponent v):(v.Completion))*y‖ ≤ _ at small
 rw [Units.val_mul,Units.val_pow_eq_pow_val,hk,norm_mul,norm_mul,norm_pow,pow_succ] at small
 rw [← mul_sub_one,norm_mul,norm_mul]
 refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d
  (norm_nonneg _)) (norm_nonneg _)).trans ?_
 rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (π v).ne_zero)]
 linarith
private lemma fourier (one:μ (O (Place.finite v))=1):
  ∃ c:ℂ,(m.Unr v → c=1) ∧
   ∀ y,ft m v μ y=c*conj (f m v ((m.twist D (Place.finite v):(v.Completion))*y)):=by
 by_cases h:m.Unr v
 · refine ⟨1,fun _ => rfl,fun y => ?_⟩
   rw [one_mul,f_unr m v h]
   by_cases k : ‖(m.twist D (Place.finite v):(v.Completion))*y‖ ≤ 1
   · rw [Set.indicator_of_mem (show _∈O (Place.finite v) from k),map_one]
     have t:m.twist D (Place.finite v)=D.d v:=by
      change D.d v*π v^m.exponent v=_
      rw [(m.exp_zero _).mpr h,pow_zero,mul_one]
     rw [congr_ft m v μ D 0 y (by rwa [sub_zero, ← t])]
     unfold ft
     simp only [mul_zero,AddChar.map_zero_eq_one,mul_one,f_unr m v h]
     rw [integral_indicator (show MeasurableSet (O (Place.finite v):Set (v.Completion)) from (show IsOpen (O (Place.finite v):Set (v.Completion)) from O_open (Place.finite v)).measurableSet),setIntegral_const]
     simp [measureReal_def,one]
   · rw [Set.indicator_of_notMem (show _∉O (Place.finite v) from k),map_zero]
     exact not_ne_iff.mp (mt (bound m v μ D) k)
 refine ⟨ft m v μ (m.twist D (Place.finite v):(v.Completion))⁻¹,fun e => (h e).elim,fun y => ?_⟩
 by_cases k : ‖(m.twist D (Place.finite v):(v.Completion))*y‖ = 1
 · let a:(v.Completion)ˣ:=Units.mk0 _ (norm_pos_iff.mp (k.symm ▸ zero_lt_one))
   have ha:a∈U (Place.finite v):=(U_finite v a).mpr k
   change _=_*conj (f m v a)
   rw [f_unit _ _ _ ha,starRingEnd_self_apply,mul_comm, ← cov m v μ h _ a ha]
   exact congrArg _ (inv_mul_cancel_left₀ (m.twist D (Place.finite v)).ne_zero y).symm
 · rw [f_off _ _ h _ k,map_zero,mul_zero]
   exact not_ne_iff.mp (mt (exact_bound m v μ D h) k)
end Fourier
section Mellin
private lemma on_shell (s:ℂ) (h:m.Unr v) (x:(v.Completion)ˣ) (n:ℕ) (e:ord v x=n):
  m.melland (Place.finite v) (f m v) s x=(m.atV (Place.finite v) (π v)*(v.q:ℂ)^(-s))^n:=by
 have xf:(x:(v.Completion))∈O (Place.finite v):=(ord_nonneg v x).mp (by rw [e]; exact Int.natCast_nonneg _)
 obtain ⟨u,hu,a⟩:=DVR.split v x
 have mx:m.atV (Place.finite v) x=m.atV (Place.finite v) (π v)^n:=by
  rw [a,e,zpow_natCast,map_mul,map_pow,h u hu,mul_one]
 rw [melland,f_unr m v h,Set.indicator_of_mem xf,mul_one,weight,mx,
  DVR.mod,e,Real.log_zpow,mul_comm,mul_pow]
 have q:0<(v.q:ℝ):=by exact_mod_cast v.q_pos
 rw [← Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (by exact_mod_cast q.ne'),
  ← Complex.ofReal_log q.le, ← Complex.exp_nat_mul]
 push_cast
 ring_nf
private lemma shell_sum {X:Type} [MeasurableSpace X] (ν:Measure X)
  (g:X → ℂ) (r:ℂ) (hr : ‖r‖ < 1)
  (S:ℕ → Set X) (ms : ∀ n,MeasurableSet (S n)) (vol : ∀ n,ν (S n)=1)
  (d:Pairwise (Function.onFun Disjoint S))
  (onS : ∀ n,Set.EqOn g (fun _ => r^n) (S n))
  (off : ∀ x ∉ ⋃ n,S n,g x=0):
  Integrable g ν ∧ ∫ x,g x ∂ν=(1-r)⁻¹:=by
 have h:IntegrableOn g (⋃ n,S n) ν:=by
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro n
    exact IntegrableOn.congr_fun (integrableOn_const (by simp [vol])) (onS n).symm (ms n)
  refine (summable_geometric_of_lt_one (norm_nonneg _) hr).congr (fun n => ?_)
  rw [setIntegral_congr_fun (ms n) (g:=fun _ => ‖r^n‖)
   (fun _ h => congrArg norm (onS n h)),setIntegral_const]
  simp [measureReal_def,vol]
 refine ⟨h.integrable_of_forall_notMem_eq_zero off, ?_⟩
 rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off,integral_iUnion ms d h,
  ← (hasSum_geometric_of_norm_lt_one hr).tsum_eq]
 refine tsum_congr (fun n => ?_)
 rw [setIntegral_congr_fun (ms n) (onS n),setIntegral_const]
 simp [measureReal_def,vol]
variable [MeasurableSpace v.Completionˣ] [BorelSpace v.Completionˣ]
  (ν:Measure v.Completionˣ) [ν.IsHaarMeasure]
  (one:ν (U (.finite v))=1)
include one
private lemma mellin (s:ℂ) (hs:1<s.re):
  Integrable (fun x:(v.Completion)ˣ => m.melland (Place.finite v) (f m v) s x) ν ∧
  ∫ x:(v.Completion)ˣ,m.melland (Place.finite v) (f m v) s x ∂ν=m.factor (Place.finite v) s:=by
 by_cases h:m.Unr v
 · rw [factor,m.D_unr h]
   apply shell_sum _ _ _ _ (fun n => {x | ord v x=n})
   · exact fun _ => (measurableSet_singleton _).preimage (ord_loc v).continuous.measurable
   · intro n
     have e:{x | ord v x=(n:ℤ)}=(fun x => x*(π v^n)⁻¹) ⁻¹' (U (Place.finite v):Set (v.Completion)ˣ):=by
      ext x
      change ord v x=_ ↔ x*(π v^n)⁻¹∈U (Place.finite v)
      rw [← div_eq_mul_inv, ← ord_zero,ord_div,ord_pow,ord_pi,mul_one,sub_eq_zero]
     rw [e,measure_preimage_mul_right,one]
   · exact fun _ _ ne => Set.disjoint_left.mpr
      (fun _ a b => ne (Int.ofNat_inj.mp (Eq.trans (Eq.symm a) b)))
   · exact fun n x e => on_shell m v s h x n e
   · intro x hx
     have z:f m v x=0:=by
      by_contra k
      obtain ⟨n,en⟩:=Int.eq_ofNat_of_zero_le ((ord_nonneg _ x).mpr (f_nonzero m v k))
      exact hx (Set.mem_iUnion.mpr ⟨n,en⟩)
     rw [melland,z,mul_zero]
   · have q:1<(v.q:ℝ):=by exact_mod_cast v.one_lt_q
     rw [norm_mul,m.norm_at,one_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re]
     exact Real.rpow_lt_one_of_one_lt_of_neg q (by linarith)
 · have e:(fun x:(v.Completion)ˣ => m.melland (Place.finite v) (f m v) s x) =
     (U (Place.finite v):Set (v.Completion)ˣ).indicator (fun _ => (1:ℂ)):=by
    funext x
    by_cases k:x∈U (Place.finite v)
    · rw [Set.indicator_of_mem k,melland,f_unit m v _ k,weight,DVR.mod,
       (ord_zero _ _).mpr k,neg_zero,zpow_zero,Real.log_one,Complex.ofReal_zero,
       mul_zero,Complex.exp_zero,one_mul,char_unit]
    · rw [Set.indicator_of_notMem k,melland,
       f_off _ _ h _ (mt (U_finite _ _).mpr k),mul_zero]
   have ms:MeasurableSet (U (Place.finite v):Set (v.Completion)ˣ):=
    (show IsOpen (U (Place.finite v):Set (v.Completion)ˣ) from U_open (Place.finite v)).measurableSet
   rw [e]
   refine ⟨(integrable_indicator_iff ms).mpr (integrableOn_const (by simp [one])),?_⟩
   rw [factor,m.D_ram h,integral_indicator ms,setIntegral_const]
   simp [measureReal_def,one]
private lemma abs (h:m.Unr v) (s:ℂ) (hs:1<s.re):
  ∫ x:(v.Completion)ˣ, ‖m.melland (Place.finite v) (f m v) s x‖ ∂ν = ‖(1:Ray K).factor (Place.finite v) s.re‖ := by
 let g (x:(v.Completion)ˣ) := ‖m.melland (Place.finite v) (f m v) s x‖
 have e:(fun x:(v.Completion)ˣ => (1:Ray K).melland (Place.finite v) (f 1 v) s.re x) =
   (fun x => (g x:ℂ)):=by
  funext x
  unfold g
  rw [melland,melland,f_unr m v h,f_unr 1 v (fun _ _ => rfl)]
  by_cases k:(x:(v.Completion))∈O (Place.finite v)
  · rw [Set.indicator_of_mem k,mul_one,mul_one,weight,weight,
     show (1:Ray K).atV (Place.finite v) x=1 from rfl,mul_one,norm_mul,m.norm_at,mul_one]
    simp [Complex.norm_exp]
  · rw [Set.indicator_of_notMem k]; simp
 rw [← (mellin 1 v ν one s.re (by simpa)).2,e,integral_complex_ofReal,Complex.norm_real,
  Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
end Mellin
open TopologicalSpace
lemma exists_wave [MeasurableSpace (v.Completion)] [BorelSpace (v.Completion)] [MeasurableSpace (v.Completion)ˣ] [BorelSpace (v.Completion)ˣ]
    (D:Standard.Differentials K):Nonempty (m.Wave D (Place.finite v)):=by
  have ao:IsOpen (O (Place.finite v):Set (v.Completion)):=O_open (Place.finite v)
  have uo:IsOpen (U (Place.finite v):Set (v.Completion)ˣ):=U_open (Place.finite v)
  let μ:=Measure.addHaarMeasure (G:=(v.Completion))
    ⟨⟨_,O_compact v⟩,0,mem_interior_iff_mem_nhds.mpr (ao.mem_nhds (O (Place.finite v)).zero_mem)⟩
  let ν:=Measure.haarMeasure (G:=(v.Completion)ˣ)
    ⟨⟨_,U_compact v⟩,1,mem_interior_iff_mem_nhds.mpr (uo.mem_nhds (U (Place.finite v)).one_mem)⟩
  have o:μ (O (Place.finite v))=1:=Measure.addHaarMeasure_self
  have u:ν (U (Place.finite v))=1:=Measure.haarMeasure_self
  obtain ⟨c,ec,ft⟩:=fourier m v μ D o
  refine ⟨{ f:=f m v
            μ:=μ,ν:=ν
            scalar:=c
            g:=(O (Place.finite v):Set (v.Completion)).indicator (fun _ => 1)
            haar:=TranslationHaar.of_measurable (fun g ↦ measurable_const_add g)
              (map_add_left_eq_self μ)
            haar':=TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g)
              (map_mul_left_eq_self ν)
            cont:=f_cont m v
            int_g:=(integrable_indicator_iff ao.measurableSet).mpr
              (integrableOn_const (by simp [o]))
            dom := ?_
            zero := ?_
            pos := ?_
            fourier:=ft
            mellin:=mellin m v ν u
            μ_reg:=fun _ => o
            ν_reg:=fun _ => u
            scalar_reg:=ec
            f_reg:=f_unr m v
            g_reg:=fun h => (f_unr m v h).symm
            abs_reg:=abs m v ν u }⟩
  · intro x y h
    by_cases k:f m v x=0
    · rw [k,norm_zero]; exact norm_nonneg _
    have hy:y∈O (Place.finite v):=by simpa using (O (Place.finite v)).sub_mem (f_nonzero m v k) h
    rw [Set.indicator_of_mem hy,norm_one]
    exact norm_f _ _ _
  · intro h
    have k:m.Unr v:=by
      intro x _
      change m.χ _=_
      rw [h]
      rfl
    rw [f_unr m v k,Set.indicator_of_mem (O (Place.finite v)).zero_mem]
  · intro n
    have k:m.Unr v:=by
      by_contra h
      exact n (f_off m v h _ (by simp))
    change f m v 0=1 ∧ ∀ x:(v.Completion), ∃ r:ℝ,0≤r∧f m v x=r
    rw [f_unr m v k]
    refine ⟨Set.indicator_of_mem (O (Place.finite v)).zero_mem _,fun x => ?_⟩
    by_cases h:x∈O (Place.finite v)
    · exact ⟨1,zero_le_one,by rw [Set.indicator_of_mem h,Complex.ofReal_one]⟩
    · exact ⟨0,le_rfl,by rw [Set.indicator_of_notMem h,Complex.ofReal_zero]⟩
end FiniteTest
end CurveBSD.BSD.CFT.Ray
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter MeasureTheory RestrictedProduct
open scoped ComplexConjugate NNReal
variable {K:Type} [Field K] [NumberField K] [Places K]
private lemma dual (P:Phases K) (h:P.Exact):
  ∃ D:DualTable K (AQ K), ∀ k x,D.χ k (qa x)=P.e (x*diag K k):=by
 have ne (x):P.e x≠0:=norm_pos_iff.mp (by rw [P.norm_e]; exact one_pos)
 have same (x y:Ade K):
   qa x=qa y ↔ ∀ k,P.e (x*diag K k)=P.e (y*diag K k):=by
  rw [← sub_eq_zero,← map_sub,qa,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  simpa only [sub_mul,AddChar.map_sub_eq_div,div_eq_one_iff_eq (ne _)]
   using! ((h (x-y)).trans (exists_congr fun _ => eq_comm)).symm
 choose s hs using (open_qa (K:=K)).surjective
 let f (k:K) z:=P.e (s z*diag K k)
 have lift (k:K) x:f k (qa x)=P.e (x*diag K k):=(same _ _).mp (hs _) _
 let F (k):C(AQ K,ℂ):=⟨f k,open_qa.isQuotientMap.continuous_iff.mpr (by
   rw [show _∘qa=_ from funext (lift k)]
   exact P.continuous.comp (continuous_id'.mul continuous_const))⟩
 have lift (k) x:F k (qa x)=P.e (x*diag K k):=lift k x
 refine ⟨⟨F,fun _ _ => P.norm_e _,?_,?_,?_,?_⟩,lift⟩
 · intro k x y
   rcases open_qa.surjective x with ⟨x,rfl⟩
   rcases open_qa.surjective y with ⟨y,rfl⟩
   rw [← map_add,lift,lift,lift,add_mul,AddChar.map_add_eq_mul]
 · intro k l; ext x:1
   change P.e (_*_)=P.e _*P.e _
   rw [map_add,mul_add,AddChar.map_add_eq_mul]
 · intro x y e
   by_contra! hf
   apply e
   exact (hs x).symm.trans (((same _ _).mpr hf).trans (hs y))
 · intro k l g; by_contra e
   have all (x):P.e x=1:=by
    let y:=x*diag K ((k-l)⁻¹)
    have:x=y*diag K (k-l):=by
     rw [show y=x*_ from rfl,mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr e),map_one,mul_one]
    rw [this,map_sub,mul_sub,AddChar.map_sub_eq_div,div_eq_one_iff_eq (ne _), ← lift, ← lift,g]
   classical
   let v:Place K := .finite (Classical.arbitrary _)
   let w:Place K := .infinite (Classical.arbitrary _)
   let x:Ade K:=single O v 1
   obtain ⟨y,hx⟩:=(h x).mp fun _ => all _
   have hz:y=0:=(map_eq_zero (algebraMap K w.Completion)).mp (by
    rw [← diag_apply y w,←hx]
    exact single_eq_of_ne O _ (by simp [v,w]))
   have j:x v=1:=single_eq_same ..
   rw [hx,hz,diag_apply,map_zero] at j
   exact zero_ne_one j
private lemma prod_tail {A R:Type} [CommMonoid R] [TopologicalSpace R] {f:A → R}
  (h : ∀ᶠ i in cofinite,f i=1):HasProd f (∏ᶠ i,f i):=by
 have fs:(Function.mulSupport f).Finite:=h
 rw [finprod_eq_prod_of_mulSupport_subset f (s:=fs.toFinset) (by simp)]
 exact hasProd_prod_of_ne_finset_one (by simp [Function.mulSupport])
private lemma prod_nonzero {A R:Type} [RCLike R] {f:A → R} {z:R}
  (h:HasProd f z) (e:z≠0) (i:A):f i≠0:=by
 intro hi; apply e; apply h.unique
 refine tendsto_const_nhds.congr' ?_
 show ∀ᶠ S in atTop,0 = ∏ i∈S,f i
 filter_upwards [eventually_ge_atTop ({i}:Finset A)] with S hS
 exact (Finset.prod_eq_zero (hS (Finset.mem_singleton_self i)) hi).symm
private lemma prod_change {A:Type} {f g:A → ℝ} {z:ℝ} (h:HasProd f z) (e:z≠0)
  (p : ∀ᶠ i in cofinite,g i=f i):Multipliable g:=by
 have u:Multipliable (fun i => g i/f i):=by
  apply (prod_tail ?_).multipliable
  filter_upwards [p] with i hi
  rw [hi,div_self (prod_nonzero h e i)]
 simpa [div_mul_cancel₀ _ (prod_nonzero h e _)] using u.mul h.multipliable
namespace Global
private local instance (priority:=1100) (v:Place K):MeasurableSpace (v.Completion):=borel _
private local instance (v:Place K):BorelSpace (v.Completion):=⟨rfl⟩
private local instance (priority:=1100) (v:Place K):MeasurableSpace (v.Completionˣ):=borel _
private local instance (v:Place K):BorelSpace (v.Completionˣ):=⟨rfl⟩
private local instance (priority:=1100):MeasurableSpace (Ade K):=borel _
private local instance:BorelSpace (Ade K):=⟨rfl⟩
private local instance (priority:=1100):MeasurableSpace (AQ K):=borel _
private local instance:BorelSpace (AQ K):=⟨rfl⟩
private local instance (priority:=1100):MeasurableSpace (Ide K):=borel _
private local instance:BorelSpace (Ide K):=⟨rfl⟩
variable {m:Ray K} {D:Standard.Differentials K}
variable (W : ∀ v,m.Wave D v)
private def test (x:Ade K):ℂ := ∏ᶠ v,(W v).f (x v)
private lemma regular : ∀ᶠ v in cofinite, ∀ x∈O v,(W v).f x=1:=
 m.regular_tail.mono fun v => (W v).on_O
private lemma test_tail (x:Ade K) : ∀ᶠ v in cofinite,(W v).f (x v)=1:=by
 filter_upwards [regular W,x.2] with v hv hx; exact hv _ hx
private lemma test_prod (x:Ade K):HasProd (fun v => (W v).f (x v)) (test W x):=
 prod_tail (test_tail W x)
private lemma test_trivial (h:m.χ=1):test W 0=1:=
 finprod_eq_one_of_forall_eq_one fun v => (W v).zero h
open scoped ComplexOrder in
private lemma positive (h:test W 0≠0):test W 0=1 ∧ ∀ x,0≤test W x:=by
 have g (v):=(W v).pos (prod_nonzero (test_prod W _) h v)
 refine ⟨finprod_eq_one_of_forall_eq_one (fun v => (g v).1),fun x => ?_⟩
 refine ge_of_tendsto' (test_prod W x) (fun S => Finset.prod_nonneg fun v _ => ?_)
 obtain ⟨r,p,e⟩:=(g v).2 (x v)
 simpa [e]
private def scaled (a:Ide K) (x:Ade K):ℂ:=test W (forget a*x)
section fourier
variable {μ:Measure (Ade K)} {c:ℝ≥0}
  (cmp:RP.Compatible μ (fun v => (W v).μ) c)
include cmp
private lemma major (a:Ide K):Majorized (scaled W a) μ:=by
 let g v (x:v.Completion):=(W v).g (a v*x)
 have tail : ∀ᶠ v in cofinite, ∀ x∈O v,g v x=1:=by
  filter_upwards [m.regular_tail,a.2] with v r h
  rw [show g v=_ from (W v).regular_g r h]
  exact fun x hx => Set.indicator_of_mem hx _
 refine ⟨(RP.continuous_finprod O_open (regular W) (fun v => (W v).cont)).comp
  (continuous_const.mul continuous_id'),fun x => ∏ᶠ v,g v (x v),
  (cmp.integral O_open g tail (fun v => int_scale v _ (W v).int_g _)
   ?_ (prod_tail ?_)).1, ?_⟩
 · apply (prod_tail ?_).multipliable
   filter_upwards [m.regular_tail,a.2] with v r h
   exact (W v).regular_g_abs r h
 · filter_upwards [m.regular_tail,a.2] with v r h
   exact (W v).regular_g_int r h
 · let S (v:Place K):={x:v.Completion | ‖x‖ ≤ 1}
   have nh:RP.box S∈𝓝 (0:Ade K):=by
    refine RP.box_nhds O_open (fun v => ?_) (Place.eventually_cofinite_iff.mpr
     (.of_forall fun _ _ => id))
    exact continuous_norm.continuousAt (ge_mem_nhds (by simp))
   have t:Tendsto (fun x => forget a*x) (𝓝 0) (𝓝 0):=by
    simpa using! (continuous_const (y:=forget a)).mul continuous_id' |>.tendsto 0
   refine ⟨_,t nh,fun x y h => ?_⟩
   have gy : ∀ᶠ v in cofinite,g v (y v)=1:=by
    filter_upwards [tail,y.2] with v e hy; exact e _ hy
   refine le_of_tendsto_of_tendsto' (Filter.Tendsto.norm (test_prod W _))
    (Filter.Tendsto.norm (prod_tail gy)) (fun S => ?_)
   rw [norm_prod,norm_prod]
   refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (W v).dom _ _ ?_
   change ‖(a v:v.Completion)*x v-_‖ ≤ 1
   rw [← mul_sub]
   exact h v
omit cmp in
private def scalar:ℂ := ∏ᶠ v,(W v).scalar
private lemma four (a:Ide K) (y:Ade K):
  ∫ x,scaled W a x*Standard.phases.e (x*y) ∂μ =
   (c:ℂ)*((modulus (q a):ℂ)⁻¹*scalar W)*conj (scaled W (m.b D/a) y):=by
 let f v:=(W v).four (a v) (y v)
 have un:(fun x => scaled W a x*Standard.phases.e (x*y))=fun x => ∏ᶠ v,f v (x v):=
  funext fun x => (finprod_mul_distrib (show Function.HasFiniteMulSupport _ from test_tail W (forget a*x))
   (Standard.phases.fs (x*y))).symm
 have d:HasProd (fun v => modAt v ((a v)⁻¹)) (modulus (q a⁻¹)):=by
  rw [modulus_q]
  exact prod_tail (show ∀ᶠ v in cofinite,modAt v (a⁻¹ v)=1 from modAt_finite a⁻¹)
 have u:HasProd (fun v => (modAt v (a v):ℂ)⁻¹) (modulus (q a):ℂ)⁻¹:=by
  simpa [Function.comp_def,map_inv₀] using d.map Complex.ofRealHom Complex.continuous_ofReal
 have j:HasProd (fun v => (W v).scalar) (scalar W):=
  prod_tail (m.regular_tail.mono fun v => (W v).scalar_reg)
 have l:HasProd (fun v => ∫ x,f v x ∂(W v).μ)
   ((modulus (q a):ℂ)⁻¹*(scalar W*conj (scaled W (m.b D/a) y))):=by
  simp only [f,Ray.Wave.four_scale]
  exact u.mul (j.mul ((test_prod W (forget (m.b D/a)*y)).map _ Complex.continuous_conj))
 rw [un,(cmp.integral O_open f ?_ (fun v => (W v).int_four ..) ?_ l).2]
 · simp [NNReal.smul_def,mul_assoc]
 · filter_upwards [m.regular_tail,Standard.phases.tail,a.2,y.2] with v r sm ha hy x hx
   unfold f Ray.Wave.four
   rw [(W v).on_O r (a v*x) ((O v).mul_mem ha.1 hx),one_mul]
   exact sm _ ((O v).mul_mem hx hy)
 · apply (prod_tail ?_).multipliable
   filter_upwards [m.regular_tail,a.2] with v r ha
   simp only [f,Ray.Wave.norm_four]
   simpa only [(W v).g_reg r] using! (W v).regular_g_abs r ha
end fourier
private def sum (x:Classes K):ℂ:=
 ∑' k,test W (forget ((open_q.surjective x).choose*principal K k))
private lemma sum_q (a:Ide K):
  sum W (q a) = ∑' k,test W (forget (a*principal K k)):=by
 let b:=(open_q.surjective (q a)).choose
 have h:q b=q a:=(open_q.surjective (q a)).choose_spec
 obtain ⟨l,e⟩:=(QuotientGroup.eq_iff_div_mem (N:=(principal K).range)).mp h
 rw [← (Equiv.mulLeft l).tsum_eq]
 unfold sum
 refine tsum_congr fun k => ?_
 rw [Equiv.coe_mulLeft,map_mul (principal K),e,← mul_assoc,mul_div_cancel]
private lemma sum_all (a:Ide K) (h:Summable fun k => scaled W a (diag K k)):
  ∑' k,scaled W a (diag K k)=sum W (q a)+test W 0:=by
 classical
 rw [h.tsum_eq_add_tsum_ite 0,add_comm,sum_q]
 congr 1
 · rw [← Units.val_injective.tsum_eq]
   · refine tsum_congr fun k => ?_
     rw [ite_eq_right k.ne_zero,map_mul]
     rfl
   · intro k hk
     by_cases e:k=0
     · exact (hk (ite_eq_left e)).elim
     · exact ⟨Units.mk0 k e,rfl⟩
 · rw [map_zero,scaled,mul_zero]
omit [Places K] in
private lemma countable:Countable K:=(Module.finBasis ℚ K).equivFun.injective.countable
private lemma poisson:
  ∃ C:ℂ, ∀ x:Classes K,
   sum W x+test W 0=C*(modulus x:ℂ)⁻¹*conj (sum W (q (m.b D)/x)+test W 0):=by
 let S:TopologicalSpace.PositiveCompacts (AQ K):=
  ⟨⟨Set.univ,isCompact_univ⟩,by change (interior Set.univ).Nonempty; simp⟩
 let ν:=Measure.addHaarMeasure S
 have:IsProbabilityMeasure ν:=⟨Measure.addHaarMeasure_self (K₀:=S)⟩
 have:Countable K:=countable
 obtain ⟨μ,ha,un⟩ : ∃ μ,Measure.IsAddHaarMeasure μ ∧
   Unfold qa (fun x k => x+diag K k) μ ν:=
  exists_unfold_add ν (diag K).toAddMonoidHom qa open_qa
   (QuotientAddGroup.ker_mk' _).symm diag_discrete
 have rp : ∃ c,0<c∧RP.Compatible μ (fun v => (W v).μ) c:=
  RP.compatible_add (fun v => (O v).toAddSubgroup) μ _ O_open
   ((Place.eventually_cofinite_iff.mpr (.of_forall O_compact)).and
    (m.regular_tail.mono fun v => (W v).μ_reg))
 obtain ⟨c,_,cmp⟩:=rp
 have summ (a):Summable (fun k => ‖scaled W a (diag K k)‖):=by
  simpa only [zero_add] using (un.tsum open_qa (major W cmp a)).1 0
 obtain ⟨T,lift⟩:=dual (K:=K) _ Standard.exact
 refine ⟨c*scalar W,fun x => ?_⟩
 obtain ⟨a,rfl⟩:=open_q.surjective x
 rw [← map_div q (m.b D) a, ← sum_all W a (summ _).of_norm, ← sum_all W _ (summ _).of_norm,
  Complex.conj_tsum, ← tsum_mul_left]
 apply un.poisson open_qa qa_zero T (major W cmp a)
 · simp only [norm_mul,Complex.norm_conj]
   exact (summ _).mul_left _
 · intro k
   simp only [lift]
   rw [four W cmp]
   ring
private def f (x:Classes K):=m.χ x*sum W x
open scoped ComplexOrder in
private lemma f_positive (h:test W 0≠0):
  test W 0=1 ∧ ∀ x, ∃ r:ℝ,0≤r∧f W x=m.χ x*r:=by
 obtain ⟨e,p⟩:=positive W h
 refine ⟨e,fun x => ?_⟩
 obtain ⟨u,v⟩ := Complex.nonneg_iff.mp (show 0 ≤ sum W x from tsum_nonneg (fun _ => p _))
 exact ⟨_,u,congrArg (m.χ x * ·) (Complex.ext rfl v.symm)⟩
private lemma inversion:
  ∃ ε:ℂ, ∀ x:Classes K,
   f W x+m.χ x*test W 0 =
    ε*Complex.exp (-((m.logConductor/2+logSize x:ℝ):ℂ)) *
     conj (f W (q (m.b D)/x)+m.χ (q (m.b D)/x)*test W 0):=by
 obtain ⟨C,h⟩:=poisson W
 let A:ℂ:=((m.logConductor/2:ℝ):ℂ)
 let b:=q (m.b D)
 refine ⟨C*m.χ b*Complex.exp A,fun x => ?_⟩
 let y:=b/x
 have k:m.χ x=m.χ b*conj (m.χ y):=by
  have t:b=x*y:=(mul_div_cancel x b).symm
  rw [t,map_mul,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,m.norm_χ]
  simp
 have u:Complex.exp A*Complex.exp (-(A+logSize x))=(modulus x:ℂ)⁻¹:=by
  rw [← Complex.exp_add,show A + -(A+(logSize x:ℂ)) = -logSize x by ring,Complex.exp_neg,
   ← Complex.ofReal_exp,logSize,Real.exp_log (modulus_pos _)]
 unfold f
 rw [Complex.ofReal_add,mul_assoc (_*m.χ b),u,← mul_add,← mul_add,map_mul,h x,k]
 ring
private def term (s:ℂ) (x:Classes K):=
 Complex.exp (s*((m.logConductor/2+logSize x:ℝ):ℂ))*f W x
variable [MeasurableSpace (Classes K)] [BorelSpace (Classes K)]
 (ν:Measure (Classes K)) [ν.IsHaarMeasure]
omit [MeasurableSpace (Classes K)] [BorelSpace (Classes K)] in
private lemma kernel:(principal K).range=(q (K:=K)).ker:=
 (QuotientGroup.ker_mk' (principal K).range).symm
private lemma mellin:
  ∃ c:ℝ,0<c ∧ ∀ s:ℂ,1<s.re →
   Integrable (term W s) ν ∧ ∫ x,term W s x ∂ν=c*m.completed s:=by
 have:Countable K:=countable
 have:Countable Kˣ:=Units.val_injective.countable
 obtain ⟨μ,ha,un⟩:=exists_unfold_mul ν (principal K) (q (K:=K)) open_q
  kernel principal_discrete
 obtain ⟨c,p,cmp⟩:=RP.compatible_mul U μ (fun v => (W v).ν) U_open
  ((Place.eventually_cofinite_iff.mpr (.of_forall U_compact)).and
   (m.regular_tail.mono fun v => (W v).ν_reg))
 refine ⟨c,p,fun s hs => ?_⟩
 let g v:=m.melland v (W v).f s
 have tail : ∀ᶠ v in cofinite, ∀ x∈U v,g v x=1:=by
  filter_upwards [m.weight_tail,regular W] with v h j x hx
  rw [show g v x=m.weight v s x*(W v).f x from rfl,h _ _ hx,j _ hx.1,one_mul]
 have abs:Multipliable (fun v => ∫ x, ‖g v x‖ ∂(W v).ν):=by
  have r:1<(s.re:ℂ).re:=hs
  refine prod_change (((1:Ray K).hasProd r).map normHom continuous_norm)
   (norm_ne_zero_iff.mpr (Ray.unscaled_ne _ r)) ?_
  exact m.regular_tail.mono fun v h => (W v).abs_reg h s hs
 have prod:HasProd (fun v => ∫ x,g v x ∂(W v).ν) (m.unscaled s):=by
  simpa only [g,fun v => ((W v).mellin s hs).2] using m.hasProd hs
 obtain ⟨int,eq⟩:=cmp.integral U_open g tail (fun v => ((W v).mellin s hs).1) abs prod
 obtain ⟨F,iF,eF,jF⟩:=(un _ int).2
 have fac (a:Ide K):
   ∏ᶠ v,g v (a v)=Complex.exp (s*logSize (q a))*m.χ (q a)*test W (forget a):=by
  rw [← m.weight_prod]
  have fs : ∀ᶠ v in cofinite,m.weight v s (a v)=1:=by
   filter_upwards [m.weight_tail,a.2] with v h ha; exact h _ _ ha
  exact finprod_mul_distrib (show Function.HasFiniteMulSupport _ from fs)
   (show Function.HasFiniteMulSupport _ from test_tail W (forget a))
 have fac2:term W s=fun x => Complex.exp (s*m.logConductor/2)*F x:=by
  funext x; obtain ⟨a,rfl⟩:=open_q.surjective x
  have pr (k):q (a*principal K k)=q a:=by rw [map_mul,q_one]; exact mul_one (q a)
  simp_rw [eF,fac,pr]
  rw [term,f,sum_q,tsum_mul_left,Complex.ofReal_add,Complex.ofReal_div,
   Complex.ofReal_ofNat,mul_add, ← mul_div_assoc,Complex.exp_add]
  ring
 rw [fac2,integral_const_mul, ← jF,eq,Ray.completed,NNReal.smul_def,Complex.real_smul]
 exact ⟨iF.const_mul _,by ring⟩
omit [MeasurableSpace (Classes K)] [BorelSpace (Classes K)] in
private lemma hasWave (m:Ray K) (D:Standard.Differentials K) (v:Place K):
  Nonempty (m.Wave D v):=by
 cases v with
 | finite w =>
   borelize w.Completion w.Completionˣ
   exact Ray.FiniteTest.exists_wave m w D
 | infinite w =>
   borelize w.Completion w.Completionˣ
   exact Ray.ArchTest.exists_wave w m D
lemma theta (m:Ray K):
  ∃ (T:Theta ν) (c:ℝ),0<c∧T.χ=m.χ∧T.L=logSize ∧
   ∀ s:ℂ,1<s.re → T.value s=c*m.completed s:=by
 let D:Standard.Differentials K:=Classical.arbitrary _
 let W v:=Classical.choice (hasWave m D v)
 obtain ⟨ε,inv⟩:=inversion W
 obtain ⟨c,p,int⟩:=mellin W ν
 refine ⟨⟨logSize,m.logConductor/2,m.χ,f W,test W 0,q (m.b D),ε,
  logSize_mul,logSize_cont,logSize_surj,by rw [m.size_b]; ring,m.finite,
  test_trivial W,f_positive W,inv,fun s h => (int s h).1,?_⟩,
  c,p,rfl,rfl,fun s h => (int s h).2⟩
 change ∫ x,term W 2 x ∂ν≠0
 have hs:1<(2:ℂ).re:=by norm_num
 rw [(int 2 hs).2]
 exact mul_ne_zero (by exact_mod_cast p.ne')
  (mul_ne_zero (Complex.exp_ne_zero _) (m.unscaled_ne hs))
end Global
lemma compact_kernel:IsCompact {x:Classes K | logSize x=0}:=by
 borelize (Classes K)
 let ν:=Measure.haar (G:=Classes K)
 obtain ⟨T,c,p,h,l,_⟩:=Global.theta (K:=K) ν (1:Ray K)
 rw [← l]
 exact T.compact_kernel h
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter MeasureTheory Common
open scoped ComplexConjugate
namespace Ray
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma continuation (m:Ray K) : ∃ f,m.Continued f:=by
 borelize (Classes K)
 let ν:=Measure.haar (G:=Classes K)
 obtain ⟨T,c,p,h,_,v⟩:=Global.theta ν m
 let d (z:ℂ):=(z*(z-1))^m.pole
 have rr : ∃ r:ℝ,(m.χ=1 → 0<r)∧(m.χ≠1 → r=0) ∧
   ∀ s:ℂ,1<s.re → d s*T.value s=d s*T.entire s+r:=by
  by_cases e:m.χ=1
  · obtain ⟨r,u,g⟩:=T.value_trivial (h.trans e)
    refine ⟨_,fun _ => u,fun n => (n e).elim,fun s hs => ?_⟩
    have nz:s*(s-1)≠0:=mul_ne_zero (by rintro rfl; norm_num at hs)
     (sub_ne_zero.mpr (by rintro rfl; simp at hs))
    unfold d pole; rw [ite_eq_left e,pow_one,g s hs,mul_add,mul_div_cancel₀ _ nz]
  · exact ⟨0,fun j => (e j).elim,fun _ => rfl,
     fun s hs => by rw [T.value_nontrivial (by rwa [h]) s hs]; simp⟩
 obtain ⟨r,rt,rz,re⟩:=rr
 let f z:=(c:ℂ)⁻¹*(d z*T.entire z+r)
 have right (s:ℂ) (hs:1<s.re):f s=d s*m.completed s:=by
  unfold f
  rw [← re s hs,v s hs,mul_left_comm (d s),inv_mul_cancel_left₀ (by exact_mod_cast p.ne')]
 have triv (j:m.χ=1):T.ε=1:=T.ε_triv (h.trans j)
 have fe (z):T.ε*conj (f (1-conj z))=f z:=by
  have rs:T.ε*r=(r:ℂ):=by
   by_cases e:m.χ=1
   · rw [triv e,one_mul]
   · simp [rz e]
  have ds:conj (d (1-conj z))=d z:=by
   simp [d]; ring
  unfold f
  rw [map_mul,map_inv₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,ds,
   mul_left_comm,mul_add T.ε,mul_left_comm T.ε,T.entire_fe,rs]
 refine ⟨f,right,?_,?_,?_,
  T.ε⁻¹,by rw [norm_inv,T.norm_ε,inv_one],fun j => by rw [triv j,inv_one],?_⟩
 · intro j
   simp [f,d,pole,j,p.ne',(rt j).ne']
 · unfold f d
   have:=T.diff_entire
   fun_prop
 · obtain ⟨a,g⟩:=T.bound_entire
   let b:=max 1 a
   have hb:0<b:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
   have hci:0 < ‖(c:ℂ)⁻¹‖ := by simp [p.ne']
   refine ⟨‖(c:ℂ)⁻¹‖ * (b + ‖(r:ℂ)‖),by positivity,fun z hz => ?_⟩
   have hd : ‖d z‖ ≤ (1 + ‖z‖)^2:=by
    unfold d pole
    split
    · rw [pow_one,norm_mul,sq]
      gcongr
      · linarith
      · exact (norm_sub_le ..).trans (by rw [norm_one,add_comm])
    · rw [pow_zero,norm_one]
      exact one_le_pow₀ (by linarith [norm_nonneg z])
   unfold f
   rw [norm_mul,mul_assoc]
   refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans ?_) (norm_nonneg _)
   rw [norm_mul,add_mul]
   refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by
    linarith [norm_nonneg z])))
   rw [mul_comm]
   exact mul_le_mul ((g z hz.1 hz.2).trans (le_max_right ..)) hd (norm_nonneg _) hb.le
 · intro z
   exact (eq_inv_mul_iff_mul_eq₀ (norm_pos_iff.mp (by rw [T.norm_ε]; simp))).mpr (fe z)
end Ray
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Multiplicative
namespace Peak
variable {G I X:Type} [Group G] [MulAction G I] [Fintype I] [CommGroup X]
private lemma lattice [Fintype G] (a:Act G X) (L:I → X →* Multiplicative ℝ)
  (fin : ∀ R:I → ℝ,{x | ∀ i, |(L i x).toAdd| ≤ R i}.Finite)
  (eqv : ∀ i g x,L i (a g x)=L (g⁻¹•i) x)
  (high : ∀ i, ∃ x,Fintype.card I<(L i x).toAdd ∧ ∀ j,j≠i → |(L j x).toAdd| ≤ 1):
  ∃ e:(I → Multiplicative ℤ) →* X,Function.Injective e∧e.range.index≠0 ∧
   ∀ g y,e (fun i => y (g⁻¹•i))=a g (e y):=by
 classical
 choose f hf using high
 let v i := ∏ g,a g (f (g⁻¹•i))
 have perm (i) (g):v (g•i)=a g (v i):=by
  unfold v
  rw [map_prod, ← Equiv.prod_comp (Equiv.mulLeft g)]
  refine Finset.prod_congr rfl (fun h _ => ?_)
  simp [mul_smul]
 let A:Matrix I I ℝ:=Matrix.of fun i j => (L i (v j)).toAdd
 have entry (i j):A i j = ∑ g:G,(L (g⁻¹•i) (f (g⁻¹•j))).toAdd:=by
  simp [A,v,map_prod,eqv]
 have u:IsUnit A:=by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  apply det_ne_zero_of_sum_col_lt_diag
  intro k
  have b:Fintype.card I*(Fintype.card G:ℝ) < ‖A k k‖ := by
   rw [entry,Real.norm_eq_abs,mul_comm]
   apply lt_of_lt_of_le _ (le_abs_self _)
   simpa using (Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
    (fun (g:G) _ => (hf (g⁻¹•k)).1))
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (Fintype.card G:ℝ) ?_ |>.trans ?_) b
  · intro i hi; rw [entry]
    rw [show (Fintype.card G:ℝ) = ∑ _:G,(1:ℝ) by simp]
    exact norm_sum_le_of_le _ (fun g _ => (hf _).2 _ ((MulAction.injective (g⁻¹)).ne (Finset.mem_erase.mp hi).1))
  · rw [nsmul_eq_mul]
    gcongr
    exact Finset.card_le_univ _
 let e:(I → Multiplicative ℤ) →* X:=
  { toFun:=fun y => ∏ i,v i^(y i).toAdd
    map_one':=by simp
    map_mul':=by simp [zpow_add,Finset.prod_mul_distrib] }
 let c (y:I → Multiplicative ℤ) (i):ℝ:=(y i).toAdd
 have mat y i:A.mulVec (c y) i=(L i (e y)).toAdd:=by
  simp [Matrix.mulVec,dotProduct,e,A,c,map_prod,mul_comm]
 refine ⟨e,?_,?_,?_⟩
 · intro y z h
   have b:c y=c z:=Matrix.mulVec_injective_of_isUnit u
    (by ext i; rw [mat,mat,h])
   exact funext fun i => toAdd.injective (Int.cast_injective (α:=ℝ) (congrFun b i))
 · refine @Subgroup.index_ne_zero_of_finite _ _ _ ?_
   refine Set.finite_univ_iff.mp (((fin (fun i => ∑ j, |A i j|)).image
    (QuotientGroup.mk (s:=e.range))).subset fun t _ => ?_)
   obtain ⟨x,rfl⟩:=QuotientGroup.mk_surjective t
   obtain ⟨r,eq⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr u (fun i => (L i x).toAdd)
   let y i:=ofAdd ⌊r i⌋
   refine ⟨x/e y,fun i => ?_,Eq.symm (QuotientGroup.eq_iff_div_mem.mpr (by
    rw [div_div_cancel]; exact ⟨_,rfl⟩))⟩
   rw [map_div,toAdd_div, ← mat,← congrFun eq i,← Pi.sub_apply, ← A.mulVec_sub]
   refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
   rw [abs_mul]
   exact mul_le_of_le_one_right (abs_nonneg _)
    (show |Int.fract (r j)| ≤ 1 by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le)
 · intro g y
   simp only [e,MonoidHom.coe_mk,OneHom.coe_mk,map_prod]
   rw [← Equiv.prod_comp (MulAction.toPerm g)]
   simp [perm]
end Peak
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma size_div (x y:Classes K):logSize (x/y)=logSize x-logSize y:=
 eq_sub_of_add_eq ((logSize_mul _ _).symm.trans (by rw [div_mul_cancel]))
lemma compact_slab (a b:ℝ):
  IsCompact {x:Classes K | logSize x∈Set.Icc a b}:=by
 let w:IPlace K:=Classical.arbitrary _
 let f (t:ℝ):w.Completionˣ:=Units.mk0
  (algebraMap ℝ _ (Real.exp (t/w.localDegree))) ((map_ne_zero _).mpr (Real.exp_pos _).ne')
 have cf:Continuous f:=Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  ((continuous_algebraMap ℝ _).comp
   (continuous_id'.div_const _).rexp)
 let g t:=q (inject (.infinite w) (f t))
 have cg:Continuous g:=open_q.continuous.comp ((continuous_inject _).comp cf)
 have eq (t):logSize (g t)=t:=by
  unfold g; rw [logSize,modulus_inject]
  change Real.log (‖(f t:w.Completion)‖ ^ w.localDegree)=t
  rw [Real.log_pow]
  dsimp [f]
  rw [norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,mul_div_cancel₀]
  exact_mod_cast w.localDegree_pos.ne'
 apply ((compact_kernel (K:=K)).mul (isCompact_Icc (a:=a) (b:=b) |>.image cg)).of_isClosed_subset
  (isClosed_Icc.preimage logSize_cont)
 intro x hx
 exact ⟨x/g (logSize x),by simp [size_div,eq],_,⟨_,hx,rfl⟩,div_mul_cancel ..⟩
lemma into_slab {a:Classes K} (p:0<logSize a) (x:Classes K):
  ∃ z:ℤ,logSize (x/a^z)∈Set.Icc 0 (logSize a):=by
 refine ⟨⌊logSize x/logSize a⌋, ?_⟩
 rw [size_div]
 have e (z:ℤ):logSize (a^z)=z*logSize a:=by
  rw [logSize,map_zpow,Real.log_zpow]; rfl
 rw [e]
 constructor
 · exact sub_nonneg.mpr ((le_div_iff₀ p).mp (Int.floor_le _))
 · linarith [(div_lt_iff₀ p).mp (Int.lt_floor_add_one (logSize x/logSize a))]
lemma recurrent {a:Classes K} (p:0<logSize a) (x:Classes K)
  {V:Set (Classes K)} (h:V∈𝓝 1):
  ∃ (n:ℕ) (z:ℤ),0<n∧x^n/a^z∈V:=by
 choose f hf using fun n:ℕ => into_slab p (x^n)
 obtain ⟨y,_,φ,s,t⟩:=(compact_slab (K:=K) 0 (logSize a)).tendsto_subseq hf
 have t':=(t.comp (tendsto_add_atTop_nat 1)).div' t
 rw [div_self'] at t'
 obtain ⟨n,hn⟩:=(t'.eventually (show ∀ᶠ z in 𝓝 1,z∈V from h)).exists
 have pos:φ n<φ (n+1):=s n.lt_succ_self
 refine ⟨_,f (φ (n+1))-f (φ n),Nat.sub_pos_of_lt pos, ?_⟩
 rw [zpow_sub,pow_sub _ pos.le, ← div_eq_mul_inv, ← div_eq_mul_inv]
 erw [div_div_div_comm (x^_) (x^_) (a^_) (a^_)]
 exact hn
def restricted (S:Set (Place K)):Subgroup (Ide K) where
 carrier:={x | ∀ v∉S,x v∈U v}
 one_mem' _ _:=(U _).one_mem
 mul_mem' h g _ v:=(U _).mul_mem (h _ v) (g _ v)
 inv_mem' h _ v:=(U _).inv_mem (h _ v)
lemma restricted_mono {S T:Set (Place K)} (h:S⊆T):restricted S≤restricted T:=
 fun _ hx v hv => hx v (mt (@h _) hv)
lemma inject_restricted {S:Set (Place K)} {v} (hv:v∈S) (x):
  inject v x∈restricted S:=by
 intro w hw
 rw [inject_ne _ _ _ (by rintro rfl; contradiction)]
 exact (U _).one_mem
lemma restricted_open (S:Set (Place K)):IsOpen (restricted S:Set (Ide K)):=
 isOpen_forall_imp_mem U_open
def units (S:Set (Place K)):Subgroup Kˣ:=(restricted S).comap (principal K)
def logAt (v:Place K):Ide K →* Multiplicative ℝ where
 toFun x:=ofAdd (Real.log ‖(x v:v.Completion)‖)
 map_one':=by simp
 map_mul' x y:=by
  change ofAdd (Real.log ‖↑(x v)*(y v:v.Completion)‖)=_
  rw [norm_mul,Real.log_mul (by simp) (by simp)]
  rfl
lemma logAt_cont (v:Place K):Continuous (fun x => (logAt v x).toAdd):=
 (Units.continuous_val.comp (RestrictedProduct.continuous_eval v)).norm.log (fun x => by simp)
def scaleLocal : ∀ v:Place K,v.Completionˣ
 | .finite _ => 1
 | .infinite v => Units.mk0 (algebraMap ℝ _ 2) ((map_ne_zero _).mpr (by norm_num))
def scale (K:Type) [Field K] [NumberField K] [Places K]:Ide K:=
 ⟨scaleLocal,Place.eventually_cofinite_iff.mpr (.of_forall fun _ => (U _).one_mem)⟩
lemma scale_in (S:Set (Place K)):scale K∈restricted S:=by
 rintro (v|v) _
 · exact (U _).one_mem
 · exact U_infinite ..
lemma scale_pos:0<logSize (q (scale K)):=by
 unfold logSize
 rw [modulus_q,Place.finprod_split _ (modAt_finite _),
  finprod_eq_one_of_forall_eq_one (fun _ => show modAt (.finite _) ((scale K) _)=_ from map_one _),
  one_mul]
 let:=Fintype.ofFinite (IPlace K)
 rw [finprod_eq_prod_of_fintype]
 rw [Real.log_prod (fun _ _ => (modAt_pos _ _).ne')]
 refine Finset.sum_pos (fun v _ => Real.log_pos ?_) Finset.univ_nonempty
 change 1 < ‖algebraMap ℝ v.Completion 2‖ ^ v.localDegree
 rw [norm_algebraMap']
 exact one_lt_pow₀ (by norm_num) v.localDegree_pos.ne'
variable (S:Set (Place K))
def extend:(units S×Multiplicative ℤ) →* Ide K where
 toFun x:=principal K x.1*scale K ^ x.2.toAdd
 map_one':=by simp
 map_mul':=by intros; simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,map_mul,
  toAdd_mul,zpow_add]; exact mul_mul_mul_comm ..
lemma extend_in (x):extend S x∈restricted S:=
 (restricted S).mul_mem x.1.property ((restricted S).zpow_mem (scale_in S) _)
lemma extend_discrete:
  ∃ V∈𝓝 1, ∀ x,extend S x∈V → x=1:=by
 let f (x:Ide K) := |logSize (q x)|
 have c:Continuous f:=(logSize_cont.comp open_q.continuous).abs
 have e:f 1=0:=by unfold f logSize; rw [map_one,map_one,Real.log_one,abs_zero]
 obtain ⟨B,hb,h⟩:=principal_discrete (K:=K)
 have r:0<logSize (q (scale K)):=scale_pos
 refine ⟨_,inter_mem hb (c.continuousAt (gt_mem_nhds (e.trans_lt r))), ?_⟩
 rintro ⟨x,z⟩ ⟨hx,hz⟩
 change principal K x*scale K ^ z.toAdd∈B at hx
 change |logSize (q (principal K x*scale K ^ z.toAdd))| < _ at hz
 rw [map_mul,q_one] at hz
 erw [one_mul (q (scale K ^ z.toAdd)),map_zpow] at hz
 unfold logSize at hz r
 rw [map_zpow,Real.log_zpow,abs_mul,abs_of_pos r] at hz
 have b : |z.toAdd| < 1:=by
  have : |(z.toAdd:ℝ)| < 1:=lt_of_mul_lt_mul_right (by rw [one_mul]; exact hz) r.le
  exact_mod_cast this
 have vz:z.toAdd=0:=by rw [abs_lt] at b; omega
 rw [vz,zpow_zero,mul_one] at hx
 exact Prod.ext (Subtype.ext (h _ hx)) (toAdd.injective vz)
lemma extend_compact {B} (h:IsCompact B):(extend S ⁻¹' B).Finite:=by
 by_contra inf
 let j:=Set.Infinite.natEmbedding _ inf
 obtain ⟨y,_,φ,s,t⟩:=h.tendsto_subseq (x:=fun n => extend S (j n)) (fun n => (j n).property)
 obtain ⟨V,v,g⟩:=extend_discrete S
 have t':=(t.comp (tendsto_add_atTop_nat 1)).div' t
 rw [div_self'] at t'
 obtain ⟨n,hn⟩:=(t'.eventually (show ∀ᶠ x in 𝓝 1,x∈V from v)).exists
 exact (s n.lt_succ_self).ne' (j.injective (Subtype.ext (div_eq_one.mp (g _ (by rw [map_div]; exact hn)))))
lemma extend_fin (s:S.Finite) (all : ∀ v,Place.infinite v∈S) (R:S → ℝ):
  {x | ∀ i:S, |(logAt i.1 (extend S x)).toAdd| ≤ R i}.Finite:=by
 classical
 let B (v:Place K):Set v.Completionˣ:=
  if h:v∈S then
   {x | ‖(x:v.Completion)‖ ∈ Set.Icc (Real.exp (-R ⟨v,h⟩)) (Real.exp (R ⟨v,h⟩))}
  else U v
 have c:IsCompact (RP.box B:Set (Ide K)):=by
  apply RP.isCompact_box U_open
  · intro v; unfold B; split
    · exact compact_annulus _ (Real.exp_pos _) _
    · rename_i h; cases v with
      | finite _ => exact U_compact _
      | infinite _ => exact (h (all _)).elim
  · filter_upwards [s.compl_mem_cofinite] with v hv
    unfold B; rw [dite_eq_right hv]
 refine (extend_compact S c).subset (fun x hx v => ?_)
 unfold B; split
 · rename_i h
   rw [Set.mem_ofPred,Set.mem_Icc, ← Real.le_log_iff_exp_le (by simp),
    ← Real.log_le_iff_le_exp (by simp)]
   exact abs_le.mp (hx ⟨v,h⟩)
 · exact extend_in S x v ‹_›
lemma extend_high [Fintype S] (i:S):
  ∃ x,Fintype.card S<(logAt i.1 (extend S x)).toAdd ∧
   ∀ j:S,j≠i → |(logAt j.1 (extend S x)).toAdd| ≤ 1:=by
 let V:={y | y∈restricted S ∧ ∀ j:S, |(logAt j.1 y).toAdd| < 1}
 have v:V∈𝓝 1:=by
  change ∀ᶠ y in 𝓝 1,y∈restricted S∧_
  refine Eventually.and ((restricted_open S).mem_nhds (restricted S).one_mem)
   (eventually_all.mpr fun j => ?_)
  exact (logAt_cont _).abs.continuousAt (gt_mem_nhds (by simp; exact zero_lt_one))
 have w:q '' V∈𝓝 1:=by
  simpa using open_q.isOpenMap.image_mem_nhds v
 obtain ⟨a,r⟩:=NormedField.exists_lt_norm i.1.Completion (Real.exp (Fintype.card S+1))
 have p:=(Real.exp_pos _).trans r
 let b:=Units.mk0 a (norm_pos_iff.mp p)
 let t:=inject i.1 b
 obtain ⟨n,z,hn,y,⟨hy,g⟩,e⟩:=recurrent (scale_pos (K:=K)) (q t) w
 have u:q (t^n/y)=q (scale K ^ z):=by
  erw [map_div q (t^n) y,map_pow,map_zpow,e]
  exact div_div_cancel (q t^n) (q (scale K)^z)
 obtain ⟨k,hk⟩:=(QuotientGroup.eq_iff_div_mem (N:=(principal K).range)).mp u
 have hk':k∈units S:=by
  change principal K k∈restricted S
  rw [hk]
  exact (restricted S).div_mem ((restricted S).div_mem
   ((restricted S).pow_mem (inject_restricted i.property b) _) hy)
   ((restricted S).zpow_mem (scale_in S) _)
 let x:units S×Multiplicative ℤ:=(⟨k,hk'⟩,ofAdd z)
 have log (j):
   (logAt j (extend S x)).toAdd=n*(logAt j t).toAdd-(logAt j y).toAdd:=by
  rw [show extend S x=principal K k*scale K ^ z from rfl,hk,div_mul_cancel,map_div,map_pow]
  simp
 refine ⟨x,?_,fun j h => ?_⟩
 · have l:Fintype.card S+1<(logAt i.1 t).toAdd:=by
    change _<Real.log ‖(inject i.1 b i.1:i.1.Completion)‖
    rw [inject_same]
    exact (Real.lt_log_iff_exp_lt p).mpr r
   have:(1:ℝ)≤n:=by exact_mod_cast hn
   rw [log]
   nlinarith [(abs_lt.mp (g i)).2]
 · have l:(logAt j.1 t).toAdd=0:=by
    change Real.log ‖(inject i.1 b j.1:j.1.Completion)‖ = 0
    rw [inject_ne _ _ _ (fun e => h (Subtype.ext e)),Units.val_one,norm_one,Real.log_one]
   rw [log,l,mul_zero,zero_sub,abs_neg]
   exact (g j).le
lemma mem_units (all : ∀ v,Place.infinite v∈S) (x):
  x∈units S ↔ ∀ v∉S,v.abs (x:K)=1:=by
 refine forall_congr' fun v => forall_congr' fun h => ?_
 cases v with
 | finite v => exact U_finite ..
 | infinite v => exact (h (all _)).elim
section equivariance
variable (k:Type) [Field k] [NumberField k] [Algebra k K]
structure Good:Prop where
 fin:S.Finite
 all : ∀ v,Place.infinite v∈S
 stable : ∀ (g:Gal(K/k)), ∀ v∈S,g•v∈S
variable {S k}
abbrev Good.action (h:Good S k):MulAction Gal(K/k) S where
 smul g v:=⟨_,h.stable g _ v.property⟩
 one_smul _:=Subtype.ext (one_smul ..)
 mul_smul _ _ _:=Subtype.ext (mul_smul ..)
omit [NumberField k] in
lemma abs_act (g:Gal(K/k)) (v:Place K) (x:Kˣ):
  v.abs (↑(g•x))=(g⁻¹•v).abs x:=(Place.abs_smul v g⁻¹ x).symm
def Good.unitAct (h:Good S k):Act Gal(K/k) (units S):=
 Act.sub (MulDistribMulAction.toMonoidEnd _ _) _ (by
  intro g x hx
  refine (mem_units S h.all (g•x)).mpr (fun v hv => ?_)
  rw [abs_act]
  exact (mem_units S h.all x).mp hx _ (fun e => hv (by simpa using h.stable g _ e)))
private lemma scale_inf (v:IPlace K):
  logAt (.infinite v) (scale K)=ofAdd (Real.log ‖(2:ℝ)‖):=by
 change ofAdd (Real.log ‖algebraMap ℝ v.Completion 2‖)=_
 rw [norm_algebraMap']
lemma Good.lattice (h:Good S k):
  letI:=h.action
  ∃ e:(S → Multiplicative ℤ) →* units S×Multiplicative ℤ,
   Function.Injective e∧e.range.index≠0 ∧
   ∀ (g:Gal(K/k)) y,e (fun i => y (g⁻¹•i)) =
    (Act.prod h.unitAct (Act.trivial _ _)) g (e y):=by
 let:=h.action
 let:=h.fin.fintype
 refine Peak.lattice _ (fun i => (logAt i.1).comp (extend S)) (extend_fin S h.fin h.all)
  ?_ (extend_high S)
 rintro ⟨v,hv⟩ g ⟨x,z⟩
 change logAt v (principal K (g•x.val)*scale K ^ z.toAdd) =
  logAt (g⁻¹•v) (principal K x.val*scale K ^ z.toAdd)
 have p:logAt v (principal K (g•x.val))=logAt (g⁻¹•v) (principal K x.val):=
  congrArg (fun r => ofAdd (Real.log r)) (abs_act g v x.val)
 have s:logAt v (scale K)=logAt (g⁻¹•v) (scale K):=by
  cases v with
  | finite v =>
    change ofAdd (Real.log ‖(1:v.Completion)‖) =
     ofAdd (Real.log ‖(1:(g⁻¹•v).Completion)‖); rw [norm_one,norm_one]
  | infinite v => rw [Place.smul_infinite,scale_inf,scale_inf]
 rw [map_mul,map_mul,map_zpow,map_zpow,p,s]
end equivariance
def Clears:Prop := ∀ x:Ide K, ∃ k,x/principal K k∈restricted S
lemma Clears.mono {S T:Set (Place K)} (c:Clears S) (h:S⊆T):Clears T:=by
 intro x; obtain ⟨k,hk⟩:=c x
 exact ⟨k,restricted_mono h hk⟩
lemma clears_exists : ∃ S:Set (Place K),S.Finite∧Clears S:=by
 classical
 let V (T:Finset (Place K)):=q '' (restricted (T:Set (Place K)):Set (Ide K))
 have c : ∀ x, ∃ T,x∈V T:=by
  intro x; obtain ⟨x,rfl⟩:=open_q.surjective x
  have fs:{v | x v∉U v}.Finite:=x.2
  exact ⟨fs.toFinset,x,fun v hv => by_contra fun h => hv (fs.mem_toFinset.mpr h),rfl⟩
 have m:Monotone V:=fun _ _ h => Set.image_mono (restricted_mono h)
 obtain ⟨T,h⟩:=(compact_slab 0 (logSize (q (scale K)))).elim_directed_cover V
  (fun _ => open_q.isOpenMap _ (restricted_open _))
  (fun x _ => Set.mem_iUnion.mpr (c x)) m.directed_le
 refine ⟨_,T.finite_toSet,fun x => ?_⟩
 obtain ⟨z,hz⟩:=into_slab scale_pos (q x)
 obtain ⟨y,hy,e⟩:=h hz
 have d:q x=q (y*scale K ^ z):=by
  rw [map_mul,map_zpow,e]
  exact (div_mul_cancel ..).symm
 obtain ⟨k,hk⟩:=(QuotientGroup.eq_iff_div_mem (N:=(principal K).range)).mp d
 refine ⟨k,?_⟩
 rw [hk,div_div_cancel]
 exact (restricted _).mul_mem hy ((restricted _).zpow_mem (scale_in _) _)
end CurveBSD.BSD.CFT
end
namespace CurveBSD.BSD
section
open scoped PlaceNorm
open NumberField GalAbs
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
namespace IPlace
variable (v:IPlace K)
def localConj:GalAbs v.Completion:=
 conjAt v.Completion v.toComplex.toRingHom
def conj:GalAbs K:=v.loc v.localConj
lemma localConj_sq:v.localConj^2=1:=conjAt_sq _ _
lemma conj_sq:v.conj^2=1:=by
 rw [conj, ← map_pow,localConj_sq,map_one]
lemma local_eq_or (σ:GalAbs v.Completion):σ=1∨σ=v.localConj:=by
 rw [localConj, ← smul_mk_eq_mk_iff]
 ext x
 rw [InfinitePlace.smul_apply]
 exact norm_algHom σ.symm.toAlgHom x
lemma conj_mem_decomp:v.conj∈v.decomp:=⟨_,rfl⟩
lemma decomp_pair {σ:GalAbs K}:
  σ∈v.decomp ↔ σ=1∨σ=v.conj:=by
 constructor
 · rintro ⟨σ,rfl⟩
   rcases v.local_eq_or σ with rfl | rfl
   · exact .inl (map_one _)
   · exact .inr rfl
 · rintro (rfl | rfl)
   · exact v.decomp.one_mem
   · exact v.conj_mem_decomp
lemma isConj_localConj (h:v.IsReal):
  ComplexEmbedding.IsConj v.toComplex.toRingHom v.localConj:=
 isConj_conjAt (v.isReal_iff_complexCompletion.mp h)
lemma localConj_spec (h:v.IsReal) (x):
  v.toComplex (v.localConj x)=star (v.toComplex x):=
 (RingHom.congr_fun (v.isConj_localConj h) x).symm
lemma conj_spec (h:v.IsReal) (x):
  v.complexClosure (v.conj x)=star (v.complexClosure x):=by
 rw [complexClosure_apply,conj,loc_apply,v.localConj_spec h,
  complexClosure_apply]
lemma localConj_eq_one_iff:v.localConj=1 ↔ ¬v.IsReal:=by
 refine ⟨fun e h => ?_,fun h =>
  conjAt_of_not_real (v.isReal_iff_complexCompletion.not.mp h)⟩
 have hc:=v.localConj_spec h (v.toComplex.symm Complex.I)
 rw [e,AlgEquiv.one_apply,AlgEquiv.apply_symm_apply] at hc
 have:=congrArg Complex.im hc
 norm_num at this
lemma conj_eq_one_iff:v.conj=1 ↔ ¬v.IsReal:=by
 rw [conj, ← map_one v.loc,v.loc_injective.eq_iff,localConj_eq_one_iff]
lemma ratInf_conj:ratInf.conj=qbarConj:=
 AlgEquiv.ext fun x => qbarComplex.injective
  ((ratInf.conj_spec ratInf.isReal_rat x).trans (qbarComplex_qbarConj x).symm)
instance:FiniteDimensional v.Completion (AlgebraicClosure v.Completion):=
 have:FiniteDimensional ℝ (AlgebraicClosure v.Completion):=
  .of_injective v.toComplex.toLinearMap v.toComplex.injective
 FiniteDimensional.right ℝ _ _
instance:FiniteDimensional ℝ (AlgebraicClosure ℝ):=by
 change FiniteDimensional ratInf.Completion (AlgebraicClosure ratInf.Completion)
 infer_instance
lemma card_two (h:v.IsReal):Nat.card (GalAbs v.Completion)=2:=
 Nat.card_eq_two_iff.mpr ⟨1,v.localConj,
  fun e => v.localConj_eq_one_iff.mp e.symm h,
  Set.eq_univ_of_forall v.local_eq_or⟩
lemma subsingleton_gal (h : ¬v.IsReal):Subsingleton (GalAbs v.Completion):=by
 have e σ:σ=(1:GalAbs v.Completion):=
  (v.local_eq_or σ).elim id fun hσ => hσ.trans (v.localConj_eq_one_iff.mpr h)
 exact ⟨fun σ τ => (e σ).trans (e τ).symm⟩
end IPlace
namespace Place
variable (K)
omit [NumberField K] [Places K]
def decompOver (w:Place L):Subgroup Gal(L/K):=
 MulAction.stabilizer Gal(L/K) w
lemma decompOver_fin (w:FPlace L):
  (finite w).decompOver K=w.decompOver K:=
 (w.decompOver_eq_stabilizer K).symm
variable {K}
lemma mem_decompOver {w:Place L} {σ:Gal(L/K)}:
  σ∈w.decompOver K ↔ σ•w=w:=Iff.rfl
end Place
namespace IPlace
variable (K)
omit [NumberField K] [Places K]
abbrev decompOver (w:IPlace L):=(Place.infinite w).decompOver K
variable {K}
lemma mem_decompOver {w:IPlace L} {σ:Gal(L/K)}:
  σ∈w.decompOver K ↔ σ•w=w:=
 Place.mem_decompOver.trans (iff_of_eq (Place.infinite.injEq _ _))
lemma decompOver_pair {w:IPlace L} {σ:Gal(L/K)}:
  σ∈w.decompOver K ↔ σ=1∨σ=w.conjOver K:=
 mem_decompOver.trans smul_eq_iff
end IPlace
namespace Place.IsCompletionTower
variable {v:Place K} {w:Place L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
def extendAut (σ:w.decompOver K):Gal(w.Completion/v.Completion):=
 let e:=w.autCompletionTo σ.val σ.property
 { e with
   commutes':=congrFun (v.dense.equalizer
    ((w.isometry_autCompletionTo _ _).continuous.comp (continuous_algebraMap _ _))
    (continuous_algebraMap _ _)
    (funext fun x => by
     simp only [Function.comp_apply,h.comm]
     exact (w.autCompletionTo_algebraMap _ _ _).trans
      (congrArg _ (σ.val.commutes x)))) }
lemma extendAut_apply (σ:w.decompOver K) (x):
  h.extendAut σ (algebraMap L _ x)=algebraMap L _ (σ.val x):=
 w.autCompletionTo_algebraMap _ _ _
lemma completionAut_ext (σ τ:Gal(w.Completion/v.Completion))
  (e : ∀ x,σ (algebraMap L _ x)=τ (algebraMap L _ x)):
  σ=τ:=by
 have:=h.finiteDimensional
 have hc (g:Gal(w.Completion/v.Completion)):Continuous g:=
  g.toLinearMap.continuous_of_finiteDimensional
 exact DFunLike.coe_injective (w.dense.equalizer (hc _) (hc _) (funext e))
lemma extendAut_mul (σ τ:w.decompOver K):
  h.extendAut (σ*τ)=h.extendAut σ*h.extendAut τ:=
 h.completionAut_ext _ _ fun x => by
  rw [extendAut_apply,AlgEquiv.mul_apply,extendAut_apply,extendAut_apply]
  rfl
lemma extendAut_injective:Function.Injective h.extendAut:=by
 intro σ τ e
 refine Subtype.ext (AlgEquiv.ext fun x => (algebraMap L w.Completion).injective ?_)
 rw [← h.extendAut_apply, ← h.extendAut_apply,e]
variable [IsGalois K L]
lemma card_decompOver:
  Nat.card (w.decompOver K)=Module.finrank v.Completion w.Completion:=
 (w.card_stabilizer K).trans h.finrank.symm
lemma isGalois:IsGalois v.Completion w.Completion:=by
 have:=h.finiteDimensional
 refine .of_card_aut_eq_finrank _ _ (le_antisymm ?_ ?_)
 · rw [Nat.card_eq_fintype_card]
   exact AlgEquiv.card_le
 · rw [← h.card_decompOver]
   exact Nat.card_le_card_of_injective _ h.extendAut_injective
lemma extendAut_bijective:Function.Bijective h.extendAut:=by
 classical
 have:=h.finiteDimensional
 have:=h.isGalois
 rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
  ← Nat.card_eq_fintype_card,h.card_decompOver,IsGalois.card_aut_eq_finrank]
 exact ⟨h.extendAut_injective,rfl⟩
def galEquiv:Gal(w.Completion/v.Completion) ≃* w.decompOver K:=
 MulEquiv.symm
  { toEquiv:=Equiv.ofBijective _ h.extendAut_bijective,
    map_mul':=h.extendAut_mul }
lemma galEquiv_symm (σ):h.galEquiv.symm σ=h.extendAut σ:=rfl
lemma galEquiv_apply (σ) (x):
  algebraMap L w.Completion ((h.galEquiv σ).val x) =
   σ (algebraMap L w.Completion x):=by
 rw [← h.extendAut_apply, ← h.galEquiv_symm,MulEquiv.symm_apply_apply]
end Place.IsCompletionTower
namespace Place.IsCompletionTower
variable [IsGalois K L] {v:FPlace K} {w:FPlace L}
 [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
lemma isGalois_fin:IsGalois v.Completion w.Completion:=h.isGalois
def galEquiv_fin:Gal(w.Completion/v.Completion) ≃* w.decompOver K:=
 h.galEquiv.trans (MulEquiv.subgroupCongr (decompOver_fin K w))
lemma galEquiv_fin_apply (σ) (x):
  algebraMap L w.Completion ((h.galEquiv_fin σ).val x) =
   σ (algebraMap L w.Completion x):=
 h.galEquiv_apply σ x
end Place.IsCompletionTower
namespace Place.IsCompletionTower
variable [IsGalois K L] {v:IPlace K} {w:IPlace L}
 [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
end Place.IsCompletionTower
end
section
open NumberField GalAbs
lemma GalAbs.ker_quotient {F E:Type*} [Field F] [Field E] [Algebra F E] [Normal F E]
  (a:E →ₐ[F] AlgebraicClosure F)
  (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E):
  (quotient a).ker=(restrict i).range:=by
 rw [quotient_ker_eq a (embedding i)]
 ext σ
 rw [mem_quotient_ker,mem_range_restrict]
section Local
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
 (E:Type*) [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]
variable {F E} [IsGalois F E] (a:E →ₐ[F] AlgebraicClosure F)
lemma index_localInertia_image:
  ((localInertia F).map (quotient a).toMonoidHom).index=localDeg F E:=by
 rw [← Subgroup.index_comap_of_surjective _ (f:=(quotient a).toMonoidHom)
  (quotient_surjective _),Subgroup.comap_map_eq,sup_comm,
  ker_quotient a (lift F E),index_range_restrict_sup_localInertia]
lemma card_localInertia_image:
  Nat.card ((localInertia F).map (quotient a).toMonoidHom)=localRam F E:=by
 have:=LocalFld.finiteDimensional F E
 apply Nat.eq_of_mul_eq_mul_right (localDeg_pos F E)
 rw [localRam_mul_localDeg, ← index_localInertia_image a,Subgroup.card_mul_index,
  IsGalois.card_aut_eq_finrank]
end Local
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
namespace Place.IsCompletionTower
variable {v:Place K} {w:Place L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
lemma quotient_loc [Normal v.Completion w.Completion]
  (a:L →ₐ[K] AlgebraicClosure K)
  (b:w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion)
  (hab : ∀ x,b (algebraMap L _ x)=v.prolong (a x))
  (σ:GalAbs v.Completion):
  quotient a (v.loc σ)=(h.galEquiv (quotient b σ)).val:=by
 ext x
 refine (algebraMap L w.Completion).injective (embedding_injective b ?_)
 rw [galEquiv_apply,hab,quotient_apply,quotient_apply,hab,loc_apply]
lemma quotient_loc_range (a:L →ₐ[K] AlgebraicClosure K) (ha:v.over a=w):
  ((quotient a).comp v.loc).range=w.decompOver K:=by
 have:=h.isGalois
 obtain ⟨b,hab⟩:=h.exists_embedding_of_over a ha
 apply le_antisymm
 · rintro _ ⟨σ,rfl⟩
   change quotient a (v.loc σ)∈_
   rw [h.quotient_loc a b hab]
   exact Subtype.property _
 · intro τ hτ
   obtain ⟨σ,e⟩:=quotient_surjective b (h.galEquiv.symm ⟨τ,hτ⟩)
   exact ⟨σ,(h.quotient_loc a b hab σ).trans (by rw [e,MulEquiv.apply_symm_apply])⟩
end Place.IsCompletionTower
lemma Place.map_decomp (v:Place K) (a:L →ₐ[K] AlgebraicClosure K):
  v.decomp.map (quotient a).toMonoidHom=(v.over a).decompOver K:=by
 let:=(v.over a).completionAlg (v.below_over a)
 have h:=(v.over a).isCompletionTower (v.below_over a)
 rw [← h.quotient_loc_range a rfl,decomp, ← MonoidHom.range_comp]
 rfl
lemma IPlace.map_decomp (v:IPlace K) (a:L →ₐ[K] AlgebraicClosure K):
  v.decomp.map (quotient a).toMonoidHom=(v.over a).decompOver K:=
 (Place.infinite v).map_decomp a
lemma map_pair_generator {G H:Type*} [Group G] [Group H]
  (f:G →* H) {S:Subgroup G} {T:Subgroup H} (e:S.map f=T)
  {g:G} {h:H} (hs : ∀ x,x∈S ↔ x=1∨x=g) (ht : ∀ y,y∈T ↔ y=1∨y=h):
  f g=h:=by
 subst T
 rcases (ht _).mp ⟨g,(hs _).mpr (.inr rfl),rfl⟩ with h' | h'
 · obtain ⟨x,hx,rfl⟩:=(ht h).mpr (.inr rfl)
   rcases (hs _).mp hx with rfl | rfl
   · simpa
   · rfl
 · exact h'
lemma IPlace.quotient_conj (v:IPlace K) (a:L →ₐ[K] AlgebraicClosure K):
  quotient a v.conj=(v.over a).conjOver K:=
 map_pair_generator _ (v.map_decomp a) (fun _ => v.decomp_pair)
  (fun _ => decompOver_pair)
namespace FPlace
variable (v:FPlace K) (a:L →ₐ[K] AlgebraicClosure K)
private lemma map_inertia_le:
  v.inertia.map (quotient a).toMonoidHom≤(v.over a).inertiaOver K:=by
 rintro _ ⟨σ,hσ,rfl⟩ x
 apply (abs_lt_one_iff_mem _ _).mp
 change (v.over a).abs (quotient a σ x-x)<1
 rw [abs_over,map_sub,quotient_apply]
 exact (v.mem_inertia_iff.mp hσ).2 _ (by rw [← abs_over]; exact abs_le_one _ _)
lemma isArithFrobAt_iff (w:FPlace L) (τ:Gal(L/K)):
  IsArithFrobAt (𝓞 K) τ w.asIdeal ↔
   ∀ x:𝓞 L,τ•x-x^(w.below K).q∈w.asIdeal:=by
 rw [q_eq,asIdeal_below,Ideal.absNorm_apply]
 rfl
lemma quotient_arithFrob_spec:
  IsArithFrobAt (𝓞 K) (quotient a v.arithFrob) (v.over a).asIdeal:=by
 rw [isArithFrobAt_iff,below_over]
 intro x
 apply (abs_lt_one_iff_mem _ _).mp
 change (v.over a).abs (quotient a v.arithFrob x-(x:L)^v.q)<1
 rw [abs_over,map_sub,map_pow,quotient_apply]
 exact v.arithFrob_spec _ (by rw [← abs_over]; exact abs_le_one _ _)
lemma quotient_arithFrob:
  quotient a v.arithFrob*((v.over a).frobOver K)⁻¹∈(v.over a).inertiaOver K:=
 IsArithFrobAt.mul_inv_mem_inertia (v.quotient_arithFrob_spec a)
  ((v.over a).frobOver_spec K)
end FPlace
namespace Place.IsCompletionTower
variable {v:FPlace K} {w:FPlace L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
def toGlobal:Gal(w.Completion/v.Completion) →* Gal(L/K):=
 (w.decompOver K).subtype.comp h.galEquiv_fin.toMonoidHom
lemma toGlobal_injective:Function.Injective h.toGlobal:=
 Subtype.val_injective.comp h.galEquiv_fin.injective
variable [Normal v.Completion w.Completion]
variable (a:L →ₐ[K] AlgebraicClosure K)
variable (b:w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion)
variable (hab : ∀ x,b (algebraMap L _ x)=v.prolong (a x))
include hab
lemma quotient_loc_fin (σ:GalAbs v.Completion):
  quotient a (v.loc σ)=h.toGlobal (quotient b σ):=
 h.quotient_loc a b hab σ
private lemma map_inertia_eq:
  v.inertia.map (quotient a).toMonoidHom =
   ((localInertia v.Completion).map (quotient b).toMonoidHom).map h.toGlobal:=by
 rw [FPlace.inertia,Subgroup.map_map,Subgroup.map_map]
 exact congrArg (fun f => (localInertia v.Completion).map f)
  (MonoidHom.ext (h.quotient_loc_fin a b hab))
omit hab
omit [Normal v.Completion w.Completion] in
lemma map_inertia (ha:v.over a=w):
  v.inertia.map (quotient a).toMonoidHom=w.inertiaOver K:=by
 apply Subgroup.eq_of_le_of_card_ge
 · rw [← ha]
   exact v.map_inertia_le a
 · have hg:IsGalois v.Completion w.Completion:=h.isGalois
   obtain ⟨b,hab⟩:=h.exists_embedding_of_over a (congrArg finite ha)
   rw [h.map_inertia_eq a b hab,Subgroup.card_map_of_injective h.toGlobal_injective,
    card_localInertia_image,h.localRam_eq,FPlace.card_inertiaOver]
end Place.IsCompletionTower
namespace FPlace
variable (v:FPlace K) (a:L →ₐ[K] AlgebraicClosure K)
lemma map_inertia:
  v.inertia.map (quotient a).toMonoidHom=(v.over a).inertiaOver K:=by
 let:=(v.over a).completionAlg (v.below_over a)
 exact ((v.over a).isCompletionTower (v.below_over a)).map_inertia a rfl
lemma inertia_le_ker_iff:
  v.inertia≤(quotient a).ker ↔ (v.over a).ramificationIdx K=1:=by
 obtain ⟨i,rfl⟩:=embedding_surjective a
 rw [ker_quotient _ i]
 exact v.inertia_le_range_iff i
lemma exists_frobOver_lift:
  ∃ σ∈v.inertia,quotient a (σ*v.arithFrob)=(v.over a).frobOver K:=by
 have hx:=v.quotient_arithFrob a
 rw [← v.map_inertia a] at hx
 obtain ⟨σ,hσ,e⟩:=hx
 change quotient a σ=_ at e
 exact ⟨σ⁻¹,v.inertia.inv_mem hσ,by rw [map_mul,map_inv,e]; group⟩
lemma quotient_arithFrob_of_unramified (he:(v.over a).ramificationIdx K=1):
  quotient a v.arithFrob=(v.over a).frobOver K:=by
 obtain ⟨σ,hσ,e⟩:=v.exists_frobOver_lift a
 have:quotient a σ=1:=(v.inertia_le_ker_iff a).mpr he hσ
 rw [← e,map_mul,this,one_mul]
end FPlace
end
end CurveBSD.BSD
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Module GalAbs Multiplicative
abbrev QZ:=Multiplicative (AddCircle (1:ℚ))
namespace QZ
private lemma exists_inj : ∃ f:QZ →* ℂ,Function.Injective f:=by
 let g:ℚ →+ Additive ℂ:=
  ⟨⟨fun x => Additive.ofMul (wave x),by simp [wave]⟩,fun x y => by simp [wave_add]⟩
 have ker (x):g x=0 ↔ x∈AddSubgroup.zmultiples (1:ℚ):=by
  change wave x=1 ↔ ∃ z:ℤ,z•(1:ℚ)=x
  rw [wave_one]
  simp_rw [zsmul_eq_mul,mul_one]
  exact exists_congr fun z => by rw [eq_comm]; norm_cast
 let l:=QuotientAddGroup.lift _ g (fun x hx => (ker x).mpr hx)
 let f:QZ →* ℂ:=⟨⟨fun x => (l x.toAdd).toMul,map_zero l⟩,
  fun x y => map_add l _ _⟩
 refine ⟨f,(injective_iff_map_eq_one f).mpr (fun x h => ?_)⟩
 change l x.toAdd=0 at h
 suffices x.toAdd=0 from this
 obtain ⟨y,hy⟩:=QuotientAddGroup.mk_surjective x.toAdd
 rw [← hy] at h ⊢
 exact (QuotientAddGroup.eq_zero_iff y).mpr ((ker y).mp h)
def e:QZ →* ℂ:=exists_inj.choose
lemma inj:Function.Injective e:=exists_inj.choose_spec
lemma lift {n:ℕ} (p:0<n) (x:ℂ) (h:x^n=1) : ∃ z,e z=x:=by
 let y:QZ:=ofAdd ((1/(n:ℚ):ℚ):AddCircle (1:ℚ))
 have u:IsPrimitiveRoot (e y) n:=by
  rw [IsPrimitiveRoot.iff_orderOf,orderOf_injective _ inj]
  exact AddCircle.addOrderOf_period_div p
 have:NeZero n:=⟨p.ne'⟩
 obtain ⟨i,_,hi⟩:=u.eq_pow_of_pow_eq_one h
 exact ⟨y^i,by rw [map_pow,hi]⟩
lemma lift_hom {G:Type} [Group G] (f:G →* ℂ) (h : ∀ g, ∃ n:ℕ,0<n∧f g^n=1):
  ∃ u:G →* QZ, ∀ g,e (u g)=f g:=by
 have ex (g) : ∃ z,e z=f g:=let ⟨_,p,hg⟩:=h g; lift p _ hg
 choose z hz using ex
 exact ⟨⟨⟨z,inj (by rw [hz,map_one,map_one])⟩,fun _ _ => inj (by rw [hz,map_mul,map_mul,hz,hz])⟩,hz⟩
end QZ
structure GChar (F:Type) [Field F] where
 χ:GalAbs F →* QZ
 small:IsOpen (χ.ker:Set (GalAbs F))
namespace GChar
section field
variable {F:Type} [Field F] (m:GChar F)
def order:=Nat.card m.χ.range
def fixed:=IntermediateField.fixedField m.χ.ker
def norms:Subgroup Fˣ:=(Units.map (Algebra.norm F (S:=m.fixed))).range
variable [CharZero F]
def Cuts (E:Type) [Field E] [Algebra F E] [Normal F E]:Prop:=
 ∀ a:E →ₐ[F] AlgebraicClosure F,(quotient a).ker=m.χ.ker
lemma realized : ∃ L:FiniteGaloisIntermediateField F (AlgebraicClosure F),m.Cuts L:=by
 obtain ⟨L,h⟩:=exists_quotient_ker_eq m.χ.ker m.small
 exact ⟨L,fun a => (quotient_ker_eq a L.val).trans h⟩
namespace Cuts
variable {m} {E:Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
 (h:m.Cuts E)
include h
omit [CharZero F] [FiniteDimensional F E] in
lemma factors (a:E →ₐ[F] AlgebraicClosure F):
  ∃ f:Gal(E/F) →* QZ,Function.Injective f ∧ ∀ σ,m.χ σ=f (quotient a σ):=by
 obtain ⟨f,e⟩:=exists_factor_of_surjective (quotient a).toMonoidHom
  (quotient_surjective a) m.χ (h a).le
 refine ⟨f,(injective_iff_map_eq_one f).mpr ?_,fun σ => DFunLike.congr_fun e σ⟩
 intro σ
 obtain ⟨g,rfl⟩:=quotient_surjective a σ
 intro b
 exact (h a).ge (show g∈m.χ.ker from (DFunLike.congr_fun e g).trans b)
lemma cyclic:IsCyclic Gal(E/F):=by
 obtain ⟨f,i,_⟩:=h.factors IsAlgClosed.lift
 exact isCyclic_of_injective_ringHom (QZ.e.comp f) (QZ.inj.comp i)
lemma degree:finrank F E=m.order:=by
 let a:E →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
 rw [← IsGalois.card_aut_eq_finrank,order]
 rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange m.χ).toEquiv]
 rw [← h a]
 exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
  (quotient a).toMonoidHom (quotient_surjective a)).toEquiv).symm
omit h in
lemma norms {E:Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (h:m.Cuts E):m.norms=(Units.map (Algebra.norm F (S:=E))).range:=by
 let a:E →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
 have k:a.fieldRange.fixingSubgroup=m.χ.ker:=by
  rw [← h a]
  ext g
  rw [mem_quotient_ker]
  refine ⟨fun hg x => hg ⟨a x,x,rfl⟩,?_⟩
  rintro p ⟨_,x,rfl⟩; exact p x
 have eq:m.fixed=a.fieldRange:=by
  rw [fixed,← k,InfiniteGalois.fixedField_fixingSubgroup]
 let i:=a.equivFieldRange.trans (IntermediateField.equivOfEq eq.symm)
 ext x
 constructor
 · rintro ⟨y,rfl⟩
   exact ⟨Units.map i.symm.toMonoidHom y,Units.ext (Algebra.norm_eq_of_algEquiv _ _)⟩
 · rintro ⟨y,rfl⟩
   exact ⟨Units.map i.toMonoidHom y,Units.ext (Algebra.norm_eq_of_algEquiv _ _)⟩
end Cuts
lemma pos : 0 < m.order := by
 obtain ⟨_,h⟩:=m.realized
 exact h.degree ▸ finrank_pos
omit [CharZero F] in
lemma pow_order (σ):m.χ σ^m.order=1:=
 congrArg Subtype.val (show (⟨_,σ,rfl⟩:m.χ.range)^m.order=1 from pow_card_eq_one')
lemma pow_norm (x:Fˣ):x^m.order∈m.norms:=by
 obtain ⟨L,h⟩:=m.realized
 rw [h.norms,← h.degree]
 exact ⟨Units.map (algebraMap F L).toMonoidHom x,Units.ext (Algebra.norm_algebraMap ..)⟩
end field
variable {K:Type} [Field K] [NumberField K] [Places K]
variable (m:GChar K)
def atV (v:Place K):GChar v.Completion where
 χ:=m.χ.comp v.loc.toMonoidHom
 small:=m.small.preimage v.loc.continuous
def N (v:Place K):Subgroup v.Completionˣ:=(m.atV v).norms
def unr (v : FPlace K) := v.inertia ≤ m.χ.ker
namespace Cuts
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable [IsGalois K L] {m} (h:m.Cuts L)
include h
section
variable {v:Place K} {w:Place L} [NormedAlgebra v.Completion w.Completion]
 (t:v.IsCompletionTower w)
include t
lemma loc [Normal v.Completion w.Completion]:(m.atV v).Cuts w.Completion:=by
 obtain ⟨a,ha⟩:=v.exists_over t.below
 obtain ⟨b,e⟩:=t.exists_embedding_of_over a ha
 intro b'
 rw [quotient_ker_eq b' b]
 ext σ
 change quotient b σ=1 ↔ v.loc σ∈m.χ.ker
 rw [← h a]
 change _ ↔ quotient a _=1
 rw [t.quotient_loc a b e]
 simp
lemma N_eq:
  m.N v=(Units.map (Algebra.norm v.Completion (S:=w.Completion))).range:=by
 have:=t.isGalois
 have:=t.finiteDimensional
 exact (h.loc t).norms
lemma relDegree:w.relDegree K=(m.atV v).order:=by
 have:=t.isGalois
 have:=t.finiteDimensional
 rw [← t.finrank]
 exact (h.loc t).degree
lemma stab_degree:Nat.card (w.decompOver K)=(m.atV v).order:=by
 rw [t.card_decompOver,t.finrank,h.relDegree t]
end
lemma ram {v:FPlace K} {w:FPlace L} (e:w.below K=v):
  m.unr v ↔ w.ramificationIdx K=1:=by
 obtain ⟨a,rfl⟩:=v.exists_over e
 rw [unr,← h a,v.inertia_le_ker_iff]
end Cuts
lemma tail : ∀ᶠ v in cofinite,m.unr v:=FPlace.eventually_inertia_le m.small
lemma frob_order {v:FPlace K} (h:m.unr v):
  orderOf (m.χ v.arithFrob)=(m.atV (.finite v)).order:=by
 let Z:=Subgroup.zpowers (m.χ v.arithFrob)
 let t:GChar v.Completion:=m.atV (.finite v)
 suffices e:t.χ.range=Z by
  change _=Nat.card t.χ.range
  rw [e,Nat.card_zpowers]
 let U:=Z.comap t.χ
 have o:IsOpen (U:Set (GalAbs v.Completion)):=U.isOpen_of_mem_nhds
  (mem_of_superset (t.small.mem_nhds t.χ.ker.one_mem) (fun ⦃x⦄ hx => show t.χ x∈Z from by
   rw [show t.χ x=1 from hx]; exact Z.one_mem))
 refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨localFrob v.Completion,rfl⟩)
 rintro _ ⟨σ,rfl⟩
 change σ∈U
 refine local_induction σ (fun τ hτ => ?_) (Subgroup.mem_zpowers _) (fun _ _ => U.mul_mem)
  (U.isClosed_of_isOpen o)
 change m.χ (v.loc τ)∈Z
 rw [show m.χ (v.loc τ)=1 from h ⟨τ,hτ,rfl⟩]
 exact Z.one_mem
end GChar
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
def normTo (K:Type) [Field K] {E:Type} [Field E] [Algebra K E]:Eˣ →* Kˣ:=
 Units.map (Algebra.norm K)
open scoped FiberAlg
lemma norm_prod (x:Lˣ) (v:Place K):
  ∏ w:Fiber L v,normTo v.Completion (atPlace w.1 x)=atPlace v (normTo K x):=by
 apply Units.ext
 change Units.coeHom _ _=_
 rw [map_prod]
 exact Block.norm_d v x.val
namespace GChar
variable [IsGalois K L] {m:GChar K}
lemma Cuts.norm_local (h:m.Cuts L) (x:Lˣ) (v:Place K):
  atPlace v (normTo K x)∈m.N v:=by
 rw [← norm_prod]
 refine Subgroup.prod_mem _ (fun w _ => ?_)
 rw [h.N_eq (fiberTower w)]
 exact ⟨_,rfl⟩
end GChar
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Module GalAbs
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace GChar
lemma open_norms {F:Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
  (m:GChar F):IsOpen (m.norms:Set Fˣ):=by
 have p:=m.pos
 have r:Set.range (fun x:F => x^m.order)∈𝓝 (1:F):=by
  have e:=(hasStrictDerivAt_pow m.order (1:F)).map_nhds_eq (by simpa using p.ne')
  simp only [one_pow] at e
  exact e.ge range_mem_map
 apply m.norms.isOpen_of_mem_nhds
 filter_upwards [Units.continuous_val.tendsto (1:Fˣ) r]
 rintro x ⟨y,hy⟩
 have n:y≠0:=by rintro rfl; simp only [zero_pow p.ne'] at hy; exact x.ne_zero hy.symm
 rw [show x=(Units.mk0 y n)^m.order from Units.ext hy.symm]
 exact m.pow_norm _
lemma N_open (m:GChar K) (v:Place K):IsOpen (m.N v:Set v.Completionˣ):=
 (m.atV v).open_norms
section arch
variable (v:IPlace K) (t:GChar v.Completion)
lemma arch_trivial (h:t.χ v.localConj=1):t.order=1∧t.norms=⊤:=by
 have e:t.χ=1:=by ext σ; rcases v.local_eq_or σ with rfl|rfl; exact map_one t.χ; exact h
 have r:t.order=1:=by simp [order,e]
 exact ⟨r,top_unique (fun x _ => by simpa [r] using t.pow_norm x)⟩
lemma arch_nontrivial (h:t.χ v.localConj≠1):
  t.order=2∧t.norms.index=2 ∧ -1∉t.norms:=by
 classical
 have ne:v.localConj≠1:=fun e => h (by rw [e,map_one])
 have r:v.IsReal:=not_not.mp (mt v.localConj_eq_one_iff.mpr ne)
 have c:t.Cuts (AlgebraicClosure v.Completion):=by
  intro a
  rw [quotient_ker_eq a (AlgHom.id _ _)]
  ext σ
  rw [mem_quotient_ker]
  rcases v.local_eq_or σ with rfl | rfl
  · exact iff_of_true (fun _ => rfl) (map_one t.χ)
  · exact iff_of_false (fun p => ne (AlgEquiv.ext p)) h
 have d:t.order=2:=by
  rw [← c.degree, ← IsGalois.card_aut_eq_finrank]
  exact v.card_two r
 have not : -1∉t.norms:=by
  rw [c.norms]; rintro ⟨x,hx⟩
  have e:=Algebra.norm_eq_prod_automorphisms v.Completion x.val
  have ee:Algebra.norm v.Completion x.val = -1:=congrArg Units.val hx
  have un:Finset.univ={1,v.localConj}:=by ext σ; simpa using v.local_eq_or σ
  rw [ee,map_neg,map_one,un,Finset.prod_pair ne.symm] at e
  have g:=congrArg v.toComplex e
  rw [map_neg,map_one,map_mul,v.localConj_spec r] at g
  rw [show (1:GalAbs v.Completion) x.val=x.val from rfl,Complex.star_def,Complex.mul_conj] at g
  have:=congrArg Complex.re g
  simp at this
  exact (Complex.normSq_nonneg _).not_gt (by rw [← this]; simp)
 let A:=v.equivReal r
 have pos (x:v.Completionˣ) (p:0≤A x):x∈t.norms:=by
  obtain ⟨y,hy⟩:=A.surjective (Real.sqrt (A x))
  have s:y^t.order=x.val:=A.injective (by rw [d,map_pow,hy,Real.sq_sqrt p])
  have n:y≠0:=by rintro rfl; rw [d] at s; simp at s; exact x.ne_zero s.symm
  rw [← show (Units.mk0 y n)^t.order=x from Units.ext s]
  exact t.pow_norm _
 refine ⟨d,Subgroup.index_eq_two_iff.mpr ⟨-1,fun x => ?_⟩,not⟩
 have bad (p:x * -1∈t.norms) (q:x∈t.norms):False:=
  not ((t.norms.mul_mem_cancel_left q).mp p)
 rcases le_total 0 (A x.val) with u | u
 · exact .inr ⟨pos _ u,fun p => bad p (pos _ u)⟩
 · have p:x * -1∈t.norms:=pos _ (by simpa using u)
   exact .inl ⟨p,bad p⟩
end arch
variable (m:GChar K)
lemma arch_minus (v:IPlace K):
  -1∈m.N (.infinite v) ↔ m.χ v.conj=1:=by
 let t:GChar v.Completion:=m.atV (.infinite v)
 change -1∈t.norms ↔ t.χ v.localConj=1
 exact ⟨not_imp_not.mp (fun h => (arch_nontrivial _ _ h).2.2),fun h => by rw [(arch_trivial _ _ h).2]; trivial⟩
namespace Cuts
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable [IsGalois K L] {m} (h:m.Cuts L)
include h
lemma N_index_fin (v:FPlace K):(m.N (.finite v)).index=(m.atV (.finite v)).order:=by
 obtain ⟨w,e⟩:=FPlace.below_surjective K L v
 let:=w.completionAlg e
 have t:=w.isCompletionTower e
 have:IsGalois v.Completion w.Completion:=t.isGalois
 have:FiniteDimensional v.Completion w.Completion:=t.finiteDimensional
 let f:GChar v.Completion:=m.atV (.finite v)
 have c:f.Cuts w.Completion:=h.loc t
 have:=c.cyclic
 change f.norms.index=f.order
 rw [c.norms,local_cyclic_norm_index,c.degree]
variable {v:FPlace K} (hv:m.unr v) {w:FPlace L}
include hv
lemma q (e:w.below K=v):
  w.q=v.q^(m.atV (.finite v)).order:=by
 let:=w.completionAlg e
 have d:w.relDegree K=(m.atV (.finite v)).order:=h.relDegree (w.isCompletionTower e)
 rw [w.relDegree_eq K,(h.ram e).mp hv,one_mul] at d
 rw [w.q_eq_pow K,e,d]
lemma ord_norm [NormedAlgebra v.Completion w.Completion]
  (t:v.IsCompletionTower w) (x:w.Completionˣ):
  DVR.ord v (normTo v.Completion x)=(m.atV (.finite v)).order*DVR.ord w x:=by
 apply neg_injective
 apply (zpow_right_strictMono₀ (by exact_mod_cast v.one_lt_q:(1:ℝ)<v.q)).injective
 dsimp only
 rw [← DVR.mod]
 have g:modAt (.finite v) (normTo v.Completion x)=modAt (.finite w) x:=
  tower_mod_norm t x.val
 rw [g,DVR.mod,h.q hv t.below_fin,Nat.cast_pow,← mul_neg,zpow_mul,zpow_natCast]
lemma norm_ord (e:w.below K=v) (x:w.Completionˣ):
  ‖(x:w.Completion)‖ = ‖(DVR.π v:v.Completion)‖ ^ DVR.ord w x:=by
 let:=w.completionAlg e
 have t:=w.isCompletionTower e
 have a:=tower_norm_norm t x.val
 have d:=h.relDegree t
 rw [d] at a
 change ‖(normTo v.Completion x:v.Completion)‖ = _ at a
 apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (m.atV (.finite v)).pos.ne').mp
 obtain ⟨u,hu,l⟩:=DVR.split v (normTo v.Completion x)
 rw [← a,l,Units.val_mul,norm_mul,(U_finite _ _).mp hu,mul_one,Units.val_zpow_eq_zpow_val,
  norm_zpow,h.ord_norm hv t,mul_comm,zpow_mul,zpow_natCast]
lemma frob_test (x:v.Completionˣ):
  x∈m.N (.finite v) ↔ m.χ v.arithFrob^DVR.ord v x=1:=by
 let f:v.Completionˣ →* QZ:=
  { toFun x:=m.χ v.arithFrob^DVR.ord v x
    map_one':=by rw [DVR.ord_one,zpow_zero]
    map_mul':=by intros; rw [DVR.ord_mul,zpow_add] }
 have r:f.range=Subgroup.zpowers (m.χ v.arithFrob):=by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
  · rw [Subgroup.zpowers_le]
    exact ⟨DVR.π v,by simp [f,DVR.ord_pi]⟩
 have le:m.N (.finite v)≤f.ker:=by
  obtain ⟨w,e⟩:=FPlace.below_surjective K L v
  let:=w.completionAlg e
  have t:=w.isCompletionTower e
  rw [h.N_eq t]
  rintro _ ⟨y,rfl⟩
  change m.χ v.arithFrob^DVR.ord v (normTo v.Completion y)=1
  rw [h.ord_norm hv t,zpow_mul,zpow_natCast,← m.frob_order hv,pow_orderOf_eq_one,one_zpow]
 have eq:=Subgroup.relIndex_mul_index le
 rw [Subgroup.index_ker,r,Nat.card_zpowers,m.frob_order hv,h.N_index_fin,
  mul_eq_right₀ (m.atV _).pos.ne',Subgroup.relIndex_eq_one] at eq
 exact ⟨fun hx => le hx,fun hx => eq hx⟩
end Cuts
omit [Places K] in
lemma with_extension {P:Prop}
  (h : ∀ (L:Type) [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L],
   m.Cuts L → P):P:=by
 obtain ⟨E,e⟩:=m.realized
 let:=NumberField.of_module_finite K E
 let:=Places.canonical E
 exact h E e
lemma frob_test {v:FPlace K} (h:m.unr v) (x):
  x∈m.N (.finite v) ↔ m.χ v.arithFrob^DVR.ord v x=1:=
 m.with_extension (fun _ _ _ _ _ _ c => c.frob_test h x)
lemma U_le_N {v : FPlace K} (h : m.unr v) : U (.finite v) ≤ m.N (.finite v) := by
 intro x hx
 rw [m.frob_test h,(DVR.ord_zero _ _).mpr hx,zpow_zero]
lemma N_tail : ∀ᶠ v in cofinite, U v ≤ m.N v :=
 Place.eventually_cofinite_iff.mpr (m.tail.mono fun _ => m.U_le_N)
lemma N_index (v:Place K):(m.N v).index=(m.atV v).order:=by
 cases v with
 | finite v => exact m.with_extension (fun _ _ _ _ _ _ c => c.N_index_fin v)
 | infinite v =>
   let t:GChar v.Completion:=m.atV (.infinite v)
   change t.norms.index=t.order
   by_cases h:t.χ v.localConj=1
   · obtain ⟨a,b⟩:=arch_trivial v t h; rw [a,b,Subgroup.index_top]
   · obtain ⟨a,b,_⟩:=arch_nontrivial v t h; rw [a,b]
end GChar
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Multiplicative Subgroup
namespace Act
variable {G I J:Type} [Group G] [MulAction G I]
variable (G I)
def perm:Act G (I → Multiplicative ℤ) where
 toFun g:=MonoidHom.pi fun i => Pi.evalMonoidHom _ (g⁻¹•i)
 map_one':=by
  refine DFunLike.ext _ _ (fun x => funext fun i => ?_)
  change x (_•i)=x i; simp
 map_mul' g h:=by
  refine DFunLike.ext _ _ (fun x => funext fun i => ?_)
  change x ((g*h)⁻¹•i)=x (h⁻¹•g⁻¹•i); rw [mul_inv_rev,mul_smul]
variable {I} [Fintype G] [IsCyclic G] [Fintype I] [Fintype J]
lemma h_perm (p:I → J) (surj:Function.Surjective p) (d:J → ℕ)
  (orbits : ∀ i i',p i=p i' ↔ ∃ g:G,g•i=i')
  (deg : ∀ i,Nat.card (MulAction.stabilizer G i)=d (p i)):
  (perm G I).h=(∏ j,d j:ℕ):=by
 classical
 let a:=perm G I
 choose r hr using surj
 let rep:(J → Multiplicative ℤ) →* (I → Multiplicative ℤ):=
  MonoidHom.pi fun i => Pi.evalMonoidHom _ (p i)
 have inj:Function.Injective rep:=fun x y e => funext (fun j => by
  rw [← hr j]; exact congrFun e (r j))
 have pp (i) (g:G):p (g•i)=p i:=((orbits ..).mpr ⟨g,rfl⟩).symm
 have inv (x) (hx:x∈a.diff.ker) i:x (r (p i))=x i:=by
  obtain ⟨g,e⟩:=(orbits ..).mp (hr (p i))
  have l:g⁻¹•i=r (p i):=inv_smul_eq_iff.mpr e.symm
  rw [← l]
  exact congrFun (a.mem_diff_ker.mp hx g) i
 have fixed:a.diff.ker=Subgroup.map rep ⊤:=by
  apply le_antisymm (fun x hx => ⟨x∘r,True.intro,funext (inv x hx)⟩)
  rintro _ ⟨y,_,rfl⟩
  exact a.mem_diff_ker.mpr fun g => funext fun i => congrArg y (pp i _)
 let supported (x:I → Multiplicative ℤ) := ∀ i,i≠r (p i) → x i=1
 have move (x) : ∃ y,supported y∧y/x∈a.diff.range∧a.norm y=a.norm x:=by
  let v (i) (k):=if k=i then x i else 1
  choose g hg using fun i => (orbits ..).mp (hr (p i)).symm
  let y := ∏ i,a (g i) (v i)
  have m:y/x∈a.diff.range:=by
   have e : ∏ i,v i=x:=funext fun k => by simp [Finset.prod_apply,v]
   rw [← e]
   unfold y
   rw [← Finset.prod_div_distrib]
   exact prod_mem (fun _ _ => a.mem_diff_range _ _)
  refine ⟨y,fun k hk => ?_,m,?_⟩
  · unfold y; rw [Finset.prod_apply]
    refine Finset.prod_eq_one (fun i _ => ite_eq_right (show (g i)⁻¹•k≠i from fun e => hk ?_))
    rw [inv_smul_eq_iff.mp e,pp,hg]
  · have n:a.norm (y/x)=1:=a.diff_le m
    rwa [map_div,div_eq_one] at n
 have point (x) (hx:supported x) (j):a.norm x (r j)=x (r j)^d j:=by
  rw [Act.norm_apply,Finset.prod_apply]
  change ∏ g:G,x (g⁻¹•r j)=_
  let H:=MulAction.stabilizer G (r j)
  let:=Fintype.ofFinite H
  have eq : ∏ g:G,x (g⁻¹•r j) = ∏ _g:H,x (r j):=by
   symm
   apply Fintype.prod_of_injective _ Subtype.val_injective
   · intro g ng
     apply hx
     rw [pp,hr]
     exact fun e => ng ⟨⟨g,(inv_smul_eq_iff.mp e).symm⟩,rfl⟩
   · intro g
     rw [show g.val⁻¹•r j=r j from H.inv_mem g.property]
  have d':Fintype.card H=d j:=by rw [← Nat.card_eq_fintype_card]; exact (deg (r j)).trans (by rw [hr])
  rw [eq,Finset.prod_const,Finset.card_univ,d']
 have one:a.h1=1:=by
  apply relIndex_eq_one.mpr
  intro x hx
  obtain ⟨y,s,m,e⟩:=move x
  have z:y=1:=by
   funext i
   by_cases h:i=r (p i)
   · have j:=point y s (p i)
     rw [← h,e,(show a.norm x=1 from hx)] at j
     have n:d (p i)≠0:=by rw [← deg]; exact Nat.card_pos.ne'
     have u:y i^d (p i)=1:=j.symm
     apply toAdd.injective; simpa [n] using congrArg toAdd u
   · exact s i h
  rwa [z,one_div,inv_mem_iff] at m
 let M (j):=zpowers (ofAdd (d j:ℤ))
 have mp (j) (z:ℤ):
   ofAdd (d j:ℤ)^z=ofAdd z^d j:=by apply toAdd.injective; simp [mul_comm]
 have range:a.norm.range=Subgroup.map rep (Subgroup.pi Set.univ M):=by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,s,_,e⟩:=move x
    rw [← e]
    refine ⟨a.norm y∘r,fun j _ => ⟨(y (r j)).toAdd,?_⟩,
     funext (inv _ (a.norm_le ⟨_,rfl⟩))⟩
    dsimp; rw [mp,ofAdd_toAdd,← point _ s]
  · rintro _ ⟨z,hz,rfl⟩
    have q (j) : ∃ c,c^d j=z j:=by
     obtain ⟨c,e⟩:=hz j True.intro
     exact ⟨_,(mp _ c).symm.trans e⟩
    choose c hc using q
    let y i:=if i=r (p i) then c (p i) else 1
    refine ⟨y,funext fun i => ?_⟩
    rw [← inv _ (a.norm_le ⟨y,rfl⟩) i,point y (fun _ h => ite_eq_right h)]
    unfold y; rw [hr,ite_eq_left rfl,hc]; rfl
 have ind (j):(M j).index=d j:=
  (Int.index_zmultiples (d j)).trans (Int.natAbs_natCast _)
 change a.h=_
 rw [Act.h,one,Act.h0,fixed,range,relIndex_map_map_of_injective _ _ inj,
  relIndex_top_right,index_pi]
 simp [ind]
end Act
namespace GChar
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (m:GChar K) (L) (S:Finset (Place K))
def above:Set (Place L):=Place.below K ⁻¹' S
def weight:ℕ := ∏ v∈S,(m.atV v).order
lemma weight_pos : 0 < m.weight S := Finset.prod_pos (fun _ _ => pos _)
structure Large:Prop where
 arch : ∀ v,Place.infinite v∈S
 good : ∀ v,Place.finite v∉S → m.unr v
 clears:Clears (S:Set (Place K))
 upstairs:Clears (above L S)
lemma eventually_large : ∀ᶠ S in atTop,m.Large L S:=by
 obtain ⟨T,t,c⟩:=clears_exists (K:=K)
 obtain ⟨R,r,d⟩:=clears_exists (K:=L)
 have u:=r.image (Place.below K)
 have p : ∀ᶠ v:Place K in cofinite, ∃ w,v = .finite w∧m.unr w:=
  Place.eventually_cofinite_iff.mpr (m.tail.mono fun _ h => ⟨_,rfl,h⟩)
 filter_upwards [eventually_ge_atTop t.toFinset,eventually_ge_atTop u.toFinset,RP.tail p]
  with S hs hu g
 refine ⟨fun v => ?_,fun v hv => ?_,c.mono (fun _ h => hs (t.mem_toFinset.mpr h)),
  d.mono (fun _ h => hu (u.mem_toFinset.mpr (Set.mem_image_of_mem _ h)))⟩
 · by_contra h
   obtain ⟨_,e,_⟩:=g _ h; cases e
 · obtain ⟨_,e,k⟩:=g _ hv; cases e; exact k
namespace Large
variable {m L S} (s:m.Large L S)
include s
lemma nice:Good (above L S) K where
 fin:=by
  have:=(Place.tendsto_below K L) (S.finite_toSet.compl_mem_cofinite)
  simpa [mem_cofinite] using! this
 all v:=s.arch (v.below K)
 stable:=by
  intro g v hv
  change (g•v).below K∈S
  rw [Place.below_smul]
  exact hv
private lemma up_iff (x):
  up K L x∈units (above L S) ↔ x∈units S:=by
 rw [mem_units _ s.nice.all,mem_units _ s.arch]
 simp only [up,Units.coe_map,RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,Place.abs_algebraMap]
 refine ⟨fun h v hv => ?_,fun h w hw => h _ hw⟩
 obtain ⟨w,rfl⟩:=Place.below_surjective K L v
 exact h w hv
variable [IsGalois K L] [IsCyclic Gal(L/K)] (c:m.Cuts L)
omit [IsGalois K L] [IsCyclic Gal(L/K)] in
private lemma embedding:
  s.nice.unitAct.Intertwines (fieldAct K L) (units (above L S)).subtype:=
 fun _ _ => rfl
omit [IsCyclic Gal(L/K)] in
private lemma norm_eq (x:units (above L S)):
  up K L (normTo K x.val)=(s.nice.unitAct.norm x).val:=
 (norm_units K L _).trans (Act.map_norm s.embedding _).symm
omit [IsCyclic Gal(L/K)] in
lemma norm_mem:(units (above L S)).map (normTo K)≤units S:=by
 rintro _ ⟨x,hx,rfl⟩
 apply (s.up_iff _).mp
 rw [show up K L (normTo K x)=_ from s.norm_eq ⟨x,hx⟩]
 exact Subtype.property _
include c
private lemma euler:(m.order:ℚ)*s.nice.unitAct.h=m.weight S:=by
 let:=s.nice.action
 let:=s.nice.fin.fintype
 let d (v:S):=(m.atV v.1).order
 let f (w:above L S):S:=⟨_,w.property⟩
 have perm:(Act.perm Gal(L/K) (above L S)).h=m.weight S:=by
  rw [Act.h_perm _ f _ d]
  · unfold weight
    rw [← Finset.prod_attach S]
    rfl
  · intro i j
    rw [show f i=f j ↔ i.1.below K=j.1.below K from Subtype.ext_iff]
    constructor
    · intro h; obtain ⟨g,e⟩:=Place.exists_smul_eq h; exact ⟨g,Subtype.ext e⟩
    · rintro ⟨g,rfl⟩; exact (Place.below_smul _ _).symm
  · intro w
    have r:MulAction.stabilizer Gal(L/K) w=w.1.decompOver K:=by
     ext g; exact (Subtype.ext_iff (a1:=g•w) (a2:=w))
    let:=w.1.completionAlg (K:=K) rfl
    rw [r]
    exact c.stab_degree (w.1.isCompletionTower rfl)
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩:=Place.below_surjective K L v
    exact ⟨⟨w,hv⟩,rfl⟩
 let z:=Act.trivial Gal(L/K) (Multiplicative ℤ)
 have zh:z.h=m.order:=by
  rw [← c.degree,← IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card]
  exact Act.h_int _
 let a:=s.nice.unitAct
 obtain ⟨e,i,r,g⟩:=s.nice.lattice
 have p:(Act.perm Gal(L/K) (above L S)).h≠0:=by rw [perm]; exact_mod_cast (m.weight_pos S).ne'
 have h:=Act.h_of_finiteIndex _ (a.prod z) e g i r p
 rw [perm,z.h_exact _ a (MonoidHom.inr _ _) (MonoidHom.fst _ _) (fun g _ => Prod.ext (map_one (a g)).symm rfl) (fun _ _ => rfl)
  (fun _ _ => congrArg Prod.snd) _ (fun x => ⟨(x,1),rfl⟩)
  (by rw [zh]; exact_mod_cast m.pos.ne'),zh] at h
 · exact h
 · ext ⟨x,y⟩; change _ ↔ x=1; simp [MonoidHom.mem_range,eq_comm]
private lemma descend (y:Lˣ) (d:(fieldAct K L).diff y∈units (above L S)):
  ∃ k:Kˣ,y/up K L k∈units (above L S):=by
 have val (w:Place L) (hw:w∉above L S) (g:Gal(L/K)):
   (g•w).abs y=w.abs y:=by
  have h:g⁻¹•y/y∈units (above L S):=by
   generalize g⁻¹=σ
   refine Act.gen_induction (P:=fun t => t•y/y∈units (above L S))
    (by simp) (fun t ht => ?_) σ
   let a:=Act.gen Gal(L/K)
   have b:a•(t•y/y)∈units (above L S):=
    (s.nice.unitAct a ⟨_,ht⟩).property
   rw [mul_smul]
   rw [smul_div'] at b
   rw [show a•(t•y)/y=(a•(t•y)/(a•y))*((a•y)/y) by rw [div_mul_div_cancel]]
   exact (units _).mul_mem b d
  have p:w.abs y≠0:=AbsoluteValue.ne_zero _ y.ne_zero
  have z:=(mem_units _ s.nice.all _).mp h w hw
  rw [Units.val_div_eq_div_val,map_div₀,div_eq_one_iff_eq p,abs_act,inv_inv] at z
  exact z
 have loc (v:Place K):
   ∃ x:v.Completionˣ,v∉S →
    ∀ w:Place L,w.below K=v → w.abs y = ‖(x:v.Completion)‖ := by
  by_cases hv:v∈S
  · exact ⟨1,fun h => (h hv).elim⟩
  cases v with
  | infinite v => exact (hv (s.arch v)).elim
  | finite v =>
    obtain ⟨w,e⟩:=FPlace.below_surjective K L v
    have e':(Place.finite w).below K=Place.finite v:=congrArg _ e
    let z:=atPlace (.finite w) y
    refine ⟨DVR.π v^DVR.ord w z,fun _ u eu => ?_⟩
    obtain ⟨g,rfl⟩:=Place.exists_smul_eq (e'.trans eu.symm)
    rw [val _ (show (Place.finite w).below K∉S by rwa [e']),
     Units.val_zpow_eq_zpow_val,norm_zpow]
    exact c.norm_ord (s.good v hv) e z
 choose x hx using loc
 have tx : ∀ᶠ v in cofinite,x v∈U v:=by
  have t:=fiber_tail (Place.below K) (principal L y).2
  filter_upwards [t,S.finite_toSet.compl_mem_cofinite] with v hv h
  cases v with
  | infinite => exact U_infinite ..
  | finite v =>
    obtain ⟨w,e⟩:=FPlace.below_surjective K L v
    have e':(Place.finite w).below K=Place.finite v:=congrArg _ e
    exact (U_finite _ _).mpr ((hx _ h _ e').symm.trans ((U_finite _ _).mp (hv ⟨_,e'⟩)))
 obtain ⟨k,hk⟩:=s.clears ⟨x,tx⟩
 have l (v:Place K) (hv:v∉S):
   ‖(x v:v.Completion)‖ = v.abs k:=by
  cases v with
  | infinite v => exact (hv (s.arch v)).elim
  | finite v =>
    have h:=(U_finite v (x (.finite v)/atPlace (.finite v) k)).mp (hk _ hv)
    rw [Units.val_div_eq_div_val,norm_div,div_eq_one_iff_eq (by simp)] at h
    exact h
 refine ⟨k,(mem_units _ s.nice.all _).mpr fun w hw => ?_⟩
 rw [Units.val_div_eq_div_val,map_div₀]
 change _/w.abs (algebraMap K L k)=1
 rw [w.abs_algebraMap,hx _ hw w rfl,l _ hw]
 exact div_self (AbsoluteValue.ne_zero _ k.ne_zero)
private lemma h1:s.nice.unitAct.h1=1:=by
 apply relIndex_eq_one.mpr
 intro x hx
 have z:x.val∈(fieldAct K L).norm.ker:=by
  rw [MonoidHom.mem_ker]
  exact (Act.map_norm s.embedding x).symm.trans
   (congrArg Subtype.val (show s.nice.unitAct.norm x=1 from hx))
 obtain ⟨y,e⟩:=hilbert K L z
 obtain ⟨k,hk⟩:=s.descend c y (e.symm ▸ x.property)
 let b:units (above L S):=⟨_,hk⟩
 refine ⟨b,Subtype.ext ((Act.map_diff s.embedding b).trans ?_)⟩
 have t:(fieldAct K L).diff (up K L k)=1:=
  (fieldAct K L).mem_diff_ker.mpr ((mem_up K L _).mp ⟨_,rfl⟩)
 change (fieldAct K L).diff (y/up K L k)=_
 rw [map_div,e,t,div_one]
lemma index:
  m.order*((units (above L S)).map (normTo K)).relIndex (units S)=m.weight S:=by
 let a:=s.nice.unitAct
 let i:=(units (above L S)).subtype
 have fixed:(units S).map (up K L)=a.diff.ker.map i:=by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨_,(s.up_iff _).mpr hx⟩,
     a.mem_diff_ker.mpr (fun g => Subtype.ext ((mem_up K L _).mp ⟨_,rfl⟩ g)),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,e⟩:=(mem_up K L x.val).mpr fun g =>
     congrArg Subtype.val (a.mem_diff_ker.mp hx g)
    exact ⟨z,(s.up_iff _).mp (e.symm ▸ x.property),e⟩
 have range:((units (above L S)).map (normTo K)).map (up K L)=a.norm.range.map i:=by
  apply le_antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨⟨z,hz⟩,rfl⟩,(s.norm_eq ⟨z,hz⟩).symm⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,⟨_,x.property,rfl⟩,s.norm_eq x⟩
 rw [← relIndex_map_map_of_injective _ _ (up_inj K L),fixed,range,
  relIndex_map_map_of_injective _ _ (show Function.Injective i from Subtype.val_injective)]
 have g:=s.euler c
 rw [Act.h,s.h1 c,Nat.cast_one,div_one] at g
 exact_mod_cast g
end Large
end GChar
end CurveBSD.BSD.CFT
end
namespace CurveBSD.BSD
section
open GalAbs NumberField
section Quotient
variable {K L M:Type*} [Field K] [Field L] [Field M]
 [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
 [Normal K L] [Normal K M]
variable (L) (a:M →ₐ[K] AlgebraicClosure K)
lemma GalAbs.restrictNormal_quotient (σ:GalAbs K):
  (quotient a σ).restrictNormal L =
   quotient (a.comp (IsScalarTower.toAlgHom K L M)) σ:=by
 ext x
 apply (a.comp (IsScalarTower.toAlgHom K L M)).injective
 refine Eq.trans ?_ (quotient_apply _ σ x).symm
 change a (algebraMap L M _)=σ (a (algebraMap L M x))
 rw [AlgEquiv.restrictNormal_commutes,quotient_apply]
lemma GalAbs.map_restrictNormal_quotient (S:Subgroup (GalAbs K)):
  (S.map (quotient a).toMonoidHom).map (AlgEquiv.restrictNormalHom L) =
   S.map (quotient (a.comp (IsScalarTower.toAlgHom K L M))).toMonoidHom:=by
 rw [Subgroup.map_map]
 exact congrArg (fun f => S.map f)
  (MonoidHom.ext (restrictNormal_quotient L a))
end Quotient
variable {K:Type} [Field K] [NumberField K]
 {L:Type} [Field L] [NumberField L] [Places L]
 {M:Type} [Field M] [NumberField M] [Places M]
 [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
section Restrict
variable (K L) [IsGalois K L] [IsGalois K M]
lemma FPlace.map_inertiaOver (w:FPlace M):
  (w.inertiaOver K).map (AlgEquiv.restrictNormalHom L) =
   (w.below L).inertiaOver K:=by
 let:=Places.canonical K
 obtain ⟨v,hv⟩ : ∃ v:FPlace K,w.below K=v:=⟨_,rfl⟩
 obtain ⟨a,rfl⟩:=v.exists_over hv
 rw [below_over_tower, ← map_inertia, ← map_inertia,map_restrictNormal_quotient]
lemma IPlace.restrictNormal_conjOver (w:IPlace M):
  (w.conjOver K).restrictNormal L=(w.below L).conjOver K:=by
 let:=Places.canonical K
 obtain ⟨v,hv⟩ : ∃ v:IPlace K,w.below K=v:=⟨_,rfl⟩
 obtain ⟨a,rfl⟩:=v.exists_over hv
 rw [below_over_tower, ← quotient_conj, ← quotient_conj,restrictNormal_quotient]
namespace FPlace
variable (w:FPlace M)
lemma restrictNormal_isArithFrobAt (σ:Gal(M/K)) (h:IsArithFrobAt (𝓞 K) σ w.asIdeal):
  IsArithFrobAt (𝓞 K) (σ.restrictNormal L) (w.below L).asIdeal:=by
 let:=Places.canonical K
 rw [isArithFrobAt_iff] at h ⊢
 intro x
 rw [below_below,asIdeal_below,Ideal.mem_under,map_sub,map_pow]
 have e:algebraMap (𝓞 L) (𝓞 M) (σ.restrictNormal L•x) =
   σ•algebraMap (𝓞 L) (𝓞 M) x:=
  Subtype.ext (σ.restrictNormal_commutes L x)
 rw [e]
 exact h _
lemma restrictNormal_frobOver_spec:
  IsArithFrobAt (𝓞 K) ((w.frobOver K).restrictNormal L) (w.below L).asIdeal:=
 w.restrictNormal_isArithFrobAt K L _ (w.frobOver_spec K)
lemma restrictNormal_frobOver:
  (w.frobOver K).restrictNormal L*((w.below L).frobOver K)⁻¹ ∈
   (w.below L).inertiaOver K:=
 IsArithFrobAt.mul_inv_mem_inertia (w.restrictNormal_frobOver_spec K L)
  ((w.below L).frobOver_spec K)
end FPlace
end Restrict
section Comap
variable (K L)
omit [NumberField K] [NumberField L] [Places L]
end Comap
namespace FPlace
variable (K L) (w:FPlace M) [IsGalois K M]
lemma frobOver_pow [Places K] (n:ℕ) (x:𝓞 M):
  (w.frobOver K ^ n)•x-x^((w.below K).q^n)∈w.asIdeal:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ',mul_smul,pow_succ,pow_mul]
   have h:=(isArithFrobAt_iff _ _).mp (w.frobOver_spec K) ((w.frobOver K ^ n)•x)
   rw [← Ideal.Quotient.eq] at h ih ⊢
   rw [h,map_pow,map_pow (Ideal.Quotient.mk _) (x^_),ih]
omit [NumberField K] [IsGalois K M] in
lemma mul_inv_mem_inertiaOver_iff (σ τ:Gal(M/K)):
  σ*τ⁻¹∈w.inertiaOver K ↔ ∀ x:𝓞 M,σ•x-τ•x∈w.asIdeal:=by
 change (∀ x:𝓞 M,(σ*τ⁻¹)•x-x∈w.asIdeal) ↔ _
 constructor
 · intro h x
   simpa only [mul_smul,inv_smul_smul] using h (τ•x)
 · intro h x
   simpa only [mul_smul,smul_inv_smul] using h (τ⁻¹•x)
variable [IsGalois L M]
end FPlace
end
namespace P2
structure FreqBox where
 x:ℝ
 y:ℝ
 h:ℝ
 xy:x<y
 len_le:y-x≤0.54
 pos:0<h
lemma FreqBox.ext {a₁ a₂:FreqBox}
  (h1:a₁.x=a₂.x) (h2:a₁.y=a₂.y) (h3:a₁.h=a₂.h):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [FreqBox.mk.injEq]
 exact ⟨h1,h2,h3⟩
namespace FreqBox
open Real Set
variable (B:FreqBox)
def len:=B.y-B.x
lemma len_pos:0<B.len:=sub_pos.mpr B.xy
lemma len_le':B.len≤0.54:=B.len_le
def μ:=B.h*B.len
def ν:=B.h*(exp B.y-exp B.x)
lemma μ_pos:0<B.μ:=mul_pos B.pos B.len_pos
lemma ν_pos:0<B.ν:=mul_pos B.pos <| sub_pos.mpr <| exp_lt_exp.mpr B.xy
lemma μ_mul_exp_le_ν:B.μ*exp B.x≤B.ν:=by
 rw [μ,ν,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ B.pos.le
 rw [le_sub_iff_add_le, ← add_one_mul, ← le_div_iff₀ (exp_pos _), ← exp_sub]
 exact add_one_le_exp B.len
lemma ν_le_μ_mul_exp:B.ν≤B.μ*exp B.y:=by
 rw [ν,μ,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ B.pos.le
 have he:=add_one_le_exp (B.x-B.y)
 rw [exp_sub,le_div_iff₀ (exp_pos _)] at he
 unfold len
 linarith only [he]
lemma log_two:(0.54:ℝ)<log 2:=by
 rw [← exp_lt_exp,exp_log (by norm_num:(0:ℝ)<2)]
 rw [show (0.54:ℝ)=0.27+0.27 by norm_num,exp_add]
 have h:=exp_bound_div_one_sub_of_interval (x:=0.27) (by norm_num) (by norm_num)
 exact lt_of_le_of_lt (mul_self_le_mul_self (exp_pos _).le h) (by norm_num)
lemma exp_lt:exp B.y<2*exp B.x:=by
 have h:=exp_lt_exp.mpr (B.len_le.trans_lt log_two)
 rwa [exp_log (by norm_num:(0:ℝ)<2),exp_sub,div_lt_iff₀ (exp_pos _)] at h
def band:=Ico B.x B.y
lemma band_nonempty:B.band.Nonempty:=nonempty_Ico.mpr B.xy
variable {B C:FreqBox}
lemma band_subset:B.band⊆C.band ↔ C.x≤B.x∧B.y≤C.y:=
 Ico_subset_Ico_iff B.xy
lemma band_eq:B.band=C.band ↔ B.x=C.x∧B.y=C.y:=by
 simp only [Subset.antisymm_iff,band_subset]
 exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨c.antisymm a,b.antisymm d⟩,fun ⟨a,b⟩ => by simp [a,b]⟩
lemma band_disjoint:Disjoint B.band C.band ↔ B.y≤C.x∨C.y≤B.x:=by
 simp [band,Ico_disjoint_Ico,or_comm,B.xy.not_ge,C.xy.not_ge]
instance:PartialOrder FreqBox where
 le B C:=B.band⊆C.band∧B.h≤C.h
 le_refl _:=⟨Subset.rfl,le_rfl⟩
 le_trans _ _ _ h g:=⟨h.1.trans g.1,h.2.trans g.2⟩
 le_antisymm _ _ h g:=
  let e:=band_eq.mp (h.1.antisymm g.1)
  FreqBox.ext e.1 e.2 (h.2.antisymm g.2)
lemma le_iff:B≤C ↔ B.band⊆C.band∧B.h≤C.h:=Iff.rfl
lemma len_mono (h:B.band⊆C.band):B.len≤C.len:=
 sub_le_sub (band_subset.mp h).2 (band_subset.mp h).1
lemma μ_mono (h:B≤C):B.μ≤C.μ:=
 mul_le_mul h.2 (len_mono h.1) B.len_pos.le C.pos.le
variable (B)
def trans (t:ℝ):FreqBox where
 x:=B.x+t
 y:=B.y+t
 h:=B.h
 xy:=by simpa using B.xy
 len_le:=by simpa using B.len_le
 pos:=B.pos
@[simp] lemma trans_x (t:ℝ):(B.trans t).x=B.x+t:=rfl
@[simp] lemma trans_y (t:ℝ):(B.trans t).y=B.y+t:=rfl
@[simp] lemma trans_h (t:ℝ):(B.trans t).h=B.h:=rfl
lemma mem_trans_band (t z:ℝ):z∈(B.trans t).band ↔ z-t∈B.band:=by
 simp [band,le_sub_iff_add_le,sub_lt_iff_lt_add]
@[simp] lemma trans_zero:B.trans 0=B:=by apply FreqBox.ext <;> simp
@[simp] lemma trans_len (t:ℝ):(B.trans t).len=B.len:=by simp [len]
@[simp] lemma trans_μ (t:ℝ):(B.trans t).μ=B.μ:=by simp [μ]
@[simp] lemma trans_ν (t:ℝ):(B.trans t).ν=B.ν*exp t:=by
 rw [ν,ν,trans_h,trans_y,trans_x,exp_add,exp_add]
 ring
def resize (h':ℝ) (hh:0<h'):FreqBox:={ B with h:=h',pos:=hh }
section
variable {h':ℝ} (hh:0<h')
@[simp] lemma resize_x:(B.resize h' hh).x=B.x:=rfl
@[simp] lemma resize_y:(B.resize h' hh).y=B.y:=rfl
@[simp] lemma resize_h:(B.resize h' hh).h=h':=rfl
@[simp] lemma resize_len:(B.resize h' hh).len=B.len:=rfl
@[simp] lemma resize_band:(B.resize h' hh).band=B.band:=rfl
@[simp] lemma resize_le_self:B.resize h' hh≤B ↔ h'≤B.h:=by simp [le_iff]
@[simp] lemma le_resize_self:B≤B.resize h' hh ↔ B.h≤h':=by simp [le_iff]
end
def ofLen (x len h:ℝ) (lpos:0<len) (llen:len≤0.54) (pos:0<h):FreqBox where
 x:=x
 y:=x+len
 h:=h
 xy:=by simpa
 len_le:=by simpa
 pos:=pos
section
variable (x l h:ℝ) (lp:0<l) (ll:l≤0.54) (hp:0<h)
@[simp] lemma ofLen_x:(ofLen x l h lp ll hp).x=x:=rfl
@[simp] lemma ofLen_y:(ofLen x l h lp ll hp).y=x+l:=rfl
@[simp] lemma ofLen_h:(ofLen x l h lp ll hp).h=h:=rfl
@[simp] lemma ofLen_len:(ofLen x l h lp ll hp).len=l:=by simp [len]
end
instance:Nonempty FreqBox:=⟨ofLen 0 _ 1 (by norm_num) le_rfl zero_lt_one⟩
end FreqBox
end CurveBSD.BSD.P2
end
