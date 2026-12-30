import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_EC_Extend
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_Transcendence_Geo_Analytic_SCV
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P002
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P006
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology
section Joint
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {x:F} {f:ℂ→ℂ→ℂ} {q a:ℂ}
def Joint (f:ℂ→ℂ→ℂ) (q a:ℂ):Prop :=
  AnalyticAt ℂ (fun p=>f p.1 p.2) (q,a)
lemma Joint.comp {g h:F→ℂ} (hf:Joint f (g x) (h x))
    (hg:AnalyticAt ℂ g x) (hh:AnalyticAt ℂ h x) :
    AnalyticAt ℂ (fun t=>f (g t) (h t)) x :=
  AnalyticAt.comp (f:=fun t=>(g t,h t)) hf (hg.prod hh)
lemma Joint.slice (hf:Joint f q a):AnalyticAt ℂ (f q) a :=
  hf.comp (g:=fun _=>q) (h:=id) analyticAt_const analyticAt_id
lemma Joint.deriv (hf:Joint f q a):Joint (fun t=>deriv (f t)) q a:=by
  let ev:((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ:=ContinuousLinearMap.apply ℂ _ (0,1)
  unfold Joint at *
  refine ((ev.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  rcases p with ⟨y,z⟩
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv.symm
lemma Joint.transp (hf:Joint f q a):Joint (Function.swap f) a q :=
  Joint.comp (g:=Prod.snd) (h:=Prod.fst) (x:=(a,q)) hf analyticAt_snd analyticAt_fst
lemma Joint.ana (hf:Joint f q a):AnalyticAt ℂ (fun p=>f p.1 p.2) (q,a):=hf
end Joint
namespace Poch
def P (q a:ℂ):ℂ := ∏' n:ℕ,(1 - a*q^n)
variable {q a:ℂ}
lemma P_joint (hq : ‖q‖ < 1) (a):Joint P q a:=by
  obtain ⟨r,hr,hr'⟩:=exists_between hq
  obtain ⟨C,hC⟩:=exists_gt ‖a‖
  let K:={p:ℂ × ℂ | ‖p.1‖ < r} ∩ {p | ‖p.2‖ < C}
  have ho:IsOpen K :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have h:HasProdLocallyUniformlyOn (fun n:ℕ=>fun p:ℂ × ℂ=>1 + -(p.2*p.1^n))
      (fun p=>P p.1 p.2) K:=by
    refine ((summable_geometric_of_lt_one ((norm_nonneg q).trans hr.le)
      hr').mul_left C).hasProdLocallyUniformlyOn_nat_one_add ho
        (.of_forall fun n p hp => ?_) (by fun_prop)
    rcases hp with ⟨hp,hp'⟩
    change ‖p.1‖ < r at hp
    change ‖p.2‖ < C at hp'
    rw [norm_neg,norm_mul,norm_pow]
    have:=(norm_nonneg a).trans hC.le
    gcongr
  exact Analytic.analyticOnNhd_of_limit h (.of_forall (fun s=>by
    dsimp
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact DifferentiableOn.mul (by fun_prop) ih)) ho _ ⟨hr,hC⟩
lemma P_prod (hq : ‖q‖ < 1) (a):HasProd (fun n:ℕ=>1 - a*q^n) (P q a) :=
  (multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)).hasProd
lemma P_rec (hq : ‖q‖ < 1) (a):P q a=(1-a)*P q (a*q):=by
  have tail:HasProd (fun n:ℕ=>1 - a*q^(n+1)) (P q (a*q)):=by
    simpa only [pow_succ',mul_assoc] using P_prod hq (a*q)
  refine (P_prod hq a).unique ?_
  simpa using HasProd.zero_mul (f:=fun n=>1-a*q^n) tail
lemma P_ne (hq : ‖q‖ < 1) (h:∀ n:ℕ,a*q^n≠1):P q a≠0:=by
  simp_rw [P,sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun n=>by rw [← sub_eq_add_neg];exact sub_ne_zero.mpr (h n).symm)
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)
lemma unit_ne (hq : ‖q‖ < 1) (ha : ‖a‖ < 1):P q a≠0:=by
  refine P_ne hq fun n=>ne_of_apply_ne norm ?_
  rw [norm_mul,norm_pow,norm_one]
  exact ((mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha).ne
@[simp] lemma P_zero (q):P q 0=1:=by simp [P]
lemma zero_P (a):P 0 a=1-a:=by rw [P_rec (by simp)];simp
def H (q a:ℂ):ℂ := -a*deriv (P q) a/P q a
def R (q a:ℂ):ℂ:=a*deriv (H q) a
def S (q a:ℂ):ℂ:=a*deriv (R q) a
def r (a:ℂ):ℂ:=a/(1-a)^2
def s (a:ℂ):ℂ:=a*(1+a)/(1-a)^3
lemma H_joint (hq : ‖q‖ < 1) (ha:P q a≠0):Joint H q a :=
  (analyticAt_snd.neg.mul (P_joint hq _).deriv.ana).div (P_joint hq _).ana ha
lemma R_joint (hq : ‖q‖ < 1) (ha:P q a≠0):Joint R q a :=
  analyticAt_snd.mul (H_joint hq ha).deriv.ana
lemma S_joint (hq : ‖q‖ < 1) (ha:P q a≠0):Joint S q a :=
  analyticAt_snd.mul (R_joint hq ha).deriv.ana
@[simp] lemma R_zero (q):R q 0=0:=zero_mul _
@[simp] lemma S_zero (q):S q 0=0:=zero_mul _
lemma ne_next (hq : ‖q‖ < 1) (ha:P q a≠0) :
    1-a≠0∧P q (a*q)≠0:=by
  rw [P_rec hq] at ha
  exact mul_ne_zero_iff.mp ha
private lemma step {f:ℂ→ℂ} (h:AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x=>f (x*q)) (deriv f (a*q)*q) a :=
  h.differentiableAt.hasDerivAt.comp (h:=fun x=>x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)
lemma H_rec (hq : ‖q‖ < 1) (ha:P q a≠0):H q a=a/(1-a)+H q (a*q):=by
  obtain ⟨hna,hn⟩:=ne_next hq ha
  have d:=(((hasDerivAt_id' a).const_sub 1).mul (step (P_joint hq (a*q)).slice))
  rw [H,H,(d.congr_of_eventuallyEq (.of_forall (P_rec hq))).deriv,P_rec hq a]
  field_simp
  ring
lemma R_rec (hq : ‖q‖ < 1) (ha:P q a≠0):R q a=r a+R q (a*q):=by
  obtain ⟨hna,hn⟩:=ne_next hq ha
  have d:=(((hasDerivAt_id' a).div ((hasDerivAt_id' a).const_sub 1) hna).add
    (step (H_joint hq hn).slice))
  have e:H q =ᶠ[𝓝 a] fun t=>t/(1-t)+H q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _=>H_rec hq)
  rw [R,R,r,(d.congr_of_eventuallyEq e).deriv]
  ring
lemma S_rec (hq : ‖q‖ < 1) (ha:P q a≠0):S q a=s a+S q (a*q):=by
  obtain ⟨hna,hn⟩:=ne_next hq ha
  have d:=(((hasDerivAt_id' a).div (((hasDerivAt_id' a).const_sub 1).pow 2)
    (pow_ne_zero _ hna)).add (step (R_joint hq hn).slice))
  have e:R q =ᶠ[𝓝 a] fun t=>r t+R q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _=>R_rec hq)
  rw [S,S,s,(d.congr_of_eventuallyEq e).deriv]
  norm_num
  field_simp
  ring
lemma r_double (ha:1-a≠0) (hb:1+a≠0):r a+r (-a)=4*r (a^2):=by
  unfold r
  rw [sub_neg_eq_add,show 1-a^2=(1-a)*(1+a) by ring]
  field_simp
  ring
lemma R_zero_q (ha:1-a≠0):R 0 a=r a:=by
  rw [R_rec (by simp) (by rwa [zero_P]),mul_zero,R_zero,add_zero]
lemma S_zero_q (ha:1-a≠0):S 0 a=s a:=by
  rw [S_rec (by simp) (by rwa [zero_P]),mul_zero,S_zero,add_zero]
open EisensteinSeries
open scoped ArithmeticFunction.sigma
lemma r_tsum (ha : ‖a‖ < 1) : ∑' c:ℕ+, ((c:ℕ):ℂ)*a^(c:ℕ)=r a:=by
  rw [r, ← tsum_coe_mul_geometric_of_norm_lt_one ha,
    tsum_pnat_eq_tsum_succ (f:=fun c=>((c:ℕ):ℂ)*a^c),
    (hasSum_coe_mul_geometric_of_norm_lt_one ha).summable.tsum_eq_zero_add]
  simp
lemma R_diag (hq : ‖q‖ < 1) :
    R q q = ∑' n:ℕ+, ((σ 1 (n:ℕ):ℕ):ℂ)*q^(n:ℕ):=by
  let g (n:ℕ) := ∑' c:ℕ+, ((c:ℕ):ℂ)^1*q^(n*(c:ℕ))
  let f (n:ℕ):=R q (q^(n+1))
  have hs:Summable (fun n=>g (n+1)) :=
    summable_pnat_iff_summable_succ.mp (summable_prod_mul_pow 1 hq).prod
  have hg n:g (n+1)=f n - f (n+1):=by
    have hn : ‖q^(n+1)‖ < 1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    simp only [g,pow_one,pow_mul,f]
    rw [r_tsum hn,R_rec hq (unit_ne hq hn), ← pow_succ,add_sub_cancel_right]
  have hf:Tendsto f atTop (𝓝 0):=by
    rw [← R_zero q]
    exact (R_joint hq (by simp)).slice.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1))
  rw [← tsum_prod_pow_eq_tsum_sigma 1 hq]
  change R q q = ∑' n:ℕ+, g n
  rw [tsum_pnat_eq_tsum_succ]
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  simp_rw [hg,Finset.sum_range_sub']
  rw [show R q q=f 0 - 0 by simp [f]]
  exact tendsto_const_nhds.sub hf
end Poch
open UpperHalfPlane Poch
def theta (t z:ℂ) :=
  ex (-(z/2))*P (ex t) (ex z)*P (ex t) (ex (t-z))/(-(tatePeriod)*P (ex t) (ex t)^2)
variable {τ:ℍ} {z:ℂ}
lemma P_diagne (τ:ℍ):P (ex τ) (ex τ)≠0 :=
  unit_ne (ex_lt τ) (ex_lt τ)
lemma theta_den (τ:ℍ) : -(tatePeriod)*P (ex τ) (ex τ)^2≠0 :=
  mul_ne_zero (neg_ne_zero.mpr tatePeriod_ne_zero) (pow_ne_zero _ (P_diagne τ))
lemma anaP {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x:F} {g h:F→ℂ} (hg:AnalyticAt ℂ g x) (hh:AnalyticAt ℂ h x) (hn : ‖g x‖ < 1) :
    AnalyticAt ℂ (fun t=>P (g t) (h t)) x :=
  (P_joint hn _).comp hg hh
lemma joint_theta (τ:ℍ) (z):Joint theta τ z:=by
  unfold Joint theta
  have h1:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex p.1) (τ,z):=(ex_ana _).comp analyticAt_fst
  have h2:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex p.2) (τ,z):=(ex_ana _).comp analyticAt_snd
  have h3:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex (-(p.2/2))) (τ,z) :=
    (ex_ana _).comp (analyticAt_snd.div analyticAt_const (by norm_num)).neg
  have h4:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex (p.1 - p.2)) (τ,z) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  exact ((h3.mul (anaP h1 h2 (ex_lt τ))).mul (anaP h1 h4 (ex_lt τ))).div
    (analyticAt_const.mul ((anaP h1 h1 (ex_lt τ)).pow 2)) (theta_den τ)
private lemma theta_odd_exp (τ:ℍ) (z:ℂ):theta τ z =
    (ex (-(z/2)) - ex (z/2))*(P (ex τ) (ex (τ+z))*P (ex τ) (ex (τ-z))) /
      (-(tatePeriod)*P (ex τ) (ex τ)^2):=by
  rw [theta,P_rec (ex_lt τ) (ex z),mul_comm (ex z), ← ex_add,
    ← mul_assoc,mul_one_sub, ← ex_add,show -(z/2)+z=z/2 by ring,mul_assoc]
lemma theta_neg (τ:ℍ) (z):theta τ (-z) = -theta τ z:=by
  rw [theta_odd_exp τ (-z),theta_odd_exp τ z,neg_div,neg_neg,sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring
lemma theta_zero (τ:ℍ):theta τ 0=0:=by rw [theta_odd_exp];simp
lemma theta_one (τ:ℍ) (z):theta τ (z+1) = -theta τ z:=by
        rw [theta,theta, ← sub_sub,ex_sub _ 1,ex_one,div_one,ex_add,ex_one,mul_one,add_div,neg_add,ex_add,ex_neg (1/2),ex_half]
        ring
lemma theta_tau (τ:ℍ) (z) :
    theta τ (z+τ) = -ex (-(τ/2) - z)*theta τ z:=by
  rw [neg_mul, ← mul_neg, ← theta_neg]
  unfold theta
  rw [show (τ:ℂ)-(z+τ) = -z by ring,sub_neg_eq_add,add_comm (τ:ℂ) z,
    show -((z+τ)/2)=(-(τ/2) - z) + -(-z/2) by ring,ex_add]
  ring
lemma P_nonzero (h:z∉lat τ):P (ex τ) (ex z)≠0:=by
  refine P_ne (ex_lt τ) fun n e=>h ?_
  rw [← ex_nat, ← ex_add,ex_eq_one] at e
  obtain ⟨m,e⟩:=e
  refine mem_lat.mpr ⟨-(n:ℤ),m, ?_⟩
  push_cast
  rw [← e]
  ring
lemma reflected_off (h:z∉lat τ):(τ:ℂ)-z∉lat τ:=by
  intro e
  exact h (by simpa using (lat τ).sub_mem (tau_mem τ) e)
lemma theta_ne (h:z∉lat τ):theta τ z≠0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_nonzero h))
    (P_nonzero (reflected_off h))) (theta_den τ)
lemma theta_zero_iff (τ:ℍ) (z):theta τ z=0↔z∈lat τ:=by
  refine ⟨fun h=>by_contradiction fun hz=>theta_ne hz h,fun hz => ?_⟩
  let f:=fun z=>theta τ z=0
  have h₁:Function.Periodic f 1:=fun w=>propext (by simp [f,theta_one])
  have hτ:Function.Periodic f τ:=fun w=>propext (by simp [f,theta_tau])
  obtain ⟨a,b,rfl⟩:=mem_lat.mp hz
  simpa [f] using Eq.mpr (((hτ.zsmul a).add_period (h₁.zsmul b)) 0) (theta_zero τ)
def thetaUnit (t z:ℂ) :=
  ex (-(z/2))*dslope ex 0 z*P (ex t) (ex (t+z))*P (ex t) (ex (t-z)) /
    ((tatePeriod)*P (ex t) (ex t)^2)
lemma theta_factor (τ:ℍ) (z):theta τ z=z*thetaUnit τ z:=by
  rw [theta,thetaUnit,P_rec (ex_lt τ) (ex z),mul_comm (ex z), ← ex_add,neg_mul,div_neg]
  have e:=sub_smul_dslope ex 0 z
  rw [sub_zero,smul_eq_mul,ex_zero] at e
  rw [← neg_sub, ← e]
  ring
lemma thetaUnit_zero (τ:ℍ):thetaUnit τ 0=1:=by
  have:=P_diagne τ
  simp [thetaUnit,(ex_deriv 0).deriv]
  field_simp
lemma ana_dslope {f:ℂ→ℂ} (h:AnalyticAt ℂ f z):AnalyticAt ℂ (dslope f z) z :=
  let ⟨_,hp⟩:=h;⟨_,hp.dslope_fslope⟩
lemma joint_thetaUnit (τ:ℍ):Joint thetaUnit τ 0:=by
  have hd:AnalyticAt ℂ (fun p:ℂ × ℂ=>dslope ex 0 p.2) (τ,0) :=
    (ana_dslope (ex_ana _)).comp (f:=Prod.snd) (x:=((τ:ℂ),0)) analyticAt_snd
  unfold Joint thetaUnit
  have h1:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex p.1) (τ,0):=(ex_ana _).comp analyticAt_fst
  have h3:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex (-(p.2/2))) (τ,0) :=
    (ex_ana _).comp (analyticAt_snd.div analyticAt_const (by norm_num)).neg
  have hadd:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex (p.1+p.2)) (τ,0) :=
    (ex_ana _).comp (analyticAt_fst.add analyticAt_snd)
  have hsub:AnalyticAt ℂ (fun p:ℂ × ℂ=>ex (p.1 - p.2)) (τ,0) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  exact (((h3.mul hd).mul (anaP h1 hadd (ex_lt τ))).mul (anaP h1 hsub (ex_lt τ))).div
    (analyticAt_const.mul ((anaP h1 h1 (ex_lt τ)).pow 2))
    (mul_ne_zero tatePeriod_ne_zero (pow_ne_zero _ (P_diagne τ)))
lemma deriv_theta_zero (τ:ℍ):HasDerivAt (theta τ) 1 0:=by
  rw [show theta τ=_ from funext (theta_factor τ)]
  simpa [thetaUnit_zero] using!
    (hasDerivAt_id' (0:ℂ)).mul (joint_thetaUnit τ).slice.differentiableAt.hasDerivAt
def L (t z:ℂ):=deriv (theta t) z/theta t z
lemma L_joint (h:z∉lat τ):Joint L τ z :=
  (joint_theta τ z).deriv.ana.div (joint_theta τ z).ana (theta_ne h)
lemma deriv_theta (h:z∉lat τ) :
    HasDerivAt (theta τ) (L τ z*theta τ z) z:=by
  rw [L,div_mul_cancel₀ _ (theta_ne h)]
  exact (joint_theta τ z).slice.differentiableAt.hasDerivAt
lemma off_add (h:z∉lat τ) {w} (hw:w∈lat τ):z+w∉lat τ :=
  fun e=>h (by simpa using (lat τ).sub_mem e hw)
lemma off_neg (h:z∉lat τ) : -z∉lat τ:=by simpa
lemma L_one (h:z∉lat τ):L τ (z+1)=L τ z:=by
  have d₁:=(deriv_theta (off_add h (one_lat τ))).comp_add_const z 1
  have e:=d₁.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_one τ)))
  rw [theta_one,mul_neg,neg_inj] at e
  exact mul_right_cancel₀ (theta_ne h) e
lemma L_tau (h:z∉lat τ):L τ (z+τ)=L τ z - (tatePeriod):=by
  have d₁:=(deriv_theta (off_add h (tau_mem τ))).comp_add_const z τ
  have d₂:=((ex_deriv _).comp z ((hasDerivAt_id' z).const_sub (-((τ:ℂ)/2)))).neg.mul
    (deriv_theta h)
  have e:=d₁.unique (d₂.congr_of_eventuallyEq (.of_forall (theta_tau τ)))
  apply mul_right_cancel₀ (theta_ne (off_add h (tau_mem τ)))
  rw [e,theta_tau]
  simp only [Function.comp_apply,Pi.neg_apply]
  ring
lemma L_neg (h:z∉lat τ):L τ (-z) = - L τ z:=by
  have d:=(deriv_theta (off_neg h)).comp (h:=Neg.neg) z (hasDerivAt_id' z).neg
  have e:=d.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_neg τ)))
  apply mul_right_cancel₀ (theta_ne h)
  rwa [theta_neg,mul_neg_one,mul_neg,neg_neg, ← neg_mul] at e
def L0 (t z:ℂ):=deriv (thetaUnit t) z/thetaUnit t z
lemma L0_joint (τ:ℍ):Joint L0 τ 0 :=
  (joint_thetaUnit τ).deriv.ana.div (joint_thetaUnit τ).ana (by simp [thetaUnit_zero])
lemma L_regular (h:z∉lat τ):L τ z=1/z+L0 τ z:=by
  have hne:=theta_ne h
  rw [theta_factor] at hne
  obtain ⟨hz,hu⟩:=mul_ne_zero_iff.mp hne
  have d:DifferentiableAt ℂ (thetaUnit τ) z:=by
    refine ((joint_theta τ z).slice.differentiableAt.div differentiableAt_id hz).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact ((div_eq_iff ht).mpr (by rw [theta_factor,mul_comm])).symm
  have e:=(deriv_theta h).unique (((hasDerivAt_id' z).mul d.hasDerivAt).congr_of_eventuallyEq
    (.of_forall (theta_factor τ)))
  rw [theta_factor] at e
  unfold L0
  field_simp
  linear_combination e
lemma L0_zero (τ:ℍ):L0 τ 0=0:=by
  have he:(fun z=>L0 τ (-z)) =ᶠ[𝓝[≠] 0] fun z => - L0 τ z:=by
    filter_upwards [punct_off (stdPair τ) 0] with z hz
    have h:=L_neg hz
    rw [L_regular (off_neg hz),L_regular hz,div_neg] at h
    linear_combination h
  have hc:=(L0_joint τ).slice.continuousAt
  have hg:ContinuousAt (fun z=>L0 τ (-z)) 0 :=
    ContinuousAt.comp (g:=L0 τ) (f:=Neg.neg) (by simpa) (by fun_prop)
  have e:=(fill_apply hg).symm.trans (fill_of_eq hc.neg he)
  simpa [CharZero.eq_neg_self_iff] using e
lemma L0_ana (h:z∉lat τ):AnalyticAt ℂ (L0 τ) z:=by
  have hz:z≠0:=fun e=>h (e ▸ (lat τ).zero_mem)
  refine ((L_joint h).slice.sub ((analyticAt_const (v:=(1:ℂ))).div analyticAt_id hz)).congr ?_
  filter_upwards [off_lat h] with x hx
  exact sub_eq_iff_eq_add'.mpr (L_regular hx)
lemma deriv_L_reg (h:z∉lat τ) :
    deriv (L τ) z = - (1/z^2)+deriv (L0 τ) z:=by
  have hz:z≠0:=fun e=>h (e ▸ (lat τ).zero_mem)
  have d:=(((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id' z) hz).add
    (L0_ana h).differentiableAt.hasDerivAt)
  simpa [div_eq_mul_inv] using (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _=>L_regular)).deriv
open PeriodPair
def eta (t:ℂ) := - deriv (L0 t) 0
lemma deriv_L_defect (hz:z∉lat τ) :
    -deriv (L τ) z - ℘[stdPair τ] z=eta τ:=by
  let f x := -deriv (L τ) x - ℘[stdPair τ] x
  have hd x (hx:x∉lat τ):=(L_joint hx).slice.differentiableAt.hasDerivAt
  have hp w c (hw:w∈lat τ)
      (he:∀ x,x∉lat τ→L τ (x+w)=L τ x - c) :
      Per f w:=by
    intro y
    filter_upwards [punct_off (stdPair τ) y] with x hx
    have e:=((hd _ (off_add hx hw)).comp_add_const x w).unique
      (((hd x hx).sub_const c).congr_of_eventuallyEq ((off_lat hx).mono he))
    simp [f,e,per_X hw x]
  have hτ:=hp τ (tatePeriod) (tau_mem τ) fun _=>L_tau
  have h1:=hp 1 0 (one_lat τ) fun _ h=>by rw [sub_zero,L_one h]
  have ha x (hx:x∉lat τ):AnalyticAt ℂ f x :=
    (L_joint hx).slice.deriv.neg.sub (ana_X hx)
  let g x := -deriv (L0 τ) x - (stdPair τ).weierstrassPExcept 0 x
  have hg:AnalyticAt ℂ g 0 :=
    (L0_joint τ).slice.deriv.neg.sub ((stdPair τ).analyticAt_weierstrassPExcept _)
  have he:f =ᶠ[𝓝[≠] 0] g:=by
    filter_upwards [punct_off (stdPair τ) 0] with x hx
    dsimp only [f,g]
    rw [deriv_L_reg hx,expand_X]
    ring
  have e:=elliptic_const (stdPair τ) hτ h1 (ext_lattice (L:=stdPair τ) hτ h1
    ⟨_,hg,he⟩ (fun x hx => .analytic (ha x hx))) z 0
  rw [fill_apply (ha z hz).continuousAt,fill_of_eq hg.continuousAt he] at e
  simpa only [f,g,eta,weierstrassPExcept_zero,sub_zero] using e
private lemma dP (h:z∉lat τ):HasDerivAt (fun w=>P (ex τ) (ex w))
    (-(tatePeriod)*H (ex τ) (ex z)*P (ex τ) (ex z)) z:=by
  convert! ((P_joint (ex_lt τ) (ex z)).slice.differentiableAt.hasDerivAt.comp
    (h:=ex) z (ex_deriv z)) using 1
  unfold H
  have:=P_nonzero h
  field_simp
lemma L_formula (h:z∉lat τ) :
    L τ z=(tatePeriod)*(-1/2 - H (ex τ) (ex z)+H (ex τ) (ex (τ-z))):=by
  have d:=((((ex_deriv _).comp z ((hasDerivAt_id' z).div_const 2).neg).mul (dP h)).mul
    ((dP (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).div_const
      (-(tatePeriod)*P (ex τ) (ex τ)^2)
  apply mul_right_cancel₀ (theta_ne h)
  rw [(deriv_theta h).unique d]
  simp only [Pi.mul_apply,Function.comp_apply,Pi.neg_apply,theta]
  ring
private lemma dH (h:z∉lat τ) :
    HasDerivAt (fun w=>H (ex τ) (ex w)) ((tatePeriod)*R (ex τ) (ex z)) z:=by
  convert! (((H_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h:=ex) z (ex_deriv z)) using 1
  unfold R;ring
lemma X_formula (h:z∉lat τ) : ℘[stdPair τ] z =
    (tatePeriod)^2*(R (ex τ) (ex z)+R (ex τ) (ex (τ-z))) - eta τ:=by
  have d:=(((dH h).const_sub (-1/2)).add
    ((dH (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul (tatePeriod)
  have d':=(d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _=>L_formula)).deriv
  rw [← deriv_L_defect h,d']
  ring
private lemma dR (h:z∉lat τ) :
    HasDerivAt (fun w=>R (ex τ) (ex w)) ((tatePeriod)*S (ex τ) (ex z)) z:=by
  convert! (((R_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h:=ex) z (ex_deriv z)) using 1
  unfold S;ring
lemma Y_formula (h:z∉lat τ) : ℘'[stdPair τ] z =
    (tatePeriod)^3*(S (ex τ) (ex z) - S (ex τ) (ex (τ-z))):=by
  have d:=(((dR h).add ((dR (reflected_off h)).comp z
    ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul ((tatePeriod)^2)).sub_const (eta τ)
  rw [(deriv_X h).unique (d.congr_of_eventuallyEq ((off_lat h).mono fun _=>X_formula))]
  ring
lemma eta_diag (τ:ℍ):eta τ=(tatePeriod)^2*(-1/12+2*R (ex τ) (ex τ)):=by
  let f z:=(stdPair τ).weierstrassPExcept 0 z+eta τ -
    (tatePeriod)^2*(R (ex τ) (ex (z+τ))+R (ex τ) (ex (τ-z)))
  have hc:ContinuousAt f 0:=by
    have hR (g:ℂ→ℂ) (hg:ContinuousAt g 0) (he:g 0=τ) :
        ContinuousAt (fun t=>R (ex τ) (ex (g t))) 0 :=
      ContinuousAt.comp (g:=R (ex τ)) (f:=fun t=>ex (g t))
        (by simpa [he] using (R_joint (ex_lt τ) (P_diagne τ)).slice.continuousAt)
        ((ex_ana _).continuousAt.comp hg)
    exact (((stdPair τ).analyticAt_weierstrassPExcept 0).continuousAt.add
      continuousAt_const).sub (continuousAt_const.mul
        ((hR _ (by fun_prop) (by simp)).add (hR _ (by fun_prop) (by simp))))
  have hf z (h:z∉lat τ):f z=(tatePeriod)^2*r (ex z) - 1/z^2:=by
    dsimp [f]
    have e:=X_formula h
    rw [expand_X,R_rec (ex_lt τ) (P_nonzero h), ← ex_add] at e
    linear_combination e
  have hd:ContinuousAt (fun z=>r (-ex z)) 0:=by
    have:=(ex_ana 0).continuousAt
    unfold r
    fun_prop (disch:=norm_num)
  have hd₂:=punct_inj (f:=(2*·)) (x:=0) (by fun_prop)
    (mul_right_injective₀ (by norm_num))
  have hn:∀ᶠ z in 𝓝[≠] 0,1+ex z≠0 :=
    (((ex_ana 0).continuousAt.const_add 1).eventually_ne (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have e:(fun z=>f z+(tatePeriod)^2*r (-ex z)) =ᶠ[𝓝[≠] 0] fun z=>4*f (2*z):=by
    filter_upwards [punct_off (stdPair τ) 0,hn,
      hd₂.eventually (punct_off (stdPair τ) _)] with z h hne h2
    rw [hf z h,hf _ h2,two_mul z,ex_add, ← sq, ← two_mul z,mul_pow]
    have ha:=(ne_next (ex_lt τ) (P_nonzero h)).1
    linear_combination (tatePeriod)^2*r_double ha hne
  have hj:ContinuousAt (fun z=>f (2*z)) 0:=ContinuousAt.comp
    (g:=f) (f:=(2*·)) (by simpa) (by fun_prop)
  have v:=(fill_apply (hc.add (hd.const_mul ((tatePeriod)^2)))).symm.trans
    (fill_of_eq (hj.const_mul 4) e)
  norm_num [f,r] at v
  linear_combination -v/3
open EisensteinSeries
lemma eta_E2 (τ:ℍ):eta τ = -((tatePeriod)^2)*E2 τ/12:=by
  rw [eta_diag,R_diag (ex_lt τ),E2_eq_tsum_cexp,ex,tatePeriod]
  ring
lemma eta_G2 (τ:ℍ):eta τ=G2 τ:=by
  rw [eta_diag,R_diag (ex_lt τ),G2_eq_tsum_cexp,riemannZeta_two,tate_sq,ex,tatePeriod]
  ring
lemma ana_eta (τ:ℍ):AnalyticAt ℂ eta (τ:ℂ) :=
  ((L0_joint τ).deriv.transp.slice).neg
lemma nearby_tau (τ:ℍ):∀ᶠ t:ℂ in 𝓝 (τ:ℂ), ∃ τ':ℍ,t=τ' :=
  (eventually_mem_set.mpr
    (isOpen_upperHalfPlaneSet.mem_nhds τ.2)).mono fun t ht=>⟨⟨t,ht⟩,rfl⟩
lemma nearby_off (h:z∉lat τ) :
    ∀ᶠ p:ℂ × ℂ in 𝓝 ((τ:ℂ),z), ∃ t:ℍ,p.1=t∧p.2∉lat t:=by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_theta τ z).ana.continuousAt.eventually_ne (theta_ne h)]
    with ⟨t,x⟩ ht he
  change ∃ t':ℍ,t=t' at ht
  obtain ⟨t,rfl⟩:=ht
  exact ⟨t,rfl,(theta_zero_iff _ _).not.mp he⟩
lemma nearby_lat (τ:ℍ) :
    ∀ᶠ p:ℂ × ℂ in 𝓝 ((τ:ℂ),0), ∃ t:ℍ,p.1=t∧(p.2∈lat t→p.2=0):=by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_thetaUnit τ).ana.continuousAt.eventually_ne (show _≠0 by simp [thetaUnit_zero])]
    with ⟨t,x⟩ ht he
  change ∃ t':ℍ,t=t' at ht
  obtain ⟨t,rfl⟩:=ht
  refine ⟨t,rfl,fun h => ?_⟩
  have:=(theta_zero_iff _ _).mpr h
  rw [theta_factor] at this
  exact (mul_eq_zero.mp this).resolve_right he
lemma X_joint (h:z∉lat τ) :
    Joint (fun t => ℘[stdPair (ofComplex t)]) τ z:=by
  refine ((L_joint h).deriv.ana.neg.sub ((ana_eta τ).comp
    (f:=Prod.fst) (x:=((τ:ℂ),z)) analyticAt_fst)).congr ?_
  filter_upwards [nearby_off h] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩:=ht
  change t=s at e
  subst t
  simp [← deriv_L_defect hx]
lemma Y_joint (h:z∉lat τ) :
    Joint (fun t => ℘'[stdPair (ofComplex t)]) τ z:=by
  simpa using (X_joint h).deriv
lemma X0_joint (τ:ℍ) :
    Joint (fun t=>(stdPair (ofComplex t)).weierstrassPExcept 0) τ 0:=by
  refine ((L0_joint τ).deriv.ana.neg.sub ((ana_eta τ).comp
    (f:=Prod.fst) (x:=((τ:ℂ),(0:ℂ))) analyticAt_fst)).congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩:=ht
  change t=s at e
  subst t
  by_cases h:x∈lat s
  · obtain rfl:x=0:=hx h
    simp [eta]
  · have e:=deriv_L_defect h
    rw [deriv_L_reg h,expand_X] at e
    simp
    linear_combination e
lemma Y0_joint (τ:ℍ) :
    Joint (fun t=>(stdPair (ofComplex t)).derivWeierstrassPExcept 0) τ 0:=by
  refine (X0_joint τ).deriv.ana.congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩:=ht
  change t=s at e
  subst t
  simp
  exact ((stdPair s).eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0)
    (fun h=>h.2 (hx h.1))
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair UpperHalfPlane
variable {x y z:ℂ} {τ:ℍ} {w:ℂ}
lemma hasDeriv_L (hx:x∉lat τ) :
    HasDerivAt (L τ) (- ℘[stdPair τ] x - eta τ) x:=by
  rw [show - ℘[stdPair τ] x - eta τ=deriv (L τ) x by rw [← deriv_L_defect hx];ring]
  exact (L_joint hx).slice.differentiableAt.hasDerivAt
lemma ne_of_off (hx:x∉lat τ):x≠0:=fun e=>hx (e ▸ (lat τ).zero_mem)
def kron (τ:ℍ) (x w:ℂ):=theta τ (x+w)/(theta τ x*theta τ w)
namespace Kron
lemma joint (hx:x∉lat τ) (hw:w∉lat τ) :
    Joint (kron τ) x w :=
  ((joint_theta τ _).slice.comp (analyticAt_fst.add analyticAt_snd)).div
    (((joint_theta τ _).slice.comp analyticAt_fst).mul
      ((joint_theta τ _).slice.comp analyticAt_snd)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
lemma symm (τ:ℍ) (x w:ℂ):kron τ x w=kron τ w x:=by
  rw [kron,kron,add_comm x,mul_comm]
lemma one (τ:ℍ) (x w:ℂ):kron τ (x+1) w=kron τ x w:=by
  simp [kron,add_right_comm x 1 w,theta_one]
lemma tau (τ:ℍ) (x w:ℂ):kron τ (x+τ) w=ex (-w)*kron τ x w:=by
  rw [kron,add_right_comm x _ w,theta_tau,theta_tau, ← sub_sub,
    sub_eq_add_neg _ w,ex_add, ← neg_mul,mul_assoc,mul_assoc,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _)),mul_div_assoc]
  rfl
def hat (τ:ℍ) (w x:ℂ) :=
  theta τ (x+w)/(thetaUnit τ x*theta τ w)
def reg (τ:ℍ) (w:ℂ):=dslope (hat τ w) 0
lemma hat_zero (hw:w∉lat τ):hat τ w 0=1:=by
  simp [hat,thetaUnit_zero,theta_ne hw]
lemma hat_ana (hw:w∉lat τ):AnalyticAt ℂ (hat τ w) 0 :=
  ((joint_theta τ _).slice.comp (analyticAt_id.add analyticAt_const)).div
    ((joint_thetaUnit τ).slice.mul analyticAt_const)
    (mul_ne_zero (by simp [thetaUnit_zero]) (theta_ne hw))
lemma hat_div (τ:ℍ) (x w:ℂ):kron τ x w=hat τ w x/x:=by
  rw [kron,theta_factor τ x,mul_assoc,hat,div_div,mul_comm x]
lemma reg_ana (hw:w∉lat τ):AnalyticAt ℂ (reg τ w) 0:=ana_dslope (hat_ana hw)
lemma reg_zero (hw:w∉lat τ):reg τ w 0=L τ w:=by
  have e:=L0_zero τ
  rw [L0,thetaUnit_zero,div_one] at e
  have d:=(deriv_theta (τ:=τ) (z:=0+w) (by simpa)).comp_add_const 0 w
  rw [reg,dslope_same]
  refine (d.div (((joint_thetaUnit τ).slice.differentiableAt.hasDerivAt).mul_const (theta τ w))
    (by simp [thetaUnit_zero,theta_ne hw])).deriv.trans ?_
  rw [e]
  simp [thetaUnit_zero]
  have:=theta_ne hw
  field_simp
lemma regular (hx:x≠0) (hw:w∉lat τ):kron τ x w=1/x+reg τ w x:=by
  have e:=sub_smul_dslope (hat τ w) 0 x
  rw [sub_zero,smul_eq_mul,hat_zero hw] at e
  rw [hat_div,reg]
  field_simp
  linear_combination -e
def d (τ:ℍ) (x w:ℂ):=deriv (kron τ x) w
lemma hasDeriv (hx:x∉lat τ) (hw:w∉lat τ) :
    HasDerivAt (kron τ x) (d τ x w) w :=
  (joint hx hw).slice.differentiableAt.hasDerivAt
lemma hasDeriv_swap (hx:x∉lat τ) (hw:w∉lat τ) :
    HasDerivAt (fun z=>kron τ z w) (d τ w x) x:=by
  simp_rw [symm τ _ w]
  exact hasDeriv hw hx
lemma d_eq (hx:x∉lat τ) (hw:w∉lat τ) :
    d τ x w=deriv (theta τ) (x+w)/(theta τ x*theta τ w) - L τ w*kron τ x w:=by
  have he:=((joint_theta τ (x+w)).slice.differentiableAt.hasDerivAt.comp_const_add x w).div
    ((deriv_theta hw).const_mul (theta τ x)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
  rw [(hasDeriv hx hw).unique he,kron]
  have:=theta_ne hx;have:=theta_ne hw
  field_simp
lemma d_swap (hx:x∉lat τ) (hw:w∉lat τ) :
    d τ w x=d τ x w+(L τ w - L τ x)*kron τ x w:=by
  rw [d_eq hx hw,d_eq hw hx,symm τ w x,add_comm w x,mul_comm (theta _ w)]
  ring
lemma d_log (hx:x∉lat τ) (hw:w∉lat τ) (hs:x+w∉lat τ) :
    d τ x w=(L τ (x+w) - L τ w)*kron τ x w:=by
  rw [d_eq hx hw,(deriv_theta hs).deriv,kron]
  ring
lemma d_one (τ:ℍ) (x w:ℂ):d τ (x+1) w=d τ x w:=by
  unfold d;rw [show kron τ (x+1)=_ from funext (one τ x)]
lemma d_tau (hx:x∉lat τ) (hw:w∉lat τ) :
    d τ (x+τ) w=ex (-w)*(d τ x w - tatePeriod*kron τ x w):=by
  have he:=((ex_deriv _).comp w (hasDerivAt_id' w).neg).mul (hasDeriv hx hw)
  rw [(hasDeriv (off_add hx (tau_mem τ)) hw).unique
    (he.congr_of_eventuallyEq (.of_forall (tau τ x)))]
  dsimp
  ring
lemma d_regular (hw:w∉lat τ) :
    ∃ f:ℂ→ℂ,AnalyticAt ℂ f 0∧f 0=deriv (L τ) w ∧
      (fun t=>d τ t w) =ᶠ[𝓝[≠] 0] f:=by
  let g (t:ℂ):=dslope (L τ) w (t+w)
  have hg:AnalyticAt ℂ g 0 :=
    (show AnalyticAt ℂ (dslope (L τ) w) (0+w) by simpa using ana_dslope (L_joint hw).slice).comp (f:=(· + w))
      (analyticAt_id.add analyticAt_const)
  refine ⟨_,hg.mul (hat_ana hw),by simp [g,hat_zero hw],?_⟩
  filter_upwards [punct_off (stdPair τ) 0,
    (punct_add 0 w).eventually (punct_off (stdPair τ) _)] with t ht hs
  rw [d_log ht hw hs, ← sub_smul_dslope,add_sub_cancel_right,smul_eq_mul,hat_div]
  dsimp only [Pi.mul_apply,g]
  have:=ne_of_off ht
  field_simp
private lemma kron_shift (τ:ℍ) (x y w p a:ℂ)
    (h:∀ t,kron τ (t+p) w=a*kron τ t w) :
    kron τ (x+p) w*kron τ (y-p) w=kron τ x w*kron τ y w:=by
  rw [h,mul_comm a,mul_assoc, ← h,sub_add_cancel]
lemma prod_neg (hx:x∉lat τ) (hw:w∉lat τ) :
    kron τ x w*kron τ (-x) w = ℘[stdPair τ] w - ℘[stdPair τ] x:=by
  let f t:=kron τ t w*kron τ (-t) w + ℘[stdPair τ] t
  have hp p a (hl:p∈lat τ) (h:∀ t,kron τ (t+p) w=a*kron τ t w) :
      Per f p := .of_periodic fun t=>by
    unfold f;rw [per_X hl t,neg_add, ← sub_eq_add_neg,kron_shift _ _ _ _ _ _ h]
  have h1:=hp 1 1 (one_lat τ) fun t=>by rw [one,one_mul]
  have hτ:=hp _ _ (tau_mem τ) fun t=>tau τ t w
  have hf t (ht:t∉lat τ):AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul
      ((joint (off_neg ht) hw).transp.slice.comp analyticAt_id.neg)).add (ana_X ht)
  have h0:ExtHol f 0:=by
    have hg:AnalyticAt ℂ (fun t=>reg τ w (-t)) 0 :=
      (show AnalyticAt ℂ (reg τ w) (-0) by simpa using reg_ana hw).comp analyticAt_id.neg
    let r t:=reg τ w (-t) - reg τ w t
    have ha:AnalyticAt ℂ (dslope r 0) 0:=ana_dslope (hg.sub (reg_ana hw))
    refine ⟨_,(ha.add ((reg_ana hw).mul hg)).add
      ((stdPair τ).analyticAt_weierstrassPExcept 0), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t≠0 at ht
    have he:dslope r 0 t=(reg τ w (-t) - reg τ w t)/t:=by
      rw [eq_div_iff ht,mul_comm,← smul_eq_mul]
      simpa [r] using sub_smul_dslope r 0 t
    dsimp only [Pi.add_apply,Pi.mul_apply,f]
    rw [he,regular ht hw,regular (neg_ne_zero.mpr ht) hw,expand_X]
    field_simp
    ring
  have e:=elliptic_const (stdPair τ) hτ h1
    (ext_lattice (L:=stdPair τ) hτ h1 h0 (fun t ht => .analytic (hf t ht))) x w
  rw [fill_apply (hf _ hx).continuousAt,fill_apply (hf _ hw).continuousAt] at e
  have hzero:kron τ (-w) w=0:=by simp [kron,theta_zero]
  simp only [f,hzero,mul_zero,zero_add] at e
  exact eq_sub_of_add_eq e
private lemma ext_symmetric {c:ℂ} {f:ℂ→ℂ} (hτ:Per f τ) (h1:Per f 1)
    (h0:ExtHol f 0) (hs:∀ t,f (c-t)=f t)
    (hf:∀ t,t∉lat τ→c-t∉lat τ→AnalyticAt ℂ f t) :
    ∀ t,ExtHol f t:=by
  have h t (ht:t∈lat τ):ExtHol f t :=
    (Per.lattice hτ h1 ht).neg.translate (by simpa)
  intro t
  by_cases ht:t∈lat τ
  · exact h t ht
  by_cases hct:c-t∈lat τ
  · exact ((h _ hct).comp (g:=(c-·)) (by fun_prop)
      (punct_inj (by fun_prop) sub_right_injective)).congr (.of_forall hs)
  exact .analytic (hf _ ht hct)
set_option maxHeartbeats 800000 in
lemma insert (hx:x∉lat τ) (hy:y∉lat τ) (hs:x+y∉lat τ) (hw:w∉lat τ) :
    kron τ x w*kron τ y w=(L τ x+L τ y)*kron τ (x+y) w - d τ (x+y) w:=by
  obtain ⟨c,rfl⟩:∃ c,y=c-x:=⟨x+y,by abel⟩
  rw [add_sub_cancel] at hs ⊢
  let f t:=kron τ t w*kron τ (c-t) w - (L τ t+L τ (c-t))*kron τ c w
  have sym t:f (c-t)=f t:=by unfold f;rw [sub_sub_cancel,mul_comm,add_comm]
  have hp (p a b:ℂ) (hK:∀ t,kron τ (t+p) w=a*kron τ t w)
      (hL:∀ t,t∉lat τ→L τ (t+p)=L τ t - b) :
      Per f p:=by
    intro u
    have ht:Tendsto (fun t=>c-t-p) (𝓝[≠] u) (𝓝[≠] (c-u-p)) :=
      (punct_sub _ _).comp (punct_inj (by fun_prop) sub_right_injective)
    filter_upwards [punct_off (stdPair τ) u,ht.eventually (punct_off (stdPair τ) _)]
      with t ht hct
    have e:=hL _ hct
    rw [sub_add_cancel] at e
    unfold f
    rw [← sub_sub,kron_shift _ _ _ _ _ _ hK,hL _ ht,e];ring
  have hτ:=hp _ _ _ (fun t=>tau τ t w) (fun _=>L_tau)
  have h1:=hp 1 1 0 (fun t=>by rw [one,one_mul]) (fun t ht=>by rw [L_one ht,sub_zero])
  let k t:=kron τ (c-t) w
  have hk t (ht:c-t∉lat τ):AnalyticAt ℂ k t :=
    (joint ht hw).transp.slice.comp (analyticAt_const.sub analyticAt_id)
  have hl t (ht:c-t∉lat τ):AnalyticAt ℂ (fun t=>L τ (c-t)) t :=
    (L_joint ht).slice.comp (analyticAt_const.sub analyticAt_id)
  have hf t (ht:t∉lat τ) (hct:c-t∉lat τ):AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul (hk t hct)).sub
      (((L_joint ht).slice.add (hl t hct)).mul analyticAt_const)
  have hc:c-0∉lat τ:=by simpa
  let g t:=reg τ w t*k t+dslope k 0 t - (L0 τ t+L τ (c-t))*kron τ c w
  have hg:AnalyticAt ℂ g 0 :=
    (((reg_ana hw).mul (hk _ hc)).add (ana_dslope (hk _ hc))).sub
      (((L0_joint τ).slice.add (hl _ hc)).mul analyticAt_const)
  have eq:f =ᶠ[𝓝[≠] 0] g:=by
    filter_upwards [punct_off (stdPair τ) 0] with t ht
    have hn:=ne_of_off ht
    have e:=sub_smul_dslope k 0 t
    rw [sub_zero,smul_eq_mul,show k 0=kron τ c w by simp [k]] at e
    unfold f g
    rw [regular hn hw,L_regular ht]
    change (_+_)*k t - _=_
    field_simp
    linear_combination -e
  have dg:g 0 = -d τ c w:=by
    have dk:=((hasDeriv_swap hc hw).comp (h:=(c-·)) 0 ((hasDerivAt_id' (0:ℂ)).const_sub c))
    have dk':deriv k 0 = -d τ w c:=by
      simpa using! dk.deriv
    unfold g
    rw [dslope_same,dk',d_swap hs hw,reg_zero hw,sub_zero,L0_zero,
      show k 0=kron τ c w by simp [k]]
    ring
  have e:=elliptic_const (stdPair τ) hτ h1
    (ext_symmetric hτ h1 ⟨_,hg,eq⟩ sym hf) x 0
  rw [fill_apply (hf _ hx hy).continuousAt,fill_of_eq hg.continuousAt eq,dg] at e
  exact sub_eq_iff_eq_add'.mp e
end Kron
namespace Chord
def m (τ:ℍ) (x y:ℂ):=2*(L τ (x+y) - L τ x - L τ y)
lemma symm (τ:ℍ) (x y:ℂ):m τ x y=m τ y x:=by
  rw [m,m,add_comm x];ring
open Kron
lemma slope (hx:x∉lat τ) (hy:y∉lat τ) (hs:x+y∉lat τ) :
    ℘'[stdPair τ] x - ℘'[stdPair τ] y =
      m τ x y*(℘[stdPair τ] x - ℘[stdPair τ] y):=by
  have hn:=off_neg hy
  have dx:=((hasDeriv hy hx).mul (hasDeriv hn hx)).unique
    (((deriv_X hx).sub_const _).congr_of_eventuallyEq ((off_lat hx).mono fun _=>prod_neg hy))
  have dy:=((hasDeriv_swap hy hx).mul
    ((hasDeriv_swap hn hx).comp y (hasDerivAt_id' y).neg)).unique
    (((deriv_X hy).const_sub _).congr_of_eventuallyEq ((off_lat hy).mono fun _ ht=>prod_neg ht hx))
  rw [← prod_neg hy hx,←dx,sub_eq_add_neg,←dy,d_swap hn hx,d_swap hy hx,
    d_log hy hx (add_comm x y ▸ hs),L_neg hy,add_comm y x,m]
  dsimp
  ring
lemma dm (hx:x∉lat τ) (hs:x+y∉lat τ) :
    HasDerivAt (fun t=>m τ t y) (2*(℘[stdPair τ] x - ℘[stdPair τ] (x+y))) x:=by
  convert! ((((hasDeriv_L hs).comp_add_const x y).sub (hasDeriv_L hx)).sub_const (L τ y)).const_mul 2 using 1
  ring
lemma tangent (hx:x∉lat τ) (hy:y∉lat τ) (hs:x+y∉lat τ) :
    6 * ℘[stdPair τ] x^2 - (stdPair τ).g₂/2 =
      2*(℘[stdPair τ] x - ℘[stdPair τ] (x+y))*(℘[stdPair τ] x - ℘[stdPair τ] y) +
        m τ x y * ℘'[stdPair τ] x:=by
  refine ((deriv_Y hx).sub_const (℘'[stdPair τ] y)).unique
    (((dm hx hs).mul ((deriv_X hx).sub_const _)).congr_of_eventuallyEq ?_)
  filter_upwards [off_lat hx,(continuousAt_id.add continuousAt_const).eventually (off_lat hs)]
    with t ht hty
  exact slope ht hy hty
private lemma X_add_aux (hx:x∉lat τ) (hy:y∉lat τ) (hs:x+y∉lat τ)
    (h : ℘[stdPair τ] x ≠ ℘[stdPair τ] y) :
    ℘[stdPair τ] (x+y)=m τ x y^2/4 - ℘[stdPair τ] x - ℘[stdPair τ] y:=by
  have d:=tangent hy hx (add_comm x y ▸ hs)
  rw [add_comm y x,symm] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (tangent hx hy hs - d+m τ x y*slope hx hy hs)/4
lemma X_add (hx:x∉lat τ) (hy:y∉lat τ) (hs:x+y∉lat τ) :
    ℘[stdPair τ] (x+y)=m τ x y^2/4 - ℘[stdPair τ] x - ℘[stdPair τ] y:=by
  refine (fill_apply (f:=fun t => ℘[stdPair τ] (t+y)) (x:=x)
    ((deriv_X hs).comp_add_const x y).continuousAt).symm.trans ?_
  refine fill_of_eq (g:=fun t=>m τ t y^2/4 - ℘[stdPair τ] t - ℘[stdPair τ] y) ?_ ?_
  · exact ((((dm hx hs).continuousAt.pow 2).div_const 4).sub (ana_X hx).continuousAt).sub
      continuousAt_const
  filter_upwards [punct_off (stdPair τ) x,
    (punct_add x y).eventually (punct_off (stdPair τ) _),
    (punct_sub x y).eventually (punct_off (stdPair τ) _)] with t ht h₁ h₂
  exact X_add_aux ht hy h₁ fun e=>(X_eq_iff ht hy).mp e |>.elim h₂ h₁
lemma Y_add (hx:x∉lat τ) (hy:y∉lat τ) (hs:x+y∉lat τ) :
    ℘'[stdPair τ] (x+y) =
      m τ x y*(℘[stdPair τ] x - ℘[stdPair τ] (x+y)) - ℘'[stdPair τ] x:=by
  have e:x + -(x+y) = -y:=by abel
  have hm:m τ x (-(x+y))=m τ x y:=by
    rw [m,m,e,L_neg hy,L_neg hs]
    ring
  rw [← hm, ← weierstrassP_neg _ (x+y), ← slope hx (off_neg hs) (by rw [e];exact off_neg hy),
    derivWeierstrassP_neg]
  ring
end Chord
structure IsChord (p x y x' y' x'' y'' m:ℂ):Prop where
  slope:y - y'=m*(x - x')
  tangent:x=x'→6*x^2 - p/2=m*y
  X:x''=m^2/4 - x - x'
  Y:y''=m*(x - x'') - y
lemma IsChord.scale {p x y x' y' x'' y'' m a:ℂ}
    (h:IsChord p x y x' y' x'' y'' m) (ha:a≠0) :
    IsChord (p/a^4) (x/a^2) (y/a^3) (x'/a^2) (y'/a^3) (x''/a^2) (y''/a^3) (m/a) where
  slope:=by rw [← sub_div,h.slope, ← sub_div];ring
  tangent he:=by
    have:=h.tangent ((div_left_inj₀ (pow_ne_zero 2 ha)).mp he)
    linear_combination (norm:=ring) this/a^4
  X:=by rw [h.X];ring
  Y:=by rw [h.Y];ring
variable {S:PeriodPair}
lemma exists_chord (hx:x∉S.lattice) (hy:y∉S.lattice) (hs:x+y∉S.lattice) :
    ∃ m,IsChord S.g₂ (℘[S] x) (℘'[S] x) (℘[S] y) (℘'[S] y) (℘[S] (x+y)) (℘'[S] (x+y)) m:=by
  obtain ⟨τ,a,h⟩:=exists_scale_std S
  obtain ⟨x,rfl⟩:∃ t,x=a*t:=⟨_,(mul_div_cancel₀ x h.ne).symm⟩
  obtain ⟨y,rfl⟩:∃ t,y=a*t:=⟨_,(mul_div_cancel₀ y h.ne).symm⟩
  rw [← mul_add] at hs ⊢
  rw [h.mem] at hx hy hs
  simp_rw [h.X,h.Y,h.g₂]
  refine ⟨_,IsChord.scale ⟨Chord.slope hx hy hs,fun e => ?_,
    Chord.X_add hx hy hs,Chord.Y_add hx hy hs⟩ h.ne⟩
  rw [Chord.tangent hx hy hs,e,sub_self,mul_zero,zero_add]
lemma punct_X (hy:y∉S.lattice) (x) :
    ∀ᶠ t in 𝓝[≠] x, ℘[S] t ≠ ℘[S] y:=by
  filter_upwards [punct_off S x,
    (punct_add x y).eventually (punct_off S _),
    (punct_sub x y).eventually (punct_off S _)] with t ht h₁ h₂ e
  exact (X_eq_iff ht hy).mp e |>.elim h₂ h₁
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open UpperHalfPlane
structure Theta where
  tau:ℍ
  s:ℂ
  sne:s≠0
  gauge:Bichar Pt ℂ
namespace Theta
variable (T:Theta)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
def coord:Z →ₗ[ℝ] ℂ where
  toFun z:=Z.v z*(T.tau:ℂ)+Z.u z
  map_add':=by intros;simp;ring
  map_smul':=by intros;simp [Complex.real_smul];ring
lemma coord_def (z):T.coord z=Z.v z*(T.tau:ℂ)+Z.u z:=rfl
instance:FiniteDimensional ℝ Z:=inferInstanceAs (FiniteDimensional ℝ (ℝ×ℝ))
lemma coord_bijective:Function.Bijective T.coord:=by
  constructor
  · intro x y h
    obtain ⟨e,f⟩:=indep_real T.tau h
    exact Z.ext f e
  · intro z
    let b:=z.im/T.tau.im
    refine ⟨Z.mk (z.re - b*T.tau.re) b, ?_⟩
    apply Complex.ext <;> simp [coord_def,b,T.tau.im_ne_zero]
def chart:Z ≃L[ℝ] ℂ :=
  ((LinearEquiv.ofBijective T.coord T.coord_bijective).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ T.s T.sne).restrictScalars ℝ)).toContinuousLinearEquiv
lemma chart_def (x):T.chart x=T.s*T.coord x:=rfl
@[simp] lemma coord_chart_symm (t):T.coord (T.chart.symm t)=t/T.s:=by
  rw [eq_div_iff T.sne,mul_comm, ← chart_def,T.chart.apply_symm_apply]
lemma coord_lat (x):T.coord x∈lat T.tau↔pr x=0:=by
  rw [mem_lat,pr_eq_zero_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a,T.coord_bijective.injective (by rw [← h];simp [coord_def])⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,a,by simp [coord_def]⟩
def q:Bichar Z ℂ where
  toFun x y:=Complex.exp (((Z.v x:ℂ)*T.coord y - Z.area (bar x) y)*(Real.pi*Complex.I)) *
    T.gauge (pr x) (pr y)
  nz:=by simp
  left x y z:=by
    rw [map_add pr,T.gauge.add_left,mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area];ring
  right x y z:=by
    rw [map_add pr,T.gauge.add_right,mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area];ring
def lin:Bichar Z ℂ where
  toFun x y:=Complex.exp (2*Real.pi*Complex.I*Z.v x*T.coord y)
  nz:=by simp
  left:=by intros;rw [← Complex.exp_add];congr 1;simp;ring
  right:=by intros;rw [← Complex.exp_add];congr 1;simp;ring
def frame:Bichar Z ℂ where
  toFun x y:=T.q x y*T.q y x/T.lin x y
  nz:=by simp
  left:=by intros;simp only [Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right];ring_nf
  right:=by intros;simp only [Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right];ring_nf
lemma frame_def (x y):T.frame x y=T.q x y*T.q y x/T.lin x y:=rfl
lemma frame_period {x} (hx:pr x=0) (y):T.frame x y=phase x y:=by
  rw [frame_def,div_eq_iff (T.lin.ne_zero x y),phase_def,bar_period hx]
  change (Complex.exp _*T.gauge (pr x) (pr y))*(Complex.exp _*T.gauge (pr y) (pr x))
    = Complex.exp _*Complex.exp _
  rw [hx,Bichar.zero_left,Bichar.zero_right,mul_one,mul_one,bar_period hx,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1;simp [coord_def,Z.area];ring
def sigma (x:Z):ℂ :=
  T.s*theta T.tau (T.coord x)*T.q x x
def psi (z x:Z):ℂ :=
  T.sigma (x+z)*phase z x
open PeriodPair
def x (p:Pt):ℂ :=
  ℘[stdPair T.tau] (T.coord p.up)/T.s^2
def y (p:Pt):ℂ :=
  ℘'[stdPair T.tau] (T.coord p.up)/(2*T.s^3)
def zeta (p:Pt):ℂ :=
  (L T.tau (T.coord p.up)+2*Real.pi*Complex.I*Z.v p.up)/T.s
end Theta
def eps (x:Z):ℂ :=
  turn (Z.u x^2+Z.u x*Z.v x+Z.v x^2)
def mult (l x:Z):ℂ :=
  eps l*phase l x
def Period (d:ℤ) (f:Z→ℂ):Prop :=
  ∀ ⦃l⦄, pr l=0 → ∀ x,f (l+x)=mult l x^d*f x
namespace Theta
variable (T:Theta)
open Classical in
def lead (x:Z):ℂ :=
  if pr x=0 then eps x else T.sigma x
def changeAt (d:ℤ) (z x y:Z):ℂ :=
  (T.q y y*T.frame x y)^d*(T.frame z y*phase z y)
def trace (d:ℤ) (z:Z) (f:Z→ℂ) (x:Z) (t:ℂ):ℂ :=
  f (x+T.chart.symm t)/T.changeAt d z x (T.chart.symm t)
def Hol (d:ℤ) (z:Z) (f:Z→ℂ) (x:Z):Prop :=
  AnalyticAt ℂ (T.trace d z f x) 0
structure Sec (d:ℤ) (z:Z) (f:Z→ℂ):Prop where
  per:Period d f
  hol:∀ x,T.Hol d z f x
def Regular (d:ℤ) (z:Z) (S:Set Z) (f:Z→ℂ):Prop :=
  ∃ k w g h,T.Sec (d+k) (z+w) g∧T.Sec k w h ∧
    ∀ x∈S,h x≠0∧g x=f x*h x
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
inductive World
  | inf (g:ℂ ≃+* ℂ)
  | fin {p:Nat.Primes} (g:ℂ ≃+* Cp p)
def World.v:World→AbsoluteValue ℂ ℝ
  | .inf g=>(NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin g=>(NormedField.toAbsoluteValue _).comp g.toRingHom.injective
def shortCurve (a b:ℤ):WeierstrassCurve ℤ:=⟨0,0,0,a,b⟩
def curveTrace (W:WeierstrassCurve ℤ) (p:Nat.Primes):ℤ :=
  (p.val:ℤ)+1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
structure Model where
  T:Theta
  (a b:ℤ)
  g2:(stdPair T.tau).g₂ = -4*(a:ℂ)*T.s^4
  g3:(stdPair T.tau).g₃ = -4*(b:ℂ)*T.s^6
  disc:4*a^3+27*b^2≠0
  auto:(ℂ ≃+* ℂ)→Pt ≃+ Pt
  auto_x:∀ g P,T.x (auto g P)=g (T.x P)
  auto_y:∀ g P,T.y (auto g P)=g (T.y P)
def Model.Good (E:Model) (p:Nat.Primes):Prop :=
  5≤p.val ∧ ¬(p.val:ℤ) ∣ 4*E.a^3+27*E.b^2
def Model.tr (E:Model):Nat.Primes→ℤ :=
  curveTrace (shortCurve E.a E.b)
structure Geo extends Model where
  delta:World→Pt→ℝ
  logN:World→Pt→ℝ
  metric:∀ w z,w.v (T.sigma z)=delta w (pr z)*Real.exp (logN w (pr z))
  quadratic:∀ w P Q,logN w (P+Q)+logN w (P-Q)=2*(logN w P+logN w Q)
  Cgeo:ℕ
  Cgeo_pos:0<Cgeo
  coeff:a.natAbs+b.natAbs≤Cgeo
  x_metric:∀ w P,P≠0 →
    delta w P^2*max 1 (w.v (T.x P))∈Set.Icc ((1:ℝ)/Cgeo) Cgeo
  arch_upper:∀ g P,delta (.inf g) P≤Cgeo * ‖auto g P‖
  arch_lower:∀ g P, ‖auto g P‖ ≤ Cgeo*delta (.inf g) P
  x_exact:∀ {p:Nat.Primes} (g:ℂ ≃+* Cp p) P,P≠0 →
    toModel.Good p∨1 < ‖g (T.x P)‖ →
    delta (.fin g) P^2*max 1 ‖g (T.x P)‖ = 1
structure Base extends Geo where
  r:ℕ
  r_pos:0<r
  seed:AddSubgroup Pt
  seed_torsion:∀ P∈seed,IsOfFinAddOrder P→P=0
  seed_fixed:∀ g P,P∈seed→auto g P=P
  vec:Pt →+ EuclideanSpace ℝ (Fin r)
  arch_seed:∀ g P,P∈seed→logN (.inf g) P = ‖vec P‖ ^ 2
  fin_seed:∀ {p:Nat.Primes} (g:ℂ ≃+* Cp p) P,P∈seed→logN (.fin g) P=0
  ell:Nat.Primes
  ell_large:11≤ell.val
  ell_good:toModel.Good ell
  ell_seed:∀ (g:ℂ ≃+* Cp ell) P,P∈seed→delta (.fin g) P<1
  rad:ℤ
  rad_ne:rad≠0
  ell_rad:¬ (ell.val:ℤ) ∣ rad
  root:ℂ
  root_sq:root^2=(rad:ℂ)
  bad:Finset Nat.Primes
  ell_bad:ell∈bad
  clean_good:∀ p,p∉bad→toModel.Good p
  clean_large:∀ p,p∉bad→11≤p.val
  clean_rad:∀ p,p∉bad → ¬ (p.val:ℤ) ∣ rad
  C:ℕ
  C_large:100≤C
  C_dom:r+Cgeo+bad.card+rad.natAbs≤C
  bad_le:∀ p∈bad,p.val≤C
  dense:∀ v, ∃ P∈seed,dist (vec P) v≤C
  sep:∀ p∈bad, ∀ (g:ℂ ≃+* Cp p) P,P≠0 →
    IsOfFinAddOrder P→1/(C:ℝ)≤delta (.fin g) P
namespace Base
variable (E:Base)
abbrev ℓ:ℕ:=E.ell.val
def level (n:ℕ):AddSubgroup Pt :=
  E.seed.comap (nsmulAddMonoidHom n)
def height (P:Pt):ℝ := ‖E.vec P‖ ^ 2
end Base
def fullLevel (E:Base) (k:ℕ):ℕ :=
  32*(E.ℓ^k)^32
def UnramifiedAt (K:Type*) [Field K] [CharZero K] (p:Nat.Primes):Prop :=
  ∀ (e:FinEmb K p) (σ:K ≃ₐ[ℚ] K),
    (∀ x, ‖e x‖ ≤ 1 → ‖e (σ x) - e x‖ < 1)→σ=1
structure Adequate (E:Base) (k:ℕ) (S:Subfield ℂ):Prop where
  nf:NumberField S
  gal:IsGalois ℚ S
  unr:∀ p,p∉E.bad→UnramifiedAt S p
  degree:Module.finrank ℚ S ∣ E.C*E.ℓ^(k*E.C)
  roots:∀ z:ℂ,z^((E.ℓ^k)^(256+E.ℓ))=1→z∈S
  root:E.root∈S
  x:∀ P∈E.level (fullLevel E k),E.T.x P∈S
  y:∀ P∈E.level (fullLevel E k),E.T.y P∈S
  sigma:∀ z,pr z∈E.level (fullLevel E k)→E.T.sigma z∈S
  phase:∀ z w,pr z∈E.level (fullLevel E k)→pr w∈E.level (fullLevel E k)→phase z w∈S
structure Env extends Base where
  sub:ℕ→Subfield ℂ
  adequate:∀ k,C≤k→Adequate toBase k (sub k)
structure Job (E:Env) where
  k:ℕ
  large:E.C≤k
namespace Job
variable {E:Env} (J:Job E)
def d:ℕ:=E.ℓ^J.k
def mainN:ℕ:=32*J.d^4
def fullN:ℕ:=32*J.d^32
def main:AddSubgroup Pt:=E.level J.mainN
def full:AddSubgroup Pt:=E.level J.fullN
def Test (p:Nat.Primes):Prop:=p∉E.bad∧p.val≤J.d
instance:NeZero J.k:=⟨(lt_of_lt_of_le (by decide:0<100) (E.C_large.trans J.large)).ne'⟩
lemma d_pos:0<J.d:=pow_pos E.ell.prop.pos _
instance:NeZero J.d:=⟨J.d_pos.ne'⟩
instance:NeZero J.mainN:=by unfold mainN;infer_instance
instance:NeZero J.fullN:=by unfold fullN;infer_instance
def b:Pt :=
  (exists_order (J.d^8) (pow_pos J.d_pos _)).choose
lemma b_order:addOrderOf J.b=J.d^8 :=
  (exists_order (J.d^8) (pow_pos J.d_pos _)).choose_spec
def K := ↥(E.sub J.k)
instance:Field J.K:=inferInstanceAs (Field ↥(E.sub J.k))
instance:NumberField J.K:=(E.adequate _ J.large).nf
instance:IsGalois ℚ J.K:=(E.adequate _ J.large).gal
def incl:J.K →+* ℂ:=(E.sub J.k).subtype
open Classical in
def read (x:ℂ):J.K :=
  if h:x∈E.sub J.k then
    show ↥(E.sub J.k) from ⟨x,h⟩
  else 0
abbrev Gal:=J.K ≃ₐ[ℚ] J.K
end Job
def Model.θ (E:Model) (p:Nat.Primes):ℝ :=
  Real.arccos (E.tr p/(2*Real.sqrt p.val))
namespace Base
variable (E:Base)
open Classical in
def flip (p:Nat.Primes):Bool :=
  decide (¬IsSquare (E.rad:ZMod p.val))
def angle (p:Nat.Primes):ℝ :=
  if E.flip p then E.θ p+Real.pi else E.θ p
def Untwisted:Prop:=E.rad=1
structure Matches (W:WeierstrassCurve ℤ) (r:ℕ):Prop where
  rank_or:r=0∨(r=E.r∧E.Untwisted)
  cos:∀ p,p∉E.bad →
    2*Real.sqrt p.val*Real.cos (E.angle p)=(curveTrace W p:ℝ)
end Base
def Admissible (W:WeierstrassCurve ℤ):Prop :=
  W.a₁=0∧W.a₂=0∧W.a₃=0∧W.Δ≠0
def Existence:Prop :=
  ∀ W:WeierstrassCurve ℤ,Admissible W → ∀ r:ℕ,
    ∀ P:Fin r→(W.map (Int.castRingHom ℚ)).toAffine.Point,LinearIndependent ℤ P →
    ∃ E:Env,E.Matches W r
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
@[simp] lemma eps_ne (l):eps l≠0:=turn_ne _
@[simp] lemma mult_ne (l x):mult l x≠0:=mul_ne_zero (eps_ne _) (phase.ne_zero _ _)
@[simp] lemma eps_zero:eps 0=1:=by simp [eps,AddChar.map_zero_eq_one]
@[simp] lemma eps_neg (l):eps (-l)=eps l:=by simp [eps]
@[simp] lemma mult_zero_left (x):mult 0 x=1:=by simp [mult]
@[simp] lemma mult_zero_right (l):mult l 0=eps l:=by simp [mult]
lemma eps_sq {l} (hl:pr l=0):eps l^2=1:=by
  obtain ⟨i,j,rfl⟩:=(pr_eq_zero_iff _).mp hl
  exact (turn_sq _).mpr ⟨i^2+i*j+j^2,by simp⟩
lemma eps_add {l k} (hl:pr l=0) (hk:pr k=0) :
    eps (l+k)=eps l*eps k*phase l k:=by
  rw [eps,eps,eps,phase_def,bar_period hl,bar_period hk,
      ←AddChar.map_add_eq_mul, ←AddChar.map_add_eq_mul]
  obtain ⟨a,b,rfl⟩:=(pr_eq_zero_iff _).mp hl
  obtain ⟨c,d,rfl⟩:=(pr_eq_zero_iff _).mp hk
  let i:=a*c+b*c+b*d
  have h:=(turn_sq i).mpr ⟨i,rfl⟩
  conv=>rhs;rw [← mul_one (turn _), ← h,sq (turn _), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1;simp [i,Z.area];ring
lemma eps_zsmul (n:ℤ) (l):eps (n•l)=eps l^(n^2):=by
  rw [eps,eps, ← AddChar.map_zsmul_eq_zpow]
  congr 1;simp;ring
lemma mult_add_left {l k} (hl:pr l=0) (hk:pr k=0) (x) :
    mult (l+k) x=mult l (k+x)*mult k x:=by
  simp only [mult,eps_add hl hk,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right]
  ring
lemma mult_add_right (l x y):mult l (x+y)=mult l x*phase l y:=by
  rw [mult,mult,phase.add_right,mul_assoc]
lemma mult_zsmul (n:ℤ) (l x):mult (n•l) (n•x)=mult l x^(n^2):=by
  rw [mult,mult,eps_zsmul,phase.zsmul_left,phase.zsmul_right,mul_zpow, ←zpow_mul,sq]
variable {d e:ℤ} {z w:Z} {f g:Z→ℂ}
lemma Period.congr (hf:Period d f) {x y} (h:pr x=pr y) :
    f x=mult (x-y) y^d*f y:=by
  simpa only [sub_add_cancel] using hf (l:=x-y) (by simp [h]) y
lemma Period.zero_iff (hf:Period d f) {x y} (h:pr x=pr y):f x=0↔f y=0:=by
  rw [hf.congr h]
  exact mul_eq_zero_iff_left (zpow_ne_zero _ (mult_ne _ _))
lemma Period.add (hf:Period d f) (hg:Period d g):Period d fun x↦f x+g x :=
  fun _ hl x↦by dsimp only;rw [hf hl,hg hl,mul_add]
lemma Period.mul (hf:Period d f) (hg:Period e g):Period (d+e) fun x↦f x*g x :=
  fun _ hl x↦by dsimp only;rw [hf hl,hg hl,mul_mul_mul_comm,zpow_add₀ (mult_ne _ _)]
lemma Period.div (hf:Period d f) (hg:Period e g):Period (d-e) fun x↦f x/g x :=
  fun _ hl x↦by dsimp only;rw [hf hl,hg hl,mul_div_mul_comm,zpow_sub₀ (mult_ne _ _)]
lemma Period.translate (hf:Period d f) (u:Z) :
    Period d fun x↦f (x+u)*phase (d•u) x :=
  fun {l} hl x↦by
    dsimp only
    rw [add_assoc,hf hl,mult_add_right,phase.add_right,phase.zsmul_left,phase_swap l u]
    ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.inv (Monomial.atom (phase u l)))) d) (Monomial.atom (f (x+u)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u l)) d) (Monomial.atom (phase (d•u) x)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.mul (Monomial.atom (f (x+u))) (Monomial.atom (phase (d•u) x)))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma Period.pull (hf:Period d f) (n:ℤ):Period (n^2*d) fun x↦f (n•x) :=
  fun {l} hl x↦by dsimp only;rw [smul_add,hf (by simp [hl]),mult_zsmul, ←zpow_mul]
namespace Theta
variable (T:Theta)
@[simp] lemma changeAt_ne (d z x y):T.changeAt d z x y≠0 :=
  mul_ne_zero (zpow_ne_zero _ (by simp)) (by simp)
@[simp] lemma trace_zero (d z f x):T.trace d z f x 0=f x:=by simp [trace,changeAt]
lemma trace_const (c x):T.trace 0 0 (fun _↦c) x=fun _↦c:=by
  funext;simp [trace,changeAt]
lemma trace_add (d z f g x) :
    T.trace d z (fun y↦f y+g y) x=fun t↦T.trace d z f x t+T.trace d z g x t:=by
  funext;exact add_div ..
lemma trace_mul (d e z w f g x) :
    T.trace (d+e) (z+w) (fun y↦f y*g y) x =
      fun t↦T.trace d z f x t*T.trace e w g x t:=by
  funext;simp only [trace,changeAt,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right];((rename_i _ri0;apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.atom (f (x+T.chart.symm _ri0))) (Monomial.atom (g (x+T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) (d+e)) (Monomial.mul (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (T.frame w (T.chart.symm _ri0)))) (Monomial.mul (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))) (Monomial.mul (Monomial.div (Monomial.atom (f (x+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.div (Monomial.atom (g (x+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) e) (Monomial.mul (Monomial.atom (T.frame w (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma trace_div (d e z w f g x) :
    T.trace (d-e) (z-w) (fun y↦f y/g y) x =
      fun t↦T.trace d z f x t/T.trace e w g x t:=by
  funext;simp only [trace,changeAt,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right];((rename_i _ri0;apply (Monomial.prove (Monomial.div (Monomial.div (Monomial.atom (f (x+T.chart.symm _ri0))) (Monomial.atom (g (x+T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) (d - e)) (Monomial.mul (Monomial.div (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (T.frame w (T.chart.symm _ri0)))) (Monomial.div (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))) (Monomial.div (Monomial.div (Monomial.atom (f (x+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.div (Monomial.atom (g (x+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) e) (Monomial.mul (Monomial.atom (T.frame w (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma trace_translate (d z f u x) :
    T.trace d (z+d•u) (fun y↦f (y+u)*phase (d•u) y) x =
      fun t↦T.trace d z f (x+u) t*phase (d•u) x:=by
  funext;simp only [trace,changeAt,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right]
  rw [add_right_comm];((rename_i _ri0;apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.atom (f (x+u+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u x)) d) (Monomial.int_pow (Monomial.atom (phase u (T.chart.symm _ri0))) d))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.int_pow (Monomial.atom (T.frame u (T.chart.symm _ri0))) d)) (Monomial.mul (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.int_pow (Monomial.atom (phase u (T.chart.symm _ri0))) d))))) (Monomial.mul (Monomial.div (Monomial.atom (f (x+u+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (T.frame x (T.chart.symm _ri0))) (Monomial.atom (T.frame u (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.int_pow (Monomial.atom (phase u x)) d)))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma trace_pull (d z f) (n:ℤ) (x) :
    T.trace (n^2*d) (n•z) (fun y↦f (n•y)) x =
      fun t↦T.trace d z f (n•x) (n•t):=by
  funext;simp only [trace,changeAt,map_zsmul,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right,smul_add];((rename_i _ri0;apply (Monomial.prove (Monomial.div (Monomial.atom (f (n•x+n•T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) (n^2*d)) (Monomial.mul (Monomial.int_pow (Monomial.atom (T.frame z (T.chart.symm _ri0))) n) (Monomial.int_pow (Monomial.atom (phase z (T.chart.symm _ri0))) n)))) (Monomial.div (Monomial.atom (f (n•x+n•T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.int_pow (Monomial.int_pow (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) n) n) (Monomial.int_pow (Monomial.int_pow (Monomial.atom (T.frame x (T.chart.symm _ri0))) n) n)) d) (Monomial.mul (Monomial.int_pow (Monomial.atom (T.frame z (T.chart.symm _ri0))) n) (Monomial.int_pow (Monomial.atom (phase z (T.chart.symm _ri0))) n)))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma trace_period (hf:Period d f) {l} (hl:pr l=0) (z x) :
    T.trace d z f (l+x)=fun t↦mult l x^d*T.trace d z f x t:=by
  funext;simp only [trace,changeAt]
  rw [add_assoc,hf hl,mult_add_right,Bichar.add_left,T.frame_period hl]
  ((rename_i _ri0;apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) d) (Monomial.atom (f (x+T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.div (Monomial.atom (f (x+T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0))))))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma trace_phase_sq {l} (hl:pr l=0) (x) :
    T.trace 0 l (fun y↦phase l y^2) x=fun _↦phase l x^2:=by
  funext;simp only [trace,changeAt,zpow_zero,one_mul,frame_period _ hl,phase.add_right]
  ((rename_i _ri0;apply (Monomial.prove (Monomial.div (Monomial.nat_pow (Monomial.mul (Monomial.atom (phase l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) 2) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (phase l (T.chart.symm _ri0))))) (Monomial.nat_pow (Monomial.atom (phase l x)) 2))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma tendsto_inc (x):Tendsto (fun t↦x+T.chart.symm t) (𝓝 0) (𝓝 x):=by
  simpa using tendsto_const_nhds (x:=x) |>.add (T.chart.symm.continuous.tendsto 0)
lemma tends_inc_ne (x) :
    Tendsto (fun t↦x+T.chart.symm t) (𝓝[≠] 0) (𝓝[≠] x) :=
  (T.tendsto_inc x).inf <| tendsto_principal_principal.mpr fun t ht↦by
    simpa using ht
lemma tends_back (x):Tendsto (fun y↦T.chart (y-x)) (𝓝 x) (𝓝 0):=by
  have a:Continuous (fun y↦T.chart (y-x)):=by fun_prop
  simpa using a.tendsto x
lemma sec_const (c):T.Sec 0 0 fun _↦c where
  per _ hl x:=by simp
  hol x:=by rw [Hol,trace_const];exact analyticAt_const
lemma sec_zero (d z):T.Sec d z fun _↦0 where
  per _ hl x:=by simp
  hol x:=by
    unfold Hol trace;simp only [zero_div]
    exact analyticAt_const
lemma sec_phase_sq {l} (hl:pr l=0):T.Sec 0 l fun y↦phase l y^2 where
  per _ he x:=by simp [phase.add_right,mul_pow,phase_sq_period hl he]
  hol x:=by rw [Hol,trace_phase_sq _ hl];exact analyticAt_const
variable {T} {x:Z}
lemma Hol.ana (hf:T.Hol d z f x):AnalyticAt ℂ (T.trace d z f x) 0:=hf
lemma Hol.congr (hf:T.Hol d z f x) (e:f =ᶠ[𝓝 x] g):T.Hol d z g x :=
  hf.ana.congr <| ((T.tendsto_inc x).eventually e).mono fun _ et↦by
    unfold trace;rw [et]
lemma Hol.add (hf:T.Hol d z f x) (hg:T.Hol d z g x) :
    T.Hol d z (fun y↦f y+g y) x:=by
  rw [Hol,trace_add];exact hf.ana.add hg.ana
lemma Hol.mul (hf:T.Hol d z f x) (hg:T.Hol e w g x) :
    T.Hol (d+e) (z+w) (fun y↦f y*g y) x:=by
  rw [Hol,trace_mul];exact hf.ana.mul hg.ana
lemma Hol.div (hf:T.Hol d z f x) (hg:T.Hol e w g x) (ne:g x≠0) :
    T.Hol (d-e) (z-w) (fun y↦f y/g y) x:=by
  rw [Hol,trace_div];exact hf.ana.div hg.ana (by simpa)
lemma Hol.translate {u} (hf:T.Hol d z f (x+u)) :
    T.Hol d (z+d•u) (fun y↦f (y+u)*phase (d•u) y) x:=by
  rw [Hol,trace_translate];exact hf.ana.mul analyticAt_const
lemma Hol.pull {n:ℤ} (hf:T.Hol d z f (n•x)) :
    T.Hol (n^2*d) (n•z) (fun y↦f (n•y)) x:=by
  rw [Hol,trace_pull]
  exact hf.ana.comp_of_eq (f:=fun t↦n•t)
    (by simp only [zsmul_eq_mul];fun_prop) (smul_zero _)
lemma Hol.period (hf:T.Hol d z f x) (hp:Period d f) {y} (h:pr y=pr x) :
    T.Hol d z f y:=by
  rw [Hol, ←sub_add_cancel y x,trace_period _ hp (by simp [h])]
  exact analyticAt_const.mul hf.ana
lemma Hol.tendsto (hf:T.Hol d z f x) :
    Tendsto (T.trace d z f x) (𝓝 0) (𝓝 (f x)):=by
  simpa using hf.ana.continuousAt.tendsto
lemma Hol.eventually_ne (hf:T.Hol d z f x) (hx:f x≠0):∀ᶠ y in 𝓝 x,f y≠0:=by
  filter_upwards [(T.tends_back x).eventually (hf.tendsto.eventually_ne hx)] with y hy
  rw [trace,T.chart.symm_apply_apply,add_sub_cancel] at hy
  exact left_ne_zero_of_mul (by rwa [← div_eq_mul_inv]:f y*_≠0)
lemma Hol.eq (hf:T.Hol d z f x) (hg:T.Hol d z g x) (h:f =ᶠ[𝓝[≠] x] g):f x=g x:=by
  have t:T.trace d z f x =ᶠ[𝓝[≠] 0] T.trace d z g x :=
    ((T.tends_inc_ne x).eventually h).mono fun _ ht↦by rw [trace,trace,ht]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) t
lemma Sec.adjust (hf:T.Sec d z f) (hd:d=e) (hz:z=w):T.Sec e w f:=hd ▸ hz ▸ hf
lemma Sec.congr (hf:T.Sec d z f) (h:∀ x,f x=g x):T.Sec d z g:=funext h ▸ hf
lemma Sec.add (hf:T.Sec d z f) (hg:T.Sec d z g):T.Sec d z fun x↦f x+g x :=
  ⟨hf.per.add hg.per,fun x↦(hf.hol x).add (hg.hol x)⟩
lemma Sec.mul (hf:T.Sec d z f) (hg:T.Sec e w g):T.Sec (d+e) (z+w) fun x↦f x*g x :=
  ⟨hf.per.mul hg.per,fun x↦(hf.hol x).mul (hg.hol x)⟩
lemma Sec.div (hf:T.Sec d z f) (hg:T.Sec e w g) (ne:∀ x,g x≠0) :
    T.Sec (d-e) (z-w) fun x↦f x/g x :=
  ⟨hf.per.div hg.per,fun x↦(hf.hol x).div (hg.hol x) (ne x)⟩
lemma Sec.translate (hf:T.Sec d z f) (u) :
    T.Sec d (z+d•u) fun x↦f (x+u)*phase (d•u) x :=
  ⟨hf.per.translate u,fun x↦(hf.hol (x+u)).translate⟩
lemma Sec.pull (hf:T.Sec d z f) (n:ℤ) :
    T.Sec (n^2*d) (n•z) fun x↦f (n•x) :=
  ⟨hf.per.pull n,fun _↦(hf.hol _).pull⟩
lemma Sec.pull_nat (hf:T.Sec d z f) (n:ℕ) :
    T.Sec ((n:ℤ)^2*d) (n•z) fun x↦f (n•x):=by simpa using hf.pull n
lemma Sec.flip (hf:T.Sec d z f):T.Sec d (-z) fun x↦f (-x):=by simpa using hf.pull (-1)
lemma Sec.relabel (hf:T.Sec d z f) (h:pr w=pr z) :
    T.Sec d w fun x↦f x*phase (w-z) x^2 :=
  (hf.mul (T.sec_phase_sq (by simp [h]))).adjust (add_zero _) (add_sub_cancel ..)
lemma Sec.const_mul (hf:T.Sec d z f) (c:ℂ):T.Sec d z fun x↦c*f x :=
  ((T.sec_const c).mul hf).adjust (zero_add _) (zero_add _)
lemma Sec.mul_const (hf:T.Sec d z f) (c:ℂ):T.Sec d z fun x↦f x*c :=
  (hf.mul (T.sec_const c)).adjust (add_zero _) (add_zero _)
lemma Sec.div_const (hf:T.Sec d z f) (c:ℂ):T.Sec d z fun x↦f x/c:=by
  simp only [div_eq_mul_inv];exact hf.mul_const _
lemma Sec.neg (hf:T.Sec d z f):T.Sec d z fun x ↦ - f x:=by simpa using hf.const_mul (-1)
lemma Sec.sub (hf:T.Sec d z f) (hg:T.Sec d z g):T.Sec d z fun x↦f x - g x:=by
  simp only [sub_eq_add_neg];exact hf.add hg.neg
lemma Sec.pow (hf:T.Sec d z f) (n:ℕ):T.Sec (n*d) (n•z) fun x↦f x^n:=by
  induction n with
  | zero=>simpa using T.sec_const 1
  | succ n ih =>
    simpa only [Nat.cast_succ,add_mul,one_mul,succ_nsmul,pow_succ] using ih.mul hf
def space (T:Theta) (d:ℤ) (z:Z):Submodule ℂ (Z→ℂ):={
        carrier:={f | T.Sec d z f},add_mem':=Sec.add
        zero_mem':=T.sec_zero d z
        smul_mem' _ _ hf:=Sec.const_mul hf _ }
lemma mem_space:f∈T.space d z↔T.Sec d z f := .rfl
lemma space_sec (f:T.space d z):T.Sec d z f.val:=f.property
variable {ι:Type*}
lemma Sec.sum {s:Finset ι} {f:ι→Z→ℂ} (h:∀ i∈s,T.Sec d z (f i)) :
    T.Sec d z fun x ↦ ∑ i∈s,f i x :=
  Sec.congr (mem_space.mp ((T.space d z).sum_mem h)) fun _↦Finset.sum_apply ..
lemma Sec.prod {s:Finset ι} {f:ι→Z→ℂ} {d:ι→ℤ} {z:ι→Z}
    (h:∀ i∈s,T.Sec (d i) (z i) (f i)) :
    T.Sec (∑ i∈s,d i) (∑ i∈s,z i) fun x ↦ ∏ i∈s,f i x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using T.sec_const 1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj↦h j (by simp [hj])))
lemma sec_of_pull {n:ℕ} (hn:n≠0) (hp:Period d f)
    (hf:T.Sec ((n:ℤ)^2*d) (n•z) (fun x↦f (n•x))):T.Sec d z f:=by
  refine ⟨hp,fun x ↦ ?_⟩
  let:NeZero n:=⟨hn⟩
  have h:=(hf.hol (Z.frac n x)).ana.comp_of_eq (f:=fun t↦t/(n:ℂ)) (x:=(0:ℂ))
    analyticAt_id.div_const (zero_div _)
  refine h.congr <| .of_forall fun t ↦ ?_
  have e:=T.trace_pull d z f n (Z.frac n x)
  simp only [natCast_zsmul,Z.nsmul_frac] at e
  rw [Function.comp_apply,e]
  dsimp only
  rw [nsmul_eq_mul,mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn)]
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
def discriminant (a b:ℤ):ℤ := -16*(4*a^3+27*b^2)
def Smooth (a b:ℤ) (F:Type*) [Field F]:Prop :=
  (discriminant a b:F)≠0
variable {F K:Type*} [Field F] [Field K] {a b:ℤ}
lemma smooth_char_zero [CharZero F] (h:4*a^3+27*b^2≠0):Smooth a b F:=by
  rw [Smooth,Int.cast_ne_zero]
  exact mul_ne_zero (by decide) h
lemma discriminant_cast (a b) :
    (discriminant a b:F) = -16*(4*(a:F)^3+27*(b:F)^2):=by
  simp [discriminant]
lemma Smooth.two (h:Smooth a b F):(2:F)≠0:=by
  rw [Smooth,discriminant_cast,show (16:F)=2^4 by ring] at h
  intro e
  rw [e] at h
  simp at h
lemma Smooth.disc (h:Smooth a b F):4*(a:F)^3+27*(b:F)^2≠0:=by
  rw [Smooth,discriminant_cast] at h
  exact right_ne_zero_of_mul h
lemma Smooth.map_iff (j:F →+* K):Smooth a b K↔Smooth a b F:=by
  rw [Smooth,Smooth,←map_intCast j]
  exact map_ne_zero_iff _ j.injective
def On (a b:ℤ) (x y:F):=y^2=x^3+a*x+b
namespace On
variable {x y:F}
lemma map_iff (j:F →+* K):On a b (j x) (j y)↔On a b x y:=by
  unfold On
  rw [←map_intCast j a,←map_intCast j b, ←map_pow, ←map_pow, ←map_mul, ←map_add, ←map_add,
    j.injective.eq_iff]
lemma map (h:On a b x y) (j:F →+* K):On a b (j x) (j y) :=
  (map_iff j).mpr h
lemma discriminant_expansion (h:On a b x y) :
    let d:=3*x^2+a
    (discriminant a b:F) =
      d^2*(16*((3*x)^2-4*d)) +
        (2*y)^2*(4*(-4*(3*x)^3-27*y^2+18*(3*x)*d)):=by
  dsimp only
  rw [discriminant_cast,mul_pow 2 y,h]
  ring
lemma smooth (h:On a b x y) (s:Smooth a b F) :
    3*x^2+a≠0∨2*y≠0:=by
  by_contra! hh
  exact s (by rw [h.discriminant_expansion,hh.1,hh.2];ring)
end On
structure Slope (a:ℤ) (x y u v m:F):Prop where
  slope:m*(x-u)=y-v
  dual:m*(y+v)=x^2+x*u+u^2+a
structure Chord (a:ℤ) (x y u v X Y m:F):Prop extends Slope a x y u v m where
  sum:X=m^2 - x - u
  last:Y=m*(x-X) - y
namespace Slope
variable {x y u v m n:F}
lemma of_ne (hxy:On a b x y) (huv:On a b u v) (h:x≠u)
    (hm:m*(x-u)=y-v):Slope a x y u v m:=by
  refine ⟨hm,mul_right_cancel₀ (sub_ne_zero.mpr h) ?_⟩
  unfold On at *
  linear_combination hxy - huv+(y+v)*hm
lemma self (hm:m*(2*y)=3*x^2+a):Slope a x y x y m :=
  ⟨by ring,by linear_combination hm⟩
lemma nonvertical (h:Slope a x y u v m) (s:Smooth a b F) (hxy:On a b x y) :
    x≠u∨y+v≠0:=by
  by_contra! hh
  rcases hh with ⟨rfl,e⟩
  have yv:y=v:=sub_eq_zero.mp (by rw [←h.slope];ring)
  rcases hxy.smooth s with hz|hz
  · apply hz
    linear_combination -h.dual+m*e
  · exact hz (by linear_combination yv+e)
lemma unique (h:Slope a x y u v m) (h':Slope a x y u v n) (s:Smooth a b F)
    (hxy:On a b x y):m=n:=by
  rcases h.nonvertical s hxy with ne|ne
  · exact mul_right_cancel₀ (sub_ne_zero.mpr ne) (h.slope.trans h'.slope.symm)
  · exact mul_right_cancel₀ ne (h.dual.trans h'.dual.symm)
end Slope
namespace Chord
variable {x y u v X Y m:F}
lemma map (h:Chord a x y u v X Y m) (j:F →+* K) :
    Chord a (j x) (j y) (j u) (j v) (j X) (j Y) (j m) :=
  ⟨⟨by simpa using congrArg j h.slope,by simpa using congrArg j h.dual⟩,
   by simpa using congrArg j h.sum,by simpa using congrArg j h.last⟩
lemma pair (h:Chord a x y u v X Y m) :
    x*u+u*X+X*x=a-2*m*(y-m*x):=by
  rw [h.sum]
  linear_combination h.dual - m*h.slope
lemma prod (h:Chord a x y u v X Y m) (hxy:On a b x y) :
    x*u*X=(y-m*x)^2 - b:=by
  unfold On at hxy
  linear_combination x*h.pair - hxy - x^2*h.sum
end Chord
structure Curve (a b:ℤ) (F G:Type*) [Field F] [AddCommGroup G] where
  smooth:Smooth a b F
  x:G→F
  y:G→F
  x0:x 0=0
  y0:y 0=0
  on:∀ {P},P≠0→On a b (x P) (y P)
  exists_pt:∀ {u v},On a b u v → ∃ P,P≠0∧x P=u∧y P=v
  inj:∀ {P Q},P≠0→Q≠0→x P=x Q→y P=y Q→P=Q
  x_neg:∀ P,x (-P)=x P
  y_neg:∀ P,y (-P) = -y P
  add:∀ {P Q},P≠0→Q≠0→P+Q≠0 → ∃ m,
    Chord a (x P) (y P) (x Q) (y Q) (x (P+Q)) (y (P+Q)) m
namespace Curve
@[simp] lemma _s_x0 {a b:ℤ} {G:Type*} [AddCommGroup G] (E:Curve a b F G):E.x 0=0:=E.x0
@[simp] lemma _s_y0 {a b:ℤ} {G:Type*} [AddCommGroup G] (E:Curve a b F G):E.y 0=0:=E.y0
@[simp] lemma _s_x_neg {a b:ℤ} {G:Type*} [AddCommGroup G] (E:Curve a b F G) (P:G):E.x (-P)=E.x P:=E.x_neg P
@[simp] lemma _s_y_neg {a b:ℤ} {G:Type*} [AddCommGroup G] (E:Curve a b F G) (P:G):E.y (-P) = -E.y P:=E.y_neg P
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H]
variable (E:Curve a b F G)
lemma ext {P Q} (h:P=0↔Q=0) (hx:E.x P=E.x Q) (hy:E.y P=E.y Q) :
    P=Q:=by
  by_cases hp:P=0
  · exact hp.trans (h.mp hp).symm
  exact E.inj hp (h.not.mp hp) hx hy
lemma add_of_chord {P Q} (hp:P≠0) (hq:Q≠0) {X Y m}
    (h:Chord a (E.x P) (E.y P) (E.x Q) (E.y Q) X Y m) :
    P+Q≠0∧E.x (P+Q)=X∧E.y (P+Q)=Y:=by
  have ne:P+Q≠0:=by
    intro eq
    have:=h.nonvertical E.smooth (E.on hp)
    rw [eq_neg_of_add_eq_zero_left eq] at this
    simp at this
  obtain ⟨n,c⟩:=E.add hp hq ne
  have mn:=h.unique c.toSlope E.smooth (E.on hp)
  subst n
  have e:=c.sum.trans h.sum.symm
  exact ⟨ne,e,by rw [c.last,h.last,e]⟩
lemma x_eq_iff {P Q} (hp:P≠0) (hq:Q≠0):E.x P=E.x Q↔P=Q∨P = -Q:=by
  constructor
  · intro eq
    have sy:E.y P^2=E.y Q^2:=by
      rw [show E.y P^2=_ from E.on hp,show E.y Q^2=_ from E.on hq,eq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sy with e|e
    · exact .inl (E.inj hp hq eq e)
    · exact .inr (E.inj hp (by simpa) (by simpa) (by simpa))
  · rintro (rfl|rfl) <;> simp
lemma y_eq_zero (P):E.y P=0↔P+P=0:=by
  constructor
  · intro e
    rw [←neg_eq_iff_add_eq_zero]
    exact E.ext (by simp) (by simp) (by simp [e])
  · intro h
    have:E.y P = -E.y P:=(congrArg E.y (eq_neg_of_add_eq_zero_left h)).trans (E.y_neg P)
    exact (mul_eq_zero_iff_left E.smooth.two).mp (by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp this)
def mkPt {x y:F} (h:On a b x y):G :=
  (E.exists_pt h).choose
@[simp] lemma mkPt_ne {x y} (h:On a b x y):E.mkPt h≠0:=(E.exists_pt h).choose_spec.1
@[simp] lemma x_mkPt {x y} (h:On a b x y):E.x (E.mkPt h)=x:=(E.exists_pt h).choose_spec.2.1
@[simp] lemma y_mkPt {x y} (h:On a b x y):E.y (E.mkPt h)=y:=(E.exists_pt h).choose_spec.2.2
variable (D:Curve a b K H) (j:F →+* K)
lemma exists_map:∃ f:G →+ H, ∀ P,
    (f P=0↔P=0)∧D.x (f P)=j (E.x P)∧D.y (f P)=j (E.y P):=by
  classical
  let f:=fun P↦if h:P≠0 then D.mkPt ((E.on h).map j) else 0
  have f0:f 0=0:=by simp [f]
  have ne (P):f P=0↔P=0:=by
    by_cases h:P=0 <;> simp [f,h]
  have x (P):D.x (f P)=j (E.x P):=by
    by_cases h:P=0 <;> simp [f,h]
  have y (P):D.y (f P)=j (E.y P):=by
    by_cases h:P=0 <;> simp [f,h]
  refine ⟨⟨⟨f,f0⟩,?_⟩,fun P↦⟨ne P,x P,y P⟩⟩
  intro P Q
  change f (P+Q)=f P+f Q
  rcases eq_or_ne P 0 with rfl|hp
  · simp [f0]
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [f0]
  by_cases h:P+Q=0
  · rw [h,f0,eq_comm, ←eq_neg_iff_add_eq_zero,eq_neg_of_add_eq_zero_left h]
    exact D.ext (by simp [ne]) (by simp [x]) (by simp [y])
  obtain ⟨m,c⟩:=E.add hp hq h
  have cj:=c.map j
  simp only [←x,←y] at cj
  obtain ⟨n,ex,ey⟩:=D.add_of_chord ((ne P).not.mpr hp) ((ne Q).not.mpr hq) cj
  exact (D.inj n ((ne _).not.mpr h) ex ey).symm
def map:G →+ H:=(E.exists_map D j).choose
@[simp] lemma map_zero_iff (P):E.map D j P=0↔P=0 :=
  ((E.exists_map D j).choose_spec P).1
@[simp] lemma x_map (P):D.x (E.map D j P)=j (E.x P) :=
  ((E.exists_map D j).choose_spec P).2.1
@[simp] lemma y_map (P):D.y (E.map D j P)=j (E.y P) :=
  ((E.exists_map D j).choose_spec P).2.2
lemma map_injective:Function.Injective (E.map D j) :=
  (injective_iff_map_eq_zero _).mpr fun P↦(E.map_zero_iff D j P).mp
lemma mem_range (P):(∃ Q,E.map D j Q=P) ↔
    (∃ x,j x=D.x P)∧(∃ y,j y=D.y P):=by
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨⟨_,(E.x_map ..).symm⟩,⟨_,(E.y_map ..).symm⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rcases eq_or_ne P 0 with rfl|hp
    · exact ⟨0,by simp⟩
    have h:On a b x y:=(On.map_iff j).mp (by rw [hx,hy];exact D.on hp)
    exact ⟨E.mkPt h,D.inj (by simp) hp (by simp [hx]) (by simp [hy])⟩
end Curve
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (T:Theta)
@[simp] lemma sigma_neg (x):T.sigma (-x) = -T.sigma x:=by
  simp [sigma,theta_neg,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right]
@[simp] lemma sigma_eq_zero (x):T.sigma x=0↔pr x=0:=by
  simp [sigma,T.sne,theta_zero_iff,T.coord_lat]
@[simp] lemma sigma_zero:T.sigma 0=0:=by simp
@[simp] lemma psi_eq_zero (z x):T.psi z x=0↔pr x+pr z=0:=by simp [psi]
@[simp] lemma psi_zero_left (x):T.psi 0 x=T.sigma x:=by simp [psi]
@[simp] lemma psi_zero_right (z):T.psi z 0=T.sigma z:=by simp [psi]
lemma q_quad_add (x y) :
    T.q (x+y) (x+y)=T.q x x*T.q y y*T.lin x y*T.frame x y:=by
  simp only [frame_def,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right];((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y x))) (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y y)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y y))) (Monomial.atom (T.lin x y))) (Monomial.div (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y x))) (Monomial.atom (T.lin x y)))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma lin_def (x y) :
    T.lin x y=Complex.exp (2*Real.pi*Complex.I*Z.v x*T.coord y):=rfl
lemma q_quad_period {l} (hl:pr l=0) :
    T.q l l=Complex.exp (Z.v l*T.coord l*(Real.pi*Complex.I)):=by
  change Complex.exp _*T.gauge (pr l) (pr l)=_
  simp [bar_period hl,Z.area,mul_comm,hl]
lemma sigma_period {l} (hl:pr l=0) (x):T.sigma (l+x)=mult l x*T.sigma x:=by
        let H:AddSubgroup Z:={
          carrier:={l | pr l=0 ∧ ∀ x,T.sigma (l+x)=mult l x*T.sigma x}
          zero_mem':=⟨by simp,by simp⟩,add_mem':=fun ha hb↦⟨by simp [ha.1,hb.1],fun x↦by
            rw [add_assoc,ha.2,hb.2,mult_add_left ha.1 hb.1,mul_assoc]⟩
          neg_mem':=fun {a} ha↦⟨by simp [ha.1],fun x↦by
            rw [show -a+x = -(a + -x) by abel,sigma_neg,ha.2]
            simp [mult,Bichar.zero_left,Bichar.zero_right,Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right,Bichar.neg_left,Bichar.neg_right,Bichar.nsmul_left,Bichar.nsmul_right,Bichar.zsmul_left,Bichar.zsmul_right,Bichar.sum_left,Bichar.sum_right]⟩
        }
        have h1:Z.mk 1 0∈H:=by
          have hp:pr (Z.mk 1 0)=0:=by simpa using period 1 0
          refine ⟨hp,fun y ↦ ?_⟩
          rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _)]
          simp [mult,eps,turn_one,coord_def,theta_one,lin_def,sigma];ring
        have h2:Z.mk 0 1∈H:=by
          have hp:pr (Z.mk 0 1)=0:=by simpa using period 0 1
          refine ⟨hp,fun y ↦ ?_⟩
          rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _),
            show T.coord (Z.mk 0 1)=T.tau by simp [coord_def],theta_tau]
          simp [mult,eps,turn_one,lin_def,sigma]
          have he:ex (-((T.tau:ℂ)/2) - T.coord y) *
              Complex.exp ((T.tau:ℂ)*(Real.pi*Complex.I)) *
              Complex.exp (2*Real.pi*Complex.I*T.coord y)=1:=by
            rw [ex, ←Complex.exp_add, ←Complex.exp_add, ←Complex.exp_zero]
            congr 1;unfold OAI.NumberTheory.Transcendence.tatePeriod;ring
          conv=>rhs;rw [← mul_one (_*_:ℂ), ← he]
          ac_rfl
        have:l∈H:=by
          obtain ⟨i,j,rfl⟩:=(pr_eq_zero_iff _).mp hl
          rw [show Z.mk i j=i•Z.mk 1 0+j•Z.mk 0 1 by apply Z.ext <;> simp]
          exact H.add_mem (H.zsmul_mem h1 _) (H.zsmul_mem h2 _)
        exact this.2 x
lemma trace_sigma (x) :
    T.trace 1 0 T.sigma x=fun t ↦
      T.s*theta T.tau (T.coord x+t/T.s)*T.q x x *
      Complex.exp (2*Real.pi*Complex.I*Z.v x*(t/T.s)):=by
  funext t
  rw [trace,sigma,q_quad_add,lin_def,map_add,coord_chart_symm,changeAt]
  simp only [Bichar.zero_left,zpow_one];((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord x+t/T.s)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.atom (Complex.exp (2 * ↑Real.pi*Complex.I * ↑(Z.v x)*(t/T.s))))) (Monomial.atom (T.frame x (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame x (T.chart.symm t)))) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord x+t/T.s)))) (Monomial.atom (T.q x x))) (Monomial.atom (Complex.exp (2 * ↑Real.pi*Complex.I * ↑(Z.v x)*(t/T.s))))))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma sec_sigma:T.Sec 1 0 T.sigma where
  per _ hl x:=by rw [sigma_period _ hl,zpow_one]
  hol x:=by
    rw [Hol,trace_sigma]
    have h1:AnalyticAt ℂ (fun t=>theta T.tau (T.coord x+t/T.s)) 0 :=
      (joint_theta _ _).slice.comp (analyticAt_const.add (analyticAt_id.div analyticAt_const T.sne))
    have h2:AnalyticAt ℂ (fun t=>Complex.exp (2*Real.pi*Complex.I*Z.v x*(t/T.s))) 0 :=
      (analyticAt_const.mul (analyticAt_id.div analyticAt_const T.sne)).cexp'
    exact ((analyticAt_const.mul h1).mul analyticAt_const).mul h2
lemma sec_psi (z):T.Sec 1 z (T.psi z):=by
  unfold psi;simpa using T.sec_sigma.translate z
lemma trace_psi (z x) :
    T.trace 1 z (T.psi z) x=fun t↦T.trace 1 0 T.sigma (x+z) t*phase z x:=by
  unfold psi;simpa using T.trace_translate 1 0 T.sigma z x
lemma deriv_trace_sigma_zero:HasDerivAt (T.trace 1 0 T.sigma 0) 1 0:=by
  rw [trace_sigma]
  have h:=(deriv_theta_zero T.tau).comp_of_eq 0
    ((hasDerivAt_id' 0).div_const T.s) (by simp)
  simpa [T.sne,Function.comp_def] using h.const_mul T.s
lemma deriv_trace_sigma_period {l} (hl:pr l=0) :
    HasDerivAt (T.trace 1 0 T.sigma l) (eps l) 0:=by
  rw [← add_zero l,trace_period _ T.sec_sigma.per hl 0 0]
  simpa using T.deriv_trace_sigma_zero.const_mul (eps l)
lemma deriv_trace_psi_period {z x} (h:pr (x+z)=0) :
    HasDerivAt (T.trace 1 z (T.psi z) x) (eps (x+z)*phase z x) 0:=by
  rw [trace_psi]
  exact (T.deriv_trace_sigma_period h).mul_const _
lemma psi_swap (z x):T.psi z x=T.psi x z*phase z x^2:=by
  rw [psi,psi,phase_swap x z,add_comm x z]
  ((apply (Monomial.prove (Monomial.mul (Monomial.atom (T.sigma (z+x))) (Monomial.atom (phase z x))) (Monomial.mul (Monomial.mul (Monomial.atom (T.sigma (z+x))) (Monomial.inv (Monomial.atom (phase z x)))) (Monomial.nat_pow (Monomial.atom (phase z x)) 2)))) <;> first | (intro;ring1) | simp [div_eq_zero_iff,pow_eq_zero_iff',Monomial.int_pow_eq_zero,or_and_right,or_assoc,or_left_comm,or_comm])
lemma psi_add (z x y) :
    T.psi z (x+y)*phase y x=T.psi (z+y) x*phase z y:=by
  rw [psi,psi,show x+y+z=x+(z+y) by abel,phase.add_right,phase.add_left];ac_rfl
lemma psi_period_left {l} (hl:pr l=0) (z x) :
    T.psi (l+z) x=mult l z*T.psi z x*phase l x^2:=by
  rw [psi_swap,(T.sec_psi _).per hl,zpow_one,phase.add_left,psi_swap T z];ring
lemma psi_period {l} (hl:pr l=0) (z x) :
    T.psi z (l+x)=mult l x*T.psi z x:=by rw [(T.sec_psi _).per hl,zpow_one]
lemma lead_of_period {l} (hl:pr l=0):T.lead l=eps l:=ite_eq_left hl
lemma lead_of_ne {x} (h:pr x≠0):T.lead x=T.sigma x:=ite_eq_right h
@[simp] lemma lead_ne (x):T.lead x≠0:=by
  by_cases h:pr x=0
  · rw [lead_of_period T h];exact eps_ne _
  · simp [T.lead_of_ne h,h]
@[simp] lemma lead_zero:T.lead 0=1:=by rw [lead_of_period _ (map_zero _),eps_zero]
lemma lead_period {l} (hl:pr l=0) (x) :
    T.lead (l+x)=mult l x*T.lead x:=by
  by_cases h:pr x=0
  · rw [lead_of_period T h,lead_of_period T (by simp [hl,h]),eps_add hl h,mult]
    ac_rfl
  · rw [T.lead_of_ne h,T.lead_of_ne (by simp [hl,h]),sigma_period T hl]
lemma period_lead:Period 1 T.lead:=fun _ hl x↦by rw [lead_period T hl,zpow_one]
end Theta
open Filter Topology
lemma eventually_pr_ne (x:Z) (a:Pt):∀ᶠ y in 𝓝[≠] x,pr y≠a:=by
  rcases ne_or_eq (pr x) a with ne|rfl
  · exact (continuous_pr.continuousAt.eventually_ne ne).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (show (0:ℝ)<1 by norm_num))] with y hy e h
  rw [Metric.mem_ball,dist_eq_norm] at e
  exact e.not_ge (one_le_norm (by simp [h]) (sub_ne_zero.mpr hy))
lemma Theta.eventually_psi_ne (T:Theta) (z x):∀ᶠ y in 𝓝[≠] x,T.psi z y≠0 :=
  (eventually_pr_ne x (-pr z)).mono fun y hy h ↦
    hy (eq_neg_of_add_eq_zero_left ((T.psi_eq_zero z y).mp h))
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
namespace AutoInt
variable {I J:Obj}
lemma of_spec {f:I→J} (h:∃ g:(Arr I J), ∀ i,f i=g i) :
    IsInternal f :=
  let ⟨g,h⟩:=h;⟨g,funext h⟩
lemma solve {α β:Type*} (f:α→β):∃ g:α→β, ∀ i,f i=g i :=
  ⟨f,fun _=>rfl⟩
lemma of_pred {p:I→Prop} (h:IsInternal (fun i=>truthData (p i))) :
    IsPredicate p :=
  (predicate_iff p).mpr h
end AutoInt
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
namespace Theta
variable {T:Theta} {d e:ℤ} {z w:Z} {f g:Z→ℂ}
def diff (T:Theta) (d:ℤ) (z:Z) (f:Z→ℂ) (x:Z):ℂ :=
  deriv (T.trace d z f x) 0
lemma diff_period (hp:Period d f) (z):Period d (T.diff d z f):=by
  intro l hl x
  rw [diff,T.trace_period hp hl,diff,deriv_const_mul_field]
lemma ana_dslope {f:ℂ→ℂ} {x} (h:AnalyticAt ℂ f x):AnalyticAt ℂ (dslope f x) x:=by
  let s:={y | AnalyticAt ℂ f y}
  have hs:s∈𝓝 x:=h.eventually_analyticAt
  have a:DifferentiableOn ℂ f s :=
    fun y hy↦(show AnalyticAt ℂ f y from hy).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hs).mpr a).analyticAt hs
lemma Sec.divide (hf:T.Sec d z f) (hg:T.Sec e w g)
    (h:∀ x,g x=0→f x=0∧T.diff e w g x≠0) :
    ∃ v,T.Sec (d-e) (z-w) v ∧ ∀ x,f x=g x*v x:=by
  classical
  let v:=fun x↦if g x=0 then T.diff d z f x/T.diff e w g x else f x/g x
  have eq (x):f x=g x*v x:=by
    by_cases hx:g x=0
    · rw [hx,zero_mul];exact (h x hx).1
    · simp [v,hx];field_simp
  refine ⟨v,⟨?_,?_⟩,eq⟩
  · intro l hl x
    unfold v
    simp only [show g (l+x)=0↔g x=0 from hg.per.zero_iff (by simp [hl])]
    split
    · exact ((diff_period hf.per z).div (diff_period hg.per w)) hl x
    · exact (hf.per.div hg.per) hl x
  · intro x
    rcases ne_or_eq (g x) 0 with hx|hx
    · refine ((hf.hol x).div (hg.hol x) hx).congr ?_
      exact ((hg.hol x).eventually_ne hx).mono fun y hy↦(ite_eq_right hy).symm
    obtain ⟨hfx,hd⟩:=h x hx
    have hd':dslope (T.trace e w g x) 0 0≠0:=by rwa [dslope_same]
    have ag:=ana_dslope (hg.hol x).ana
    refine ((ana_dslope (hf.hol x).ana).div ag hd').congr ?_
    filter_upwards [ag.continuousAt.eventually_ne hd'] with t ht
    rw [Pi.div_apply]
    rcases ne_or_eq t 0 with ht'|rfl
    · rw [div_eq_iff ht,dslope_of_ne _ ht',dslope_of_ne _ ht',
          slope_def_field,slope_def_field,trace_zero,trace_zero,hfx,hx,sub_zero,sub_zero]
      have hh:=congrFun (T.trace_mul e (d-e) w (z-w) g v x) t
      rw [add_sub_cancel,add_sub_cancel,←funext eq] at hh
      rw [hh];ring
    · rw [dslope_same,dslope_same,trace_zero];exact (ite_eq_left hx).symm
lemma Sec.divide_psi (hf:T.Sec d z f) {a} (ha:f (-a)=0) :
    ∃ v,T.Sec (d-1) (z-a) v ∧ ∀ x,f x=T.psi a x*v x:=by
  refine hf.divide (T.sec_psi a) ?_
  intro x hx
  rw [psi_eq_zero] at hx
  have e:pr x=pr (-a):=by rw [map_neg];exact eq_neg_of_add_eq_zero_left hx
  refine ⟨(hf.per.zero_iff e).mpr ha, ?_⟩
  rw [diff,(T.deriv_trace_psi_period (by rw [map_add,hx])).deriv]
  exact mul_ne_zero (eps_ne _) (phase.ne_zero _ _)
lemma sec_local {f} (h:∀ x, ∃ e w g,T.Sec e w g ∧
    T.Sec (d+e) (z+w) (fun y↦f y*g y)∧g x≠0):T.Sec d z f where
  per l hl x:=by
    obtain ⟨e,w,g,hg,hfg,hx⟩:=h x
    apply mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero e (mult_ne l x)) hx)
    rw [←hg.per hl]
    have a:=hfg.per hl x
    rw [a,zpow_add₀ (mult_ne l x),hg.per hl];ac_rfl
  hol x:=by
    obtain ⟨e,w,g,hg,hfg,hx⟩:=h x
    have a:=(hfg.hol x).div (hg.hol x) hx
    rw [add_sub_cancel_right,add_sub_cancel_right] at a
    exact a.congr (((hg.hol x).eventually_ne hx).mono fun _ hy↦mul_div_cancel_right₀ _ hy)
lemma sec_glue {ι:Type*} {e:ι→ℤ} {w:ι→Z} {g f:ι→Z→ℂ}
    (hg:∀ i,T.Sec (e i) (w i) (g i))
    (hf:∀ i,T.Sec (d+e i) (z+w i) (f i))
    (compat:∀ i j x,f i x*g j x=f j x*g i x)
    (cover:∀ x, ∃ i,g i x≠0) :
    ∃ v,T.Sec d z v ∧ ∀ i x,f i x=v x*g i x:=by
  choose k hk using cover
  let v:=fun x↦f (k x) x/g (k x) x
  have eq (i x):f i x=v x*g i x:=by
    unfold v
    rw [div_mul_eq_mul_div,eq_div_iff (hk x)]
    exact compat i (k x) x
  exact ⟨v,sec_local fun x↦⟨_,_,_,hg _,(hf _).congr (eq _),hk x⟩,eq⟩
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
namespace Theta
variable {T:Theta} {d:ℤ} {z:Z} {f:Z→ℂ}
lemma Hol.ana_plain {x} (h:T.Hol 0 0 f x) :
    AnalyticAt ℂ (f ∘ T.chart.symm) (T.chart x):=by
  have a:=h.ana.comp_of_eq (f:=fun t↦t - T.chart x)
    (analyticAt_id.sub analyticAt_const) (sub_self _)
  simpa [Function.comp_def,trace,changeAt] using a
lemma Sec.entire (hf:T.Sec 0 0 f):Differentiable ℂ (f ∘ T.chart.symm):=by
  intro t
  obtain ⟨x,rfl⟩:=T.chart.surjective t
  exact (hf.hol x).ana_plain.differentiableAt
lemma Sec.constant (hf:T.Sec 0 0 f) (x y):f x=f y:=by
  have c:Continuous f:=by
    simpa [Function.comp_def] using hf.entire.continuous.comp T.chart.continuous
  have b:Bornology.IsBounded (Set.range (f ∘ T.chart.symm)):=by
    refine ((isCompact_closedBall 0 (1/2)).image c).isBounded.subset ?_
    rintro _ ⟨t,rfl⟩
    let p:=pr (T.chart.symm t)
    exact ⟨p.up,by simpa using p.norm_le,by simpa using hf.per.congr (pr_up p)⟩
  simpa using hf.entire.apply_eq_apply_of_bounded b (T.chart x) (T.chart y)
lemma Sec.zero_of_negative (hf:T.Sec d z f) (hd:d<0) (x):f x=0:=by
  let n:=(-d-1).toNat
  let g:=fun y↦f y*T.psi (-z) y*T.psi 0 y^n
  have hg:T.Sec 0 0 g :=
    ((hf.mul (T.sec_psi _)).mul ((T.sec_psi _).pow n)).adjust (by omega) (by simp)
  refine (hf.hol x).eq ((T.sec_zero d z).hol x) ?_
  filter_upwards [T.eventually_psi_ne (-z) x,T.eventually_psi_ne 0 x] with y h1 h2
  have e:g y=0:=by
    rw [hg.constant y z]
    have:T.psi (-z) z=0:=by simp
    simp [g,this]
  exact (mul_eq_zero_iff_right h1).mp
    ((mul_eq_zero_iff_right (pow_ne_zero n h2)).mp e)
lemma Sec.exists_zero (hf:T.Sec d z f) (hd:0<d):∃ x,f x=0:=by
  by_contra! h
  exact one_div_ne_zero (h 0)
    (((T.sec_const 1).div hf h).zero_of_negative (by omega) 0)
lemma Sec.zero_of_many (hf:T.Sec d z f) (s:Finset Pt)
    (hm:∀ x,pr x∈s→f x=0) (hd:d<s.card) (x):f x=0:=by
  classical
  induction s using Finset.induction_on generalizing d z f with
  | empty=>exact hf.zero_of_negative (by simpa using hd) x
  | @insert p s hp ih =>
    obtain ⟨v,hv,eq⟩:=hf.divide_psi (a := -p.up) (hm _ (by simp))
    rw [Finset.card_insert_of_notMem hp] at hd
    rw [eq,ih hv _ (by omega),mul_zero]
    intro y hy
    have h:=hm y (by simp [hy])
    rw [eq,mul_eq_zero,psi_eq_zero,map_neg,pr_up,←sub_eq_add_neg,sub_eq_zero] at h
    exact h.resolve_left (by rintro rfl;contradiction)
lemma Sec.odd (hf:T.Sec 1 0 f) (x):f (-x) = -f x:=by
  classical
  let i:Grid 2 ↪ Pt:=Function.Embedding.subtype _
  let s:=(Finset.univ.erase (0:Grid 2)).map i
  have hs:(1:ℤ)<s.card:=by norm_num [s,Grid.card,Finset.card_erase_of_mem]
  apply eq_neg_of_add_eq_zero_left
  refine ((hf.flip.adjust rfl (neg_zero)).add hf).zero_of_many s ?_ hs x
  intro y hy
  obtain ⟨p,hp,e⟩:=Finset.mem_map.mp hy
  change (p:Pt)=pr y at e
  have eq:pr (-y)=pr y:=by
    have:=p.val_killed
    rw [e,two_smul] at this
    rw [map_neg,neg_eq_iff_add_eq_zero]
    exact this
  have ne:T.sigma y≠0:=by
    rw [Ne,sigma_eq_zero,←e]
    exact fun h↦(Finset.mem_erase.mp hp).1 (Subtype.ext h)
  have m:=T.sec_sigma.per.congr eq
  rw [sigma_neg,←neg_one_mul,mul_left_inj' ne] at m
  rw [hf.per.congr eq, ←m,neg_one_mul,neg_add_cancel]
lemma Sec.zero_of_one (hf:T.Sec 1 z f):f (-z)=0:=by
  have e:=((hf.translate (-z)).adjust rfl (by simp)).odd 0
  simp at e
  linear_combination (norm:=ring) e/2
lemma Sec.factor_one (hf:T.Sec 1 z f) :
    ∃ c:ℂ, ∀ x,f x=c*T.psi z x:=by
  obtain ⟨v,hv,eq⟩:=hf.divide_psi hf.zero_of_one
  rw [sub_self,sub_self] at hv
  exact ⟨v 0,fun x↦by rw [eq,hv.constant x 0,mul_comm]⟩
lemma Sec.zero_of_nonperiod (hf:T.Sec 0 z f) (hz:pr z≠0) (x):f x=0:=by
  have a:=((hf.mul (T.sec_psi (-x-z))).adjust
    (zero_add 1) (add_sub_cancel z (-x))).zero_of_one
  rw [neg_neg,mul_eq_zero,psi_eq_zero,map_sub,map_neg,
    ←add_sub_assoc,add_neg_cancel,zero_sub,neg_eq_zero] at a
  exact a.resolve_right hz
lemma Sec.phase_of_zero (hf:T.Sec 0 z f) (x) :
    f x=f 0*phase z x^2:=by
  by_cases hz:pr z=0
  · have h:=((hf.div (T.sec_phase_sq hz) (by simp)).adjust
      (sub_self _) (sub_self _)).constant x 0
    simpa using (div_eq_iff (by simp)).mp h
  · rw [hf.zero_of_nonperiod hz x,hf.zero_of_nonperiod hz 0,zero_mul]
lemma Sec.factor_pos {n:ℕ} (hf:T.Sec n z f) (hn:0<n) :
    ∃ (a:Fin n→Z) (c:ℂ), ∑ i,a i=z ∧
      ∀ x,f x=c * ∏ i,T.psi (a i) x:=by
  induction n,hn using Nat.le_induction generalizing z f with
  | base =>
    rw [Nat.cast_one] at hf
    obtain ⟨c,e⟩:=hf.factor_one
    exact ⟨fun _↦z,c,by simp,fun x↦by simp [e]⟩
  | succ n hn ih =>
    obtain ⟨y,hy⟩:=hf.exists_zero (by omega)
    obtain ⟨v,hv,e⟩:=hf.divide_psi (a := -y) (by simpa)
    rw [Nat.cast_succ,add_sub_cancel_right] at hv
    obtain ⟨a,c,hz,ev⟩:=ih hv
    refine ⟨Fin.cons (-y) a,c, ?_,fun x ↦ ?_⟩
    · simp [Fin.sum_univ_succ,hz]
    · simp [Fin.prod_univ_succ,e,ev,mul_left_comm]
lemma Sec.factor (hf:T.Sec d z f) (ne:f≠0) :
    ∃ (n:ℕ) (a:Fin n→Z) (l:Z) (c:ℂ),
      d=n∧pr l=0∧l + ∑ i,a i=z∧c≠0 ∧
      ∀ x,f x=c*phase l x^2 * ∏ i,T.psi (a i) x:=by
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · exact (ne (funext (hf.zero_of_negative hd))).elim
  · have hz:pr z=0:=by
      by_contra h;exact ne (funext (hf.zero_of_nonperiod h))
    refine ⟨0,Fin.elim0,z,f 0,rfl,hz,by simp, ?_,by simpa using hf.phase_of_zero⟩
    intro e;exact ne (funext fun x↦by rw [hf.phase_of_zero x,e];simp)
  · lift d to ℕ using hd.le
    obtain ⟨a,c,hz,eq⟩:=hf.factor_pos (by omega)
    refine ⟨d,a,0,c,rfl,map_zero _,by rwa [zero_add],?_,by simpa⟩
    rintro rfl
    exact ne (funext fun x↦by rw [eq];simp)
lemma Sec.ext_finset (hf:T.Sec d z f) {g} (hg:T.Sec d z g) (s:Finset Pt)
    (hd:d<s.card) (h:∀ p∈s, ∃ y,pr y=p∧f y=g y):f=g:=by
  funext x
  refine sub_eq_zero.mp ((hf.sub hg).zero_of_many s ?_ hd x)
  intro y hy
  obtain ⟨a,e,h⟩:=h _ hy
  exact ((hf.sub hg).per.zero_iff e).mp (sub_eq_zero.mpr h)
end Theta
def generic:Filter Z:=comap pr cofinite
lemma generic_ne (p:Pt):∀ᶠ x in generic,pr x≠p :=
  tendsto_comap.eventually (eventually_cofinite_ne p)
lemma punctured_le_generic (x):𝓝[≠] x≤generic:=by
  rw [generic, ←tendsto_iff_comap]
  exact le_cofinite_iff_eventually_ne.mpr (eventually_pr_ne x)
instance:generic.NeBot:=NeBot.mono inferInstance (punctured_le_generic 0)
lemma generic_psi_ne (T:Theta) (a):∀ᶠ x in generic,T.psi a x≠0 :=
  (generic_ne (-pr a)).mono fun x hx e↦hx
    (eq_neg_of_add_eq_zero_left ((T.psi_eq_zero a x).mp e))
lemma Theta.Sec.generic_ne {T:Theta} {d z f} (hf:T.Sec d z f) (ne:f≠0) :
    ∀ᶠ x in generic,f x≠0:=by
  obtain ⟨n,a,l,c,_,_,_,hc,e⟩:=hf.factor ne
  filter_upwards [eventually_all.mpr (fun i↦generic_psi_ne T (a i))] with x hx
  rw [e]
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (phase.ne_zero _ _)))
    (Finset.prod_ne_zero_iff.mpr fun i _↦hx i)
lemma Theta.Sec.ext_generic {T:Theta} {d z f g} (hf:T.Sec d z f) (hg:T.Sec d z g)
    (h:f =ᶠ[generic] g):f=g :=
  funext fun x↦(hf.hol x).eq (hg.hol x) (h.filter_mono (punctured_le_generic x))
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open PeriodPair OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (T:Theta)
def pair:=scalePair (stdPair T.tau) T.s T.sne
lemma scale:LatticeScale (stdPair T.tau) T.pair T.s:=scalePair_scale ..
def A := -T.pair.g₂/4
def B := -T.pair.g₃/4
lemma chart_lat (u):T.chart u∈T.pair.lattice↔pr u=0:=by
  rw [chart_def,T.scale.mem,coord_lat]
lemma chart_off {u} (hu:pr u≠0):T.chart u∉T.pair.lattice :=
  (T.chart_lat u).not.mpr hu
private lemma coord_congr (u):T.coord (pr u).up - T.coord u∈lat T.tau:=by
  rw [←map_sub,T.coord_lat,map_sub,pr_up,sub_self]
lemma x_coord (u):T.x (pr u) = ℘[stdPair T.tau] (T.coord u)/T.s^2:=by
  rw [x,X_eq (T.coord_congr u)]
lemma y_coord (u):T.y (pr u) = ℘'[stdPair T.tau] (T.coord u)/(2*T.s^3):=by
  rw [y,Y_eq (T.coord_congr u)]
lemma x_chart (u):T.x (pr u) = ℘[T.pair] (T.chart u):=by
  rw [x_coord,chart_def,T.scale.X]
lemma y_chart (u):T.y (pr u) = ℘'[T.pair] (T.chart u)/2:=by
  rw [y_coord,chart_def,T.scale.Y];ring
@[simp] lemma x_zero:T.x 0=0:=by simp [x]
@[simp] lemma y_zero:T.y 0=0:=by simp [y]
@[simp] lemma x_neg (P):T.x (-P)=T.x P:=by
  obtain ⟨u,rfl⟩:=pr_surjective P
  rw [← map_neg,x_chart,x_chart,map_neg,weierstrassP_neg]
@[simp] lemma y_neg (P):T.y (-P) = -T.y P:=by
  obtain ⟨u,rfl⟩:=pr_surjective P
  rw [← map_neg,y_chart,y_chart,map_neg,derivWeierstrassP_neg,neg_div]
lemma y_sq {P} (hP:P≠0):T.y P^2=T.x P^3+T.A*T.x P+T.B:=by
  obtain ⟨u,rfl⟩:=pr_surjective P
  rw [y_chart,x_chart,div_pow,derivWeierstrassP_sq _ _ (T.chart_off hP),A,B]
  ring
lemma x_eq_iff {P Q} (hP:P≠0) (hQ:Q≠0):T.x P=T.x Q↔P=Q∨P = -Q:=by
  obtain ⟨u,rfl⟩:=pr_surjective P
  obtain ⟨v,rfl⟩:=pr_surjective Q
  rw [x_chart,x_chart,X_eq_iff (T.chart_off hP) (T.chart_off hQ),
    ←map_sub,←map_add,chart_lat,chart_lat,map_sub,map_add,sub_eq_zero,eq_neg_iff_add_eq_zero]
lemma y_eq_zero (P):T.y P=0↔P+P=0:=by
  obtain ⟨u,rfl⟩:=pr_surjective P
  rw [y_chart,div_eq_zero_iff,Y_zero,two_mul,←map_add,chart_lat,map_add,
    or_iff_left two_ne_zero]
lemma xy_inj {P Q} (hP:P≠0) (hQ:Q≠0)
    (hx:T.x P=T.x Q) (hy:T.y P=T.y Q):P=Q:=by
  rcases (T.x_eq_iff hP hQ).mp hx with h|rfl
  · exact h
  rw [y_neg] at hy
  rw [neg_eq_iff_add_eq_zero, ←T.y_eq_zero]
  linear_combination -hy/2
lemma xy_surj {x y} (h:y^2=x^3+T.A*x+T.B) :
    ∃ P,P≠0∧T.x P=x∧T.y P=y:=by
  have e:(2*y)^2=4*x^3 - T.pair.g₂*x - T.pair.g₃:=by rw [mul_pow,h,A,B];ring
  obtain ⟨z,hz,hx,hy⟩:=cubic_surj T.pair e
  obtain ⟨u,rfl⟩:=T.chart.surjective z
  exact ⟨pr u,(T.chart_lat u).not.mp hz,(T.x_chart u).trans hx,by rw [y_chart,hy];ring⟩
lemma deriv_x {u} (hu:pr u≠0) :
    HasDerivAt (fun t↦T.x (pr (u+T.chart.symm t))) (2*T.y (pr u)) 0:=by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  rw [mul_div_cancel₀ _ two_ne_zero]
  simpa [Function.comp_def] using! (deriv_X (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm
lemma deriv_y {u} (hu:pr u≠0) :
    HasDerivAt (fun t↦T.y (pr (u+T.chart.symm t))) (3*T.x (pr u)^2+T.A) 0:=by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  convert! ((deriv_Y (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm).div_const 2 using 1
  unfold A;ring
@[simp] lemma zeta_zero:T.zeta 0=0:=by simp [zeta,L,theta_zero]
private lemma diff_sigma_aux {u} (hu:pr u≠0) :
    T.diff 1 0 T.sigma u=T.sigma u *
      ((L T.tau (T.coord u)+2*Real.pi*Complex.I*Z.v u)/T.s):=by
  have h₁:=((deriv_theta ((T.coord_lat _).not.mpr hu)).comp_of_eq 0
    (((hasDerivAt_id' 0).div_const T.s).const_add (T.coord u)) (by simp))
  have h₂:=((((hasDerivAt_id' 0).div_const T.s).const_mul
    (2*Real.pi*Complex.I*Z.v u)).cexp)
  have h:=(((h₁.const_mul T.s).mul_const (T.q u u)).mul h₂).deriv
  simp only [Function.comp_def] at h
  rw [diff,trace_sigma,sigma]
  refine h.trans ?_
  simp;ring
lemma diff_sigma {u} (hu:pr u≠0) :
    T.diff 1 0 T.sigma u=T.sigma u*T.zeta (pr u):=by
  let e:=(pr_up (pr u)).symm
  rw [(diff_period (T:=T) T.sec_sigma.per 0).congr e,T.diff_sigma_aux (by simpa),
    T.sec_sigma.per.congr e, ←mul_assoc,zeta]
lemma zeta_coord {u} (hu:pr u≠0) :
    T.zeta (pr u)=(L T.tau (T.coord u)+2*Real.pi*Complex.I*Z.v u)/T.s :=
  mul_left_cancel₀ (show T.sigma u≠0 by simpa)
    ((T.diff_sigma hu).symm.trans (T.diff_sigma_aux hu))
@[simp] lemma zeta_neg (P):T.zeta (-P) = -T.zeta P:=by
  rcases eq_or_ne P 0 with rfl | h
  · simp
  obtain ⟨u,rfl⟩:=pr_surjective P
  rw [←map_neg,T.zeta_coord (by simpa),T.zeta_coord h,map_neg,
    L_neg ((T.coord_lat _).not.mpr h),map_neg,Complex.ofReal_neg]
  ring
def slope (P Q:Pt):ℂ:=T.zeta (P+Q) - T.zeta P - T.zeta Q
structure ChordData (P Q:Pt):Prop where
  slope_eq:T.y P - T.y Q=T.slope P Q*(T.x P - T.x Q)
  tangent:T.x P=T.x Q→3*T.x P^2+T.A=T.slope P Q*(2*T.y P)
  x_add:T.x (P+Q)=T.slope P Q^2 - T.x P - T.x Q
  y_add:T.y (P+Q)=T.slope P Q*(T.x P - T.x (P+Q)) - T.y P
lemma chord {P Q} (hP:P≠0) (hQ:Q≠0) (h:P+Q≠0):T.ChordData P Q:=by
  have c:IsChord T.pair.g₂ (T.x P) (2*T.y P) (T.x Q) (2*T.y Q)
      (T.x (P+Q)) (2*T.y (P+Q)) (2*T.slope P Q):=by
    obtain ⟨u,rfl⟩:=pr_surjective P
    obtain ⟨v,rfl⟩:=pr_surjective Q
    have m:2*T.slope (pr u) (pr v)=Chord.m T.tau (T.coord u) (T.coord v)/T.s:=by
      rw [slope,Chord.m,←map_add,T.zeta_coord (by rwa [map_add]),T.zeta_coord hP,T.zeta_coord hQ]
      simp only [map_add,Complex.ofReal_add];ring
    have yc (a):2*T.y (pr a) = ℘'[stdPair T.tau] (T.coord a)/T.s^3:=by
      rw [y_coord];ring
    rw [T.scale.g₂,m,←map_add]
    simp only [x_coord,yc,map_add T.coord]
    have hx:=(T.coord_lat _).not.mpr hP
    have hy:=(T.coord_lat _).not.mpr hQ
    have hs:T.coord u+T.coord v∉lat T.tau:=by rwa [←map_add,T.coord_lat,map_add]
    refine IsChord.scale ⟨Chord.slope hx hy hs,fun e ↦ ?_,Chord.X_add hx hy hs,
      Chord.Y_add hx hy hs⟩ T.sne
    rw [Chord.tangent hx hy hs,e,sub_self,mul_zero,zero_add]
  constructor
  · linear_combination c.slope/2
  · intro e;unfold A;linear_combination c.tangent e/2
  · rw [c.X];ring
  · linear_combination c.Y/2
lemma slope_swap (P Q):T.slope P Q=T.slope Q P:=by
  rw [slope,slope,add_comm];ring
@[simp] lemma slope_neg (P Q):T.slope (-P) (-Q) = -T.slope P Q:=by
  rw [slope,slope,←neg_add,zeta_neg,zeta_neg,zeta_neg];ring
@[simp] lemma slope_zero (P):T.slope P 0=0:=by simp [slope]
@[simp] lemma slope_zero_left (P):T.slope 0 P=0:=by simp [slope]
lemma slope_of_sum {P Q} (h:P+Q=0):T.slope P Q=0:=by
  rw [eq_neg_of_add_eq_zero_left h];simp [slope]
open Classical in
lemma slope_formula {P Q} (hP:P≠0) (hQ:Q≠0) (h:P+Q≠0) :
    T.slope P Q=if T.x P=T.x Q then (3*T.x P^2+T.A)/(2*T.y P)
      else (T.y P - T.y Q)/(T.x P - T.x Q):=by
  have c:=T.chord hP hQ h
  split
  · rename_i e
    rcases (T.x_eq_iff hP hQ).mp e with rfl|rfl
    · exact (eq_div_iff (mul_ne_zero two_ne_zero ((T.y_eq_zero _).not.mpr h))).mpr
        (c.tangent e).symm
    · exact (h (neg_add_cancel Q)).elim
  · rename_i e
    exact (eq_div_iff (sub_ne_zero.mpr e)).mpr c.slope_eq.symm
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
structure Fits (T:Theta) (a b:ℤ):Prop where
  A:T.A=a
  B:T.B=b
namespace Fits
variable {T:Theta} {a b:ℤ} (h:Fits T a b)
include h
lemma g2:T.pair.g₂ = -4*(a:ℂ):=by rw [←h.A,Theta.A];ring
lemma g3:T.pair.g₃ = -4*(b:ℂ):=by rw [←h.B,Theta.B];ring
lemma smooth:Smooth a b ℂ:=by
  rw [Smooth,discriminant_cast,show -16*(4*(a:ℂ)^3+27*(b:ℂ)^2) =
    disc T.pair.g₂ T.pair.g₃ by rw [h.g2,h.g3,disc];ring]
  exact disc_ne _
lemma on {P} (hp:P≠0):On a b (T.x P) (T.y P):=by
  rw [On,T.y_sq hp,h.A,h.B]
lemma chord {P Q} (hp:P≠0) (hq:Q≠0) (hne:P+Q≠0) :
    Chord a (T.x P) (T.y P) (T.x Q) (T.y Q)
      (T.x (P+Q)) (T.y (P+Q)) (T.slope P Q):=by
  have c:=T.chord hp hq hne
  refine ⟨?_,c.x_add,c.y_add⟩
  by_cases eq:T.x P=T.x Q
  · rcases (T.x_eq_iff hp hq).mp eq with rfl|rfl
    · exact Slope.self (by rw [←h.A,c.tangent eq])
    · exact (hne (neg_add_cancel Q)).elim
  · exact Slope.of_ne (h.on hp) (h.on hq) eq c.slope_eq.symm
def curve:Curve a b ℂ Pt where
  smooth:=h.smooth
  x:=T.x
  y:=T.y
  x0:=T.x_zero
  y0:=T.y_zero
  on:=h.on
  exists_pt hxy:=T.xy_surj (by rw [h.A,h.B];exact hxy)
  inj:=T.xy_inj
  x_neg:=T.x_neg
  y_neg:=T.y_neg
  add hp hq ne:=⟨_,h.chord hp hq ne⟩
lemma bijective (g:ℂ ≃+* ℂ):Function.Bijective (h.curve.map h.curve g.toRingHom) :=
  ⟨h.curve.map_injective .., fun P ↦
    (h.curve.mem_range _ _ P).mpr ⟨g.surjective _,g.surjective _⟩⟩
def model:Model where
  T:=T
  a:=a
  b:=b
  g2:=(div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₂.symm.trans h.g2)
  g3:=(div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₃.symm.trans h.g3)
  disc:=by exact_mod_cast h.smooth.disc
  auto g:=AddEquiv.ofBijective _ (h.bijective g)
  auto_x g:=h.curve.x_map h.curve g.toRingHom
  auto_y g:=h.curve.y_map h.curve g.toRingHom
end Fits
instance:Inhabited (Bichar Pt ℂ):=⟨{
  toFun _ _:=1
  nz _ _:=one_ne_zero
  left _ _ _:=(one_mul _).symm
  right _ _ _:=(one_mul _).symm
}⟩
lemma exists_fits {a b} (h:4*a^3+27*b^2≠0):∃ T,Fits T a b:=by
  have d:disc (-4*(a:ℂ)) (-4*(b:ℂ))≠0:=by
    rw [show disc (-4*(a:ℂ)) (-4*(b:ℂ))=(discriminant a b:ℂ) by
      rw [disc,discriminant_cast];ring]
    exact smooth_char_zero h
  obtain ⟨τ,e⟩:=surj_j (invariant (-4*(a:ℂ)) (-4*(b:ℂ)))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩:=scale_of_invariant (disc_ne (stdPair τ)) d e
  let T:Theta:=⟨τ,s,sne,default⟩
  have e2:T.pair.g₂ = -4*(a:ℂ):=T.scale.g₂.trans h2.symm
  have e3:T.pair.g₃ = -4*(b:ℂ):=T.scale.g₃.trans h3.symm
  exact ⟨T,by rw [Theta.A,e2];ring,by rw [Theta.B,e3];ring⟩
namespace Model
variable (E:Model)
lemma fits:Fits E.T E.a E.b where
  A:=by
    rw [Theta.A,E.T.scale.g₂,E.g2,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring
  B:=by
    rw [Theta.B,E.T.scale.g₃,E.g3,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring
def curve:Curve E.a E.b ℂ Pt:=E.fits.curve
@[simp] lemma curve_x:E.curve.x=E.T.x:=rfl
@[simp] lemma curve_y:E.curve.y=E.T.y:=rfl
lemma smooth:Smooth E.a E.b ℂ:=E.curve.smooth
lemma on {P} (hp:P≠0):On E.a E.b (E.T.x P) (E.T.y P):=E.fits.on hp
lemma chord {P Q} (hp:P≠0) (hq:Q≠0) (hne:P+Q≠0) :
    Chord E.a (E.T.x P) (E.T.y P) (E.T.x Q) (E.T.y Q)
      (E.T.x (P+Q)) (E.T.y (P+Q)) (E.T.slope P Q) :=
  E.fits.chord hp hq hne
@[simp] lemma _s_auto_x (E:Model) (g:ℂ ≃+* ℂ) (P:Pt):E.T.x (E.auto g P)=g (E.T.x P):=E.auto_x g P
@[simp] lemma _s_auto_y (E:Model) (g:ℂ ≃+* ℂ) (P:Pt):E.T.y (E.auto g P)=g (E.T.y P):=E.auto_y g P
lemma auto_eq_map (g) (P):E.auto g P=E.curve.map E.curve g.toRingHom P :=
  E.curve.ext (by simp) (by rw [Curve.x_map];exact E.auto_x ..)
    (by rw [Curve.y_map];exact E.auto_y ..)
@[simp] lemma auto_one (P):E.auto 1 P=P :=
  E.curve.ext (by simp) (E.auto_x ..) (E.auto_y ..)
lemma auto_mul (g h) (P):E.auto (g*h) P=E.auto g (E.auto h P):=by
  apply E.curve.ext <;> simp
lemma auto_inv (g):E.auto g⁻¹=(E.auto g).symm:=by
  ext P:1
  apply (E.auto g).injective
  rw [←auto_mul,mul_inv_cancel,auto_one,AddEquiv.apply_symm_apply]
lemma auto_congr {g h:ℂ ≃+* ℂ} {P}
    (hx:g (E.T.x P)=h (E.T.x P)) (hy:g (E.T.y P)=h (E.T.y P)) :
    E.auto g P=E.auto h P:=by
  apply E.curve.ext <;> simp [hx,hy]
@[simp] lemma auto_slope (g) (P Q) :
    E.T.slope (E.auto g P) (E.auto g Q)=g (E.T.slope P Q):=by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  rcases eq_or_ne (P+Q) 0 with eq|ne
  · rw [E.T.slope_of_sum eq,E.T.slope_of_sum (by rw [←map_add,eq,map_zero]),map_zero]
  have c:=(E.chord hp hq ne).map g.toRingHom
  apply (E.chord (by simpa) (by simpa) (by simpa [←map_add])).unique _
    E.smooth (E.on (by simpa))
  simp only [auto_x,auto_y]
  exact c.toSlope
lemma auto_zeta (g) {P} (hp:IsOfFinAddOrder P) :
    E.T.zeta (E.auto g P)=g (E.T.zeta P):=by
  let f:Pt →+ ℂ:={
    toFun Q:=E.T.zeta (E.auto g Q) - g (E.T.zeta Q)
    map_zero':=by simp
    map_add' Q R:=by
      have e:=E.auto_slope g Q R
      simp only [Theta.slope,map_sub] at e
      rw [map_add]
      linear_combination e
  }
  have e:addOrderOf P•f P=0:=by rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hp.addOrderOf_pos.ne')
end Model
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
open WeierstrassCurve
structure Berth (T:EC.Theta) (E:WeierstrassCurve ℂ):Prop where
  a₁:E.a₁=0
  a₂:E.a₂=0
  a₃:E.a₃=0
  a₄:E.a₄=T.A
  a₆:E.a₆=T.B
namespace Berth
variable {T:EC.Theta} {E:WeierstrassCurve ℂ} [E.IsElliptic]
variable (b:Berth T E)
open scoped Classical in
def seat (b:Berth T E) (P:EC.Pt):Pt E :=
  if hp:P=0 then 0 else
    Pt.mk E (T.x P) (T.y P) (by rw [T.y_sq hp,b.a₁,b.a₂,b.a₃,b.a₄,b.a₆];ring)
@[simp] lemma seat_zero:b.seat 0=0:=by simp [seat]
@[simp] lemma seat_eq_zero (P):b.seat P=0↔P=0:=by
  by_cases h:P=0 <;> simp [seat,h]
variable {P Q:EC.Pt}
lemma seat_ne (hp:P≠0):b.seat P≠0:=(b.seat_eq_zero _).not.mpr hp
@[simp] lemma seat_x (P):(b.seat P).x=T.x P:=by
  by_cases h:P=0 <;> simp [seat,h]
@[simp] lemma seat_y (P):(b.seat P).y=T.y P:=by
  by_cases h:P=0 <;> simp [seat,h]
private lemma seat_chord (hp:P≠0) (hq:Q≠0) (ha:P+Q≠0) :
    Pt.Chord (b.seat P) (b.seat Q) (T.slope P Q):=by
  have h:=T.chord hp hq ha
  by_cases hx:T.x P=T.x Q
  · obtain rfl:=((T.x_eq_iff hp hq).mp hx).resolve_right
      (add_eq_zero_iff_eq_neg.not.mp ha)
    apply Pt.Chord.tangent (b.seat_ne hp)
    simpa [Pt.dx,Pt.dy,b.a₁,b.a₂,b.a₃,b.a₄] using (h.tangent hx).symm
  · apply Pt.Chord.secant (b.seat_ne hp) (b.seat_ne hq) (by simpa)
    simpa using h.slope_eq.symm
lemma seat_add (P Q):b.seat (P+Q)=b.seat P+b.seat Q:=by
  by_cases hp:P=0
  · simp [hp]
  by_cases hq:Q=0
  · simp [hq]
  by_cases ha:P+Q=0
  · rw [ha,b.seat_zero]
    symm
    rw [Pt.add_eq_zero_iff (b.seat_ne hp) (b.seat_ne hq),add_eq_zero_iff_eq_neg.mp ha]
    simp [b.a₁,b.a₃]
  have h:=T.chord hp hq ha
  have c:=b.seat_chord hp hq ha
  have hx:(b.seat (P+Q)).x=(b.seat P+b.seat Q).x:=by
    simpa [c.x_add,b.a₁,b.a₂] using h.x_add
  refine Pt.eq_of_xy (b.seat_ne ha) c.ne hx ?_
  rw [c.y_add, ← hx,b.a₁,b.a₃,b.seat_x,b.seat_x,b.seat_y,b.seat_y,h.y_add]
  ring
lemma surj:Function.Surjective b.seat:=by
  intro P
  by_cases hp:P=0
  · exact ⟨0,by rw [b.seat_zero,hp]⟩
  have h:P.y^2=P.x^3+T.A*P.x+T.B:=by
    simpa [b.a₁,b.a₂,b.a₃,b.a₄,b.a₆] using Pt.eqn hp
  obtain ⟨U,hu,hx,hy⟩:=T.xy_surj h
  exact ⟨U,Pt.eq_of_xy (b.seat_ne hu) hp ((b.seat_x _).trans hx) ((b.seat_y _).trans hy)⟩
def equiv (b:Berth T E):EC.Pt ≃+ Pt E :=
  let f:EC.Pt →+ Pt E:=⟨⟨b.seat,b.seat_zero⟩,b.seat_add⟩
  AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr (fun P=>(b.seat_eq_zero P).mp),
    b.surj⟩
lemma x_equiv (P):(b.equiv P).x=T.x P:=b.seat_x P
lemma y_equiv (P):(b.equiv P).y=T.y P:=b.seat_y P
end Berth
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
private lemma berth_exists (E:WeierstrassCurve ℂ) [E.IsElliptic] [E.IsShortNF] :
    ∃ T,Berth T E:=by
  have d:disc (-4*E.a₄) (-4*E.a₆)≠0:=by
    have:disc (-4*E.a₄) (-4*E.a₆)=E.Δ:=by rw [disc,E.Δ_of_isShortNF];ring
    rw [this]
    exact E.isUnit_Δ.ne_zero
  obtain ⟨τ,e⟩:=surj_j (invariant (-4*E.a₄) (-4*E.a₆))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩:=scale_of_invariant (disc_ne (stdPair τ)) d e
  let T:EC.Theta:=⟨τ,s,sne,default⟩
  have e2:T.pair.g₂ = -4*E.a₄:=T.scale.g₂.trans h2.symm
  have e3:T.pair.g₃ = -4*E.a₆:=T.scale.g₃.trans h3.symm
  exact ⟨T,E.a₁_of_isShortNF,E.a₂_of_isShortNF,E.a₃_of_isShortNF,
    by rw [EC.Theta.A,e2];ring,
    by rw [EC.Theta.B,e3];ring⟩
lemma complex_uniform (E:WeierstrassCurve ℂ) [E.IsElliptic] :
    Nonempty (EC.Pt ≃+ Pt E):=by
  obtain ⟨c,hc⟩:=E.exists_variableChange_isShortNF
  obtain ⟨_,b⟩:=berth_exists (c•E)
  exact ⟨b.equiv.trans (Pt.change c rfl).symm⟩
lemma complex_fibrous (E:WeierstrassCurve ℂ) [E.IsElliptic]:Fibrous (Pt E):=by
  obtain ⟨e⟩:=complex_uniform E
  intro n hn Q
  have:NeZero n:=⟨hn⟩
  let S:=e.symm Q
  let Z:=EC.pr (EC.Z.frac n S.up)
  have hz:n•Z=e.symm Q:=by
    unfold Z S
    rw [← map_nsmul,EC.Z.nsmul_frac,EC.pr_up]
  let f:EC.Grid n ≃ Pull n Q :=
    { toFun:=fun T=>⟨e (Z+T),by
        rw [← map_nsmul,smul_add,hz,T.val_killed,add_zero,e.apply_symm_apply]⟩
      invFun:=fun P=>⟨e.symm P - Z,EC.mem_grid.mpr (by
        rw [smul_sub,hz, ← map_nsmul,P.prop,sub_self])⟩
      left_inv:=fun T=>Subtype.ext (show e.symm (e (Z+T)) - Z=T by simp)
      right_inv:=fun P=>Subtype.ext (show e (Z+(e.symm P - Z))=P by simp) }
  rw [← Nat.card_congr f,Nat.card_eq_fintype_card,EC.Grid.card]
end OAI.NumberTheory.RankCircuits.XL.Reef
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
open WeierstrassCurve
variable {F:Type} [Field F] [CharZero F]
open Cardinal in
private lemma embedding (F:Type) [Field F] [CharZero F] [Countable F] :
    Nonempty (F →+* ℂ):=by
  obtain ⟨s,hs⟩:=exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩:=exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨e⟩ : #s ≤ #t:=by
    have h:ℵ₀ < #ℂ:=by rw [mk_complex];exact aleph0_lt_continuum
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 h]
    exact mk_le_aleph0.trans h.le
  let R:=Algebra.adjoin ℚ (Set.range (Subtype.val:s→F))
  let j:=hs.1.aevalEquiv.symm.trans (ht.1.comp e e.injective).aevalEquiv
  let f:=(Subalgebra.val _).comp j.toAlgHom
  let:Algebra R ℂ:=f.toRingHom.toAlgebra
  have:Module.IsTorsionFree R ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (Subtype.val_injective.comp j.injective)
  have:=hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift:F →ₐ[R] ℂ).toRingHom⟩
variable [IsAlgClosed F]
open Cardinal Polynomial IntermediateField in
omit [CharZero F] in
private lemma orbit [Countable F] (i:F →+* ℂ)
    {z:ℂ} {s:Set ℂ} (hs:s.Finite)
    (h:∀ g:ℂ ≃+* ℂ,(∀ x,g (i x)=i x) → g z∈s) :
    z∈Set.range i:=by
  let:=i.toAlgebra
  have hb:algebraicClosure F ℂ = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  change z∈(⊥ : IntermediateField F ℂ)
  rw [← hb,mem_algebraicClosure_iff]
  by_contra hz
  apply Set.infinite_range_of_injective (f:=fun n:ℕ=>z+(n:ℂ))
    (fun _ _ e=>Nat.cast_injective (add_left_cancel e))
  apply hs.subset
  rintro _ ⟨n,rfl⟩
  have ht:Transcendental F (z+n) :=
    fun ha=>hz (by simpa using ha.sub (isAlgebraic_natCast n))
  have:Countable F[X]:=mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
  obtain ⟨g,hg⟩:=EC.extend_pair_inj
    (aeval (R:=F) z).toRingHom (aeval (R:=F) (z+n)).toRingHom
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp ht)
    mk_complex mk_complex
  change z+n∈s
  rw [← show g z=z+n from by simpa using hg X]
  exact h g (fun x=>by simpa using! hg (C x))
private lemma countable_fiber [Countable F] (E:WeierstrassCurve F) [E.IsElliptic] :
    Fibrous (Pt E):=by
  intro n hn Q
  obtain ⟨i⟩:=embedding F
  let j:=Pt.map i (rfl:E.map i=_)
  have ji:=Pt.map_injective i (rfl:E.map i=_)
  have hc:=complex_fibrous (E.map i)
  rw [← hc n hn (j Q)]
  refine Nat.card_eq_of_bijective (Pull.map j) ⟨Pull.map_injective ji, ?_⟩
  rintro ⟨P,hP⟩
  have:=hc.finite hn (j Q)
  have hg (g:ℂ ≃+* ℂ) (h:∀ x,g (i x)=i x) :
      ∃ U:Pull n (j Q),U.val.x=g P.x∧U.val.y=g P.y:=by
    have e:(E.map i).map g.toRingHom=E.map i:=by
      rw [E.map_map];exact congrArg E.map (RingHom.ext h)
    have eq:Pt.map g.toRingHom e (j Q)=j Q:=by
      apply Pt.ext <;> simp [j,h]
    exact ⟨⟨Pt.map g.toRingHom e P,by rw [← map_nsmul,hP,eq]⟩,Pt.x_map ..,Pt.y_map ..⟩
  obtain ⟨P',rfl⟩:=Pt.exists_map i (rfl:E.map i=_) (Q:=P)
    (orbit i (Set.finite_range (fun U:Pull n (j Q)=>U.val.x)) (fun g h=>by
      obtain ⟨U,u,_⟩:=hg g h;exact ⟨U,u⟩))
    (orbit i (Set.finite_range (fun U:Pull n (j Q)=>U.val.y)) (fun g h=>by
      obtain ⟨U,_,u⟩:=hg g h;exact ⟨U,u⟩))
  exact ⟨⟨P',ji (by rw [map_nsmul];exact hP)⟩,rfl⟩
open Cardinal in
omit [CharZero F] in
private lemma countable_closure (s:Set F) (hs:s.Countable) :
    ∃ K:Subfield F,Countable K∧IsAlgClosed K∧s ⊆ K:=by
  have:Countable s:=hs
  let K:=Subfield.closure s
  let L:=algebraicClosure K F
  haveI:Module.IsTorsionFree K L:=DivisionSemiring.to_moduleIsTorsionFree
  have hK : #K≤ℵ₀ :=
    (Subfield.cardinalMk_closure_le_max s).trans (max_le mk_le_aleph0 le_rfl)
  refine ⟨L.toSubfield,show Countable L from mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le hK le_rfl)),
    (IsAlgClosed.algebraicClosure_eq_bot_iff L F).mp
      (algebraicClosure.algebraicClosure_eq_bot K F), ?_⟩
  intro x hx
  exact L.algebraMap_mem (⟨x,Subfield.subset_closure hx⟩:K)
private lemma card_from_patches {X:Type} (n:ℕ) (hn:n≠0)
    (h:∀ s:Set X,s.Countable → ∃ (T:Type) (f:T→X),
      Nat.card T=n∧Function.Injective f∧s ⊆ Set.range f) :
    Nat.card X=n:=by
  have:Finite X:=by
    by_contra! hx
    let i:=Infinite.natEmbedding X
    obtain ⟨T,f,hT,_,hs⟩:=h _ (Set.countable_range i)
    have:=Nat.finite_of_card_ne_zero (hT ▸ hn:Nat.card T≠0)
    exact Set.infinite_range_of_injective i.injective ((Set.finite_range f).subset hs)
  obtain ⟨T,f,hT,hf,hs⟩:=h _ (Set.to_countable Set.univ)
  exact (Nat.card_eq_of_bijective f ⟨hf,fun _=>hs trivial⟩).symm.trans hT
private lemma fiber (E:WeierstrassCurve F) [E.IsElliptic]:Fibrous (Pt E):=by
  intro n hn Q
  apply card_from_patches _ (pow_ne_zero _ hn)
  intro s hs
  let coords:=(fun P:Pull n Q=>P.val.x) '' s ∪ (fun P=>P.val.y) '' s
  let base:Set F:={E.a₁,E.a₂,E.a₃,E.a₄,E.a₆,Q.x,Q.y}
  have hb:base.Countable:=by simp [base]
  obtain ⟨K,hK,ha,inc⟩:=countable_closure (base ∪ coords)
    (hb.union ((hs.image _).union (hs.image _)))
  let mk (x:F) (hx:x∈base):K:=⟨x,inc (.inl hx)⟩
  let D:WeierstrassCurve K :=
    ⟨mk E.a₁ (by simp [base]),mk E.a₂ (by simp [base]),mk E.a₃ (by simp [base]),
     mk E.a₄ (by simp [base]),mk E.a₆ (by simp [base])⟩
  have e:D.map K.subtype=E:=rfl
  have:D.IsElliptic:=by
    constructor
    refine isUnit_iff_ne_zero.mpr (fun hz=>E.isUnit_Δ.ne_zero ?_)
    exact (congrArg WeierstrassCurve.Δ e.symm).trans (by rw [map_Δ,hz,map_zero])
  let j:=Pt.map K.subtype e
  have ji:Function.Injective j:=Pt.map_injective ..
  obtain ⟨Q',eq⟩:=Pt.exists_map K.subtype e (Q:=Q)
    ⟨mk Q.x (by simp [base]),rfl⟩ ⟨mk Q.y (by simp [base]),rfl⟩
  let f:Pull n Q'→Pull n Q :=
    fun P=>⟨j P,((map_nsmul _ _ _).symm.trans (congrArg j P.prop)).trans eq⟩
  refine ⟨_,f,countable_fiber D n hn Q',
    fun _ _ h=>Subtype.ext (ji (congrArg Subtype.val h)), ?_⟩
  intro P hp
  obtain ⟨P',eP⟩:=Pt.exists_map K.subtype e (Q:=P.val)
    ⟨⟨_,inc (.inr (.inl ⟨P,hp,rfl⟩))⟩,rfl⟩
    ⟨⟨_,inc (.inr (.inr ⟨P,hp,rfl⟩))⟩,rfl⟩
  exact ⟨⟨P',ji (by unfold j;rw [map_nsmul,eP,P.prop,eq])⟩,Subtype.ext eP⟩
lemma geometry:Geometry:=⟨fiber⟩
end OAI.NumberTheory.RankCircuits.XL.Reef
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
structure Stage where
  n:ℕ
  L:ℝ
  half:ℕ
  lower:2^40≤(n:ℝ)
  dyadic:∃ i:ℕ,n=2^i
  gap:(((n:ℝ)^500)^10000)≤L
  compact:L≤Real.exp n
  half_pos:1≤(half:ℝ)
  half_le:(half:ℝ)≤L
namespace Stage
variable (p:Stage)
def e:Housing.Env:=envelope p.n p.L
def A:ℕ:=p.n^500
def w:ℕ:=p.n^100
def marker:ℕ:=p.n^120
def spec:ℕ:=p.n^140
def cat:ℕ:=p.n^90
def N:ℝ:=p.n
lemma cast_N:p.N=(p.n:ℝ):=rfl
lemma cast_d:(p.e.d:ℝ)=p.N^200:=Nat.cast_pow _ _
lemma cast_A:(p.A:ℝ)=p.N^500:=Nat.cast_pow _ _
lemma cast_w:(p.w:ℝ)=p.N^100:=Nat.cast_pow _ _
lemma cast_marker:(p.marker:ℝ)=p.N^120:=Nat.cast_pow _ _
lemma cast_spec:(p.spec:ℝ)=p.N^140:=Nat.cast_pow _ _
lemma cast_cat:(p.cat:ℝ)=p.N^90:=Nat.cast_pow _ _
lemma gap_A:(p.A:ℝ)^10000≤p.L:=by rw [cast_A];exact p.gap
lemma N_pos:0<p.N:=by exact lt_of_lt_of_le (by norm_num) p.lower
lemma L_pos:0<p.L:=by exact lt_of_lt_of_le (pow_pos (pow_pos p.N_pos _) _) p.gap
lemma A_pos:0<p.A:=by exact pow_pos (Nat.cast_pos.mp p.N_pos) _
lemma A_pos':0<(p.A:ℝ):=by exact_mod_cast p.A_pos
lemma power_sign (x:ℝ) (m:ℕ) :
    x^m=x^m∧(x≤0∨0<x^m):=by
  exact ⟨rfl,(le_or_gt x 0).imp_right (fun h=>pow_pos h m)⟩
lemma Nbig:(2:ℝ)^40≤p.N:=p.lower
lemma N1:1≤p.N:=by linarith [p.Nbig]
lemma nbig:2^40≤p.n:=by exact_mod_cast p.lower
lemma n1:1≤p.n:=by have:=p.nbig;omega
set_option maxRecDepth 4096 in
lemma d_posR:0<(p.e.d:ℝ):=by rw [p.cast_d];exact pow_pos p.N_pos 200
lemma powPay {c:ℝ} {a b:ℕ} (hc:c≤2^40) (h:a<b):c*p.N^a≤p.N^b:=calc
 _≤p.N*p.N^a:=mul_le_mul_of_nonneg_right (hc.trans p.Nbig) (pow_nonneg p.N_pos.le _)
 _=p.N^(a+1):=(pow_succ' _ _).symm
 _≤_:=pow_le_pow_right₀ p.N1 h
lemma npay {c a b:ℕ} (hc:c≤2^40) (h:a<b):c*p.n^a≤p.n^b:=by
 have e:=p.powPay (c:=c) (by exact_mod_cast hc) h
 unfold N at e
 exact_mod_cast e
lemma w47:47*p.w≤p.marker:=p.npay (by decide) (by decide)
lemma marker_le_spec:p.marker≤p.spec:=pow_le_pow_right₀ p.n1 (by decide:120≤140)
lemma wpos:0<p.w:=pow_pos p.n1 _
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
inductive Hue where | red | blue | mark | fog
  deriving DecidableEq,Repr
open Hue
instance:Fintype Hue where
  elems:={red,blue,mark,fog}
  complete x:=by cases x <;> simp
def Hue.sum {α:Type*} [Add α] (f:Hue→α) :=
  f red+f blue+f mark+f fog
lemma Hue.bump {α:Type*} [AddCommSemigroup α] {f g:Hue→α}
    {i:Hue} {a:α} (hoff:∀ j,j≠i → g j=f j)
    (hon:g i=f i+a):sum g=sum f+a:=by
  cases i <;> simp [sum,hon,hoff] <;> ac_rfl
@[simp] theorem hue_card:Fintype.card Hue=4:=by decide
namespace Stage
variable (p:Stage)
def full:Hue→ℕ
  | red=>p.w
  | blue=>47*p.w
  | mark=>p.marker
  | fog=>p.spec
lemma full_lo (i):p.w≤p.full i:=by
  have:=p.w47
  have:=p.marker_le_spec
  cases i <;> simp only [full] <;> omega
lemma full_hi (i):p.full i≤p.spec:=by
  have:=p.w47
  have:=p.marker_le_spec
  cases i <;> simp only [full] <;> omega
lemma full_mark {i} (hi:i≠fog):p.full i≤p.marker:=by
  have:=p.w47
  cases i <;> simp_all only [full,ne_eq,not_true_eq_false] <;> omega
lemma cast_full (i) :
    (p.w:ℝ)≤p.full i∧(p.full i:ℝ)≤p.spec :=
  ⟨by exact_mod_cast p.full_lo i,by exact_mod_cast p.full_hi i⟩
lemma full_pos (i):0<p.full i:=p.wpos.trans_le (p.full_lo i)
end Stage
structure Shape (p:Stage) where
  n:Hue→ℕ
  le (i):n i≤p.full i
  hit:∃ i,i≠fog∧n i=p.full i
namespace Shape
lemma ext {p:Stage} {x y:Shape p} (e:x.n=y.n):x=y:=by cases x;cases y;congr
variable {p:Stage} (s:Shape p)
lemma bound (i):(s.n i:ℝ)≤p.spec:=by
  exact_mod_cast (s.le i).trans (p.full_hi i)
lemma red_bound:(s.n red:ℝ)≤p.w:=by exact_mod_cast s.le red
lemma blue_bound:(s.n blue:ℝ)≤47*p.w:=by exact_mod_cast s.le blue
lemma mark_bound:(s.n mark:ℝ)≤p.marker:=by exact_mod_cast s.le mark
lemma w_le:p.w≤Hue.sum s.n:=by
  obtain ⟨i,hi,h⟩:=s.hit
  apply (p.full_lo i).trans
  rw [← h]
  unfold Hue.sum
  cases i <;> omega
def bits:=Hue.sum s.n - p.w
lemma bits_add:s.bits+p.w=Hue.sum s.n:=Nat.sub_add_cancel s.w_le
def finish (i:Hue):Shape p where
  n:=Function.update s.n i (p.full i)
  le j:=by
    by_cases h:j=i
    · simp [h]
    simpa [h] using s.le j
  hit:=by
    obtain ⟨j,hj,he⟩:=s.hit
    exact ⟨j,hj,by by_cases h:j=i <;> simp [h,he]⟩
open scoped Classical in
def erase (i:Hue):Shape p :=
  let n:=Function.update s.n i 0
  if h:∃ j,j≠fog∧n j=p.full j then {
    n
    le j:=by
      by_cases hj:j=i
      · simp [n,hj]
      simpa [n,hj] using s.le j
    hit:=h
  } else s
lemma erase_off (i j) (h:j≠i):(s.erase i).n j=s.n j:=by
  unfold erase;dsimp;split <;> simp [h]
private lemma erases (i) (hi:s.n i<p.full i∨i=fog) :
    (s.erase i).n i=0:=by
  obtain ⟨j,hj,h⟩:=s.hit
  have hj':j≠i:=by rintro rfl;rcases hi with hi | hi;exact hi.ne h;contradiction
  unfold erase
  dsimp
  rw [dite_eq_left ⟨j,hj,by simp [hj',h]⟩]
  simp
@[simp] theorem erase_fog:(s.erase fog).n fog=0:=erases s fog (.inr rfl)
lemma erase_self (i) (hi:s.n i<p.full i):(s.erase i).n i=0 :=
  erases s i (.inl hi)
structure Move (t:Shape p) (i:Hue) (k:ℕ):Prop where
  off (j):j≠i→t.n j=s.n j
  on:t.n i=s.n i+k
lemma finish_move (i):s.Move (s.finish i) i (p.full i - s.n i) where
  off _ h:=Function.update_of_ne h _ _
  on:=(Function.update_self ..).trans (Nat.add_sub_of_le (s.le i)).symm
lemma fog_move:(s.erase fog).Move s fog (s.n fog) where
  off j h:=(s.erase_off _ j h).symm
  on:=by simp
variable {s t:Shape p} {i:Hue} {k:ℕ}
lemma Move.bits (h:s.Move t i k):t.bits=s.bits+k:=by
  have e:=Hue.bump h.off h.on
  have:=t.bits_add
  have:=s.bits_add
  omega
lemma Move.le (h:s.Move t i k):s.n i+k≤p.full i:=h.on ▸ t.le i
lemma Move.lt (h:s.Move t i k) (hk:0<k):s.n i<p.full i:=by
  have:=h.le;omega
lemma Move.k_le (h:s.Move t i k):k≤p.spec :=
  (Nat.le_add_left _ _).trans (h.le.trans (p.full_hi i))
lemma Move.zero (h:s.Move t i 0):t=s:=by
  apply Shape.ext
  funext j
  by_cases hj:j=i
  · simp [hj,h.on]
  · exact h.off j hj
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
