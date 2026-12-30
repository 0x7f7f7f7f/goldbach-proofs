import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P034
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P035
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Order.Interval.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally
open scoped BigOperators
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S:Scene} {P:Setup F S}
def recolor (σ:Gal(K/ℚ)) (x:Batch P K):Batch P K :=
  let f:=RingOfIntegers.mapRingHom σ.symm.toAlgHom.toRingHom
  have hi:Function.Injective f :=
    fun _ _ h=>Subtype.ext (σ.symm.injective (congrArg Subtype.val h))
  { x with
    signal:=fun a l=>f (x.signal a l)
    inj:=fun _ _ h=>x.inj (funext fun l=>hi (congrFun h l)) }
variable (ι:K →+* F)
lemma recolor_tag {x:Batch P K} {b:Band} {m:ℕ} (h:x.Tagged ι b m)
    (σ:Gal(K/ℚ)) :
    (recolor σ x).Tagged (paint ι σ) b m :=
  fun l=>(h l).map σ.symm.toAlgHom.toRingHom _ (RingHom.ext fun _ =>
    congrArg ι (σ.apply_symm_apply _))
lemma recolor_cube {x:Batch P K} {w} (h:x.Cube w) (σ:Gal(K/ℚ)) :
    (recolor σ x).Cube w :=
  fun a l τ=>h a l (τ.comp σ.symm.toAlgHom.toRingHom)
def prior (t:Finset ℝ) (j:ℝ) :=
  insert 0 (t.filter fun i=>i<j)
structure Offered (b:ℝ→Band) (m:ℝ→ℕ) (x:ℝ→Batch P K)
    (c:ℝ→Cut) (t:Finset ℝ) (s w:ℝ):Prop where
  pos:∀ i∈t,0 < i
  sorted:Ordered b (insert 0 t)
  ready:∀ j∈t,Ready K b m (prior t j) j (c j) s w
  cube:∀ i∈insert 0 t,(x i).Cube (w+i)
  tag:∀ i∈insert 0 t,(x i).Tagged ι (b i) (m i)
variable {b:ℝ→Band} {m:ℝ→ℕ} {x:ℝ→Batch P K}
    {c:ℝ→Cut} {t:Finset ℝ} {s w:ℝ} {ι}
lemma Offered.drop {j} (h:Offered ι b m x c (insert j t) s w)
    (lt:∀ i∈t,i<j):Offered ι b m x c t s w where
  pos _ hi:=h.pos _ (Finset.mem_insert_of_mem hi)
  sorted:=h.sorted.subset (by simp)
  ready i hi:=by
    simpa [prior,Finset.filter_insert,(lt i hi).not_gt]
      using h.ready i (Finset.mem_insert_of_mem hi)
  cube _ hi:=h.cube _ (by rw [Finset.insert_comm];exact Finset.mem_insert_of_mem hi)
  tag _ hi:=h.tag _ (by rw [Finset.insert_comm];exact Finset.mem_insert_of_mem hi)
variable [IsGalois ℚ K] [Laws P] [Rebates P] [Spectrum.WAPI]
def tray (s w:ℝ) (x:ℝ→Batch P K) (t:Finset ℝ) :=
  point s (x 0) + ∑ i∈t,(point s (x i)+s*paid K w i)
lemma Offered.build (h:Offered ι b m x c t s w) (σ:ℝ→Gal(K/ℚ)) :
    ∃ z:Batch P K,
      z.Cube w ∧
      (∀ i∈insert 0 t,z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z≤tray s w x t -
        ∑ p∈pairs (insert 0 t),m p.1*(m p.2:ℝ) *
          saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2):=by
  induction t using Finset.induction_on_max with
  | empty =>
    refine ⟨recolor (σ 0) (x 0),recolor_cube ?_ _, ?_, ?_⟩
    · simpa using h.cube 0 (by simp)
    · simp only [Finset.insert_empty,Finset.mem_singleton,forall_eq]
      exact recolor_tag ι (h.tag 0 (by simp)) _
    simp only [tray,Finset.insert_empty,pairs_singleton,Finset.sum_empty,sub_zero,add_zero]
    exact le_rfl
  | insert j t lt ih =>
    obtain ⟨y,cy,ty,hy⟩:=ih (h.drop lt)
    have r:=h.ready j (by simp)
    rw [prior,Finset.filter_insert,ite_eq_right (lt_irrefl j),
      Finset.filter_true_of_mem lt] at r
    obtain ⟨z,cz,tz,hz⟩:=merge ι σ r y (recolor (σ j) (x j))
      cy (recolor_cube (h.cube j (by simp)) _) ty
      (recolor_tag ι (h.tag j (by simp)) _)
    rw [Finset.insert_comm (0:ℝ) j]
    refine ⟨z,cz,tz,hz.trans ?_⟩
    rw [show point s (recolor (σ j) (x j))=point s (x j) from rfl]
    rw [pairs_add r.above,tray,Finset.sum_insert (show j∉t from fun e=>(lt j e).false)]
    (simp only [tray] at *; linarith )
def south (m:ℕ) (b:Band):=m*b.mu
def spanU (b:ℝ→Band) (m:ℝ→ℕ) (t:Finset ℝ) :=
  ∑ i∈insert 0 t,south (m i) (b i)
def rate (K:Type) [Field K] [NumberField K] (b:ℝ→Band) (m:ℝ→ℕ) (t:Finset ℝ) :=
  spanU b m t/finrank ℚ K
variable [Harvest P]
lemma Offered.price (h:Offered ι b m x c t (rate K b m t) w)
    (σ:ℝ→Gal(K/ℚ)) :
    (∑ p∈pairs (insert 0 t),m p.1*(m p.2:ℝ) *
        saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2))
      ≤ tray (rate K b m t) w x t:=by
  obtain ⟨z,_,tz,hz⟩:=h.build σ
  let e (i : ↥(insert 0 t:Finset ℝ)):Entry K:=⟨σ i,b i,m i⟩
  have sep:Separate e:=by
    intro i j ne _
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne ne) with lt|lt
    · exact (h.sorted.sep _ i.property _ j.property lt).not_gt (hb.1.trans ha.2)
    · exact (h.sorted.sep _ j.property _ i.property lt).not_gt (ha.1.trans hb.2)
  have g:=Harvest.highSub z.desk ι e sep z.signal (fun i=>tz i i.property)
  have:DeskTheory.mu e=rate K b m t:=by
    unfold rate spanU
    rw [div_eq_inv_mul, ← Finset.sum_attach]
    rfl
  rw [this,z.desk.H_inj z.inj] at g
  (have u:=z.N_pos;unfold point Batch.e Batch.h at hz;field_simp at hz;apply le_of_mul_le_mul_left _ u;linarith)
open Leaf
lemma Offered.price_avg (h:Offered ι b m x c t (rate K b m t) w)
    (q:ℝ→Prob (Gal(K/ℚ))) :
    (∑ p∈pairs (insert 0 t),m p.1*(m p.2:ℝ) *
      (q p.1).avg (fun σ=>(q p.2).avg (saving ι (c p.2) (b p.1) (b p.2) σ)))
      ≤ tray (rate K b m t) w x t:=by
  have g:=mix_pairs (insert 0 t) q (fun i j σ τ =>
    -(m i*(m j:ℝ)*saving ι (c j) (b i) (b j) σ τ))
    (c := -tray _ _ _ _) (fun σ=>by
      rw [Finset.sum_neg_distrib]
      exact neg_le_neg (h.price σ))
  simpa only [Prob.avg_neg, ← Prob.mul_avg,Finset.sum_neg_distrib,neg_le_neg_iff] using g
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real Set MeasureTheory Filter
def avg (f:ℝ→ℝ) :=
  ∫ x in Ioi (0:ℝ),exp (-x)*f x
lemma avg_log :
    avg (fun x↦x*log x)=1 - eulerMascheroniConstant:=by
  have hg:Complex.Gamma =ᶠ[nhds ((1:ℕ)+1:ℂ)] Complex.GammaIntegral:=by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds
      (show 0<((1:ℕ)+1:ℂ).re by norm_num))] using fun _↦Complex.Gamma_eq_integral
  have h:=hg.deriv_eq
  rw [Complex.deriv_Gamma_nat,(Complex.hasDerivAt_GammaIntegral
    (show 0<((1:ℕ)+1:ℂ).re by norm_num)).deriv] at h
  norm_num at h
  rw [← Complex.ofReal_inj,avg,Complex.ofReal_sub,Complex.ofReal_one,
    ← integral_complex_ofReal]
  rw [sub_eq_neg_add,h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  push_cast
  ring
structure Mean (f:ℝ→ℝ) (r:ℝ):Prop where
  int:IntegrableOn (fun x↦exp (-x)*f x) (Ioi 0)
  eq:avg f=r
variable {f g:ℝ→ℝ} {r s:ℝ}
lemma Mean.of_ne_zero (h:avg f=r) (hne:r≠0):Mean f r :=
  ⟨by by_contra hh;exact hne (h.symm.trans (integral_undef hh)),h⟩
lemma Mean.add (hf:Mean f r) (hg:Mean g s) :
    Mean (fun x↦f x+g x) (r+s):=by
  constructor
  · simp_rw [mul_add]
    exact hf.int.add hg.int
  rw [← hf.eq, ← hg.eq,avg,avg,avg, ← integral_add hf.int hg.int]
  simp_rw [mul_add]
lemma Mean.mul (c:ℝ) (hf:Mean f r) :
    Mean (fun x↦c*f x) (c*r):=by
  constructor
  · simp_rw [mul_left_comm (exp _) c]
    exact hf.int.const_mul c
  rw [← hf.eq,avg,avg, ← integral_const_mul]
  simp_rw [mul_left_comm (exp _) c]
lemma mean_pow (n:ℕ):Mean (fun x↦x^n) n.factorial:=by
  refine Mean.of_ne_zero ?_ (by positivity)
  rw [avg, ← Gamma_nat_eq_factorial,Gamma_eq_integral (by positivity),add_sub_cancel_right]
  simp_rw [Real.rpow_natCast]
lemma mean_const (c:ℝ):Mean (fun _↦c) c:=by
  simpa using (mean_pow 0).mul c
lemma mean_id:Mean (fun x↦x) 1:=by simpa using mean_pow 1
lemma mean_sq:Mean (fun x↦x^2) 2:=by simpa using mean_pow 2
lemma mean_moment (a b c d:ℝ) :
    Mean (fun x↦a+b*x+c*x^2+d*(x*log x))
      (a+b+c*2+d*(1 - eulerMascheroniConstant)):=by
  simpa only [mul_one] using ((((mean_const a).add (mean_id.mul b)).add (mean_sq.mul c)).add
    ((Mean.of_ne_zero avg_log (by linarith [eulerMascheroniConstant_lt_two_thirds])).mul d))
lemma mean_gauge {a:ℝ} (ha:0<a) (hf:Config.Gauge f) :
    Mean (fun x↦f (a⁻¹*x)) (Config.expAvg a f):=by
  constructor
  · obtain ⟨hc,C,hC⟩:=hf
    have hm:=((mean_const 1).add (mean_id.mul a⁻¹)).mul C
    refine Integrable.mono' hm.int (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · exact (by fun_prop:ContinuousOn (fun x↦exp (-x)) _).mul
        (hc.comp' (by fun_prop) (fun x hx↦show 0≤a⁻¹*x by bound [mem_Ioi.mp hx]))
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    exact hC _ (by bound [mem_Ioi.mp hx])
  · have h:=integral_comp_mul_left_Ioi (fun x↦exp (-x)*f (a⁻¹*x)) 0 ha
    simp_rw [mul_zero,smul_eq_mul,inv_mul_cancel_left₀ ha.ne'] at h
    rw [eq_inv_mul_iff_mul_eq₀ ha.ne'] at h
    rw [avg, ← h, ← integral_const_mul,Config.expAvg]
    simp_rw [neg_mul,mul_assoc]
lemma Mean.le (hf:Mean f r) (hg:Mean g s) (h:∀ x,0<x→f x≤g x):r ≤ s:=by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.int hg.int measurableSet_Ioi fun x hx ↦
    mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le
lemma gauge_lipschitzWith {K} (hf:LipschitzWith K f):Config.Gauge f:=by
  refine ⟨hf.continuous.continuousOn, |f 0|+K,fun x hx ↦ ?_⟩
  (have u:=hf.dist_le_mul x 0;rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hx] at u;rw [abs_le];constructor <;>linarith [abs_le.mp u,le_abs_self (f 0),neg_le_abs (f 0),mul_nonneg (abs_nonneg (f 0)) hx,K.coe_nonneg])
end OAI.NumberTheory.RankCircuits.GScan
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real
open scoped ComplexConjugate
def T (f:ℂ→ℂ) (n:ℕ):=iteratedDeriv n f 0/n.factorial
private lemma fact_ne (n:ℕ):(n.factorial:ℂ)≠0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
lemma T_pow (x:ℂ) (j k:ℕ) :
    T (fun z↦(x+z)^j) k=(j.choose k:ℂ)*x^(j-k):=by
  rw [T,iteratedDeriv_comp_const_add k (·^j)]
  beta_reduce
  rw [add_zero,iteratedDeriv_pow,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [div_eq_iff (fact_ne _)]
  ring
lemma T_mul (n:ℕ) {f g:ℂ→ℂ} (hf:ContDiffAt ℂ n f 0) (hg:ContDiffAt ℂ n g 0) :
    T (f*g) n = ∑ q∈Finset.range (n+1),T f q*T g (n-q):=by
  unfold T
  rw [iteratedDeriv_mul hf hg,Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  rw [div_eq_iff (fact_ne _)]
  ring
lemma T_bound {f:ℂ→ℂ} (hf:Differentiable ℂ f) (n:ℕ) (h C:ℝ)
    (hb:∀ z:ℂ, ‖z‖ = exp h → ‖f z‖ ≤ exp (C+n*h)) :
    ‖T f n‖ ≤ exp C:=by
  rw [T,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (exp_pos h)
    hf.diffContOnCl (fun z hz↦hb z (by simpa using hz))).trans ?_
  rw [exp_add,exp_nat_mul]
  field_simp;exact le_rfl
lemma T_translate (y v:ℂ) (j k:ℕ) :
    T (fun z↦(y+v+z)^j) k =
      ∑ p∈Finset.range (j+1),
        ((j.choose p:ℂ)*v^(j-p))*T (fun z↦(y+z)^p) k:=by
  let F (p:ℕ) (z:ℂ):=((j.choose p:ℂ)*v^(j-p))*(y+z)^p
  have hf:∀ p,ContDiffAt ℂ k (F p) 0:=by unfold F;intro;fun_prop
  have e:(fun z↦(y+v+z)^j) =
      fun z ↦ ∑ p∈Finset.range (j+1),F p z:=by
    funext z
    rw [add_right_comm,add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold F;ring
  rw [e,T,iteratedDeriv_fun_sum (fun p _↦hf p),Finset.sum_div]
  unfold F
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,T]
  ring
def atom (t:ℝ) (y:ℂ) (p:ℕ) (z:ℂ) :=
  (y+z)^p*Complex.exp (-(t*(conj y*z)))
def tail (t:ℝ) (y:ℂ) (z:ℂ) :=
  Complex.exp (t*(conj y*z))
def core (t g:ℝ) (y:ℂ) (p q:ℕ) :=
  (exp (-(G t (2*g) p)+G t g q):ℂ)*T (atom t y p) q
def left (t g r:ℝ) (v:ℂ) (j p:ℕ) :=
  (exp (r*j+G t (2*g) p):ℂ)*((j.choose p:ℂ)*v^(j-p))
def right (t g r:ℝ) (y:ℂ) (k q:ℕ) :=
  (exp (-r*k - G t g q):ℂ)*T (tail t y) (k-q)
lemma factor {t g r:ℝ} {y v x:ℂ} (hx:x=exp r*(y+v)) (j k:ℕ) :
    (j.choose k:ℂ)*x^(j-k) =
      ∑ p∈Finset.range (j+1), ∑ q∈Finset.range (k+1),
        core t g y p q*left t g r v j p*right t g r y k q:=by
  have e:(j.choose k:ℂ)*x^(j-k) =
      exp (r*(j-k:ℝ))*T (fun z↦(y+v+z)^j) k:=by
    rw [T_pow,hx,mul_pow]
    rcases le_or_gt k j with h|h
    · rw [← Nat.cast_sub h,mul_comm r,exp_nat_mul,Complex.ofReal_pow]
      ring
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
  rw [e,T_translate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ep:(fun z↦(y+z)^p)=atom t y p*tail t y:=by
    funext z
    rw [Pi.mul_apply,atom,tail,mul_assoc, ← Complex.exp_add,neg_add_cancel,
      Complex.exp_zero,mul_one]
  rw [ep,T_mul k (by unfold atom;fun_prop) (by unfold tail;fun_prop),
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have eg:exp (r*(j-k:ℝ)) =
      exp (-(G t (2*g) p)+G t g q)*exp (r*j+G t (2*g) p) *
        exp (-r*k - G t g q):=by
    rw [← exp_add, ← exp_add]
    congr 1;ring
  rw [eg,Complex.ofReal_mul,Complex.ofReal_mul,core,left,right]
  ring
variable {t g:ℝ}
lemma core_bound (ht:0<t) (hg:10≤g) {y:ℂ} (hy : ‖y‖ ≤ 2*exp g)
    (p q:ℕ) :
    ‖core t g y p q‖ ≤ exp (t*(‖y‖^2+exp (-g))/2):=by
  obtain ⟨h,hh,he⟩:=G_support ht (show 0≤g by positivity) q
  rw [core,norm_mul,Complex.norm_of_nonneg (exp_pos _).le,
    ← le_div_iff₀' (exp_pos _), ← exp_sub]
  refine T_bound (by unfold atom;fun_prop) q h _ (fun z hz ↦ ?_)
  have e : ‖y+z‖^2 = ‖z‖^2 + ‖y‖^2+2*(conj y*z).re:=by
    rw [add_comm,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,
      Complex.normSq_add,mul_comm z]
  have bd : ‖y+z‖ ≤ exp (2*g):=by
    rw [two_mul,exp_add]
    linarith [norm_add_le y z,Real.exp_le_exp.mpr (abs_le.mp hh).2,mul_le_mul_of_nonneg_right (show 3≤exp g by linarith [Real.add_one_le_exp g]) (Real.exp_pos g).le]
  rw [atom,norm_mul,norm_pow,Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_bound ht (by positivity) p (norm_nonneg _) bd) (exp_pos _).le).trans ?_
  rw [e,hz, ← exp_add,exp_le_exp,he]
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -(2*g) ≤ -g by linarith)) ht.le]
lemma right_bound (ht:0<t) (hg:10≤g) (r:ℝ)
    {y:ℂ} (hy : ‖y‖ ≤ 2*exp g) {q k:ℕ} (hq:q≤k) :
    ‖right t g r y k q‖ ≤ exp (3*g*(k-q:ℝ) +
      (-r*k - G t g k+t*(2*exp (-g)))):=by
  rw [right,norm_mul,Complex.norm_of_nonneg (exp_pos _).le,
    ← le_div_iff₀' (exp_pos _), ← exp_sub]
  refine T_bound (by unfold tail;fun_prop) _ (-g-g) _ (fun z hz ↦ ?_)
  have h:(conj y*z).re≤2*exp (-g):=by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj,hz,exp_sub]
    (field_simp;nlinarith )
  rw [tail,Complex.norm_exp,Complex.re_ofReal_mul,exp_le_exp,Nat.cast_sub hq]
  linarith [abs_le.mp (G_lip ht (show 0≤g by linarith) hq),mul_le_mul_of_nonneg_left h ht.le]
lemma choose_bound (g:ℝ) {p j:ℕ} (hp:p≤j) :
    (j.choose p:ℝ)≤exp (j*exp (-g)+g*(j-p:ℝ)):=by
  rw [← sub_neg_eq_add,neg_mul_eq_neg_mul,mul_comm (-g), ← Nat.cast_sub hp,exp_sub,
    le_div_iff₀ (exp_pos _),exp_nat_mul,exp_nat_mul]
  refine le_trans (b:=(1+exp (-g))^j) ?_ (by
    gcongr;linarith [add_one_le_exp (exp (-g))])
  rw [add_pow]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _↦by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
  rw [one_pow,one_mul,mul_comm]
lemma left_bound (ht:0<t) (hg:10≤g) (r:ℝ)
    {v:ℂ} {d:ℝ} (hv : ‖v‖ ≤ exp (d - 3*g)) {p j:ℕ} (hp:p≤j) :
    ‖left t g r v j p‖ ≤ exp (d*(j-p:ℝ) +
      (r*j+G t (2*g) j+j*exp (-g))):=by
  rw [left,norm_mul,Complex.norm_of_nonneg (exp_pos _).le,norm_mul,
    Complex.norm_natCast,norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (choose_bound g hp)
    (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,Nat.cast_sub hp, ← exp_add, ← exp_add,exp_le_exp]
  linarith [abs_le.mp (G_lip ht (show 0≤2*g by linarith) hp)]
end OAI.NumberTheory.RankCircuits.GScan
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real
structure Scan where
  b:Band
  w:ℝ
  g:ℝ
  hg:10≤g
namespace Scan
variable (s:Scan)
def u:=s.b.a⁻¹
def v:=s.b.b⁻¹
lemma hu:0<s.u:=inv_pos.mpr s.b.pos
lemma hv:0<s.v:=inv_pos.mpr s.b.pos'
lemma huv:s.v<s.u:=sub_pos.mp s.b.mu_pos
def r:=s.w - log (s.b.mu/s.u)/2
def theta:=s.b.mu/2+3*s.u*exp (-s.g)
def lhs (x:ℝ) :=
  s.r*x+s.u*gauge (2*s.g) (x/s.u)+x*exp (-s.g)
def rhs (x:ℝ) :=
  -s.r*x - s.u*gauge s.g (x/s.u)+s.u*(2*exp (-s.g))
def fee:=s.b.feeG s.w+100/s.b.a*exp (-s.g)
open scoped NNReal
private lemma lip (c:ℝ):LipschitzWith ‖c‖₊ (fun x↦c*x) :=
  lipschitzWith_smul (β:=ℝ) c
lemma gauge_lhs:Config.Gauge s.lhs:=by
  unfold lhs
  simp_rw [div_eq_inv_mul,mul_comm _ (exp _)]
  exact gauge_lipschitzWith (((lip s.r).add ((lip s.u).comp
    ((gauge_lipschitz (show 0≤2*s.g by linarith [s.hg])).comp (lip s.u⁻¹)))).add
    (lip (exp (-s.g))))
lemma gauge_rhs:Config.Gauge s.rhs:=by
  unfold rhs
  simp_rw [div_eq_inv_mul]
  exact gauge_lipschitzWith (((lip (-s.r)).sub ((lip s.u).comp
    ((gauge_lipschitz (show 0 ≤ s.g by linarith [s.hg])).comp (lip s.u⁻¹)))).add
    (LipschitzWith.const _))
def rate:=s.b.mu*(s.w - 1/2)+s.b.edge
lemma free_eq {x:ℝ} (hx:0<x) :
    s.r*(s.u*x - s.v*x)+s.u*(free x - free (s.v*x/s.u)) =
      s.rate*x+s.b.mu/2*(x*log x):=by
  have hu:=s.hu.ne'
  unfold r free
  rw [log_div s.b.mu_pos.ne' hu,log_div (mul_ne_zero s.hv.ne' hx.ne') hu,
    log_mul s.hv.ne' hx.ne']
  field_simp
  (simp only [rate,Band.edge,Band.mu,u,v] at *; ring)
lemma point_bound {x:ℝ} (hx:0<x) :
    s.lhs (s.u*x)+s.rhs (s.v*x) ≤
      3*s.u*exp (-s.g)+(s.rate+s.u*exp (-s.g))*x +
        s.u*exp (-s.g)*x^2+s.b.mu/2*(x*log x):=by
  unfold lhs rhs
  rw [mul_div_cancel_left₀ _ s.hu.ne']
  have hp:0<s.v*x/s.u:=by bound [s.hu,s.hv]
  have hq:free (s.v*x/s.u)≤gauge s.g (s.v*x/s.u)+exp (-s.g)*(1+x^2)/2:=by
    refine (free_le_gauge (show 0 ≤ s.g by linarith [s.hg]) hp).trans ?_
    have:s.v*x/s.u≤x:=by (rw [div_le_iff₀ s.hu,mul_comm x];exact mul_le_mul_of_nonneg_right s.huv.le hx.le)
    gcongr
  linarith only [s.free_eq hx,mul_le_mul_of_nonneg_left hq s.hu.le,mul_le_mul_of_nonneg_left (gauge_le_free (show 0≤2*s.g by linarith [s.hg]) hx) s.hu.le,mul_nonneg s.hu.le (Real.exp_pos (-s.g)).le,mul_nonneg (mul_nonneg s.hu.le (Real.exp_pos (-s.g)).le) (sq_nonneg x)]
lemma bound :
    s.theta+(Config.expAvg s.b.a s.lhs+Config.expAvg s.b.b s.rhs) ≤ s.fee:=by
  have h:=((mean_gauge s.b.pos s.gauge_lhs).add (mean_gauge s.b.pos' s.gauge_rhs)).le
    (mean_moment _ _ _ _) (fun _ hx↦s.point_bound hx)
  (have k:=mul_nonneg s.hu.le (Real.exp_pos (-s.g)).le;unfold theta fee Band.feeG;unfold rate at h;rw [div_eq_mul_inv 100];change _≤_+100*s.u*_;linarith)
def scale (z:ℂ):=(exp (-s.r):ℂ)*z
lemma wr:s.w ≤ s.r:=by
  have:s.b.mu ≤ s.u:=by exact sub_le_self _ s.hv.le
  have h:=log_nonpos (show 0 ≤ s.b.mu/s.u by bound [s.hu,s.b.mu_pos]) (by bound [s.hu])
  (simp only [r] at *; linarith )
lemma scale_norm (z:ℂ) : ‖s.scale z‖ = exp (-s.r) * ‖z‖ := by
  rw [scale,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
lemma unscale (z c:ℂ) :
    z=exp s.r*(s.scale (z-c)+s.scale c):=by
  rw [scale,scale, ← mul_add,sub_add_cancel, ← mul_assoc,
    ← Complex.ofReal_mul,exp_pair,Complex.ofReal_one,one_mul]
lemma scale_small {z:ℂ} (hz : ‖z‖ ≤ 2*exp (s.w+s.g)) :
    ‖s.scale z‖ ≤ 2*exp s.g:=by
  rw [scale_norm]
  refine (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  gcongr;linarith [s.wr]
variable {t:ℝ}
def Core (t:ℝ) (z:ℂ):=core (t*s.u) s.g (s.scale z)
def Left (t:ℝ) (c:ℂ):=left (t*s.u) s.g s.r (s.scale c)
def Right (t:ℝ) (z:ℂ):=right (t*s.u) s.g s.r (s.scale z)
lemma factor_scan (z c:ℂ) (j k:ℕ) :
    (j.choose k:ℂ)*z^(j-k) =
      ∑ p∈Finset.range (j+1), ∑ q∈Finset.range (k+1),
        s.Core t (z-c) p q*s.Left t c j p*s.Right t (z-c) k q :=
  factor (s.unscale z c) j k
lemma factor_left (ht:0<t) {d ε:ℝ} (hε:0<ε) {c:ℂ}
    (hc : ‖c‖ ≤ exp (s.w+d*s.b.a - 3*s.g)) {p j:ℕ} (hp:p≤j) :
    ‖s.Left t c j p‖ ≤ exp (d*s.b.a*(j-p:ℝ)+t*(s.lhs (j/t)+ε)):=by
  have hv : ‖s.scale c‖ ≤ exp (d*s.b.a - 3*s.g):=by
    rw [scale_norm]
    refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [s.wr]
  unfold Left
  refine (left_bound (mul_pos ht s.hu) s.hg s.r hv hp).trans ?_
  rw [exp_le_exp,lhs,div_div]
  (simp only [G] at *; field_simp;nlinarith )
lemma factor_right (ht:0<t) {ε reach:ℝ} (hε:0<ε) (hr:3*s.g≤reach)
    {z:ℂ} (hz : ‖z‖ ≤ 2*exp (s.w+s.g)) {q k:ℕ} (hq:q≤k) :
    ‖s.Right t z k q‖ ≤ exp (reach*(k-q:ℝ)+t*(s.rhs (k/t)+ε)):=by
  unfold Right
  refine (right_bound (mul_pos ht s.hu) s.hg s.r (s.scale_small hz) hq).trans ?_
  rw [exp_le_exp,rhs,div_div]
  (have h:=mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Nat.cast_le.mpr hq:(q:ℝ)≤k));unfold G;rw [mul_add t,mul_add t,mul_sub t,mul_left_comm t (-s.r),mul_div_cancel₀ _ ht.ne'];linarith [mul_pos ht hε])
lemma exp_gap:(exp (-s.r)*exp s.w)^2=s.b.mu/s.u:=by
  have hp:=div_pos s.b.mu_pos s.hu
  rw [← exp_add,pow_two, ← exp_add,show -s.r+s.w+(-s.r+s.w) =
    log (s.b.mu/s.u) by unfold r;ring,exp_log hp]
lemma rms_value :
    (exp (-s.r)*(exp s.w+exp (s.w-s.g)))^2 ≤ s.b.mu/s.u+3*exp (-s.g):=by
  rw [sub_eq_add_neg,exp_add, ← mul_one_add, ← mul_assoc,mul_pow,s.exp_gap]
  have h:s.b.mu/s.u≤1:=by exact (div_le_one s.hu).mpr (sub_le_self _ s.hv.le)
  have hg:exp (-s.g)≤1:=exp_le_one_iff.mpr (by linarith [s.hg])
  (have k:=Real.exp_pos (-s.g);have a:0≤(1+exp (-s.g))^2 - 1:=(by nlinarith);nlinarith [mul_le_mul_of_nonneg_right h a])
variable {L:Type} [Fintype L]
lemma sum_cost {z:L→ℂ} (hr:RMS z (exp s.w+exp (s.w-s.g))) :
    ∑ l,(‖s.scale (z l)‖^2+exp (-s.g)) ≤
      Fintype.card L*(s.b.mu/s.u+4*exp (-s.g)):=by
  simp_rw [scale_norm,mul_pow,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  nlinarith [hr.bound,s.rms_value]
lemma factor_core (ht:0<t) {z:L→ℂ} (hr:RMS z (exp s.w+exp (s.w-s.g)))
    (hz:∀ l, ‖z l‖ ≤ 2*exp (s.w+s.g)) (p q:L→ℕ) :
    ∏ l, ‖s.Core t (z l) (p l) (q l)‖ ≤ exp (t*(Fintype.card L*s.theta)):=by
  unfold Core
  refine (Finset.prod_le_prod₀ (fun _ _↦norm_nonneg _) (fun l _ ↦
    core_bound (mul_pos ht s.hu) s.hg (s.scale_small (hz l)) (p l) (q l))).trans ?_
  rw [← exp_sum, ← Finset.sum_div, ← Finset.mul_sum,exp_le_exp]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.sum_cost hr) (mul_pos ht s.hu).le) (by simp)).trans ?_
  (unfold theta;have h:=s.hu;have x:=congrArg (fun u=>t*(Fintype.card L:ℝ)*u) (mul_div_cancel₀ s.b.mu h.ne');linarith [show 0≤t*(Fintype.card L:ℝ)*s.u*exp (-s.g) by positivity])
end Scan
end OAI.NumberTheory.RankCircuits.GScan
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real NumberField Filter
variable {F:Type} [Field F] {I L:Type} [Fintype I] [Fintype L]
variable {A U:Type}
lemma cert (s:I→Scan) (σ:Arch F) (d:ℝ)
    (z:I×L→A→𝓞 F) (u:A→U) (c:I→L→U→ℂ)
    (hr:∀ i x,RMS (fun l↦σ (z (i,l) x) - c i l (u x))
      (exp (s i).w+exp ((s i).w - (s i).g)))
    (hz:∀ i l x, ‖σ (z (i,l) x) - c i l (u x)‖ ≤ 2*exp ((s i).w+(s i).g))
    (hc:∀ i l x, ‖c i l (u x)‖ ≤ exp ((s i).w+d*(s i).b.a - 3*(s i).g)) :
    ∃ C:Config.Cert (fun P↦(s P.1).b) z u σ d,
      C.bound≤Fintype.card L * ∑ i,(s i).fee:=by
  obtain ⟨reach,hre⟩:=Finite.exists_le (fun i↦3*(s i).g)
  refine ⟨{
    reach:=reach
    theta := ∑ i,Fintype.card L*(s i).theta
    g:=fun P↦(s P.1).lhs
    h:=fun P↦(s P.1).rhs
    gauge_g:=fun P↦(s P.1).gauge_lhs
    gauge_h:=fun P↦(s P.1).gauge_rhs
    factor := ?_ }, ?_⟩
  · intro M ε _ hε
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht':(0:ℝ)<t:=by exact_mod_cast ht
    let y (P:I×L) (x:A):=σ (z P x) - c P.1 P.2 (u x)
    refine ⟨fun P x↦(s P.1).Core t (y P x),
      fun P b↦(s P.1).Left t (c P.1 P.2 b),
      fun P x↦(s P.1).Right t (y P x),
      fun P x j k↦(s P.1).factor_scan _ _ _ _,
      ?_,fun P x _ _ hp _↦(s P.1).factor_left ht' hε (hc _ _ x) hp,
      fun P x _ _ hq _↦(s P.1).factor_right ht' hε (hre _) (hz _ _ x) hq⟩
    intro x p q _ _
    rw [norm_prod,Fintype.prod_prod_type]
    refine (Finset.prod_le_prod₀ (fun _ _↦Finset.prod_nonneg (fun _ _↦norm_nonneg _))
      (fun i _↦(s i).factor_core ht' (hr i x) (fun l↦hz i l x)
        (fun l↦p (i,l)) (fun l↦q (i,l)))).trans ?_
    rw [← exp_sum, ← Finset.mul_sum,exp_le_exp]
    (rify at *; nlinarith )
  · simp only [Config.Cert.bound,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (s i).bound (Nat.cast_nonneg _)
open DeskTheory DeskTheory.Coupon
variable [NumberField F] {K:Type} [Field K] [NumberField K]
lemma wt_base (ι:K →+* F) (f:Arch K→ℝ) :
    wt F * ∑ σ:Arch F,f (σ.comp ι)=wt K * ∑ σ,f σ:=by
  classical
  let:=ι.toAlgebra
  rw [← Fintype.sum_fiberwise (fun σ:Arch F↦σ.comp ι),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let:=σ.toAlgebra
  let e:{ τ:Arch F // τ.comp ι=σ } ≃ (F →ₐ[K] ℂ) :=
    { toFun:=fun τ↦⟨τ.val,RingHom.ext_iff.mp τ.property⟩
      invFun:=fun τ↦⟨τ.toRingHom,RingHom.ext (fun x↦τ.commutes x)⟩
      left_inv:=fun _↦rfl
      right_inv:=fun _↦rfl }
  rw [Finset.sum_congr rfl (g:=fun _↦f σ) (fun τ _↦congrArg f τ.property),
    Finset.sum_const,Finset.card_univ,Fintype.card_congr e,AlgHom.card,nsmul_eq_mul,
    wt,wt, ← Module.finrank_mul_finrank ℚ K F,Nat.cast_mul]
  have:0<(Module.finrank K F:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
  field_simp
variable (ι:K →+* F)
variable {s:I→Finset (L→𝓞 K)} {M:Type}
def port (z:I→L→M→𝓞 K) (p:I×L) (x:Symbols s M) :=
  RingOfIntegers.mapRingHom ι (reading z p.1 p.2 x)
variable {ι} {b:I→Band} {w:I→ℝ} {g:I→Arch K→ℝ} {z:I→L→M→𝓞 K}
omit [NumberField F] in
lemma cert_port (hs:∀ i,HR.Alphabet (w i) (g i) (s i))
    (hg:∀ i σ,10≤g i σ) (hsym:∀ i σ,g i (star σ)=g i σ)
    (τ:Arch F) (d:ℝ) (q:M→U)
    (hf:∀ i l,Forecast (b i) (w i) (g i (τ.comp ι)) (fun m↦τ.comp ι (z i l m)) d q) :
    ∃ C:Config.Cert (fun p↦b p.1) (port (s:=s) ι z) (fun a↦q a.1) τ d,
      C.bound≤Fintype.card L *
        ∑ i,((b i).feeG (w i)+100/(b i).a*exp (-g i (τ.comp ι))):=by
  let σ:=τ.comp ι
  unfold Forecast at hf
  choose c hc using hf
  have h (i l) (x:Symbols s M) :
      ‖τ (port ι z (i,l) x) - c i l (q x.1) - σ ((x.2 i).val l)‖ ≤ exp (w i - g i σ):=by
    change ‖σ (↑(z i l x.1) + ↑((x.2 i).val l)) - _ - _‖ ≤ _
    rw [map_add,sub_right_comm,add_sub_cancel_right]
    exact (hc i l x.1).1
  refine cert (fun i↦⟨b i,w i,g i σ,hg i σ⟩) τ d _ _ c
    (fun i x↦((hs i).rms_norm (x.2 i).property σ).close (exp_pos _).le (fun l↦h i l x))
    ?_ (fun i l x↦(hc i l x.1).2)
  intro i l x
  change _≤2*exp (w i+g i σ)
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add ((h i l x).trans (exp_le_exp.mpr (by linarith [hg i σ])))
      ((hs i).bound_norm (x.2 i).property σ (hsym i σ) l))
omit [NumberField K] [Fintype L] in
lemma e_symbols [Nonempty M] [Finite M] (hs:∀ i,(s i).Nonempty) :
    log (Nat.card (Symbols s M))=log (Nat.card M) + ∑ i,log (s i).card:=by
  unfold Symbols
  rw [Nat.card_prod,Nat.card_pi]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.cast_mul,Nat.cast_prod]
  have hp (i):0<((s i).card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr (hs i))
  rw [log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Finset.prod_pos (fun i _↦hp i)).ne',log_prod (fun i _↦(hp i).ne')]
lemma range_fst {A B:Type} [Nonempty B] (f:A→U) :
    Config.rangeLog (fun x:A×B↦f x.1)=Config.rangeLog f:=by
  rw [Config.rangeLog,Config.rangeLog]
  have:Set.range (fun x:A×B↦f x.1)=Set.range f:=by ext;simp
  rw [this]
variable [Nonempty M] [Finite M] {S:Scene} {P:Setup F S}
lemma ok {x:Desk P (Symbols s M)} (hx:Marker x (fun p↦b p.1) (port ι z))
    (hs:∀ i,HR.Alphabet (w i) (g i) (s i))
    (hg:∀ i σ,10≤g i σ) (hsym:∀ i σ,g i (star σ)=g i σ) :
    DeskOK ι b w g z x:=by
  refine ⟨fun i l↦hx.tag (i,l), ?_, ?_⟩
  · rw [hx.e,e_symbols (fun i↦(hs i).nonempty),Fintype.sum_prod_type]
    simp [Finset.sum_sub_distrib,add_sub_assoc]
  intro d hd U q hf
  choose C hC using (fun τ↦cert_port hs hg hsym τ d (q (τ.comp ι))
    (fun i l↦hf i l (τ.comp ι)))
  refine (hx.liquid (fun τ a↦q (τ.comp ι) a.1) (fun _↦d) (fun _↦hd) C).trans ?_
  have ne (i):Nonempty ↥(s i):=(hs i).nonempty.to_subtype
  simp_rw [range_fst]
  let cost (σ:Arch K) := ∑ i,((b i).feeG (w i)+100/(b i).a*exp (-g i σ))
  refine le_trans (b:=wt K * ∑ σ,(d*Config.rangeLog (q σ)+Fintype.card L*cost σ))
    ?_ (le_of_eq ?_)
  · rw [← wt_base ι]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ ?_)
      (by unfold wt;positivity)
    exact add_le_add le_rfl (hC τ)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,mul_add,
      ← mul_assoc,mul_left_comm (wt K)]
    unfold cost
    congr 2
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Embeddings.card,nsmul_eq_mul, ← Finset.mul_sum]
    have h:0<(Module.finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
    (unfold wt;field_simp)
end OAI.NumberTheory.RankCircuits.GScan
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real NumberField DeskTheory DeskTheory.Coupon
variable {K F:Type} [Field K] [Field F]
lemma spread {I L M:Type} (ι:K →+* F) (v:FinPlace F)
    (ρ:𝓞 K →+* ZMod v.1.val)
    (hr:∀ x:𝓞 K, ‖v.2 (ι x) - (ρ x).val‖ < 1)
    (s:I→Finset (L→𝓞 K))
    (hs:∀ i,HR.Balanced (fun x:s i↦HR.reads ρ x.val))
    (z:I→L→M→𝓞 K) :
    Spread v (port (s:=s) ι z):=by
  refine ⟨fun x p↦ρ (reading z p.1 p.2 x),fun p x↦hr (reading z p.1 p.2 x),
    HR.Balanced.card ?_⟩
  intro b
  choose e he using fun i↦hs i (fun l↦b (i,l))
  refine ⟨Equiv.prodCongr (Equiv.refl M) (Equiv.piCongrRight e), ?_⟩
  intro x
  funext ⟨i,l⟩
  change ρ (z i l x.1+(e i (x.2 i)).val l)=ρ (z i l x.1+(x.2 i).val l)+b (i,l)
  rw [map_add,map_add,add_assoc]
  exact congrArg (ρ (z i l x.1) + ·) (congrFun (he i (x.2 i)) l)
variable [NumberField F] {S:Scene}
lemma gaussian_of_place (P:Setup F S) [Sensors P]
    (v:FinPlace F) (r:𝓞 F →+* ZMod v.1.val)
    (hr:∀ x:𝓞 F, ‖v.2 x - (r x).val‖ < 1) :
    Gaussian P:=by
  constructor
  intro K _ _ ι
  let ρ:=r.comp (RingOfIntegers.mapRingHom ι)
  refine ⟨2*(HR.rad K+v.1.val),by linarith [HR.rad_pos K], ?_⟩
  intro I L _ _ b w g hb hg hsym hd hw
  choose s ha hs using fun i↦HR.exists_alphabet ρ (w i) (g i) (hg i) (hd i) (fun σ↦by
    linarith [hw i σ,add_one_le_exp (w i - g i σ)])
  refine ⟨s,ha, ?_⟩
  intro M _ _ z
  have ne (i):Nonempty ↥(s i):=(ha i).nonempty.to_subtype
  have hp:=v.1.property.two_le
  have spread':=spread ι v ρ (fun x↦hr (RingOfIntegers.mapRingHom ι x)) s hs z
  obtain ⟨x,hx⟩:=Sensors.marker (P:=P) v (fun p↦b p.1) _
    (fun p↦by (rify at *; nlinarith [hb p.1,(b p.1).pos])) spread'
  exact ⟨x,ok hx ha hg hsym⟩
end OAI.NumberTheory.RankCircuits.GScan
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
section Lattice
set_option maxRecDepth 8192 in
def Submod {L:Type*} [Lattice L] (f:L→ℝ):Prop :=
  ∀ x y,f (x⊓y)+f (x⊔y)≤f x+f y
set_option maxRecDepth 8192 in
def Supermod {L:Type*} [Lattice L] (f:L→ℝ):Prop :=
  ∀ x y,f x+f y≤f (x⊓y)+f (x⊔y)
set_option maxRecDepth 8192 in
abbrev Seg (L:Type*) [LE L]:=NonemptyInterval L
namespace Seg
variable {L:Type*} [Lattice L] (I:Seg L) {x y:L}
set_option maxRecDepth 8192 in
def mk (h:x≤y):Seg L:=⟨(x,y),h⟩
set_option maxRecDepth 8192 in
lemma fst_mem:I.fst∈I:=⟨le_rfl,I.fst_le_snd⟩
set_option maxRecDepth 8192 in
lemma snd_mem:I.snd∈I:=⟨I.fst_le_snd,le_rfl⟩
set_option maxRecDepth 8192 in
lemma mem_mono {J:Seg L} (h:J≤I) (hx:x∈J):x∈I :=
  ⟨h.1.trans hx.1,hx.2.trans h.2⟩
set_option maxRecDepth 8192 in
lemma inf_mem (hx:x∈I) (hy:y∈I):x⊓y∈I :=
  ⟨le_inf hx.1 hy.1,inf_le_of_left_le hx.2⟩
set_option maxRecDepth 8192 in
lemma sup_mem (hx:x∈I) (hy:y∈I):x⊔y∈I :=
  ⟨le_sup_of_le_left hx.1,sup_le hx.2 hy.2⟩
set_option maxRecDepth 8192 in
def left (h:x∈I):Seg L:=mk h.1
set_option maxRecDepth 8192 in
def right (h:x∈I):Seg L:=mk h.2
set_option maxRecDepth 8192 in
@[simp] lemma left_fst (h:x∈I):(I.left h).fst=I.fst:=rfl
@[simp] lemma left_snd (h:x∈I):(I.left h).snd=x:=rfl
@[simp] lemma right_fst (h:x∈I):(I.right h).fst=x:=rfl
@[simp] lemma right_snd (h:x∈I):(I.right h).snd=I.snd:=rfl
lemma left_le (h:x∈I):I.left h≤I:=⟨le_rfl,h.2⟩
set_option maxRecDepth 8192 in
lemma right_le (h:x∈I):I.right h≤I:=⟨h.1,le_rfl⟩
set_option maxRecDepth 8192 in
def res (x:L):L:=I.fst⊔(x⊓I.snd)
set_option maxRecDepth 8192 in
lemma res_mem (x:L):I.res x∈I:=⟨le_sup_left,sup_le I.fst_le_snd inf_le_right⟩
set_option maxRecDepth 8192 in
lemma res_mono:Monotone I.res:=fun _ _ h=>sup_le_sup_left (inf_le_inf_right _ h) _
section
variable [BoundedOrder L]
set_option maxRecDepth 8192 in
lemma top_fst:(⊤ : Seg L).fst = ⊥ := rfl
set_option maxRecDepth 8192 in
lemma top_snd:(⊤ : Seg L).snd = ⊤ := rfl
set_option maxRecDepth 8192 in
lemma mem_top (x:L):x∈(⊤ : Seg L):=⟨bot_le,le_top⟩
set_option maxRecDepth 8192 in
@[simp] lemma res_bot:I.res ⊥ = I.fst:=by simp [res]
set_option maxRecDepth 8192 in
@[simp] lemma res_top:I.res ⊤ = I.snd:=by simp [res,I.fst_le_snd]
end
set_option maxRecDepth 8192 in
def d (f:L→ℝ):ℝ:=f I.snd - f I.fst
set_option maxRecDepth 8192 in
lemma d_nonneg {f:L→ℝ} (h:Monotone f):0≤I.d f :=
  sub_nonneg.mpr (h I.fst_le_snd)
set_option maxRecDepth 8192 in
lemma d_split (h:x∈I) (f:L→ℝ) :
    (I.left h).d f+(I.right h).d f=I.d f:=by change f x - f I.fst+(f I.snd - f x)=f I.snd - f I.fst;ring
end Seg
set_option maxRecDepth 8192 in
structure Budget {L:Type*} [Lattice L] (cost:Seg L→ℝ):Prop where
  nn (I):0≤cost I
  split (I:Seg L) {x:L} (h:x∈I):cost (I.left h)+cost (I.right h)≤cost I
set_option maxRecDepth 8192 in
lemma Budget.mono {L:Type*} [Lattice L] {cost:Seg L→ℝ}
    (b:Budget cost):Monotone cost:=by
  intro I J h
  have h₁:=J.mem_mono h I.snd_mem
  have h₂:I.fst∈J.left h₁:=⟨h.1,I.fst_le_snd⟩
  have left:=le_of_add_le_of_nonneg_left (b.split J h₁) (b.nn _)
  exact (le_of_add_le_of_nonneg_right (b.split _ h₂) (b.nn _)).trans left
end Lattice
open scoped BigOperators
set_option maxRecDepth 8192 in
def N (ι:Type*) [Fintype ι]:ℝ:=Fintype.card ι
set_option maxRecDepth 8192 in
lemma N_pos (ι:Type*) [Fintype ι] [Nonempty ι]:0<N ι:=by
  exact Nat.cast_pos.mpr Fintype.card_pos
section
variable {ι:Type*} [Fintype ι] {f g:ι→ℝ} {a:ℝ}
set_option maxRecDepth 8192 in
lemma avg_le (h:∀ i,f i≤g i):(𝔼 i,f i)≤𝔼 i,g i :=
  Finset.expect_le_expect fun i _=>h i
set_option maxRecDepth 8192 in
lemma avg_nn (h:∀ i,0≤f i):0≤𝔼 i,f i :=
  Finset.expect_nonneg fun i _=>h i
set_option maxRecDepth 8192 in
lemma avg_congr (h:∀ i,f i=g i):(𝔼 i,f i)=𝔼 i,g i:=by rw [funext h]
set_option maxRecDepth 8192 in
lemma N_mul_avg (f:ι→ℝ):N ι*(𝔼 i,f i) = ∑ i,f i:=by
  simp [N]
set_option maxRecDepth 8192 in
lemma single_le_avg (h:∀ i,0≤f i) (i:ι):f i≤N ι*(𝔼 i,f i):=by
  rw [N_mul_avg]
  exact Finset.single_le_sum (fun i _=>h i) (Finset.mem_univ i)
variable [Nonempty ι]
set_option maxRecDepth 8192 in
lemma avg_le_const (h:∀ i,f i≤a):(𝔼 i,f i)≤a :=
  Finset.expect_le Finset.univ_nonempty (fun i _=>h i)
set_option maxRecDepth 8192 in
lemma le_avg (h:∀ i,a≤f i):a≤𝔼 i,f i :=
  Finset.le_expect Finset.univ_nonempty (fun i _=>h i)
end
section
variable (p:Param)
set_option maxRecDepth 8192 in
def θ:ℝ:=1/p.P^80
set_option maxRecDepth 8192 in
def ρ:ℝ:=1 - θ p
set_option maxRecDepth 8192 in
def K:ℝ:=1/ρ p+1/θ p
set_option maxRecDepth 8192 in
def M:ℝ:=p.P^2
set_option maxRecDepth 8192 in
def scaleAt (n:ℕ):ℝ:=1/p.P^n
def δ:ℝ:=scaleAt p 1000
set_option maxRecDepth 8192 in
lemma ρ_add_θ:ρ p+θ p=1:=sub_add_cancel _ _
set_option maxRecDepth 8192 in
lemma θ_pos:0<θ p:=one_div_pos.mpr (pow_pos p.P_pos _)
set_option maxRecDepth 8192 in
lemma ρ_half:1/2<ρ p:=by
  unfold ρ;rw [lt_sub_comm];(unfold θ;rw [div_lt_iff₀ (pow_pos p.P_pos 80)];linarith only [le_self_pow₀ p.P0 (by decide:80≠(0:ℕ)),p.ubP])
set_option maxRecDepth 8192 in
lemma ρ_lt_one:ρ p<1:=sub_lt_self _ (θ_pos p)
set_option maxRecDepth 8192 in
lemma ρ_pos:0<ρ p:=lt_trans (by norm_num) (ρ_half p)
set_option maxRecDepth 8192 in
lemma K_eq:K p=1/(ρ p*θ p):=by
  unfold K
  have:=θ_pos p
  have:=ρ_pos p
  field_simp
  linear_combination ρ_add_θ p
set_option maxRecDepth 8192 in
lemma K_pos:0<K p:=K_eq p ▸ one_div_pos.mpr (mul_pos (ρ_pos p) (θ_pos p))
set_option maxRecDepth 8192 in
lemma K_ρ:K p*ρ p=1/θ p:=by
  rw [K_eq]
  field_simp [(ρ_pos p).ne']
set_option maxRecDepth 8192 in
lemma K_θ:K p*θ p=1/ρ p:=by
  rw [K_eq]
  field_simp [(θ_pos p).ne']
set_option maxRecDepth 8192 in
lemma M_pos:0<M p:=pow_pos p.P_pos _
set_option maxRecDepth 8192 in
lemma δ_helper (n:ℕ):(0:ℝ)<scaleAt p n:=one_div_pos.mpr (pow_pos p.P_pos n)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
lemma δ_pos:0<δ p:=δ_helper p 1000
end
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Real MeasureTheory Set
variable (p:Param)
set_option maxRecDepth 8192 in
def tent (x y z:ℝ):=min (exp ((z-x)/ρ p)) (exp ((y-z)/θ p))
set_option maxRecDepth 8192 in
lemma tent_nn (x y z:ℝ):0≤tent p x y z :=
  le_min (exp_pos _).le (exp_pos _).le
set_option maxRecDepth 8192 in
lemma exponents_sub (x y z:ℝ) :
    (y-z)/θ p - (z-x)/ρ p=K p*(ρ p*y+θ p*x - z):=by
  have h:K p=1/ρ p+1/θ p:=rfl
  linear_combination -y*(K_ρ p) - x*(K_θ p)+z*h
set_option maxRecDepth 8192 in
lemma tent_left {x y z:ℝ} (h:z≤ρ p*y+θ p*x) :
    tent p x y z=exp ((z-x)/ρ p):=by
  apply min_eq_left (exp_le_exp.mpr (sub_nonneg.mp ?_))
  rw [exponents_sub]
  exact mul_nonneg (K_pos p).le (sub_nonneg.mpr h)
set_option maxRecDepth 8192 in
lemma tent_right {x y z:ℝ} (h:ρ p*y+θ p*x≤z) :
    tent p x y z=exp ((y-z)/θ p):=by
  apply min_eq_right (exp_le_exp.mpr (sub_nonpos.mp ?_))
  rw [exponents_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (K_pos p).le (sub_nonpos.mpr h)
set_option maxRecDepth 8192 in
lemma integral_tent_zero : ∫ z,tent p 0 0 z=1:=by
  have hl:EqOn (tent p 0 0) (fun z=>exp ((ρ p)⁻¹*z)) (Iic 0):=by
    intro z hz
    rw [tent_left p (by simpa using hz)];ring_nf
  have hr:EqOn (tent p 0 0) (fun z=>exp (-(θ p)⁻¹*z)) (Ioi 0):=by
    intro z hz
    rw [tent_right p (by simpa using (mem_Ioi.mp hz).le)];ring_nf
  have hρ:=inv_pos.mpr (ρ_pos p)
  have hθ:=neg_neg_of_pos (inv_pos.mpr (θ_pos p))
  rw [← setIntegral_univ, ← Iic_union_Ioi (a:=(0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Iic hl,setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_Iic hρ,integral_exp_mul_Ioi hθ]
  · simpa using ρ_add_θ p
  · exact (integrableOn_exp_mul_Iic hρ _).congr_fun hl.symm measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi hθ _).congr_fun hr.symm measurableSet_Ioi
set_option maxRecDepth 8192 in
lemma tent_shift (x y z:ℝ) :
    tent p x y (z+(ρ p*y+θ p*x))=exp (y-x)*tent p 0 0 z:=by
  rw [tent,tent,mul_min_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add]
  have:=ρ_pos p
  have:=θ_pos p
  congr 2
  · field_simp
    linear_combination x*(ρ_add_θ p)
  · field_simp
    linear_combination -y*(ρ_add_θ p)
set_option maxRecDepth 8192 in
lemma integral_tent (x y:ℝ) : ∫ z,tent p x y z=exp (y-x):=by
  rw [← integral_add_right_eq_self _ (ρ p*y+θ p*x)]
  simp_rw [tent_shift]
  rw [integral_const_mul,integral_tent_zero,mul_one]
set_option maxRecDepth 8192 in
lemma integrable_tent (x y:ℝ):Integrable (tent p x y):=by
  by_contra h
  exact (exp_pos _).ne' ((integral_tent p x y).symm.trans (integral_undef h))
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Real MeasureTheory
set_option maxRecDepth 8192 in
structure Game (p:Param) (L:Type*) [Lattice L] where
  a:L→ℝ
  b:L→ℝ
  mono_a:Monotone a
  mono_b:Monotone b
  sub_a:Submod a
  sup_b:Supermod b
namespace Game
variable {p:Param} {L:Type*} [Lattice L] (g:Game p L) (I:Seg L)
set_option maxRecDepth 8192 in
def obj (z:ℝ) (x:L):=exp (K p*z)*g.a x - g.b x
set_option maxRecDepth 8192 in
def cost (z:ℝ) (x:L) :=
  exp (z/ρ p)*(g.a x - g.a I.fst)+exp (-z/θ p)*(g.b I.snd - g.b x)
set_option maxRecDepth 8192 in
def risk (z:ℝ):=sInf (g.cost I z '' (I:Set L))
set_option maxRecDepth 8192 in
def value := ∫ z,g.risk I z
set_option maxRecDepth 8192 in
lemma obj_sub (z:ℝ):Submod (g.obj z):=by
  intro x y
  unfold obj
  linear_combination exp (K p*z)*g.sub_a x y+g.sup_b x y
set_option maxRecDepth 8192 in
lemma d_obj (z:ℝ):I.d (g.obj z)=exp (K p*z)*I.d g.a - I.d g.b:=by
  unfold Seg.d obj;ring
set_option maxRecDepth 8192 in
lemma mono_d_obj:Monotone (fun z=>I.d (g.obj z)):=by
  intro z w h
  simp only [d_obj]
  have:=I.d_nonneg g.mono_a
  have:=K_pos p
  gcongr
set_option maxRecDepth 8192 in
lemma cost_nn (z:ℝ) {x:L} (h:x∈I):0≤g.cost I z x:=add_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_a h.1)))
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_b h.2)))
set_option maxRecDepth 8192 in
lemma cost_eq (z:ℝ) {x:L} (h:x∈I) :
    g.cost I z x=exp (z/ρ p)*(I.left h).d g.a+exp (-z/θ p)*(I.right h).d g.b:=rfl
set_option maxRecDepth 8192 in
lemma cost_fst (z:ℝ):g.cost I z I.fst=exp (-z/θ p)*I.d g.b:=by
  simp [cost,Seg.d]
set_option maxRecDepth 8192 in
lemma cost_snd (z:ℝ):g.cost I z I.snd=exp (z/ρ p)*I.d g.a:=by
  simp [cost,Seg.d]
set_option maxRecDepth 8192 in
lemma cost_obj (z:ℝ) (x:L) :
    g.cost I z x=exp (-z/θ p)*(g.obj z x - g.obj z I.fst+I.d g.b):=by
  unfold cost obj Seg.d
  rw [show z/ρ p = -z/θ p+K p*z by unfold K;ring,exp_add]
  ring
set_option maxRecDepth 8192 in
lemma cost_cmp {z:ℝ} {x y:L} :
    g.cost I z x≤g.cost I z y↔g.obj z x≤g.obj z y:=by
  simp [cost_obj,exp_pos]
set_option maxRecDepth 8192 in
lemma risk_le_cost (z:ℝ) {x:L} (h:x∈I):g.risk I z≤g.cost I z x:=by
  unfold risk
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ h)
  rintro _ ⟨_,hy,rfl⟩
  exact g.cost_nn I z hy
set_option maxRecDepth 8192 in
lemma le_risk {z t:ℝ} (h:∀ x∈I,t≤g.cost I z x):t≤g.risk I z :=
  le_csInf (I.coe_nonempty.image _) (by rintro _ ⟨x,hx,rfl⟩;exact h x hx)
set_option maxRecDepth 8192 in
lemma risk_nn (z:ℝ):0≤g.risk I z:=g.le_risk I fun _=>g.cost_nn I z
set_option maxRecDepth 8192 in
lemma value_nn:0≤g.value I:=integral_nonneg (g.risk_nn I)
set_option maxRecDepth 8192 in
structure Opt (z:ℝ) (x:L):Prop where
  mem:x∈I
  le {y}:y∈I → g.obj z x≤g.obj z y
set_option maxRecDepth 8192 in
lemma Opt.risk {g:Game p L} {I:Seg L} {z:ℝ} {x:L} (h:g.Opt I z x) :
    g.risk I z=g.cost I z x :=
  le_antisymm (g.risk_le_cost I z h.mem)
    (g.le_risk I fun _ hy=>(g.cost_cmp I).mpr (h.le hy))
set_option maxRecDepth 8192 in
lemma risk_meas:Measurable (g.risk I):=by
  have hm:Monotone (fun z=>g.risk I z/exp (-z/θ p)):=by
    intro z w h
    apply (le_div_iff₀ (exp_pos _)).mpr
    refine g.le_risk I fun x hx => ?_
    apply (le_div_iff₀ (exp_pos _)).mp
    refine (div_le_div_of_nonneg_right (g.risk_le_cost I z hx) (exp_pos _).le).trans ?_
    rw [cost_obj,cost_obj,mul_div_cancel_left₀ _ (exp_pos _).ne',
      mul_div_cancel_left₀ _ (exp_pos _).ne']
    exact add_le_add_left (g.mono_d_obj (I.left hx) h) _
  have he:Measurable (fun z=>exp (-z/θ p)):=by fun_prop
  have h:Measurable (fun z=>g.risk I z/exp (-z/θ p)*exp (-z/θ p)) :=
    hm.measurable.mul he
  simpa only [div_mul_cancel₀ _ (exp_pos _).ne'] using h
set_option maxRecDepth 8192 in
lemma risk_le {r:ℝ} (ha:I.d g.a≤r) (hb:I.d g.b≤r) (z:ℝ) :
    g.risk I z≤tent p 0 0 z*r:=by
  have hr:=(I.d_nonneg g.mono_a).trans ha
  simp only [tent,sub_zero,zero_sub,min_mul_of_nonneg _ _ hr,le_min_iff]
  constructor
  · refine (g.risk_le_cost I z I.snd_mem).trans ?_
    rw [cost_snd];gcongr
  · refine (g.risk_le_cost I z I.fst_mem).trans ?_
    rw [cost_fst];gcongr
set_option maxRecDepth 8192 in
lemma risk_int:Integrable (g.risk I):=by
  refine ((integrable_tent p 0 0).mul_const (max (I.d g.a) (I.d g.b))).mono'
    (g.risk_meas I).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (g.risk_nn I z)]
  exact g.risk_le I (le_max_left ..) (le_max_right ..) z
set_option maxRecDepth 8192 in
lemma value_le {r:ℝ} (ha:I.d g.a≤r) (hb:I.d g.b≤r) :
    g.value I≤r:=by
  refine (integral_mono (g.risk_int I) ((integrable_tent p 0 0).mul_const r)
    (g.risk_le I ha hb)).trans ?_
  rw [integral_mul_const,integral_tent_zero,one_mul]
set_option maxRecDepth 8192 in
lemma value_mono (g':Game p L) (ha:∀ J:Seg L,J.d g.a≤J.d g'.a)
    (hb:∀ J:Seg L,J.d g.b≤J.d g'.b):g.value I≤g'.value I:=by
  refine integral_mono (g.risk_int I) (g'.risk_int I) fun z =>
    g'.le_risk I fun x hx=>(g.risk_le_cost I z hx).trans ?_
  rw [g.cost_eq I z hx,g'.cost_eq I z hx]
  gcongr
  · exact ha _
  · exact hb _
set_option maxRecDepth 8192 in
lemma opt_fst {z:ℝ} :
    g.Opt I z I.fst ↔ ∀ x (h:x∈I),0≤(I.left h).d (g.obj z):=by
  exact ⟨fun H _ h=>sub_nonneg.mpr (H.le h),
    fun H=>⟨I.fst_mem,fun h=>sub_nonneg.mp (H _ h)⟩⟩
set_option maxRecDepth 8192 in
lemma opt_snd {z:ℝ} :
    g.Opt I z I.snd ↔ ∀ x (h:x∈I),(I.right h).d (g.obj z)≤0:=by
  exact ⟨fun H _ h=>sub_nonpos.mpr (H.le h),
    fun H=>⟨I.snd_mem,fun h=>sub_nonpos.mp (H _ h)⟩⟩
variable {g I} {w z:ℝ} {x y:L}
set_option maxRecDepth 8192 in
lemma Opt.higher (h:g.Opt I z I.fst) (hz:z≤w):g.Opt I w I.fst:=by
  rw [opt_fst] at *
  exact fun x hx=>(h x hx).trans (g.mono_d_obj _ hz)
set_option maxRecDepth 8192 in
lemma Opt.lower (h:g.Opt I z I.snd) (hz:w≤z):g.Opt I w I.snd:=by
  rw [opt_snd] at *
  exact fun x hx=>(g.mono_d_obj _ hz).trans (h x hx)
set_option maxRecDepth 8192 in
lemma Opt.restrict (h:g.Opt I z x) {J} (hJ:J≤I) (hx:x∈J) :
    g.Opt J z x :=
  ⟨hx,fun hy=>h.le (I.mem_mono hJ hy)⟩
set_option maxRecDepth 8192 in
lemma Opt.left (h:g.Opt I z x):g.Opt (I.left h.mem) z (I.left h.mem).snd :=
  h.restrict (I.left_le _) (I.left _).snd_mem
set_option maxRecDepth 8192 in
lemma Opt.right (h:g.Opt I z x):g.Opt (I.right h.mem) z (I.right h.mem).fst :=
  h.restrict (I.right_le _) (I.right _).fst_mem
set_option maxRecDepth 8192 in
lemma Opt.antitone (hx:g.Opt I z x) (hy:g.Opt I w y) (ha:StrictMono g.a)
    (hz:z<w):y≤x:=by
  by_contra h
  have hm:=ha (lt_of_le_of_ne inf_le_right (mt inf_eq_right.mp h))
  have he:exp (K p*z)<exp (K p*w):=by have:=K_pos p;gcongr
  have hs:=g.obj_sub z x y
  have h₁:=hx.le (I.sup_mem hx.mem hy.mem)
  have h₂:=hy.le (I.inf_mem hx.mem hy.mem)
  unfold obj at hs h₁ h₂
  linarith only [hs,h₁,h₂,mul_pos (sub_pos.mpr he) (sub_pos.mpr hm)]
variable (g I)
set_option maxRecDepth 8192 in
lemma risk_superadd (hx:x∈I) (z:ℝ) :
    g.risk (I.left hx) z+g.risk (I.right hx) z≤g.risk I z:=by
  refine g.le_risk I fun y hy => ?_
  have hi:x⊓y∈I.left hx:=⟨(I.inf_mem hx hy).1,inf_le_left⟩
  have hs:x⊔y∈I.right hx:=⟨le_sup_left,(I.sup_mem hx hy).2⟩
  refine (add_le_add (g.risk_le_cost _ z hi) (g.risk_le_cost _ z hs)).trans ?_
  simp only [cost_obj,Seg.d,Seg.left_fst,Seg.left_snd,Seg.right_fst,Seg.right_snd]
  linear_combination exp (-z/θ p)*g.obj_sub z x y
set_option maxRecDepth 8192 in
lemma budget:Budget g.value:=by
  refine ⟨g.value_nn,fun I x hx => ?_⟩
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  exact integral_mono ((g.risk_int _).add (g.risk_int _)) (g.risk_int _) (g.risk_superadd I hx)
variable {g I}
set_option maxRecDepth 8192 in
lemma Opt.risk_split (h:g.Opt I z x) (w:ℝ) :
    g.risk (I.left h.mem) w+g.risk (I.right h.mem) w=g.risk I w:=by
  apply le_antisymm (g.risk_superadd I h.mem w)
  rcases le_total z w with hw | hw
  · rw [(h.right.higher hw).risk, ← sub_le_iff_le_add]
    refine g.le_risk _ fun y hy => ?_
    rw [sub_le_iff_le_add]
    refine (g.risk_le_cost I w (I.mem_mono (I.left_le _) hy)).trans ?_
    simp only [cost,Seg.left_fst,Seg.left_snd,Seg.right_fst,Seg.right_snd]
    exact le_of_eq (by ring)
  · rw [(h.left.lower hw).risk, ← sub_le_iff_le_add']
    refine g.le_risk _ fun y hy => ?_
    rw [sub_le_iff_le_add']
    refine (g.risk_le_cost I w (I.mem_mono (I.right_le _) hy)).trans ?_
    simp only [cost,Seg.left_fst,Seg.left_snd,Seg.right_fst,Seg.right_snd]
    exact le_of_eq (by ring)
set_option maxRecDepth 8192 in
lemma Opt.value_split (h:g.Opt I z x) :
    g.value (I.left h.mem)+g.value (I.right h.mem)=g.value I:=by
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  simp_rw [h.risk_split]
end Game
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Game
open Real MeasureTheory
variable {p:Param} {L:Type*} [Lattice L]
variable {g g':Game p L} {I:Seg L} {s t z:ℝ}
set_option maxRecDepth 8192 in
structure Band (g:Game p L) (I:Seg L) (s t:ℝ):Prop where
  low:g.Opt I s I.snd
  high:g.Opt I t I.fst
set_option maxRecDepth 8192 in
lemma Band.widen (b:g.Band I s t) {s' t':ℝ} (hs:s' ≤ s) (ht:t≤t') :
    g.Band I s' t':=⟨b.low.lower hs,b.high.higher ht⟩
set_option maxRecDepth 8192 in
lemma Band.left (b:g.Band I s t) {x} (h:g.Opt I z x) :
    g.Band (I.left h.mem) z t :=
  ⟨h.left,b.high.restrict (I.left_le h.mem) (I.left h.mem).fst_mem⟩
set_option maxRecDepth 8192 in
lemma Band.right (b:g.Band I s t) {x} (h:g.Opt I z x) :
    g.Band (I.right h.mem) s z :=
  ⟨b.low.restrict (I.right_le h.mem) (I.right h.mem).snd_mem,h.right⟩
set_option maxRecDepth 8192 in
lemma Band.lower (b:g.Band I s t):exp (K p*s)*I.d g.a≤I.d g.b:=by
  rw [← sub_nonpos, ← d_obj]
  exact sub_nonpos.mpr (b.low.le I.fst_mem)
set_option maxRecDepth 8192 in
lemma Band.upper (b:g.Band I s t):I.d g.b≤exp (K p*t)*I.d g.a:=by
  rw [← sub_nonneg, ← d_obj]
  exact sub_nonneg.mpr (b.high.le I.snd_mem)
set_option maxRecDepth 8192 in
lemma Band.upper_zero (b:g.Band I s 0):I.d g.b≤I.d g.a:=by simpa using b.upper
set_option maxRecDepth 8192 in
structure Near (g g':Game p L) (e:ℝ):Prop where
  a_lo (J:Seg L):exp (-e/ρ p)*J.d g.a≤J.d g'.a
  a_hi (J:Seg L):J.d g'.a≤exp (e/ρ p)*J.d g.a
  b_lo (J:Seg L):exp (-e/θ p)*J.d g.b≤J.d g'.b
  b_hi (J:Seg L):J.d g'.b≤exp (e/θ p)*J.d g.b
set_option maxRecDepth 8192 in
lemma Band.perturb (b:g.Band I s t) {e} (h:Near g g' e) :
    g'.Band I (s-e) (t+e):=by
  constructor
  · refine (opt_snd _ _).mpr fun x hx => ?_
    have hn:=(opt_snd _ _).mp b.low x hx
    rw [d_obj,sub_nonpos] at hn ⊢
    refine (mul_le_mul_of_nonneg_left (h.a_hi _) (exp_pos _).le).trans (le_trans ?_ (h.b_lo _))
    rw [← mul_assoc, ← exp_add,show K p*(s-e)+e/ρ p = -e/θ p+K p*s by
        unfold K;ring,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le
  · refine (opt_fst _ _).mpr fun x hx => ?_
    have hn:=(opt_fst _ _).mp b.high x hx
    rw [d_obj,sub_nonneg] at hn ⊢
    refine (h.b_hi _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.a_lo _) (exp_pos _).le))
    rw [← mul_assoc, ← exp_add,show K p*(t+e) + -e/ρ p=e/θ p+K p*t by
        unfold K;ring,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le
set_option maxRecDepth 8192 in
lemma band_zero (h:g.a=g.b):g.Band I 0 0:=by
  constructor <;> [rw [opt_snd];rw [opt_fst]] <;> simp [d_obj,h]
set_option maxRecDepth 8192 in
structure Rebase (g g':Game p L) (r c:ℝ):Prop where
  pos:0<c
  a (J:Seg L):J.d g'.a=c*exp (r/ρ p)*J.d g.a
  b (J:Seg L):J.d g'.b=c*exp (-r/θ p)*J.d g.b
variable {r c:ℝ}
set_option maxRecDepth 8192 in
lemma Rebase.cost (h:Rebase g g' r c) {x} (hx:x∈I) (z:ℝ) :
    g'.cost I z x=c*g.cost I (z+r) x:=by
  rw [g'.cost_eq _ _ hx,g.cost_eq _ _ hx,h.a,h.b]
  rw [add_div,exp_add,neg_add,add_div,exp_add]
  ring
set_option maxRecDepth 8192 in
lemma Rebase.risk (h:Rebase g g' r c) (I) (z:ℝ) :
    g'.risk I z=c*g.risk I (z+r):=by
  apply le_antisymm
  · refine (div_le_iff₀' h.pos).mp (g.le_risk _ fun x hx=>(div_le_iff₀' h.pos).mpr ?_)
    rw [← h.cost hx]
    exact g'.risk_le_cost _ _ hx
  · refine g'.le_risk _ fun x hx => ?_
    rw [h.cost hx]
    exact mul_le_mul_of_nonneg_left (g.risk_le_cost _ _ hx) h.pos.le
set_option maxRecDepth 8192 in
lemma Rebase.value (h:Rebase g g' r c) (I):g'.value I=c*g.value I:=by
  unfold Game.value
  simp_rw [h.risk,integral_const_mul,integral_add_right_eq_self]
set_option maxRecDepth 8192 in
lemma Rebase.opt (h:Rebase g g' r c) {x} (ho:g.Opt I z x) :
    g'.Opt I (z-r) x:=by
  refine ⟨ho.mem,fun hy=>(g'.cost_cmp I).mp ?_⟩
  rw [h.cost ho.mem,h.cost hy,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left ((g.cost_cmp I).mpr (ho.le hy)) h.pos.le
set_option maxRecDepth 8192 in
lemma Band.rebase (b:g.Band I s t) (h:Rebase g g' r c) :
    g'.Band I (s-r) (t-r):=⟨h.opt b.low,h.opt b.high⟩
set_option maxRecDepth 8192 in
lemma lower_test {n v:ℝ} (hn:0<n)
    (h:∀ x (hx:x∈I),v≤(I.left hx).d g.a+(I.right hx).d g.b/n) :
    v≤g.value I/n^(θ p):=by
  rw [rpow_def_of_pos hn,le_div_iff₀ (exp_pos _),mul_comm v]
  have htent:=integrable_tent p 0 (log n*θ p)
  rw [show exp (log n*θ p)=_ from
      (by simpa using (integral_tent p 0 (log n*θ p)).symm :
        _ = ∫ z,tent p 0 (log n*θ p) z), ← integral_mul_const]
  refine integral_mono (htent.mul_const v) (g.risk_int I) fun z =>
    g.le_risk _ fun x hx => ?_
  refine (mul_le_mul_of_nonneg_left (h x hx) (tent_nn ..)).trans ?_
  rw [g.cost_eq _ _ hx,mul_add,tent,sub_zero]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..)
    ((I.left hx).d_nonneg g.mono_a)) ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (div_nonneg
    ((I.right hx).d_nonneg g.mono_b) hn.le)).trans ?_
  rw [show (log n*θ p - z)/θ p=log n + -z/θ p by
        have:=θ_pos p;field_simp;ring,
    exp_add,exp_log hn]
  exact le_of_eq (by field_simp)
set_option maxRecDepth 8192 in
lemma value_diag (h:g.a=g.b):g.value I=I.d g.a:=by
  refine le_antisymm (g.value_le I le_rfl (by rw [h])) ?_
  have hi:I.d g.a≤g.value I/(1:ℝ)^θ p:=by
    apply lower_test one_pos
    simp [h,Seg.d_split]
  simpa using hi
set_option maxRecDepth 8192 in
lemma Band.guess (b:g.Band I s 0) {n:ℝ} (hn:0<n) (f:L→ℝ)
    (hf:∀ U:Seg L,U.d f/n≤U.d g.b) (ha:g'.a=g.a)
    (hb:∀ U:Seg L,U.d f≤U.d g'.b)
    {J:Seg L} (hJ:J≤I) :
    J.d f/n≤g'.value J/n^(θ p)+(g.obj 0 J.fst - g.obj 0 I.fst):=by
  rw [← sub_le_iff_le_add]
  refine lower_test hn fun x hx => ?_
  rw [← J.d_split hx f,add_div,add_sub_right_comm,ha]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (hb _) hn.le)
  rw [sub_le_iff_le_add]
  refine (hf _).trans ?_
  have hs:=b.high.le (I.mem_mono hJ hx)
  simp only [Seg.d,Seg.left_fst,Seg.left_snd,obj,mul_zero,exp_zero,one_mul] at hs ⊢
  linarith
end OAI.NumberTheory.RFS.Thermal.Game
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
set_option maxRecDepth 8192 in
structure Draw (L:Type*) (ι:Type*) [Lattice L] where
  color:ι→Seg L→ℝ
  nn (i I):0≤color i I
  split (i) (I:Seg L) {x} (h:x∈I):color i (I.left h)+color i (I.right h)=color i I
namespace Draw
variable {L:Type*} {ι:Type*} [Fintype ι] [Lattice L] (d:Draw L ι) (I:Seg L)
set_option maxRecDepth 8192 in
def mass := ∑ i,d.color i I
set_option maxRecDepth 8192 in
lemma mass_nn:0≤d.mass I:=Finset.sum_nonneg fun _ _=>d.nn ..
set_option maxRecDepth 8192 in
lemma mass_split {x} (h:x∈I) :
    d.mass (I.left h)+d.mass (I.right h)=d.mass I:=by
  simp only [mass, ← Finset.sum_add_distrib,d.split]
set_option maxRecDepth 8192 in
lemma budget:Budget d.mass:=⟨d.mass_nn,fun I _ h=>(d.mass_split I h).le⟩
set_option maxRecDepth 8192 in
lemma color_le (i):d.color i I≤d.mass I :=
  Finset.single_le_sum (fun i _=>d.nn i I) (Finset.mem_univ i)
set_option maxRecDepth 8192 in
def post (i):=d.color i I/d.mass I
set_option maxRecDepth 8192 in
lemma post_nn (i):0≤d.post I i:=div_nonneg (d.nn ..) (d.mass_nn I)
set_option maxRecDepth 8192 in
lemma post_mul (i):d.post I i*d.mass I=d.color i I:=by
  rcases (d.mass_nn I).eq_or_lt with h|h
  · rw [← h,mul_zero];exact le_antisymm (d.nn ..) ((d.color_le I i).trans_eq h.symm)
  · exact div_mul_cancel₀ _ h.ne'
set_option maxRecDepth 8192 in
lemma post_sum (h:0<d.mass I) : ∑ i,d.post I i=1:=by
  apply mul_right_cancel₀ h.ne'
  simp only [Finset.sum_mul,post_mul,one_mul]
  rfl
set_option maxRecDepth 8192 in
def score (b:ι→ℝ) :=
  ∑ i,(2*b i*d.color i I - b i^2*d.mass I)
set_option maxRecDepth 8192 in
lemma score_split {x} (h:x∈I) (b) :
    d.score (I.left h) b+d.score (I.right h) b=d.score I b:=by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.mass_split I h, ← d.split i I h]
  ring
set_option maxRecDepth 8192 in
lemma score_le_mass (b):d.score I b≤d.mass I:=by
  refine Finset.sum_le_sum fun i _ => ?_
  have h:=mul_nonneg (sq_nonneg (1 - b i)) (d.nn i I)
  linear_combination h+b i^2*d.color_le I i
set_option maxRecDepth 8192 in
def perfect:=d.score I (d.post I)
set_option maxRecDepth 8192 in
lemma gap (b) :
    d.perfect I - d.score I b = ∑ i,(b i - d.post I i)^2*d.mass I:=by
  rw [perfect,score,score, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.post_mul I i]
  ring
set_option maxRecDepth 8192 in
lemma perfect_ge (b):d.score I b≤d.perfect I:=by
  rw [← sub_nonneg,d.gap]
  exact Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (d.mass_nn I)
set_option maxRecDepth 8192 in
lemma perfect_nn:0≤d.perfect I:=by simpa [score] using d.perfect_ge I 0
set_option maxRecDepth 8192 in
lemma perfect_le:d.perfect I≤d.mass I:=d.score_le_mass ..
set_option maxRecDepth 8192 in
lemma gap_test (b) (i) (e) :
    2*e*(b i*d.mass I - d.color i I) - e^2*d.mass I≤d.perfect I - d.score I b:=by
  rw [d.gap, ← d.post_mul I i]
  apply le_trans _ (Finset.single_le_sum (fun i _=>mul_nonneg (sq_nonneg (b i - d.post I i))
    (d.mass_nn I)) (Finset.mem_univ i))
  linear_combination mul_nonneg (sq_nonneg (b i - d.post I i - e)) (d.mass_nn I)
set_option maxRecDepth 8192 in
lemma isolate [BoundedOrder L] {cost} (h:Budget cost)
    (cheap:cost ⊤ ≤ 1) (total:d.mass ⊤ = 1)
    {e:ℝ} (pos:0<e) (small:e≤1) :
    ∃ I,0<d.mass I∧cost I≤3*d.mass I ∧
      ∀ J≤I, ∀ i,d.post I i*d.mass J≤d.color i J+e*d.mass I:=by
  let rat J:=(cost J - d.perfect J)/d.mass J
  let s:=rat '' {J | 0<d.mass J}
  let c:=sInf s
  have bd:BddBelow s:=by
    use -1
    rintro _ ⟨J,hj,rfl⟩
    exact (le_div_iff₀ hj).mpr (by linarith [d.perfect_le J,h.nn J])
  have low J:c*d.mass J≤cost J - d.perfect J:=by
    rcases (d.mass_nn J).eq_or_lt with g|g
    · rw [← g,mul_zero];linarith [d.perfect_le J,h.nn J]
    · exact (le_div_iff₀ g).mp (csInf_le bd ⟨J,g,rfl⟩)
  have hi:c≤1:=by
    have a:=low ⊤
    rw [total,mul_one] at a
    linarith [d.perfect_nn ⊤]
  have ne:s.Nonempty:=⟨_,⊤,one_pos.trans_eq total.symm,rfl⟩
  obtain ⟨_,⟨I,hI,rfl⟩,near⟩:=exists_lt_of_csInf_lt ne
    (show c<c+e^2 by simpa using pow_pos pos 2)
  change 0<d.mass I at hI
  have m:=((div_lt_iff₀ hI).mp near).le
  refine ⟨I,hI,?_,?_⟩
  · have sq:e^2≤1:=pow_le_one₀ pos.le small
    linear_combination m+d.mass I*hi+d.mass I*sq+d.perfect_le I
  let slack J:=cost J - d.score J (d.post I) - c*d.mass J
  have b:Budget slack:=by
    constructor
    · intro J
      unfold slack
      linarith [low J,d.perfect_ge J (d.post I)]
    · intro J x hx
      unfold slack
      linear_combination h.split J hx - c*d.mass_split J hx - d.score_split J hx (d.post I)
  have t:slack I≤e^2*d.mass I:=by
    unfold slack
    change cost I - d.perfect I - _≤_
    linear_combination m
  intro J sub i
  have v:=(b.mono sub).trans t
  unfold slack at v
  apply le_of_mul_le_mul_left _ (mul_pos two_pos pos)
  linear_combination d.gap_test J (d.post I) i e+low J+v+e^2*d.budget.mono sub
end Draw
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory
def curve (s x:ℝ):=((gaussianReal 0 1)).real (Set.Ici (-x/s))
lemma curve_bounds (s x):0≤curve s x∧curve s x≤1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩
lemma curve_mono {s} (hs:0<s):Monotone (curve s) :=
  fun _ _ h=>measureReal_mono (Set.Ici_subset_Ici.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) hs.le))
private lemma density:(gaussianReal 0 1)≤volume:=by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine le_trans (b:=volume.withDensity 1) (withDensity_mono ?_) (by simp)
  refine Filter.Eventually.of_forall fun x => ?_
  change ENNReal.ofReal _≤1
  rw [ENNReal.ofReal_le_one,gaussianPDFReal]
  simp
  apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (by exact mul_le_one₀ (inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (show 1≤Real.pi by linarith [Real.two_le_pi]))) (by positivity) (inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)))) (by positivity)
  rw [Real.exp_le_one_iff]
  nlinarith
private lemma strip {a b:ℝ} (h:a≤b) :
    ((gaussianReal 0 1)).real (Set.Icc a b) ≤ min 1 (b - a):=by
  apply le_min measureReal_le_one
  rw [← Real.volume_real_Icc_of_le h]
  exact ENNReal.toReal_mono (by simp) (density _)
lemma taylor {s:ℝ} (hs:0<s) (x y:ℝ) :
    |tail s (x+y)^2 - tail s x^2 - (2*y)*owe s x - curve s x*y^2|
      ≤ min 1 (2*|y|/s)*y^2:=by
  have i:=(hinge_mem s (x+y)).integrable_sq
  have j:=(hinge_mem s x).integrable_sq
  have k:=(hinge_integrable s x).const_mul (2*y)
  have l:=(integrable_const (μ:=(gaussianReal 0 1)) (y^2)).indicator (measurableSet_Ici (a:= -x/s))
  rw [tail_sq,tail_sq,owe,curve,← integral_const_mul,← smul_eq_mul _ (y^2),
    ← integral_indicator_const _ measurableSet_Ici,
    ← integral_sub i j,← integral_sub _ k,← integral_sub _ l]
  swap;exact (i.sub j).sub k
  swap;exact i.sub j
  apply abs_integral_le_integral_abs.trans
  have st:=strip (a:=(-x-|y|)/s) (b:=(-x+|y|)/s)
    (div_le_div_of_nonneg_right (by (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> linarith )) hs.le)
  rw [show (-x+|y|)/s - (-x-|y|)/s=2*|y|/s by ring] at st
  apply le_trans _ (mul_le_mul_of_nonneg_right st (sq_nonneg y))
  rw [← smul_eq_mul _ (y^2),← integral_indicator_const _ measurableSet_Icc]
  apply integral_mono (((i.sub j).sub k).sub l).abs ((integrable_const _).indicator measurableSet_Icc)
  intro z
  simp [Set.indicator,div_le_iff₀ hs,le_div_iff₀ hs]
  rw [mul_comm z s,← add_assoc]
  simp only [show -x ≤ s*z↔0 ≤ s*z+x by constructor <;> intro <;> linarith,
    show -x ≤ s*z + |y| ↔ -|y| ≤ s*z+x by constructor <;> intro <;> linarith,add_comm x (s*z),max_def]
  generalize s*z+x=a
  simp only [← abs_le]
  split_ifs <;> (first | (bound;done) | ((simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> linarith [a*(a+2*y),(a+y)^2]);done) | ((simp only [abs_le,abs_lt] at *; constructor <;> nlinarith [a*(a+2*y),(a+y)^2]);done) | ((simp only [abs_le,abs_lt] at *; constructor <;> linarith [a*(a+2*y),(a+y)^2]);done))
private def scaled (s:ℝ):=Measure.map (s * ·) (gaussianReal 0 1)
private instance (s:ℝ):SFinite (scaled s):=by unfold scaled;infer_instance
private lemma tail_cv (s:ℝ):Continuous (tail s):=by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using tail_lip s x s y
private lemma image (s x) :
    tail s x^2 = ∫ z,max (z+x) 0^2 ∂scaled s:=by
  rw [scaled,integral_map (by fun_prop) (by fun_prop),tail_sq]
private lemma combo (s x t u:ℝ) (e:t^2+s^2=u^2) :
    tail u x^2 = ∫ z,tail s (x+t*z)^2 ∂(gaussianReal 0 1):=by
  have p:(scaled t).conv (scaled s)=scaled u:=by
    simp [scaled,gaussianReal_map_const_mul,gaussianReal_conv_gaussianReal]
    congr
    ext;exact e
  rw [image, ← p,integral_conv]
  · have h z:(∫ y,max (z+y+x) 0^2 ∂scaled s)=tail s (x+z)^2:=by
      simp [image,add_comm,add_left_comm]
    simp_rw [h]
    have c:=tail_cv s
    rw [scaled,integral_map (by fun_prop) (by fun_prop)]
  · rw [p,scaled,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hinge_mem ..).integrable_sq
def taylorC:=2 * ∫ z, |z|^3 ∂(gaussianReal 0 1)
lemma heat {s:ℝ} (hs:0<s) (x t u:ℝ) (e:t^2+s^2=u^2) :
    |tail u x^2 - tail s x^2 - curve s x*t^2|
      ≤ taylorC*(|t|/s)*t^2:=by
  let D:=2*(|t|/s)*t^2
  let A:=2*t*owe s x
  let B:=curve s x*t^2
  let diff z:=tail s (x+t*z)^2 - tail s x^2 - A*z - B*z^2
  have err z : |diff z| ≤ D * |z|^3:=by
    rw [show diff z=tail s (x+t*z)^2 - tail s x^2 -
        (2*(t*z))*owe s x - curve s x*(t*z)^2 by unfold diff A B;ring]
    apply (taylor hs x (t*z)).trans
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)) (le_of_eq ?_)
    rw [show |z|^3 = |z| * |z|^2 by ring,sq_abs,abs_mul]
    unfold D;ring
  have htail:=tail_cv s
  have integrable:Integrable (fun z=>D * |z|^3) (gaussianReal 0 1):=by
    have h:MemLp id (↑(3:ℕ)) (gaussianReal 0 1):=by
      simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 3
    exact (h.integrable_norm_pow (by decide)).const_mul _
  have i:Integrable diff (gaussianReal 0 1):=integrable.mono' (by unfold diff;fun_prop)
    (Filter.Eventually.of_forall err)
  have m:MemLp id 2 (gaussianReal 0 1):=by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have j:Integrable (fun z=>B*z^2) (gaussianReal 0 1):=m.integrable_sq.const_mul _
  have k:Integrable (fun z=>A*z) (gaussianReal 0 1):=(m.integrable (by norm_num)).const_mul _
  have v : ∫ z,z^2 ∂(gaussianReal 0 1)=1:=by
    have h:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at h
    simpa using h
  have p z:tail s (x+t*z)^2=diff z+B*z^2+A*z+tail s x^2:=by
    unfold diff;ring
  rw [combo _ _ _ _ e]
  simp_rw [p]
  rw [integral_add _ (integrable_const _),integral_add _ k,integral_add i j,
    integral_const_mul,integral_const_mul,integral_id_gaussianReal,v]
  · have h:=abs_integral_le_integral_abs.trans (integral_mono i.abs integrable err)
    rw [integral_const_mul] at h
    convert h using 1 <;> simp [B,taylorC,D] ; ring
  · exact i.add j
  · exact (i.add j).add k
end OAI.NumberTheory.RankCircuits.Normal
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Microscope
variable {K:Type} [Field K] {S:Scene} {A:Type 1} [CommRing A] [Algebra K A]
    {p:Action S K A} {V:AddSubgroup A}
lemma Stable.port_stable (h:Stable p V) (T:Tripods S):(h.port T).Stable :=
  fun F U hu _ hx=>stable_lift _ (fun _=>h F U hu) hx
lemma Stable.univ (h:Stable p V) (g:∀ x,x∈V) (T:Tripods S) (x):h.port T x:=by
  induction x using seq_ind
  rw [h.seq_iff]
  exact Filter.Eventually.of_forall (fun _=>g _)
end Microscope
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
structure Channel where
  I:Ideal u.B
  stable (F:Frame S) U:IsCell U → ∀ x∈I,u.w.M.oe F U x∈I
  sat (n:ℕ):0<n → ∀ x,n•x∈I→x∈I
namespace Channel
variable {u} (c d f:u.Channel)
lemma regular:Microscope.Stable u.spectrum (u.rational c.I):=by
  intro F U hu
  rintro _ ⟨n,hn,x,hx,e⟩
  exact ⟨n,hn,_,c.stable F U hu x hx,by rw [← map_nsmul,e,u.spectrum_inc]⟩
def port:u.R.Port:=c.regular.port u.T
lemma all:c.port.All:=c.regular.port_all _
lemma port_stable:c.port.Stable:=c.regular.port_stable _
lemma full (h:c.I = ⊤) (x):c.port x :=
  c.regular.univ (by rw [h];exact u.rational_full) _ x
lemma mono (h:c.I≤d.I):c.port≤d.port:=by
  refine Microscope.Stable.mono _ c.regular d.regular ?_
  rintro _ ⟨n,hn,x,hx,e⟩
  exact ⟨n,hn,x,h hx,e⟩
lemma product (h:c.I*d.I≤f.I):c.port.Product d.port f.port :=
  Microscope.Stable.product _ c.regular d.regular f.regular (fun _ hx _ hy =>
    u.rational_product h hx hy)
lemma ideal:c.port.Ideal :=
  Microscope.Stable.ideal _ c.regular (fun _ hx y =>
    u.rational_product Ideal.mul_le_left hx (u.rational_full y))
lemma at_embed (x):c.port (u.embed x)↔x∈c.I :=
  (c.regular.embed_iff _).trans (u.rational_inc c.sat x)
lemma at_hear (F:Frame S) (U:Set F.M) (x:α→𝓞 K) :
    c.port (u.R.p.e F U (u.hear x))↔u.recd F U x∈c.I:=by
  rw [e_hear]
  exact c.at_embed _
lemma on_iff (x:α→𝓞 K) :
    c.port.On (u.hear x) ↔ ∀ F U,IsCell U→PosBand U→u.recd F U x∈c.I:=by
  rw [c.port_stable.on_iff]
  exact forall_congr' fun F=>forall_congr' fun U =>
    forall_congr' fun _=>forall_congr' fun _=>c.at_hear F U x
end Channel
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField Encoder
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {α:Type} [Finite α] (u:Radio K S two α)
structure Decoder (ϖ:𝓞 K) (r:ℕ) extends Layers ϖ r u.w where
  pos:0<r
namespace Decoder
variable {u} {ϖ:𝓞 K} {r:ℕ} (d:u.Decoder ϖ r)
def noise:u.Channel where
  I := ⨅ n,d.layer n
  stable F U h x hx:=by
    rw [Ideal.mem_iInf] at hx ⊢
    exact fun n=>d.stable n F U h x (hx n)
  sat n h x hx:=by
    rw [Ideal.mem_iInf] at hx ⊢
    rw [nsmul_eq_mul] at hx
    exact d.saturated x n h hx
lemma noise_mem (x:u.B):x∈d.noise.I ↔ ∀ n,x∈d.layer n :=
  Ideal.mem_iInf
def hue:u.R.Hue:=⟨d.noise.port,d.noise.all,d.noise.ideal⟩
lemma ink_iff (x:α→𝓞 K) :
    d.hue.ink.On (u.hear x)↔u.w.Quiet x:=by
  refine (d.noise.on_iff x).trans (Iff.trans ?_ (d.silence x))
  simp only [d.noise_mem]
  exact ⟨fun h n F U c p=>h F U c p n,fun h F U c p n=>h n F U c p⟩
def image (n:ℕ):AddSubgroup u.Q :=
  (d.layer n).toAddSubgroup.map u.inc.toAddMonoidHom
lemma image_mem (n:ℕ) (x:u.B) :
    u.inc x∈d.image n↔x∈d.layer n:=by
  refine ⟨?_,fun hx=>⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  cases u.inc_inj e
  exact hy
open Microscope Filter
lemma regular (n:ℕ):Stable u.spectrum (d.image n):=by
  intro F U h
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,d.stable n F U h x hx,(u.spectrum_inc F U x).symm⟩
def port (n:ℕ):u.R.Port:=(d.regular n).port u.T
lemma at_embed (n:ℕ) (x):d.port n (u.embed x)↔x∈d.layer n :=
  ((d.regular n).embed_iff _).trans (d.image_mem n x)
lemma anti_port:Antitone d.port :=
  fun _ _ h=>Stable.mono _ (d.regular _) (d.regular _) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,d.anti h hx,rfl⟩)
lemma product (m n:ℕ) :
    (d.port m).Product (d.port n) (d.port (m+n)) :=
  Stable.product _ (d.regular _) (d.regular _) (d.regular _) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,d.mul m n (Ideal.mul_mem_mul hx hy),map_mul u.inc x y⟩)
lemma double (n:ℕ) (x:u.R.A) (hx:d.port n x) :
    d.port (n+r) (x*2):=by
  refine d.product n r hx ?_
  rw [← map_ofNat u.embed 2,d.at_embed]
  exact d.two_mem
abbrev series (x:Index→u.Q):u.R.A:=seq _ _ x
lemma series_ind {P:u.R.A→Prop} (x) (h:∀ x,P (series x)):P x :=
  Microscope.seq_ind _ _ x h
lemma test (n:ℕ) (x:Index→u.Q) :
    d.port n (series x) ↔ ∀ᶠ i in flt,x i∈d.image n:=Iff.rfl
lemma strict_port (n:ℕ) (x:u.R.A) (hx:d.port n x) (h:d.port (2*n+1) (x^2)) :
    d.port (n+1) x:=by
  induction x using series_ind with | _ x =>
  rw [show (series x)^2=series (fun i=>x i^2) from seq_sq ..] at h
  rw [d.test] at hx h ⊢
  filter_upwards [hx,h] with i g k
  obtain ⟨y,hy,e⟩:=g
  change u.inc y=_ at e
  rw [← e, ← map_pow,d.image_mem] at k
  exact ⟨y,d.strict n y hy k,e⟩
lemma step_port (n:ℕ) (x:u.R.A) (hx:d.port 0 x) :
    d.port (n+1) ((ϖ:K)•x)↔d.port n x:=by
  induction x using series_ind with | _ x =>
  change d.port _ (series (fun i=>(ϖ:K)•x i))↔_
  rw [d.test] at hx
  rw [d.test,d.test]
  refine eventually_congr (hx.mono ?_)
  rintro i ⟨y,-,e⟩
  change u.inc y=_ at e
  rw [← e,Algebra.smul_def (ϖ:K) (u.inc y), ← u.inc_ofR, ← map_mul,d.image_mem,d.image_mem,d.step]
lemma quiet_port {x} (hx:d.port 0 x) (h:d.hue.ink x) (n):d.port n x:=by
  induction x using series_ind with | _ x =>
  change ∀ᶠ i in flt,x i∈u.rational d.noise.I at h
  rw [d.test] at hx ⊢
  filter_upwards [hx,h] with i g k
  obtain ⟨y,-,e⟩:=g
  change u.inc y=_ at e
  rw [← e,u.rational_inc d.noise.sat,d.noise_mem] at k
  exact ⟨y,k n,e⟩
def layers:u.R.Layers where
  port:=d.port
  all n:=(d.regular n).port_all _
  anti:=d.anti_port
  product:=d.product
  twice n x hx:=by
    rw [← mul_two]
    exact d.anti_port (Nat.add_le_add_left d.pos n) (d.double n x hx)
  strict:=d.strict_port
lemma decoding:d.layers.Decode d.hue ϖ :=
  ⟨d.quiet_port,d.step_port⟩
lemma level_zero (x:α→𝓞 K):d.layers.Level 0 (u.hear x):=by
  rw [hear_eq]
  exact ((d.at_embed ..).mpr (by rw [d.top];exact Submodule.mem_top)).on
lemma level_iff (n:ℕ) (x:α→𝓞 K) :
    d.layers.Level n (u.hear x) ↔
      ∀ F U,IsCell U→PosBand U→u.recd F U x∈d.layer n:=by
  have st:(d.port n).Stable:=(d.regular n).port_stable _
  change (d.port n).On _↔_
  rw [st.on_iff]
  refine forall_congr' fun F=>forall_congr' fun U => ?_
  refine imp_congr_right fun _=>imp_congr_right fun _ => ?_
  rw [u.e_hear F U x]
  exact d.at_embed n _
lemma quiet_of_level (x:α→𝓞 K) (h:∀ n,d.layers.Level n (u.hear x)) :
    u.w.Quiet x :=
  (d.silence x).mp fun n=>(d.level_iff n x).mp (h n)
lemma quiet_of_digit (k:ℕ) (x:α→𝓞 K)
    (h:d.layers.Level (k*r) (u.hear x))
    (sep:∀ a b,(2:𝓞 K)^k ∣ x a - x b→x a=x b) :
    u.w.Quiet x :=
  d.decode k x ((d.level_iff _ _).mp h) sep
lemma level_two_pow (k:ℕ) (x:α→𝓞 K) :
    d.layers.Level (k*r) ((2:K)^k•u.hear x):=by
  induction k with
  | zero=>simpa using d.level_zero x
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ',mul_smul]
    intro p
    rw [map_smul,two_smul, ← mul_two]
    exact d.double _ _ (ih p)
end Decoder
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Stage
lemma Hue.closed {K:Type} [Field K] {R:Stage K} (h:R.Hue)
    {x y:R.A} (hx:R.Pos x) (hy:R.Pos y)
    (x':h.ink.On x) (y':h.ink.On y) :
    h.ink.On (x*y):=by
  intro p
  refine ((Form.mul.post (Blade.slice p.i)).double
    (fun _ _=>p.loc _) hx hy).port ?_
  intro i j a b e
  apply Port.ok.slice
  by_cases ha:0<a
  · exact h.ideal (x' ⟨i,a,ha,e.left⟩) _
  · rw [mul_comm]
    exact h.ideal (y' ⟨j,b,by linarith [e.eq,p.pos],e.right⟩) _
end Stage
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
variable (h:u.R.Hue)
def still:Subalgebra K (α→K):={
  carrier:={x | h.ink.On (u.tune x)}
  , add_mem':=by
    simp only [Set.mem_ofPred_eq,map_add]
    intro _ _;exact Stage.Port.On.add
  mul_mem':=by
    simp only [Set.mem_ofPred_eq,map_mul]
    intro x y;exact h.closed (u.tune_pos x) (u.tune_pos y)
  algebraMap_mem' c:=by
    simp only [Set.mem_ofPred_eq,map_smul,map_one,Algebra.algebraMap_eq_smul_one]
    exact Stage.Port.On.one.smul h.ideal.scalar _
}
def Blind (a b:α):=∀ x∈u.still h,x a=x b
def Frozen {β:Type*} (x:α→β):=∀ ⦃a b⦄, u.Blind h a b→x a=x b
lemma Frozen.comp {β γ:Type*} {u} {h} {x:α→β}
    (hx:(u:Radio K S p α).Frozen h x) (f:β→γ) :
    u.Frozen h (f ∘ x) :=
  fun _ _ g=>congrArg f (hx g)
lemma frozen_tune (x:α→K):u.Frozen h x↔h.ink.On (u.tune x):=by
  refine ⟨fun hx=>DeskTheory.Proof.mem_of_sep (u.still h) x ?_,
    fun hx _ _ g=>g x hx⟩
  intro a b e
  by_contra! hn
  exact e (hx hn)
lemma frozen_oa (x:α→𝓞 K):u.Frozen h x↔h.ink.On (u.hear x) :=
  (show u.Frozen h x↔u.Frozen h (fun a=>(x a:K)) from
    ⟨(·.comp _),fun p _ _ g=>Subtype.ext (p g)⟩).trans (u.frozen_tune h _)
lemma like (x y:α→𝓞 K) :
    h.Like (u.hear x) (u.hear y)↔u.Frozen h (x-y):=by
  rw [frozen_oa,map_sub];rfl
lemma frozen_split (x y:α→K) {l:Line} {a b:ℝ} (e : -b<a)
    (hx:u.R.Slope l a (u.tune x)) (hy:u.R.Slope (-l) b (u.tune y))
    (hz:u.Frozen h (x+y)):u.Frozen h x:=by
  obtain ⟨t,lt,gt⟩:=exists_between e
  rw [frozen_tune,map_add] at hz
  rw [frozen_tune]
  intro o
  rw [Stage.matches_split hx hy gt lt o]
  exact h.all _ (hz o) t
abbrev zero:u.R.Hue:=Stage.Hue.zero _
lemma frozen_vanish_int (x:α→𝓞 K) :
    u.Frozen u.zero x↔u.w.Vanish x:=by
  rw [u.frozen_oa]
  change (⊥ : u.R.Port).On _↔_
  rw [Stage.Port.stable_bot.on_iff]
  simp only [Stage.Port.bot_iff]
  constructor
  · refine fun g=>World.vanish_of_sep u.pos ?_
    intro F a b e
    obtain ⟨i,hi⟩:=not_forall.mp (mt coeff_ext e)
    exact ⟨fun a=>coeff i (x a),hi,
      fun U hu p=>(u.ehear_zero F U x).mp (g F U hu p) i⟩
  · exact fun g F U hu p=>(u.ehear_zero F U x).mpr
      (fun i=>g F U hu p (fun v=>coeff i v))
lemma codec (Z:Type*) [Inhabited Z] {β:Type} (x:α→β) :
    ∃ enc:β→𝓞 K,
      (u.Frozen h x↔u.Frozen h (enc ∘ x)) ∧
      ∀ l:β→Z, ∃ g:𝓞 K→Z,l ∘ x=g ∘ (enc ∘ x):=by
  obtain ⟨f,hf⟩:=Countable.exists_injective_nat (Set.range x)
  let e:Set.range x ↪ 𝓞 K :=
    Function.Embedding.trans ⟨f,hf⟩ (Infinite.natEmbedding _)
  let enc:=Function.extend Subtype.val e (fun _=>0)
  have eq a:enc (x a)=e (Set.rangeFactorization x a) :=
    Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization x a)
  refine ⟨enc,⟨(·.comp _),?_⟩,fun l => ?_⟩
  · intro g a b hb
    have:=g hb
    rw [Function.comp_apply,Function.comp_apply,eq,eq] at this
    exact congrArg Subtype.val (e.injective this)
  · exact ⟨Function.extend e (l ∘ Subtype.val) (fun _=>default),funext fun a=>by
      rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,eq,e.injective.extend_apply]
      rfl⟩
lemma frozen_vanish {β:Type} (x:α→β) :
    u.Frozen u.zero x↔u.w.Vanish x:=by
  let:Inhabited (Ainf p):=⟨0⟩
  obtain ⟨enc,hx,e⟩:=u.codec u.zero (Ainf p) x
  rw [hx,u.frozen_vanish_int]
  refine ⟨fun g F U hu hp l => ?_,(·.comp _)⟩
  obtain ⟨z,eq⟩:=e l
  rw [eq]
  exact g F U hu hp z
lemma Decoder.frozen_quiet {u:Radio K S Encoder.two α}
    {ϖ:𝓞 K} {r:ℕ} (d:u.Decoder ϖ r) {β:Type} (x:α→β) :
    u.Frozen d.hue x↔u.w.Quiet x:=by
  let:Inhabited (Ainf Encoder.two):=⟨0⟩
  obtain ⟨enc,hx,e⟩:=u.codec d.hue (Ainf Encoder.two) x
  rw [hx,u.frozen_oa,d.ink_iff]
  refine ⟨fun g l k => ?_,fun g l k=>g (l ∘ enc) k⟩
  obtain ⟨z,eq⟩:=e l
  rw [eq]
  exact g z k
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
variable [PrismAPI] (v:FinEmb K p)
def tags (n:ℕ):u.Channel where
  I:=W.branch v 0^n
  stable F U _ x hx:=by
    obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
    obtain ⟨y,rfl⟩:=(P.mem_branch_self ⟨0,le_rfl⟩ n x).mp hx
    apply (P.mem_branch_self ⟨0,le_rfl⟩ n _).mpr
    rw [← map_pow,P.overMap_eq,u.w.M.oe_scalar_mul]
    exact dvd_mul_right ..
  sat m hm x hx:=by
    obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
    apply (P.mem_branch_self ⟨0,le_rfl⟩ n _).mpr
    refine P.beta_cancel _ m (by rw [map_natCast];exact_mod_cast hm.ne') n x ?_
    rw [map_natCast, ← nsmul_eq_mul]
    exact (P.mem_branch_self ⟨0,le_rfl⟩ n _).mp hx
lemma tag_free (x):(u.tags v 0).port x :=
  (u.tags v 0).full (show W.branch v 0^0=_ by simp) x
def tagTrack:u.R.Track where
  port n _:=(u.tags v n).port
  free:=u.tag_free v
  all n _:=(u.tags v n).all
  scalar n _:=(u.tags v n).ideal.scalar
  prod m n _ _:=Channel.product _ _ _ (pow_add (W.branch v 0) m n).ge
def Tagged (b:Band) (n:ℕ) (x:α→𝓞 K) :=
  ∀ o:u.R.Point,b.a<o.r → o.r<b.b →
    (u.tagTrack v).port n o.r (o.e (u.hear x))
lemma tagged_iff (b:Band) (n:ℕ) (x:α→𝓞 K) :
    u.Tagged v b n x ↔
      ∀ F:Frame S, ∀ j:Band,(b.a<j.a∧j.b<b.b) →
        u.w.Tag F (F.slab j) v n x:=by
  let c:=u.tags v n
  constructor
  · rintro h F j ⟨lo,hi⟩
    exact (c.at_hear ..).mp (c.port_stable.cell
      (F.slab_cell j) (Stage.slab_pos ..) isClosed_Icc
      (fun _ hq=>⟨hq.1.le,hq.2.le⟩)
      (fun o ho=>h o (lo.trans_le ho.1) (ho.2.trans_lt hi)))
  · intro h o l r
    obtain ⟨a,ha,ha'⟩:=exists_between l
    obtain ⟨d,hd',hd⟩:=exists_between r
    let j:Band:=⟨a,d,b.pos.trans ha,ha'.trans hd'⟩
    exact ((c.at_hear ..).mpr (h Classical.ofNonempty j ⟨ha,hd⟩)).of_band o ha' hd'
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
structure Station (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (T:Tripods S) (x:Desk P α) (v:FinPlace F) where
  Sym:Type
  [finite:Finite Sym]
  w:World S v.1 Sym
  pos:w.Forward
  sym:Sym→α
  carry:(x.world v).Carries id w sym
instance rinst09b44d94:rankInstanceType (@Station.finite) := @Station.finite
variable {x:Desk P α} {y:Desk P β} {prev:β→α} {v:FinPlace F}
namespace Station
def u (s:Station K T x v):Radio K S v.1 s.Sym :=
  ⟨T,s.w,s.pos⟩
def post (s:Station K T y v) (h:x.Carries id y prev) :
    Station K T x v where
  Sym:=s.Sym
  w:=s.w
  pos:=s.pos
  sym:=prev ∘ s.sym
  carry:=(h v).trans (s.carry.comp prev)
variable [Probing P]
variable (K T) in
def home (x:Desk P α) (v:FinPlace F):Station K T x v where
  Sym:=α
  finite:=x.finite
  w:=x.world v
  pos:=x.forward v
  sym:=id
  carry := .refl _ _
end Station
variable {ι:K →+* F}
lemma Station.tagged [PrismAPI] (s:Station K T x v)
    {f:α→𝓞 K} {b n} (h:PowerTag ι b n x f) :
    s.u.Tagged (v.2.comp ι) b n (f ∘ s.sym) :=
  (s.u.tagged_iff ..).mpr (fun G j inside =>
    (s.carry.comp f).tag (G.slab_cell j) (Stage.slab_pos G j).hBd (h v G j inside))
lemma tag_home [PrismAPI] [Probing P] {f:α→𝓞 K} {b n}
    (h:∀ v,(Station.home K T x v).u.Tagged (v.2.comp ι) b n f) :
    PowerTag ι b n x f :=
  fun v=>((Station.home K T x v).u.tagged_iff ..).mp (h v)
structure Step (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (T:Tripods S) (x:Desk P α) (y:Desk P β) (prev:β→α) (cost:ℝ) :
    Prop where
  dom:y.Dom prev x id
  carry:x.Carries id y prev
  liquid (t:Ticket F α):y.liquid (fun σ=>(t σ).pull prev)≤x.liquid t
  loss:x.e - y.e≤cost
  clear v (s:Station K T y v) (h:s.u.R.Hue) :
    s.u.Frozen h (prev ∘ s.sym)→s.u.Frozen h s.sym
namespace Step
variable {γ:Type} {z:Desk P γ} {a b:ℝ}
lemma refl:Step K T x x id 0 where
  dom:=Flow.Ctx.Dom.refl _ _
  carry := .refl _ _
  liquid t:=by simp only [Test.pull_id,le_refl]
  loss:=by simp
  clear _ _ _:=id
lemma mono (h:Step K T x y prev a) (le:a≤b) :
    Step K T x y prev b :=
  { h with loss:=h.loss.trans le }
lemma trans {f:γ→β} (h:Step K T x y prev a) (g:Step K T y z f b) :
    Step K T x z (prev ∘ f) (a+b) where
  dom:=(g.dom.comp prev).trans h.dom
  carry:=h.carry.trans (g.carry.comp prev)
  liquid t:=by
    simp only [← Test.pull_pull]
    exact (g.liquid (fun σ=>(t σ).pull prev)).trans (h.liquid t)
  loss:=by linarith [g.loss,h.loss]
  clear v s hue e :=
    g.clear v s hue (h.clear v (s.post g.carry) hue e)
lemma upgrade [Probing P] (h:Step K T x y prev a) :
    Upgrade x y prev a where
  dom:=h.dom
  carry:=h.carry
  liquid:=h.liquid
  loss:=h.loss
  clear z f carry vanish v:=by
    let s:=Station.home K T z v
    exact (s.u.frozen_vanish f).mp <|
      h.clear v (s.post carry) s.u.zero <|
        (s.u.frozen_vanish (prev ∘ f)).mpr (vanish.world v)
end Step
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum DeskTheory
open scoped RealInnerProductSpace
namespace Stage
lemma wall_slice {K:Type} [Field K] {R:Stage K}
    (n:Normal R.S) (x:R.A)
    (h:∀ U,IsCell U→HBd U →
      (∃ b>0, ∀ q∈U,b ≤ ⟪n.v,q⟫) →
      R.p.e n.f U x=0)
    {r:ℝ} {i:R.I} (hi:R.At i r) :
    Ceiling n R.p 0 (R.slice i x):=by
  let d := |r| + 1
  have d0:d≠0:=by unfold d;positivity
  let V:=half n.f.H d ∩ half (-n.f.H) d
  have plus:=isCell_half n.f.H d0
  have minus:=isCell_half (-n.f.H) d0
  have hv:IsCell V:=plus.inter minus
  have vb:V ⊆ strip (-d) d:=by
    rintro q ⟨h₁,h₂⟩
    rw [mem_half,Normal.inner_horiz] at h₁
    rw [mem_half,inner_neg_left,Normal.inner_horiz] at h₂
    exact ⟨by simpa using neg_lt_neg h₂,h₁⟩
  have keep:R.p.e n.f V (R.slice i x)=R.slice i x:=by
    have dir:(hdir R.S).Same (.horiz n.f):=Normal.horiz_same ..
    have hi₁:=(hi.le x (show r<d by unfold d;grind) d0).cross dir.1
    have hi₂:=(hi.ge x (show -r<d by unfold d;grind) d0).cross dir.2
    rw [← R.p.inter n.f plus minus]
    exact (congrArg _ hi₂.eq).trans hi₁.eq
  intro b hb b0
  have hc:=isCell_half (-n.v) (neg_ne_zero.mpr b0)
  have z:(-n).cut R.p (-b) (R.slice i x)=0:=by
    rw [← keep]
    change R.p.e n.f (half (-n.v) (-b)) _=0
    rw [R.p.inter n.f hc hv, ← R.slice_comm i _ _ (hc.inter hv) x,h,map_zero]
    · exact hc.inter hv
    · exact ⟨-d,d,Set.inter_subset_right.trans vb⟩
    · exact ⟨b,hb,fun q hq=>le_of_lt <| by simpa using hq.1⟩
  exact ⟨b0,by simpa only [z,add_zero] using n.split R.p b0 (R.slice i x)⟩
end Stage
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable (T) in
abbrev Barrier (x:Desk P α) (l:Line) (t:ℝ) (f:α→β) :=
  x.Wall (l.tilt T t).f (l.tilt T t).v f
namespace Barrier
variable [Finite β] {x:Desk P α} {v:FinPlace F}
         {l:Line} {t:ℝ} {f:α→β}
lemma mark (h:Barrier T x l t f) (s:Station K T x v) (g:β→K)
    {r:ℝ} {i} (hi:s.u.R.At i r) :
    s.u.R.Mark l (t*r) (s.u.R.slice i (s.u.tune (g ∘ f ∘ s.sym))):=by
  apply (hi _).untilt
  refine Stage.wall_slice (l.tilt T t) _ ?_ hi
  intro U c b e
  let cut:=s.u.R.p.e (l.tilt T t).f U
  refine s.u.tune_rec (f ∘ s.sym) (fun z=>cut z=0) (map_zero cut) ?_ ?_ ?_ g
  · intro x y hx hy;rw [map_add,hx,hy,add_zero]
  · intro x hx k;rw [map_smul,hx,smul_zero]
  intro a _
  refine (s.u.ehear_zero ..).mpr (fun j => ?_)
  exact (s.carry.comp f).zero _ _ c b
    (fun y=>Radio.coeff j (a y)) (h v U c b e _)
lemma slope (h:Barrier T x l t f) (s:Station K T x v) (g:β→K) :
    s.u.R.Slope l t (s.u.tune (g ∘ f ∘ s.sym)) :=
  fun p=>h.mark s g p.loc
end Barrier
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
namespace Station
variable {x:Desk P α} {v:FinPlace F} {Ω:Type}
    (s:Station K T x v)
def Safe (g:s.Sym→Ω) :=
  ∀ f:Ω→K,s.u.R.Rooted (s.u.tune (f ∘ g))
def watch (g:s.Sym→Ω) (hg:s.Safe g):Watch K Ω where
  R:=s.u.R
  e:=s.u.tune.comp (AlgHom.pi fun a=>Pi.evalAlgHom _ _ (g a))
  pos f:=s.u.tune_pos (f ∘ g)
  root f:=hg f
end Station
variable (K T)
structure Console (x:Desk P α) where
  G:Game K
  [live:G.Live]
  base:G.Ω→α
  section_:∃ r,base ∘ r=id
  play {a b:ℝ} {task:G.Scope→Prop} :
    a<b→G.Win a task →
      ∃ (β:Type) (y:Desk P β) (r:β→G.Ω) (U:G.Scope),
      Step K T x y (base ∘ r) b∧task U ∧
      ∀ v (s:Station K T y v), ∃ h,s.watch (r ∘ s.sym) h∈U
instance rinst72194b17:rankInstanceType (@Console.live) := @Console.live
variable (P) in
def Games:Prop :=
  ∀ {α:Type} (x:Desk P α),Nonempty (Console K T x)
variable {K T}
lemma Console.lanes {x:Desk P α} (c:Console K T x) {N:Type} [Fintype N]
    {budget:ℝ} {task:N→c.G.Scope→Prop}
    (h:∀ i,c.G.Win (0.9*budget) (task i)) (hb:0<budget) :
    ∃ (β:Type) (y:Desk P β) (r:β→c.G.Ω) (U:c.G.Scope),
      Step K T x y (c.base ∘ r) (Fintype.card N*budget) ∧
      (∀ i,task i U) ∧
      (∀ _:N, ∀ v (s:Station K T y v), ∃ h,s.watch (r ∘ s.sym) h∈U):=by
  rcases isEmpty_or_nonempty N with empty|ne
  · obtain ⟨r,e⟩:=c.section_
    exact ⟨α,x,r,∅,by rw [e,Fintype.card_eq_zero,Nat.cast_zero,zero_mul];exact Step.refl,
      isEmptyElim,isEmptyElim⟩
  obtain ⟨β,y,r,U,k,t,p⟩:=c.play (b:=Fintype.card N*budget)
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];
        (gcongr <;> linarith [Fintype.card_pos (α:=N)])) (Game.Win.batch h)
  exact ⟨β,y,r,U,k,t,fun _=>p⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
structure Debit (x:Desk P α) (y:Desk P β) (prev:β→α) (cost:ℝ) :
    Prop where
  dom:y.Dom prev x id
  carry:x.Carries id y prev
  liquid (t:Ticket F α):y.liquid (fun σ=>(t σ).pull prev)≤x.liquid t
  loss:x.e - y.e≤cost
namespace Debit
variable {x:Desk P α} {y:Desk P β} {prev:β→α} {a b:ℝ}
lemma mono (h:Debit x y prev a) (le:a≤b):Debit x y prev b :=
  { h with loss:=h.loss.trans le }
lemma post {z:Desk P β} (h:Debit x y prev a) (g:Debit y z id b) :
    Debit x z prev (a+b) where
  dom:=(g.dom.comp prev).trans h.dom
  carry:=h.carry.trans (g.carry.comp prev)
  liquid t:=by
    refine le_trans ?_ (h.liquid t)
    simpa only [Test.pull_id] using g.liquid (fun σ=>(t σ).pull prev)
  loss:=by linarith [g.loss,h.loss]
lemma step (h:Debit x y prev a)
    (clear:∀ v (s:Station K T y v) (h:s.u.R.Hue),
      s.u.Frozen h (prev ∘ s.sym)→s.u.Frozen h s.sym) :
    Step K T x y prev a :=
  { h with clear:=clear }
lemma vertical {z:Desk P α} (h:Debit x z id a) :
    Step K T x z id a :=
  h.step (fun _ _ _=>id)
lemma flank [Angular P] (x:Desk P α) (G:Frame S) (n:G.M) (hn:n≠0)
    (f:α→β) :
    ∃ y,Debit x y id (flankFee G n*Config.rangeLog f)∧y.Wall G n f:=by
  obtain ⟨y,h⟩:=Angular.flank x G n hn f
  refine ⟨y,{h with liquid:=fun t => ?_},h.wall⟩
  simp only [Test.pull_id]
  exact h.liquid t
lemma fresh [Grading P] (x:Desk P α)
    (γ:Type) [Finite γ] [Nonempty γ] :
    ∃ y:Desk P (γ×α),Debit x y Prod.snd (-log (Nat.card γ)):=by
  obtain ⟨p,e,ht⟩:=Grading.fresh (P:=P) γ
  let c:=p.ctx.prod x.ctx
  obtain ⟨y,h⟩:=Grading.merge c
  refine ⟨y, ?_,h.carry (.inr ()), ?_, ?_⟩
  · refine (h.dom _).trans ⟨fun a _=>⟨a,rfl⟩, ?_⟩
    intro z _ f
    exact ((p.ctx.ent_assoc x.ctx z (fun t=>f t.2.1 t.2.2)).trans <|
      p.ctx.ent_prod_snd (x.ctx.prod z) (fun a=>f a.1 a.2)).le
  · intro t
    let r:∀ i:c.I,Ticket F (c.desk i).1:=Sum.rec (fun _=>0) (fun _=>t)
    have:=h.liquid r
    have calcSum (f:c.I→Exact c.Ω) :
        ∑ i,f i=f (.inl ())+f (.inr ()):=by
      rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
    rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique] at this
    simp only [calcSum] at this
    change y.liquid (fun w=>(0:Exact γ).pull _+(t w).pull Prod.snd)≤p.ht+x.liquid t at this
    change y.liquid (fun w=>(0:Exact c.Ω)+(t w).pull Prod.snd)≤p.ht+x.liquid t at this
    simpa only [ht,zero_add] using! this
  · have:y.e=p.e+x.e:=(h.H id).trans (p.ctx.ent_prod x.ctx id id)
    rw [this,e];norm_num
end Debit
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
namespace Barrier
def length (t:ℝ) := √(t^2+1)
def fee (t:ℝ):=(1+t/length t)/2
variable {t d:ℝ}
lemma shorter (t:ℝ) : |t| < length t:=by unfold length;(apply Real.lt_sqrt_of_sq_lt;rw [sq_abs];linarith)
lemma floor_one (t:ℝ):1≤length t:=by unfold length;(apply Real.le_sqrt_of_sq_le;nlinarith)
lemma fee_pos:0<fee t:=by
  unfold fee length
  (change 0<(1+t/length t)/2;have l:=floor_one t;field_simp;linarith [abs_lt.mp (shorter t)])
lemma cheap (ht:0<t):fee (-t)≤1/t:=by
  unfold fee length
  rw [neg_sq]
  (have x:=Real.sq_sqrt (show 0≤t^2+1 by positivity);have h : √(t^2+1)≤t+1:=(by apply le_of_sq_le_sq _ (by positivity);nlinarith);have y:=shorter t;unfold length at y;field_simp;nlinarith [abs_lt.mp y,mul_le_mul_of_nonneg_left h ht.le])
private lemma length_dist (hd:0≤d) : |length (t+d) - length t| ≤ d:=by
  have a:=shorter t
  have b:=shorter (t+d)
  unfold length at *
  (have l:=Real.sq_sqrt (show 0≤t^2+1 by positivity);have r:=Real.sq_sqrt (show 0≤(t+d)^2+1 by positivity);have q : √(t^2+1)≤d+√((t+d)^2+1):=(by apply le_of_sq_le_sq _ (by positivity);nlinarith [mul_le_mul_of_nonneg_left (abs_lt.mp b).1.le hd]);have v : √((t+d)^2+1)≤d+√(t^2+1):=(by apply le_of_sq_le_sq _ (by positivity);nlinarith [mul_le_mul_of_nonneg_left (abs_lt.mp a).2.le hd]);rw [abs_le];constructor <;> linarith)
lemma lipschitz (hd:0≤d):fee (t+d)≤fee t+d:=by
  have e:=length_dist (t:=t) hd
  unfold fee
  have h : |t/length t| ≤ 1:=by (rw [abs_div,abs_of_pos (zero_lt_one.trans_le (floor_one t)),div_le_iff₀ (zero_lt_one.trans_le (floor_one t)),one_mul];exact (shorter t).le)
  (have a:=floor_one t;have b:=floor_one (t+d);have c:=mul_le_mul (shorter t).le e (abs_nonneg _) (zero_le_one.trans a);rw [← abs_mul] at c;field_simp;linarith [abs_le.mp c,mul_le_mul_of_nonneg_left b (show 0≤length t*d by positivity)])
lemma both (t:ℝ) (hd:0≤d):fee (t+d)+fee (-t+d)≤1+2*d:=by
  have e:fee t+fee (-t)=1:=by
    unfold fee length
    rw [neg_sq];ring
  linarith [lipschitz (t:=t) hd,lipschitz (t := -t) hd]
lemma flank (l:Line) (t:ℝ) :
    flankFee (l.tilt T t).f (l.tilt T t).v=fee t:=by
  rw [flankFee,WithLp.prod_norm_eq_of_L2]
  change (1+t / √(‖t‖^2 + ‖(1:ℝ)‖^2))/2=fee t
  simp [fee,length]
lemma buy [Angular P] [Finite β] (T:Tripods S)
    (x:Desk P α) (l:Line) (t:ℝ) (f:α→β) :
    ∃ y,Debit x y id (fee t*log (Nat.card β))∧Barrier T y l t f:=by
  obtain ⟨y,k,b⟩:=Debit.flank x _ _ (l.tilt T t).ne f
  rw [flank] at k
  have:=x.nonempty
  refine ⟨y,k.mono (mul_le_mul_of_nonneg_left ?_ fee_pos.le),b⟩
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))
end Barrier
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real
abbrev Pad (r:ℝ):=Set.Icc (-⌊r⌋) ⌊r⌋
namespace Pad
variable {r s g:ℝ} {K:Type} [Field K]
def of (z:ℤ) (h : |(z:ℝ)| ≤ r):Pad r :=
  ⟨z,by constructor <;> (first | exact neg_le.mp (Int.le_floor.mpr (by rw [Int.cast_neg];linarith [abs_le.mp h])) | exact Int.le_floor.mpr (abs_le.mp h).2)⟩
lemma bound (x:Pad r) : |(x.1:ℝ)| ≤ r:=by
  obtain ⟨x,l,u⟩:=x
  (change |(x:ℝ)| ≤ r;have h:=Int.le_floor.mp u;have k:=Int.le_floor.mp (neg_le.mp l);rw [Int.cast_neg] at k;rw [abs_le];constructor <;> linarith)
lemma ne (hr:0≤r):Nonempty (Pad r) :=
  ⟨of 0 (by simpa)⟩
def read (K:Type) [Field K] (x:Pad r):K:=x.1
lemma inj [CharZero K]:Function.Injective (read (r:=r) K) :=
  fun _ _ e=>Subtype.ext (Int.cast_injective e)
def sub (x:Pad r) (y:Pad s):Pad (r+s) :=
  of (x.1 - y.1) (by (rw [Int.cast_sub];exact (abs_sub _ _).trans (add_le_add (bound x) (bound y))))
lemma read_sub (x:Pad r) (y:Pad s) :
    read K (sub x y)=read K x - read K y :=
  Int.cast_sub ..
lemma integer {α:Type} (f:α→Pad (exp g)) :
    Integer g (read K ∘ f) :=
  fun a=>⟨_,rfl,bound (f a)⟩
def price (r:ℝ):=log (Nat.card (Pad r))
lemma price_eq (h:0≤r):price r=log (2*(⌊r⌋:ℝ)+1):=by
  unfold price Pad
  rw [← Finset.coe_Icc,Finset.coe_sort_coe,Nat.card_eq_finsetCard]
  congr 1
  have:=Int.floor_nonneg.mpr h
  (have h:=congrArg (fun x:ℤ=>(x:ℝ)) (Int.card_Icc_of_le (-⌊r⌋) ⌊r⌋ (by omega));push_cast at h;linarith)
lemma nonneg (h:0≤r):0≤price r:=by
  have:=Int.floor_nonneg.mpr h
  rw [price_eq h];exact log_nonneg (by (rify at *; linarith ))
lemma upper (h:1≤g):price (exp g)≤g+2:=by
  rw [price_eq (exp_pos _).le]
  have e:2*(⌊exp g⌋:ℝ)+1≤3*exp g:=by linarith [Real.add_one_le_exp g,Int.floor_le (exp g)]
  (have k:=Int.floor_nonneg.mpr (exp_pos g).le;apply (Real.log_le_iff_le_exp (by positivity)).mpr;rw [Real.exp_add];exact e.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 2]) (Real.exp_pos _).le))
lemma grow (hr:1≤r) (hs:1 ≤ s) :
    price (r+s)≤price s+4*r/s:=by
  rw [price_eq (by positivity),price_eq (by positivity), ← sub_le_iff_le_add',
      ← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  (have a:=Int.floor_le (r+s);have b:=Int.lt_floor_add_one s;have t:s≤2*(⌊s⌋:ℝ)+1:=(by linarith);have k:(0:ℝ)<2*(⌊s⌋:ℝ)+1:=(by linarith);rw [sub_le_iff_le_add,div_le_iff₀ k];linarith [mul_le_mul_of_nonneg_left t (show 0≤4*r/s by positivity),div_mul_cancel₀ (4*r) (show s≠0 by linarith)])
open Barrier
lemma compact_cost (hg:1≤g) :
    fee (-exp (32*g))*price (exp g)≤exp (-g):=by
  refine (mul_le_mul (cheap (exp_pos _)) (upper hg) (nonneg (exp_pos _).le)
    (by positivity)).trans ?_
  (rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _),← Real.exp_add];linarith [Real.add_one_le_exp (-g+32*g)])
lemma split_cost (hg:1≤g) (t:ℝ) :
    -price (exp (8*g)) +
      fee (t+exp (-32*g))*price (exp (8*g)) +
      fee (-t+exp (-32*g))*price (exp g+exp (8*g))≤exp (-g):=by
  let d:=exp (-32*g)
  have extra:=grow (r:=exp g) (s:=exp (8*g)) (by linarith [Real.add_one_le_exp g]) (by linarith [Real.add_one_le_exp (8*g)])
  have miss:2*d*price (exp (8*g))≤exp (-g)/2:=by
    unfold d
    (apply (mul_le_mul_of_nonneg_left (upper (g:=8*g) (by linarith)) (by positivity:0≤2*exp (-32*g))).trans;rw [le_div_iff₀ (by norm_num:(0:ℝ)<2),show 2*exp (-32*g)*(8*g+2)*2=(4*(8*g+2))*exp (-32*g) by ring,neg_mul,Real.exp_neg (32*g),← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← Real.exp_add];have x:=pow_le_pow_left₀ (by linarith:(0:ℝ)≤(-g+32*g)/2+1) (Real.add_one_le_exp ((-g+32*g)/2)) 2;rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*((-g+32*g)/2)= -g+32*g by norm_num <;> ring] at x;nlinarith)
  have sum:=both t (d:=d) (exp_pos _).le
  have le:fee (-t+d)≤2:=by
    have:d≤0.5:=by unfold d;(rw [neg_mul,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)];linarith [Real.add_one_le_exp (32*g)])
    linarith [fee_pos (t:=t+d)]
  have low:2*(4*exp g/exp (8*g))≤exp (-g)/2:=by (rw [← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,← Real.exp_add,le_div_iff₀ (by norm_num:(0:ℝ)<2),show 2*(4*exp g)*2=16*exp g by ring,show -g+8*g=6*g+g by ring,Real.exp_add];have h:16≤exp (6*g):=(by have i:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤3*g+1) (Real.add_one_le_exp (3*g)) 2;rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(3*g)=6*g by norm_num <;> ring] at i;nlinarith);exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  unfold d at *
  have q:=fee_pos (t := -t+exp (-32*g))
  have p:=nonneg (exp_pos (8*g)).le
  linear_combination fee (-t+exp (-32*g))*extra+price (exp (8*g))*sum +
    (4*exp g/exp (8*g))*le+miss+low
end Pad
lemma Integer.pad {K α:Type} [Field K] {x:α→K} {g:ℝ} (h:Integer g x) :
    ∃ f:α→Pad (exp g),x=Pad.read K ∘ f:=by
  choose z e b using h
  exact ⟨fun a=>Pad.of (z a) (b a),funext e⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
def gauge (d:ℝ):Ideal u.A:={
  carrier:={x | ∀ k,W.Deep k d x}
  zero_mem':=fun _=>W.deep_zero
  , add_mem' hx hy k:=(hx k).add (hy k)
  smul_mem' _ _ hx k:=(hx k).mul_left _
}
lemma mem_gauge (d:ℝ) (x:u.A):x∈u.gauge d ↔ ∀ k,W.Deep k d x:=Iff.rfl
lemma gauge_mul (a b:ℝ) :
    u.gauge a*u.gauge b≤u.gauge (a+b) :=
  Ideal.mul_le.mpr (fun _ hx _ hy k=>(hx k).mul (hy k))
lemma gauge_sat (d:ℝ) (x:u.A) (n:ℕ) (hn:0<n)
    (h:(n:u.A)*x∈u.gauge d):x∈u.gauge d:=by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd:p.val ∣ n
    · obtain ⟨m,rfl⟩:=hd
      rw [Nat.cast_mul,mul_assoc] at h
      have hm:=Nat.pos_of_mul_pos_left hn
      exact ih m (by nlinarith [p.property.one_lt]) hm
        (fun k=>W.deep_p_mul.mp (h (k+1)))
    intro k
    have hp:IsCoprime (p.val:u.A) (n:u.A):=by
      simpa using ((p.property.coprime_iff_not_dvd.mpr hd).isCoprime.map
        (Int.castRingHom u.A))
    obtain ⟨a,b,e⟩:=hp.pow_left (m:=k)
    rw [← one_mul x, ← e,add_mul,mul_assoc,mul_assoc]
    exact ((W.deep_of_p_pow_dvd (dvd_mul_right _ x)).mul_left a).add ((h k).mul_left b)
lemma mem_map_iff (I:Ideal u.A) (x:u.B) :
    x∈Ideal.map (Over.ofL K) I ↔ ∀ i,u.coord i x∈I:=by
  constructor
  · intro hx i
    suffices ∀ y,u.coord i (x*y)∈I by simpa using this 1
    change x∈Submodule.span u.B (Over.ofL K '' (I:Set u.A)) at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a,ha,rfl⟩:=h
      intro y
      rw [coord,Over.coord_ofL_mul]
      exact Ideal.mul_mem_right _ _ ha
    | zero=>simp
    | add a b _ _ ha hb =>
      intro y;rw [add_mul,map_add];exact add_mem (ha y) (hb y)
    | smul a x _ h =>
      intro y;rw [smul_eq_mul,mul_comm a,mul_assoc];exact h _
  · intro h
    rw [← Over.expand (RingOfIntegers.basis K) x]
    exact sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h i))
def digit (d:ℝ):u.Channel where
  I:=Ideal.map (Over.ofL K) (u.gauge d)
  stable F U _ x hx:=by
    rw [u.mem_map_iff] at hx ⊢
    intro i
    rw [coord_oe]
    let f:=u.w.M.wact.e F U
    exact fun k=>(hx i k).apply f.toAddMonoidHom (fun t z=>f.map_smul t z)
  sat n hn x hx:=by
    rw [u.mem_map_iff] at hx ⊢
    exact fun i=>u.gauge_sat d _ n hn (by rw [← nsmul_eq_mul, ← map_nsmul];exact hx i)
lemma digit_mem (d:ℝ) (x:u.B) :
    x∈(u.digit d).I ↔ ∀ i k,W.Deep k d (u.coord i x) :=
  u.mem_map_iff _ _
lemma digit_product (a b:ℝ) :
    (u.digit a).port.Product (u.digit b).port (u.digit (a+b)).port:=by
  apply Channel.product
  change Ideal.map _ _*Ideal.map _ _≤_
  rw [← Ideal.map_mul]
  exact Ideal.map_mono (u.gauge_mul ..)
lemma digit_nonpos {a:ℝ} (ha:a≤0) (x):(u.digit a).port x:=by
  refine Channel.full _ (top_unique ?_) x
  intro y _
  exact (u.digit_mem ..).mpr (fun _ _=>W.deep_nonpos ha)
def depth (a:ℝ) :=
  Stage.Port.meet (fun b:Set.Iio a=>(u.digit b).port)
lemma depth_all (a):(u.depth a).All :=
  fun l _ hx t b=>(u.digit b).all l (hx b) t
lemma depth_ideal (a):(u.depth a).Ideal :=
  fun _ hx y b=>(u.digit b).ideal (hx b) y
lemma depth_stable (a):(u.depth a).Stable :=
  fun F U hu x hx b=>(u.digit b).port_stable F U hu x (hx b)
lemma depth_mono {a b} (h:a≤b):u.depth b≤u.depth a :=
  fun _ hx c=>hx ⟨c,lt_of_lt_of_le c.property h⟩
lemma depth_product (a b) :
    (u.depth a).Product (u.depth b) (u.depth (a+b)):=by
  rintro x y hx hy ⟨c,hc:c<a+b⟩
  obtain ⟨d,hd,hd'⟩:=exists_between (show c-b<a by linarith)
  simpa using u.digit_product d (c-d) (hx ⟨_,hd'⟩) (hy ⟨_,show c-d<b by linarith⟩)
lemma depth_zero (x):u.depth 0 x :=
  fun b=>u.digit_nonpos (show b.val<0 from b.property).le x
def depthTrack (d fee:ℝ):u.R.Track where
  port k r:=u.depth (r*d - k*fee)
  free:=by simpa using u.depth_zero
  all _ _:=u.depth_all _
  scalar _ _:=(u.depth_ideal _).scalar
  prod _ _ _ _:=by
    rw [Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
    exact u.depth_product ..
def Paid (d:ℝ) (x:α→𝓞 K) :=
  ∀ o:u.R.Point,u.depth (o.r*d) (o.e (u.hear x))
lemma paid_hit (d:ℝ) (x:α→𝓞 K) :
    u.Paid d x ↔
      ∀ i l,u.w.Hit l 0 d (fun a=>coeff i (x a)):=by
  constructor
  · intro hp i l V hV s a ha
    have pos:PosBand V:=by
      obtain ⟨_,_,h,t⟩:=l.pos
      exact ⟨_,_,h,s.trans t⟩
    have e:u.depth a (u.R.p.e l.F V (u.hear x)) :=
      (u.depth_stable a).cell hV pos
        (isClosed_le (continuous_const (y:=a)) (continuous_id'.mul continuous_const))
        (fun q hq=>by simpa using ha q hq)
        (fun o ho=>u.depth_mono ho (hp o))
    apply W.deep_of_lt
    intro b hb
    have h:=((u.digit b).at_hear l.F V x).mp (e ⟨b,hb⟩)
    have g:=(u.digit_mem _ _).mp h i l.k
    rw [coord_recd] at g
    exact g
  · rintro h o ⟨a,ha⟩
    have op:IsOpen {r | a<r*d} :=
      isOpen_lt continuous_const (continuous_id'.mul continuous_const)
    obtain ⟨b,lo,hi,hb⟩:=reserve_band o.pos op ha
    let F:Frame S:=Classical.ofNonempty
    have e:(u.digit a).port (u.R.p.e F (F.slab b) (u.hear x)):=by
      rw [Channel.at_hear,digit_mem]
      intro i k
      rw [coord_recd]
      exact h i ⟨F,_,F.slab_cell b,Stage.slab_pos .., k⟩
        _ (F.slab_cell b) Set.Subset.rfl a
        (fun q hq=>by rw [zero_add];exact (show a<q.fst*d from hb hq).le)
    exact e.of_band o lo hi
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
lemma alphabet_cap [Finite A] [Finite α] [Nonempty α] (f:α→A) :
    Config.rangeLog f≤log (Nat.card A) :=
  log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=(· ∈ Set.range f))))
lemma H_cap [Laws P] [Finite A] (x:Desk P α) (f:α→A) :
    x.H f≤log (Nat.card A) :=
  have:=x.finite
  have:=x.nonempty
  x.H_le f |>.trans (alphabet_cap _)
variable {N:Type}
lemma H_support [Laws P] [Fintype N] (x:Desk P α) (f:α→N→A) (s:Finset A)
    (h:∀ a i,f a i∈s) :
    x.H f≤Fintype.card N*log s.card:=by
  classical
  let g (a:α) (i) : ↥s:=⟨f a i,h a i⟩
  have cut:x.H f≤x.H g :=
    x.ctx.ent_comp_le (fun (v:N → ↥s) i=>(v i).val) g
  apply (cut.trans (H_cap _ _)).trans_eq
  simp [Nat.card_eq_fintype_card,log_pow]
variable {K:Type} [Field K] [NumberField K]
def Cubic (v:ℝ) (X:α→N→𝓞 K):=∀ a i,Encoder.Cube v (X a i)
lemma deg_one (K:Type) [Field K] [NumberField K]:(1:ℝ)≤finrank ℚ K :=
  by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
lemma lane_pos (N:Type) [Fintype N] [Nonempty N] :
    (0:ℝ)<Fintype.card N:=by positivity
def chest (K:Type) [Field K] [NumberField K] (w:ℝ) :=
  HR.ball (K:=K) 0 (exp w)
variable {u v w:ℝ}
lemma mem_chest {a:𝓞 K}:a∈chest K w↔Encoder.Cube w a:=by
  simp [chest,HR.mem_ball,Encoder.Cube]
lemma chest_exp (h:4*HR.rad K≤exp w) :
    (chest K w).Nonempty ∧
    |log (chest K w).card - ((Module.finrank ℚ K:ℕ):ℝ)*(w - rdLog K/2)| ≤
      ((Module.finrank ℚ K:ℕ):ℝ)*(4*HR.rad K/exp w) :=
  HR.ball_exp 0 w h
namespace Cubic
variable {X:α→N→𝓞 K} {Y:β→N→𝓞 K}
section
omit [NumberField K]
lemma comp (h:Cubic w X) (f:β→α):Cubic w (X ∘ f) :=
  fun _=>h _
lemma neg (h:Cubic w X):Cubic w (-X):=by
  intro a i σ
  simpa using h a i σ
lemma add {Y:α→N→𝓞 K} (x:Cubic u X) (y:Cubic v Y)
    (h:exp u+exp v≤exp w):Cubic w (X+Y):=by
  intro a i σ
  rw [Pi.add_apply,Pi.add_apply,map_add]
  (rw [abs_le];constructor <;>linarith [abs_le.mp (x a i σ),abs_le.mp (y a i σ)])
lemma joined (x:Cubic u X) (y:Cubic v Y)
    (h:exp u+exp v≤exp w):Cubic w (join X Y) :=
  (x.comp Prod.fst).add (y.comp Prod.snd) h
end
lemma cap [Fintype N] [Laws P] (x:Cubic w X) (d:Desk P α)
    (h:4*HR.rad K≤exp w) :
    d.H X≤(Fintype.card N:ℝ)*(((Module.finrank ℚ K:ℕ):ℝ)*(w - rdLog K/2+4*HR.rad K/exp w)):=by
  refine (H_support d X (chest K w) (fun a i=>mem_chest.mpr (x a i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [abs_le.mp (chest_exp h).2]
end Cubic
variable (P) (N) [Fintype N] [Laws P]
omit [NumberField K] in
lemma full (s:Finset (𝓞 K)) (ne:s.Nonempty) :
    ∃ x:Batch.On P K N,(∀ a i,x.signal a i∈s) ∧
      x.desk.e=(Fintype.card N:ℝ)*log s.card∧x.desk.ht=0:=by
  classical
  have:Nonempty ↥s:=ne.to_subtype
  obtain ⟨x,e,h⟩:=Grading.fresh (P:=P) (N → ↥s)
  refine ⟨⟨_,x,fun f i=>(f i).val,
    fun _ _ eq=>funext (fun i=>Subtype.ext (congrFun eq i))⟩,fun f i=>(f i).property,?_,h⟩
  change x.e=_
  simp [e,Nat.card_eq_fintype_card,log_pow]
lemma full_cube (h:4*HR.rad K≤exp w) :
    ∃ x:Batch.On P K N,Cubic w x.signal ∧
      x.desk.e=(Fintype.card N:ℝ)*log (chest K w).card∧x.desk.ht=0:=by
  obtain ⟨x,c,e⟩:=full P N _ (chest_exp h).1
  exact ⟨x,fun a i=>mem_chest.mp (c a i),e⟩
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def Mark (ι:K →+* F) (b:Band) (m:ℕ) (x:Desk P α) (X:α→N→𝓞 K) :=
  ∀ i,PowerTag ι b m x (fun a=>X a i)
def Sealed (ι:K →+* F) (b:Band) (m:ℕ) (w:ℝ) (x:Batch P K) :=
  Mark ι b m x.desk x.signal∧Cubic w x.signal
variable {ι:K →+* F} {b:Band} {m:ℕ} {v w:ℝ}
namespace Mark
variable {x:Desk P α} {X:α→N→𝓞 K}
lemma add (h:Mark ι b m x X) {Y} (g:Mark ι b m x Y) :
    Mark ι b m x (X+Y):=fun i=>(h i).add (g i)
lemma sub (h:Mark ι b m x X) {Y} (g:Mark ι b m x Y) :
    Mark ι b m x (X - Y):=fun i=>(h i).sub (g i)
lemma blank (h:x.Vanish X):Mark ι b m x X :=
  fun i=>(h.comp (fun f=>f i)).powerTag
lemma narrow (h:Mark ι b m x X) {c:Band} (sub:c ⊆ b) :
    Mark ι c m x X:=fun i=>(h i).narrow sub
variable [Spectrum.WAPI] [IsGalois ℚ K]
lemma holds (h:Mark ι b m x X) {y:Desk P β} {p} (e:Holds x y p) :
    Mark ι b m y (X ∘ p) :=
  fun i=>(h i).carry (e.signal _)
variable [Laws P]
lemma joined {y:Desk P β} {Y} (h:Mark ι b m x X) (g:Mark ι b m y Y) :
    Mark ι b m (x.pair y) (join X Y) :=
  (h.holds (Holds.fst x y)).add (g.holds (Holds.snd x y))
variable [Fintype N] [Nonempty N]
lemma image (h:Mark ι b m x X) (c:Cubic w X) :
    ∃ y:Batch P K,Sealed ι b m w y∧(Fintype.card N:ℝ)*y.e=x.H X∧(Fintype.card N:ℝ)*y.h≤x.ht:=by
  obtain ⟨y,o,_⟩:=x.image_batch X
  exact ⟨y.batch,⟨o.tagged h,o.cube c⟩,by rw [o.e,mul_div_cancel₀ _ (lane_pos N).ne'],by linarith [(le_div_iff₀ (show 0<(Fintype.card N:ℝ) from lane_pos N)).mp o.h]⟩
omit [Laws P] in
lemma batch (h:Mark ι b m x X) (c:Cubic w X) (r:Reveal x X)
    {ε:ℝ} (p:0<ε) :
    ∃ y:Batch P K,Sealed ι b m w y∧(Fintype.card N:ℝ)*y.e=x.H X∧(Fintype.card N:ℝ)*y.h≤r.r+ε:=by
  obtain ⟨y,o⟩:=r.out (ε/(Fintype.card N:ℝ)) (by positivity)
  exact ⟨y,⟨o.tagged h,o.cube c⟩,by rw [o.e,mul_div_cancel₀ _ (lane_pos N).ne'],by (have q:=lane_pos N;have k:=o.h;field_simp at k;linarith)⟩
lemma harvest [Harvest P] (h:Mark ι b m x X) (r:Reveal x X) :
    ((m:ℝ)*b.mu/((Module.finrank ℚ K:ℕ):ℝ))*x.H X≤r.r:=by
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨y,o⟩:=r.out (ε/(Fintype.card N:ℝ)) (by positivity)
  have e:=(o.tagged h).harvest
  rw [Batch.excess,o.e,mul_div_assoc'] at e
  (have q:=lane_pos N;have h:= o.h;field_simp at h e;rw [div_mul_eq_mul_div];linarith)
end Mark
namespace Sealed
variable {x:Batch P K} (h:Sealed ι b m w x)
include h
lemma marked:Mark ι b m x.desk x.signal:=h.1
lemma cubic:Cubic w x.signal:=h.2
lemma tagged:x.Tagged ι b m:=h.1
lemma cube:x.Cube w:=h.2
lemma narrow {c:Band} (sub:c ⊆ b):Sealed ι c m w x :=
  ⟨h.marked.narrow sub,h.2⟩
lemma copy [Spectrum.WAPI] [IsGalois ℚ K] {y} (c:x.Copy y):Sealed ι b m w y :=
  ⟨c.tagged h.1,c.cube h.2⟩
lemma harvest [Laws P] [Harvest P] [IsGalois ℚ K] :
    0≤x.excess b m:=h.tagged.harvest
end Sealed
omit [NumberField K] in
lemma lane_e (x:Batch P K):(Fintype.card x.I:ℝ)*x.e=x.desk.e :=
  mul_div_cancel₀ _ x.N_pos.ne'
omit [NumberField K] in
lemma lane_h (x:Batch P K):(Fintype.card x.I:ℝ)*x.h=x.desk.ht :=
  mul_div_cancel₀ _ x.N_pos.ne'
lemma lane_excess (x:Batch P K) :
    (Fintype.card x.I:ℝ)*x.excess b m=x.desk.ht - ((m:ℝ)*b.mu/((Module.finrank ℚ K:ℕ):ℝ))*x.desk.e:=by
  rw [Batch.excess,mul_sub,lane_h,mul_left_comm,lane_e]
lemma copy_excess {x y:Batch P K} (c:x.Copy y):y.excess b m≤x.excess b m:=by
  rw [Batch.excess,Batch.excess,c.e]
  exact sub_le_sub c.h le_rfl
variable [Fintype N] [Nonempty N]
omit [NumberField K] in
lemma lanes_e (x:Batch.On P K N):(Fintype.card N:ℝ)*x.batch.e=x.desk.e:=lane_e x.batch
omit [NumberField K] in
lemma lanes_h (x:Batch.On P K N):(Fintype.card N:ℝ)*x.batch.h=x.desk.ht:=lane_h x.batch
lemma lanes_excess (x:Batch.On P K N) :
    (Fintype.card N:ℝ)*x.batch.excess b m=x.desk.ht - ((m:ℝ)*b.mu/((Module.finrank ℚ K:ℕ):ℝ))*x.desk.e :=
  lane_excess x.batch
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Wing where
  b:Band
  m:ℕ
  L:ℕ
  a:ℝ
  scale:Encoder.Scale m L a
  fit:Encoder.Fit a b
variable (t:Wing)
def Wing.high:=t.b.scale t.L
def Wing.p:=t.a*t.b.mu
def Wing.q:=Encoder.rate t.m t.L t.a t.b
lemma mL:(1:ℝ)≤t.m∧(t.m:ℝ)≤t.L∧(t.L:ℝ)≤2*t.m:=by
  have h:=t.scale
  exact ⟨by exact_mod_cast h.pos,by exact_mod_cast h.lower,by exact_mod_cast h.upper⟩
lemma Lm:(t.m:ℝ)≤t.L:=(mL t).2.1
lemma span:0<t.a∧t.a/2≤t.b.a∧t.b.b≤2*t.a∧t.b.b≤(17/10)*t.b.a :=
  ⟨t.scale.freq,t.fit.lower,t.fit.upper,t.fit.ratio⟩
instance:NeZero t.L:=⟨by (have h:1≤t.L:=(by exact_mod_cast ((mL t).1.trans (Lm t)));exact Nat.ne_of_gt h)⟩
lemma band_ell (b:Band):b.a*b.mu≤b.ell∧b.ell≤b.b*b.mu:=by
  unfold Band.mu Band.ell
  constructor <;> (have ha:=b.pos;have hb:=b.pos.trans b.lt;have x:=Real.log_le_sub_one_of_pos (div_pos ha hb);have y:=Real.log_le_sub_one_of_pos (div_pos hb ha);rw [Real.log_div ha.ne' hb.ne'] at x;rw [Real.log_div hb.ne' ha.ne'] at y ⊢; simp only [mul_sub,mul_inv_cancel₀ ha.ne',mul_inv_cancel₀ hb.ne'];simp only [div_eq_mul_inv] at x y;linarith)
lemma price:0<t.p∧t.p≤2∧t.p≤2*t.b.ell∧t.b.ell≤2*t.p:=by
  have e:t.b.ell≤1:=by
    unfold Band.ell;(have h:=(span t).2.2.2;have ha:=t.b.pos;have hb:=ha.trans t.b.lt;have u:t.b.b/t.b.a≤17/10:=(div_le_iff₀ ha).mpr h;linarith [Real.log_le_sub_one_of_pos (div_pos hb ha)])
  unfold Wing.p
  refine ⟨by exact mul_pos (span t).1 t.b.mu_pos,?_,?_,?_⟩ <;>
    (have h₁:=mul_le_mul_of_nonneg_right (span t).2.1 t.b.mu_pos.le;have h₂:=mul_le_mul_of_nonneg_right (span t).2.2.1 t.b.mu_pos.le;linarith [band_ell t.b])
lemma rate:0<t.q∧t.q≤t.p:=by
  change 0<(t.m:ℝ)/t.L*t.p∧(t.m:ℝ)/t.L*t.p≤t.p
  constructor <;> (have hm:(0:ℝ)<t.m:=zero_lt_one.trans_le (mL t).1;have hL:=hm.trans_le (Lm t);first | exact mul_pos (div_pos hm hL) (price t).1 | exact mul_le_of_le_one_left (price t).1.le ((div_le_one hL).mpr (Lm t)))
namespace Wing
lemma q_eq:t.q=t.m/(t.L:ℝ)*t.p:=rfl
lemma high_a:t.high.a=t.L*t.b.a:=Band.a_scale _ (by exact zero_lt_one.trans_le ((mL t).1.trans (Lm t)))
lemma high_b:t.high.b=t.L*t.b.b:=Band.b_scale _ (by exact zero_lt_one.trans_le ((mL t).1.trans (Lm t)))
lemma high_mu:t.high.mu=t.b.mu/t.L:=Band.mu_scale _ (by exact zero_lt_one.trans_le ((mL t).1.trans (Lm t)))
lemma high_ell:t.high.ell=t.b.ell:=Band.ell_scale _ (by exact zero_lt_one.trans_le ((mL t).1.trans (Lm t)))
lemma high_ratio:t.high.b≤2*t.high.a:=by
  rw [high_b,high_a]
  (rw [← mul_assoc,mul_comm 2,mul_assoc];exact mul_le_mul_of_nonneg_left (show t.b.b≤2*t.b.a by linarith [(span t).2.2.2,t.b.pos]) (Nat.cast_nonneg _))
lemma payment:t.a*(t.m*t.high.mu)=t.q:=by rw [q_eq,p,high_mu];ring
def low:Wing :=
  ⟨t.b,1,1,t.a,⟨by decide,⟨0,rfl⟩,le_rfl,by decide,t.scale.freq⟩,t.fit⟩
lemma low_p:t.low.p=t.p:=rfl
lemma low_q:t.low.q=t.p:=by rw [q_eq,low_p];simp [low]
lemma low_high:t.low.high=t.b:=by simp [high,low]
end Wing
structure Kite where
  base:Wing
  left:base.b.a=base.a
  short:base.b.b≤(3/2)*base.a
  r:ℝ
  small:0<r∧r≤base.p/10000
variable (k:Kite)
lemma Kite.price:k.base.p≤1:=by
  rw [Wing.p,Band.mu,k.left]
  (have ha:=(span k.base).1;have hb:=k.base.b.pos.trans k.base.b.lt;rw [mul_sub,mul_inv_cancel₀ ha.ne'];exact sub_le_self _ (mul_nonneg ha.le (inv_nonneg.mpr hb.le)))
lemma spread:0<k.r∧k.r≤k.base.p/10000∧k.base.p≤1 :=
  ⟨k.small.1,k.small.2,k.price⟩
namespace Kite
def drift (u:ℝ):=k.base.a*(k.r*min (max u 0) 2)
lemma slow (u):0≤k.drift u∧k.drift u≤k.base.a/1000:=by
  have h:0 ≤ min (max u 0) 2∧min (max u 0) 2≤2:=by
    constructor <;> (first | exact le_min (le_max_right _ _) (by norm_num) | exact min_le_right _ _)
  unfold drift;generalize min (max u 0) 2=y at *
  constructor <;> (have hr:=(spread k).1;have ha:=(span k.base).1;have hy:k.r*y≤1/1000:=(by have u:=mul_le_mul_of_nonneg_left h.2 hr.le;linarith [(spread k).2.1,(spread k).2.2]);first | exact mul_nonneg ha.le (mul_nonneg hr.le h.1) | linarith [mul_le_mul_of_nonneg_left hy ha.le])
def band (u:ℝ):Band :=
  ⟨k.base.a - k.drift u,k.base.b.b+k.drift u,
    by linarith [(k.slow u).2,(span k.base).1],by linarith [(k.slow u).1,k.left,k.base.b.lt]⟩
def wing (u:ℝ):Wing :=
  { k.base with
    b:=k.band u
    fit:=by
      constructor <;> dsimp only [band] <;> linarith [(k.slow u).2,k.short,(span k.base).1] }
lemma endpoints (u) :
    (k.wing u).b.a=k.base.b.a - k.drift u ∧
    (k.wing u).b.b=k.base.b.b+k.drift u:=⟨by rw [k.left];rfl,rfl⟩
lemma drift_eq {u} (h:u∈Set.Icc (0:ℝ) 2) :
    k.drift u=k.base.a*(k.r*u):=by
  rw [drift,max_eq_left h.1,min_eq_left h.2]
lemma start:k.wing 0=k.base:=by
  have e:k.band 0=k.base.b:=by
    apply Band.ext <;> simp [band,k.left,drift]
  unfold wing
  apply Wing.mk.injEq .. |>.mpr
  simp [e]
lemma inside (u):k.base.b ⊆ (k.wing u).b :=
  Band.subset_iff.mpr (by rw [(k.endpoints _).1,(k.endpoints _).2]
                          exact ⟨sub_le_self _ (k.slow u).1,le_add_of_nonneg_right (k.slow u).1⟩)
lemma high (u):k.base.high ⊆ (k.wing u).high:=by
  obtain ⟨l,r⟩:=Band.subset_iff.mp (k.inside u)
  rw [Band.subset_iff,Wing.high_a,Wing.high_b,Wing.high_a,Wing.high_b]
  exact ⟨mul_le_mul_of_nonneg_left l (by positivity),mul_le_mul_of_nonneg_left r (by positivity)⟩
lemma a (u):(k.wing u).a=k.base.a:=rfl
lemma m (u):(k.wing u).m=k.base.m:=rfl
lemma L (u):(k.wing u).L=k.base.L:=rfl
lemma gap {u v} (lo:0≤u) (mid:u≤v) (hi:v≤2) :
    (k.wing v).b.a+(k.r*(v-u))*k.base.a=(k.wing u).b.a ∧
    (k.wing u).b.b+(k.r*(v-u))*k.base.a=(k.wing v).b.b:=by
  rw [(k.endpoints v).1,(k.endpoints v).2,(k.endpoints u).1,(k.endpoints u).2,
    k.drift_eq ⟨lo.trans mid,hi⟩,k.drift_eq ⟨lo,mid.trans hi⟩]
  constructor <;> ring
private lemma tick {a x y d:ℝ} (p:0<a) (h:a/2≤x)
    (e:x+d*a=y) (q:0≤d) :
    0≤a*(x⁻¹-y⁻¹)∧a*(x⁻¹-y⁻¹)≤4*d:=by
  have xp:0<x:=by linarith
  have yp:0<y:=by linarith [mul_nonneg q p.le]
  rw [inv_sub_inv xp.ne' yp.ne',show y-x=d*a by linarith]
  constructor <;> (first | positivity | (have hxy:a*a≤4*x*y:=(by have hy:a/2≤y:=(by linarith [mul_nonneg q p.le]);linarith [mul_le_mul h hy (by positivity) xp.le]);field_simp;linarith [mul_le_mul_of_nonneg_right hxy q]))
lemma increase {u v} (lo:0≤u) (mid:u≤v) (hi:v≤2) :
    0≤(k.wing v).p - (k.wing u).p ∧
    (k.wing v).p - (k.wing u).p≤8*k.r*(v-u):=by
  rw [Wing.p,Wing.p,k.a,k.a,Band.mu,Band.mu]
  obtain ⟨i,j⟩:=k.gap lo mid hi
  have p:=k.base.scale.freq
  have q:0≤k.r*(v-u):=by exact mul_nonneg k.small.1.le (sub_nonneg.mpr mid)
  have l:=tick p (k.wing v).fit.lower i q
  have r:=tick p ((k.wing u).fit.lower.trans (k.wing u).b.lt.le) j q
  constructor <;> linarith [l,r]
lemma bounds {u} (h:u∈Set.Icc (0:ℝ) 2) :
    k.base.p≤(k.wing u).p ∧
    (k.wing u).p≤k.base.p+16*k.r:=by
  have i:=k.increase le_rfl h.1 h.2
  rw [k.start] at i
  constructor <;> linarith [mul_le_mul_of_nonneg_left h.2 k.small.1.le]
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Cashbox
variable {k:ℕ}
section
omit [NumberField K]
def roll (n:ℕ) (f:Fin k→𝓞 K):ℕ→𝓞 K
  | 0=>0
  | i+1=>roll n f i*n+if h:i<k then f ⟨i,h⟩ else 0
lemma step (n) (f:Fin k→𝓞 K) {i:ℕ} (h:i<k) :
    roll n f (i+1)=roll n f i*n+f ⟨i,h⟩:=by rw [roll,dite_eq_left h]
lemma har_step (n) (f:Fin k→𝓞 K) {i} (h:i<k) (σ:Arch K) :
    har σ (roll n f (i+1))=n*har σ (roll n f i)+har σ (f ⟨i,h⟩):=by
  rw [step _ _ h,map_add,←nsmul_eq_mul',map_nsmul,nsmul_eq_mul]
end
def mirror (n k i:ℕ) (a:𝓞 K) (σ:Arch K):ℝ :=
  (har σ a/(n:ℝ)^k)*(n:ℝ)^i
def digit (n:ℕ) (f:Fin k→𝓞 K) (i:Fin k) :=
  roll n f i - HR.approx (mirror n k i (roll n f k))
lemma decode {n} {f g:Fin k→𝓞 K}
    (e:roll n f k=roll n g k) (d:∀ i,digit n f i=digit n g i) :
    f=g:=by
  have r (j) (h:j≤k):roll n f j=roll n g j:=by
    rcases h.eq_or_lt with rfl | l
    · exact e
    simpa [digit,e] using d ⟨j,l⟩
  funext i
  have h:=r (i.val+1) i.isLt
  rw [step _ _ i.isLt,step _ _ i.isLt,r i i.isLt.le] at h
  exact add_left_cancel h
section Bounds
variable {n:ℕ} (p:2≤n) {f:Fin k→𝓞 K} {w:ℝ}
         (h:∀ i,Encoder.Cube w (f i))
include p h
omit [NumberField K] in
lemma close {i} (le:i≤k) (σ:Arch K) :
    |har σ (roll n f i) - mirror n k i (roll n f k) σ| ≤ exp w/(n-1)/2:=by
  induction le using Nat.decreasingInduction with
  | self =>
    have nz:(n:ℝ)^k≠0:=by positivity
    rw [mirror,div_mul_cancel₀ _ nz]
    (rw [sub_self,abs_zero];have u:(2:ℝ)≤n:=(by exact_mod_cast p);have x:0<(n:ℝ)-1:=(by linarith);positivity)
  | @of_succ i lt ih =>
    have s:mirror n k (i+1) (roll n f k) σ=n*mirror n k i (roll n f k) σ:=by
      unfold mirror;rw [pow_succ];ring
    rw [har_step _ _ lt,s] at ih
    (have u:(2:ℝ)≤n:=(by exact_mod_cast p);have x:0<(n:ℝ)-1:=(by linarith);have hx:(0:ℝ)<n:=(by linarith);have e:=div_mul_cancel₀ (exp w) x.ne';rw [abs_le];constructor <;> apply le_of_mul_le_mul_left _ hx <;> linarith [abs_le.mp ih,abs_le.mp (h ⟨i,lt⟩ σ)])
omit [NumberField K] in
lemma last:Encoder.Cube (w+k*log n) (roll n f k):=by
  intro σ
  have i:=close p h (Nat.zero_le _) σ
  rw [roll,map_zero,mirror,pow_zero,mul_one] at i
  rw [exp_add,exp_nat_mul,exp_log (by positivity)]
  (have u:(2:ℝ)≤n:=(by exact_mod_cast p);have v:0<(n:ℝ)^k:=(by positivity);rw [zero_sub,abs_neg,abs_div,abs_of_pos v] at i;rw [mul_div_right_comm];exact (div_le_iff₀ v).mp (i.trans (div_le_div_of_nonneg_right (div_le_self (Real.exp_pos _).le (by linarith)) (by norm_num))))
lemma smaller {v:ℝ} (e:exp w/(n-1)+2*HR.rad K≤exp v) (i:Fin k) :
    Encoder.Cube v (digit n f i):=by
  intro σ
  rw [digit,map_sub]
  (rw [abs_le];constructor <;>linarith [abs_le.mp (close p h i.isLt.le σ),abs_le.mp (HR.approx_close (mirror n k i (roll n f k)) σ)])
end Bounds
variable {ι:K →+* F} {b:Band} {m:ℕ} {x:Desk P α} {f:α→Fin k→𝓞 K}
lemma tag_roll (h:Mark ι b m x f) (n i) :
    PowerTag ι b m x (fun a=>roll n (f a) i):=by
  induction i with
  | zero=>simpa [roll] using (PowerTag.const x (0:𝓞 K))
  | succ i ih =>
    by_cases e:i<k
    · simp_rw [step _ _ e]
      exact (ih.mul_const n).add (h ⟨i,e⟩)
    · simp_rw [roll,dite_eq_right e,add_zero]
      exact ih.mul_const n
lemma tag_digit (h:Mark ι b m x f) {n:ℕ}
    (v:x.Vanish (fun a=>roll n (f a) k)) :
    Mark ι b m x (fun a=>digit n (f a)) :=
  fun i=>(tag_roll h n i).sub
    (v.comp (fun z=>HR.approx (mirror n k i z))).powerTag
end Cashbox
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable {I:Type} [Laws P]
lemma joint_cap [Fintype I] (x:Desk P α) (f:I→α→A) :
    x.H (fun a i=>f i a) ≤ ∑ i,x.H (f i):=by
  have h:=cold_sum x 0 Finset.univ (d:=fun _=>1) (fun _=>zero_le_one) f
  simp only [zero_add,cold_zero,one_mul] at h
  change cold x (Test.exact 1 _)≤_
  apply le_trans _ h
  refine cold_mono x (Test.exact_le.mpr fun _ _ t=>funext fun i => ?_)
  exact t.eq (Test.le_sum (T:=fun j=>Test.exact 1 (f j)) (Finset.mem_univ i))
variable [Spectrum.WAPI] [IsGalois ℚ K]
open NumberField
lemma dock (ι:K →+* F) (x:Desk P α) (t:Finset I)
    (f:I→α→𝓞 K) (b:I→Band) :
    ∃ y:Desk P α,y.Dom id x id∧x.Carries id y id ∧
      x.e≤y.e + ∑ i∈t,(b i).ell ∧
      ∀ i∈t,PowerTag ι (b i) 1 y (f i):=by
  classical
  induction t using Finset.induction_on with
  | empty=>exact ⟨x,.refl _ _,.refl _ _,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨y,d,c,e,m⟩:=ih
    obtain ⟨z,h⟩:=Sensors.sensor y (b i) (RingOfIntegers.mapRingHom ι ∘ f i)
    refine ⟨z,h.dom.trans d,c.trans h.carry,?_,?_⟩
    · rw [Finset.sum_insert hi,←add_assoc];linarith [e,h.loss]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|in_t
      · exact PowerTag.one_iff.mpr h.tag
      exact (m j in_t).carry (h.carry.comp (f j))
lemma land [Fintype N] (ι:K →+* F) (x:Desk P α) (t:Finset I)
    (f:I→α→N→𝓞 K) (b:I→Band) (r:∀ i,(b i).b≤2*(b i).a)
    {ε:ℝ} (p:0<ε) :
    ∃ (c:I→Band) (y:Desk P α),(∀ i,b i ⊆ c i∧2*(c i).a<(c i).b) ∧
      y.Dom id x id∧x.Carries id y id ∧
      x.e≤y.e+(Fintype.card N:ℝ)*(t.card*log 2+ε) ∧
      ∀ i∈t,Mark ι (c i) 1 y (f i):=by
  let δ:=ε/(t.card+1:ℝ)
  have q:0<δ:=by unfold δ;positivity
  have big (a:ℝ) (h:0<a):2*a<2*a*exp δ:=by exact lt_mul_of_one_lt_right (by positivity) (Real.one_lt_exp_iff.mpr q)
  let c:I→Band:=fun i=>⟨(b i).a,2*(b i).a*exp δ,(b i).pos,
    (lt_of_lt_of_le ((b i).lt) (r i)).trans (big _ (b i).pos)⟩
  have w (i):(c i).ell=log 2+δ:=by
    simp only [Band.ell,c];(have h:=(b i).pos;rw [mul_right_comm,mul_div_cancel_right₀ _ h.ne',Real.log_mul (by norm_num) (Real.exp_pos δ).ne',Real.log_exp])
  obtain ⟨y,d,e,h,m⟩:=dock ι x (t ×ˢ (Finset.univ:Finset N))
    (fun j a=>f j.1 a j.2) (fun j=>c j.1)
  refine ⟨c,y,?_,d,e,h.trans ?_,fun i hi l =>
    m (i,l) (Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩)⟩
  · exact fun i=>⟨Band.subset_iff.mpr ⟨le_rfl,(r i).trans (big _ (b i).pos).le⟩,
      big _ (b i).pos⟩
  · simp only [w,Finset.sum_const,Finset.card_product,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
    have lo:t.card*δ≤ε:=by (unfold δ;field_simp;linarith)
    nlinarith
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
