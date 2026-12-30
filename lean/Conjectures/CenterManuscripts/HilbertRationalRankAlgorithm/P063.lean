import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P020
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P024
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P027
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P029
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P054
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P060
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P062
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
open Test
def score (s:Site w B):ℕ→ℝ :=
  Function.extend code (result s (.refl _)) (fun _=>0)
lemma score_code (s:Site w B) (x:Test V) :
    score s x.code=x.result s (.refl _) :=
  code_injective.extend_apply ..
lemma score_default (s:Site w B) {n} (hn:n∉Set.range (code (V:=V))) :
    score s n=0 :=
  Function.extend_apply' _ _ _ hn
lemma score_transfer {v} {t:Site w B} (f:Transfer ultra v t) (n) :
    Tendsto (fun i=>score (v i) n) ultra (𝓝 (score t n)):=by
  by_cases h:n∈Set.range (code (V:=V))
  · obtain ⟨x,rfl⟩:=h
    simp only [score_code]
    exact result_transfer f _ x
  · simp only [score_default _ h]
    exact tendsto_const_nhds
variable {s:Site w B} {t:Bool→Site w B} {l:s.X} {H:s.L}
variable (f:Comparison s t l H) (e:ℕ ↪ ℕ)
structure Match (x:Test V):Prop where
  res (i):x.result (t i) (.refl _)=x.result s e
  trace (i):len (x.eval (t i) (.refl _))=len (x.eval s e)
  map (i):f.g i (x.eval s e)=x.eval (t i) (.refl _)
private lemma match_normal (x:Test V)
    (trace:∀ (u:Site w B) d,x.result u d=len (x.eval u d))
    (max:∀ i,x.result (t i) (.refl _)≤x.result s e)
    (le:∀ i,f.g i (x.eval s e)≤x.eval (t i) (.refl _)):Match f e x:=by
  simp only [trace] at max
  have h:=f.match_len le max
  exact ⟨fun i=>by rw [trace,trace,(h i).1],fun i=>(h i).1,fun i=>(h i).2⟩
variable (down:∀ i,Before (score (t i)) (score s))
include down
private lemma max_of_match (x:Test V) (ih:∀ y:Test V,y.code<x.code→Match f e y)
    (i):x.result (t i) (.refl _)≤x.result s e:=by
  rw [← x.result_rename s e, ← score_code, ← score_code]
  refine down i x.code fun k hk => ?_
  by_cases h:k∈Set.range (code (V:=V))
  · obtain ⟨y,rfl⟩:=h
    rw [score_code,score_code,(ih y hk).res,y.result_rename s e]
  · rw [score_default _ h,score_default _ h]
lemma match_test (x:Test V)
    (nn:∀ q,(atom q).code≤x.code→0≤f.surplus e (question q)) :
    Match f e x:=by
  induction x using (measure (code (V:=V))).wf.induction with
  | h x ih =>
    have previous (y:Test V) (hy:y.code<x.code):Match f e y :=
      ih y hy (fun q hq=>nn q (hq.trans hy.le))
    clear ih
    have max:=max_of_match f e down x previous
    cases x with
    | atom q =>
      simp only [result,eval_atom] at max
      simp only [eval] at max
      have h:=f.match_atom max (nn q le_rfl)
      constructor
      · intro i
        simp only [result,eval_atom]
        rw [eval]
        exact (h i).1
      · simp [eval,Site.len_atom]
      · intro i
        rw [eval_atom,eval]
        exact (h i).2
    | zero =>
      apply match_normal f e _ (fun _ _=>rfl) max
      simp [eval,f.zero]
    | lift x a =>
      apply match_normal f e _ (fun _ _=>rfl) max
      intro i
      rw [eval,eval,f.g_shift,(previous x (lt_code_lift x a)).map]
    | stretch x a =>
      apply match_normal f e _ (fun _ _=>rfl) max
      intro i
      rw [eval,eval,f.g_dil,(previous x (lt_code_stretch x a)).map]
    | meet x y =>
      apply match_normal f e _ (fun _ _=>rfl) max
      intro i
      rw [eval,eval, ← (previous x (lt_code_meet₁ x y)).map, ← (previous y (lt_code_meet₂ x y)).map]
      exact (f.mono i).map_inf_le ..
    | join x y =>
      simp only [result,neg_le_neg_iff] at max
      have le (i):(join x y).eval (t i) (.refl _)≤f.g i ((join x y).eval s e):=by
        rw [eval,eval, ← (previous x (lt_code_join₁ x y)).map, ← (previous y (lt_code_join₂ x y)).map]
        exact (f.mono i).le_map_sup ..
      have h:=f.match_neg le max
      exact ⟨fun i=>congrArg Neg.neg (h i).1,fun i=>(h i).1,fun i=>(h i).2⟩
lemma energy_bound (q:Query V)
    (nn:∀ r,(atom r).code<(atom q).code→0≤f.surplus e (question r)) :
    f.avgEnergy (question q) ≤ size (s.atom (readdr e (question q)))^2:=by
  have max:=max_of_match f e down (atom q) (fun y hy =>
    match_test f e down y (fun r hr=>nn r (hr.trans_lt hy)))
  simp only [result,eval_atom] at max
  simp only [eval] at max
  exact f.avgEnergy_le max
lemma conditional_test (nn:∀ q,0≤f.surplus e (question q)) (x:Test V) :
    pair (indic H) (x.eval s e)=len H*len (x.eval s e):=by
  have h:=match_test f e down x (fun q _=>nn q)
  rw [f.conditional,h.map,h.trace]
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops Filter Topology
def θ (p:Param):ℝ:=1 - 2*δ p
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma θ_half (p:Param):1/2≤θ p:=by unfold θ;(have hd:δ p≤1/4:=(by have:=p.P_pos;rw [δ_eq,div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [p.ubP,pow_le_pow_right₀ p.P0 (show 1≤3000 by decide),pow_one p.P]);linarith only [hd])
lemma θ_pos (p:Param):0<θ p:=lt_of_lt_of_le (by norm_num) (θ_half p)
namespace Stars
variable [FlagTheory.{1}] {V K:Type} [Fintype V] {w:V→ℝ}
  {s:Site w K} {T:TensorModel s} {p:Param} {ι:Type}
structure Cluster (D:Stars T p ι) (B:ℝ) (A:Set ℕ) (X:Option ι→s.X) where
  x:V→Option p.Γ→s.X
  nn:0≤B
  ch (v c):s.meter.Ch A (x v c)
  diff (v c):Bnd (x v none) (x v (some c)) (θ p) (B/(2*θ p))
  cap (l):Capped (X l)
  supp (l):T.block.On A (X l)
  upper (l):Bnd (star T D.code x l) (X l) (δ p) (δ p*B)
  lower (l):Bnd (X l) (star T D.code x l) (δ p) (δ p*B)
variable {D:Stars T p ι} {B B':ℝ} {A A':Set ℕ} {X X':Option ι→s.X}
lemma empty (D:Stars T p ι) (A):Nonempty (D.Cluster 0 A (fun _=>0)):=by
  have e (l):star T D.code (fun _ _=>0) l=0:=T.law.zero
  exact ⟨{
    x:=fun _ _=>0
    nn:=le_rfl
    ch _ _:=s.meter.ch_zero _
    diff _ _:=by rw [zero_div];exact Bnd.self s.normalized (θ_pos p) _
    cap _:=capped_zero
    supp _:=T.block.on_zero _
    upper _:=by rw [e,mul_zero];exact Bnd.self s.normalized (δ_pos p) _
    lower _:=by rw [e,mul_zero];exact Bnd.self s.normalized (δ_pos p) _
  }⟩
lemma Cluster.cell_on (C:D.Cluster B A X) (v c):T.block.On A (C.x v c) :=
  T.ch_on (C.ch v c)
lemma Cluster.star_on (C:D.Cluster B A X) (l):T.block.On A (star T D.code C.x l) :=
  T.phi_on (fun v=>C.ch v _)
lemma Cluster.add (C:D.Cluster B A X) (C':D.Cluster B' A' X') (hd:Disjoint A A')
    {E} (hA:A ⊆ E) (hA':A' ⊆ E) :
    Nonempty (D.Cluster (B+B') E (fun l=>cadd (X l) (X' l))):=by
  have e (l):star T D.code (fun v c=>cadd (C.x v c) (C'.x v c)) l =
      cadd (star T D.code C.x l) (star T D.code C'.x l) :=
    T.phi_add hd (fun v=>C.ch v _) (fun v=>C'.ch v _)
  exact ⟨{
    x v c:=cadd (C.x v c) (C'.x v c)
    nn:=add_nonneg C.nn C'.nn
    ch v c:=((C.ch v c).cadd (C'.ch v c) hd).mono (Set.union_subset hA hA')
    diff v c:=by
      rw [add_div]
      exact (C.diff v c).add (C'.diff v c) hd (C.cell_on v _) (C.cell_on v _)
        (C'.cell_on v _) (C'.cell_on v _)
    cap l:=(C.cap l).cadd (C'.cap l)
    supp l:=((C.supp l).mono hA).cadd ((C'.supp l).mono hA')
    upper l:=by
      rw [e,mul_add]
      exact (C.upper l).add (C'.upper l) hd (C.star_on l) (C.supp l) (C'.star_on l) (C'.supp l)
    lower l:=by
      rw [e,mul_add]
      exact (C.lower l).add (C'.lower l) hd (C.supp l) (C.star_on l) (C'.supp l) (C'.star_on l)
  }⟩
lemma scaled (D:Stars T p ι) (v c) {a:ℝ} (ha:0≤a) :
    Bnd (dil a (D.x v none)) (dil a (D.x v (some c))) (θ p) (a^2/(2*θ p)):=by
  refine ⟨θ_pos p,moment_dil ha ?_⟩
  rw [D.diff,show a^2/(2*θ p)/θ p=((1:NNReal):ℝ)*((θ p)⁻¹*a)^2/2 by
    rw [NNReal.coe_one];ring]
  exact Moment.gaussian ..
lemma fresh [Finite ι] (D:Stars T p ι) :
    ∃ η:ℝ,0<η ∧ ∀ (j:ℕ) {a},0<a→a≤η →
      Nonempty (D.Cluster (a^2) (D.bits j) (fun l=>dil a (s.meter.act (D.copy j) (D.probe l)))):=by
  obtain ⟨η,hη,hk⟩:=Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_all.mpr (fun l=>(D.regular l).cost_mesh))
  refine ⟨η,hη,fun j a ha ha' => ?_⟩
  have k:=hk (x:=a) (by simpa [Real.dist_eq,abs_of_pos ha])
  have e (l):star T D.code (fun v c=>dil a (s.meter.act (D.copy j) (D.x v c))) l =
      s.meter.act (D.copy j) (dil a (D.ray l)):=by
    rw [star,T.dilate,T.law.act, ← gateAct_dil]
    rfl
  exact ⟨{
    x v c:=dil a (s.meter.act (D.copy j) (D.x v c))
    nn:=sq_nonneg _
    ch v c:=(D.ch j v c).dil _
    diff v c:=by
      rw [←gateAct_dil, ←gateAct_dil]
      exact (D.scaled v c ha.le).act _
    cap l:=(D.probe_act_cap j l).dil _
    supp l:=(D.probe_on j l).dil _
    upper l:=by rw [e, ← gateAct_dil];exact (k l ha.le).1.act _
    lower l:=by rw [e, ← gateAct_dil];exact (k l ha.le).2.act _
  }⟩
end Stars
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
structure Code (u:Param) (k:ℕ) where
  τ:Fin k→u.Γ
  encode:(Fin k→Fin u.r) ≃ u.Γ
  eq (b):encode b = ∑ i,((b i:Fin u.r):ℕ)•τ i
variable {u:Param} {n k:ℕ}
private lemma place_values (u:Param) {m:ℕ} (h:u.D=u.r^m) :
    Nonempty (Code u (m+m)):=by
  let p (i:Fin m):ZMod u.D:=(u.r:ZMod u.D)^i.val
  let e₀:Fin u.D ≃ ZMod u.D :=
    ⟨fun i=>(i.val:ZMod u.D),fun z=>⟨z.val,z.val_lt⟩,
      fun i=>Fin.ext (ZMod.val_natCast_of_lt i.isLt),ZMod.natCast_zmod_val⟩
  let e:(Fin m→Fin u.r) ≃ ZMod u.D :=
    finFunctionFinEquiv.trans ((finCongr h.symm).trans e₀)
  have e_apply (b):e b = ∑ i,((b i:Fin u.r):ℕ)•p i:=by
    change ((finFunctionFinEquiv b).val:ZMod u.D)=_
    rw [finFunctionFinEquiv_apply]
    simp [p,nsmul_eq_mul]
  refine ⟨⟨Fin.addCases (fun i=>(p i,0)) (fun i=>(0,p i)),
    (Fin.appendEquiv m m).symm.trans (Equiv.prodCongr e e),fun b => ?_⟩⟩
  rw [Fin.sum_univ_add,Equiv.trans_apply,Fin.appendEquiv_symm_apply]
  simp_rw [Fin.addCases_left,Fin.addCases_right]
  apply Prod.ext <;> simp [e_apply,Prod.fst_sum,Prod.snd_sum]
lemma exists_dimensions_code (u:Param) :
    ∃ n k,Dimensions n k∧Nonempty (Code u k) :=
  ⟨10^100,_,⟨by norm_num,by norm_num [Param.B]⟩,place_values u u.D_eq⟩
namespace Code
variable (c:Code u k)
def partialSum (t:Fin (k+1)) (b:Fin k→Fin u.r):u.Γ :=
  ∑ i,if i.castSucc<t then (b i).val•c.τ i else 0
@[simp] theorem partialSum_zero (b):c.partialSum 0 b=0:=by
  simp [partialSum]
@[simp] theorem partialSum_last (b):c.partialSum (Fin.last k) b=c.encode b:=by
  simp [partialSum,c.eq]
lemma partialSum_succ (j:Fin k) (b) :
    c.partialSum j.succ b=c.partialSum j.castSucc b+(b j).val•c.τ j:=by
  rw [← sub_eq_iff_eq_add',partialSum,partialSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single j]
  · simp
  · intro i h
    have hj:i.castSucc<j.succ↔i.castSucc<j.castSucc:=by
      have hn:i.val≠j.val:=fun e=>h (Fin.ext e)
      change i.val<j.val+1↔i.val<j.val
      omega
    simp only [hj,sub_self]
end Code
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
variable (s:Site w B)
lemma ch_signal {M} (l:Layout u M):s.meter.Ch l.y.bits (signal s l) :=
  (s.meter.ch_read l.y.balanced l.y.dep).dil _
lemma len_signal {M} (l:Layout u M):len (signal s l)=0:=by
  simp [signal,len_dil (by positivity:0≤(√u.g)⁻¹)]
lemma unit_read {r:TapeBits→u.Γ} (hr:Balanced r) :
    size (dil (√u.g)⁻¹ (s.meter.read r))=1:=by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [size_dil (by positivity),mul_pow,s.meter.size_read_sq hr,s.normalized,one_mul,
    inv_pow,Real.sq_sqrt u.g_pos.le, ← Param.g,inv_mul_cancel₀ u.g_pos.ne',one_pow]
lemma size_signal {M} (l:Layout u M):size (signal s l)=1 :=
  unit_read s l.y.balanced
lemma law_unit_chamber {I x} (hx:s.meter.Ch I x) (h:size x=1) :
    displ 0 x=ProbabilityTheory.gaussianReal 0 1:=by
  obtain ⟨z,-,rfl⟩:=hx
  have v:=s.meter.size_eval_sq z
  rw [s.normalized,one_mul,h,one_pow] at v
  rw [s.meter.law_eval,s.normalized, ← v]
  simp
private lemma projects_Icc {X:Type*} [WBT X] (x:X) {a b:X} (h:a≤b) :
    Projects (Icc a b) x (x⊓b⊔a):=by
  refine ⟨⟨le_sup_right,sup_le inf_le_right h⟩, ?_⟩
  intro z hz
  have hi:=(projects_inf x b).sq_le hz.2
  have hj:=(projects_sup (x⊓b) a).sq_le hz.1
  have hc:=cross_nonneg (show x⊓b≤x from inf_le_left)
    (show x⊓b≤x⊓b⊔a from le_sup_left)
  rw [cross,dist_self] at hc
  linarith
lemma dist_trim_le (a:s.X) {x I} (hx:s.meter.Ch I x) (h:size x=1) :
    dist (cadd a x) (trim a (cadd a x))≤tail:=by
  have hcut : -cutoff≤cutoff:=by linarith [cutoff_pos]
  let y:=clip x (-cutoff) cutoff
  have test:cadd a y∈Icc (shift a (-cutoff)) (shift a cutoff):=by
    have hc:=inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1,cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self,zero_add]
  apply (sq_le_sq₀ dist_nonneg tail_pos.le).mp
  exact (gaussian_clip (law_unit_chamber s hx h) cutoff_pos).trans (by norm_num [cutoff,tail])
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
def Near (s:Site w B) (t:ℚ) (test Q:V→s.X) (b:ℝ):Prop :=
  (∑ v,w v*dist (shift (Q v) b) (dil (scale t) (test v))) ≤ scale t/1e50
namespace Near
variable {s:Site w B} {t:ℚ} {test Q:V→s.X} {b:ℝ}
lemma of_forall (h:∀ v,dist (shift (Q v) b) (dil (scale t) (test v)) ≤ scale t/1e50) :
    Near s t test Q b :=
  (Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le).trans
    (by rw [← Finset.sum_mul,s.w_sum,one_mul])
variable (h:Near s t test Q b)
include h
lemma signal {A:s.X} (ht:len A=0) (ha:size A=1) (htest:∀ v,pair (test v) A=0) :
    -(scale t/1e50) ≤ ∑ v,w v*pair (Q v) A:=by
  refine (neg_le_neg h).trans ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum fun v _ => ?_
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (s.w_pos v).le
  simpa only [ha,mul_one,pair_shift_left,ht,mul_zero,add_zero,
      pair_dil_left (scale_pos t).le,htest,sub_zero] using
    (abs_le.mp (abs_pair_sub_left (shift (Q v) b) (dil (scale t) (test v)) A)).1
lemma price :
    dist (shift (s.price Q) b) (dil (scale t) (s.leaf test t)) ≤ scale t/1e50:=by
  rw [Site.leaf,dil_inv_dil (scale_pos _)]
  have h':=(s.law.lip _ _).trans h
  rwa [s.law.cash, ← Finset.sum_mul,s.w_sum,one_mul] at h'
lemma close {n k} {M:Type 1} [RankLat M] {d:ℝ} {moves:Moves n k}
    (p:Projection s.meter moves M d)
    {x:F M} (hx:dist x (p.showFlag (s.price Q)) ≤ √d*(scale t/2)) :
    dist (shift x b) (dil (scale t) (p.showFlag (s.leaf test t))) ≤ √d*scale t:=by
  refine (dist_triangle _ (shift (p.showFlag (s.price Q)) b) _).trans ?_
  rw [dist_shift]
  have h':=(p.grade.toPush.lipschitz_push (X:=s.X) (Y:=F M)).dist_le_mul
    (shift (s.price Q) b) (dil (scale t) (s.leaf test t))
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),p.grade.toPush.push_shift,
    p.grade.toPush.push_dil] at h'
  refine (add_le_add hx (h'.trans (mul_le_mul_of_nonneg_left h.price
    (Real.sqrt_nonneg d)))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [scale_pos t]) (Real.sqrt_nonneg _)
end Near
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Terminal
variable {I:Set ℝ} [IsFiniteMeasure (volume.restrict I)]
def SmallIntegral (I:Set ℝ) (f:ℝ→ℝ) (C:ℝ):Prop :=
  IntegrableOn f I volume ∧ ∫ t in I,f t≤C
def proxy (u:Param) (s g a c₀ c D:ℝ) :=
  (2*g*((c₀+s)+(c+s))+D)/(a*u.P)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma proxy_small (hi:volume.real I≤1e21)
    {u:Param} {s g a:ℝ} (hs:0<s) (hg:0<g) (ha:0<a)
    (hga:g≤a*(2*u.X^40))
    {c₀ c D:ℝ→ℝ} (h₀:SmallIntegral I c₀ (u.X^52*s))
    (hc:SmallIntegral I c (u.X^52*s))
    (hd:SmallIntegral I D (a*(s*u.P/1e300))) :
    SmallIntegral I (fun t=>proxy u s g a (c₀ t) (c t) (D t)) (s/1e200):=by
  have k:Integrable (fun _=>s) (volume.restrict I):=integrable_const _
  have i₀:Integrable (fun t=>c₀ t+s) (volume.restrict I):=h₀.1.integrable.add k
  have i:Integrable (fun t=>c t+s) (volume.restrict I):=hc.1.integrable.add k
  have j:Integrable (fun t=>2*g*((c₀ t+s)+(c t+s))) (volume.restrict I) :=
    (i₀.add i).const_mul _
  refine ⟨(j.add hd.1).div_const _, ?_⟩
  unfold proxy
  rw [integral_div,integral_add j hd.1,integral_const_mul,integral_add i₀ i,
    integral_add h₀.1 k,integral_add hc.1 k,setIntegral_const,smul_eq_mul]
  (have hp:=u.P_pos;have hx:=u.X_pos
   have h1:=mul_le_mul_of_nonneg_right hi hs.le
   have h2:=add_le_add (add_le_add h₀.2 h1) (add_le_add hc.2 h1)
   have h3:=(mul_le_mul_of_nonneg_left h2 (mul_pos zero_lt_two hg).le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hga zero_le_two) (by positivity))
   refine (div_le_iff₀ (mul_pos ha hp)).mpr ((add_le_add h3 hd.2).trans ?_)
   have h4:1e204*u.X^92≤u.P:=by
     have h5:=u.coefX (a:=92) (b:=93) (c:=1e70) (by decide) (by norm_num)
     have h6:=u.coefX (a:=93) (b:=94) (c:=1e70) (by decide) (by norm_num)
     have h7:=u.coefX (a:=94) (b:=100) (c:=1e70) (by decide) (by norm_num)
     unfold Param.P
     linarith only [h5,h6,h7,pow_pos hx 92]
   have h5:=u.coefX (a:=40) (b:=92) (c:=1e21) (by decide) (by norm_num)
   linarith only [mul_le_mul_of_nonneg_left h4 (mul_pos ha hs).le,mul_le_mul_of_nonneg_left h5 (mul_pos ha hs).le,mul_pos (mul_pos ha hs) (pow_pos hx 92)])
variable {n k:ℕ} {s:ℝ}
def Ahead (s z:ℝ) (c:Step n k→Bool→ℝ) :=
  target*s≤n*(z - s/1e50) - width * ∑ i, ∑ b,c i b
lemma ahead (hm:MeasurableSet I) (hi:volume.real I≤1e21)
    (hd:Dimensions n k) (hs:0<s)
    {z:ℝ→ℝ} (zi:IntegrableOn z I volume)
    (hz:s/1e10 ≤ ∫ t in I,z t)
    {c:Step n k→Bool→ℝ→ℝ}
    (hc:∀ i b,SmallIntegral I (c i b) (s/1e200)) :
    ∃ t∈I,Ahead s (z t) (fun i b=>c i b t):=by
  have j (i):Integrable (fun t => ∑ b,c i b t) (volume.restrict I) :=
    integrable_finsetSum _ (fun _ _=>(hc i _).1)
  have js:=integrable_finsetSum Finset.univ (fun i _=>j i)
  by_contra! h
  have h' (t) (ht:t∈I):n*z t ≤
      (target*s+n*(s/1e50))+width * ∑ i, ∑ b,c i b t:=by
    specialize h t ht
    unfold Ahead at h
    linarith only [h]
  have k₁:=setIntegral_mono_on (zi.integrable.const_mul n)
    ((integrable_const _).add (js.const_mul width)) hm h'
  simp only [Pi.add_apply] at k₁
  rw [integral_const_mul,integral_add (integrable_const _) (js.const_mul width),
    setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_finsetSum _ (fun i _=>j i)] at k₁
  have k₂:(∑ i, ∫ t in I, ∑ b,c i b t) ≤ ∑ _:Step n k, ∑ _:Bool,s/1e200:=by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [integral_finsetSum _ (fun b _=>(hc i b).1)]
    exact Finset.sum_le_sum (fun b _=>(hc i b).2)
  simp only [Step,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,hd.blocks,hd.digits] at k₂
  rw [hd.blocks] at k₁
  have h₃:=mul_le_mul_of_nonneg_right hi
    (show 0≤target*s+1e100*(s/1e50) by unfold target;positivity)
  unfold target at h₃ k₁
  unfold width cutoff at k₁
  linarith only [hs,hz,k₁,k₂,h₃]
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
open OAI.NumberTheory.RFS OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
lemma OAI.NumberTheory.RFS.Stage.Obj.Cut.comap_map_interval {C:Stage} {X:C.Obj} {D N:X.Cut}
    (le:D≤N) (U:(D.interval N).Cut) :
    D.proj.comap ((D.proj.map N).incl.map U)=D.pre N U:=by
  apply Cut.ext;intro x
  rw [Obj.Hom.mem_comap,Obj.Hom.mem_map,Cut.mem_pre]
  constructor
  · rintro ⟨y,hy,e⟩
    have hx:x∈D.proj.comap (D.proj.map N) :=
      Obj.Hom.mem_comap.mpr (e ▸ (D.proj.map N).incl_mem y)
    rw [Obj.Hom.comap_map,Cut.ker_proj,sup_eq_right.mpr le] at hx
    refine ⟨hx, ?_⟩
    exact (show y=D.cls N ⟨x,hx⟩ from (D.proj.map N).incl_injective e) ▸ hy
  · exact fun ⟨hx,k⟩=>⟨_,k,rfl⟩
end
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
omit [W.Sound] in
lemma good_of_le {U} {c:ℝ} (h : ↑c≤A.deg U):A.Good U :=
  ((WithBot.bot_lt_coe c).trans_le h).ne'
@[simp] theorem good_bot:A.Good ⊥ := by simp [Good,A.deg_bot]
@[simp] theorem deg_top:A.deg ⊤ = ↑A.mass:=A.good_top.price
omit [W.Sound] in
@[simp] theorem price_top:A.price ⊤ = A.mass:=rfl
@[simp] theorem price_bot:A.price ⊥ = 0:=A.price_eq A.deg_bot
section
omit [W.Sound]
variable {A}
lemma Neutral.good {U} (h:A.Neutral U):A.Good U :=
  A.good_of_le (c:=0) (le_of_eq h.symm)
lemma Neutral.price {U} (h:A.Neutral U):A.price U=0:=A.price_eq h
lemma Semistable.mass (h:A.Semistable):A.mass=0:=h.top.price
end
@[simp] theorem neutral_bot:A.Neutral ⊥ := A.deg_bot
lemma deg_subWith (U R e h) (X:U.sub.Cut) :
    (A.subWith U R e h).deg X=A.deg (U.incl.map X):=by
  obtain rfl:=funext e
  exact A.deg_sub U h X
lemma good_sub (U h) (X:U.sub.Cut) :
    (A.sub U h).Good X↔A.Good (U.incl.map X):=by rw [Good,deg_sub,Good]
lemma good_quot (U h) (X:U.quot.Cut) :
    (A.quot U h).Good X↔A.Good (U.proj.comap X):=by
  rw [Good,deg_quot,Good]
  simp
@[simp] theorem mass_sub (U h):(A.sub U h).mass=A.price U:=by
  apply price_eq
  rw [deg_sub,Obj.Hom.map_top,Cut.range_incl]
  exact h.price
@[simp] theorem mass_quot (U h):(A.quot U h).mass=A.mass - A.price U:=by
  apply price_eq
  rw [deg_quot,Obj.Hom.comap_top,deg_top,sub_eq_add_neg,WithBot.coe_add]
@[simp] theorem mass_prod:(A.prod B).mass=A.mass+B.mass:=by
  apply price_eq
  have h:=A.deg_prod B ⊤ ⊤
  rw [Cut.prod_top_top,deg_top,deg_top,deg_top] at h
  rw [deg_top,WithBot.coe_add];exact h
section
variable (D N:A.obj.Cut) (le:D≤N) (hd:A.Good D) (hn:A.Good N)
lemma span_good (le:D≤N) (hd:A.Good D) (hn:A.Good N) :
    (A.quot D hd).Good (D.proj.map N):=by
  rw [good_quot,Obj.Hom.comap_map,Cut.ker_proj,sup_eq_right.mpr le]
  exact hn
abbrev interval (le:D≤N) (hd:A.Good D) (hn:A.Good N):W.Bundle :=
  (A.quot D hd).subWith _ _ (A.spanSub_eq D N le) (A.span_good D N le hd hn)
lemma deg_interval (X:(D.interval N).Cut) :
    (A.interval D N le hd hn).deg X =
      A.deg (D.pre N X) + ↑(-A.price D):=by
  unfold Bundle.interval;rw [deg_subWith,deg_quot]
  rw [Cut.comap_map_interval le]
@[simp] theorem mass_interval :
    (A.interval D N le hd hn).mass=A.price N - A.price D:=by
  apply price_eq
  rw [deg_interval,Cut.pre_top,hn.price,sub_eq_add_neg,WithBot.coe_add]
end
abbrev transport {G} (e:A.face.Iso G):W.Bundle :=
  (Sound.transport_ex A e).choose.bundle
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
open Test
variable {s:Site w B} {t:Bool→Site w B} {e:ℕ ↪ ℕ}
lemma main_surplus {c d:V→Chamber} (good:Good s c)
    (hd:∀ v,(d v).On (Set.range e)ᶜ)
    {H} {f:Comparison s t (s.atom d) H} (hf:f.Main e d) :
    0≤f.surplus e c:=by
  apply le_trans _ (hf.lower c)
  have:pair (s.atom d) (s.atom (readdr e c))=0:=(good e d hd).1
  rw [this,neg_zero]
lemma aux_surplus {c:V→Chamber} (good:Good s c)
    {y:s.X} (hy:s.Term (Set.range e)ᶜ y)
    (zero:pair y (s.atom (readdr e c))=0)
    {H} {f:Comparison s t (s.aux y) H} (hf:f.Auxiliary e y) :
    0≤f.surplus e c:=by
  apply le_trans _ (hf.lower c)
  rw [zero]
  refine sub_nonneg.mpr (good.center e _ (fun g hg => ?_))
  rw [← s.aux_act,hy.fixed hg disjoint_compl_right]
namespace Optimal
variable (opt:Optimal score s)
include opt
private lemma infinitesimal (q:Query V)
    (ih:∀ r,(atom r).code<(atom q).code→Good s (question r))
    (d:V→Chamber) (hd:∀ v,(d v).On (Set.range e)ᶜ) :
    pair (s.atom d) (s.atom (readdr e (question q)))≤0:=by
  let y:=s.atom d
  let x:=s.atom (readdr e (question q))
  have bound (a:ℝ) (ha:0<a):pair y x≤a*(size y^2/2):=by
    have hy:s.Term (Set.range e)ᶜ (dil a y):=(Site.Term.atom d hd).dil _
    obtain ⟨_,down,f,hf⟩:=opt.auxiliary e _ hy 0
    have E:=energy_bound f e down q (by
      intro r h
      refine aux_surplus (ih r h) hy ?_ hf
      have zero:pair y (s.atom (readdr e (question r)))=0:=(ih r h e d hd).1
      rw [pair_dil_left ha.le,zero,mul_zero])
    apply le_of_mul_le_mul_left _ ha
    rw [← pair_dil_left ha.le]
    apply le_trans (f.auxiliary_estimate hf E)
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) (s.aux_size _) 2)
      (by norm_num))
    rw [size_dil ha.le]
    exact le_of_eq (by ring)
  have lim:Tendsto (fun a=>a*(size y^2/2)) (𝓝[>] 0) (𝓝 0):=by
    have h:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.mul_const (size y^2/2)
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)
lemma atom_good (q:Query V):Good s (question q):=by
  induction q using (measure (fun r:Query V=>(atom r).code)).wf.induction with
  | h q ih =>
    intro e d hd
    let c:=readdr e (question q)
    let x:=s.atom c
    let y:=s.atom d
    let z:=s.price (fun v=>cadd (s.meter.eval (c v)) (s.meter.eval (d v)))
    obtain ⟨_,down,f,hf⟩:=opt.main e d hd 0
    have E:=energy_bound f e down q (fun r h=>main_surplus (ih r h) hd hf)
    have zero:pair y x=0:=(opt.infinitesimal q ih d hd).antisymm
      (neg_nonpos.mp ((hf.lower _).trans (f.surplus_nonpos E)))
    have energy:size z^2 ≤ size x^2+size y^2 :=
      (hf.energy _).trans (add_le_add E le_rfl)
    have hc:∀ v,(c v).On (Set.range e):=fun _=>Chamber.rename_range ..
    have px:size x^2≤pair z x:=s.price_inc disjoint_compl_right c d hc hd
    have py:size y^2≤pair z y:=by
      rw [show z=s.price (fun v=>cadd (s.meter.eval (d v)) (s.meter.eval (c v))) from
        congrArg s.price (funext fun v=>cadd_comm ..)]
      exact s.price_inc disjoint_compl_left d c hd hc
    change pair y x=0∧z=cadd x y
    refine ⟨zero,eq_cadd ?_⟩
    rw [pair_comm x y,pair_comm x z,pair_comm y z]
    linarith only [zero,energy,px,py]
end Optimal
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real Ops
namespace Stars
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
private lemma allowance {p:Param} {N B:ℝ} (hN:N≤p.P^105)
    (hB:0≤B) (hB':B≤p.P^2000) :
    δ p*B+(B/(2*θ p)+θ p*p.g)+(δ p*B+δ p*N)≤B/2+p.P^2:=by
  have hd:=δ_pos p
  have ht:=θ_pos p
  have ht':θ p≤1:=by unfold θ;linarith
  have h:B/(2*θ p)≤B/2+2*δ p*B:=by
    rw [div_le_iff₀ (by positivity)]
    have k:=mul_nonneg (sub_nonneg.mpr (θ_half p)) (mul_nonneg hd.le hB)
    unfold θ at *
    linarith
  have i:θ p*p.g≤p.g:=mul_le_of_le_one_left p.g_pos.le ht'
  have m:=mul_le_mul_of_nonneg_left hN hd.le
  have b:=mul_le_mul_of_nonneg_left hB' hd.le
  have:4*(δ p*p.P^2000)+δ p*p.P^105+p.g≤p.P^2:=by (have hp:=p.P_pos;have d1:δ p*p.P^2000≤1:=(by rw [δ_eq,one_div,inv_mul_eq_div,div_le_one (by positivity)];exact pow_le_pow_right₀ p.P0 (by decide));have d2:δ p*p.P^105≤1:=(by rw [δ_eq,one_div,inv_mul_eq_div,div_le_one (by positivity)];exact pow_le_pow_right₀ p.P0 (by decide));rw [p.g_real];have a:=p.coefP (a:=1) (b:=2) (c:=1e12) (by decide) (by norm_num);rw [pow_one] at a;linarith only [d1,d2,a,p.hL,p.LP,p.P0])
  linarith
variable [FlagTheory.{1}] {V K:Type} [Fintype V] {w:V→ℝ}
  {s:Site w K} {T:TensorModel s} {p:Param} {ι:Type}
variable [Fintype ι] [Nonempty ι]
lemma Cluster.witness {D:Stars T p ι} {B A X} (C:D.Cluster B A X)
    (hN:log (Nat.card ι)≤p.P^105) (hB:B≤p.P^2000) :
    ∃ J,(∀ i,X (some i)≤J)∧Capped J ∧
      (∫ t,exp t ∂displ (X none) J)≤exp (B/2+p.P^2):=by
  let J:=Finset.univ.sup' Finset.univ_nonempty (fun i=>X (some i))
  refine ⟨J,(fun i=>Finset.le_sup' (fun j=>X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb=>ha.sup hb) (fun i _=>C.cap (some i)), ?_⟩
  let y (v):=Finset.univ.sup' Finset.univ_nonempty (fun c=>C.x v (some c))
  have h:Bnd (star T D.code C.x none) (T.phi y) (θ p) (B/(2*θ p)+θ p*p.g) :=
    Bnd.phi T (θ_pos p) (fun v=>Bnd.union (C.diff v))
  have k:Bnd (T.phi y) J (δ p) (δ p*B+δ p*log (Nat.card ι)) :=
    Bnd.union (fun i=>(C.upper (some i)).mono_left (T.law.mono fun v =>
      Finset.le_sup' (fun c=>C.x v (some c)) (Finset.mem_univ (D.code v i))))
  have m:=(((C.lower none).trans h).trans k).weaken (allowance hN C.nn hB)
  rw [show δ p+θ p+δ p=1 by unfold θ;ring] at m
  simpa using m.moment.bound
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma collision [Thermal.Packing.{1}] (D:Stars T p ι)
    (hN:log (Fintype.card ι)∈Set.Icc (p.P^95) (p.P^105)) :
    ∃ i j:ι,i≠j∧dist (D.ray (some i)) (D.ray (some j))≤2/p.P^6:=by
  obtain ⟨η,hη,fresh⟩:=D.fresh
  let A (I:Set ℕ) := ⋃ j∈I,D.bits j
  have mono:Monotone A:=fun _ _ h=>Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj:j∈I):D.bits j ⊆ A I:=Set.subset_biUnion_of_mem hj
  have disj {I J} (h:Disjoint I J):Disjoint (A I) (A J):=by
    simp only [A,Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj=>D.disj (h.ne_of_mem hi hj)
  let S:BlockSystem s.L:={
    total_eq:=s.total_one
    lattice I:=T.block.lattice (A I)
    mono:=T.block.mono.comp mono
    indep h:=T.block.indep (disj h)
  }
  let inp:Thermal.Input p ι s.L:={
    S:=S
    probe:=D.probe
    centered l:=mesh_len p s.normalized _
    bounded:=D.cap
    step l:=mesh_simple p _
    radius:=D.probe_radius
    copy j:=s.meter.action (D.copy j)
    copy_on j l:=(D.probe_on j l).mono (sub (Set.mem_singleton j))
    adm B k X:=B≤p.P^2000∧Nonempty (D.Cluster B (A (Set.Iio k)) X)
    eta:=η
    eta_pos:=hη
    empty:=⟨pow_nonneg p.P_pos.le _,D.empty _⟩
    extend {B k X j a} h hj ha ha' h':=by
      obtain ⟨C⟩:=h.2
      obtain ⟨C'⟩:=fresh j ha ha'
      have dis:Disjoint (Set.Iio k) ({j}:Set ℕ):=by simpa
      exact ⟨h',C.add C' ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h:=by
      obtain ⟨C⟩:=h.2
      exact ⟨C.nn,C.supp,C.cap,C.witness (by simpa using hN.2) h.1⟩
  }
  obtain ⟨i,j,hij,h⟩:=Thermal.Packing.collision inp hN
  change dist (D.probe _) (D.probe _)≤_ at h
  refine ⟨i,j,hij,(dist_triangle4 _ (D.probe (some i)) (D.probe (some j)) _).trans
    ((add_le_add (add_le_add (D.dist_probe _) h)
      ((dist_comm ..).trans_le (D.dist_probe _))).trans ?_)⟩
  suffices δ p+δ p≤1/p.P^6 by linear_combination this
  (rw [δ_eq,←add_div];exact p.divP (by decide) (by norm_num))
end Stars
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
def locs (m:Word u n k) (step:Step n k):u.Box×u.Γ:=(m step).1
def digits (m:Word u n k) (j:Fin n) (i:Fin k):=(m (j,i)).2
namespace Code
variable (c:Code u k) (l:Layout u (Word u n k))
abbrev Pref (u:Param) (n k:ℕ) (j:Fin (n+1)) :=
  (Step n k→u.Box×u.Γ)×(Fin j.val→u.Γ)
def pref (j:Fin (n+1)) (m:Word u n k):Pref u n k j :=
  (locs m,fun a=>c.encode (digits m (a.castLE (Nat.le_of_lt_succ j.isLt))))
def fullEquiv:Word u n k ≃ Pref u n k (Fin.last n) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
  Equiv.prodCongr (Equiv.refl _) <|
  (Equiv.curry ..).trans (Equiv.piCongrRight fun _=>c.encode)
lemma pref_last (m:Word u n k):c.pref (Fin.last n) m=c.fullEquiv m:=rfl
def split (u:Param) (k:ℕ) (j:Fin n) :
    Pref u n k j.succ ≃ Pref u n k j.castSucc×u.Γ :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Fin.snocEquiv (fun _:Fin (j.val+1)=>u.Γ)).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm
lemma pref_zero_iff (m m':Word u n k) :
    c.pref 0 m=c.pref 0 m'↔locs m=locs m' :=
  ⟨fun h=>congrArg Prod.fst h,fun h=>Prod.ext h (show (_:Fin 0→_)=_
    from funext fun i=>Fin.elim0 i)⟩
def r (j:Fin (n+1)):=c.pref j ∘ l.mark
lemma dep_r (j):DependsOn (c.r l j) l.mark.bits:=l.mark.dep.map (c.pref j)
lemma balanced_r (j):Balanced (c.r l j):=by
  induction j using Fin.reverseInduction with
  | last=>exact l.mark.balanced.equiv c.fullEquiv
  | cast j ih=>exact (ih.equiv (split u k j)).fst
def tRead (j) (w:TapeBits):=(c.r l j w,l.y w)
lemma balanced_t (j):Balanced (c.tRead l j) :=
  (c.balanced_r l j).prod l.y.balanced (c.dep_r l j) l.y.dep
    (Finset.disjoint_coe.mpr l.disj.symm)
def minus (j:Fin n) (i:Fin (k+1)) (w:TapeBits) :=
  l.y w - c.partialSum i (digits (l.mark w) j)
def midRead (j:Fin n) (i) (w:TapeBits):=(c.r l j.castSucc w,c.minus l j i w)
lemma mid_zero (j):c.midRead l j 0=c.tRead l j.castSucc:=by
  funext w
  simp [midRead,minus,tRead]
lemma balanced_mid (j i):Balanced (c.midRead l j i):=by
  let g:=l.shift (fun m=>c.partialSum i (digits m j))
  have e:c.midRead l j i=fun w=>c.tRead l j.castSucc (g w):=by
    funext w
    simp [midRead,minus,tRead,g,r]
  rw [e]
  exact (c.balanced_t l _).gate g
lemma balanced_minus (j i):Balanced (c.minus l j i) :=
  (c.balanced_mid l j i).snd
private def redistribute (u:Param) (k:ℕ) (j:Fin n) :
    (Pref u n k j.succ×u.Γ) ≃ (Pref u n k j.castSucc×u.Γ)×u.Γ :=
  (Equiv.prodCongr (split u k j) (Equiv.refl _)).trans {
    toFun:=fun ((p,b),y)=>((p,y-b),y)
    invFun:=fun ((p,z),y)=>((p,y-z),y)
    left_inv:=by simp [Function.LeftInverse]
    right_inv:=by simp [Function.RightInverse,Function.LeftInverse]
  }
lemma renewal (j:Fin n) :
    ∃ e:(Pref u n k j.succ×u.Γ) ≃ (Pref u n k j.castSucc×u.Γ)×u.Γ,
    ∀ w,e (c.tRead l j.succ w)=(c.midRead l j (Fin.last k) w,l.y w):=by
  refine ⟨redistribute u k j,fun w => ?_⟩
  rw [midRead,minus,partialSum_last]
  rfl
lemma fixed_r (j i b g) (hg:g∈moves l c.τ (j,i) b) (w) :
    c.r l j.castSucc (g w)=c.r l j.castSucc w:=by
  obtain ⟨f,rfl⟩:=hg
  simp [r]
lemma step_mid (j i b g) (hg:g∈moves l c.τ (j,i) b) (x y) :
    c.midRead l j (side i b) x=c.midRead l j (side i b) y ↔
      c.midRead l j i.castSucc (g x)=c.midRead l j i.castSucc (g y):=by
  simp_rw [midRead,c.fixed_r l j i b g hg,Prod.mk.injEq]
  apply and_congr_right
  intro h
  have e:locs (l.mark x)=locs (l.mark y):=congrArg Prod.fst h
  obtain ⟨f,rfl⟩:=hg
  have shift (w) :
      c.minus l j i.castSucc (l.shift (offset c.τ (j,i) b f) w) =
        c.minus l j (side i b) w - f (locs (l.mark w) (j,i)).1:=by
    cases b <;>
      simp [minus,offset,locs,partialSum_succ,digits] <;> abel
  rw [shift,shift,e,sub_left_inj]
end Code
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
variable (s:Site w B)
variable {q:V→Fin u.d→u.Γ} {l:Layout u (Word u n k)} {e:Fin u.d→ℤ}
variable (hb:∀ v,Balanced (tags (q v) e ∘ l.mark))
include hb
lemma ch_testR (v):s.meter.Ch l.mark.bits (testR s q l e v) :=
  (s.meter.ch_read (hb v) (l.mark.dep.map _)).dil _
lemma shift_testR (f:Word u n k→u.Γ) (v) :
    s.meter.act (l.shift f) (testR s q l e v)=testR s q l e v:=by
  unfold testR
  rw [Meter.act,gateAct_dil, ← Meter.act,s.meter.act_read _ (hb v) (hb v) (by simp)]
lemma invariant_leaf (τ a) :
    Invariant s.meter (moves l τ) (s.leaf (testR s q l e) a):=by
  rintro _ _ _ ⟨f,rfl⟩
  rw [Site.leaf,Meter.act,gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q=>dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act,gateAct_dil, ← Meter.act,shift_testR s hb]
variable {s} (T:TensorModel s)
include T in
lemma orthogonal_testR (v) :
    pair (testR s q l e v) (signal s l)=0:=by
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    (T.ch_on (ch_testR s hb v)) (T.ch_on (ch_signal ..)),len_signal,mul_zero]
include T in
lemma orthogonal_leaf (a) :
    pair (s.leaf (testR s q l e) a) (signal s l)=0:=by
  have h:T.block.On l.mark.bits (s.leaf (testR s q l e) a) :=
    (T.price_on (fun v=>(ch_testR s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signal ..)),len_signal,mul_zero]
lemma invariant_phi (τ) :
    Invariant s.meter (moves l τ) (T.phi (testR s q l e)):=by
  rintro _ _ _ ⟨f,rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testR s hb]
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Finset
open scoped BigOperators
private lemma young (a b:ℝ) :
    a*b≤a^2/1e301+1e301*b^2:=by
  linarith only [sq_nonneg (a - 5e300*b),sq_nonneg b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma discrepancy {ι:Type*} {e:Finset ι} (he:e.Nonempty)
    {u:Param} {s:ℝ} (hs:0<s) (I:Set ℝ)
    {X:ι→Type*} [∀ i,Flags (X i)] [∀ i,CutTheory (X i)]
    (bound:∀ i,rate (X i) ≤ s*u.P)
    {x y:(i:ι)→X i}
    (h:(𝔼 i∈e,dist (x i) (y i)^2) ≤ s*u.P/u.L^(0.01:ℝ)) :
    SmallIntegral I (fun t => ∑ i∈e,dist (cut (x i) t) (cut (y i) t))
      (e.card*(s*u.P/1e300)):=by
  have j:=integrable_finsetSum e (fun i _=>integrable_dist_cut (x i) (y i))
  refine ⟨j.integrableOn,(setIntegral_le_integral j (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _=>dist_nonneg)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _=>integrable_dist_cut ..)]
  apply le_trans (b := ∑ i∈e,(s*u.P/1e301+1e301*dist (x i) (y i)^2))
  · refine sum_le_sum fun i _ => ?_
    rw [integral_dist_cut]
    refine (d1_le ..).trans ((young ..).trans ?_)
    rw [Real.sq_sqrt rate_nonneg]
    gcongr
    exact bound i
  · rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
    have:0<(e.card:ℝ):=by exact_mod_cast he.card_pos
    rw [expect_eq_sum_div_card,div_le_iff₀ this] at h
    (have hL:=u.L_pos;have hp:=u.P_pos
     have hc:(1e700:ℝ)≤u.L^(0.01:ℝ):=by
       have a:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1e70) (u.coefL (a:=0.001) (c:=1e70) (by norm_num) (by norm_num)) 10
       rw [←Real.rpow_natCast (u.L^(0.001:ℝ)) 10, ← Real.rpow_mul hL.le] at a
       norm_num at a ⊢
       exact a
     refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_pos hs hp).le (by norm_num) hc) this.le)) (by norm_num))).trans ?_
     linarith only [mul_pos this (mul_pos hs hp)])
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Terminal Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
variable [FlagTheory.{u}] {n k:ℕ} {L M:Type u} [RankLat L] [RankLat M]
    {m:Meter (F L)} {moves:Moves n k} {d:ℝ}
lemma Ahead.won {s z:ℝ} {c:Step n k→Bool→ℝ}
    (h:Ahead s z c) (hs:0<s)
    (p:Projection m moves M d)
    {S H:F L} (tr:len S=0)
    {x:F M} {y:Step n k→F M} {b:ℝ}
    (hx:SimpleOn p.dom x) (hy:∀ i,SimpleOn p.dom (y i))
    (close:dist (shift x b) (dil s (p.showFlag H)) ≤ √d*s)
    (sig:(z - s/1e50)*d≤pair x (p.showFlag S))
    (cost:∀ i t,(p.link i t).cost x (y i)≤c i t*d) :
    p.Won S H target:=by
  have pos:=inv_pos.mpr hs
  refine ⟨dil s⁻¹ (shift x b),fun i=>dil s⁻¹ (shift (y i) b),
    (hx.shift _).dil _,fun i=>((hy i).shift _).dil _, ?_, ?_⟩
  · rw [← inv_dil_dil hs (p.showFlag H),dist_dil pos.le,inv_mul_le_iff₀ hs,mul_comm]
    exact close
  have ht:len (p.showFlag S)=0:=by
    rw [Projection.showFlag,p.grade.len_push,tr,mul_zero]
  simp only [Projection.merit,pair_dil_left pos.le,pair_shift_left,ht,mul_zero,add_zero,Link.cost_dil _ pos,Link.cost_shift, ← Finset.mul_sum]
  have sum_le : ∑ i, ∑ t,(p.link i t).cost x (y i)≤(∑ i, ∑ t,c i t)*d:=by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun t _=>cost i t
  rw [mul_left_comm _ s⁻¹,mul_left_comm width, ← mul_sub,le_inv_mul_iff₀ hs]
  unfold Ahead at h
  linarith only [mul_le_mul_of_nonneg_right h p.grade.nonneg,
    mul_le_mul_of_nonneg_left sum_le width_pos.le,
    mul_le_mul_of_nonneg_left sig (Nat.cast_nonneg (α:=ℝ) n)]
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
lemma good_prod {X Y} :
    (A.prod B).Good (X.prod Y)↔A.Good X∧B.Good Y:=by
  simp [Good,deg_prod]
variable {A B} {C:W.Bundle}
variable {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj C.obj)} {k t:ℝ} {X:A.obj.Cut} {Y:B.obj.Cut}
omit [W.Sound] in
lemma Fee.mono (h:A.Fee B f k) (hle:k≤t):A.Fee B f t :=
  le_trans h (by gcongr)
omit [W.Sound] in
lemma Fee.rational (h:A.Fee B f k):A.Rational B f:=⟨_,h⟩
lemma Fee.grade (h:A.Fee B f k) (X Y) :
    A.deg X+B.deg Y≤A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y) + ↑k:=by
  simpa using h.rebate X Y ∅ 0 (by simp)
lemma Integral.grade (h:A.Integral B f) (X Y) :
    A.deg X+B.deg Y≤A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y):=by
  simpa using Fee.grade h X Y
lemma Fee.nonneg (h:A.Fee B f k):0≤k:=by
  simpa [A.deg_bot,B.deg_bot] using h.grade ⊥ ⊥
lemma Fee.map (h:A.Fee B f k) (X) :
    A.deg X≤A.deg (X⊓f.ker)+B.deg (f.map X) + ↑k:=by
  simpa [A.deg_bot,B.deg_bot] using h.grade X ⊥
lemma Integral.map (h:A.Integral B f) (X) :
    A.deg X≤A.deg (X⊓f.ker)+B.deg (f.map X):=by
  simpa [A.deg_bot,B.deg_bot] using h.grade X ⊥
lemma Integral.map_inj (h:A.Integral B f) (hf:Function.Injective f) (X) :
    A.deg X≤B.deg (f.map X):=by
  simpa [A.deg_bot,Obj.Hom.ker_eq_bot.mpr hf] using h.map X
lemma supermod (A:W.Bundle) (X Y) :
    A.deg X+A.deg Y≤A.deg (X⊓Y)+A.deg (X⊔Y):=by
  simpa using A.integral_id.grade X Y
lemma Rational.grade (h:A.Rational B f) (hx:A.Good X) (hy:B.Good Y) :
    A.Good (X⊓f.comap Y)∧B.Good (f.map X⊔Y):=by
  obtain ⟨k,h⟩:=h
  have t:=h.grade X Y
  rw [hx.price,hy.price,← WithBot.coe_add] at t
  simpa [Good] using ((WithBot.bot_lt_coe _).trans_le t).ne'
lemma Rational.map (h:A.Rational B f) (hx:A.Good X):B.Good (f.map X):=by
  simpa using (h.grade hx B.good_bot).2
lemma Rational.comap (h:A.Rational B f) (hy:B.Good Y):A.Good (f.comap Y):=by
  simpa using (h.grade A.good_top hy).1
lemma Rational.ker (h:A.Rational B f):A.Good f.ker:=h.comap B.good_bot
lemma Rational.range (h:A.Rational B f):B.Good f.range:=h.map A.good_top
lemma Good.inf {X':A.obj.Cut} (hx:A.Good X) (hy:A.Good X'):A.Good (X⊓X'):=by
  simpa using (A.integral_id.rational.grade hx hy).1
lemma Good.sup {X':A.obj.Cut} (hx:A.Good X) (hy:A.Good X'):A.Good (X⊔X'):=by
  simpa using (A.integral_id.rational.grade hx hy).2
lemma Good.prod (hx:A.Good X) (hy:B.Good Y):(A.prod B).Good (X.prod Y) :=
  (A.good_prod B).mpr ⟨hx,hy⟩
lemma Rational.graph (h:A.Rational B f):(A.prod B).Good f.graph:=by
  obtain ⟨k,h⟩:=h
  simpa [Good] using ((bot_lt_iff_ne_bot.mpr A.good_top).trans_le h).ne'
lemma rational_iff:A.Rational B f↔(A.prod B).Good f.graph:=by
  refine ⟨Rational.graph,fun h=>⟨A.mass - (A.prod B).price f.graph, ?_⟩⟩
  rw [Fee,h.price,deg_top,← WithBot.coe_add,add_sub_cancel]
lemma Fee.comp_integral (h:B.Fee C f' k) (hf:A.Integral B f) :
    A.Fee C (f'.comp f) k:=by simpa using Fee.comp h hf
lemma Integral.comp_fee (h:B.Integral C f') (hf:A.Fee B f k) :
    A.Fee C (f'.comp f) k:=by simpa using Fee.comp h hf
lemma Integral.comp (h:B.Integral C f') (hf:A.Integral B f) :
    A.Integral C (f'.comp f):=h.comp_fee hf
lemma Integral.add (h:A.Integral B f) (hg:A.Integral B g):A.Integral B (f+g):=by
  simpa using Fee.add h hg
lemma Integral.neg (h:A.Integral B f):A.Integral B (-f):=Fee.neg h
lemma Fee.sub (h:A.Fee B f k) (hg:A.Fee B g t):A.Fee B (f-g) (k+t):=by
  rw [sub_eq_add_neg];exact h.add hg.neg
lemma Integral.sub (h:A.Integral B f) (hg:A.Integral B g):A.Integral B (f-g):=by
  rw [sub_eq_add_neg];exact h.add hg.neg
lemma Rational.comp (h:B.Rational C f') (hf:A.Rational B f) :
    A.Rational C (f'.comp f):=by
  obtain ⟨_,h⟩:=h;obtain ⟨_,hf⟩:=hf
  exact (h.comp hf).rational
lemma Rational.add (h:A.Rational B f) (hg:A.Rational B g):A.Rational B (f+g):=by
  obtain ⟨_,h⟩:=h;obtain ⟨_,hg⟩:=hg
  exact (h.add hg).rational
lemma Rational.neg (h:A.Rational B f):A.Rational B (-f):=by
  obtain ⟨_,h⟩:=h;exact h.neg.rational
lemma Fee.prod {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj C.obj)} (h:A.Fee B f k) (hg:A.Fee C g t) :
    A.Fee (B.prod C) (f.prod g) (k+t):=by
  have u:=((B.integral_inl C).comp_fee h).add ((B.integral_inr C).comp_fee hg)
  convert u using 1
  apply Obj.Hom.ext;intro x
  exact (Prod.ext (add_zero _) (zero_add _)).symm
lemma Integral.prod {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj C.obj)} (h:A.Integral B f) (hg:A.Integral C g) :
    A.Integral (B.prod C) (f.prod g):=by simpa using Fee.prod h hg
lemma Integral.prodMap {D:W.Bundle} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj D.obj)}
    (h:A.Integral B f) (hg:C.Integral D g) :
    (A.prod C).Integral (B.prod D) (f.prodMap g) :=
  (h.comp (A.integral_fst C)).prod (hg.comp (A.integral_snd C))
lemma Integral.map_iso {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)}
    (h:A.Integral B f) (k:B.Integral A g)
    (l:Function.LeftInverse g f) (r:Function.RightInverse g f) (X) :
    B.deg (f.map X)=A.deg X:=by
  apply le_antisymm _ (h.map_inj l.injective X)
  have t:=k.map_inj r.injective (f.map X)
  rwa [← Obj.Hom.comp_map,show g.comp f=A.obj.id from Obj.Hom.ext l,
    Obj.Hom.id_map] at t
lemma swap_degree (A B:W.Bundle) (Z:((OAI.NumberTheory.RFS.Stage.Obj.prod A.obj B.obj)).Cut) :
    (B.prod A).deg (((A.obj.snd B.obj).prod (A.obj.fst B.obj)).map Z) =
      (A.prod B).deg Z :=
  ((A.integral_snd B).prod (A.integral_fst B)).map_iso
    ((B.integral_snd A).prod (B.integral_fst A))
    (fun _=>rfl) (fun _=>rfl) Z
omit [W.Sound] in
lemma graph_swap {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)}
    (l:Function.LeftInverse g f) (r:Function.RightInverse g f) :
    ((A.obj.snd B.obj).prod (A.obj.fst B.obj)).map f.graph=g.graph:=by
  apply Obj.Cut.ext;rintro ⟨y,x⟩
  rw [Obj.Hom.mem_map]
  change _↔g y=x
  refine ⟨?_,fun h=>⟨(x,y),h ▸ r y,rfl⟩⟩
  rintro ⟨⟨x,y⟩,h,e⟩
  change f x=y at h
  subst y
  cases e
  exact l x
lemma Fee.inverse (h:A.Fee B f k) {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)}
    (l:Function.LeftInverse g f) (r:Function.RightInverse g f) :
    B.Fee A g (k+(B.mass - A.mass)):=by
  rw [Fee,deg_top,← graph_swap l r,swap_degree,WithBot.coe_add,← add_assoc]
  apply le_trans _ (add_le_add_left h _)
  rw [deg_top,← WithBot.coe_add,add_sub_cancel]
lemma Integral.inverse (h:A.Integral B f) {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)}
    (l:Function.LeftInverse g f) (r:Function.RightInverse g f)
    (hm:B.mass≤A.mass) :
    B.Integral A g :=
  (Fee.inverse h l r).mono (by rw [zero_add];exact sub_nonpos.mpr hm)
lemma Rational.inverse (h:A.Rational B f) {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)}
    (l:Function.LeftInverse g f) (r:Function.RightInverse g f):B.Rational A g:=by
  obtain ⟨_,h⟩:=h
  exact (h.inverse l r).rational
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower
variable {H:Stage} {M:H.Motion} {ι:Type} [Fintype ι] [DecidableEq ι]
  {A:ι→Tower M}
lemma sum_single (x:Tower.pi A) : ∑ i,Tower.single A i (x i)=x:=by
  funext i
  change Tower.eval A i (∑ j,Tower.single A j (x j))=x i
  rw [map_sum,Finset.sum_eq_single i]
  · exact Tower.single_apply_same (A:=A) i (x i)
  · intro j _ h;exact Tower.single_apply_of_ne (A:=A) (Ne.symm h) (x j)
  · simp
variable {B:Tower M}
lemma Hom.pi_eq_sum (f:∀ i,Tower.Hom B (A i)) :
    Tower.Hom.pi f = ∑ i,(Tower.single A i).comp (f i):=by
  refine Tower.Hom.ext fun x => ?_
  rw [Tower.Hom.sum_apply]
  exact (Tower.sum_single (Tower.Hom.pi f x)).symm
lemma Hom.sum_comp_single (f:(OAI.NumberTheory.RFS.Tower.Hom (Tower.pi A) B)) :
    ∑ i,(f.comp (Tower.single A i)).comp (Tower.eval A i)=f:=by
  refine Tower.Hom.ext fun x => ?_
  rw [Tower.Hom.sum_apply]
  simpa only [map_sum] using! congrArg f (Tower.sum_single x)
end Tower
namespace Stage.Obj
variable {C:Stage} {ι:Type} [Fintype ι] [DecidableEq ι] {A:ι→C.Obj}
variable {B:C.Obj}
lemma Hom.pi_eq_sum (f:∀ i,Obj.Hom B (A i)) :
    Obj.Hom.pi f = ∑ i,(Obj.single A i).comp (f i):=by
  refine Obj.Hom.ext fun x => ?_
  rw [Obj.Hom.sum_apply]
  exact (Obj.sum_single (Obj.Hom.pi f x)).symm
lemma Hom.sum_comp_single (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom (C.pi A) B)) :
    ∑ i,(f.comp (Obj.single A i)).comp (Obj.eval A i)=f:=by
  refine Obj.Hom.ext fun x => ?_
  rw [Obj.Hom.sum_apply]
  simpa only [map_sum] using! congrArg f (Obj.sum_single x)
end Stage.Obj
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Real
variable [FlagTheory.{1}] {V K:Type} [Fintype V] {w:V→ℝ}
  {s:Site w K} (T:TensorModel s) {u:Param} (p:Packet u) (q:V→Key u)
def R:=T.phi (fun v=>root s.meter p (q v))
def E (e):=T.phi (fun v=>point s.meter p (q v) e)
lemma phi_bit:T.phi (fun _=>bit s.meter p)=bit s.meter p:=by
  obtain ⟨c,_,hc⟩:=bit_ch s.meter p
  rw [←hc,T.law.diag]
lemma R_eq:R T p q=cadd (E T p q 0) (bit s.meter p):=by
  unfold R E
  simp_rw [fun v=>split s.meter p (q v) 0]
  rw [T.phi_add (Finset.disjoint_coe.mpr p.disj) (fun _=>base_ch ..) (fun _=>bit_ch ..),
    phi_bit]
lemma base_dist:dist (R T p q) (E T p q 0)=1:=by
  rw [R_eq,dist_cadd_left,bit_size _ _ s.normalized]
lemma phi_gate (g:Gate) {x y:V→s.X} {a:ℝ}
    (h:∀ v,dist (s.meter.act g (x v)) (y v)≤a) :
    dist (s.meter.act g (T.phi x)) (T.phi y)≤a:=by
  rw [← T.law.act]
  refine (T.law.lip ..).trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul,s.w_sum,one_mul]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma translate (i:Vertex u):∃ g:Gate,
    dist (s.meter.act g (R T p q)) (R T p q)≤1/u.P^10000 ∧
    ∀ e,dist (s.meter.act g (E T p q e)) (E T p q (e - dir i))≤1/u.P^10000:=by
  obtain ⟨g,hb,hg⟩:=gate p i
  have hbit:s.meter.act g (bit s.meter p)=bit s.meter p:=by
    rw [bit,s.meter.act_f_eq _ p.b.balanced,funext hb]
  have pointwise (v e):dist (s.meter.act g (point s.meter p (q v) e))
      (point s.meter p (q v) (e - dir i))≤1/u.P^10000:=by
    rw [point,point,s.meter.act_f_eq _ (p.balanced_tag ..),s.meter.dist_f]
    refine (mul_le_mul_of_nonneg_left (T.tensor.dist_read_le ((p.balanced_tag ..).gate _)
      (p.balanced_tag ..) (hg (q v) e)) u.ratio_pos.le).trans ?_
    rw [s.normalized, ← Param.g]
    (have hp:=u.P_pos;have hh:=u.h_pos
     have v : √√(1/u.P^59000)≤1/u.P^12000:=by
       refine Real.sqrt_le_iff.mpr ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
       rw [div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul]
       exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ u.P0 (by decide))
     rw [Param.ratio,u.g_real,Real.sqrt_one]
     refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity)).trans ?_
     field_simp
     have b:1 ≤ √u.h:=Real.one_le_sqrt.mpr (by linarith only [u.ubh])
     have a:=u.coefP (a:=1) (b:=2000) (c:=1e15) (by decide) (by norm_num)
     rw [pow_one] at a
     refine le_trans ?_ (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _))
     refine le_trans ?_ (le_mul_of_one_le_left (by positivity:0≤1e15*u.P) b)
     linarith only [u.hL,u.LP,u.P_pos])
  refine ⟨g,phi_gate T g (fun v => ?_),fun e=>phi_gate T g (fun v=>pointwise v e)⟩
  nth_rw 1 [split s.meter p (q v) 0]
  unfold Meter.act at hbit ⊢
  rw [gateAct_cadd,hbit,split s.meter p (q v) (0 - dir i)]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self,add_zero]
  exact pointwise v 0
lemma radius (i:Vertex u) :
    1 - 1/u.P^2000≤dist (R T p q) (E T p q (dir i)):=by
  obtain ⟨g,hr,he⟩:=translate T p q i
  have h:=dist_triangle4 (R T p q) (s.meter.act g (R T p q))
    (s.meter.act g (E T p q (dir i))) (E T p q 0)
  rw [base_dist,dist_comm (R ..),dist_gateAct] at h
  specialize he (dir i)
  rw [sub_self] at he
  have:1/u.P^10000+1/u.P^10000≤1/u.P^2000:=by (rw [←add_div];exact u.divP (by decide) (by norm_num))
  linarith
lemma digit (e):T.digit q p e=u.h*(
    pair (E T p q e) (s.meter.f u p.full) - pair (E T p q e) (s.meter.f u p.m)):=by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y:s.X):u.h*pair (dil u.ratio x) (dil u.ratio y)=pair x y:=by
    rw [pair_dil_left u.ratio_pos.le,pair_dil_right u.ratio_pos.le,
      ← mul_assoc u.ratio, ← sq,u.ratio_sq,mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub,eq,eq]
  rfl
lemma full:s.meter.f u p.full=cadd (s.meter.f u p.m) (s.meter.f u p.b) :=
  s.meter.f_prod _ p.full.balanced
lemma base_pair :
    pair (E T p q 0) (s.meter.f u p.full)=pair (E T p q 0) (s.meter.f u p.m):=by
  have on:T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _=>base_ch ..)
  have h:=T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u p.b.balanced p.b.dep))
  rw [full]
  simpa using h
lemma digit_le (e) : |T.digit q p e| ≤ u.h*dist (E T p q e) (E T p q 0):=by
  have h:=four_point (E T p q e) (E T p q 0) (s.meter.f u p.full) (s.meter.f u p.m)
  have k:=four_point (E T p q 0) (E T p q e) (s.meter.f u p.full) (s.meter.f u p.m)
  have d:dist (s.meter.f u p.full) (s.meter.f u p.m)=1:=by
    rw [full,dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d,base_pair] at h k
  rw [digit,abs_mul,abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) u.h_pos.le
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma digit_small (i j:Vertex u)
    (h:dist (E T p q (dir i)) (E T p q (dir j))≤2/u.P^6) :
    |T.digit q p (dir i - dir j)| ≤ 1/u.P^4:=by
  obtain ⟨g, -, hg⟩:=translate T p q j
  have tri:=dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj:=hg (dir j)
  rw [sub_self] at hj
  have b:=tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_pos.le).trans ?_)
  (have hp:=u.P_pos;have hh:=u.h_pos
   have d:=one_div_le_one_div_of_le (pow_pos hp 6) (pow_le_pow_right₀ u.P0 (show 6≤10000 by decide))
   refine (mul_le_mul (u.hL.trans u.LP) (add_le_add (add_le_add d le_rfl) d) (by positivity) hp.le).trans ?_
   rw [←add_div,←add_div]
   field_simp
   linarith only [u.ubP])
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
namespace Optimal
open Set hiding pair_comm
variable {s:Site w B} {A D:Set ℕ}
lemma slice {e:ℕ ↪ ℕ} (l:s.X)
    (twist:∀ r, ∃ t,(∀ i,Before (score (t i)) (score s)) ∧
      ∃ f:Comparison s t l (cut l r), ∀ q,0≤f.surplus e (question q))
    {x:s.X} (hx:x∈closure (range (Test.eval s e))) :
    pair l x=len l*len x:=by
  apply pair_eq_prod s.normalized
  intro r
  obtain ⟨_,down,f,nn⟩:=twist r
  have closed:IsClosed {z:s.X | pair (ind (cut l r)) z=len (cut l r)*len z} :=
    isClosed_eq (continuous_const.pair continuous_id) (continuous_const.mul continuous_len)
  exact closure_minimal (range_subset_iff.mpr (conditional_test f e down nn)) closed hx
variable (opt:Optimal score s)
include opt
lemma atom_term (h:Disjoint A D) {x:s.X} (hx:s.Term A x)
    {d:V→Chamber} (hd:∀ v,(d v).On D):pair x (s.atom d)=0:=by
  obtain ⟨_,af,ha,hx'⟩:=hx.finite
  obtain ⟨_,df,hD,hd'⟩:=chamber_finite hd
  obtain ⟨e,he,avoid⟩:=embedding_fix af df (h.mono ha hD)
  have outside:=fun v=>(hd' v).mono avoid
  have fact:=slice (s.atom d) (fun r=>by
      obtain ⟨_,down,f,hf⟩:=opt.main e d outside r
      exact ⟨_,down,f,fun q=>main_surplus (opt.atom_good q) outside hf⟩)
    (term_approx s he hx')
  rw [pair_comm,fact,s.len_atom,zero_mul]
lemma aux_term (h:Disjoint D A) {x y:s.X} (hy:s.Term D y) (hx:s.Term A x) :
    pair (s.aux y) x=len (s.aux y)*len x:=by
  obtain ⟨_,af,ha,hx'⟩:=hx.finite
  obtain ⟨_,df,hd,hy'⟩:=hy.finite
  obtain ⟨e,he,avoid⟩:=embedding_fix af df (h.symm.mono ha hd)
  have outside:=hy'.mono avoid
  refine slice (s.aux y) ?_ (term_approx s he hx')
  intro r
  obtain ⟨_,down,f,hf⟩:=opt.auxiliary e y outside r
  exact ⟨_,down,f,fun q=>aux_surplus (opt.atom_good q) outside
    (opt.atom_term disjoint_compl_left outside (fun _=>Chamber.rename_range ..)) hf⟩
lemma term_pair (h:Disjoint A D) {x y:s.X} (hx:s.Term A x) (hy:s.Term D y) :
    pair x y=len x*len y:=by
  have closed:IsClosed {z | pair z y=len z*len y} :=
    isClosed_eq (continuous_id.pair continuous_const) (continuous_len.mul continuous_const)
  apply closed.mem_of_tendsto (s.aux_asymptote x)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi:=inv_nonneg.mpr ht
  rw [pair_dil_left hi,len_dil hi,opt.aux_term h (hx.dil t) hy,mul_assoc]
lemma price_add (h:Disjoint A D) {x y:V→s.X}
    (hx:∀ v,s.meter.Ch A (x v)) (hy:∀ v,s.meter.Ch D (y v)) :
    s.price (fun v=>cadd (x v) (y v))=cadd (s.price x) (s.price y):=by
  choose c hc ex using hx
  choose d hd ey using hy
  obtain ⟨_,af,ha,hc'⟩:=chamber_finite hc
  obtain ⟨_,df,hD,hd'⟩:=chamber_finite hd
  obtain ⟨e,he,avoid⟩:=embedding_fix af df (h.mono ha hD)
  obtain ⟨q,lim⟩:=fixed_samples s he c hc'
  rw [← show s.meter.eval ∘ d=y from funext ey, ← show s.meter.eval ∘ c=x from funext ex]
  let Y:=s.meter.eval ∘ d
  have pc:=s.price_continuous
  have closed:IsClosed {X:V→s.X |
      s.price (fun v=>cadd (X v) (Y v))=cadd (s.price X) (s.price Y)} :=
    isClosed_eq (pc.comp (continuous_pi fun i=>(continuous_apply i).cadd continuous_const)) (pc.cadd continuous_const)
  exact closed.mem_of_tendsto lim (.of_forall fun n =>
    (opt.atom_good (q n) e d (fun v=>(hd' v).mono avoid)).2)
end Optimal
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
structure Batch (u:Param) (n k:ℕ) where
  packet:Step n k→Packet u
  disj:Pairwise (fun i j=>Disjoint (packet i).bits (packet j).bits)
  l:Layout u (Word u n k)
  mark (x):l.mark x=fun i=>(packet i).full x
lemma Batch.exists_batch (u:Param) (n k:ℕ):Nonempty (Batch u n k):=by
  obtain ⟨p,h,-⟩:=Packet.exists_family u (Step n k) infinite_univ
  let r:Reg (Word u n k):=Reg.pi (fun i=>(p i).full) h
  have:∃ a:ℕ,Nat.card u.Γ=2^a:=by
    rw [u.card_Γ,u.D_dyadic, ← pow_mul];exact ⟨_,rfl⟩
  obtain ⟨y,d⟩:=Reg.exists_disjoint this.choose_spec r.bits
  exact ⟨p,h,⟨y,r,d⟩,fun _=>rfl⟩
namespace Batch
variable (b:Batch u n k)
abbrev bits (i:Step n k):Set ℕ:=(b.packet i).bits
lemma disjoint:Pairwise (fun i j=>Disjoint (b.bits i) (b.bits j)) :=
  fun _ _ h=>Finset.disjoint_coe.mpr (b.disj h)
lemma tag_eq (q e) :
    tags q e ∘ b.l.mark=fun x i=>(b.packet i).tag q e x:=by
  funext x i
  rw [Function.comp_apply,b.mark]
  rfl
lemma balanced (q e):Balanced (tags q e ∘ b.l.mark):=by
  rw [b.tag_eq]
  exact Balanced.pi (fun _=>Packet.balanced_tag ..) (fun _=>Packet.tag_dep ..) b.disjoint
lemma locs_eq (x):locs (b.l.mark x)=fun i=>(b.packet i).m x:=by
  rw [b.mark];rfl
lemma m_dep (i):DependsOn (b.packet i).m (b.bits i) :=
  fun _ _ h=>(b.packet i).m.dep (fun _ hj=>h _ ((b.packet i).m_subset hj))
lemma m_bal:Balanced (fun x i=>(b.packet i).m x) :=
  Balanced.pi (fun _=>Reg.balanced _) b.m_dep b.disjoint
lemma full_bal:Balanced (fun x i=>(b.packet i).full x) :=
  Balanced.pi (fun _=>Reg.balanced _) (fun _=>Reg.dep _) b.disjoint
end Batch
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
namespace Code
variable (c:Code u k) (s:Site w B) (l:Layout u (Word u n k))
def endpoint (j:Fin (n+1)):s.X :=
  dil (√u.g)⁻¹ (s.meter.read (c.tRead l j))
def moving (j:Fin n) (i:Fin (k+1)):s.X :=
  dil (√u.g)⁻¹ (s.meter.read (c.midRead l j i))
def base (j:Fin (n+1)):s.X :=
  dil (√u.g)⁻¹ (s.meter.read (c.r l j))
lemma endpoint_add (j) :
    c.endpoint s l j=cadd (c.base s l j) (signal s l):=by
  unfold endpoint base signal
  rw [← dil_cadd]
  exact congrArg _ (s.meter.read_prod (c.balanced_t l j))
lemma moving_tail (j i) :
    dist (c.moving s l j i) (trim (c.base s l j.castSucc) (c.moving s l j i))≤tail:=by
  have joint:s.meter.read (c.midRead l j i) =
      cadd (s.meter.read (c.r l j.castSucc)) (s.meter.read (c.minus l j i)) :=
    s.meter.read_prod (c.balanced_mid l j i)
  unfold moving base
  rw [joint,dil_cadd]
  exact dist_trim_le s _
    ((s.meter.ch_read (c.balanced_minus l j i) (dependsOn_univ _)).dil _)
    (unit_read s (c.balanced_minus l j i))
lemma span:dist (c.endpoint s l (Fin.last n)) (c.endpoint s l 0) = √n:=by
  have refines (x y) (h:c.tRead l (Fin.last n) x=c.tRead l (Fin.last n) y) :
      c.tRead l 0 x=c.tRead l 0 y:=by
    simp only [tRead,r,Function.comp_apply,pref_last,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  have card :
      (Nat.card (Pref u n k (Fin.last n)×u.Γ):ℝ) =
        (Nat.card (Pref u n k 0×u.Γ):ℝ)*(Nat.card u.Γ:ℝ)^n:=by
    unfold Pref
    simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Fin.val_last,Fin.val_zero,
      pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow]
    ring
  have h₁:(Nat.card (Pref u n k 0×u.Γ):ℝ)≠0:=by
    exact_mod_cast (c.balanced_t l 0).card_pos.ne'
  have h₂:(Nat.card u.Γ:ℝ)≠0:=by exact_mod_cast Nat.card_pos.ne'
  unfold endpoint
  rw [dist_dil (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,s.meter.dist_read_sq (c.balanced_t l _) (c.balanced_t l _) refines,
    card,Real.log_mul h₁ (pow_ne_zero _ h₂),Real.log_pow,add_sub_cancel_left,s.normalized,
    inv_pow,Real.sq_sqrt u.g_pos.le, ← Param.g,Real.sq_sqrt (by positivity)]
  rw [one_mul,mul_left_comm,inv_mul_cancel₀ u.g_pos.ne',mul_one]
lemma reset (j) :
    cadd (c.moving s l j (Fin.last k)) (signal s l)=c.endpoint s l j.succ:=by
  obtain ⟨e,he⟩:=c.renewal l j
  have joint:=(c.balanced_t l j.succ).equiv e
  simp_rw [he] at joint
  have read:=s.meter.read_equiv (c.balanced_t l j.succ) e
  simp_rw [he] at read
  rw [s.meter.read_prod joint] at read
  unfold moving signal endpoint
  rw [← dil_cadd,read]
def schedule:Schedule s.meter (moves l c.τ) (signal s l) where
  T:=c.endpoint s l
  D:=c.moving s l
  A j:=c.base s l j.castSucc
  ch_S:=(ch_signal s l).mono (subset_univ _)
  ch_D j i:=(s.meter.ch_read (c.balanced_mid l j i) (dependsOn_univ _)).dil _
  start j:=by rw [moving,mid_zero,endpoint]
  renew:=c.reset s l
  span:=(c.span s l).le
  tail_le:=c.moving_tail s l
  exists_move _ _ _:=range_nonempty _
  step_D j i b g hg:=by
    unfold moving
    rw [Meter.act,gateAct_dil, ← Meter.act,s.meter.act_read g (c.balanced_mid l _ _) (c.balanced_mid l _ _)
      (c.step_mid l j i b g hg)]
  step_A j i b g hg:=by
    unfold base
    rw [Meter.act,gateAct_dil, ← Meter.act,s.meter.act_read g (c.balanced_r l _)
      (c.balanced_r l j.castSucc) (by simp [c.fixed_r l j i b g hg])]
end Code
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
namespace Stage.Obj.Hom
variable {C:Stage} {X:C.Obj} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)}
lemma projector_apply (hf:f*f=f) {x} (hx:x∈f.range):f x=x:=by
  obtain ⟨y,rfl⟩:=mem_range.mp hx
  rw [← mul_apply,hf]
lemma projector_map_eq (hf:f*f=f) {U} (h:U≤f.range):f.map U=U :=
  le_antisymm (map_le.mpr fun _ hx=>by rw [projector_apply hf (h hx)];exact hx)
    (fun _ hx=>mem_map.mpr ⟨_,hx,projector_apply hf (h hx)⟩)
lemma projector_disjoint (hf:f*f=f):f.range⊓f.ker = ⊥ :=
  bot_unique fun _ hx =>
    (projector_apply hf hx.1).symm.trans hx.2
end Stage.Obj.Hom
namespace WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable {A:W.Bundle} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj A.obj)} {X Y:A.obj.Cut}
lemma Integral.deg_sup (h:A.Integral A f) (hf:f*f=f)
    (hx:X≤f.ker) (hy:Y≤f.range) :
    A.deg (X⊔Y)=A.deg X+A.deg Y:=by
  have k:Y⊓f.ker = ⊥ :=
    bot_unique ((inf_le_inf hy le_rfl).trans (Hom.projector_disjoint hf).le)
  apply le_antisymm
  · have p:=Integral.map h (X⊔Y)
    have mx:f.map X = ⊥ := bot_unique ((f.gc ..).mpr hx)
    rwa [sup_inf_assoc_of_le _ hx,k,sup_bot_eq,Hom.map_sup,mx,
      Hom.projector_map_eq hf hy,bot_sup_eq] at p
  · have p:=A.supermod X Y
    have:X⊓Y = ⊥ :=
      bot_unique ((le_inf inf_le_right (inf_le_left.trans hx)).trans k.le)
    rwa [this,A.deg_bot,zero_add] at p
end WC.Bundle
namespace Ortho
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable {A:W.Bundle} {ι:Type*} [Fintype ι]
variable {p:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj A.obj)} (hp:Ortho p)
  (hint:∀ i,A.Integral A (p i))
include hp hint
lemma deg_iSup {X:ι→A.obj.Cut} (hx:∀ i,X i≤(p i).range) :
    A.deg (⨆ i,X i) = ∑ i,A.deg (X i):=by
  classical
  suffices ∀ s:Finset ι,A.deg (s.sup X) = ∑ i∈s,A.deg (X i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty=>simp [A.deg_bot]
  | insert i s hi ih =>
    have hk:s.sup X≤(p i).ker:=by
      refine Finset.sup_le fun j hj=>(hx j).trans ?_
      rintro x he
      obtain ⟨y,rfl⟩:=Hom.mem_range.mp he
      rw [Hom.mem_ker, ← Hom.mul_apply,hp.mul (ne_of_mem_of_not_mem hj hi).symm,Hom.zero_apply]
    rw [Finset.sup_insert,sup_comm,(hint i).deg_sup (hp.sq i) hk (hx i),ih,
      Finset.sum_insert hi,add_comm]
lemma price_iSup {X:ι→A.obj.Cut} (hx:∀ i,X i≤(p i).range)
    (hg:∀ i,A.Good (X i)) :
    A.price (⨆ i,X i) = ∑ i,A.price (X i):=by
  apply WC.Bundle.price_eq
  rw [hp.deg_iSup hint hx]
  simp only [fun i=>(hg i).price]
  exact (map_sum WithBot.addHom (fun i=>A.price (X i)) _).symm
variable (h1 : ∑ i,p i=1) {X:A.obj.Cut}
include h1
lemma price_eq_sum (hx:A.Good X) (hs:∀ i,(p i).Stable X) :
    A.price X = ∑ i,A.price ((p i).map X):=by
  rw [← hp.price_iSup hint (fun i=>(p i).map_le_range X)
    (fun i=>(hint i).rational.map hx),iSup_map h1 hs]
lemma mass_eq_sum :
    A.mass = ∑ i,A.price (p i).range :=
  hp.price_eq_sum hint h1 A.good_top (fun _=>le_top)
end Ortho
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
open OAI.NumberTheory.RFS OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
lemma OAI.NumberTheory.RFS.Stage.Obj.Hom.graphOn_top {C:Stage} {X Y:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    f.graphOn ⊤ = f.graph:=by simp [Obj.Hom.graphOn]
lemma OAI.NumberTheory.RFS.Stage.Obj.Hom.len_graph {C:Stage} {X Y:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    len f.graph=X.vol:=by rw [← f.graphOn_top,Obj.Hom.len_graphOn,len_top]
end
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
@[simp] theorem rank_loc (v):(A.loc v).rank=A.obj.vol:=by
  simpa [A.red_top] using A.rank_red v ⊤
lemma len_trace (v) {d} (hd:0≤d) (X) :
    len (A.trace v d X)=len X*d:=by
  rw [Contour.trace,Tower.Sub.len_cut_down _ _ hd,W.unit,one_mul,rank_red]
omit [W.Sound] in
lemma trace_mono (v d):Monotone (A.trace v d) :=
  fun _ _ h=>Tower.Sub.cut_mono (A.red_mono v h) _ _
@[simp] theorem trace_top (v d):A.trace v d ⊤ = ⊤ := by simp [Contour.trace,A.red_top,A.red_bot]
@[simp] theorem trace_bot (v d):A.trace v d ⊥ = ⊥ := by simp [Contour.trace,A.red_top,A.red_bot]
variable {A B} {C D:W.Bundle} {f f':(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {v:V}
  {g g':(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
omit [W.Sound] in
lemma sync_iff:A.Sync B f v g↔(A.prod B).red v f.graph=g.graph:=by
  rw [show (A.prod B).red v f.graph=g.graph ↔
          ∀ z,z∈(A.prod B).red v f.graph↔z∈g.graph from
        ⟨fun e z=>by rw [e],Tower.Sub.ext⟩]
  simp -index only [Tower.Hom.mem_graph]
  exact ⟨fun h z=>h _ _,fun h x y=>h (x,y)⟩
omit [W.Sound] in
lemma Sync.graph (h:A.Sync B f v g):(A.prod B).red v f.graph=g.graph :=
  sync_iff.mp h
lemma sync_of_le (h:(A.prod B).red v f.graph≤g.graph) :
    A.Sync B f v g :=
  sync_iff.mpr (Tower.Sub.eq_of_rank h (by rw [rank_red,Obj.Hom.len_graph];simp))
lemma sync_of_ge (h:g.graph≤(A.prod B).red v f.graph) :
    A.Sync B f v g :=
  sync_iff.mpr (Tower.Sub.eq_of_rank h (by rw [rank_red,Obj.Hom.len_graph];simp)).symm
lemma Sync.prod {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj C.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (C.loc v))}
    (h:A.Sync B f v g) (k:A.Sync C f' v g') :
    A.Sync (B.prod C) (f.prod f') v (g.prod g'):=by
  convert ((B.spec_inl C v).sync.comp h).add ((B.spec_inr C v).sync.comp k) using 1
  · exact Obj.Hom.ext fun _=>(Prod.ext (add_zero _) (zero_add _)).symm
  · exact Tower.Hom.ext fun _=>(Prod.ext (add_zero _) (zero_add _)).symm
lemma Sync.prodMap {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj D.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (C.loc v) (D.loc v))}
    (h:A.Sync B f v g) (k:C.Sync D f' v g') :
    (A.prod C).Sync (B.prod D) (f.prodMap f') v (g.prodMap g') :=
  (h.comp (A.spec_fst C v).sync).prod (k.comp (A.spec_snd C v).sync)
lemma Sync.of_comp_injective {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj C.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (B.loc v) (C.loc v))}
    (h:B.Sync C f' v g') (hi:Function.Injective g')
    (k:A.Sync C (f'.comp f) v (g'.comp g)):A.Sync B f v g:=by
  apply sync_of_le
  rintro ⟨x,y⟩ hx
  rw [Tower.Hom.mem_graph]
  exact hi ((k _ _).mp (((A.spec_id v).sync.prodMap h).carries
    (Obj.Hom.map_le.mpr fun _ hz=>congrArg f' (Obj.Hom.mem_graph.mp hz)) hx))
lemma Sync.of_comp_surjective {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj A.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (C.loc v) (A.loc v))}
    (h:C.Sync A f' v g') (hs:Function.Surjective g')
    (k:C.Sync B (f.comp f') v (g.comp g')):A.Sync B f v g:=by
  apply sync_of_ge
  rintro ⟨x,y⟩ hx
  obtain ⟨x,rfl⟩:=hs x
  have hx':=(k x y).mpr ((Tower.Hom.mem_graph g).mp hx)
  exact (h.prodMap (B.spec_id v).sync).carries
    (Obj.Hom.map_le.mpr fun _ hz=>hz) hx'
lemma Sync.inverse {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (B.loc v) (A.loc v))}
    (h:A.Sync B f v g)
    (l:Function.LeftInverse f' f)
    (l':Function.LeftInverse g' g)
    (r':Function.RightInverse g' g) :
    B.Sync A f' v g':=by
  apply h.of_comp_surjective r'.surjective
  rw [show f'.comp f=A.obj.id from Obj.Hom.ext l,
    show g'.comp g=(A.loc v).id from Tower.Hom.ext l']
  exact (A.spec_id v).sync
lemma Sync.leftInverse {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (B.loc v) (A.loc v))}
    (h:A.Sync B f v g) (k:B.Sync A f' v g') (l:Function.LeftInverse f' f) :
    Function.LeftInverse g' g:=by
  have h':=k.comp h
  rw [show f'.comp f=A.obj.id from Obj.Hom.ext l] at h'
  exact DFunLike.congr_fun (h'.unique (A.spec_id v).sync)
namespace Spec
lemma carries (h:A.Spec B f v g) {X Y} (k:f.map X≤Y) :
    g.Carries (A.red v X) (B.red v Y):=h.sync.carries k
lemma bar_map_le (h:A.Spec B f v g) (d) {X Y} (k:f.map X≤Y) :
    (h.bar d).map (A.trace v d X)≤B.trace v d Y:=by
  rw [Obj.Hom.map_le]
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Tower.Sub.mem_cut.mp hz
  rw [bar,Tower.Hom.win_cls]
  exact Tower.Sub.mem_cut.mpr ⟨_,h.carries k hx,rfl⟩
lemma comp {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj C.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (B.loc v) (C.loc v))}
    (h:B.Spec C f' v g') (k:A.Spec B f v g):A.Spec C (f'.comp f) v (g'.comp g) :=
  ⟨h.sync.comp k.sync,h.sends.comp k.sends⟩
lemma add (h:A.Spec B f v g) (k:A.Spec B f' v g'):A.Spec B (f+f') v (g+g') :=
  ⟨h.sync.add k.sync,h.sends.add k.sends⟩
lemma neg (h:A.Spec B f v g):A.Spec B (-f) v (-g) :=
  ⟨h.sync.neg,h.sends.neg⟩
lemma sub (h:A.Spec B f v g) (k:A.Spec B f' v g'):A.Spec B (f-f') v (g-g'):=by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg
lemma prod {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj C.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (C.loc v))}
    (h:A.Spec B f v g) (k:A.Spec C f' v g') :
    A.Spec (B.prod C) (f.prod f') v (g.prod g') :=
  ⟨h.sync.prod k.sync,fun _ hx=>⟨h.sends hx,k.sends hx⟩⟩
lemma prodMap {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj D.obj)} {g':(OAI.NumberTheory.RFS.Tower.Hom (C.loc v) (D.loc v))}
    (h:A.Spec B f v g) (k:C.Spec D f' v g') :
    (A.prod C).Spec (B.prod D) (f.prodMap f') v (g.prodMap g') :=
  ⟨h.sync.prodMap k.sync,fun _ hx=>⟨h.sends hx.1,k.sends hx.2⟩⟩
end OAI.NumberTheory.RFS.WC.Bundle.Spec
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound] {v:V} {A B:W.Bundle}
lemma Fee.sum {ι:Type*} {s:Finset ι} {f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {k:ι→ℝ}
    (h:∀ i∈s,A.Fee B (f i) (k i)) :
    A.Fee B (∑ i∈s,f i) (∑ i∈s,k i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using A.integral_zero B
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact h.1.add (ih h.2)
lemma Integral.sum {ι:Type*} {s:Finset ι} {f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    (h:∀ i∈s,A.Integral B (f i)) :
    A.Integral B (∑ i∈s,f i):=by
  simpa using Fee.sum (k:=fun _=>0) h
lemma Sync.sum {ι:Type*} {s:Finset ι} {f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    {k:ι→(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
    (h:∀ i∈s,A.Sync B (f i) v (k i)) :
    A.Sync B (∑ i∈s,f i) v (∑ i∈s,k i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (A.spec_zero B v).sync
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact h.1.add (ih h.2)
variable {ι:Type} {D D':ι→W.Bundle}
lemma Fee.pi [Fintype ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj ((D i).obj))} {k:ι→ℝ}
    (h:∀ i,A.Fee (D i) (f i) (k i)) :
    A.Fee (Bundle.pi D) (Obj.Hom.pi f) (∑ i,k i):=by
  classical
  rw [Obj.Hom.pi_eq_sum]
  refine Fee.sum fun i _ => ?_
  simpa using! Fee.comp (integral_single D i) (h i)
lemma Fee.piMap [Fintype ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((D i).obj) ((D' i).obj))} {k:ι→ℝ}
    (h:∀ i,(D i).Fee (D' i) (f i) (k i)) :
    (Bundle.pi D).Fee (Bundle.pi D') (Obj.Hom.piMap f) (∑ i,k i):=by
  refine Fee.pi fun i => ?_
  simpa using! Fee.comp (h i) (integral_eval D i)
lemma Fee.of_single [Fintype ι] [DecidableEq ι]
    {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((Bundle.pi D).obj) B.obj)} {k:ι→ℝ}
    (h:∀ i,(D i).Fee B (f.comp (Obj.single (fun i=>(D i).obj) i)) (k i)) :
    (Bundle.pi D).Fee B f (∑ i,k i):=by
  rw [← Obj.Hom.sum_comp_single f]
  refine Fee.sum fun i _ => ?_
  simpa using! Fee.comp (h i) (integral_eval D i)
lemma Integral.pi [Finite ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj ((D i).obj))}
    (h:∀ i,A.Integral (D i) (f i)) :
    A.Integral (Bundle.pi D) (Obj.Hom.pi f):=by
  let:=Fintype.ofFinite ι
  simpa using Fee.pi (k:=fun _=>0) h
lemma Integral.piMap [Finite ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((D i).obj) ((D' i).obj))}
    (h:∀ i,(D i).Integral (D' i) (f i)) :
    (Bundle.pi D).Integral (Bundle.pi D') (Obj.Hom.piMap f):=by
  let:=Fintype.ofFinite ι
  simpa using Fee.piMap (k:=fun _=>0) h
lemma Integral.of_single [Finite ι] [DecidableEq ι]
    {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((Bundle.pi D).obj) B.obj)}
    (h:∀ i,(D i).Integral B (f.comp (Obj.single (fun i=>(D i).obj) i))) :
    (Bundle.pi D).Integral B f:=by
  let:=Fintype.ofFinite ι
  simpa using Fee.of_single (k:=fun _=>0) h
lemma Sync.pi [Finite ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj ((D i).obj))}
    {g:∀ i,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) ((D i).loc v))}
    (h:∀ i,A.Sync (D i) (f i) v (g i)) :
    A.Sync (Bundle.pi D) (Obj.Hom.pi f) v (Tower.Hom.pi g):=by
  classical
  let:=Fintype.ofFinite ι
  rw [Obj.Hom.pi_eq_sum,Tower.Hom.pi_eq_sum]
  exact Sync.sum fun i _=>Sync.comp (spec_single D i v).sync (h i)
lemma Sync.piMap [Finite ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((D i).obj) ((D' i).obj))}
    {g:∀ i,(OAI.NumberTheory.RFS.Tower.Hom ((D i).loc v) ((D' i).loc v))}
    (h:∀ i,(D i).Sync (D' i) (f i) v (g i)) :
    (Bundle.pi D).Sync (Bundle.pi D') (Obj.Hom.piMap f) v (Tower.Hom.piMap g) :=
  Sync.pi fun i=>Sync.comp (h i) (spec_eval D i v).sync
lemma Sync.of_single [Finite ι] [DecidableEq ι]
    {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((Bundle.pi D).obj) B.obj)} {g:(OAI.NumberTheory.RFS.Tower.Hom ((Bundle.pi D).loc v) (B.loc v))}
    (h:∀ i,(D i).Sync B (f.comp (Obj.single (fun i=>(D i).obj) i)) v
      (g.comp (Tower.single (fun i=>(D i).loc v) i))) :
    (Bundle.pi D).Sync B f v g:=by
  let:=Fintype.ofFinite ι
  rw [← Obj.Hom.sum_comp_single f, ← Tower.Hom.sum_comp_single g]
  exact Sync.sum fun i _=>Sync.comp (h i) (spec_eval D i v).sync
lemma red_pi [Finite ι] (D:ι→W.Bundle) (X:∀ i,(D i).obj.Cut) (v) :
    (pi D).red v (Cut.pi X)=Tower.Sub.pi (fun i=>(D i).red v (X i)):=by
  classical
  let:=Fintype.ofFinite ι
  apply le_antisymm
  · intro y hy
    exact Tower.Sub.mem_pi.mpr fun i =>
      (spec_eval D i v).sync.carries (Cut.eval_map_pi X i).le hy
  · intro y hy
    rw [← Tower.sum_single y]
    apply ((Bundle.pi D).red v (Cut.pi X)).sg.sum_mem
    intro i _
    apply (spec_single D i v).sync.carries _ (Tower.Sub.mem_pi.mp hy i)
    refine Obj.Hom.map_le.mpr fun x hx=>Cut.mem_pi.mpr fun j => ?_
    rcases eq_or_ne j i with rfl|hne
    · rwa [Obj.single_apply_same]
    · rw [Obj.single_apply_of_ne hne]
      exact (X j).sg.zero_mem
end WC.Bundle
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tensor
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Filter Topology
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
namespace Optimal
variable (s:Site w B)
def field (A:Set ℕ):=closure {x | s.Term A x}
def lattice (A:Set ℕ):CompleteSublattice (Obj s.X):=by
  refine .rankOfClosed {c | ind c∈field s A} ?_ ?_ ?_ ?_
    (isClosed_closure.preimage continuous_ind)
  · rw [Set.mem_ofPred,ind_bot]
    exact subset_closure (show s.Term A 0 from .zero)
  · rw [Set.mem_ofPred,ind_top]
    exact subset_closure (show s.Term A _ from .shift .zero _)
  · intro c d hc hd
    rw [Set.mem_ofPred,ind_sup]
    exact map_mem_closure₂ continuous_sup hc hd (fun _ h _ k=>Site.Term.sup h k)
  · intro c d hc hd
    rw [Set.mem_ofPred,ind_inf]
    exact map_mem_closure₂ continuous_inf hc hd (fun _ h _ k=>Site.Term.inf h k)
variable {s} {A D:Set ℕ}
lemma lives {x} (hx:s.Term A x):Lives (lattice s A) x :=
  fun t=>isClosed_closure.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    subset_closure (show s.Term A _ from
      (((hx.dil _).shift _).inf (.shift .zero _)).sup (.shift .zero _)))
lemma chamber {x} (hx:s.meter.Ch A x):Lives (lattice s A) x:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [← s.law.diag]
  exact lives (.atom (fun _=>z) (fun _=>hz))
variable (opt:Optimal score s)
include opt
lemma field_pair (h:Disjoint A D) {x y}
    (hx:x∈field s A) (hy:y∈field s D) :
    pair x y=len x*len y:=by
  have extend (z:s.X) (hz:s.Term A z):pair z y=len z*len y:=by
    have cl:IsClosed {w | pair z w=len z*len w}:=isClosed_eq (continuous_const.pair continuous_id) (continuous_const.mul continuous_len)
    exact closure_minimal (fun _ hw=>opt.term_pair h hz hw) cl hy
  have cl:IsClosed {z | pair z y=len z*len y}:=isClosed_eq (continuous_id.pair continuous_const) (continuous_len.mul continuous_const)
  exact closure_minimal (fun _=>extend _) cl hx
def block (opt:Optimal score s):BlockSystem (Obj s.X) where
  total_eq:=s.total_one
  lattice:=lattice s
  mono _ _ le _ hx:=closure_mono (fun _ h=>Site.Term.mono h le) hx
  indep h _ _ hx hy:=by
    rw [← pair_ind, ← len_ind, ← len_ind]
    exact opt.field_pair h hx hy
def pre (opt:Optimal score s):Pre s where
  block:=opt.block
  ch_on:=chamber
  price_on {_} {x} hx:=by
    choose c hc eq using hx
    rw [← show s.meter.eval ∘ c=x from funext eq]
    exact lives (.atom c hc)
  price_add:=opt.price_add
  tensor:=by
    intro A D h x x' y y' hx hx' hy hy'
    exact opt.block.dist_sq_add h
      (chamber (s.meter.ch_eval hx)) (chamber (s.meter.ch_eval hy))
      (chamber (s.meter.ch_eval hx')) (chamber (s.meter.ch_eval hy')) (by simp)
end Optimal
lemma select {M:Type*} {s:M→Site w B} (space:Space s):Selection s:=by
  intro g fee init
  obtain ⟨m,opt,often⟩:=exists_optimal space fee init score (fun f=>score_transfer f)
  exact ⟨m,⟨opt.pre⟩,often⟩
end OAI.NumberTheory.RFS.Tensor
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
namespace Code
variable {s:Site w B} (c:Code u k) (T:TensorModel s)
  (q:V→Fin u.d→u.Γ) (e:Fin u.d→ℤ)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma endpoint_pair (l:Layout u (Word u n k))
    (hb:∀ v,Balanced (tags (q v) e ∘ l.mark)) (j) :
    pair (T.phi (testR s q l e)) (c.endpoint s l j) =
      (multiplier u*(√u.g)⁻¹) *
        pair (T.phi (fun v=>s.meter.read (tags (q v) e ∘ l.mark)))
          (s.meter.read (c.r l j)):=by
  have hD:=Finset.disjoint_coe.mpr l.disj.symm
  have hA:T.block.On l.mark.bits (c.base s l j) :=
    T.ch_on ((s.meter.ch_read (c.balanced_r l j) (c.dep_r l j)).dil _)
  have split:=T.block.pair_rect hD (T.phi_on (ch_testR s hb)) (T.block.on_zero _)
    hA (T.ch_on (ch_signal ..))
  rw [len_signal,len_zero,pair_zero_left,cadd_zero,mul_zero,zero_mul,add_zero,add_zero,add_zero] at split
  rw [endpoint_add,split]
  unfold testR base
  rw [T.dilate,pair_dil_left (by unfold multiplier;(have:=u.P_pos;have:=u.L_pos;have:=u.h_pos;positivity)),pair_dil_right (by positivity),
    mul_assoc]
variable (b:Batch u n k)
lemma start_read :
    s.meter.read (c.r b.l 0)=s.meter.read (fun x i=>(b.packet i).m x) :=
  s.meter.read_congr (c.balanced_r _ _) b.m_bal fun x y=>by
    simp [r,pref_zero_iff,b.locs_eq]
lemma stop_read :
    s.meter.read (c.r b.l (Fin.last n))=s.meter.read (fun x i=>(b.packet i).full x) :=
  s.meter.read_congr (c.balanced_r _ _) b.full_bal fun x y=>by
    simp [r,pref_last,b.mark]
lemma identity [EdgeCollision] (p:Packet u) :
    pair (T.phi (testR s q b.l e)) (c.endpoint s b.l (Fin.last n)) -
      pair (T.phi (testR s q b.l e)) (c.endpoint s b.l 0) =
    (multiplier u*(√u.g)⁻¹)*(n*k*T.digit q p e):=by
  have ep:=c.endpoint_pair T q e b.l (fun _=>b.balanced ..)
  rw [ep,ep, ← mul_sub,stop_read,start_read]
  congr 1
  simp_rw [b.tag_eq]
  rw [T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _=>Packet.balanced_tag ..)
        (fun _ _=>Packet.tag_dep ..) (fun _=>Reg.balanced _) (fun _=>Reg.dep _),
    T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _=>Packet.balanced_tag ..)
        (fun _ _=>Packet.tag_dep ..) (fun _=>Reg.balanced _) b.m_dep,
    ← Finset.sum_sub_distrib]
  change ∑ i,T.digit q (b.packet i) e=_
  simp_rw [fun i=>EdgeCollision.digit_eq T q (b.packet i) p e]
  simp [Step]
end Code
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Activation
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
namespace WC.Bundle
variable (A:W.Bundle)
abbrev stock:Set A.obj.Cut:={X | A.Good X}
lemma base_stock:IsBasisLattice A.stock where
  supClosed _ x _ y:=Good.sup x y
  infClosed _ x _ y:=Good.inf x y
  top_mem:=A.good_top
  bot_mem:=A.good_bot
def debt (X:A.obj.Cut) := -A.price X
def balance (X:A.obj.Cut):=A.mass - A.price X
omit [W.Sound] in
lemma balance_eq:A.balance=deficit A.debt :=
  funext fun X=>by simp [deficit,balance,debt,sub_eq_add_neg,add_comm]
lemma debt_bot:A.debt ⊥ = 0:=by simp [debt]
lemma debt_submod:∀ X∈A.stock, ∀ Y∈A.stock,
    A.debt (X⊓Y)+A.debt (X⊔Y)≤A.debt X+A.debt Y:=by
  intro X hx Y hy
  have hx:A.Good X:=hx
  have hy:A.Good Y:=hy
  rw [debt,debt,debt,debt, ← neg_add, ← neg_add,neg_le_neg_iff,
    ← WithBot.coe_le_coe,WithBot.coe_add,WithBot.coe_add,
    ← hx.price, ← hy.price, ← (hx.sup hy).price, ← (hx.inf hy).price]
  exact A.supermod X Y
def Funded:Prop:=∀ X,A.deg X ≤ ↑A.mass
variable {A}
omit [W.Sound] in
lemma Funded.balance_nonneg (h:A.Funded) {X} (hx:A.Good X):0≤A.balance X:=by
  rw [balance,sub_nonneg, ← WithBot.coe_le_coe, ← hx.price]
  exact h X
lemma Funded.goodCost (h:A.Funded):GoodCost A.stock A.debt where
  base:=A.base_stock
  bot:=A.debt_bot
  submod:=A.debt_submod
  nonneg _ hx:=by rw [← A.balance_eq];exact h.balance_nonneg hx
end WC.Bundle
namespace Ortho
lemma separates {A:W.Bundle} {ι:Type} [Fintype ι] {p:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj A.obj)}
    (hp:Ortho p) (hi:∀ i,A.Integral A (p i)) (h1 : ∑ i,p i=1) :
    (hp.blocks h1).Separates A.stock A.debt where
  base:=A.base_stock
  block_mem i:=(hi i).rational.range
  bot:=A.debt_bot
  submod:=A.debt_submod
  sum_le_top:=by
    simp [WC.Bundle.debt,blocks_block,hp.mass_eq_sum hi h1]
end Ortho
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace WC.Bundle
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound] {A B:W.Bundle}
lemma bar_id (A:W.Bundle) (v d) :
    (A.spec_id v).bar d=(A.bar v d).id:=by
  apply Obj.Hom.ext
  intro z
  obtain ⟨x,rfl⟩:=(A.base v).cls_surj _ z
  rw [Spec.bar,Tower.Hom.win_cls]
  rfl
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj A.obj)} {v:V}
  {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))} {g':(OAI.NumberTheory.RFS.Tower.Hom (B.loc v) (A.loc v))}
namespace Spec
lemma bar_leftInverse (h:A.Spec B f v g) (h':B.Spec A f' v g')
    (l:Function.LeftInverse f' f) (d) :
    Function.LeftInverse (h'.bar d) (h.bar d):=by
  intro z
  obtain ⟨x,rfl⟩:=(A.base v).cls_surj _ z
  rw [bar,bar,Tower.Hom.win_cls,Tower.Hom.win_cls]
  exact congrArg _ (Subtype.ext (h.sync.leftInverse h'.sync l x))
lemma bar_map_eq (h:A.Spec B f v g) (h':B.Spec A f' v g')
    (l:Function.LeftInverse f' f) {d} (hd:0≤d) (X) :
    (h.bar d).map (A.trace v d X)=B.trace v d (f.map X):=by
  apply eq_of_len_eq (h.bar_map_le d le_rfl)
  rw [Obj.Hom.len_map_of_injective (h.bar_leftInverse h' l d).injective,
    A.len_trace _ hd,B.len_trace _ hd,Obj.Hom.len_map_of_injective l.injective]
lemma dist_trace_map (h:A.Spec B f v g) (h':B.Spec A f' v g')
    (l:Function.LeftInverse f' f) {d} (hd:0≤d) (X Y) :
    dist (B.trace v d (f.map X)) (B.trace v d (f.map Y)) =
      dist (A.trace v d X) (A.trace v d Y):=by
  have hi:=(h.bar_leftInverse h' l d).injective
  rw [← h.bar_map_eq h' l hd, ← h.bar_map_eq h' l hd,
    dist_eq_d1,dist_eq_d1,d1_eq,d1_eq,Obj.Hom.gap_map_eq hi,Obj.Hom.gap_map_eq hi]
end Spec
lemma Integral.dist_trace_map (h:A.Integral B f) (h':B.Integral A f')
    (l:Function.LeftInverse f' f) (v) {d} (hd:0≤d) (X Y) :
    dist (B.trace v d (f.map X)) (B.trace v d (f.map Y)) =
      dist (A.trace v d X) (A.trace v d Y) :=
  (h.specialize v).dist_trace_map (h'.specialize v) l hd X Y
lemma grade_trace (A:W.Bundle) (v) {d} (hd:0≤d):Grade d (A.trace v d) :=
  ⟨hd,A.trace_top _ _,A.trace_mono _ _,fun X=>(A.len_trace v hd X).trans (mul_comm ..)⟩
end WC.Bundle
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
variable {A B} {C:W.Bundle} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {k:ℝ}
lemma Integral.map_eq_of_mass (h:A.Integral B f)
    (hi:Function.Injective f) (he:B.deg f.range≤A.deg ⊤) (X) :
    B.deg (f.map X)=A.deg X:=by
  apply le_antisymm _ (h.map_inj hi X)
  have t:=h.grade ⊤ (f.map X)
  rw [top_inf_eq,Obj.Hom.comap_map_of_injective hi,Obj.Hom.map_top,
    sup_eq_left.mpr (f.map_le_range X)] at t
  apply (WithBot.add_le_add_iff_left A.good_top).mp
  exact t.trans ((add_le_add_right he _).trans (add_comm ..).le)
lemma fee_of_post_mono {i:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj C.obj)}
    (h:B.Integral C i) (hi:Function.Injective i)
    (he:C.deg i.range≤B.deg ⊤)
    (hf:A.Fee C (i.comp f) k):A.Fee B f k:=by
  let u:=A.obj.id.prodMap i
  have hu:Function.Injective u :=
    fun _ _ e=>Prod.ext (without_expected_type congrArg Prod.fst e) (hi (without_expected_type congrArg Prod.snd e))
  have ur:u.range=(⊤ : A.obj.Cut).prod i.range:=by
    apply Obj.Cut.ext;rintro ⟨x,y⟩
    rw [Obj.Hom.mem_range,Cut.mem_prod,Obj.Hom.mem_range]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩;cases h
      exact ⟨trivial,y,rfl⟩
    · rintro ⟨_,z,rfl⟩;exact ⟨(x,z),rfl⟩
  have um:u.map f.graph=(i.comp f).graph:=by
    apply Obj.Cut.ext;rintro ⟨x,y⟩
    rw [Obj.Hom.mem_map]
    change _↔i (f x)=y
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩;cases e
      exact congrArg i h
    · rintro rfl;exact ⟨_,f.graph_mem x,rfl⟩
  have ue:(A.prod C).deg u.range≤(A.prod B).deg ⊤ := by
    rw [ur,deg_prod, ← Cut.prod_top_top (X:=A.obj) (Y:=B.obj),deg_prod]
    exact add_le_add_right he _
  rw [Fee, ← (A.integral_id.prodMap h).map_eq_of_mass hu ue,um]
  exact hf
lemma fee_of_pre_epi {p:(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj A.obj)}
    (h:C.Integral A p) (hs:Function.Surjective p)
    (he:C.deg p.ker+A.deg ⊤ ≤ C.deg ⊤)
    (hf:C.Fee B (f.comp p) k):A.Fee B f k:=by
  let u:=p.prodMap B.obj.id
  have um:u.map (f.comp p).graph=f.graph:=by
    apply Obj.Cut.ext;rintro ⟨x,y⟩
    rw [Obj.Hom.mem_map]
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩;cases e;exact h
    · obtain ⟨x,rfl⟩:=hs x
      exact fun h=>⟨(x,y),h,rfl⟩
  have ker:(f.comp p).graph⊓u.ker=p.ker.prod ⊥ := by
    apply Obj.Cut.ext;rintro ⟨x,y⟩
    change (f (p x)=y∧(p x,y)=(0,0))↔p x=0∧y=0
    simp +contextual
  have t:=(h.prodMap B.integral_id).map (f.comp p).graph
  rw [ker,um,deg_prod,deg_bot,add_zero] at t
  apply (WithBot.add_le_add_iff_left h.rational.ker).mp
  rw [← add_assoc]
  exact he.trans (le_trans hf (add_le_add_left t _))
lemma fee_incl_iff {U:B.obj.Cut} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj U.sub)} (h:B.Good U) :
    A.Fee (B.sub U h) f k↔A.Fee B (U.incl.comp f) k:=by
  have hi:=B.integral_incl U h
  constructor
  · intro hf
    exact hi.comp_fee hf
  intro hf
  refine fee_of_post_mono (B:=B.sub U h) (f:=f) hi U.incl_injective ?_ hf
  rw [deg_sub,Obj.Hom.map_top]
lemma fee_proj_iff {U:A.obj.Cut} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom U.quot B.obj)} (h:A.Good U) :
    (A.quot U h).Fee B f k↔A.Fee B (f.comp U.proj) k:=by
  have hp:=A.integral_proj U h
  constructor
  · intro hf
    exact hf.comp_integral hp
  intro hf
  refine fee_of_pre_epi (A:=A.quot U h) (f:=f) hp U.proj_surjective ?_ hf
  rw [Cut.ker_proj,h.price,deg_top,deg_top,mass_quot,← WithBot.coe_add,add_sub_cancel]
lemma integral_inclWith (A:W.Bundle) (U R e h) :
    (A.subWith U R e h).Integral A U.incl:=by
  obtain rfl:=funext e
  exact A.integral_incl U h
lemma spec_inclWith (A:W.Bundle) (U R e h v) :
    (A.subWith U R e h).Spec A U.incl v (R v).incl:=by
  obtain rfl:=funext e
  exact A.spec_incl U h v
lemma fee_inclWith_iff {U:B.obj.Cut} {R e h} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj U.sub)} :
    A.Fee (B.subWith U R e h) f k↔A.Fee B (U.incl.comp f) k:=by
  obtain rfl:=funext e
  exact fee_incl_iff h
section
variable (U:A.obj.Cut) (X:B.obj.Cut) (hu:A.Good U) (hx:B.Good X)
variable {v:V} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
lemma Fee.subMapWith (h:A.Fee B f k) (hl:f.map U≤X) {R r S s} :
    (A.subWith U R r hu).Fee (B.subWith X S s hx) (f.subMap U X hl) k :=
  fee_inclWith_iff.mpr (h.comp_integral (A.integral_inclWith U R r hu))
lemma Fee.subMap (h:A.Fee B f k) (hl:f.map U≤X) :
    (A.sub U hu).Fee (B.sub X hx) (f.subMap U X hl) k :=
  h.subMapWith U X hu hx hl
lemma Fee.quotMap (h:A.Fee B f k) (hl:f.map U≤X) :
    (A.quot U hu).Fee (B.quot X hx) (f.quotMap U X hl) k :=
  (fee_proj_iff _).mpr ((B.integral_proj X hx).comp_fee h)
lemma Sync.subMapWith (h:A.Sync B f v g) (hl:f.map U≤X)
    {R r S s} (hc:g.Carries (R v) (S v)) :
    (A.subWith U R r hu).Sync (B.subWith X S s hx) (f.subMap U X hl) v
      (g.subMap _ _ hc) :=
  (B.spec_inclWith X S s hx v).sync.of_comp_injective Subtype.val_injective
    (h.comp (A.spec_inclWith U R r hu v).sync)
lemma Sync.subMap (h:A.Sync B f v g) (hl:f.map U≤X) :
    (A.sub U hu).Sync (B.sub X hx) (f.subMap U X hl) v
      (g.subMap _ _ (h.carries hl)) :=
  h.subMapWith U X hu hx hl _
lemma Sync.quotMap (h:A.Sync B f v g) (hl:f.map U≤X) :
    (A.quot U hu).Sync (B.quot X hx) (f.quotMap U X hl) v
      (g.quotMap _ _ (h.carries hl)) :=
  (A.spec_proj U hu v).sync.of_comp_surjective (A.red v U).proj_surjective
    ((B.spec_proj X hx v).sync.comp h)
lemma Integral.subMap (h:A.Integral B f) (hl:f.map U≤X) :
    (A.sub U hu).Integral (B.sub X hx) (f.subMap U X hl) :=
  Fee.subMap U X hu hx h hl
lemma Spec.subMap (h:A.Spec B f v g) (hl:f.map U≤X) :
    (A.sub U hu).Spec (B.sub X hx) (f.subMap U X hl) v
      (g.subMap _ _ (h.carries hl)) :=
  ⟨h.sync.subMap U X hu hx hl,h.sends.subMap _⟩
lemma Integral.quotMap (h:A.Integral B f) (hl:f.map U≤X) :
    (A.quot U hu).Integral (B.quot X hx) (f.quotMap U X hl) :=
  Fee.quotMap U X hu hx h hl
lemma Spec.quotMap (h:A.Spec B f v g) (hl:f.map U≤X) :
    (A.quot U hu).Spec (B.quot X hx) (f.quotMap U X hl) v
      (g.quotMap _ _ (h.carries hl)) :=
  ⟨h.sync.quotMap U X hu hx hl,h.sends.quotMap _⟩
end
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
section
variable (L:A.Bases) (h:∀ᶠ v in cofinite,L v=A.base v)
omit [W.Sound] in
lemma deg_modify (X) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ᶠ v,wt v*(A.red v X).idx (L v) (A.base v)):=by
  have hf (M N:A.Bases) (e:∀ᶠ v in cofinite,M v=N v) :
      Function.HasFiniteSupport (fun v=>wt v*(A.red v X).idx (M v) (N v)) :=
    show ∀ᶠ v in cofinite,_=0 from
      e.mono (fun v t=>by rw [t,Tower.Sub.idx_self,mul_zero])
  rw [deg,deg,add_assoc,←WithBot.coe_add,
    ← finsum_add_distrib (hf _ _ A.coat.near) (hf _ _ h)]
  refine congrArg (_ + ·) (congrArg _ (finsum_congr fun v => ?_))
  rw [← mul_add,add_comm,Tower.Sub.idx_add]
omit [W.Sound] in
lemma deg_modify_sum (s:Finset V) (hs:∀ v∉s,L v=A.base v) (X) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ v∈s,wt v*(A.red v X).idx (L v) (A.base v)):=by
  rw [deg_modify,finsum_eq_sum_of_support_subset _ (s:=s)]
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hn
  rw [hs v hn,Tower.Sub.idx_self,mul_zero] at hv
  contradiction
lemma mass_modify_sum (s:Finset V) (hs:∀ v∉s,L v=A.base v) :
    (A.modify L h).mass =
      A.mass + ∑ v∈s,wt v*(L v).idx (A.base v):=by
  apply price_eq
  rw [deg_modify_sum _ _ _ s hs,deg_top,WithBot.coe_add]
  simp only [red_top,Tower.Sub.idx_top]
end
section
variable {A B} (L:A.Bases) (K:B.Bases)
  (h:∀ᶠ v in cofinite,L v=A.base v)
  (i:∀ᶠ v in cofinite,K v=B.base v)
  {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {k:ℝ}
omit [W.Sound] in
lemma Spec.modify {v g} (q:A.Spec B f v g) (hg:g.Sends (L v) (K v)) :
    (A.modify L h).Spec (B.modify K i) f v g:=⟨q.sync,hg⟩
lemma fee_modify_iff
    (q:∀ v,(L v=A.base v∧K v=B.base v) ∨
      ∃ g,A.Spec B f v g∧g.Sends (L v) (K v)) :
    (A.modify L h).Fee (B.modify K i) f k↔A.Fee B f k:=by
  let P:(A.prod B).Bases:=fun v=>(L v).prod (K v)
  have p:∀ᶠ v in cofinite,P v=(A.prod B).base v :=
    (h.and i).mono fun _ hv=>congrArg₂ Tower.Lat.prod hv.1 hv.2
  have e (v) :
      ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v) =
        (A.red v ⊤).idx (L v) (A.base v):=by
    rcases q v with ⟨u,t⟩ | ⟨g,s,sg⟩
    · unfold P
      rw [u,t,Tower.Sub.idx_self]
      exact (Tower.Sub.idx_self ..).symm
    · rw [s.sync.graph,red_top,Tower.Sub.idx_top]
      exact Tower.Hom.idx_graph sg s.sends
  rw [Fee,deg_modify]
  change (_≤((A.prod B).modify P p).deg f.graph+_)↔_
  rw [deg_modify (A:=A.prod B) P p]
  simp only [e]
  rw [add_right_comm _ _ (k:WithBot ℝ),WithBot.add_le_add_iff_right WithBot.coe_ne_bot]
  rfl
lemma Fee.modify (hf:A.Fee B f k)
    (q:∀ v, ∃ g,A.Spec B f v g∧g.Sends (L v) (K v)) :
    (A.modify L h).Fee (B.modify K i) f k :=
  (fee_modify_iff L K h i (fun v=>Or.inr (q v))).mpr hf
lemma Integral.modify (hf:A.Integral B f)
    (q:∀ v,(A.hot B f v).Sends (L v) (K v)) :
    (A.modify L h).Integral (B.modify K i) f :=
  Fee.modify L K h i hf (fun v=>⟨_,hf.specialize v,q v⟩)
lemma Integral.modify_left (hf:A.Integral B f)
    (q:∀ v,(A.hot B f v).Sends (L v) (B.base v)) :
    (A.modify L h).Integral B f :=
  hf.modify L B.base h (Eventually.of_forall fun _=>rfl) q
lemma Integral.modify_right (hf:A.Integral B f)
    (q:∀ v,(A.hot B f v).Sends (A.base v) (K v)) :
    A.Integral (B.modify K i) f :=
  hf.modify A.base K (Eventually.of_forall fun _=>rfl) i q
end
lemma rational_modify_iff {L K h i} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} :
    (A.modify L h).Rational (B.modify K i) f↔A.Rational B f:=by
  rw [rational_iff,rational_iff,good_iff,good_iff]
lemma integral_shrink (L h) (hle:∀ v,L v≤A.base v) :
    (A.modify L h).Integral A A.obj.id :=
  A.integral_id.modify_left L h (fun v=>by rw [(A.spec_id v).hot];exact hle v)
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
open Apex Housing Finset
def knots (w:ℝ) {d n:ℕ} (g:Pad d n):=fun i=>knot w (g i)
variable {n:ℕ}
def Fine (p:Stage) (n:ℕ):=1/p.e.s^450≤(n:ℝ)
set_option maxRecDepth 4096 in
lemma Fine.pos (h:Fine p n):0<n:=Nat.cast_pos.mp ((one_div_pos.mpr (pow_pos p.s_rule.1 _)).trans_le h)
set_option maxRecDepth 4096 in
private lemma massScale {A c:ℝ} {n m:ℕ} (ha:1≤A) (hc:c≤A) (h:m<n) :
    c/A^n≤1/A^m:=by
  have hp:0<A:=by linarith
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),one_mul]
  exact (mul_le_mul_of_nonneg_right hc (pow_pos hp _).le).trans
    (by rw [←pow_succ'];exact pow_le_pow_right₀ ha h)
set_option maxRecDepth 4096 in
private lemma massMono {A:ℝ} {n m:ℕ} (ha:1≤A) (h:m≤n) :
    1/A^n≤1/A^m :=
  one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ ha)) (pow_le_pow_right₀ ha h)
set_option maxRecDepth 4096 in
private lemma massSplit {A:ℝ} {n m k:ℕ} (ha:1≤A) (h:m+k≤n) :
    1/A^n≤1/A^m*(1/A^k):=by
  rw [div_mul_div_comm,one_mul,←pow_add]
  exact massMono ha h
set_option maxRecDepth 4096 in
private lemma massSmall (p:Stage):p.e.s≤1/(p.A:ℝ)^1000 :=
  by
    have h:(p.A:ℝ)^1000≤p.L:=(pow_le_pow_right₀ p.A1 (by decide:1000≤10000)).trans p.gap_A
    have b:p.e.s≤1/p.L:=by simpa only [pow_one] using p.s_rule_any 1 (by norm_num)
    have aux {x A y:ℝ} {k:ℕ} (a:0<A) (hx:x≤1/y) (hy:A^k≤y):x≤1/A^k :=
      hx.trans (one_div_le_one_div_of_le (pow_pos a k) hy)
    exact aux p.A_pos' b h
set_option maxRecDepth 4096 in
private lemma massUnit (p:Stage):p.e.s≤1:=by
  simpa only [pow_zero,div_one] using p.s_rule_any 0 (by norm_num)
set_option maxRecDepth 4096 in
private lemma massWidth:1/(p.A:ℝ)^501≤r.side∧r.side≤1/(p.A:ℝ)^500:=by
  have h:1/8≤r.side*p.K:=by
    have t:=r.t_rule.2.trans (show 100/p.e.d≤(1:ℝ) from (div_le_one p.d_posR).mpr (by linarith only [p.d1000]))
    have w:1/4≤r.h/(1+r.t):=(le_div_iff₀ r.plus_t).mpr (by linarith only [r.h_rule.1,t])
    rw [r.side_K]
    exact (by norm_num:(1:ℝ)/8≤1/2*(1/4)).trans (mul_le_mul p.band_rule.1 w (by norm_num) (band_pos (p:=p)).le)
  have b:r.row*p.K≤1:=by rw [row,div_mul_cancel₀ _ p.K_pos.ne'];exact r.zone_le
  rw [show (501:ℕ)=500+1 from rfl,pow_succ,←p.cast_K]
  constructor
  · rw [div_le_iff₀ (mul_pos p.K_pos p.A_pos'),←mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right h p.A_pos'.le,p.A_big]
  · rw [le_div_iff₀ p.K_pos]
    exact (mul_le_mul_of_nonneg_right (show r.side≤r.row by linarith only [r.row_split,r.span_pos]) p.K_pos.le).trans b
set_option maxRecDepth 4096 in
private lemma massBound (h:Fine p n) {w:ℝ} (hw:1/(p.A:ℝ)^501≤w) :
    1/(n:ℝ)≤p.e.s^350/2*w:=by
  have h1:1/(n:ℝ)≤p.e.s^450 :=
    (one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.s_rule.1 _)) h).trans_eq (by rw [one_div_one_div])
  have h2:p.e.s^100≤w/2:=by
    have b:=massScale (n:=1000) (m:=501) p.A1 (by linarith only [p.A_big]:(2:ℝ)≤p.A) (by decide)
    have c:=pow_le_of_le_one p.s_rule.1.le (massUnit p) (by decide:(100:ℕ)≠0)
    have zz:=massSmall p
    rw [div_eq_mul_inv] at b zz
    linarith only [hw,c,zz,b]
  apply h1.trans
  rw [show (450:ℕ)=350+100 from rfl,pow_add]
  exact (mul_le_mul_of_nonneg_left h2 (pow_pos p.s_rule.1 _).le).trans_eq (by ring)
set_option maxRecDepth 4096 in
private lemma massLoss (p:Stage):(p.e.d:ℝ)*p.e.s^350≤p.e.s^300:=by
  have b:=massScale (n:=1000) (m:=0) p.A1 (by linarith only [p.A_d,p.d_posR]:(p.e.d:ℝ)≤p.A) (by decide)
  have c:=pow_le_of_le_one p.s_rule.1.le (massUnit p) (by decide:(50:ℕ)≠0)
  have e:(p.e.d:ℝ)*p.e.s^50≤1:=by
    rw [pow_zero,div_one] at b
    exact (mul_le_mul_of_nonneg_left (c.trans (massSmall p)) p.d_posR.le).trans (by rw [←mul_div_assoc,mul_one];exact b)
  rw [show (350:ℕ)=50+300 from rfl,pow_add,←mul_assoc]
  exact mul_le_of_le_one_left (pow_pos p.s_rule.1 _).le e
set_option maxRecDepth 4096 in
lemma z_retention (h:Fine p n) (σ) :
    Close (p.e.s^300)
      (freq (fun g:Pad p.e.d n=>r.keepZ σ (knots r.h g))) p.retained:=by
  have ratio:r.zone/r.h=p.band:=mul_div_cancel_right₀ _ r.h_pos.ne'
  have e:=knotOccClose (w:=r.h) (s:=r.zone) (e:=p.e.s^350) h.pos
    r.h_pos r.zone_pos.le (pow_pos p.s_rule.1 _).le (pow_le_one₀ p.s_rule.1.le (massUnit p))
    (massBound h (by rw [ratio];exact (p.A_tiny (by decide)).trans p.band_rule.1)) (r.zone_bound σ)
  rw [ratio] at e
  exact e.widen (massLoss p)
set_option maxRecDepth 4096 in
lemma tile_retention (h:Fine p n) (σ a j) :
    Close (p.e.s^300)
      (freq (fun g:Pad p.e.d n=>Inside r.side (r.cx σ a j) (knots 1 g)))
      (r.side^p.e.d):=by
  have e:=knotOccClose (w:=1) (s:=r.side) (e:=p.e.s^350) h.pos
    zero_lt_one r.side_pos.le (pow_pos p.s_rule.1 _).le (pow_le_one₀ p.s_rule.1.le (massUnit p))
    (massBound h (by rw [div_one];exact r.massWidth.1)) (r.cx_bound σ a j)
  rw [div_one] at e
  exact e.widen (massLoss p)
set_option maxRecDepth 4096 in
lemma x_retention (h:Fine p n) (σ a) :
    Close (p.e.s^300)
      (freq (fun g:Pad p.e.d n=>r.keepX σ a (knots 1 g))) (p.retained*r.alpha):=by
  unfold keepX
  rw [freq_exists_eq (fun j (g:Pad p.e.d n)=>Inside r.side (r.cx σ a j) (knots 1 g)) (fun _ _ _=>r.cx_unique)]
  have e:=Close.sum (s:=univ) (fun j _=>r.tile_retention h σ a j)
  rw [sum_const,card_univ,card_pad,nsmul_eq_mul,Nat.cast_pow,mul_comm,←mul_pow,r.side_volume] at e
  exact e
set_option maxRecDepth 4096 in
lemma x_retention_ge (h:Fine p n) (σ a) :
    r.alpha - 1/(p.A:ℝ)^185 ≤
      freq (fun g:Pad p.e.d n=>r.keepX σ a (knots 1 g)):=by
  have c:Close (1/(p.A:ℝ)^195) (p.retained*r.alpha) r.alpha:=by
    simpa only [one_mul] using p.retained_close.mul_right r.alpha_pos.le
  apply le_trans _ ((r.x_retention h σ a).trans c).down.lower
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  apply (mul_le_of_le_one_right (by have:=p.s_rule.1;have:=p.A_pos';positivity) r.alpha_rule.2).trans
  have e:=(pow_le_of_le_one p.s_rule.1.le (massUnit p) (by decide:(300:ℕ)≠0)).trans
    ((massSmall p).trans (massMono p.A1 (by decide:195≤1000)))
  have f:=massScale (n:=195) (m:=185) p.A1 (by linarith only [p.A_big]:(2:ℝ)≤p.A) (by decide)
  rw [div_eq_mul_inv] at f e
  rw [div_eq_mul_inv (1:ℝ) ((p.A:ℝ)^195)]
  linarith only [e,f]
private def window (p:Stage):=p.swing*(1+1/(p.A:ℝ)^250)
set_option maxRecDepth 4096 in
private lemma window_eq (p) :
    window p=p.swing*(1+1/(p.A:ℝ)^250):=rfl
set_option maxRecDepth 4096 in
private lemma massSwing (p:Stage) :
    1/(p.A:ℝ)^201≤p.swing∧p.swing≤1:=by
  rw [Stage.swing,p.cut_eq]
  constructor
  · have b:=massScale (n:=201) (m:=200) p.A1 (by linarith only [p.A_big]:(5:ℝ)≤p.A) (by decide)
    rw [div_eq_mul_inv,div_eq_mul_inv (1:ℝ)] at b
    rw [div_eq_mul_inv (1:ℝ),div_eq_mul_inv (1:ℝ)]
    linarith only [b]
  · linarith only [p.A_tiny (j:=200) (by decide)]
set_option maxRecDepth 4096 in
private lemma massFactor (p:Stage) :
    (p.e.d:ℝ)*(1/(p.A:ℝ)^240)+p.e.d*(1/(p.A:ℝ)^250)≤1/(p.A:ℝ)^210:=by
  have b:=massScale (n:=240) (m:=210) p.A1 (by linarith only [p.A_d,p.d_posR]:(2:ℝ)*p.e.d≤p.A) (by decide)
  rw [div_eq_mul_inv] at b
  have c:=mul_le_mul_of_nonneg_left (massMono p.A1 (by decide:240≤250)) p.d_posR.le
  rw [div_eq_mul_inv (1:ℝ) ((p.A:ℝ)^240)] at c ⊢
  linarith only [b,c]
set_option maxRecDepth 4096 in
private lemma windowLo (p:Stage):1/(p.A:ℝ)^201≤window p :=
  (massSwing p).1.trans (le_mul_of_one_le_right (swing_pos (p:=p)).le
    (le_add_of_nonneg_right (one_div_pos.mpr (pow_pos p.A_pos' _)).le))
set_option maxRecDepth 4096 in
private lemma windowPos (p:Stage):0<window p :=
  (one_div_pos.mpr (pow_pos p.A_pos' _)).trans_le (windowLo p)
set_option maxRecDepth 4096 in
private lemma candidate {σ a j x} (h:Inside r.side (r.cx σ a j) x) :
    Inside (window p) x (knots p.band j):=by
  intro i
  have sz:r.side/2+1/(p.A:ℝ)^495≤p.swing*(1/(p.A:ℝ)^250)/2:=by
    have a:=r.massWidth.2.trans (massMono p.A1 (by decide:495≤500))
    have b:=massScale (n:=495) (m:=451) p.A1 (by linarith only [p.A_big]:(3:ℝ)≤p.A) (by decide)
    have c:=(massSplit p.A1 (by decide:201+250≤451)).trans
      (mul_le_mul_of_nonneg_right (massSwing p).1 (one_div_pos.mpr (pow_pos p.A_pos' _)).le)
    rw [div_eq_mul_inv] at b
    rw [div_eq_mul_inv (1:ℝ) ((p.A:ℝ)^495)] at a ⊢
    linarith only [a,b,c]
  have sh : |shift σ i| ≤ p.swing/2:=knot_bound (swing_pos (p:=p)) _
  have e:=r.cx_track σ a j i
  rw [knots,window,abs_le]
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp sh).1,(abs_le.mp sh).2,(abs_le.mp (h i)).1,(abs_le.mp (h i)).2,sz]
set_option maxRecDepth 4096 in
private lemma candidate_sum (p:Stage) (x:Fin p.e.d→ℝ) :
    Up (1/(p.A:ℝ)^210)
      (∑ j:RID p,yn (Inside (window p) x (knots p.band j)))
      ((p.K*(p.swing/p.band))^p.e.d):=by
  have c:=knotOccUp (s:=window p) (w:=p.band) (e:=1/(p.A:ℝ)^240) (NeZero.pos p.K)
    (band_pos (p:=p)) (windowPos p).le (by
      rw [p.cast_K]
      exact (massSplit p.A1 (by decide:240+201≤500)).trans
        (mul_le_mul_of_nonneg_left ((windowLo p).trans
          (le_div_iff₀ (band_pos (p:=p)) |>.mpr (mul_le_of_le_one_right (windowPos p).le p.band_rule.2)))
          (one_div_pos.mpr (pow_pos p.A_pos' _)).le)) x
  have w:Up (1/(p.A:ℝ)^250) (window p/p.band) (p.swing/p.band) :=
    Up.of_linear (div_pos (windowPos p) (band_pos (p:=p))).le (div_pos (swing_pos (p:=p)) (band_pos (p:=p))).le (by rw [window];exact le_of_eq (by ring))
  have e:=(c.trans (w.pow p.e.d)).mul_left (Nat.cast_nonneg (Fintype.card (RID p)))
  rw [freq,Fintype.card_mul_expect,card_pad,Nat.cast_pow,←mul_pow] at e
  exact e.widen (massFactor p)
set_option maxRecDepth 4096 in
private lemma tile_upper (x a j) :
    Up (1/(p.A:ℝ)^210)
      (freq (fun σ=>Inside r.side (r.cx σ a j) x))
      (yn (Inside (window p) x (knots p.band j))*(r.side/p.swing)^p.e.d):=by
  by_cases h:Inside (window p) x (knots p.band j)
  · rw [yn_eq_one h,one_mul]
    let t i:=x i - (knot r.zone (j i)+r.cy (r.assign a j) i)
    have e:=knotOccUp (s:=r.side) (w:=p.swing) (e:=1/(p.A:ℝ)^240)
      (NeZero.pos p.samples) (swing_pos (p:=p)) r.side_pos.le (by
        rw [Stage.samples,Nat.cast_pow]
        exact (massSplit p.A1 (by decide:240+501≤1000)).trans
          (mul_le_mul_of_nonneg_left (r.massWidth.1.trans
            (le_div_iff₀ (swing_pos (p:=p)) |>.mpr (mul_le_of_le_one_right r.side_pos.le (massSwing p).2)))
            (one_div_pos.mpr (pow_pos p.A_pos' _)).le)) t
    refine (e.widen ((le_add_of_nonneg_right (mul_nonneg p.d_posR.le
      (one_div_pos.mpr (pow_pos p.A_pos' _)).le)).trans (massFactor p))).of_left (freq_nonneg _) (freq_mono (fun σ g i => ?_))
    change |shift σ i - t i| ≤ _
    unfold t
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp (g i)).1,(abs_le.mp (g i)).2,r.cx_shift σ a j i]
  · have none (σ):¬ Inside r.side (r.cx σ a j) x:=fun g=>h (r.candidate g)
    simp only [none,freq_false,yn_eq_zero h,zero_mul]
    exact (Up.refl le_rfl).widen (one_div_pos.mpr (pow_pos p.A_pos' _)).le
set_option maxRecDepth 4096 in
lemma shift_retention_le (x a) :
    freq (fun σ=>r.keepX σ a x)≤r.alpha+1/(p.A:ℝ)^185:=by
  apply (freq_exists (fun j σ=>Inside r.side (r.cx σ a j) x)).trans
  have u:=Up.sum (s:=univ) (fun j _=>r.tile_upper x a j)
  rw [←sum_mul] at u
  have t:=u.trans ((candidate_sum p x).mul_right (pow_pos (div_pos r.side_pos (swing_pos (p:=p))) _).le)
  have eq:p.K*(p.swing/p.band)*(r.side/p.swing)=r.h/(1+r.t):=by
    calc
      _=r.side*p.K/p.band:=by rw [mul_assoc,div_mul_div_comm,mul_comm p.band,mul_div_mul_left _ _ (swing_pos (p:=p)).ne',←mul_div_assoc,mul_comm]
      _=_:=by rw [r.side_K,mul_div_cancel_left₀ _ (band_pos (p:=p)).ne']
  rw [←mul_pow,eq, ←alpha] at t
  apply (t.upper (b:=1/(p.A:ℝ)^190) (one_div_pos.mpr (pow_pos p.A_pos' _)).le
    ((p.A_tiny (by decide)).trans (by norm_num)) (by
      have b:=massScale (n:=210) (m:=190) p.A1 (by linarith only [p.A_big]:(4:ℝ)≤p.A) (by decide)
      rw [div_eq_mul_inv] at b
      rw [div_eq_mul_inv (1:ℝ) ((p.A:ℝ)^210)]
      linarith only [b])).trans
  rw [add_mul,one_mul]
  gcongr
  exact (mul_le_of_le_one_right (one_div_pos.mpr (pow_pos p.A_pos' _)).le r.alpha_rule.2).trans (massMono p.A1 (by decide))
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open Housing
namespace Stage
variable (p:Stage)
def height := ⌈16*p.L⌉₊
def copies := ⌈p.e.zmin⌉₊
def dust:=1/p.e.zmin^100
def mesh:=p.e.s^500
set_option maxRecDepth 4096 in
lemma dust_eq:p.dust=1/p.e.zmin^100:=rfl
set_option maxRecDepth 4096 in
lemma mesh_eq:p.mesh=p.e.s^500:=rfl
set_option maxRecDepth 4096 in
lemma s40:p.e.s≤1/(2:ℝ)^40:=by
  have h:p.e.s≤1/p.L:=by simpa only [pow_one] using p.s_rule_any 1 (by norm_num)
  exact h.trans (one_div_le_one_div_of_le (by norm_num) p.Lbig)
set_option maxRecDepth 4096 in
lemma s1:p.e.s≤1:=p.s40.trans (by norm_num)
set_option maxRecDepth 4096 in
lemma sPow (a:ℕ):p.e.s^a≤1:=pow_le_one₀ p.s_rule.1.le p.s1
set_option maxRecDepth 4096 in
lemma sHalf {a:ℕ} (h:0<a):p.e.s^a≤1/2 :=
  (pow_le_of_le_one p.s_rule.1.le p.s1 h.ne').trans (p.s40.trans (by norm_num))
set_option maxRecDepth 4096 in
lemma sPay {a b:ℕ} {c:ℝ} (hc:c≤2^40) (h:b<a):c*p.e.s^a≤p.e.s^b:=by
  have u:(2:ℝ)^40*p.e.s≤1:=by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num)).mp p.s40
  calc
    _≤(2:ℝ)^40*p.e.s^(b+1) :=
      mul_le_mul hc (pow_le_pow_of_le_one p.s_rule.1.le p.s1 h) (pow_pos p.s_rule.1 _).le (by norm_num)
    _≤_:=by rw [pow_succ' p.e.s b,←mul_assoc];exact mul_le_of_le_one_left (pow_pos p.s_rule.1 _).le u
set_option maxRecDepth 4096 in
lemma sReserve {a b:ℕ} {x y:ℝ} (h:b<a) (hx:1/p.e.s^a≤x)
    (hy:0<y) (hc:2*y≤2^40):1≤p.e.s^b/2*(x/y):=by
  have t:=p.sPay hc h
  rw [←mul_div_assoc,le_div_iff₀ hy,one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (div_pos (pow_pos p.s_rule.1 _) zero_lt_two).le)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (pow_pos p.s_rule.1 _)]
  linarith only [t]
set_option maxRecDepth 4096 in
lemma z1:1≤p.e.zmin:=by
  rw [p.zmin_exp]
  exact Real.one_le_exp_iff.mpr p.L_pos.le
set_option maxRecDepth 4096 in
lemma zPos:0<p.e.zmin:=zero_lt_one.trans_le p.z1
set_option maxRecDepth 4096 in
lemma meshPos:0<p.mesh:=pow_pos p.s_rule.1 _
set_option maxRecDepth 4096 in
lemma dustPos:0<p.dust:=one_div_pos.mpr (pow_pos p.zPos _)
set_option maxRecDepth 4096 in
lemma height_rule :
    16*p.L≤(p.height:ℝ)∧(p.height:ℝ)≤17*p.L:=by
  have h:=p.L1
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith only [h])).le.trans (by linarith only [h])⟩
set_option maxRecDepth 4096 in
lemma copies_rule :
    p.e.zmin≤(p.copies:ℝ)∧(p.copies:ℝ)≤2*p.e.zmin:=by
  have h:=p.z1
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith only [h])).le.trans (by linarith only [h])⟩
set_option maxRecDepth 4096 in
instance:NeZero p.height:=⟨(Nat.cast_pos.mp ((mul_pos (by norm_num) p.L_pos).trans_le p.height_rule.1)).ne'⟩
set_option maxRecDepth 4096 in
instance:NeZero p.copies:=⟨(Nat.cast_pos.mp (p.zPos.trans_le p.copies_rule.1)).ne'⟩
set_option maxRecDepth 4096 in
instance:NeZero p.half:=⟨(Nat.cast_pos.mp (zero_lt_one.trans_le p.half_pos)).ne'⟩
end Stage
abbrev Layer (p:Stage):=Fin p.height
namespace Layer
variable {p:Stage} (j:Layer p)
def lift:ℝ:=(4:ℝ)^j.val
def Q:=j.lift*p.e.zmin
def W:=j.lift*p.dust
def echo:=(4^8)^j.val
set_option maxRecDepth 4096 in
lemma lift_rule:1≤j.lift∧j.lift≤p.e.zmin^40:=by
  have e:4≤Real.exp 2:=by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  refine ⟨one_le_pow₀ (by norm_num),(pow_le_pow_left₀ (by norm_num) e _).trans ?_⟩
  rw [p.zmin_exp, ←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [(Nat.cast_lt.mpr j.isLt:(j.val:ℝ)<p.height),p.height_rule.2,p.L_pos]
set_option maxRecDepth 4096 in
lemma Q_eq:j.Q=j.lift*p.e.zmin:=rfl
set_option maxRecDepth 4096 in
lemma W_eq:j.W=j.lift*p.dust:=rfl
set_option maxRecDepth 4096 in
lemma Q_ge:p.e.zmin≤j.Q :=
  le_mul_of_one_le_left p.zPos.le j.lift_rule.1
set_option maxRecDepth 4096 in
lemma echo_eq:(j.echo:ℝ)=j.lift^8:=by
  rw [echo,lift,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_right_comm]
set_option maxRecDepth 4096 in
instance:NeZero j.echo:=⟨(pow_pos (by decide:0<(4:ℕ)^8) j.val).ne'⟩
set_option maxRecDepth 4096 in
lemma Qpos:0<j.Q:=p.zPos.trans_le j.Q_ge
set_option maxRecDepth 4096 in
lemma Wpos:0<j.W:=mul_pos (zero_lt_one.trans_le j.lift_rule.1) p.dustPos
def Open:=j.val+1<p.height
def next (h:j.Open):Layer p:=⟨j.val+1,h⟩
set_option maxRecDepth 4096 in
lemma next_lift (h):(j.next h).lift=4*j.lift:=pow_succ' _ _
set_option maxRecDepth 4096 in
lemma next_Q (h):(j.next h).Q=4*j.Q:=by rw [Q,Q,next_lift,mul_assoc]
set_option maxRecDepth 4096 in
lemma next_W (h):(j.next h).W=4*j.W:=by rw [W,W,next_lift,mul_assoc]
set_option maxRecDepth 4096 in
lemma next_echo (h):((j.next h).echo:ℝ)=4^8*j.echo:=by
  rw [echo_eq,echo_eq,next_lift,mul_pow]
end Layer
namespace Shape
variable {p:Stage} (s:Shape p)
def gridN := ⌈s.B/(p.mesh*s.P)⌉₊
def shares := ⌊p.copies/s.P^8⌋₊
set_option maxRecDepth 4096 in
lemma grid_close:Close (p.e.s^480) s.gridN (s.B/(p.mesh*s.P)) :=
  Close.ceil (div_pos s.B_pos (mul_pos p.meshPos s.P_pos)).le (p.sPow _) (by
    have a:=p.sPay (by norm_num:(5:ℝ)≤2^40) (by decide:480<500)
    have b:=mul_le_mul_of_nonneg_left s.P_rule.2 p.meshPos.le
    have c:=mul_le_mul_of_nonneg_left s.B_rule.1 (pow_pos p.s_rule.1 480).le
    rw [←mul_div_assoc,le_div_iff₀ (mul_pos p.meshPos s.P_pos),one_mul]
    rw [p.mesh_eq] at b ⊢
    linarith only [a,b,c,pow_pos p.s_rule.1 480])
set_option maxRecDepth 4096 in
lemma shares_close:Close (p.e.s^480) s.shares (p.copies/s.P^8) :=
  Close.floor (div_nonneg (Nat.cast_nonneg _) (pow_pos s.P_pos _).le) (p.sPow _)
    (p.sReserve (by decide:480<100000) (p.zmin_rule.trans p.copies_rule.1)
      (pow_pos s.P_pos _) (by linarith only [pow_le_pow_left₀ s.P_pos.le s.P_rule.2 8]))
set_option maxRecDepth 4096 in
lemma grid_rule:factor2 s.gridN (s.B/(p.mesh*s.P)) :=
  s.grid_close.coarse (p.sHalf (by decide))
set_option maxRecDepth 4096 in
lemma shares_rule:factor2 s.shares (p.copies/s.P^8) :=
  s.shares_close.coarse (p.sHalf (by decide))
set_option maxRecDepth 4096 in
instance:NeZero s.gridN:=⟨(Nat.cast_pos.mp
  ((half_pos (div_pos s.B_pos (mul_pos p.meshPos s.P_pos))).trans_le s.grid_rule.1)).ne'⟩
set_option maxRecDepth 4096 in
instance:NeZero s.shares:=⟨(Nat.cast_pos.mp
  ((half_pos (div_pos (p.zPos.trans_le p.copies_rule.1) (pow_pos s.P_pos _))).trans_le s.shares_rule.1)).ne'⟩
variable (j:Layer p)
def level:=j.Q*s.P
def total:=j.W*s.B
def width:=s.total j/s.gridN
set_option maxRecDepth 4096 in
lemma level_eq:s.level j=j.Q*s.P:=rfl
set_option maxRecDepth 4096 in
lemma total_eq:s.total j=j.W*s.B:=rfl
set_option maxRecDepth 4096 in
lemma width_eq:s.width j=s.total j/s.gridN:=rfl
set_option maxRecDepth 4096 in
lemma level_ge:p.e.zmin ≤ s.level j :=
  j.Q_ge.trans (le_mul_of_one_le_right j.Qpos.le (by linarith [s.P_rule]))
set_option maxRecDepth 4096 in
lemma width_close :
    Close (p.e.s^480) (s.width j) ((j.W*p.mesh)*s.P):=by
  have e:(j.W*p.mesh)*s.P=s.total j/(s.B/(p.mesh*s.P)):=by
    rw [total,div_div_eq_mul_div]
    field_simp [s.B_pos.ne']
  rw [e]
  exact s.grid_close.div_left (mul_pos j.Wpos s.B_pos).le
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open Housing
namespace Stage
variable (p:Stage)
def rows:ℕ:=p.A^64
def pack:ℕ:=p.n^130
set_option maxRecDepth 4096 in
lemma cast_rows:(p.rows:ℝ)=(p.A:ℝ)^64:=Nat.cast_pow _ _
set_option maxRecDepth 4096 in
lemma cast_pack:(p.pack:ℝ)=p.N^130:=Nat.cast_pow _ _
set_option maxRecDepth 4096 in
lemma rows_pos:0<p.rows:=pow_pos p.A_pos _
set_option maxRecDepth 4096 in
lemma pack_pos:0<p.pack:=by
  have h:=pow_pos p.N_pos 130
  rw [←p.cast_pack] at h
  exact Nat.cast_pos.mp h
set_option maxRecDepth 4096 in
lemma rowsR:(0:ℝ)<p.rows:=Nat.cast_pos.mpr p.rows_pos
set_option maxRecDepth 4096 in
lemma rowsS:(p.rows:ℝ)≤1/p.e.s:=by
  have r:(p.rows:ℝ)≤p.L:=by
    rw [p.cast_rows]
    exact (pow_le_pow_right₀ p.A1 (by decide:64≤10000)).trans p.gap_A
  have a:p.e.s≤1/p.L:=by simpa only [pow_one] using p.s_rule_any 1 (by norm_num)
  exact r.trans ((le_div_iff₀ p.s_rule.1).mpr (by rw [mul_comm];exact (le_div_iff₀ p.L_pos).mp a))
set_option maxRecDepth 4096 in
lemma AScale {c:ℝ} {m n:ℕ} (hc:c≤2^40) (h:m<n) :
    c*(1/(p.A:ℝ)^n)≤1/(p.A:ℝ)^m:=by
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.A_pos' _) (pow_pos p.A_pos' _),one_mul]
  exact (mul_le_mul_of_nonneg_right (hc.trans p.A_big) (pow_pos p.A_pos' _).le).trans
    (by rw [←pow_succ'];exact pow_le_pow_right₀ p.A1 h)
set_option maxRecDepth 4096 in
lemma sA {m n:ℕ} (hm:m≤10000) (hn:0<n):p.e.s^n≤1/(p.A:ℝ)^m:=by
  have a:p.e.s≤1/p.L:=by simpa only [pow_one] using p.s_rule_any 1 (by norm_num)
  have w:(p.A:ℝ)^m≤p.L:=(pow_le_pow_right₀ p.A1 hm).trans p.gap_A
  exact (pow_le_of_le_one p.s_rule.1.le p.s1 hn.ne').trans (a.trans (one_div_le_one_div_of_le (pow_pos p.A_pos' m) w))
end Stage
namespace Rise
variable {p:Stage} (r:Rise p)
def beta:=r.alpha - 1/(p.A:ℝ)^40
def cols := ⌊r.beta*p.rows⌋₊
def R := ⌊(2:ℝ)*r.I/p.rows⌋₊
def C := ⌊(r.R:ℝ)/(1+r.t)^8⌋₊
def good:=r.cols*r.C
set_option maxRecDepth 4096 in
lemma beta_le:r.beta≤r.alpha:=sub_le_self _ (one_div_pos.mpr (pow_pos p.A_pos' _)).le
set_option maxRecDepth 4096 in
lemma beta_rule:1/8≤r.beta∧r.beta≤1:=by
  refine ⟨?_,r.beta_le.trans r.alpha_rule.2⟩
  have h:=p.AScale (by norm_num:(8:ℝ)≤2^40) (by decide:0<40)
  rw [pow_zero,div_one] at h
  unfold beta
  linarith only [h,r.alpha_rule.1]
set_option maxRecDepth 4096 in
lemma beta_pos:0<r.beta:=lt_of_lt_of_le (by norm_num) r.beta_rule.1
set_option maxRecDepth 4096 in
lemma cols_le:r.cols≤r.beta*p.rows:=Nat.floor_le (mul_pos r.beta_pos p.rowsR).le
set_option maxRecDepth 4096 in
lemma cols_close:Close (1/(p.A:ℝ)^39) (r.cols:ℝ) (r.alpha*p.rows):=by
  have a:=p.AScale (by norm_num:(8:ℝ)≤2^40) (by decide:0<40)
  rw [pow_zero,div_one] at a
  have b:0<1/(p.A:ℝ)^40:=one_div_pos.mpr (pow_pos p.A_pos' _)
  have hb:Close (8*(1/(p.A:ℝ)^40)) r.beta r.alpha:=by
    apply Close.of_abs r.alpha_pos.le (mul_pos (by norm_num) b).le a
    rw [beta,sub_sub_cancel_left,abs_neg,abs_of_nonneg b.le]
    linarith only [mul_le_mul_of_nonneg_left r.alpha_rule.1 b.le]
  have hc:Close (1/(p.A:ℝ)^40) (r.cols:ℝ) (r.beta*p.rows):=by
    apply Close.floor (mul_pos r.beta_pos p.rowsR).le (by linarith only [a])
    have d:=p.AScale (by norm_num:(16:ℝ)≤2^40) (by decide:40<64)
    rw [←p.cast_rows,←mul_div_assoc,mul_one,div_le_iff₀ p.rowsR] at d
    linarith only [mul_le_mul d r.beta_rule.1 (by norm_num) (mul_pos b p.rowsR).le]
  exact (hc.trans (hb.mul_right p.rowsR.le)).widen
    (by linarith only [p.AScale (by norm_num:(9:ℝ)≤2^40) (by decide:39<40)])
set_option maxRecDepth 4096 in
lemma cols_rule:factor2 r.cols (r.alpha*p.rows):=r.cols_close.coarse (p.A_tiny (by decide))
set_option maxRecDepth 4096 in
lemma Ipos:(0:ℝ)<r.I:=Nat.cast_pos.mpr r.I_pos
set_option maxRecDepth 4096 in
lemma R_le:(r.R:ℝ)≤2*r.I/p.rows:=Nat.floor_le (div_pos (mul_pos zero_lt_two r.Ipos) p.rowsR).le
set_option maxRecDepth 4096 in
private lemma Rstock:1/p.e.s^1000≤2*r.I/p.rows/2:=by
  have h:1/p.e.s^1000*p.rows≤r.I:=by
    apply (mul_le_mul_of_nonneg_left p.rowsS (one_div_pos.mpr (pow_pos p.s_rule.1 _)).le).trans
    rw [div_mul_div_comm,one_mul,←pow_succ]
    exact (one_div_le_one_div_of_le (pow_pos p.s_rule.1 _) (pow_le_pow_of_le_one p.s_rule.1.le p.s1
      (by decide:1000+1≤100000))).trans r.I_reserve
  rw [le_div_iff₀ zero_lt_two,le_div_iff₀ p.rowsR]
  linarith only [h]
set_option maxRecDepth 4096 in
lemma R_close:Close (p.e.s^500) (r.R:ℝ) (2*r.I/p.rows):=by
  apply Close.floor (div_pos (mul_pos zero_lt_two r.Ipos) p.rowsR).le (p.sPow _)
  have h:=p.sReserve (by decide:500<1000) r.Rstock zero_lt_one (by norm_num)
  rw [div_one] at h
  linarith only [h]
set_option maxRecDepth 4096 in
lemma R_rule:factor2 r.R ((2:ℝ)*r.I/p.rows):=r.R_close.coarse (p.sHalf (by decide))
set_option maxRecDepth 4096 in
lemma C_le:(r.C:ℝ)≤r.R/(1+r.t)^8:=Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (pow_pos r.plus_t _).le)
set_option maxRecDepth 4096 in
lemma C_close:Close (p.e.s^500) (r.C:ℝ) (r.R/(1+r.t)^8):=by
  apply Close.floor (div_nonneg (Nat.cast_nonneg _) (pow_pos r.plus_t _).le) (p.sPow _)
  have t:=r.t_rule.2.trans (show 100/p.e.d≤(1:ℝ) from (div_le_one p.d_posR).mpr (by linarith only [p.d1000]))
  exact p.sReserve (by decide:500<1000) (r.Rstock.trans r.R_rule.1) (pow_pos r.plus_t _)
    (by linarith only [pow_le_pow_left₀ r.plus_t.le (by linarith only [t]:1+r.t≤2) 8])
set_option maxRecDepth 4096 in
lemma C_rule:factor2 r.C (r.R/(1+r.t)^8):=r.C_close.coarse (p.sHalf (by decide))
set_option maxRecDepth 4096 in
lemma palette_le:r.C*(1+r.t)^8≤r.R:=(le_div_iff₀ (pow_pos r.plus_t _)).mp r.C_le
set_option maxRecDepth 4096 in
lemma cols_pos:0<r.cols :=
  Nat.cast_pos.mp ((half_pos (mul_pos r.alpha_pos p.rowsR)).trans_le r.cols_rule.1)
set_option maxRecDepth 4096 in
lemma R_pos:0<r.R :=
  Nat.cast_pos.mp ((half_pos (div_pos (mul_pos zero_lt_two r.Ipos) p.rowsR)).trans_le r.R_rule.1)
set_option maxRecDepth 4096 in
lemma C_pos:0<r.C :=
  Nat.cast_pos.mp ((half_pos (div_pos (Nat.cast_pos.mpr r.R_pos) (pow_pos r.plus_t _))).trans_le r.C_rule.1)
set_option maxRecDepth 4096 in
lemma rows_fit:p.rows*r.R≤2*r.I:=by
  rw [mul_comm];exact_mod_cast (le_div_iff₀ p.rowsR).mp r.R_le
set_option maxRecDepth 4096 in
lemma R_fit:r.R≤2*r.I :=
  (Nat.le_mul_of_pos_left _ p.rows_pos).trans r.rows_fit
set_option maxRecDepth 4096 in
private lemma fractionTarget :
    r.dst.price/r.src.price*r.I =
    (r.alpha*p.rows)*((2*r.I/p.rows)/(1+r.t)^8):=by
  have hn:(p.rows:ℝ)≠0:=p.rowsR.ne'
  rw [r.price_ratio]
  field_simp
set_option maxRecDepth 4096 in
lemma good_close :
    Close (1/(p.A:ℝ)^38) (r.good:ℝ) (r.dst.price/r.src.price*r.I):=by
  rw [fractionTarget,good,Nat.cast_mul]
  exact (r.cols_close.mul (r.C_close.trans (r.R_close.div_right (pow_pos r.plus_t _).le))).widen
    (by linarith only [p.sA (by decide:39≤10000) (by decide:0<500),
      p.AScale (by norm_num:(3:ℝ)≤2^40) (by decide:38<39)])
set_option maxRecDepth 4096 in
lemma good_le' :
    (r.good:ℝ)≤r.dst.price/r.src.price*r.I:=by
  rw [fractionTarget,good,Nat.cast_mul]
  exact mul_le_mul (r.cols_le.trans (mul_le_mul_of_nonneg_right r.beta_le p.rowsR.le))
    (r.C_le.trans (div_le_div_of_nonneg_right r.R_le (pow_pos r.plus_t _).le)) (Nat.cast_nonneg _) (mul_pos r.alpha_pos p.rowsR).le
set_option maxRecDepth 4096 in
lemma good_fit:r.good≤r.I:=by
  have:(r.good:ℝ)≤r.I:=r.good_le'.trans (mul_le_of_le_one_left r.Ipos.le r.charge_le)
  exact_mod_cast this
set_option maxRecDepth 4096 in
lemma C_fit:r.C≤r.I :=
  (Nat.le_mul_of_pos_left _ r.cols_pos).trans r.good_fit
set_option maxRecDepth 4096 in
lemma good_price :
    Close (1/(p.A:ℝ)^38) (r.good/(r.I:ℝ)*r.src.price) r.dst.price:=by
  have h:=(r.good_close.div_right r.Ipos.le).mul_right r.src.price_pos.le
  rw [mul_div_cancel_right₀ _ r.Ipos.ne',div_mul_cancel₀ _ r.src.price_pos.ne'] at h
  exact h
set_option maxRecDepth 4096 in
lemma pack:p.pack*(r.I - r.good)≤r.I:=by
  suffices hd:p.pack*((r.I:ℝ) - r.good)≤r.I by
    rw [←Nat.cast_sub r.good_fit] at hd
    exact_mod_cast hd
  have ha:=r.good_close.down.lower
  have hc:1/p.N^138≤1/(p.pack:ℝ)/2:=by
    rw [p.cast_pack]
    have:=p.N_pos
    field_simp
    linarith only [le_self_pow₀ p.N1 (by decide:8≠0),p.Nbig]
  have hb:1/(p.A:ℝ)^38≤1/(p.pack:ℝ)/2:=by
    rw [p.cast_A,←pow_mul]
    exact (one_div_le_one_div_of_le (pow_pos p.N_pos _) (pow_le_pow_right₀ p.N1 (by decide:138≤500*38))).trans hc
  have hd:1-1/(p.pack:ℝ)≤(1-1/(p.A:ℝ)^38)*(r.dst.price/r.src.price):=by
    have t:=mul_le_mul_of_nonneg_left r.charge_le (one_div_pos.mpr (pow_pos p.A_pos' 38)).le
    linarith only [r.charge,t,hb,hc]
  have he:=mul_le_mul_of_nonneg_right hd r.Ipos.le
  rw [mul_assoc] at he
  have hf:=he.trans ha
  have q:(0:ℝ)<p.pack:=Nat.cast_pos.mpr p.pack_pos
  rw [mul_comm,←le_div_iff₀ q]
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at hf
  linarith only [hf]
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Inv.Palette
private def refl {g:Gems.Grid} (a:Gems.Shape g):a.Iso a:=LinearEquiv.refl _ _
lemma Cast.broadRich {t:Script} (b:t.Broad) {r:Shard} (x:Cast t r) (m:x.Meets) :
    Rich (x.extra m) t.Eligible:=by
  apply Script.broadRich t b
  intro j
  refine ⟨x.score j, .win j,refl (t.demand j).src,Cast.Accept.award _, ?_⟩
  intro _ p hp
  rw [sub_eq_add_neg _ ((x.palette m).cost _),add_comm _ (-_), ← add_sub_assoc]
  exact hp.1.winner j
end OAI.NumberTheory.EllipticRank.Gate
end
