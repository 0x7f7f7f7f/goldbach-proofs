import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Sharp_Protocols_IField
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P044
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P045
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Order.AtTopBotIxx
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Topology Filter
variable {X:Type*} [Flags X] [CutTheory X] [ScoreTheory X] {g:Levels} {x:X}
omit [ScoreTheory X] in
lemma Levels.Supports.exists_eq (p:g.Supports x) (t:ℝ) :
    cut x t = ⊥ ∨ ∃ i,t≤g i∧cut x t=cut x (g i):=by
  cases t using g.cases with
  | lo h=>exact .inr ⟨0,h,(p.lo h).trans (p.lo le_rfl).symm⟩
  | gap i l r=>exact .inr ⟨_,r,p.gap i l r⟩
  | hi h=>exact .inl (p.hi h)
lemma Levels.Supports.cut_cadd (p:g.Supports x) (y:X) (t:ℝ) :
    cut (cadd x y) t = ⨆ i,cut x (g i)⊓cut y (t - g i):=by
  refine le_antisymm ?_ (iSup_le fun i=>by simpa using inf_le_cut_cadd x y (g i) (t - g i))
  let f s i:=cut x (g i)⊓cut y (s - g i)
  have h:Tendsto (fun s => ⨆ i,f s i) (𝓝[<] t) (𝓝 (⨆ i,f t i)):=by
    simp_rw [← Finset.sup_univ_eq_iSup]
    refine Tendsto.finset_sup_nhds_apply fun i _=>tendsto_const_nhds.inf_nhds ?_
    have e:Tendsto (fun s=>s - g i) (𝓝[<] t) (𝓝[≤] (t - g i)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _),
         eventually_mem_nhdsWithin.mono fun s h=>sub_le_sub_right (show s<t from h).le (g i)⟩
    exact Tendsto.comp ((isFil_cut y).left _) e
  apply ge_of_tendsto h
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  refine (cut_cadd_le x y hs).trans (iSup_le fun a => ?_)
  rcases p.exists_eq a with e | ⟨i,h,e⟩
  · simp [e]
  · exact le_iSup_of_le i (inf_le_inf e.le (antitone_cut y (sub_le_sub_left h _)))
lemma Simple.rec_cut_cadd (p:Simple x) (y:X) (t:ℝ) (P:Obj X→Prop)
    (term:∀ a,P (cut x a⊓cut y (t - a))) (sup:∀ a b,P a→P b→P (a⊔b)) :
    P (cut (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) t):=by
  obtain ⟨g,p⟩:=p.levels
  rw [p.cut_cadd, ← Finset.sup_univ_eq_iSup, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.sup'_induction _ _ (fun _ h _=>sup _ _ h) (fun _ _=>term _)
end OAI.NumberTheory.RFS
end
section
section
section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
instance:CutAPI:=cutAPI
instance:StrikeAPI:=strikeAPI
instance:DisplAPI:=displAPI
instance:ScoreAPI:=scoreAPI
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ELat
namespace OAI.NumberTheory.RFS
namespace FrameFlags
universe u
variable {L:Type u} [RankLat L]
private lemma indicator (U:L) :
    IsFil (fun t=>if t≤0 then ⊤ else if t≤1 then U else ⊥):=by
  let x:First L:=0
  let y:=move x 1
  have e:(fun t:ℝ=>if t≤0 then ⊤ else if t≤1 then U else ⊥) =
      (fun t=>x t⊔(y t⊓U)):=by
    funext t
    simp only [y,x,First.move_apply,First.zero_apply,sub_nonpos]
    split_ifs <;> simp
  refine CutProof.bounded _ ?_ ?_ 0 1 (fun _ h=>ite_eq_left h) (fun _ h => ?_)
  · rw [e]
    exact x.anti.sup (y.anti.inf antitone_const)
  · rw [e]
    exact fun t=>(x.left t).sup ((y.left t).inf continuousWithinAt_const)
  · simp [h.not_ge,(zero_lt_one.trans h).not_ge]
private def ofIsFil (f:ℝ→L) (h:IsFil f):Space L :=
  ⟨⟨f,h.anti,h.left,First.of_isFil_int h⟩,(First.near_iff _).mpr h⟩
lemma has (L:Type u) [RankLat L]:Nonempty (HasFlags L):=by
  let:=extendedAPI.{u}
  exact ⟨{
    X:=Space L
    cut x:=x.val
    ind U:=ofIsFil _ (indicator U)
    reads:={
      isFil_cut x:=(First.near_iff _).mp x.near
      exists_cut f h:=⟨ofIsFil f h,rfl⟩
      le_iff_cut:=Part.le_iff_val
      len_eq_cut:=Space.len_trace
      cut_zero t:=by simp only [Part.val_zero,First.zero_apply]
      cut_shift x s t:=by simp only [Part.val_shift,First.move_apply]
      cut_dil:=Space.dil_apply
      cut_ind _ _:=rfl
    }
  }⟩
end FrameFlags
instance:FlagTheory where
  toCutAPI:=cutAPI
  toDisplAPI:=displAPI
  toScoreAPI:=scoreAPI
  has:=FrameFlags.has
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Levels
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (g:Levels)
abbrev mirror:Levels where
  n:=g.n
  val i := -g i.rev
  strictMono:=fun _ _ h=>neg_lt_neg (g.strictMono (Fin.rev_lt_rev.mpr h))
lemma mirror_val (i):g.mirror i = -g i.rev:=rfl
@[simp] lemma mirror_lo:g.mirror.lo = -g.hi:=by rw [lo,mirror_val,Fin.rev_zero];rfl
@[simp] lemma mirror_hi:g.mirror.hi = -g.lo:=by rw [hi,mirror_val,Fin.rev_last];rfl
@[simp] lemma mirror_jump (i):g.mirror.jump i=g.jump i.rev:=by
  rw [jump,jump,mirror_val,mirror_val,Fin.rev_succ,Fin.rev_castSucc,neg_sub_neg]
lemma sum_mirror (f:Fin g.mirror.n→ℝ) :
    ∑ i,g.mirror.jump i*f i = ∑ i:Fin g.n,g.jump i*f i.rev:=by
  rw [← Equiv.sum_comp Fin.revPerm]
  simp
variable {X:Type*} [Flags X] {x y:X}
structure Mirror (x y:X):Prop where
  supports:g.Supports x
  supports':g.mirror.Supports y
  compl (i:Fin g.n):IsCompl (cut x (g i.succ)) (cut y (g.mirror i.rev.succ))
variable [CutTheory X] {g}
lemma Mirror.trace_sum (h:g.Mirror x y):len x+len y=0:=by
  rw [h.supports.len_eq,h.supports'.len_eq,sum_mirror,mirror_lo,add_add_add_comm, ← Finset.sum_add_distrib]
  have e (i:Fin g.n):len (cut x (g i.succ))+len (cut y (g.mirror i.rev.succ))=rate X:=by
    rw [← len_val,(h.compl i).sup_eq_top,(h.compl i).inf_eq_bot,len_bot,len_top,
      total_obj,zero_add]
  simp_rw [← mul_add,e, ← Finset.sum_mul,g.sum_jump]
  ring
lemma Mirror.cadd_eq [ScoreTheory X] (h:g.Mirror x y):cadd x y=0:=by
  refine eq_of_len_eq ?_ (by rw [len_cadd,h.trace_sum,len_zero])
  rw [← anchor_zero,le_anchor_iff]
  intro t ht
  rw [h.supports.cut_cadd]
  refine bot_unique (iSup_le fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    rw [val_zero,h.supports'.hi (by rw [mirror_hi];linarith)]
    exact inf_le_right
  | succ i =>
    let s:=min (t - g i.succ) (g.mirror i.rev.succ)
    have l:g.mirror i.rev.castSucc<s :=
      lt_min (by rw [mirror_val,Fin.rev_castSucc,Fin.rev_rev];linarith)
        (g.mirror.lt_succ i.rev)
    refine le_trans (inf_le_inf le_rfl (antitone_cut y (min_le_left _ (g.mirror i.rev.succ)))) ?_
    rw [h.supports'.gap i.rev l (min_le_right ..),(h.compl i).inf_eq_bot]
end OAI.NumberTheory.RFS.Levels
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Real
private lemma kernel (x d:ℝ) {r:ℝ} (hr:0<r) :
    Integrable (fun s=>exp s*max (x - (r*s+d)) 0) ∧
    ∫ s,exp s*max (x - (r*s+d)) 0=(r*exp (-d/r))*exp (r⁻¹*x):=by
  let f:=(Set.Ioi (0:ℝ)).indicator (fun t=>exp (-t)*t)
  have hf:Integrable f:=by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    simpa using GammaIntegral_convergent (by norm_num:(0:ℝ)<1+1)
  have h1 : ∫ t,f t=1:=by
    rw [integral_indicator measurableSet_Ioi]
    have h:=Gamma_nat_eq_factorial 1
    rw [Gamma_eq_integral (by norm_num)] at h
    simpa using h
  let u := -d/r+r⁻¹*x
  have e (s):exp s*max (x - (r*s+d)) 0=(r*exp u)*f (u-s):=by
    rw [show x - (r*s+d)=r*(u-s) by unfold u;field_simp;ring]
    unfold f
    rcases lt_or_ge 0 (u-s) with hs | hs
    · rw [max_eq_left (mul_nonneg hr.le hs.le),Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        ← show exp u*exp (-(u-s))=exp s by rw [← exp_add];ring_nf]
      ring
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le hs),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hs),mul_zero,mul_zero]
  simp only [e]
  refine ⟨(hf.comp_sub_left u).const_mul _, ?_⟩
  rw [integral_const_mul,integral_sub_left_eq_self,h1,mul_one,mul_assoc, ← exp_add]
structure Bnd {X:Type*} [WBT X] (x y:X) (r d:ℝ):Prop where
  pos:0<r
  moment:Moment (displ x y) r⁻¹ (d/r)
variable {X:Type*} [WBT X] {x y z:X} {r d:ℝ}
def tent (x y:X) (r d s:ℝ):ℝ:=exp s*call x y (r*s+d)
lemma tent_meas (x y:X) (r d:ℝ):Measurable (tent x y r d) :=
  (continuous_exp.mul (continuous_call.comp (show Continuous
    (fun s=>(x,y,r*s+d)) by fun_prop))).measurable
lemma tent_nonneg (x y:X) (r d s:ℝ):0≤tent x y r d s :=
  mul_nonneg (exp_pos _).le (call_nonneg ..)
namespace Bnd
lemma weaken (h:Bnd x y r d) {a} (ha:d≤a):Bnd x y r a :=
  ⟨h.pos,h.moment.weaken (div_le_div_of_nonneg_right ha h.pos.le)⟩
variable [LawTheory X]
lemma tent_iff (hr:0<r) (a) :
    Bnd x y r d↔Bill volume (tent x y r a) (r*exp ((d-a)/r)):=by
  have e:tent x y r a=fun s => ∫ t,exp s*max (t - (r*s+a)) 0 ∂displ x y:=by
    funext s
    rw [tent,integral_const_mul, ← displ_call,strike]
  rw [e, ← Bill.swap_iff (fun t s=>exp s*max (t - (r*s+a)) 0)
    (by unfold Function.uncurry;fun_prop) (by intros;positivity)
    (fun t=>(kernel t a hr).1)
    (fun s=>(((displ_int x y).sub (integrable_const _)).sup
      (integrable_const _)).const_mul _)]
  simp only [(kernel _ _ hr).2]
  rw [show (d-a)/r = -a/r+d/r by ring,exp_add, ← mul_assoc,Bill.scale_iff (by positivity)]
  exact ⟨(·.moment),(fun h=>⟨hr,h⟩)⟩
lemma bill_iff (hr:0<r):Bnd x y r d↔Bill volume (tent x y r d) r:=by
  simpa using tent_iff (x:=x) (y:=y) (d:=d) hr d
lemma bill (h:Bnd x y r d):Bill volume (tent x y r d) r :=
  (bill_iff h.pos).mp h
lemma trans {s a} (h:Bnd x y r d) (k:Bnd y z s a):Bnd x z (r+s) (d+a):=by
  refine (bill_iff (add_pos h.pos k.pos)).mpr
    ((h.bill.add k.bill).mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent,tent,tent, ← mul_add,show (r+s)*u+(d+a)=(r*u+d)+(s*u+a) by ring]
  exact mul_le_mul_of_nonneg_left (call_triangle ..) (exp_pos _).le
lemma mono_left (h:Bnd x y r d) (hle:x≤z):Bnd z y r d:=by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent,tent,call_left,call_left]
  exact mul_le_mul_of_nonneg_left (gap_anti_right _ hle) (exp_pos _).le
omit [LawTheory X] in
private lemma union_call {ι:Type*} (x:X) (y:ι→X) {s:Finset ι} (hs:s.Nonempty)
    (t:ℝ):call x (s.sup' hs y) t ≤ ∑ i∈s,call x (y i) t:=by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton=>simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs,Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h:=call_sort x x (y a) (s.sup' hs y) t
    rw [inf_idem,sup_idem] at h
    exact (le_add_of_nonneg_left (call_nonneg ..)).trans h
lemma union {ι:Type*} [Fintype ι] [Nonempty ι] {y:ι→X} (h:∀ i,Bnd x (y i) r d) :
    Bnd x (Finset.univ.sup' Finset.univ_nonempty y) r (d+r*log (Nat.card ι)):=by
  have hr:=(h (Classical.arbitrary ι)).pos
  rw [tent_iff hr d,add_sub_cancel_left,mul_div_cancel_left₀ _ hr.ne',
    Nat.card_eq_fintype_card,exp_log (by positivity)]
  have k:=Bill.sum (fun i=>(h i).bill)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at k
  refine k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_
  simp only [tent, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (union_call ..) (exp_pos _).le
lemma of_le (hn:rate X=1) (hr:0<r) (h:y ≤ shift x d):Bnd x y r d:=by
  have ae:∀ᵐ t ∂displ x y,exp (r⁻¹*t)≤exp (d/r):=by
    rw [div_eq_inv_mul]
    exact (displ_le h).mono fun _ ht=>exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine ⟨hr,⟨(integrable_const (exp (d/r))).mono' (by fun_prop) (by simpa using ae), ?_⟩⟩
  refine (integral_mono_of_nonneg (.of_forall fun _=>(exp_pos _).le)
    (integrable_const _) ae).trans_eq ?_
  rw [integral_const,displ_mass,hn,one_smul]
lemma self (hn:rate X=1) (hr:0<r) (x:X):Bnd x x r 0 :=
  of_le hn hr (by rw [shift_zero])
omit [LawTheory X] in
lemma gaussian (hr:0<r) {v:NNReal} (h:displ x y=gaussianReal 0 v) :
    Bnd x y r (v/(2*r)):=by
  refine ⟨hr, ?_⟩
  rw [h,show (v:ℝ)/(2*r)/r=v*r⁻¹^2/2 by ring]
  exact Moment.gaussian ..
end Bnd
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT (project project_self)
variable {X:Type*} [Flags X] (D:CompleteSublattice (Obj X)) {x y:X}
def livesProj:X→X:=project {x | Lives D x}
lemma lives_geoconvex:Geoconvex {x:X | Lives D x} :=
  fun _ hx _ hy t=>Lives.chord hx hy t
lemma livesProj_projects (x:X):Projects {x | Lives D x} x (livesProj D x) :=
  (lives_geoconvex D).projects (lives_closed D).isComplete ⟨0,lives_zero D⟩ x
lemma livesProj_lives (x:X):Lives D (livesProj D x) :=
  (livesProj_projects D x).mem
lemma livesProj_fixed (hx:Lives D x):livesProj D x=x :=
  project_self hx
lemma livesProj_mono:Monotone (livesProj D:X→X):=by
  intro x y h
  have hx:=livesProj_lives D x
  have hy:=livesProj_lives D y
  have hs:=dist_sq_sort x y (livesProj D x) (livesProj D y)
  rw [inf_eq_left.mpr h,sup_eq_right.mpr h] at hs
  refine inf_eq_left.mp ((livesProj_projects D x).unique (hx.inf hy) (le_of_sq_le_sq ?_ dist_nonneg))
  linarith [pow_le_pow_left₀ dist_nonneg ((livesProj_projects D y).dist_le (hx.sup hy)) 2]
lemma livesProj_pair (x:X) (hy:Lives D y):pair x y≤pair (livesProj D x) y:=by
  have hp:=livesProj_projects D x
  have h:=hp.sq_le ((livesProj_lives D x).dil 2)
  have g:=hp.sq_le hy
  simp only [dist_sq_eq,pair_dil_right (by norm_num:(0:ℝ)≤2),pair_self] at h g
  linarith
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal
variable {L M N:Type*} [RankLat L] [RankLat M] [RankLat N]
variable {X Y Z:Type*} [Flags X] [Flags Y] [Flags Z]
variable {c d:ℝ}
namespace Push
section
variable {f:L→M} {g:M→N}
lemma id:Push 1 (id:L→L) where
  nonneg:=zero_le_one
  bot:=rfl
  top:=rfl
  gap_le _ _:=(one_mul _).symm.le
lemma comp (q:Push d g) (p:Push c f):Push (d*c) (g ∘ f) where
  nonneg:=mul_nonneg q.nonneg p.nonneg
  bot:=by rw [Function.comp_apply,p.bot,q.bot]
  top:=by rw [Function.comp_apply,p.top,q.top]
  gap_le _ _:=by
    rw [mul_assoc]
    exact (q.gap_le ..).trans (mul_le_mul_of_nonneg_left (p.gap_le ..) q.nonneg)
lemma weaken (p:Push c f) (h:c≤d):Push d f where
  nonneg:=p.nonneg.trans h
  bot:=p.bot
  top:=p.top
  gap_le _ _:=(p.gap_le ..).trans (mul_le_mul_of_nonneg_right h (gap_nonneg ..))
variable (p:Push c f)
include p
lemma mono:Monotone f:=by
  intro U V h
  have k:=p.gap_le U V
  rw [gap_of_le h,mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))
lemma dist_le (U V:L):dist (f U) (f V)≤c*dist U V:=by
  rw [dist_eq_d1,dist_eq_d1,d1,d1,mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)
lemma len_le (U:L):len (f U)≤c*len U:=by simpa [p.bot] using p.dist_le U ⊥
lemma total_le:total M≤c*total L:=by simpa [p.top] using p.len_le ⊤
lemma lipschitz:LipschitzWith ⟨c,p.nonneg⟩ f := .of_dist_le_mul p.dist_le
lemma continuous:Continuous f:=p.lipschitz.continuous
lemma abs_tail_le (u:ℝ→L) (t:ℝ) :
    |tailLen (fun t=>f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm,abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top] using p.dist_le (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using p.len_le (u t)
lemma isFil {u:ℝ→L} (h:IsFil u):IsFil fun t=>f (u t):=by
  have a:Antitone (fun t=>f (u t)):=p.mono.comp_antitone h.anti
  refine ⟨a,fun t=>p.continuous.continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (p.abs_tail_le ..) (abs_nonneg _)
end
variable {f:Obj X→Obj Y} (p:Push c f)
include p
lemma cut_push (x:X) (t:ℝ):cut (push f x:Y) t=f (cut x t) :=
  congrFun (cut_assemble (p.isFil (isFil_cut x))) t
lemma push_mono:Monotone (push f:X→Y):=by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [p.cut_push,p.cut_push]
  exact p.mono (cut_mono h t)
lemma push_zero:push f (0:X)=(0:Y):=by
  refine cut_ext fun t => ?_
  rw [p.cut_push,cut_zero,cut_zero]
  split
  · exact p.top
  · exact p.bot
lemma push_shift (x:X) (s:ℝ):push f (shift x s)=shift (push f x:Y) s:=by
  refine cut_ext fun t => ?_
  rw [cut_shift,p.cut_push,p.cut_push,cut_shift]
lemma push_anchor (s:ℝ):push f (anchor s:X)=(anchor s:Y):=by
  rw [anchor,anchor,p.push_shift,p.push_zero]
lemma push_ind (U:Obj X):push f (ind U:X)=(ind (f U):Y):=by
  refine cut_ext fun t => ?_
  rw [p.cut_push,cut_ind,cut_ind,apply_ite f,apply_ite f,p.top,p.bot]
lemma push_dil (s:ℝ) (x:X):push f (dil s x)=dil s (push f x:Y):=by
  rcases le_or_gt s 0 with h|h
  · rw [dil_nonpos h,dil_nonpos h,p.push_zero]
  · refine cut_ext fun t => ?_
    rw [cut_dil h,p.cut_push,p.cut_push,cut_dil h]
lemma push_clip (x:X) (a b:ℝ):push f (clip x a b)=clip (push f x:Y) a b:=by
  refine cut_ext fun t => ?_
  rw [cut_clip,p.cut_push,p.cut_push,cut_clip,apply_ite f,apply_ite f,p.top,p.bot]
lemma gap_push_le (x y:X):gap (push f x:Y) (push f y)≤c*gap x y:=by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  refine integral_mono (integrable_gap_cut ..) ((integrable_gap_cut ..).const_mul _) fun t => ?_
  rw [p.cut_push,p.cut_push]
  exact p.gap_le ..
lemma call_push_le (x y:X) (s:ℝ) :
    call (push f x:Y) (push f y) s≤c*call x y s:=by
  rw [call, ← p.push_shift]
  exact p.gap_push_le ..
lemma dist_push_sq_le (x y:X):dist (push f x:Y) (push f y)^2≤c*dist x y^2:=by
  rw [← area_bt, ← area_bt,area,area,mul_left_comm c, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).const_mul _
  · intro t
    dsimp only
    rw [mul_add]
    exact add_le_add (p.call_push_le ..) (p.call_push_le ..)
lemma lipschitz_push:LipschitzWith (Real.sqrt c).toNNReal (push f:X→Y):=by
  refine .of_dist_le_mul fun x y=>(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt p.nonneg]
  exact p.dist_push_sq_le ..
lemma continuous_push:Continuous (push f:X→Y) :=
  p.lipschitz_push.continuous
end Push
lemma chord_defect {A B:Type*} [Cat A] [Cat B] {f:A→B}
    (h:∀ x y,dist (f x) (f y)^2≤c*dist x y^2) (x y:A) (t:I) :
    dist (f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t)) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (f x) (f y) t)^2 ≤
      (1 - t)*t*(c*dist x y^2 - dist (f x) (f y)^2):=by
  refine (cn ..).trans ((sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h ..) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (h ..) t.2.1)) le_rfl).trans_eq ?_)
  rw [dist_chord_left,dist_chord_right]
  ring
lemma Push.push_chord {f:Obj X→Obj Y} (p:Push c f) {x y:X}
    (h:dist (push f x:Y) (push f y)^2=c*dist x y^2) (t:I) :
    push f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (push f x:Y) (push f y) t:=by
  have k:=chord_defect p.dist_push_sq_le x y t
  rw [h,sub_self,mul_zero] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))
lemma Push.push_cadd {f:Obj X→Obj Y} (p:Push c f) {x y:X}
    (h:dist (push f x:Y) (push f y)^2=c*dist x y^2) :
    push f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (push f x:Y) (push f y):=by
  rw [cadd_eq,cadd_eq,p.push_dil,p.push_chord h]
namespace Grade
section
variable {f:L→M} (p:Grade c f)
include p
lemma bot:f ⊥ = ⊥ := len_eq_zero.mp (by rw [p.len_eq,len_bot,mul_zero])
lemma total_eq:total M=c*total L:=by simpa [p.top] using p.len_eq ⊤
lemma toPush:Push c f where
  nonneg:=p.nonneg
  bot:=p.bot
  top:=p.top
  gap_le U V:=by
    rw [gap,gap,mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))
lemma comp {g:N→L} (q:Grade d g):Grade (c*d) (f ∘ g) where
  nonneg:=mul_nonneg p.nonneg q.nonneg
  top:=by rw [Function.comp_apply,q.top,p.top]
  mono:=p.mono.comp q.mono
  len_eq _:=by rw [Function.comp_apply,p.len_eq,q.len_eq,mul_assoc]
end
end Grade
section Law
variable {x y:X} {z w:Y}
lemma tail_displ' (x:X) (t:ℝ) :
    displ 0 x (Set.Ici t)=ENNReal.ofReal (len (cut x t)):=by
  rw [← tail_displ,ofReal_measureReal]
lemma marginal_scale (hc:0≤c)
    (h:∀ t,len (cut z t)=c*len (cut x t)) :
    displ 0 z=ENNReal.ofReal c•displ 0 x:=by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_displ',Measure.smul_apply,tail_displ',h,ENNReal.ofReal_mul hc,smul_eq_mul]
instance finite_smul_ofReal {α:Type*} [MeasurableSpace α]
    (μ:Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c•μ):=by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)
lemma displ_scale_of_call (hc:0≤c)
    (h:∀ t,call z w t=c*call x y t) :
    displ z w=ENNReal.ofReal c•displ x y:=by
  refine displ_unique ((displ_int ..).smul_measure ENNReal.ofReal_ne_top) ?_
  intro t
  rw [h, ← displ_call,strike,strike,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal hc]
lemma dist_sq_of_displ (hc:0≤c)
    (h:displ z w=ENNReal.ofReal c•displ x y) :
    dist z w^2=c*dist x y^2:=by
  rw [← displ_second (bt_tight _) (bt_tight _),h,integral_smul_measure,
    displ_second (bt_tight _) (bt_tight _),smul_eq_mul,ENNReal.toReal_ofReal hc]
end Law
namespace Grade
variable {f:Obj X→Obj Y} (p:Grade c f)
include p
lemma rate_eq:rate Y=c*rate X:=by rw [← total_obj, ← total_obj];exact p.total_eq
lemma marginal_push (x:X) :
    displ 0 (push f x:Y)=ENNReal.ofReal c•displ 0 x :=
  marginal_scale p.nonneg fun t=>by rw [p.toPush.cut_push,p.len_eq]
lemma len_push (x:X):len (push f x:Y)=c*len x:=by
  have h := @LawTheory.displ_mean Y inferInstance inferInstance 0 (push f x:Y)
  rw [p.marginal_push,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal p.nonneg,displ_mean,
    len_zero,len_zero,sub_zero,sub_zero] at h
  exact h.symm
lemma size_push_sq (x:X):size (push f x:Y)^2=c*size x^2:=by
  rw [size,size,dist_comm,dist_comm x]
  exact dist_sq_of_displ p.nonneg (p.marginal_push x)
lemma le_pair_push (x y:X) :
    c*pair x y≤pair (push f x:Y) (push f y):=by
  rw [pair,pair,p.size_push_sq,p.size_push_sq, ← mul_div_assoc,mul_sub,mul_add]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (p.toPush.dist_push_sq_le ..)) (by norm_num)
end Grade
namespace Embed
lemma id:Embed 1 (id:L→L) where
  nonneg:=zero_le_one
  top:=rfl
  mono:=monotone_id
  len_eq _:=(one_mul _).symm
  inf _ _:=rfl
section
variable {f:L→M} (p:Embed c f)
include p
lemma toPush:Push c f:=p.toGrade.toPush
lemma comp {g:N→L} (q:Embed d g):Embed (c*d) (f ∘ g) where
  toGrade:=p.toGrade.comp q.toGrade
  inf _ _:=by simp [q.inf,p.inf]
lemma gap_eq (U V:L):gap (f U) (f V)=c*gap U V:=by
  rw [gap,gap, ← p.inf,p.len_eq,p.len_eq,mul_sub]
lemma dist_eq (U V:L):dist (f U) (f V)=c*dist U V:=by
  rw [dist_eq_d1,dist_eq_d1,d1,d1,p.gap_eq,p.gap_eq,mul_add]
lemma sup (U V:L):f (U⊔V)=f U⊔f V:=by
  symm
  refine eq_of_len_eq (sup_le (p.mono le_sup_left) (p.mono le_sup_right)) ?_
  have h:=p.gap_eq U V
  rw [gap_eq_sup,gap_eq_sup,mul_sub, ← p.len_eq, ← p.len_eq] at h
  exact sub_left_inj.mp h
lemma injective (h:0<c):Function.Injective f:=by
  intro x y e
  have k:=p.dist_eq x y
  rw [e,dist_self] at k
  exact dist_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left h.ne')
end
variable {f:Obj X→Obj Y} (p:Embed c f)
include p
lemma gap_push (x y:X) :
    gap (push f x:Y) (push f y)=c*gap x y:=by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  simp_rw [p.toPush.cut_push,p.gap_eq]
lemma call_push (x y:X) (s:ℝ) :
    call (push f x:Y) (push f y) s=c*call x y s:=by
  rw [call, ← p.toPush.push_shift,p.gap_push,call]
lemma displ_push (x y:X) :
    displ (push f x:Y) (push f y)=ENNReal.ofReal c•displ x y :=
  displ_scale_of_call p.nonneg (p.call_push x y)
lemma dist_push_sq (x y:X) :
    dist (push f x:Y) (push f y)^2=c*dist x y^2 :=
  dist_sq_of_displ p.nonneg (p.displ_push x y)
lemma pair_push (x y:X) :
    pair (push f x:Y) (push f y)=c*pair x y:=by
  rw [pair,pair,p.dist_push_sq,p.toGrade.size_push_sq,p.toGrade.size_push_sq,
    ← mul_div_assoc,mul_sub,mul_add]
lemma push_chord (x y:X) (t:I) :
    push f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (push f x:Y) (push f y) t :=
  p.toPush.push_chord (p.dist_push_sq ..) t
lemma push_cadd (x y:X) :
    push f (cadd x y)=cadd (push f x:Y) (push f y) :=
  p.toPush.push_cadd (p.dist_push_sq ..)
lemma push_inf (x y:X) :
    push f (x⊓y)=(push f x:Y)⊓push f y:=by
  apply cut_ext;intro t
  rw [cut_inf,p.toPush.cut_push,p.toPush.cut_push,p.toPush.cut_push,cut_inf,p.inf]
lemma push_sup (x y:X) :
    push f (x⊔y)=(push f x:Y)⊔push f y:=by
  apply cut_ext;intro t
  rw [cut_sup,p.toPush.cut_push,p.toPush.cut_push,p.toPush.cut_push,cut_sup,p.sup]
end Embed
namespace RIso
lemma embed (e:RIso L M):Embed 1 e where
  nonneg:=zero_le_one
  top:=e.toOrderIso.map_top
  mono:=e.toOrderIso.monotone
  len_eq x:=(e.len_eq x).trans (one_mul _).symm
  inf:=e.toOrderIso.map_inf
lemma toPush (e:RIso L M):Push 1 e:=e.embed.toPush
@[simp] lemma trans_apply (e:RIso L M) (f:RIso M N) (x:L) :
    e.trans f x=f (e x):=rfl
@[simp] lemma one_apply (x:L):(1:RIso L L) x=x:=rfl
@[simp] lemma mul_apply (e f:RIso L L) (x:L):(e*f) x=e (f x):=rfl
@[simp] lemma symm_apply_apply (e:RIso L M) (x:L):e.symm (e x)=x :=
  e.toOrderIso.symm_apply_apply _
@[simp] lemma apply_symm_apply (e:RIso L M) (x:M):e (e.symm x)=x :=
  e.toOrderIso.apply_symm_apply _
@[simp] lemma inv_apply_apply (e:RIso L L) (x:L):e⁻¹ (e x)=x :=
  e.toOrderIso.symm_apply_apply _
@[simp] lemma apply_inv_apply (e:RIso L L) (x:L):e (e⁻¹ x)=x :=
  e.toOrderIso.apply_symm_apply _
variable (e:RIso (Obj X) (Obj Y))
lemma isometry_push:Isometry (push e:X→Y):=by
  refine Isometry.of_dist_eq fun x y=>(sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [e.embed.dist_push_sq,one_mul]
lemma symm_push_push (x:X):push e.symm (push e x:Y)=x:=by
  apply cut_ext;intro t
  rw [e.symm.toPush.cut_push,e.toPush.cut_push,e.symm_apply_apply]
lemma push_symm_push (y:Y):push e (push e.symm y:X)=y :=
  e.symm.symm_push_push y
end RIso
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set Filter Topology
variable {X:Type*} [Flags X] {x:X} {f:ℝ→ℝ}
def rescore (f:ℝ→ℝ) (x:X):X :=
  assemble X fun t => ⨅ s, ⨅ (_:f s<t),cut x s
lemma cut_rescore (hf:Monotone f) (hx:Capped x) (t:ℝ) :
    cut (rescore f x) t = ⨅ s, ⨅ (_:f s<t),cut x s:=by
  obtain ⟨a,b,hx⟩:=hx
  let g (t:ℝ) := ⨅ s, ⨅ (_:f s<t),cut x s
  have hle {s t:ℝ} (h:f s<t):g t≤cut x s:=by
    exact iInf₂_le (κ:=fun u=>f u<t) _ h
  have hg:Antitone g:=fun _ _ h =>
    le_iInf₂ (fun _ hs=>hle (lt_of_lt_of_le hs h))
  refine congrFun (cut_assemble (isFil_bounded g hg ?_ (f a) (f (b+1)) ?_ ?_)) t
  · intro u
    have e:(⨅ s:Iio u,g s)=g u:=by
      refine le_antisymm (le_iInf₂ fun r hr => ?_) (le_iInf (fun s=>hg s.property.le))
      obtain ⟨v,hv,hv'⟩:=exists_between hr
      exact iInf_le_of_le ⟨v,hv'⟩ (hle hv)
    rw [← continuousWithinAt_Iio_iff_Iic,ContinuousWithinAt, ← e]
    exact (tendsto_comp_coe_Iio_atTop (.of_dense _)).mp (tendsto_atTop_iInf (fun _ _ h=>hg h))
  · intro t ht
    refine top_unique (le_iInf₂ (fun r hr => ?_))
    exact (InCap.cut_top hx (hf.reflect_lt (hr.trans_le ht)).le).ge
  · intro t ht
    exact bot_unique ((hle ht).trans (InCap.cut_bot hx (lt_add_one b)).le)
lemma Lives.rescore {D} (hl:Lives D x) (hf:Monotone f) (hx:Capped x) :
    Lives D (rescore f x):=by
  intro t
  rw [cut_rescore hf hx]
  exact D.iInf_mem (fun _=>D.iInf_mem (fun _=>hl _))
lemma rescore_mono (hf:Monotone f) {y:X} (hx:Capped x) (hy:Capped y) (h:x≤y) :
    rescore f x≤rescore f y:=by
  refine le_iff_cut.mpr (fun t => ?_)
  rw [cut_rescore hf hx,cut_rescore hf hy]
  exact iInf_mono (fun _=>iInf_mono (fun _=>cut_mono h _))
end OAI.NumberTheory.RFS
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter OAI.NumberTheory.RFS
variable {X:Type*} [Flags X] {x y:X} {f:ℝ→ℝ}
  {S:Set X} {μ:Measure (X→ℝ)} {c:ℝ}
lemma MaxFlat.rescore_mem (hs:MaxFlat S) (hf:Monotone f) (h:x∈S) (hx:Capped x) :
    rescore f x∈S :=
  hs.of_cuts ((show Lives hs.lattice x from hs.cut_mem h).rescore hf hx)
lemma ScoreLaw.ae_mono_cut (m:ScoreLaw S μ c) (hs:MaxFlat S)
    (hx:x∈S) (hy:y∈S) {a b:ℝ} (h:cut x a≤cut y b) :
    ∀ᵐ ω ∂μ,a≤ω x→b≤ω y :=
  (m.seen_cut hx a).superset.trans
    ((m.seen_mono (hs.cut_mem hx _) (hs.cut_mem hy _) h).trans (m.seen_cut hy b).subset)
open Topology in
lemma ScoreLaw.ae_rescore (m:ScoreLaw S μ c) (hs:MaxFlat S)
    (hf:Monotone f) (hc:Continuous f) (h:x∈S) (hx:Capped x) :
    ∀ᵐ ω ∂μ,ω (rescore f x)=f (ω x):=by
  let y:=rescore f x
  have hy:y∈S:=hs.rescore_mem hf h hx
  have lo:∀ᵐ ω ∂μ, ∀ q:ℚ,(q:ℝ)≤ω x→f q≤ω y:=by
    refine ae_all_iff.mpr (fun q=>m.ae_mono_cut hs h hy ?_)
    rw [show y=rescore f x from rfl,cut_rescore hf hx]
    exact le_iInf₂ (fun _ hq=>antitone_cut x (hf.reflect_lt hq).le)
  have hi:∀ᵐ ω ∂μ, ∀ q r:ℚ,f q<r→(r:ℝ)≤ω y→(q:ℝ)≤ω x:=by
    refine ae_all_iff.mpr (fun q=>ae_all_iff.mpr (fun r=>ae_all_iff.mpr
      (fun hr=>m.ae_mono_cut hs hy h ?_)))
    rw [show y=rescore f x from rfl,cut_rescore hf hx]
    exact iInf₂_le (κ:=fun u=>f u<r) _ hr
  filter_upwards [lo,hi] with ω h₁ h₂
  apply le_antisymm
  · refine ge_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q,hq,hqt⟩:=exists_rat_btwn (mem_Ioi.mp ht)
    change ω y≤f t
    by_contra! hh
    obtain ⟨r,hr,hr'⟩:=exists_rat_btwn hh
    exact hq.not_ge (h₂ q r ((hf hqt.le).trans_lt hr) hr'.le)
  · refine le_of_tendsto ((hc.tendsto (ω x)).mono_left
      (nhdsWithin_le_nhds (s:=Iio (ω x)))) (mem_of_superset self_mem_nhdsWithin ?_)
    intro t ht
    obtain ⟨q,htq,hq⟩:=exists_rat_btwn (mem_Iio.mp ht)
    exact (hf htq.le).trans (h₁ q hq.le)
end Conjectures.Bsd.SeedC03.HeckeWeil.AR
end
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR.ScoreLaw
open MeasureTheory Filter Set
variable {X:Type*} [Flags X] {S:Set X} {μ:Measure (X→ℝ)} {c:ℝ}
    (m:ScoreLaw S μ c) {x y:X}
include m
lemma ae_le (hx:x∈S) (hy:y∈S) (h:x≤y):∀ᵐ ω ∂μ,ω x≤ω y:=by
  filter_upwards [m.ae_inf hx hy] with ω hω
  rw [inf_eq_left.mpr h] at hω
  exact hω.le.trans (min_le_right ..)
lemma le_of_ae (hs:MaxFlat S) (hx:x∈S) (hy:y∈S)
    (h:∀ᵐ ω ∂μ,ω x≤ω y) (hc:c≠0:=by exact one_ne_zero):x≤y:=by
  refine le_iff_cut.mpr (fun t =>
    (m.seen_le_iff hs (hs.cut_mem hx t) (hs.cut_mem hy t) hc).mp ?_)
  refine (m.seen_cut hx t).subset.trans (EventuallySubset.trans ?_ (m.seen_cut hy t).superset)
  exact h.mono (fun _ hxy ht=>le_trans ht hxy)
lemma eq_of_ae (hs:MaxFlat S) (hx:x∈S) (hy:y∈S)
    (h:∀ᵐ ω ∂μ,ω x=ω y) (hc:c≠0:=by exact one_ne_zero):x=y :=
  le_antisymm (m.le_of_ae hs hx hy (h.mono fun _=>Eq.le) hc)
    (m.le_of_ae hs hy hx (h.mono fun _=>Eq.ge) hc)
lemma ae_cap (hs:MaxFlat S) (hx:x∈S) {a b:ℝ} (h:InCap a b x) :
    ∀ᵐ ω ∂μ,ω x∈Icc a b:=by
  filter_upwards [m.ae_le (hs.anchor_mem a) hx h.1,m.ae_le hx (hs.anchor_mem b) h.2,
    m.ae_anchor a,m.ae_anchor b] with ω ha hb ea eb
  exact ⟨ea.ge.trans ha,hb.trans eb.le⟩
lemma ae_ind_cut (hs:MaxFlat S) (hx:x∈S) (t:ℝ) :
    ∀ᵐ ω ∂μ,ω (ind (cut x t))=if t≤ω x then 1 else 0:=by
  filter_upwards [m.ae_ind (hs.cut_mem hx t),m.seen_cut hx t] with ω h hω
  have hi:ω (ind (cut x t))=1↔t≤ω x:=hω
  split
  · exact hi.mpr ‹_›
  · exact h.resolve_right (mt hi.mp ‹_›)
lemma int_two (hs:MaxFlat S) (hx:x∈S) (hy:y∈S) (cx:Capped x) (cy:Capped y)
    {f:ℝ→ℝ→ℝ} (hf:Continuous (fun z:ℝ×ℝ=>f z.1 z.2)) :
    Integrable (fun ω=>f (ω x) (ω y)) μ:=by
  obtain ⟨a,b,h⟩:=cx
  obtain ⟨a',b',h'⟩:=cy
  obtain ⟨C,hC⟩:=(isCompact_Icc (a:=a) (b:=b) |>.prod
    (isCompact_Icc (a:=a') (b:=b'))).exists_bound_of_continuousOn hf.continuousOn
  have:=m.finite
  refine (integrable_const C).mono' ?_ ?_
  · have hm:Measurable (fun ω:X→ℝ=>(ω x,ω y)):=by fun_prop
    exact (hf.measurable.comp hm).aestronglyMeasurable
  · filter_upwards [m.ae_cap hs hx h,m.ae_cap hs hy h'] with ω hx hy
    exact hC (ω x,ω y) ⟨hx,hy⟩
lemma int_one (hs:MaxFlat S) (hx:x∈S) (cx:Capped x)
    {f:ℝ→ℝ} (hf:Continuous f) :
    Integrable (fun ω=>f (ω x)) μ :=
  m.int_two hs hx hx cx cx (f:=fun s _=>f s) (hf.comp continuous_fst)
end Conjectures.Bsd.SeedC03.HeckeWeil.AR.ScoreLaw
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ops
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X]
structure Paving (x:X) where
  grid:Levels
  top:cut x grid.lo = ⊤
  bot:cut x grid.hi = ⊥
  regular:∀ i,grid.jump i=grid.mesh
namespace Paving
variable {x:X} (p:Paving x)
abbrev mesh:=p.grid.mesh
def chain (i:Fin (p.grid.n+1)):Obj X:=cut x (p.grid i)
abbrev Index:=Fin p.grid.n
def left (i:p.Index):ℝ:=p.grid i.castSucc
def right (i:p.Index):ℝ:=p.grid i.succ
def lo (i:p.Index):Obj X:=p.chain i.succ
def hi (i:p.Index):Obj X:=p.chain i.castSucc
def gr (i:p.Index) (W:Obj X):Obj X:=(W⊓p.hi i)⊔p.lo i
def mass (i:p.Index) (W:Obj X):ℝ:=len (p.gr i W) - len (p.lo i)
def lower:X:=p.grid.round x
def upper:X:=shift p.lower p.mesh
lemma exists_fine {a b ε:ℝ} (hab:a≤b) (ha:cut x a = ⊤) (hb:cut x b = ⊥)
    (he:0<ε) :
    ∃ p:Paving x,p.grid.lo=a∧p.grid.hi=b∧p.mesh≤ε:=by
  obtain ⟨g,rfl,rfl,h,k⟩:=Levels.exists_uniform hab he
  exact ⟨⟨g,ha,hb,k⟩,rfl,rfl,h⟩
lemma exists_of_capped (hx:Capped x) {ε:ℝ} (he:0<ε) :
    ∃ p:Paving x,p.mesh≤ε:=by
  obtain ⟨a,b,ha,hb⟩:=hx
  obtain ⟨p,_,_,hp⟩:=exists_fine (le_max_left a (b+1)) (anchor_le_iff.mp ha)
    (le_anchor_iff.mp hb _ ((lt_add_one b).trans_le (le_max_right ..))) he
  exact ⟨p,hp⟩
lemma cap:InCap p.grid.lo p.grid.hi x :=
  ⟨anchor_le_iff.mpr p.top,le_anchor_iff.mpr fun _ h =>
    bot_unique ((antitone_cut x h.le).trans_eq p.bot)⟩
lemma lower_le:p.lower≤x:=p.grid.round_le p.cap.1
lemma le_upper:x≤p.upper:=p.grid.le_shift_round p.cap.2
lemma dist_upper:dist p.upper x ≤ √(rate X)*p.mesh:=by
  refine (dist_comm ..).trans_le ((dist_mono_right p.lower_le p.le_upper).trans_eq ?_)
  rw [upper,dist_comm,dist_to_shift,abs_of_nonneg p.grid.mesh_nonneg]
lemma chain_zero:p.chain 0 = ⊤ := p.top
lemma chain_last:p.chain (.last _) = ⊥ := p.bot
lemma antitone:Antitone p.chain :=
  (antitone_cut x).comp_monotone p.grid.strictMono.monotone
lemma right_eq (i):p.right i=p.left i+p.mesh:=by
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (p.regular i)
lemma lo_le_hi (i):p.lo i≤p.hi i:=p.antitone Fin.castSucc_lt_succ.le
lemma gr_mono (i):Monotone (p.gr i) :=
  fun _ _ h=>sup_le_sup (inf_le_inf h le_rfl) le_rfl
lemma lo_le_gr (i) (W):p.lo i≤p.gr i W:=le_sup_right
lemma gr_le_hi (i) (W):p.gr i W≤p.hi i:=sup_le inf_le_right (p.lo_le_hi i)
lemma mass_nonneg (i) (W):0≤p.mass i W :=
  sub_nonneg.mpr (len_mono (p.lo_le_gr i W))
lemma slice (i) (W):W⊓p.hi i⊓p.lo i=W⊓p.lo i:=by
  rw [inf_assoc,inf_eq_right.mpr (p.lo_le_hi i)]
lemma mass_eq (i) (W) :
    p.mass i W=len (W⊓p.hi i) - len (W⊓p.lo i):=by
  rw [mass,gr, ← gap_eq_sup,gap,p.slice]
lemma sum_through (f:Obj X→ℝ) :
    ∑ i,(f (p.hi i) - f (p.lo i))=f ⊤ - f ⊥ :=
  (sum_steps (f ∘ p.chain)).trans (by rw [Function.comp_apply,Function.comp_apply,
    p.chain_zero,p.chain_last])
lemma sum_mass (W) : ∑ i,p.mass i W=len W:=by
  simp_rw [mass_eq]
  simpa using p.sum_through (fun U=>len (W⊓U))
lemma pair_lower (W) :
    pair p.lower (ind W) = ∑ i,p.left i*p.mass i W:=by
  have h (i:p.Index) :
      p.left i*p.mass i W =
        p.grid i.castSucc*len (W⊓p.chain i.castSucc) -
          p.grid i.succ*len (W⊓p.chain i.succ) +
          p.grid.jump i*len (cut x (p.grid i.succ)⊓W):=by
    rw [p.mass_eq,inf_comm (cut x _)]
    unfold left Levels.jump lo hi chain
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,
    sum_steps (fun j=>p.grid j*len (W⊓p.chain j)),lower,
    (p.grid.supports_round x).pair_ind_eq]
  simp only [Levels.cut_round,chain_zero,inf_top_eq,chain_last,inf_bot_eq,
    len_bot,mul_zero,sub_zero,Levels.val_zero]
lemma pair_upper (W) :
    pair p.upper (ind W) = ∑ i,p.right i*p.mass i W:=by
  simp_rw [right_eq,add_mul]
  rw [upper,pair_shift_left,len_ind,pair_lower,Finset.sum_add_distrib,
    ← Finset.mul_sum,sum_mass]
end Paving
end OAI.NumberTheory.RFS.Ops
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open MeasureTheory Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
structure Input (p:Param) (ι:Type) (L:Type u) [FlagTheory.{u}] [RankLat L] where
  S:BlockSystem L
  probe:Option ι→F L
  centered (l):len (probe l)=0
  bounded (l):InCap (-(p.P^2)) (p.P^2) (probe l)
  step (l):(Set.range (cut (probe l))).Finite
  radius (i):1 - 1/p.P^1000≤dist (probe none) (probe (some i))^2
  copy:ℕ→RIso L L
  copy_on (j l):S.On {j} (pushF (copy j) (probe l))
  adm:ℝ→ℕ→(Option ι→F L)→Prop
  eta:ℝ
  eta_pos:0<eta
  empty:adm 0 0 (fun _=>0)
  extend {B k X} {j:ℕ} {w:ℝ} :
    adm B k X→k≤j→0<w→w≤eta→B+w^2≤p.P^2000 →
      adm (B+w^2) (j+1) (fun l=>cadd (X l) (dil w (pushF (copy j) (probe l))))
  data {B k X} :
    adm B k X →
    0≤B ∧
    (∀ l,S.On (Set.Iio k) (X l)) ∧
    (∀ l,Capped (X l)) ∧
    ∃ J:F L,(∀ i,X (some i)≤J)∧Capped J ∧
      (∫ t,Real.exp t ∂(displ (X none) J))≤Real.exp (B/2+p.P^2)
class Packing:Prop where
  collision :
    ∀ {p:Param} {ι:Type} [Fintype ι] [Nonempty ι]
      {L:Type u} [FlagTheory.{u}] [RankLat L] (D:Input p ι L),
    Real.log (Fintype.card ι)∈Set.Icc (p.P^95) (p.P^105) →
    ∃ i j:ι,i≠j∧dist (D.probe (some i)) (D.probe (some j))≤1/p.P^6
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Real Filter Topology
private lemma tiny {μ:Measure ℝ} [IsProbabilityMeasure μ]
    (h:0∈interior (integrableExpSet id μ)) (hz : ∫ x,x ∂μ=0)
    {c:ℝ} (hc : ∫ x,x^2 ∂μ<2*c) :
    ∀ᶠ t in 𝓝 (0:ℝ),Moment μ t (c*t^2):=by
  let f:=mgf id μ - fun t=>c*t^2
  have hd (n:ℕ):iteratedDeriv n f 0 =
      (∫ x,x^n ∂μ) - c*((2:ℕ).descFactorial n*(0:ℝ)^(2-n)):=by
    rw [iteratedDeriv_sub (analyticAt_mgf h).contDiffAt (by fun_prop),
      iteratedDeriv_const_mul _ (by fun_prop),iteratedDeriv_pow,iteratedDeriv_mgf_zero h]
    rfl
  have hl:IsLocalMax f 0:=by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [← iteratedDeriv_one (f:=f), ← iteratedDeriv_succ,hd]
      norm_num [Nat.descFactorial]
      linarith
    · rw [← iteratedDeriv_one,hd]
      simp [hz]
    · exact (analyticAt_mgf h).continuousAt.sub (by fun_prop)
  filter_upwards [hl,mem_interior_iff_mem_nhds.mp h] with t ht hi
  refine ⟨hi,le_trans ?_ (add_one_le_exp _)⟩
  simp only [f,Pi.sub_apply,mgf_zero] at ht
  change mgf id μ t≤_
  linarith
variable {X:Type*} [Flags X] {x y:X} {r r' d d':ℝ}
lemma moment_dil {w t a} (hw:0≤w) (h:Moment (displ x y) (t*w) a) :
    Moment (displ (dil w x) (dil w y)) t a:=by
  rw [displ_scale_dil _ _ hw]
  exact h.spread
variable [LawTheory X]
lemma Bnd.reverse (h:Bnd x y r d):Moment (displ y x) (-r⁻¹) (d/r):=by
  have hm:Moment (displ x y) (-r⁻¹ * -1) (d/r):=by simpa using h.moment
  simpa only [neg_one_mul,displ_rev] using hm.spread
lemma Bnd.interior (h:Bnd x y r d) (k:Bnd y x r' d') :
    0∈interior (integrableExpSet id (displ x y)):=by
  apply mem_interior_iff_mem_nhds.mpr
  have l : -r'⁻¹<0:=neg_neg_of_pos (inv_pos.mpr k.pos)
  exact mem_of_superset (Icc_mem_nhds l (inv_pos.mpr h.pos))
    (convex_integrableExpSet.ordConnected.out k.reverse.int h.moment.int)
lemma Bnd.eventually (h:Bnd x y r d) (k:Bnd y x r' d')
    (hn:rate X=1) (hl:len x=len y) {s:ℝ} (hs:0<s) (hd:dist x y ≤ s) :
    ∀ᶠ w in 𝓝 (0:ℝ),0≤w→Bnd (dil w x) (dil w y) s (s*w^2):=by
  have:(displ x y).real Set.univ=1:=(displ_mass x y).trans hn
  have:IsProbabilityMeasure (displ x y):=⟨by simpa using congrArg ENNReal.ofReal this⟩
  have hz : ∫ t,t ∂displ x y=0:=by rw [displ_mean,hl,sub_self]
  have hc : ∫ t,t^2 ∂displ x y<2*s^2:=by
    rw [displ_second (bt_tight _) (bt_tight _)]
    exact (pow_le_pow_left₀ dist_nonneg hd _).trans_lt (by nlinarith)
  have ht:Tendsto (s⁻¹ * ·) (𝓝 (0:ℝ)) (𝓝 0):=by
    simpa using (continuousAt_id (x:=(0:ℝ))).tendsto.const_mul s⁻¹
  filter_upwards [ht.eventually (tiny (h.interior k) hz hc)] with w hw hw'
  refine ⟨hs,moment_dil hw' ?_⟩
  rwa [show s*w^2/s=s^2*(s⁻¹*w)^2 by field_simp]
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set (Iic)
universe u
variable {L:Type u} [RankLat L]
def meetSub (a x:L):Iic a:=⟨a⊓x,inf_le_left⟩
@[simp] lemma val_meetSub (a x:L):(meetSub a x:L)=a⊓x:=rfl
lemma push_meetSub (a:L):Push 1 (meetSub a) where
  nonneg:=zero_le_one
  bot:=Subtype.ext (inf_bot_eq _)
  top:=Subtype.ext (inf_top_eq _)
  gap_le x y:=by rw [one_mul];exact gap_inf_left_le ..
variable [FlagTheory.{u}]
def restr (a:L) (x:F L):F (Iic a):=pushF (meetSub a) x
lemma cut_restr (a:L) (x:F L) (t:ℝ):cut (restr a x) t=meetSub a (cut x t) :=
  (push_meetSub a).cut_push (Y:=F (Iic a)) x t
lemma coe_cut_restr (a:L) (x:F L) (t:ℝ):(cut (restr a x) t).val=a⊓cut x t:=by
  rw [cut_restr];rfl
lemma monotone_restr (a:L):Monotone (restr a) :=
  (push_meetSub a).push_mono
@[simp] lemma restr_zero (a:L):restr a 0=0 :=
  (push_meetSub a).push_zero
@[simp] lemma restr_anchor (a:L) (t:ℝ):restr a (anchor t)=anchor t :=
  (push_meetSub a).push_anchor t
@[simp] lemma restr_shift (a:L) (x:F L) (t:ℝ) :
    restr a (shift x t)=shift (restr a x) t :=
  (push_meetSub a).push_shift x t
@[simp] lemma restr_dil (a:L) (x:F L) (t:ℝ) :
    restr a (dil t x)=dil t (restr a x) :=
  (push_meetSub a).push_dil t x
@[simp] lemma restr_clip (a:L) (x:F L) (s t:ℝ) :
    restr a (clip x s t)=clip (restr a x) s t :=
  (push_meetSub a).push_clip x s t
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Function
variable {C:Stage} [C.Full] {V:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V))
open Classical in
def warpIso:RIso V.Cut V.Cut :=
  if h:Bijective f then f.rIso h else 1
variable [FlagTheory.{1}]
def warp:F V.Cut→F V.Cut:=push (warpIso f)
lemma cut_warpIso (x:F V.Cut) (t:ℝ) :
    cut (warp f x) t=warpIso f (cut x t) :=
  (warpIso f).toPush.cut_push x t
lemma isometry_warp:Isometry (warp f) :=
  (warpIso f).isometry_push (X:=F V.Cut) (Y:=F V.Cut)
@[simp] lemma dist_warp (x y:F V.Cut):dist (warp f x) (warp f y)=dist x y :=
  (isometry_warp f).dist_eq ..
@[simp] lemma warp_zero:warp f 0=0:=(warpIso f).toPush.push_zero
@[simp] lemma size_warp (x:F V.Cut):size (warp f x)=size x:=by
  rw [size,size, ← warp_zero f,dist_warp,warp_zero]
@[simp] lemma pair_warp (x y:F V.Cut):pair (warp f x) (warp f y)=pair x y:=by
  simp [pair]
lemma warp_mono:Monotone (warp f):=(warpIso f).toPush.push_mono
lemma warp_cadd (x y:F V.Cut) :
    warp f (cadd x y)=cadd (warp f x) (warp f y) :=
  (warpIso f).embed.push_cadd ..
lemma warp_shift (x:F V.Cut) (s:ℝ) :
    warp f (shift x s)=shift (warp f x) s :=
  (warpIso f).toPush.push_shift ..
lemma warp_anchor (s:ℝ):warp f (anchor s)=anchor s :=
  (warpIso f).toPush.push_anchor ..
lemma warp_clip (x:F V.Cut) (a b:ℝ) :
    warp f (clip x a b)=clip (warp f x) a b :=
  (warpIso f).toPush.push_clip ..
@[simp] lemma displ_warp (x y:F V.Cut) :
    displ (warp f x) (warp f y)=displ x y :=
  ((warpIso f).embed.displ_push x y).trans (by simp)
variable {f}
lemma cut_warp (hf:Bijective f) (x:F V.Cut) (t:ℝ) :
    cut (warp f x) t=f.map (cut x t):=by
  rw [cut_warpIso,warpIso,dite_eq_left hf,Hom.rIso_apply]
lemma warp_eq {x:F V.Cut} (h:∀ t,f.Stable (cut x t)):warp f x=x:=by
  apply cut_ext
  intro t
  by_cases hf:Bijective f
  · rw [cut_warp hf,(h t).map_eq hf.1]
  · rw [cut_warpIso,warpIso,dite_eq_right hf,RIso.one_apply]
@[simp] lemma warp_one (x:F V.Cut):warp 1 x=x:=warp_eq fun _ => .one
lemma warp_mul {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)} (hf:Bijective f) (hg:Bijective g) (x:F V.Cut) :
    warp (f*g) x=warp f (warp g x) :=
  cut_ext fun _=>by rw [cut_warp hf,cut_warp hg,cut_warp,Hom.mul_map];exact hf.comp hg
variable (f)
def unwarp:F V.Cut→F V.Cut:=push (warpIso f).symm
@[simp] lemma unwarp_warp (x:F V.Cut):unwarp f (warp f x)=x :=
  (warpIso f).symm_push_push (X:=F V.Cut) (Y:=F V.Cut) x
@[simp] lemma warp_unwarp (x:F V.Cut):warp f (unwarp f x)=x :=
  (warpIso f).push_symm_push (Y:=F V.Cut) (X:=F V.Cut) x
lemma isometry_unwarp:Isometry (unwarp f) :=
  (warpIso f).symm.isometry_push (X:=F V.Cut) (Y:=F V.Cut)
@[simp] lemma dist_unwarp (x y:F V.Cut):dist (unwarp f x) (unwarp f y)=dist x y :=
  (isometry_unwarp f).dist_eq ..
@[simp] lemma unwarp_zero:unwarp f 0=0:=(warpIso f).symm.toPush.push_zero
@[simp] lemma size_unwarp (x:F V.Cut):size (unwarp f x)=size x:=by
  rw [← size_warp f,warp_unwarp]
@[simp] lemma pair_unwarp (x y:F V.Cut):pair (unwarp f x) (unwarp f y)=pair x y:=by
  simp [pair]
lemma unwarp_mono:Monotone (unwarp f):=(warpIso f).symm.toPush.push_mono
lemma unwarp_cadd (x y:F V.Cut) :
    unwarp f (cadd x y)=cadd (unwarp f x) (unwarp f y) :=
  (warpIso f).symm.embed.push_cadd ..
lemma unwarp_anchor (s:ℝ):unwarp f (anchor s)=anchor s :=
  (warpIso f).symm.toPush.push_anchor ..
lemma unwarp_clip (x:F V.Cut) (a b:ℝ) :
    unwarp f (clip x a b)=clip (unwarp f x) a b :=
  (warpIso f).symm.toPush.push_clip ..
@[simp] lemma displ_unwarp (x y:F V.Cut) :
    displ (unwarp f x) (unwarp f y)=displ x y:=by
  rw [← displ_warp f,warp_unwarp,warp_unwarp]
variable {f}
lemma cut_unwarp (hf:Bijective f) (x:F V.Cut) (t:ℝ) :
    cut (unwarp f x) t=f.comap (cut x t):=by
  rw [unwarp,(warpIso f).symm.toPush.cut_push,warpIso,dite_eq_left hf]
  rfl
lemma unwarp_eq {x:F V.Cut} (h:∀ t,f.Stable (cut x t)):unwarp f x=x :=
  (isometry_warp f).injective <| by rw [warp_unwarp,warp_eq h]
@[simp] lemma unwarp_one (x:F V.Cut):unwarp 1 x=x:=unwarp_eq fun _ => .one
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped unitInterval
variable {X:Type*} [Flags X] (ρ:GateAction (Obj X)) (g:Gate)
lemma cut_gateAct (x:X) (t:ℝ):cut (gateAct ρ g x) t=ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t
@[simp] lemma gateAct_one (x:X):gateAct ρ 1 x=x:=by
  apply cut_ext;intro t
  rw [cut_gateAct,map_one];rfl
lemma gateAct_mul (h:Gate) (x:X) :
    gateAct ρ (g*h) x=gateAct ρ g (gateAct ρ h x):=by
  apply cut_ext;intro t
  simp only [cut_gateAct,map_mul,RIso.mul_apply]
@[simp] lemma gateAct_inv_cancel (x:X) :
    gateAct ρ g (gateAct ρ g⁻¹ x)=x:=by
  rw [← gateAct_mul,mul_inv_cancel,gateAct_one]
@[simp] lemma inv_gateAct_cancel (x:X) :
    gateAct ρ g⁻¹ (gateAct ρ g x)=x:=by
  rw [← gateAct_mul,inv_mul_cancel,gateAct_one]
lemma isometry_gateAct:Isometry (gateAct ρ g) :=
  (ρ g).isometry_push
@[simp] lemma dist_gateAct (x y:X):dist (gateAct ρ g x) (gateAct ρ g y)=dist x y :=
  (isometry_gateAct ρ g).dist_eq ..
@[simp] lemma gateAct_zero:gateAct ρ g 0=0:=(ρ g).toPush.push_zero
@[simp] lemma size_gateAct (x:X):size (gateAct ρ g x)=size x:=by
  rw [size, ← gateAct_zero ρ g,dist_gateAct,size]
@[simp] lemma pair_gateAct (x y:X):pair (gateAct ρ g x) (gateAct ρ g y)=pair x y:=by
  simp [pair]
@[simp] lemma len_gateAct (x:X):len (gateAct ρ g x)=len x :=
  ((ρ g).embed.toGrade.len_push x).trans (one_mul _)
@[simp] lemma gap_gateAct (x y:X):gap (gateAct ρ g x) (gateAct ρ g y)=gap x y :=
  ((ρ g).embed.gap_push x y).trans (one_mul _)
@[simp] lemma displ_gateAct (x y:X) :
    displ (gateAct ρ g x) (gateAct ρ g y)=displ x y :=
  ((ρ g).embed.displ_push x y).trans (by simp)
@[simp] lemma marginal_gateAct (x:X) :
    displ 0 (gateAct ρ g x)=displ 0 x:=by
  simpa using displ_gateAct ρ g 0 x
lemma gateAct_dil (s:ℝ) (x:X) :
    gateAct ρ g (dil s x)=dil s (gateAct ρ g x) :=
  (ρ g).toPush.push_dil ..
lemma gateAct_cadd (x y:X) :
    gateAct ρ g (cadd x y)=cadd (gateAct ρ g x) (gateAct ρ g y) :=
  (ρ g).embed.push_cadd ..
lemma gateAct_chord (x y:X) (t:I) :
    gateAct ρ g (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (gateAct ρ g x) (gateAct ρ g y) t :=
  (ρ g).embed.push_chord ..
lemma gateAct_shift (x:X) (s:ℝ) :
    gateAct ρ g (shift x s)=shift (gateAct ρ g x) s :=
  (ρ g).toPush.push_shift ..
lemma gateAct_inf (x y:X) :
    gateAct ρ g (x⊓y)=gateAct ρ g x⊓gateAct ρ g y :=
  (ρ g).embed.push_inf ..
lemma gateAct_sup (x y:X) :
    gateAct ρ g (x⊔y)=gateAct ρ g x⊔gateAct ρ g y :=
  (ρ g).embed.push_sup ..
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Push
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
variable {X Y:Type*} [Flags X] [Flags Y]
variable {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
variable {f:ι→Obj X→Obj Y} {c:ℝ}
variable (hf:∀ i,Push c (f i))
variable (h:∀ U V,Tendsto (fun i=>gap (f i U) (f i V)) l (𝓝 (c*gap U V)))
include hf h
lemma gap_push_tendsto (x y:X) :
    Tendsto (fun i=>gap (push (f i) x:Y) (push (f i) y)) l (𝓝 (c*gap x y)):=by
  simp_rw [← integral_gap_cut]
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t=>c*gap (cut x t) (cut y t)) ?_ ?_
    ((integrable_gap_cut x y).const_mul c) ?_
  · exact Eventually.of_forall fun _=>(integrable_gap_cut ..).aestronglyMeasurable
  · refine Eventually.of_forall fun i=>Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (gap_nonneg ..),(hf i).cut_push,(hf i).cut_push]
    exact (hf i).gap_le ..
  · apply Eventually.of_forall
    intro t
    simpa only [(hf _).cut_push] using h (cut x t) (cut y t)
lemma call_push_tendsto (x y:X) (s:ℝ) :
    Tendsto (fun i=>call (push (f i) x:Y) (push (f i) y) s)
      l (𝓝 (c*call x y s)):=by
  simpa only [call,(hf _).push_shift] using gap_push_tendsto hf h y (shift x s)
lemma dist_push_sq_tendsto (x y:X) :
    Tendsto (fun i=>dist (push (f i) x:Y) (push (f i) y)^2)
      l (𝓝 (c*dist x y^2)):=by
  simp_rw [← area_bt,area]
  rw [mul_left_comm c, ← integral_const_mul]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t=>c*(call x y t+call y x t)) ?_ ?_
    ((Integrable.add (integrableOn_call x y 0) (integrableOn_call y x 0)).const_mul c) ?_
  · exact Eventually.of_forall fun _ =>
      (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).aestronglyMeasurable
  · refine Eventually.of_forall fun i=>Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (add_nonneg (call_nonneg ..) (call_nonneg ..)),mul_add]
    exact add_le_add ((hf i).call_push_le ..) ((hf i).call_push_le ..)
  · refine Eventually.of_forall fun s => ?_
    rw [mul_add]
    exact (call_push_tendsto hf h ..).add (call_push_tendsto hf h ..)
end OAI.NumberTheory.RFS.Push
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
variable {X Y:Type*} [Flags X] [Flags Y]
def Layered (f:X→ℝ):Prop :=
  ∀ x,Integrable (layer (fun U=>f (ind U)) x) ∧
    (∫ t,layer (fun U=>f (ind U)) x t)=f x
namespace Layered
variable {f g:X→ℝ}
lemma le (hf:Layered f) (hg:Layered g)
    (ht:f (ind ⊤)=g (ind ⊤)) (x:X)
    (h:∀ t,f (ind (cut x t))≤g (ind (cut x t))) :
    f x≤g x:=by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer,layer,ht]
  exact sub_le_sub (h t) le_rfl
lemma zero:Layered (fun _:X=>0):=by
  intro x
  rw [show layer (fun _=>0) x=0 from funext fun _=>by simp [layer]]
  simp
lemma add (hf:Layered f) (hg:Layered g):Layered (fun x=>f x+g x):=by
  intro x
  have e:layer (fun U=>f (ind U)+g (ind U)) x =
      (fun t=>layer (fun U=>f (ind U)) x t+layer (fun U=>g (ind U)) x t):=by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1,by rw [integral_add (hf x).1 (hg x).1,(hf x).2,(hg x).2]⟩
lemma const_mul (hf:Layered f) (c:ℝ):Layered (fun x=>c*f x):=by
  intro x
  have e:layer (fun U=>c*f (ind U)) x =
      (fun t=>c*layer (fun U=>f (ind U)) x t):=by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _,by rw [integral_const_mul,(hf x).2]⟩
lemma sub (hf:Layered f) (hg:Layered g):Layered (fun x=>f x - g x):=by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.const_mul (-1))
lemma sum {ι:Type*} {s:Finset ι} {g:ι→X→ℝ}
    (h:∀ i∈s,Layered (g i)):Layered (fun x => ∑ i∈s,g i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
lemma pair_left (y:X):Layered (fun x=>pair x y) :=
  fun x=>⟨integrable_layer_pair x y,integral_layer_pair x y⟩
lemma pair_right (y:X):Layered (fun x=>pair y x):=by
  simpa only [pair_comm _ y] using (pair_left y)
lemma len:Layered (fun x:X=>len x):=by
  simpa only [pair_anchor,one_mul] using (pair_left (anchor 1:X))
lemma comp_push {c:ℝ} {p:Obj Y→Obj X} (hf:Layered f) (hp:Push c p) :
    Layered (fun y=>f (push p y)):=by
  intro y
  have e:layer (fun U=>f (push p (ind U))) y =
      layer (fun U=>f (ind U)) (push p y):=by
    funext t
    rw [layer,layer,hp.cut_push,hp.push_ind,hp.push_ind,hp.top]
  rw [e]
  exact hf _
end Layered
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
variable {X Y:Type*} [Flags X] [Flags Y] {g:Levels} {x y:X}
variable {c:ℝ} {f:Obj X→Obj Y}
namespace Levels.Supports
lemma d1_eq (hx:g.Supports x) (hy:g.Supports y) :
    d1 x y = ∑ i,g.jump i*dist (cut x (g i.succ)) (cut y (g i.succ)):=by
  rw [← integral_dist_cut, ← g.integral_eq (f:=fun t=>dist (cut x t) (cut y t))]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases not_and_or.mp ht with l|h
    · rw [hx.lo (not_lt.mp l),hy.lo (not_lt.mp l),dist_self]
    · rw [hx.hi (not_le.mp h),hy.hi (not_le.mp h),dist_self]
  · intro i t ht
    rw [hx.gap i ht.1 ht.2,hy.gap i ht.1 ht.2]
lemma push (h:g.Supports x) (p:Push c f):g.Supports (push f x:Y):=by
  intro s t hst
  rw [p.cut_push,p.cut_push,h hst]
end Levels.Supports
lemma Push.push_round (p:Push c f) (g:Levels) (x:X) :
    push f (g.round x)=g.round (push f x:Y):=by
  apply ((g.supports_round x).push p).ext (g.supports_round _)
  intro i
  rw [g.cut_round,p.cut_push,p.cut_push,g.cut_round]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.WProd
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal
variable {ι:Type*} [Fintype ι] {L:ι→Type*} [∀ i,RankLat (L i)]
variable {w:ι → {r:ℝ // 0<r}}
lemma push_eval (i:ι):Push (w i).1⁻¹ (fun U:WProd L w=>U i) where
  nonneg:=inv_nonneg.mpr (w i).2.le
  bot:=rfl
  top:=rfl
  gap_le U V:=by
    rw [le_inv_mul_iff₀ (w i).2,gap_eq]
    exact Finset.single_le_sum (fun j _=>mul_nonneg (w j).2.le (gap_nonneg ..))
      (Finset.mem_univ i)
lemma tailLen_eq (x:ℝ→WProd L w) (t:ℝ) :
    tailLen x t = ∑ i,(w i).1*tailLen (fun u=>x u i) t:=by
  simp only [tailLen,len_eq,total_eq,mul_sub,Finset.sum_sub_distrib]
  split <;> simp
lemma isFil_iff (x:ℝ→WProd L w):IsFil x ↔ ∀ i,IsFil fun t=>x t i:=by
  refine ⟨fun h i=>(push_eval i).isFil h,fun h =>
    ⟨fun _ _ e i=>(h i).anti e,
     fun t=>tendsto_iff.mpr fun i=>(h i).left t, ?_⟩⟩
  simp_rw [tailLen_eq,Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  simpa only [mul_left_comm (w i).1] using (h i).tail.const_mul (w i).1
variable [∀ i,FTh (L i)] [FTh (WProd L w)]
def get (x:F (WProd L w)) (i:ι):F (L i):=pushF (fun U=>U i) x
def join (x:∀ i,F (L i)):F (WProd L w) :=
  assemble _ fun t=>mk fun i=>cut (x i) t
lemma cut_get (x:F (WProd L w)) (i:ι) (t:ℝ) :
    cut (get x i) t=cut x t i :=
  (push_eval (w:=w) (L:=L) i).cut_push (X:=F (WProd L w)) (Y:=F (L i)) x t
lemma cut_join (x:∀ i,F (L i)) (t:ℝ) :
    cut (join (w:=w) x) t=mk fun i=>cut (x i) t :=
  congrFun (cut_assemble ((isFil_iff _).mpr fun i=>isFil_cut (x i))) t
@[simp] lemma get_join (x:∀ i,F (L i)):get (join (w:=w) x)=x :=
  funext fun i=>cut_ext fun t=>by rw [cut_get,cut_join,mk_apply]
@[simp] lemma join_get (x:F (WProd L w)):join (get x)=x:=by
  apply cut_ext
  intro t
  rw [cut_join]
  apply WProd.ext
  exact fun i=>cut_get x i t
variable (x y:F (WProd L w))
lemma le_get_iff:x≤y ↔ ∀ i,get x i≤get y i:=by
  simp only [le_iff_cut,cut_get]
  exact forall_comm
lemma get_ext {x y:F (WProd L w)} (h:∀ i,get x i=get y i):x=y:=by
  rw [← join_get x, ← join_get y,funext h]
def getIso:F (WProd L w) ≃o (∀ i,F (L i)) where
  toFun:=get
  invFun:=join
  left_inv:=join_get
  right_inv:=get_join
  map_rel_iff':=(le_get_iff ..).symm
@[simp] lemma get_zero (i:ι):get (0:F (WProd L w)) i=0 :=
  (push_eval (w:=w) (L:=L) i).push_zero (X:=F (WProd L w)) (Y:=F (L i))
@[simp] lemma get_shift (s:ℝ) (i:ι) :
    get (shift x s) i=shift (get x i) s :=
  (push_eval (w:=w) (L:=L) i).push_shift (X:=F (WProd L w)) (Y:=F (L i)) ..
@[simp] lemma get_dil (s:ℝ) (i:ι) :
    get (dil s x) i=dil s (get x i) :=
  (push_eval (w:=w) (L:=L) i).push_dil (X:=F (WProd L w)) (Y:=F (L i)) ..
@[simp] lemma get_inf (i:ι):get (x⊓y) i=get x i⊓get y i :=
  congrFun (getIso.map_inf x y) i
@[simp] lemma get_sup (i:ι):get (x⊔y) i=get x i⊔get y i :=
  congrFun (getIso.map_sup x y) i
lemma len_get:len x = ∑ i,(w i).1*len (get x i):=by
  rw [len_eq_cut]
  have:tailLen (cut x)=fun t => ∑ i,(w i).1*tailLen (cut (get x i)) t:=by
    ext t
    rw [tailLen_eq]
    simp only [tailLen,cut_get]
    rfl
  rw [this,integral_finsetSum _ fun i _=>(integrable_tail _).const_mul _]
  simp only [integral_const_mul, ← len_eq_cut]
lemma gap_get:gap x y = ∑ i,(w i).1*gap (get x i) (get y i):=by
  rw [gap,len_get,len_get (x⊓y)]
  simp only [get_inf,gap,mul_sub,Finset.sum_sub_distrib]
lemma call_get (s:ℝ) :
    call x y s = ∑ i,(w i).1*call (get x i) (get y i) s:=by
  rw [call,gap_get]
  simp only [get_shift,call]
lemma displ_get :
    displ x y = ∑ i,ENNReal.ofReal (w i).1•displ (get x i) (get y i):=by
  refine displ_unique (integrable_finsetSum_measure.mpr fun i _ =>
    (displ_int ..).smul_measure ENNReal.ofReal_ne_top) fun s => ?_
  rw [call_get,strike,integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (w i).2.le,
      ← strike,displ_call]
  · intro i _
    exact (((displ_int ..).sub (integrable_const s)).sup
      (integrable_const 0)).smul_measure ENNReal.ofReal_ne_top
lemma dist_sq_get:dist x y^2 = ∑ i,(w i).1*dist (get x i) (get y i)^2:=by
  rw [← displ_second (bt_tight x) (bt_tight y),displ_get,integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (w i).2.le,
      displ_second (bt_tight _) (bt_tight _)]
  · exact fun i _=>(displ_sq ..).smul_measure ENNReal.ofReal_ne_top
lemma size_sq_get:size x^2 = ∑ i,(w i).1*size (get x i)^2:=by
  simpa only [size,get_zero] using dist_sq_get x 0
lemma pair_get:pair x y = ∑ i,(w i).1*pair (get x i) (get y i):=by
  rw [pair,dist_sq_get,size_sq_get x,size_sq_get y]
  simp only [pair, ← mul_div_assoc,mul_add,mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
lemma chord_eq (t:I) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t=join fun i=>Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (get x i) (get y i) t:=by
  symm
  apply eq_chord <;> rw [← sq_le_sq₀ dist_nonneg (mul_nonneg _ dist_nonneg)] <;>
    try exact t.2.1
  all_goals try exact sub_nonneg.mpr t.2.2
  all_goals
    rw [dist_sq_get,mul_pow,dist_sq_get x y,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [get_join]
  · rw [dist_chord_left,mul_pow,mul_left_comm]
  · rw [dist_chord_right,mul_pow,mul_left_comm]
@[simp] lemma get_chord (t:I) (i:ι) :
    get (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t) i=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (get x i) (get y i) t:=by rw [chord_eq,get_join]
@[simp] lemma get_cadd (i:ι) :
    get (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) i=Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (get x i) (get y i):=by simp [cadd_eq]
lemma continuous_join:Continuous (join (L:=L) (w:=w)):=by
  rw [continuous_iff_continuousAt]
  intro x
  have h:Continuous fun y=>dist (join (w:=w) y) (join x)^2:=by
    simp_rw [dist_sq_get,get_join]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).dist continuous_const).pow 2)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using (h.sqrt.tendsto x)
end OAI.NumberTheory.RFS.WProd
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Terminal
variable {L M:Type*} [RankLat L] [RankLat M] {p:ℝ} {f g:L→M}
def loss (f:L→M) (x y:L):ℝ :=
  len (f (x⊔y)) - len (f x⊔f y)
lemma loss_two (h:Grade p f) (x y:L) :
    2*loss f x y=p*dist x y - dist (f x) (f y):=by
  have v:=len_val (f x) (f y)
  rw [h.len_eq,h.len_eq] at v
  rw [dist_eq_d1,dist_eq_d1,d1_eq_sub,d1_eq_sub,loss,h.len_eq]
  linarith only [v,congrArg (p * ·) (len_val x y)]
lemma loss_invariant (hf:Grade p f) (hg:Grade p g) {x y:L}
    (h:dist (f x) (f y)=dist (g x) (g y)):loss f x y=loss g x y:=by
  linarith [loss_two hf x y,loss_two hg x y]
lemma loss_sort (h:Grade p f) (x y:L) :
    dist (f (x⊓y)) (f x⊓f y)+dist (f (x⊔y)) (f x⊔f y)=2*loss f x y:=by
  rw [loss_two h,dist_eq_d1,dist_eq_d1,dist_eq_d1,dist_eq_d1,
    d1_of_le (le_inf (h.mono inf_le_left) (h.mono inf_le_right)),
    d1_of_ge (sup_le (h.mono le_sup_left) (h.mono le_sup_right)),
    d1_eq_sub,d1_eq_sub,h.len_eq,h.len_eq]
  ring
lemma sort_le (hf:Grade p f) (hg:Grade p g) (a b c d:L) :
    dist (f (a⊓c)) (g (b⊓d))+dist (f (a⊔c)) (g (b⊔d)) ≤
      dist (f a) (g b)+dist (f c) (g d)+2*loss f a c+2*loss g b d:=by
  refine (add_le_add (dist_triangle4_right _ _ (f a⊓f c) (g b⊓g d))
    (dist_triangle4_right _ _ (f a⊔f c) (g b⊔g d))).trans ?_
  have h:=d1_sort (f a) (f c) (g b) (g d)
  simp_rw [← dist_eq_d1] at h
  linarith only [h,loss_sort hf a c,loss_sort hg b d]
end Terminal
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.Activation
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set Filter
variable {X:Type*} [Flags X] {x y:X} {a b R:ℝ}
lemma gap_of_cap (hx:InCap a b x) (hy:InCap a b y) :
    gap x y = ∫ t in Icc a b,gap (cut x t) (cut y t):=by
  rw [← integral_gap_cut, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases lt:t<a
  · simp [lt.not_ge,hx.cut_top lt.le,hy.cut_top lt.le]
  by_cases gt:b<t
  · simp [gt.not_ge,hx.cut_bot gt,hy.cut_bot gt]
  simp [not_lt.mp lt,not_lt.mp gt]
lemma d1_eq_of_len_eq (h:len x=len y):d1 x y=2*gap x y:=by
  rw [d1_eq]
  linarith only [gap_sub_rev x y,h]
lemma gap_clip (x y:X) (hab:a≤b) :
    gap (clip x a b) (clip y a b) = ∫ t in Icc a b,gap (cut x t) (cut y t):=by
  rw [gap_of_cap (inCap_clip _ hab) (inCap_clip _ hab),integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp [cut_clip,ht.1.not_ge,ht.2]
lemma gap_cadd_wedge (hx:InCap (-R) R x) (hy:InCap (-R) R y) :
    IntegrableOn (fun t=>len (cut x t⊓cut y (-t))) (Icc (-R) R) ∧
    gap (cadd x y) 0 = ∫ t in Icc (-R) R,len (cut x t⊓cut y (-t)):=by
  obtain ⟨S,hS,hx',hy'⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,h⟩:=hS.scores
  have:=h.finite
  let f (t:ℝ) (ω:X→ℝ):ℝ:=if t≤ω x ∧ -t≤ω y then 1 else 0
  have hf:Integrable (Function.uncurry f) ((volume.restrict (Icc (-R) R)).prod μ):=by
    refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.ite (?_:MeasurableSet _) ?_ ?_)
      · change MeasurableSet
          ({z:ℝ×(X→ℝ) | z.1≤z.2 x} ∩ {z:ℝ×(X→ℝ) | -z.1≤z.2 y})
        apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop
      · exact measurable_const
      · exact measurable_const
    · simp [Function.uncurry,f];split <;> simp
  have he (t:ℝ):len (cut x t⊓cut y (-t)) = ∫ ω,f t ω ∂μ:=by
    have huv:=hS.patch.inf_mem (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))
    rw [← one_mul (len _), ← h.measure_seen huv, ← integral_indicator_one (measurableSet_seen _)]
    refine integral_congr_ae ?_
    filter_upwards [(h.seen_inf (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))).trans
      ((h.seen_cut hx' t).inter (h.seen_cut hy' (-t)))] with ω e
    have e':ω∈seen (cut x t⊓cut y (-t))↔t≤ω x ∧ -t≤ω y:=e
    simp [indicator,f,e']
  simp_rw [he]
  refine ⟨hf.integral_prod_left, ?_⟩
  have hz:=hS.flat.cadd_mem hx' hy'
  rw [integral_integral_swap hf,gap_eq_sup,len_zero,sub_zero, ← one_mul (len _),
    ← h.integral (hS.sup_mem hz hS.flat.zero_mem)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_sup hz hS.flat.zero_mem,h.ae_zero,h.ae_cadd hx' hy',
    h.ae_cap hS hx' hx,h.ae_cap hS hy' hy] with ω hsup h0 hadd cx cy
  rw [hsup,h0,hadd]
  have hf':(fun t=>f t ω)=(Icc (-ω y) (ω x)).indicator (fun _=>(1:ℝ)):=by
    ext t;simp [f,indicator,neg_le,and_comm]
  rw [hf',setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr
    (Icc_subset_Icc (neg_le_neg cy.2) cx.2),setIntegral_const,Real.volume_real_Icc]
  simp
lemma gap_cadd_clip (x y:X) (hR:0≤R) :
    IntegrableOn (fun t=>len (cut x t⊓cut y (-t))) (Icc (-R) R) ∧
    gap (cadd (clip x (-R) R) (clip y (-R) R)) 0 =
      ∫ t in Icc (-R) R,len (cut x t⊓cut y (-t)):=by
  have h : -R≤R:=neg_le_self hR
  obtain ⟨hi,he⟩:=gap_cadd_wedge (inCap_clip x h) (inCap_clip y h)
  have eq:(fun t=>len (cut (clip x (-R) R) t⊓cut (clip y (-R) R) (-t)))
      =ᵐ[volume.restrict (Icc (-R) R)] (fun t=>len (cut x t⊓cut y (-t))):=by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [cut_clip,ite_eq_right ht.1.not_ge,ite_eq_left ht.2.le,
      ite_eq_right (neg_lt_neg ht.2).not_ge,ite_eq_left (neg_le.mp ht.1.le)]
  exact ⟨hi.congr eq,he.trans (integral_congr_ae eq)⟩
lemma cap_cadd {c d:ℝ} (hx:InCap a b x) (hy:InCap c d y) :
    InCap (a+c) (b+d) (cadd x y):=by
  constructor
  · simpa only [cadd_anchor,shift_anchor] using cadd_mono hx.1 hy.1
  · simpa only [cadd_anchor,shift_anchor] using cadd_mono hx.2 hy.2
lemma size_cadd_clip (hR:0≤R)
    (he:len (clip x (-R) R)+len (clip y (-R) R)=0) :
    size (cadd (clip x (-R) R) (clip y (-R) R))^2 ≤
      8*R * ∫ t in Icc (-R) R,len (cut x t⊓cut y (-t)):=by
  refine (dist_sq_cap
    (cap_cadd (inCap_clip x (neg_le_self hR)) (inCap_clip y (neg_le_self hR)))
    ⟨anchor_nonpos (by linarith),anchor_nonneg (by linarith)⟩).trans_eq ?_
  rw [d1_eq_of_len_eq (by rw [len_cadd,he,len_zero]),(gap_cadd_clip x y hR).2]
  ring
lemma clip_opposite (hop:cadd x y=0) (hR:0≤R) :
    cadd (clip x (-R) R) (clip y (-R) R)=0:=by
  obtain ⟨S,hS,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,h⟩:=hS.scores
  have hb:=hS.anchor_mem R
  have ha:=hS.anchor_mem (-R)
  have cm {z} (hz:z∈S):clip z (-R) R∈S:=hS.sup_mem (hS.inf_mem hz hb) ha
  have ae {z} (hz:z∈S) :
      ∀ᵐ ω ∂μ,ω (clip z (-R) R)=max (min (ω z) R) (-R):=by
    filter_upwards [h.ae_inf hz hb,h.ae_sup (hS.inf_mem hz hb) ha,h.ae_anchor R,
      h.ae_anchor (-R)] with ω h₁ h₂ h₃ h₄
    rw [clip,h₂,h₁,h₃,h₄]
  refine h.eq_of_ae hS (hS.flat.cadd_mem (cm hx) (cm hy)) hS.flat.zero_mem ?_
  filter_upwards [h.ae_zero,h.ae_cadd hx hy,h.ae_cadd (cm hx) (cm hy),ae hx,ae hy]
    with ω h0 hop' hc hx' hy'
  rw [hop,h0] at hop'
  rw [hc,h0,hx',hy',show ω y = -ω x by linarith]
  grind
end OAI.NumberTheory.RFS.Activation
end
end
end
section
section
section
namespace OAI.NumberTheory.RFS.Delay
open Ops Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X]
structure AtPrice (D:Delay (Obj X)) (x:X):Prop extends D.Good where
  capped:Capped x
  cut_eq (t:ℝ):cut x t=D.leader (-t)
  deg_bot:D.deg ⊥ = 0
variable {D:Delay (Obj X)} {x:X} {W:Obj X}
lemma Good.le_sum_gr (h:D.Good) (hbot:D.deg ⊥ = 0) (p:Paving x)
    (chain:∀ i,D.Small (p.chain i)) (hW:D.Small W) :
    D.deg W ≤ ∑ i,(D.deg (p.gr i W) - D.deg (p.lo i)):=by
  calc
    D.deg W = ∑ i,(D.deg (W⊓p.hi i) - D.deg (W⊓p.lo i)):=by
      simpa [hbot] using (p.sum_through (fun U=>D.deg (W⊓U))).symm
    _≤_:=by
      refine Finset.sum_le_sum fun i _ => ?_
      have k:D.Small (p.lo i):=chain _
      have l:D.Small (p.hi i):=chain _
      have u:=h.super (h.inf hW l) k
      rw [p.slice] at u
      unfold Paving.gr
      linarith
lemma Good.sub_le_of_opt (h:D.Good) {s:ℝ} (hW:D.Opt (-s) W)
    {U} (hU:D.Small U) :
    D.deg U - D.deg W ≤ s*(len U - len W):=by
  linarith [hW.2,h.bound hU (-s)]
namespace AtPrice
variable (h:D.AtPrice x)
include h
lemma opt_cut (t):D.Opt (-t) (cut x t):=by
  rw [h.cut_eq]
  exact h.toGood.opt_leader _
lemma le_upper (p:Paving x) (hW:D.Small W) :
    D.deg W≤pair p.upper (ind W):=by
  rw [p.pair_upper]
  refine (h.toGood.le_sum_gr h.deg_bot p (fun i=>(h.opt_cut _).1) hW).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact h.toGood.sub_le_of_opt (h.opt_cut (p.right i))
    (h.sup (h.inf hW (h.opt_cut (p.left i)).1) (h.opt_cut (p.right i)).1)
lemma lower_le (p:Paving x) {s:ℝ} (hW:D.Opt s W) :
    pair p.lower (ind W)≤D.deg W:=by
  rw [p.pair_lower]
  calc
    _ ≤ ∑ i,(D.deg (W⊓p.hi i) - D.deg (W⊓p.lo i)):=by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi:D.Opt (-p.left i) (p.hi i):=h.opt_cut _
      have hu:D.Small (W⊓p.lo i):=h.inf hW.1 (h.opt_cut (p.right i)).1
      rcases lt_or_ge (-p.left i) s with ht|ht
      · rw [p.mass_eq,inf_eq_right.mpr (h.toGood.opt_mono hi hW ht)]
        linarith [h.toGood.sub_le_of_opt hi hu]
      · have hw:W≤p.hi i:=by
          change W≤cut x (p.left i)
          rw [h.cut_eq]
          exact (Good.le_leader hW).trans (h.toGood.mono ht)
        refine (mul_le_mul_of_nonneg_right (le_neg.mpr ht) (p.mass_nonneg i W)).trans ?_
        rw [p.mass_eq,inf_eq_left.mpr hw]
        linarith [hW.2,h.bound hu s]
    _=_:=by simpa [h.deg_bot] using p.sum_through (fun U=>D.deg (W⊓U))
private lemma exists_tight (W:Obj X) {ε:ℝ} (he:0<ε) :
    ∃ p:Paving x,pair p.upper (ind W)≤pair p.lower (ind W)+ε:=by
  have hw:0<len W+1:=add_pos_of_nonneg_of_pos (len_nonneg _) one_pos
  obtain ⟨p,hp⟩:=Paving.exists_of_capped h.capped (div_pos he hw)
  use p
  rw [Paving.upper,pair_shift_left,len_ind]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    p.grid.mesh_nonneg).trans ((le_div_iff₀ hw).mp hp))
lemma support (hW:D.Small W):D.deg W≤pair x (ind W):=by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p,hp⟩:=exists_tight h W he
  exact (h.le_upper p hW).trans (hp.trans (add_le_add
    (pair_mono_left p.lower_le (ind_nonneg W)) le_rfl))
lemma eq_pair {s:ℝ} (hW:D.Opt s W):D.deg W=pair x (ind W):=by
  refine (h.support hW.1).antisymm (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨p,hp⟩:=exists_tight h W he
  exact (pair_mono_left p.le_upper (ind_nonneg W)).trans
    (hp.trans (add_le_add (h.lower_le p hW) le_rfl))
lemma eq_pair_cut (t):D.deg (cut x t)=pair x (ind (cut x t)) :=
  h.eq_pair (h.opt_cut t)
lemma deg_top:D.deg ⊤ = len x:=by
  obtain ⟨a,b,ha,_⟩:=h.capped
  have k:=h.eq_pair_cut a
  rw [anchor_le_iff.mp ha,ind_top,pair_anchor,one_mul] at k
  exact k
variable {E:Delay (Obj X)} {y:X}
lemma compare (k:E.AtPrice y) (a b:ℝ) (small:∀ U,D.Small U↔E.Small U)
    (inc:∀ ⦃U V⦄, D.Small U→D.Small V→U≤V →
      D.deg V+a*len V - (D.deg U+a*len U) ≤
        E.deg V+b*len V - (E.deg U+b*len U)) :
    shift x a ≤ shift y b:=by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift,cut_shift]
  let U:=cut x (t - a)
  let V:=cut y (t - b)
  have hu:D.Opt (-(t-a)) U:=h.opt_cut _
  have hv:E.Opt (-(t-b)) V:=k.opt_cut _
  have hvs:=(small V).mpr hv.1
  have hs:=(small _).mp (h.sup hu.1 hvs)
  rw [k.cut_eq]
  refine (le_sup_left (a:=U) (b:=V)).trans (Good.le_leader
    ⟨hs,(k.bound hs _).antisymm ?_⟩)
  linear_combination
    h.super hu.1 hvs+h.bound (h.inf hu.1 hvs) (-(t-a)) - hu.2 -
    hv.2+inc hvs (h.sup hu.1 hvs) le_sup_right+(t-a)*len_val U V
lemma congr (k:E.AtPrice y) (a b:ℝ) (small:∀ U,D.Small U↔E.Small U)
    (eqn:∀ ⦃U⦄, D.Small U→D.deg U+a*len U=E.deg U+b*len U) :
    shift x a=shift y b:=by
  apply le_antisymm
  · exact h.compare k a b small fun U V hU hV _=>by rw [eqn hU,eqn hV]
  · exact k.compare h b a (fun U=>(small U).symm) fun U V hU hV _=>by
      rw [eqn ((small U).mpr hU),eqn ((small V).mpr hV)]
end AtPrice
lemma Good.atPrice (h:D.Good) (z:D.deg ⊥ = 0)
    {a b:ℝ} (ha:D.Opt a ⊥) (hb:D.Opt b ⊤) :
    D.AtPrice (assemble X fun t=>D.leader (-t)):=by
  have low (t) (ht:t ≤ -b):D.leader (-t) = ⊤ :=
    top_unique ((le_leader hb).trans (h.mono (le_neg.mpr ht)))
  have high (t) (ht : -a<t):D.leader (-t) = ⊥ :=
    bot_unique (h.opt_mono (h.opt_leader _) ha (neg_lt.mp ht))
  have H:IsFil (fun t=>D.leader (-t)):=by
    refine isFil_bounded _ (fun _ _ e=>h.mono (neg_le_neg e)) (fun t => ?_) _ _ low high
    have e:Set.Iic t=insert t (Set.Iio t):=by
      ext;simp only [Set.mem_Iic,Set.mem_insert_iff,Set.mem_Iio,le_iff_eq_or_lt]
    rw [e,continuousWithinAt_insert_self]
    exact (h.right _).comp tendsto_neg_nhdsLT
  refine ⟨h,⟨-b,-a,?_⟩,congrFun (cut_assemble H),z⟩
  rw [anchor_le_iff,le_anchor_iff,cut_assemble H]
  exact ⟨low _ le_rfl,high⟩
end OAI.NumberTheory.RFS.Delay
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
structure Read (Ω:Type*) where
  weight:Ω→ℝ
  pos:∀ x,0≤weight x
namespace Read
open MeasureTheory Filter
open scoped BigOperators Topology
variable {Ω:Type*} [Fintype Ω] (r:Read Ω)
def run (f:Ω→ℝ) := ∑ x,r.weight x*f x
instance:CoeFun (Read Ω) (fun _=>(Ω→ℝ)→ℝ):=⟨run⟩
lemma mono {f g} (h:∀ x,f x≤g x):r f≤r g :=
  Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (h x) (r.pos x)
lemma congr {f g} (h:∀ x,f x=g x):r f=r g:=congrArg r.run (funext h)
lemma zero:r (fun _=>0)=0:=by simp [run]
lemma nn {f} (h:∀ x,0≤f x):0≤r f:=r.zero ▸ r.mono h
lemma add (f g):r (fun x=>f x+g x)=r f+r g:=by
  simp [run,mul_add,Finset.sum_add_distrib]
lemma sub (f g):r (fun x=>f x - g x)=r f - r g:=by
  simp [run,mul_sub,Finset.sum_sub_distrib]
lemma mul (c:ℝ) (f):r (fun x=>c*f x)=c*r f:=by
  simp only [run,mul_left_comm _ c,Finset.mul_sum]
lemma div (f) (c:ℝ):r (fun x=>f x/c)=r f/c:=by
  simp only [run, ← mul_div_assoc,Finset.sum_div]
lemma sum {ι:Type*} [Fintype ι] (f:ι→Ω→ℝ) :
    r (fun x => ∑ i,f i x) = ∑ i,r (f i):=by
  simp only [run,Finset.mul_sum];rw [Finset.sum_comm]
lemma limit {B:Type*} {u:Filter B} {f:B→Ω→ℝ} {a:Ω→ℝ}
    (h:∀ x,Tendsto (fun b=>f b x) u (𝓝 (a x))) :
    Tendsto (fun b=>r (f b)) u (𝓝 (r a)) :=
  tendsto_finsetSum _ fun x _=>(h x).const_mul _
lemma continuous {B:Type*} [TopologicalSpace B] {f:B→Ω→ℝ}
    (h:∀ x,Continuous fun b=>f b x) :
    Continuous fun b=>r (f b) :=
  continuous_iff_continuousAt.mpr fun _=>r.limit fun x=>(h x).continuousAt
lemma integrable {f:ℝ→Ω→ℝ} (h:∀ x,Integrable (fun z=>f z x)) :
    Integrable fun z=>r (f z) :=
  integrable_finsetSum _ fun x _=>(h x).const_mul _
lemma integral {f:ℝ→Ω→ℝ} (h:∀ x,Integrable (fun z=>f z x)) :
    (∫ z,r (f z))=r (fun x => ∫ z,f z x):=by
  unfold run
  rw [integral_finsetSum _ (fun x _=>(h x).const_mul _)]
  simp_rw [integral_const_mul]
section
variable {ι:Type*} [Fintype ι] (F:ι→Read Ω) {w:ι→ℝ} (h:∀ i,0≤w i)
def mixture:(∀ i,0≤w i)→Read Ω:=fun p =>
  ⟨fun x=>𝔼 i,w i*(F i).weight x,fun x=>avg_nn fun i=>mul_nonneg (p i) ((F i).pos x)⟩
lemma mixture_run (f):mixture F h f=𝔼 i,w i*F i f:=by
  simp only [run,mixture,Finset.mul_sum,Finset.expect_sum_comm,Finset.expect_mul,mul_assoc]
end
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {A:Type*} [MeasurableSpace A] (μ:Measure A)
def ofMap (f:A→Ω):Read Ω :=
  ⟨fun x=>(μ.map f).real {x},fun _=>measureReal_nonneg⟩
lemma ofMap_run [IsFiniteMeasure μ] {f:A→Ω} (h:Measurable f) (g) :
    ofMap μ f g = ∫ x,g (f x) ∂μ:=by
  rw [← integral_map h.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl
end Read
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real Filter Topology
universe u
variable (p:Param)
set_option maxRecDepth 8192 in
private lemma  rankRecipExists (x:ℝ) (n:ℕ) (h:0<x) :
    ∃ y:ℝ,y=1/x^n∧0<y :=
  ⟨_,rfl,one_div_pos.mpr (pow_pos h n)⟩
set_option maxRecDepth 8192 in
def rankRecip (x:ℝ) (n:ℕ) (h:0<x):=(rankRecipExists x n h).choose
set_option maxRecDepth 8192 in
lemma rankRecip_pos (x:ℝ) (n:ℕ) (h:0<x):0<rankRecip x n h:=(rankRecipExists x n h).choose_spec.2
set_option maxRecDepth 8192 in
lemma rankRecip_eq (x:ℝ) (n:ℕ) (h:0<x):rankRecip x n h=1/x^n:=(rankRecipExists x n h).choose_spec.1
set_option maxRecDepth 8192 in
def δ:ℝ:=rankRecip p.P 3000 p.P_pos
set_option maxRecDepth 8192 in
lemma δ_pos:0<δ p:=rankRecip_pos p.P 3000 p.P_pos
set_option maxRecDepth 8192 in
lemma δ_eq:δ p=1/p.P^3000:=rankRecip_eq p.P 3000 p.P_pos
set_option maxRecDepth 8192 in
lemma hasGrid :
    ∃ g:Levels,g.lo = -(2*p.P)∧g.hi=2*p.P∧g.mesh≤δ p/2 :=
  by
    have h:0<δ p/2:=half_pos (δ_pos p)
    exact Levels.exists_fine (by linarith only [p.ubP,p.P_pos]) h
def grid:=(hasGrid p).choose
variable {X:Type u} [Flags X]
def mesh (x:X):X :=
  shift ((grid p).round x) (-len ((grid p).round x))
lemma mesh_len (hn:rate X=1) (x:X):len (mesh p x)=0:=by
  simp [mesh,len_shift,hn]
lemma mesh_simple (x:X):Simple (mesh p x) :=
  ((grid p).supports_round x).simple.shift _
lemma mesh_cut (x:X) (P:Obj X→Prop) (ht:P ⊤) (hb:P ⊥)
    (hx:∀ t,P (cut x t)) (t):P (cut (mesh p x) t):=by
  rw [mesh,cut_shift]
  exact ((grid p).supports_round x).cases_cut ht hb (fun i=>by rw [Levels.cut_round];apply hx) _
lemma grid_spec :
    (grid p).lo = -(2*p.P)∧(grid p).hi=2*p.P∧(grid p).mesh≤δ p/2 :=
  (hasGrid p).choose_spec
set_option maxRecDepth 8192 in
lemma mesh_cap (hn:rate X=1) (x:X):InCap (-(p.P^2)) (p.P^2) (mesh p x):=by
  have h:=((grid p).supports_round x).cap
  rw [(grid_spec p).1,(grid_spec p).2.1] at h
  have l:=len_mono h.1
  have r:=len_mono h.2
  rw [len_anchor,hn] at l r
  have:4*p.P≤p.P^2:=by rw [sq];exact mul_le_mul_of_nonneg_right ((show (4:ℝ)≤1e95 by norm_num).trans p.ubP) p.P_pos.le
  refine (h.shift _).mono ?_ ?_ <;> linarith
private lemma clip_point {a:ℝ} (ha:0≤a) (t:ℝ) :
    (max (min t a) (-a) - t)^2≤2*exp (-a)*(exp t+exp (-t)):=by
  have h (s) (hs:a ≤ s):(s-a)^2≤2*exp (-a)*exp s:=by
    have k:=pow_div_factorial_le_exp _ (sub_nonneg.mpr hs) 2
    norm_num [Nat.factorial] at k
    rw [mul_assoc, ←exp_add,neg_add_eq_sub]
    linarith
  rw [mul_add]
  rcases le_total a t with ht|ht
  · rw [min_eq_right ht,max_eq_left (by linarith),show (a-t)^2=(t-a)^2 by ring]
    exact (h t ht).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left ht]
  rcases le_total (-a) t with h'|h'
  · rw [max_eq_left h',sub_self]
    rw [zero_pow (by decide)]
    positivity
  · rw [max_eq_right h',show -a-t = -t-a by ring]
    exact (h (-t) (by linarith)).trans (le_add_of_nonneg_left (by positivity))
variable [FlagTheory.{u}] {p} {x:X}
structure Regular (p:Param) (x:X):Prop where
  norm:rate X=1
  center:len x=0
  upper:Bnd 0 x 1 p.P
  lower:Bnd x 0 1 p.P
set_option maxRecDepth 8192 in
lemma Regular.clip_dist (h:Regular p x) :
    dist x (clip x (-(2*p.P)) (2*p.P))≤δ p/2:=by
  apply le_of_sq_le_sq _ (half_pos (δ_pos p) |>.le)
  rw [dist_sq_clip]
  have plus:Bill (displ 0 x) (fun t=>exp t) (exp p.P):=by
    simpa [Moment] using h.upper.moment
  have minus:Bill (displ 0 x) (fun t=>exp (-t)) (exp p.P):=by
    simpa [Moment] using h.lower.reverse
  refine (((plus.add minus).scale (by positivity)).mono (by fun_prop)
    (fun _=>sq_nonneg _) (clip_point (by (have:=p.P_pos;positivity)))).bound.trans ?_
  rw [← two_mul,mul_mul_mul_comm, ← exp_add,show -(2*p.P)+p.P = -p.P by ring]
  (have hp:=p.P_pos;have a:16*p.P^6000≤Real.exp p.P:=(by apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp;rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,p.logP_eq,Real.log_exp];have h:=p.coefLN (a:=1) (b:=2) (c:=7000) (by decide) (by norm_num);rw [pow_one] at h;push_cast;linarith only [h,p.LpowP (n:=2) (by norm_num),p.ubL,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<16)]);rw [Real.exp_neg,δ_eq];have:=Real.exp_pos p.P;field_simp;linarith only [a])
set_option maxRecDepth 8192 in
lemma Regular.dist_mesh (h:Regular p x):dist x (mesh p x)≤δ p:=by
  rw [dist_comm]
  have dc:dist (mesh p x) x≤dist ((grid p).round x) x:=by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [mesh,dist_sq_shift,h.norm,h.center]
    nlinarith
  have k:=(grid p).dist_round_clip x
  rw [(grid_spec p).1,(grid_spec p).2.1,h.norm,sqrt_one,one_mul] at k
  exact dc.trans ((dist_triangle_right ..).trans ((add_le_add
    (k.trans (grid_spec p).2.2) h.clip_dist).trans_eq (add_halves _)))
set_option maxRecDepth 8192 in
lemma Regular.cost_mesh (h:Regular p x) :
    ∀ᶠ w in 𝓝 (0:ℝ),0≤w →
      Bnd (dil w x) (dil w (mesh p x)) (δ p) (δ p*w^2) ∧
      Bnd (dil w (mesh p x)) (dil w x) (δ p) (δ p*w^2):=by
  have l:len x=len (mesh p x):=h.center.trans (mesh_len p h.norm x).symm
  have cap:=mesh_cap p h.norm x
  have f:=h.lower.trans (Bnd.of_le h.norm one_pos cap.2)
  have g:0 ≤ shift (mesh p x) (p.P^2):=by
    refine le_trans ?_ (shift_le_shift cap.1 (le_refl (p.P^2)))
    rw [anchor,shift_shift,neg_add_cancel,shift_zero]
  have g':=(Bnd.of_le h.norm one_pos g).trans h.upper
  filter_upwards [f.eventually g' h.norm l (δ_pos p) h.dist_mesh,
    g'.eventually f h.norm l.symm (δ_pos p) ((dist_comm ..).trans_le h.dist_mesh)]
    with w h₁ h₂ hw using ⟨h₁ hw,h₂ hw⟩
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {S T:Finset ℕ}
lemma varianceBits_nonneg (a:Vec):0≤varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
@[simp] lemma varianceBits_zero:varianceBits 0=0:=by simp [varianceBits]
lemma varianceBits_eq {a:Vec} (h:a.support ⊆ S) :
    varianceBits a=Real.log 2 * ∑ i∈S,(a i)^2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi=>by simp [Finsupp.notMem_support_iff.mp hi])
lemma varianceBits_smul (s:ℝ) (a:Vec) :
    varianceBits (s•a)=s^2*varianceBits a:=by
  rw [varianceBits_eq Finsupp.support_smul,varianceBits]
  simp only [Finsupp.smul_apply,smul_eq_mul,mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..
lemma varianceBits_rename (a:Vec) (e:ℕ ↪ ℕ) :
    varianceBits (a.embDomain e)=varianceBits a:=by
  simp [varianceBits]
lemma ones_apply (S:Finset ℕ) (i:ℕ) :
    ones S i=if i∈S then 1 else 0:=by
  simp [ones,Finsupp.single_apply]
@[simp] lemma support_ones (S:Finset ℕ):(ones S).support=S:=by
  ext;simp [ones_apply]
@[simp] lemma ones_empty:ones ∅ = 0:=by simp [ones]
@[simp] lemma ones_singleton (i:ℕ):ones {i}=Finsupp.single i 1:=by simp [ones]
lemma ones_union (h:Disjoint S T):ones (S ∪ T)=ones S+ones T :=
  Finset.sum_union h
lemma embDomain_ones (S:Finset ℕ) (e:ℕ ↪ ℕ) :
    (ones S).embDomain e=ones (S.map e):=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih =>
    unfold ones at ih ⊢
    rw [Finset.map_insert,Finset.sum_insert hi,Finsupp.embDomain_add,ih,
      Finsupp.embDomain_single,Finset.sum_insert (by simpa)]
lemma varianceBits_ones (S:Finset ℕ) :
    varianceBits (ones S)=S.card*Real.log 2:=by
  simp [varianceBits,ones_apply,mul_comm]
lemma Reg.variance {α:Type*} (q:Reg α) :
    varianceBits (ones q.bits)=Real.log (Nat.card α):=by
  rw [varianceBits_ones,
    q.card_eq,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
namespace Meter
variable {X:Type*} [Flags X] (m:Meter X)
variable {a b:Vec}
@[simp] lemma len_dial (a:Vec):len (m.dial a)=0:=by
  rw [← sub_zero (len _), ← len_zero (X:=X), ← displ_mean,m.dial_law,
    integral_smul_measure,integral_id_gaussianReal,smul_zero,len_zero]
lemma size_dial_sq (a:Vec) :
    size (m.dial a)^2=rate X*varianceBits a:=by
  simpa only [sub_zero,m.dial_zero,size] using m.dial_dist_sq a 0
lemma pair_dial (ha:a.support ⊆ S) (hb:b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X*Real.log 2 * ∑ i∈S,a i*b i:=by
  rw [pair,m.size_dial_sq,m.size_dial_sq,m.dial_dist_sq,
    varianceBits_eq ha,varianceBits_eq hb,
    varianceBits_eq (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply,sub_sq,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring
lemma pair_dial_add (a b c:Vec) :
    pair (m.dial (a+b)) (m.dial c) =
      pair (m.dial a) (m.dial c)+pair (m.dial b) (m.dial c):=by
  let S:=a.support ∪ b.support ∪ c.support
  have hc:c.support ⊆ S:=Finset.subset_union_right
  rw [m.pair_dial (Finsupp.support_add.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul,Finset.sum_add_distrib,mul_add]
lemma pair_dial_smul (s:ℝ) (a b:Vec) :
    pair (m.dial (s•a)) (m.dial b)=s*pair (m.dial a) (m.dial b):=by
  rw [m.pair_dial (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply,smul_eq_mul,mul_assoc s, ← Finset.mul_sum]
  ring
lemma dial_add (a b:Vec):m.dial (a+b)=cadd (m.dial a) (m.dial b):=by
  have left:pair (m.dial a) (m.dial (a+b)) =
      size (m.dial a)^2+pair (m.dial a) (m.dial b):=by
    rw [pair_comm,m.pair_dial_add,pair_self,pair_comm]
  have right:pair (m.dial b) (m.dial (a+b)) =
      pair (m.dial a) (m.dial b)+size (m.dial b)^2:=by
    rw [pair_comm,m.pair_dial_add,pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a+b)),m.pair_dial_add,left,right]
  exact le_of_eq (by ring)
lemma dial_smul {s:ℝ} (hs:0 ≤ s) (a:Vec):m.dial (s•a)=dil s (m.dial a):=by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq,pair_dil_right hs,m.pair_dial_smul,pair_self,size_dil hs,
    mul_pow,m.size_dial_sq,m.size_dial_sq,varianceBits_smul]
  ring
lemma pair_dial_of_disjoint (h:Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b)=0:=by
  rw [m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero,mul_zero]
  intro i _
  by_cases hi:i∈a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _
lemma flat_dial:ConeFlat (Set.range m.dial) where
  zero_mem:=⟨0,m.dial_zero⟩
  dil_mem:=by
    rintro _ ⟨a,rfl⟩ t
    rcases le_total t 0 with h | h
    · rw [dil_nonpos h];exact ⟨0,m.dial_zero⟩
    · exact ⟨_,m.dial_smul h a⟩
  cadd_mem:=by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨_,m.dial_add a b⟩
  linear:=by
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩;rw [← m.dial_add,m.pair_dial_add]
@[simp] lemma len_eval (z:Chamber):len (m.eval z)=0:=by simp [eval]
lemma size_eval_sq (z:Chamber):size (m.eval z)^2=rate X*varianceBits z.vec:=by
  rw [eval,size_gateAct,m.size_dial_sq]
lemma law_eval (z:Chamber):displ 0 (m.eval z) =
    ENNReal.ofReal (rate X)•gaussianReal 0 (varianceBits z.vec).toNNReal:=by
  rw [eval,marginal_gateAct,m.dial_law]
@[simp] lemma eval_one (a:Vec):m.eval ⟨1,a⟩=m.dial a :=
  gateAct_one ..
@[simp] lemma eval_zero (g:Gate):m.eval ⟨g,0⟩=0:=by
  change m.act g (m.dial 0)=_
  rw [m.dial_zero,act,gateAct_zero]
lemma act_eval (g:Gate) (z:Chamber) :
    m.act g (m.eval z)=m.eval ⟨g*z.gate,z.vec⟩ :=
  (gateAct_mul ..).symm
lemma dil_eval {s:ℝ} (hs:0 ≤ s) (z:Chamber) :
    dil s (m.eval z)=m.eval ⟨z.gate,s•z.vec⟩:=by
  simp only [eval,m.dial_smul hs,act,gateAct_dil]
end Meter
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory
lemma frequently_nhdsLE_of_ae {P:ℝ→Prop} (h:∀ᵐ t,P t) (a) :
    ∃ᶠ t in 𝓝[≤] a,P t:=by
  intro hn
  obtain ⟨l,hl,hs⟩:=mem_nhdsLE_iff_exists_Icc_subset.mp hn
  simpa only [Real.volume_Icc,ENNReal.ofReal_eq_zero,sub_nonpos,
    not_le.mpr hl] using measure_mono_null hs h
variable {X:Type*} [Flags X]
namespace Layered
variable {f g:X→ℝ}
lemma eq (hf:Layered f) (hg:Layered g)
    (ht:f (ind ⊤)=g (ind ⊤)) (x:X)
    (h:∀ t,f (ind (cut x t))=g (ind (cut x t))):f x=g x :=
  le_antisymm (hf.le hg ht x (fun t=>(h t).le)) (hg.le hf ht.symm x (fun t=>(h t).ge))
lemma tight (hf:Layered f) (hg:Layered g) (cf:Continuous f) (cg:Continuous g)
    (ht:f (ind ⊤)=g (ind ⊤)) (x:X)
    (h:∀ t,f (ind (cut x t))≤g (ind (cut x t)))
    (k:g x≤f x) (a) :
    f (ind (cut x a))=g (ind (cut x a)):=by
  let u (t:ℝ):=ind (cut x t)
  have e:(fun t=>g (u t) - f (u t)) =
      layer (fun U=>g (ind U) - f (ind U)) x:=by
    ext t;simp only [u,layer,ht,sub_self,ite_self,sub_zero]
  have p:=hg.sub hf x
  simp only [← e,le_antisymm (hf.le hg ht x h) k,sub_self] at p
  have q:=(integral_eq_zero_iff_of_nonneg (fun t=>sub_nonneg.mpr (h t)) p.1).mp p.2
  have c:Tendsto u (𝓝[≤] a) (𝓝 (u a)):=continuous_ind.tendsto' _ _ rfl |>.comp (cut_left x a)
  exact tendsto_nhds_unique_of_frequently_eq ((cf.tendsto _).comp c) ((cg.tendsto _).comp c)
    (frequently_nhdsLE_of_ae (q.mono fun _ eq=>(sub_eq_zero.mp eq).symm) a)
lemma mul_const (hf:Layered f) (c:ℝ):Layered (fun x=>f x*c):=by
  simpa only [mul_comm _ c] using hf.const_mul c
end Layered
lemma pair_eq_prod (hr:rate X=1) (x y:X)
    (h:∀ t,pair (ind (cut x t)) y=len (cut x t)*len y) :
    pair x y=len x*len y :=
  (Layered.pair_left y).eq (Layered.len.mul_const (len y))
    (by simp [ind_top,pair_comm _ y,pair_anchor,len_anchor,hr]) x (by simpa only [len_ind])
lemma pair_eq_prod₂ (hr:rate X=1) (x y:X)
    (h:∀ s t,len (cut x s⊓cut y t)=len (cut x s)*len (cut y t)) :
    pair x y=len x*len y:=by
  refine pair_eq_prod hr x y (fun s => ?_)
  rw [pair_comm,mul_comm, ← len_ind]
  exact pair_eq_prod hr _ _ fun t=>by rw [pair_ind,len_ind,inf_comm,h,mul_comm]
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cross
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure Mesh (d:ℝ) where
  pos:0<d
  grid:Levels
  hi:grid.hi=0
  jump (i):grid.jump i=d
namespace Mesh
variable {d:ℝ} (m:Mesh d)
def T:ℝ := -m.grid.lo
def time (i:Fin (m.grid.n+1)):ℝ := -m.grid i
lemma score (i):m.grid i = -m.time i:=by rw [time,neg_neg]
lemma lo:m.grid.lo = -m.T:=by rw [T,neg_neg]
@[simp] theorem time_zero:m.time 0=m.T:=rfl
@[simp] theorem time_last:m.time (.last _)=0:=by simp [time,m.hi]
lemma step (i:Fin m.grid.n):m.time i.castSucc=m.time i.succ+d:=by
  have h:=m.jump i
  rw [Levels.jump,m.score,m.score] at h
  linarith only [h]
lemma anti:Antitone m.time :=
  fun _ _ h=>neg_le_neg (m.grid.strictMono.monotone h)
lemma exists_long (hd:0<d) (w:ℝ):∃ m:Mesh d,w ≤ m.T:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (w/d)
  refine ⟨⟨hd,Levels.uniform n (-(n*d)) d hd,by simp,fun _=>Levels.uniform_jump ..⟩, ?_⟩
  simpa [T] using ((div_lt_iff₀ hd).mp hn).le
variable {X Y:Type*} [Flags X] [Flags Y]
structure Data (x:X) (f:Fin m.grid.n→Obj X):Prop where
  supports:m.grid.Supports x
  cut_eq (i:Fin m.grid.n):cut x (m.grid i.succ)=f i
lemma data_flag {f:Fin m.grid.n→Obj X} (hf:Antitone f) :
    m.Data (m.grid.flag f) f :=
  ⟨m.grid.supports_flag _,m.grid.cut_flag hf⟩
namespace Data
variable {m} {x y:X} {f g:Fin m.grid.n→Obj X}
lemma via {c:ℝ} {p:Obj X→Obj Y} (hx:m.Data x f) (hp:Push c p) :
    m.Data (push p x:Y) (fun i=>p (f i)) where
  supports:=hx.supports.push hp
  cut_eq i:=by rw [hp.cut_push,hx.cut_eq]
lemma d1_eq (hx:m.Data x f) (hy:m.Data y g) :
    d1 x y=d * ∑ i,dist (f i) (g i):=by
  simp only [hx.supports.d1_eq hy.supports,jump,hx.cut_eq,hy.cut_eq,Finset.mul_sum]
lemma spread_eq (hx:m.Data x f) {h:Obj X→ℝ} (hb:h ⊥ = 0) (ht:h ⊤ = 0) :
    spread h x=d * ∑ i,h (f i):=by
  simp only [hx.supports.spread_eq hb,ht,mul_zero,zero_add,jump,hx.cut_eq,Finset.mul_sum]
lemma pair_eq (hx:m.Data x f) (Z:Obj X) :
    pair x (ind Z) = -m.T*len Z+d * ∑ i,len (f i⊓Z):=by
  simp only [hx.supports.pair_ind_eq,lo,jump,hx.cut_eq,Finset.mul_sum]
lemma len_eq (hx:m.Data x f) :
    len x = -m.T*rate X+d * ∑ i,len (f i):=by
  simp only [hx.supports.len_eq,lo,jump,hx.cut_eq,Finset.mul_sum]
lemma dist_le (hx:m.Data x f) (hy:InCap (-m.T) 0 y) {μ:ℝ} (hμ:0≤μ)
    (hl:∀ i,cut y (μ - m.time i.succ)≤f i)
    (hr:∀ i,f i≤cut y (-m.time i.castSucc)) :
    dist x y ≤ √(rate X)*(μ+d):=by
  have h:0≤μ+d:=add_nonneg hμ m.pos.le
  rw [← Conjectures.Bsd.SeedC03.HeckeWeil.AR.dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left)
    (z:=shift (x⊓y) (μ+d)) ?_).trans_eq ?_
  · rw [shift_inf,sup_le_iff,le_inf_iff,le_inf_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact le_shift _ h
    · refine le_iff_cut.mpr fun s => ?_
      rw [cut_shift]
      cases s using m.grid.cases with
      | lo l =>
        rw [anchor_le_iff.mp (le_trans (anchor_mono _) hy.1)]
        · exact le_top
        · rw [m.lo] at l
          linarith
      | hi l=>rw [hx.supports.hi l];exact bot_le
      | gap i l r =>
        rw [hx.supports.gap i l r,hx.cut_eq]
        refine (hr i).trans (antitone_cut y ?_)
        rw [m.score] at r
        linarith [m.step i]
    · refine le_iff_cut.mpr fun s => ?_
      rw [cut_shift]
      generalize e:s - (μ+d)=t
      cases t using m.grid.cases with
      | lo l=>rw [hx.supports.lo l];exact le_top
      | hi l =>
        rw [m.hi] at l
        rw [le_anchor_iff.mp hy.2 _ (by linarith)]
        exact bot_le
      | gap i l r =>
        rw [hx.supports.gap i l r,hx.cut_eq]
        refine le_trans (antitone_cut y ?_) (hl i)
        rw [m.score] at l
        linarith [m.step i]
    · exact le_shift _ h
  · rw [dist_comm,dist_to_shift,abs_of_nonneg h]
end Data
def mask (μ:ℝ) (y:X) (M:Obj X) (i:Fin (m.grid.n+1)):Obj X :=
  M⊔cut y (μ - m.time i)
lemma mask_anti (μ:ℝ) (y:X) (M:Obj X):Antitone (m.mask μ y M) :=
  fun _ _ h=>sup_le_sup le_rfl (antitone_cut _ (sub_le_sub le_rfl (m.anti h)))
variable {μ:ℝ} {y:X}
lemma mask_zero (hy:InCap (μ - m.T) 0 y) (M:Obj X) :
    m.mask μ y M 0 = ⊤ := by
  rw [mask,time_zero,anchor_le_iff.mp hy.1,sup_top_eq]
lemma mask_last (hμ:0<μ) (hy:InCap (μ - m.T) 0 y) (M:Obj X) :
    m.mask μ y M (.last _)=M:=by
  rw [mask,time_last,sub_zero,le_anchor_iff.mp hy.2 _ hμ,sup_bot_eq]
lemma mask_moment (hμ:0<μ) (hy:InCap (μ - m.T) 0 y) (M:Obj X) :
    ∑ i:Fin m.grid.n,(m.time i.castSucc - μ) *
      (len (m.mask μ y M i.castSucc) - len (m.mask μ y M i.succ)) ≤
      pair y (ind M) - len y+d*rate X:=by
  let f:Fin m.grid.n→Obj X:=fun i=>cut y (μ - m.time i.succ)
  let r:=m.grid.round (shift y (-μ))
  have dat:m.Data r f:=by
    refine ⟨m.grid.supports_round _,fun i => ?_⟩
    dsimp only [r,f]
    rw [m.grid.cut_round,cut_shift,m.score]
    congr 1;ring
  let g (i:Fin (m.grid.n+1)) :=
    (m.time i - μ)*(len (m.mask μ y M i) - len M)
  have step (i:Fin m.grid.n) :
      (m.time i.castSucc - μ) *
        (len (m.mask μ y M i.castSucc) - len (m.mask μ y M i.succ)) =
      (g i.castSucc - g i.succ) - d*(len (f i) - len (f i⊓M)):=by
    rw [show len (f i) - len (f i⊓M)=len (m.mask μ y M i.succ) - len M by
      rw [← gap,gap_eq_sup,sup_comm];rfl]
    dsimp only [g]
    rw [m.step i]
    ring
  simp_rw [step]
  rw [Finset.sum_sub_distrib,sum_steps, ← Finset.mul_sum,Finset.sum_sub_distrib]
  dsimp only [g]
  rw [m.mask_zero hy,m.mask_last hμ hy,time_zero,len_top,total_obj]
  have h₁:r ≤ shift y (-μ):=by
    apply m.grid.round_le
    rw [anchor_le_iff,cut_shift,m.lo,show -m.T - -μ=μ - m.T by ring]
    exact anchor_le_iff.mp hy.1
  have h₂:shift y (-μ) ≤ shift r d:=by
    have up:shift y (-μ)≤anchor m.grid.hi:=by
      rw [m.hi,shift_le_iff,shift_anchor,zero_add,neg_neg]
      exact hy.2.trans (anchor_mono hμ.le)
    exact (m.grid.le_shift_round up).trans
      (shift_le_shift le_rfl (m.grid.mesh_le m.pos.le fun i=>(m.jump i).le))
  have hp:=pair_mono_left h₁ (ind_nonneg M)
  have hl:=len_mono h₂
  rw [pair_shift_left,len_ind,dat.pair_eq] at hp
  rw [len_shift,len_shift,dat.len_eq] at hl
  linarith only [hp,hl]
end Mesh
end OAI.NumberTheory.RFS.Cross
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Stage
open Classical
variable {X Y:V.Flag} {s:Stage X Y}
variable {A B:V.Flag} {f g:Fn} {a b:V.Sub} {p q:Pred}
lemma Eval.y (s:Stage X Y):s.Eval Y (fun _ y=>y) :=
  ⟨s.y,fun _=>rfl⟩
lemma Eval.x (s:Stage X Y):s.Eval X (fun x _=>x) :=
  ⟨s.x,fun _=>rfl⟩
lemma Eval.zero (s:Stage X Y):s.Eval 0 (fun _ _=>0) :=
  ⟨s.F.zero,fun _=>rfl⟩
lemma Eval.const (s:Stage X Y) (t m):s.Eval (V.const t m) (fun _ _=>t) :=
  ⟨s.F.const t m,fun _=>rfl⟩
lemma Eval.add (h:s.Eval A f) (k:s.Eval B g) :
    s.Eval (A+B) (fun x y=>f x y+g x y):=by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,d⟩:=k
  refine ⟨u.add v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
lemma Eval.sup (h:s.Eval A f) (k:s.Eval B g) :
    s.Eval (A⊔B) (fun x y=>max (f x y) (g x y)):=by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,d⟩:=k
  refine ⟨u.sup v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
lemma Eval.inf (h:s.Eval A f) (k:s.Eval B g) :
    s.Eval (A⊓B) (fun x y=>min (f x y) (g x y)):=by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,d⟩:=k
  refine ⟨u.inf v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
lemma Eval.scale (h:s.Eval A f) (t m) :
    s.Eval (A.scale t m) (fun x y=>max t 0*f x y):=by
  obtain ⟨u,e⟩:=h
  refine ⟨u.scale t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
lemma Eval.shift (h:s.Eval A f) (t m) :
    s.Eval (A.shift t m) (fun x y=>f x y+t):=by
  obtain ⟨u,e⟩:=h
  refine ⟨u.shift t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
lemma Eval.clip (h:s.Eval A f) (t m) :
    s.Eval (A.clip t m) (fun x y=>min (max (f x y) (-t)) t):=by
  obtain ⟨u,e⟩:=h
  refine ⟨u.clip t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
lemma Eval.clamp (h:s.Eval A f) (l hi m n) :
    s.Eval (A.clamp l hi m n) (fun x y=>min (max (f x y) l) hi):=by
  obtain ⟨u,e⟩:=h
  refine ⟨u.clamp l hi m n,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
lemma Eval.rescore (h:s.Eval A f) (r m b l) :
    s.Eval (A.rescore r m b l) (fun x y=>r (f x y)):=by
  obtain ⟨u,e⟩:=h
  refine ⟨u.rescore r m b l,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
lemma Eval.combine (h:s.Eval A f) (k:s.Eval B g) (r ok) :
    s.Eval (A.combine B r ok) (fun x y=>r (f x y) (g x y)):=by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,d⟩:=k
  refine ⟨u.combine v r ok,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
lemma Eval.cut (h:s.Eval A f) (t):s.Mark (A.cut t) (fun x y=>t≤f x y):=by
  obtain ⟨u,e⟩:=h
  exact (u.marks t).congr (fun i=>by rw [e];rfl)
lemma Eval.pair (h:s.Eval A f) (k:s.Eval B g) :
    s.Val (A.pair B) (fun x y=>f x y*g x y):=by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,d⟩:=k
  refine ⟨fun i=>u.res i*v.res i,legal_bin Scale.legal_mul u.legal_res v.legal_res,u.pair v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e, ← d]
  exact ⟨(u.mod i).mul (v.mod i),(Scale.res_mul (u.mod i) (v.mod i)).symm⟩
lemma Eval.tr (h:s.Eval A f):s.Val A.tr f:=by
  obtain ⟨u,e⟩:=h
  refine ⟨u.res,u.legal_res,u.tr,fun i => ?_⟩
  rw [← e]
  exact ⟨u.mod i,rfl⟩
lemma Mark.inf (h:s.Mark a p) (k:s.Mark b q) :
    s.Mark (a⊓b) (fun x y=>p x y∧q x y) :=
  Frame.Marks.inf h k
lemma Mark.sup (h:s.Mark a p) (k:s.Mark b q) :
    s.Mark (a⊔b) (fun x y=>p x y∨q x y) :=
  Frame.Marks.sup h k
lemma Mark.top:s.Mark ⊤ (fun _ _=>True):=s.F.marks_top
lemma Mark.bot:s.Mark ⊥ (fun _ _=>False):=s.F.marks_bot
lemma Mark.dim (h:s.Mark a p) :
    s.Val a.dim (fun x y=>if p x y then 1 else 0):=by
  have l:=Frame.Marks.legal h
  refine ⟨fun i=>if s.run p i then 1 else 0,legal_fun fun P _ hi=>plot_ite (l.map hi) (legal_auto 1 P) (legal_auto 0 P),?_,?_⟩
  · rw [Frame.Marks.dim h]
    congr 1;funext i;split <;> simp [*]
  · intro i
    dsimp only [run]
    by_cases hp:p (s.x.val i) (s.y.val i) <;> simp [hp,G.mod_one,G.mod_zero]
lemma Val.congr {u:G.R} (h:s.Val u f) (g:Fn) (e:∀ x y,f x y=g x y) :
    s.Val u g:=funext (fun x=>funext (e x)) ▸ h
lemma Mark.leak (h:s.Mark a p) (k:s.Mark b q) :
    s.Val (a.leak b) (fun x y=>if p x y ∧ ¬q x y then 1 else 0) :=
  (h.dim.sub (h.inf k).dim).congr _ fun x y=>by
    by_cases hp:p x y <;> by_cases hq:q x y <;> simp [hp,hq]
lemma dim:s.Val V.dim (fun _ _=>1):=by
  rw [← Sub.dim_top]
  exact Mark.top.dim.congr _ (by simp)
def Two (s:Stage X Y) (a:Prop) (p:Pred):=a↔s.AE p
lemma Eval.within_iff (h:s.Eval A f) (u v) :
    s.Two (A.Within u v) (fun x y=>u≤f x y∧f x y≤v):=by
  unfold Two
  obtain ⟨z,e⟩:=h
  simp only [z.within_iff,e];rfl
lemma Eval.box_iff (h:s.Eval A f) (v) :
    s.Two (A.box v) (fun x y => |f x y| ≤ v):=by
  unfold Two
  obtain ⟨z,e⟩:=h
  simp only [z.box_iff,e];rfl
lemma Eval.le_iff (h:s.Eval A f) (k:s.Eval B g) :
    s.Two (A≤B) (fun x y=>f x y≤g x y):=by
  unfold Two
  obtain ⟨z,e⟩:=h
  obtain ⟨w,d⟩:=k
  simp only [z.le_iff w,e,d];rfl
lemma Eval.eq_iff (h:s.Eval A f) (k:s.Eval B g) :
    s.Two (A=B) (fun x y=>f x y=g x y):=by
  obtain ⟨z,e⟩:=h
  obtain ⟨w,d⟩:=k
  simp only [Two,z.eq_iff w,e,d];rfl
lemma Mark.le_iff (h:s.Mark a p) (k:s.Mark b q) :
    s.Two (a≤b) (fun x y=>p x y→q x y) :=
  Frame.Marks.le_iff h k
lemma Mark.eq_iff (h:s.Mark a p) (k:s.Mark b q) :
    s.Two (a=b) (fun x y=>p x y↔q x y):=by
  simp only [Two,le_antisymm_iff,Frame.Marks.le_iff h k,Frame.Marks.le_iff k h,AE,
    run,iff_def,forall_and]
lemma Two.goal {u:Prop} (h:s.Two u p):s.Goal u p:=h.mpr
lemma Two.hyp {u:Prop} (h:s.Two u p):s.Hyp u p:=h.mp
end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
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
open Analytic Filter NumberField
def Cut (P:Setup F S) (ι:K →+* F) (D:ℝ) :=
  ∀ t:Wing,t.Narrow →
    ∀ g:ℝ,1≤g → ∀ w:ℝ,4*HR.rad K/exp w≤exp (-g) →
    ∃ x:Batch P K,t.Fly ι w x ∧
      t.deficit w x≤4*exp (-g) ∧
      t.cost x≤t.p*(rdLog K/2)+D*(t.p*log (3/t.p)+g^6/t.L)
namespace Studio
variable [Spectrum.WAPI] [IsGalois ℚ K] [IsTotallyComplex K]
  [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι:K →+* F} {C:ℝ} (s:Studio P ι C)
def stretch (C:ℝ) (c:1≤C) :=
  (LP.solution.sharp (10000*C) (by linarith)).choose
def cutRate (C:ℝ) (c:1≤C):=stretch C c+11
omit [Spectrum.WAPI] in
lemma cutRate_pos (C:ℝ) (c:1≤C):1≤cutRate C c :=
  (LP.solution.sharp (10000*C) (by linarith)).choose_spec.1.trans
    (le_add_of_nonneg_right (by norm_num))
include s
private lemma sharp (k:Kite) (g:ℝ) (h:1≤g) :
    LP.Reach (k.region P ι)
      (k.starting K+stretch C s.abs*(k.base.p*log (3/k.base.p)+g^6/k.base.L))
      (exp (-g)):=by
  have c:=s.abs
  have cal:=s.calibrate.1
  obtain ⟨D,d,q⟩:=s.gates
  exact (LP.solution.sharp (10000*C) (by linarith)).choose_spec.2 _ _
    (by exact ((mL k.base).1.trans (Lm k.base))) (by exact (Protocols.price k.base).1) k.price _ _ _ k.starting_nonneg (k.lag_pos d)
    (k.seed q.seed d)
    (k.hard q c d le_rfl _ (fun _ _ => .inl ⟨cal,rfl⟩)) (k.soft q c d le_rfl cal) g h
lemma cut:Cut P ι (cutRate C s.abs):=by
  intro t n g h w big
  have small:exp (-g)≤1:=by exact Real.exp_le_one_iff.mpr (by linarith)
  have wide:4*HR.rad K≤exp w:=by exact (div_le_one (Real.exp_pos _)).mp (big.trans small)
  have pos:0<8*rdLog K+16*(w+1):=by linarith [rdLog_nonneg K,Real.one_le_exp_iff.mp (show 1≤exp w by linarith [HR.one_le_rad K])]
  obtain ⟨r,p,lo,err,spread⟩:∃ r:ℝ,0<r∧r≤t.p/10000 ∧
      4*r≤exp (-g)∧r*(8*rdLog K+16*(w+1))≤t.p:=by
    refine ⟨min (t.p/10000) (min (exp (-g)/4) (t.p/_)), ?_,min_le_left ..,?_,
      (le_div_iff₀ pos).mp (min_le_of_right_le (min_le_right ..))⟩
    · exact lt_min (by exact div_pos (Protocols.price t).1 (by norm_num)) (lt_min (by positivity) (div_pos (by exact (Protocols.price t).1) pos))
    · rw [mul_comm]
      exact (le_div_iff₀ (by norm_num:(0:ℝ)<4)).mp (min_le_of_right_le (min_le_left ..))
  let k:Kite:=⟨t,n.left,n.short,r,p,lo⟩
  obtain ⟨u,hu,x,f,c,e⟩:=Kite.sink (s.sharp k g h) big small
  obtain ⟨narrow,xval,d⟩:=k.fold hu f wide
  refine ⟨x,narrow,d.trans ?_,xval.trans ?_⟩
  · change _+4*r≤_
    linarith
  · apply (add_le_add c le_rfl).trans
    have bound:k.base.p≤k.base.p*log (3/k.base.p):=by exact le_mul_of_one_le_right (Protocols.price k.base).1.le ((Real.le_log_iff_exp_le (div_pos (by norm_num) (Protocols.price k.base).1)).mpr (Real.exp_one_lt_three.le.trans ((le_div_iff₀ (Protocols.price k.base).1).mpr (by linarith [k.price]))))
    have tail:0≤g^6/k.base.L:=by positivity
    unfold Kite.starting cutRate
    dsimp only [k] at bound tail ⊢
    linarith
end Studio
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
def load (K:Type) [Field K] [NumberField K] (D ℓ:ℝ) (m:ℕ) (w g:ℝ) :=
  w+m*(discFactor m*(rdLog K/2)+D*log (2/ℓ))+D*g^6/ℓ
lemma load_slack {D C ℓ w g:ℝ} {m:ℕ} (c:D≤C) (l:0<ℓ) (r:ℓ≤1) (h:1≤g) :
    load K D ℓ m w g+(C-D)≤load K C ℓ m w g:=by
  let z:=m*log (2/ℓ)+g^6/ℓ
  have i:1≤z:=by
    have a:0≤log (2/ℓ):=by exact Real.log_nonneg ((one_le_div l).mpr (by linarith))
    have b:1≤g^6/ℓ:=by exact (one_le_div l).mpr (r.trans (one_le_pow₀ h))
    exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) a) b
  have n:C-D≤(C-D)*z:=by nlinarith
  unfold load
  grind
lemma disc (m):1≤discFactor m∧discFactor m≤4:=by
  unfold discFactor;split <;> norm_num
lemma dyad (m:ℕ) (h:0 < m) :
    ∃ L:ℕ,(∃ k:ℕ,L=2^k)∧m≤L∧L≤2*m ∧
      (L:ℝ)^2≤(m:ℝ)^2*discFactor m:=by
  by_cases p:∃ k:ℕ,m=2^k
  · exact ⟨m,p,le_rfl,by omega,by simp [discFactor,p]⟩
  obtain ⟨n,lo,hi⟩:=exists_nat_pow_near (show 1 ≤ m from h) (by decide:1<2)
  have l:2^(n+1)≤2*m:=by rw [pow_succ'];exact Nat.mul_le_mul_left _ lo
  refine ⟨_,⟨_,rfl⟩,hi.le,l,?_⟩
  rw [discFactor,ite_eq_right p]
  (rify at *; nlinarith [l])
def paint (D:ℝ):=100000000*D
namespace Wing
variable (t:Wing) (x:Batch P K)
lemma height_cost :
    x.h=t.m*t.high.mu*(t.L*t.e x+(t.L/t.q)*t.cost x):=by
  rw [cost,h,show t.m*t.high.mu=t.q/t.a by rw [←payment];exact (mul_div_cancel_left₀ _ t.scale.freq.ne').symm]
  have a:0<t.a:=by exact t.scale.freq
  have q:0<t.q:=by exact (Protocols.rate t).1
  have l:0<(t.L:ℝ):=by exact (zero_lt_one.trans_le ((mL t).1.trans (Lm t)))
  field_simp;ring
lemma pricing :
    (t.L/t.q)*t.p=t.L^2/(t.m:ℝ):=by
  rw [q_eq]
  (have hp:=(price t).1;have hm:=zero_lt_one.trans_le (mL t).1;have hl:=hm.trans_le (Lm t);field_simp)
lemma pay {D g w ℓ:ℝ} (d:1≤D) (h:1≤g)
    (l:0<ℓ) (r:ℓ≤1) (b:ℓ≤16*t.high.ell)
    (dy:t.L^2≤(t.m:ℝ)^2*discFactor t.m)
    (e:t.e x≤(w+12*g+1)/t.L)
    (c:t.cost x≤t.p*(rdLog K/2)+D*(t.p*log (3/t.p)+(8*g)^6/t.L)) :
    x.h≤t.m*t.high.mu*load K (paint D) ℓ t.m w g:=by
  rw [high_ell] at b
  have ep:ℓ≤32*t.p:=by linarith [(price t).2.2.2]
  have eq:ℓ≤64*t.q:=by rw [q_eq];(have hm:=zero_lt_one.trans_le (mL t).1;have hl:=hm.trans_le (Lm t);have hp:=(price t).1;have hr:(1:ℝ)/2≤(t.m:ℝ)/t.L:=(by apply (le_div_iff₀ hl).mpr;linarith [(mL t).2.2]);linarith [mul_le_mul_of_nonneg_right hr hp.le])
  have lp:log (3/t.p)≤10*log (2/ℓ):=by (have hp:=(price t).1;have u:(2:ℝ)≤2/ℓ:=(le_div_iff₀ l).mpr (by linarith);have j:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) u 9;have a:3/t.p≤(2/ℓ)^10:=(by rw [pow_succ];refine le_trans (b:=(48:ℝ)*(2/ℓ)) ?_ (mul_le_mul_of_nonneg_right ((by norm_num:(48:ℝ)≤2^9).trans j) (by positivity));field_simp;linarith);have b:=Real.log_le_log (show 0<3/t.p by positivity) a;rw [Real.log_pow] at b;norm_num at b;exact b)
  have val:(t.L/t.q)*t.p≤t.m*discFactor t.m:=by rw [pricing];(have hm:=zero_lt_one.trans_le (mL t).1;apply (div_le_iff₀ hm).mpr;linarith)
  rw [t.height_cost]
  apply mul_le_mul_of_nonneg_left _ (by exact mul_nonneg (Nat.cast_nonneg _) t.high.mu_pos.le)
  apply (add_le_add ((le_div_iff₀' (by exact (zero_lt_one.trans_le ((mL t).1.trans (Lm t))))).mp e)
    (mul_le_mul_of_nonneg_left c (by exact div_nonneg (Nat.cast_nonneg _) (Protocols.rate t).1.le))).trans
  rw [load,mul_add D,mul_add (t.L/t.q),mul_add (t.L/t.q),mul_add (t.m:ℝ)]
  have rd:(t.L/t.q)*(t.p*(rdLog K/2)) ≤
      t.m*(discFactor t.m*(rdLog K/2)):=by
    rw [←mul_assoc,←mul_assoc (t.m:ℝ)]
    exact mul_le_mul_of_nonneg_right val (by exact div_nonneg (rdLog_nonneg K) (by norm_num))
  have lg:(t.L/t.q)*(D*(t.p*log (3/t.p))) ≤
      t.m*(paint D*log (2/ℓ)):=by
    unfold paint
    (have hm:=zero_lt_one.trans_le (mL t).1;have hl:=hm.trans_le (Lm t);have hq:=(rate t).1;have hp:=(price t).1;have hd:=zero_lt_one.trans_le d;have g₀:0≤log (2/ℓ):=Real.log_nonneg ((one_le_div l).mpr (by linarith));have h1:=mul_le_mul_of_nonneg_left lp (show 0≤(t.L:ℝ)/t.q*(D*t.p) by positivity);have h2:=mul_le_mul_of_nonneg_right (val.trans (mul_le_mul_of_nonneg_left (disc t.m).2 hm.le)) (show 0≤D*log (2/ℓ) by positivity);have h3:0≤(t.m:ℝ)*(D*log (2/ℓ)):=(by positivity);linarith)
  have tail:(t.L/t.q)*(D*((8*g)^6/t.L))+(12*g+1)≤paint D*g^6/ℓ:=by
    have m:(t.L/t.q)*(D*((8*g)^6/t.L))≤paint D*g^6/ℓ/2:=by
      unfold paint;(have hm:=zero_lt_one.trans_le (mL t).1;have hl:=hm.trans_le (Lm t);have hq:=(rate t).1;have hd:=zero_lt_one.trans_le d;field_simp;nlinarith [mul_le_mul_of_nonneg_right eq (show 0≤D*g^6 by positivity),show 0≤t.q*(D*g^6) by positivity])
    have n:13*g≤paint D*g^6/ℓ/2:=by unfold paint;(have hg:=zero_lt_one.trans_le h;have hd:=zero_lt_one.trans_le d;field_simp;linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=5) h) d])
    linarith
  linarith
end Wing
structure Mask (ι:K →+* F) (D:ℝ) (b:Band) (ℓ:ℝ) (m:ℕ) (w g:ℝ)
    (x:Batch P K):Prop where
  sealed:Sealed ι b m (w+12*g) x
  entropy :
    ((Module.finrank ℚ K:ℕ):ℝ)*(w+12*g - rdLog K/2 - m*exp (-g)/10) - m*b.ell≤x.e
  height:x.h ≤ m*b.mu*load K D ℓ m w g
lemma Cut.mask [Laws P] {ι:K →+* F} {D:ℝ}
    (cut:Cut P ι D) (d:1≤D)
    (b:Band) (short:b.b≤(3/2)*b.a)
    (ℓ:ℝ) (l:0<ℓ) (r:ℓ≤1) (be:ℓ≤16*b.ell)
    {m:ℕ} (pos:0 < m) {w g:ℝ} (wide:HR.rad K≤exp w) (h:1≤g) :
    ∃ x:Batch P K,Mask ι (paint D) b ℓ m w g x:=by
  obtain ⟨L,dy,lo,hi,bnd⟩:=dyad m pos
  obtain ⟨t,n,rfl,rfl,rfl⟩:=Wing.make b short pos dy lo hi
  obtain ⟨x,f,e,c⟩:=cut t n (8*g) (by linarith) (w+12*g)
    (by (apply (div_le_iff₀ (Real.exp_pos _)).mpr;rw [← Real.exp_add,show -(8*g)+(w+12*g)=4*g+w by ring,Real.exp_add];exact mul_le_mul (by linarith [Real.add_one_le_exp (4*g)]) wide (by linarith [HR.one_le_rad K]) (Real.exp_pos _).le))
  refine ⟨x,f,?_,t.pay x d h l r be bnd (entropy_bound f (by (rw [Real.exp_add,mul_comm (exp w)];exact mul_le_mul (by linarith [Real.add_one_le_exp (12*g)]) wide (by linarith [HR.one_le_rad K]) (Real.exp_pos _).le))) c⟩
  have z:t.L*(4*exp (-(8*g)))≤t.m*exp (-g)/10:=by (have j:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) (show 2≤exp g by linarith [Real.add_one_le_exp g]) 7;rw [← Real.exp_nat_mul] at j;norm_num at j;have z:=mul_le_mul_of_nonneg_right j (Real.exp_pos (-(8*g))).le;rw [← Real.exp_add,show 7*g+ -(8*g) = -g by ring] at z;have hv:=mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) t.m);have hu:=mul_le_mul_of_nonneg_right (mL t).2.2 (Real.exp_pos (-(8*g))).le;linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t.m) (Real.exp_pos (-(8*g))).le])
  (rify at *; nlinarith [z,t.recover_e e])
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
def Small (w:ℝ) (B:Finset (𝓞 K)) :=
  ∀ a∈B, ∀ σ:Arch K, ‖σ a‖ ≤ exp w
def Uses (B:Finset (𝓞 K)) (x:Batch P K) :=
  ∀ a i,x.signal a i∈B
omit [NumberField K] in
lemma Small.cubic {w:ℝ} {B:Finset (𝓞 K)} (s:Small w B)
    {x:Batch.On P K N} (u:∀ a i,x.signal a i∈B) :
    Cubic (w+2) x.signal:=by
  intro a i σ
  apply (abs_har_le ..).trans
  apply (mul_le_mul_of_nonneg_left (s _ (u a i) σ) (by norm_num:(0:ℝ)≤2)).trans
  (have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1+1) (Real.add_one_le_exp 1) 2;rw [← Real.exp_nat_mul] at h;norm_num at h;rw [Real.exp_add];linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos w).le])
namespace Mask
variable {D:ℝ} {ι:K →+* F} {b:Band} {ℓ:ℝ} {m:ℕ} {w g:ℝ}
  [Spectrum.WAPI] [IsGalois ℚ K]
lemma copy {x y:Batch P K} (s:Mask ι D b ℓ m w g x) (c:x.Copy y) :
    Mask ι D b ℓ m w g y :=
  ⟨s.sealed.copy c,by rw [c.e];exact s.entropy,c.h.trans s.height⟩
variable [Fintype N] [Nonempty N] [Laws P] {B:Finset (𝓞 K)}
lemma dye {x v:Batch.On P K N} (s:Mask ι D b ℓ m w g x.batch)
    (pos:0 < m) (wide:HR.rad K≤exp w) (hg:1≤g)
    (small:Small w B) (a:Uses B v.batch) :
    ∃ y:Batch.On P K N,
      Uses B y.batch∧y.batch.Tagged ι b m ∧
      v.desk.Carries v.signal y.desk y.signal ∧
      v.batch.e - m*b.ell - ((Module.finrank ℚ K:ℕ):ℝ)*m*exp (-g)/4≤y.batch.e ∧
      y.batch.h≤v.batch.h+m*b.mu*load K D ℓ m w g:=by
  obtain ⟨y,tag,c,r,e,h⟩:=stain v (x:=x) s.sealed.marked
  have u:Uses B y.batch:=by
    intro z i
    obtain ⟨p,b⟩:=r z
    change y.signal z i∈B
    rw [b]
    exact a p i
  refine ⟨y,u,tag,c,?_,?_⟩
  · let δ:=exp (-g)/20
    let z:=w+12*g+δ
    have cx:Cubic (w+12*g) x.signal:=s.sealed.cubic
    have fit:exp (w+12*g)+exp (w+2)≤exp z:=by
      have i:exp (w+2)≤exp (w+12*g)*δ:=by (have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤4+1) (Real.add_one_le_exp 4) 2;rw [← Real.exp_nat_mul] at h;norm_num at h;unfold δ;rw [← mul_div_assoc,← Real.exp_add,le_div_iff₀ (by norm_num:(0:ℝ)<20)];apply le_trans _ (Real.exp_le_exp.mpr (show (w+2)+8≤w+12*g+ -g by linarith));rw [Real.exp_add (w+2)];linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (w+2)).le,Real.exp_pos (w+2)])
      unfold z;rw [exp_add (w+12*g)]
      nlinarith [i,add_one_le_exp δ,exp_pos (w+12*g)]
    have loss:4*HR.rad K/exp z≤δ:=by (have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2+1) (Real.add_one_le_exp 2) 4;rw [← Real.exp_nat_mul] at h;norm_num at h;unfold δ;rw [div_le_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,← Real.exp_add,le_div_iff₀ (by norm_num:(0:ℝ)<20)];apply le_trans _ (Real.exp_le_exp.mpr (show w+8 ≤ -g+z by unfold z δ;linarith [Real.exp_pos (-g)]));rw [Real.exp_add];linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos w).le,Real.exp_pos w])
    have bnd:=(cx.joined (small.cubic (x:=v) a) fit).cap (x.desk.pair v.desk)
      (by exact (div_le_one (Real.exp_pos _)).mp (loss.trans (by unfold δ;linarith [Real.exp_le_one_iff.mpr (show -g≤0 by linarith)])))
    have lo:x.batch.e+v.batch.e - ((Module.finrank ℚ K:ℕ):ℝ)*(z-rdLog K/2+4*HR.rad K/exp z)≤y.batch.e:=by
      apply le_of_mul_le_mul_left _ (lane_pos N)
      rw [lanes_e,e,mul_sub,mul_add,lanes_e,lanes_e]
      exact sub_le_sub le_rfl bnd
    have j:2*δ+m*exp (-g)/10 ≤ m*exp (-g)/4:=by
      (unfold δ;linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast pos) (Real.exp_pos (-g)).le,Real.exp_pos (-g)])
    (rify at *; nlinarith [s.entropy,j,lo,loss])
  · apply le_trans _ (add_le_add le_rfl s.height)
    apply le_of_mul_le_mul_left _ (lane_pos N)
    rwa [lanes_h,mul_add,lanes_h,lanes_h,add_comm _ x.desk.ht]
end Mask
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Stage
open Classical
variable {X Y:V.Flag} {s:Stage X Y}
variable {A B:V.Flag} {f g:Fn} {a b:V.Sub} {p q:Pred}
lemma Eval.over (h:s.Eval A f) (k:s.Eval B g) :
    s.Val (A.over B) (fun x y=>max (f x y - g x y) 0):=by
  rw [Flag.over_eq]
  exact ((h.sup k).tr.sub k.tr).congr _ (by intros;grind)
lemma Eval.d₁ (h:s.Eval A f) (k:s.Eval B g) :
    s.Val (A.d₁ B) (fun x y => |f x y - g x y|):=by
  unfold Flag.d₁
  exact ((h.over k).add (k.over h)).congr _ (by intros;grind)
lemma Eval.owe (h:s.Eval A f) (k:s.Eval B g) {a t} (m:Scalar a t) :
    s.Val (A.owe B a) (fun x y=>max (f x y+t - g x y) 0):=by
  rw [m.2,Flag.owe_eq _ _ m.1]
  exact (h.shift ..).over k
lemma Eval.d (h:s.Eval A f) (k:s.Eval B g) :
    s.Val (A.d B^2) (fun x y=>(f x y - g x y)^2):=by
  rw [Flag.d_sq_pair]
  exact (((h.pair h).add (k.pair k)).sub ((h.pair k).mul_l (scalar_default _))).congr _
    (by intros;simp;ring)
lemma Eval.norm (h:s.Eval A f) :
    s.Val (A.norm^2) (fun x y=>(f x y)^2):=by
  rw [← Flag.d_zero]
  exact (h.d (.zero _)).congr _ (by simp)
lemma Eval.tail (h:s.Eval A f) (k:s.Eval B g) {a t} (m:Scalar a t) :
    s.Val (A.tail B a^2) (fun x y=>max (f x y+t - g x y) 0^2):=by
  have e:A.tail B a=(A.shift t m.1⊔B).d B:=by
    rw [Flag.d,Flag.finePt_sup,Flag.finePt_shift,m.2];rfl
  rw [e]
  apply (((h.shift ..).sup k).d k).congr
  intro x y
  congr 1;grind
lemma Scalar.add {a b:G.R} {t u} (m:Scalar a t) (n:Scalar b u) :
    Scalar (a+b) (t+u):=by
  refine ⟨m.1.add n.1,?_⟩
  rw [Scale.res_add m.1 n.1,m.2,n.2]
lemma Scalar.sub {a b:G.R} {t u} (m:Scalar a t) (n:Scalar b u) :
    Scalar (a - b) (t - u):=by
  refine ⟨m.1.sub n.1,?_⟩
  rw [Scale.res_sub m.1 n.1,m.2,n.2]
lemma Scalar.mul {a b:G.R} {t u} (m:Scalar a t) (n:Scalar b u) :
    Scalar (a*b) (t*u):=by
  refine ⟨m.1.mul n.1,?_⟩
  rw [Scale.res_mul m.1 n.1,m.2,n.2]
lemma Scalar.max {a b:G.R} {t u} (m:Scalar a t) (n:Scalar b u) :
    Scalar (max a b) (max t u):=by
  refine ⟨m.1.max n.1,?_⟩
  rw [Scale.res_max m.1 n.1,m.2,n.2]
lemma Scalar.min {a b:G.R} {t u} (m:Scalar a t) (n:Scalar b u) :
    Scalar (min a b) (min t u):=by
  refine ⟨m.1.min n.1,?_⟩
  rw [Scale.res_min m.1 n.1,m.2,n.2]
lemma Scalar.pow {a:G.R} {t} (m:Scalar a t) (n:ℕ) :
    Scalar (a^n) (t^n):=by
  refine ⟨m.1.pow _,?_⟩
  rw [Scale.res_pow m.1,m.2]
lemma Scalar.neg {a:G.R} {t} (m:Scalar a t) :
    Scalar (-a) (-t):=by
  refine ⟨m.1.neg,?_⟩
  rw [Scale.res_neg,m.2]
end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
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
def Payload (P:Setup F S) (ι:K →+* F) (C:ℝ) :=
  ∀ (b:Band),b.b≤2*b.a → ∀ m:ℕ,0 < m →
  ∀ w,HR.rad K≤exp w → ∀ B,Finset.Nonempty B→Small w B →
  ∀ g,1≤g →
    ∃ x:Batch P K,x.Tagged ι b m∧Uses B x ∧
      log B.card - m*b.ell - ((Module.finrank ℚ K:ℕ):ℝ)*m*exp (-g)≤x.e ∧
      x.h ≤ m*b.mu*load K C b.ell m w g
lemma Cut.payload [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι:K →+* F} {C D:ℝ} (cut:Cut P ι D) (d:1≤D)
    (c:paint D+1≤C) :
    Payload P ι C:=by
  intro b ratio m pos w wide B ne small g hg
  have r:=ell_one b ratio
  obtain ⟨s,t,i,j,o,e,moneyBound⟩:=split_band b ratio
    (by positivity:0<exp (-g)/2) (load K (paint D) b.ell m w g)
  obtain ⟨x,p⟩:=cut.mask d s i.short _ b.ell_pos r i.length pos wide hg
  obtain ⟨y,q⟩:=cut.mask d t j.short _ b.ell_pos r j.length pos wide hg
  let N:=x.I×y.I
  obtain ⟨v,uses,ve,vh⟩:=full P N B ne
  obtain ⟨u,uu,tag,_,e₁,h₁⟩ :=
    (p.copy (x.copy_spread (Equiv.refl N))).dye (v:=v) pos wide hg small uses
  obtain ⟨z,last,tag₂,carry,e₂,h₂⟩ :=
    (q.copy (y.copy_spread (Equiv.prodComm x.I y.I))).dye (v:=u) pos wide hg small uu
  refine ⟨z.batch,o.batch (fun l=>(tag l).carry (carry.comp (fun f=>f l))) tag₂,last,?_,?_⟩
  · have start:log B.card=v.batch.e :=
      mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_e,ve])
    have slack:exp (-g)/2≤((Module.finrank ℚ K:ℕ):ℝ)*exp (-g)/2:=by linarith [mul_le_mul_of_nonneg_right (deg_one K) (Real.exp_pos (-g)).le]
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) m),mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg (α:=ℝ) m)]
  · have vh₀:v.batch.h=0 :=
      mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_h,vh,mul_zero])
    have f:load K (paint D) b.ell m w g+1≤load K C b.ell m w g :=
      le_trans (add_le_add le_rfl (by linarith))
        (load_slack (by linarith) b.ell_pos r hg)
    linarith [mul_le_mul_of_nonneg_left f (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) b.mu_pos.le),mul_le_mul_of_nonneg_left moneyBound (Nat.cast_nonneg (α:=ℝ) m)]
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
open NumberField
variable {I:Type} [Fintype I]
lemma digit_tag {ι:K →+* F} {b:Band} {m:ℕ}
    {x:Desk P α} {f:α→ℤ}
    (t:PowerTag ι b m x (fun a=>(f a:𝓞 K))) (j:F →+* F) :
    PowerTag j b m x (fun a=>(f a:𝓞 F)):=by
  let v:F →ₐ[ℚ] F:=RingHom.equivRatAlgHom F F j
  let e:=AlgEquiv.ofBijective v ⟨v.injective,
    LinearMap.surjective_of_injective (f:=v.toLinearMap) v.injective⟩
  let k:=e.symm.toAlgHom.toRingHom.comp ι
  have eq:j.comp k=ι:=RingHom.ext fun y=>e.apply_symm_apply _
  simpa [Function.comp_def] using t.map k j eq
def digits (K:Type) [Field K] [NumberField K] (B:Finset ℤ) :=
  B.map (⟨Int.cast,Int.cast_injective⟩:ℤ ↪ 𝓞 K)
lemma dig_small (K:Type) [Field K] [NumberField K] {w:ℝ} {B:Finset ℤ}
    (h:∀ z∈B, |(z:ℝ)| ≤ exp w):Small w (digits K B):=by
  intro a ha σ
  obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp ha
  change ‖σ (z:K)‖ ≤ _
  rw [map_intCast]
  simpa using h z hz
lemma recode [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι:K →+* F} {b:Band} {m:ℕ} {B:Finset ℤ}
    {x:Batch P K} (t:x.Tagged ι b m) (d:Uses (digits K B) x)
    (v:Basis I ℤ (𝓞 F)) :
    ∃ y:Batch P F,(∀ j,y.Tagged j b m) ∧
      (∀ a l i,v.repr (y.signal a l) i∈B) ∧
      y.e=((Module.finrank ℚ F:ℕ):ℝ)*x.e∧y.h≤((Module.finrank ℚ F:ℕ):ℝ)*x.h:=by
  choose f mem eq using show ∀ a l, ∃ z∈B,(z:𝓞 K)=x.signal a l from
    fun a l=>Finset.mem_map.mp (d a l)
  let Y (a:I→x.α) (l):=v.equivFun.symm (fun i=>f (a i) l)
  have repr a l i:v.repr (Y a l) i=f (a i) l:=by
    exact congrFun (v.equivFun.apply_symm_apply (fun i=>f (a i) l)) i
  let z (_:I):=x.desk
  let y:Batch.On P F x.I:=⟨_,Desk.pi z,Y,by
    intro a b h
    refine funext fun i=>x.inj (funext fun l => ?_)
    rw [←eq,←eq,←repr a,←repr b,h]⟩
  have deg:Fintype.card I=finrank ℚ F:=by rw [←finrank_eq_card_basis v,RingOfIntegers.rank]
  refine ⟨y.batch,?_,fun a l i=>(repr a l i).symm ▸ mem _ _,?_,?_⟩
  · intro j l
    change PowerTag j b m (Desk.pi z) (fun a=>Y a l)
    simp_rw [Y,Basis.equivFun_symm_apply,zsmul_eq_mul]
    refine PowerTag.sum (f:=fun i a=>_) (fun i _ => ?_)
    apply PowerTag.mul_const
    apply digit_tag (ι:=ι)
    simp_rw [eq]
    exact (t l).carry ((Desk.carry_pi z i).comp (fun a=>x.signal a l))
  · apply mul_left_cancel₀ (lane_pos x.I).ne'
    rw [lanes_e,mul_left_comm,lane_e]
    simpa [z,deg] using Desk.e_pi z
  · apply le_of_mul_le_mul_left _ (lane_pos x.I)
    rw [lanes_h,mul_left_comm,lane_h]
    simpa [z,deg] using Desk.ht_pi z
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter Topology
variable {X Y:Type*} [Flags X] [Flags Y]
variable {g:Levels} {x y:X} {f:Obj X→Obj Y} {c:ℝ}
namespace Levels
namespace Supports
lemma inf (hx:g.Supports x) (hy:g.Supports y):g.Supports (x⊓y):=by
  intro _ _ h
  rw [cut_inf,cut_inf,hx h,hy h]
lemma sup (hx:g.Supports x) (hy:g.Supports y):g.Supports (x⊔y):=by
  intro _ _ h
  rw [cut_sup,cut_sup,hx h,hy h]
end Supports
lemma tendsto_of_samples {ι:Type*} {l:Filter ι} {u:ι→X}
    (hx:g.Supports x) (hu:∀ᶠ i in l,g.Supports (u i))
    (h:∀ j:Fin g.n,
      Tendsto (fun i=>cut (u i) (g j.succ)) l (𝓝 (cut x (g j.succ)))) :
    Tendsto u l (𝓝 x):=by
  have hd:Tendsto (fun i=>d1 (u i) x) l (𝓝 0):=by
    have k:=tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_iff_dist_tendsto_zero.mp (h j)).const_mul (g.jump j)
    simp only [mul_zero,Finset.sum_const_zero] at k
    exact k.congr' (hu.mono fun _ hi=>(hi.d1_eq hx).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  have k:=(hd.const_mul (g.hi - g.lo)).sqrt
  rw [mul_zero,Real.sqrt_zero] at k
  exact squeeze_zero' (.of_forall (fun _=>dist_nonneg))
    (hu.mono fun _ hi=>Real.le_sqrt_of_sq_le (dist_sq_cap hi.cap hx.cap)) k
variable (g)
lemma continuous_extend {L:Type*} [RankLat L] (t:ℝ) :
    Continuous fun a:Fin g.n→L=>g.extend a t:=by
  simp_rw [extend, ← Finset.sup_univ_eq_iSup]
  apply Continuous.finset_sup_apply
  intro i _
  by_cases h:t≤g i
  · simp only [h,iSup_pos]
    cases i using Fin.cases <;> simp [continuous_apply,continuous_const]
  · simp [h,continuous_const]
lemma continuous_cut_flag (t:ℝ):Continuous fun a=>cut (g.flag a:X) t:=by
  simp_rw [cut_flag_eq]
  exact g.continuous_extend t
lemma continuous_flag:Continuous (g.flag:_→X):=by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_of_samples (g.supports_flag _) (.of_forall g.supports_flag)
    (fun _=>(g.continuous_cut_flag _).tendsto a)
end Levels
lemma Simple.push (hx:Simple x) (hf:Push c f):Simple (push f x:Y):=by
  obtain ⟨_,h⟩:=hx.levels
  exact (h.push hf).simple
end OAI.NumberTheory.RFS
end
