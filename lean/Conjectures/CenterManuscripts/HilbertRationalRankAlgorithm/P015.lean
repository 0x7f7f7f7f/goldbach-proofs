import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Box
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_FreeEuler
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Tally_Basic
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P007
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P013
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P014
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
variable {G:Scale} {I J:Obj} {f g:I→G.R}
lemma Penalty.pull (h:Penalty f) (u:J→I)
    (hu:IsInternal u:=by assumption) :
    Penalty (fun j=>f (u j)) :=
  Reward.pull h u hu
lemma TwoWay.pull (h:TwoWay f) (u:J→I)
    (hu:IsInternal u:=by assumption) :
    TwoWay (fun j=>f (u j)) :=
  ⟨h.1.pull u hu,h.2.pull u hu⟩
lemma Penalty.legal (h:Penalty f):Legal f:=by
  let m:=fun i => -f i
  have:Legal m:=Reward.legal h
  have:Legal (fun i => - m i):=legal_fun fun _ _ e=>Scale.legal_neg.map (this.map e)
  simpa only [m,neg_neg] using this
lemma TwoWay.legal (h:TwoWay f):Legal f :=
  h.1.legal
lemma Penalty.congr (h:Penalty f) (e:∀ i,f i=g i):Penalty g :=
  funext e ▸ h
lemma TwoWay.congr (h:TwoWay f) (e:∀ i,f i=g i):TwoWay g :=
  funext e ▸ h
lemma TwoWay.reward (h:TwoWay f):Reward f:=h.1
lemma TwoWay.penalty (h:TwoWay f):Penalty f:=h.2
lemma Global.penalty (h:Global f):Penalty f:=h.neg.reward
lemma Global.twoWay (h:Global f):TwoWay f:=⟨h.reward,h.penalty⟩
lemma TwoWay.mk (h:Reward f) (k:Penalty f):TwoWay f:=⟨h,k⟩
lemma Petit.global (h:Petit f):Global f:=by
  obtain ⟨_,r,x,l,rfl⟩:=h.factor
  exact l.global.pull r (isInternal_arr r)
lemma TwoWay.const (x:G.R):TwoWay (fun _:I=>x) :=
  (Global.const _).twoWay
lemma Reward.penalty_neg (h:Reward f):Penalty (fun i => -f i):=by
  simpa only [Penalty,neg_neg]
lemma Penalty.reward_neg (h:Penalty f):Reward (fun i => -f i):=h
lemma TwoWay.neg (h:TwoWay f):TwoWay (fun i => -f i) :=
  ⟨h.2.reward_neg,h.1.penalty_neg⟩
lemma Penalty.add (h:Penalty f) (k:Penalty g):Penalty (fun i=>f i+g i):=by
  simp only [Penalty,neg_add]
  exact Reward.add h k
lemma TwoWay.add (h:TwoWay f) (k:TwoWay g):TwoWay (fun i=>f i+g i) :=
  ⟨h.1.add k.1,h.2.add k.2⟩
lemma Reward.sub_penalty (h:Reward f) (k:Penalty g) :
    Reward (fun i=>f i - g i):=by
  simpa only [sub_eq_add_neg] using h.add k.reward_neg
lemma Penalty.sub_reward (h:Penalty f) (k:Reward g) :
    Penalty (fun i=>f i - g i):=by
  simpa only [sub_eq_add_neg] using h.add k.penalty_neg
lemma TwoWay.sub (h:TwoWay f) (k:TwoWay g):TwoWay (fun i=>f i - g i) :=
  ⟨h.1.sub_penalty k.2,h.2.sub_reward k.1⟩
lemma Penalty.min (h:Penalty f) (k:Penalty g) :
    Penalty (fun i=>min (f i) (g i)):=by
  simpa only [Penalty,neg_inf] using Reward.max h k
lemma TwoWay.reward_abs (h:TwoWay f):Reward (fun i => |f i|) :=
  h.1.max h.2.reward_neg
lemma Penalty.mul_left (h:Penalty f) (k:Global g) (nn:∀ i,0≤g i) :
    Penalty (fun i=>g i*f i):=by
  simpa only [Penalty,mul_neg] using h.reward_neg.mul_left k nn
lemma Penalty.mul_right (h:Penalty f) (k:Global g) (nn:∀ i,0≤g i) :
    Penalty (fun i=>f i*g i) :=
  (h.mul_left k nn).congr fun _=>mul_comm ..
lemma TwoWay.mul_left (h:TwoWay f) (k:Global g):TwoWay (fun i=>g i*f i):=by
  let a i:=max (g i) 0
  have ha:Global a:=k.max (.const _)
  have n:∀ i,0≤a i:=fun _=>le_max_right ..
  have m:∀ i,0≤a i - g i:=fun _=>sub_nonneg.mpr (le_max_left ..)
  have b:TwoWay (fun i=>a i*f i) :=
    ⟨h.1.mul_left ha n,h.2.mul_left ha n⟩
  have c:TwoWay (fun i=>(a i - g i)* f i) :=
    ⟨h.1.mul_left (ha.sub k) m,h.2.mul_left (ha.sub k) m⟩
  exact (b.sub c).congr fun i=>by rw [← sub_mul,sub_sub_cancel]
lemma TwoWay.mul_right (h:TwoWay f) (k:Global g):TwoWay (fun i=>f i*g i) :=
  (h.mul_left k).congr fun _=>mul_comm ..
namespace RichRules
lemma mul_reward_left (n:∀ i,0≤g i) (k:Global g)
    (h:Reward f):Reward (fun i=>g i*f i) :=
  h.mul_left k n
lemma mul_reward_right (n:∀ i,0≤g i) (k:Global g)
    (h:Reward f):Reward (fun i=>f i*g i) :=
  h.mul_right k n
lemma div_reward (n:∀ i,0≤g i)
    (k:Global (fun i=>(g i)⁻¹))
    (h:Reward f):Reward (fun i=>f i/g i):=by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i=>inv_nonneg.mpr (n i))
lemma mul_penalty_left (n:∀ i,0≤g i) (k:Global g)
    (h:Penalty f):Penalty (fun i=>g i*f i) :=
  h.mul_left k n
lemma mul_penalty_right (n:∀ i,0≤g i) (k:Global g)
    (h:Penalty f):Penalty (fun i=>f i*g i) :=
  h.mul_right k n
lemma div_penalty (n:∀ i,0≤g i)
    (k:Global (fun i=>(g i)⁻¹))
    (h:Penalty f):Penalty (fun i=>f i/g i):=by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i=>inv_nonneg.mpr (n i))
lemma mul_twoway_left (k:Global g)
    (h:TwoWay f):TwoWay (fun i=>g i*f i) :=
  h.mul_left k
lemma mul_twoway_right (k:Global g)
    (h:TwoWay f):TwoWay (fun i=>f i*g i) :=
  h.mul_right k
lemma div_twoway (k:Global (fun i=>(g i)⁻¹))
    (h:TwoWay f):TwoWay (fun i=>f i/g i):=by
  simpa only [div_eq_mul_inv] using h.mul_right k
lemma mul_reward_left_nonpos (n:∀ i,g i≤0) (k:Global g)
    (h:Penalty f):Reward (fun i=>g i*f i):=by
  simpa only [neg_mul_neg] using h.reward_neg.mul_left k.neg (fun i=>neg_nonneg.mpr (n i))
lemma mul_reward_right_nonpos (n:∀ i,g i≤0) (k:Global g)
    (h:Penalty f):Reward (fun i=>f i*g i):=by
  simpa only [neg_mul_neg] using h.reward_neg.mul_right k.neg (fun i=>neg_nonneg.mpr (n i))
lemma mul_penalty_left_nonpos (n:∀ i,g i≤0) (k:Global g)
    (h:Reward f):Penalty (fun i=>g i*f i):=by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_left k.neg (fun i=>neg_nonneg.mpr (n i))
lemma mul_penalty_right_nonpos (n:∀ i,g i≤0) (k:Global g)
    (h:Reward f):Penalty (fun i=>f i*g i):=by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_right k.neg (fun i=>neg_nonneg.mpr (n i))
lemma div_reward_nonpos (n:∀ i,g i≤0)
    (k:Global (fun i=>(g i)⁻¹))
    (h:Penalty f):Reward (fun i=>f i/g i):=by
  simp only [div_eq_mul_inv]
  exact mul_reward_right_nonpos (fun i=>inv_nonpos.mpr (n i)) k h
lemma div_penalty_nonpos (n:∀ i,g i≤0)
    (k:Global (fun i=>(g i)⁻¹))
    (h:Reward f):Penalty (fun i=>f i/g i):=by
  simp only [div_eq_mul_inv]
  exact mul_penalty_right_nonpos (fun i=>inv_nonpos.mpr (n i)) k h
end RichRules
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
namespace RichRules
variable {G:Scale} {a b:G.R}
lemma sub_nn (h:a≤b):0≤b - a:=sub_nonneg.mpr h
lemma neg_np (h:0≤a) : -a≤0:=neg_nonpos.mpr h
lemma neg_nn (h:a≤0):0 ≤ -a:=neg_nonneg.mpr h
lemma inv_nn (h:0≤a):0≤a⁻¹:=inv_nonneg.mpr h
lemma inv_p (h:0<a):0<a⁻¹:=inv_pos.mpr h
lemma neg_p (h:a<0):0 < -a:=neg_pos.mpr h
lemma neg_n (h:0<a) : -a<0:=neg_neg_of_pos h
end RichRules
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
variable {G:Scale} {I J:Obj} {f:I→G.R}
lemma Reward.of_max_pair (h:I→J→G.R)
    (ub:∀ i j,h i j≤f i)
    (eq:∀ i, ∃ j,h i j=f i)
    (reward:Reward (fun z:(ProdObj I J)=>h (ifst z) (isnd z)):=by assumption) :
    Reward f:=by
  refine reward.of_max (fun i z=>ifst z=i) (by rintro _ _ rfl;exact ub ..) ?_
    (internal_equality (first_internal.comp second_internal) first_internal)
  intro i
  obtain ⟨j,e⟩:=eq i
  exact ⟨ipair i j,by simp,by simpa⟩
lemma Reward.bdd_above (hf:Reward f):∃ b, ∀ i,f i≤b:=by
  cases isEmpty_or_nonempty I
  · exact ⟨0,isEmptyElim⟩
  obtain ⟨i,h⟩:=hf.exists_max
  exact ⟨_,h⟩
lemma Reward.of_tangent (hf:Reward f)
    (g s:G.R→G.R)
    (a b:G.R) (ab:a≤b) (bound:∀ i,f i∈Set.Icc a b)
    (nn:∀ x∈Set.Icc a b,0 ≤ s x)
    (tan:∀ x∈Set.Icc a b, ∀ y∈Set.Icc a b,g x+s x*(y - x)≤g y)
    (lg:Legal (fun j=>g (Scale.probeMesh a b j)):=by assumption)
    (ls:Legal (fun j=>s (Scale.probeMesh a b j)):=by assumption) :
    Reward (fun i=>g (f i)):=by
  let t:=Scale.probeMesh a b
  have ht j:t j∈Set.Icc a b:=Scale.probeMesh_bounds ab j
  have tg:Global t:=((Scale.legal_probeMesh.app (legal_auto a)).app (legal_auto b)).global
  have gg:Global (fun j=>g (t j)):=lg.global
  have sg:Global (fun j=>s (t j)):=ls.global
  have sn j:=nn (t j) (ht j)
  refine of_max_pair (fun i j=>g (t j)+s (t j)*(f i - t j))
    (fun i j=>tan _ (ht j) _ (bound i)) ?_ ?_
  intro i
  obtain ⟨j,hj⟩:=Scale.probeMesh_surject (bound i).1 (bound i).2
  exact ⟨j,by simp [t,hj]⟩
  exact (gg.pull isnd second_internal).reward.add
    (((hf.pull ifst first_internal).sub (tg.pull isnd second_internal)).mul_left
      (sg.pull isnd second_internal) (fun z=>sn (isnd z)))
private lemma pow_tangent {x y:G.R} (hx:0≤x) (hy:0≤y) (n:ℕ) :
    x^(n+1)+(n+1:G.R)*x^n*(y-x)≤y^(n+1):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    push_cast
    calc
      _≤(x^(n+1)+(n+1:G.R)*x^n*(y-x))*y:=by
        have p:0≤(n+1:G.R)*x^n*(y-x)^2:=mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx n)) (sq_nonneg _)
        apply sub_nonneg.mp
        convert p using 1
        ring
      _≤y^(n+1+1):=by
        rw [pow_succ y (n+1)]
        exact mul_le_mul_of_nonneg_right ih hy
lemma Reward.pow (nn:∀ i,0≤f i) (hf:Reward f) (n:ℕ) :
    Reward (fun i=>f i^n):=by
  cases n with
  | zero=>simp only [pow_zero];exact (Global.const _).reward
  | succ n =>
    obtain ⟨b,h⟩:=hf.bdd_above
    exact hf.of_tangent (fun x=>x^(n+1)) (fun x=>(n+1:G.R)*x^n)
      0 (b⊔0) (le_max_right ..) (fun i=>⟨nn i,le_max_of_le_left (h i)⟩)
      (fun _ hx=>mul_nonneg (by positivity) (pow_nonneg hx.1 n))
      (fun _ hx _ hy=>pow_tangent hx.1 hy.1 n)
      (legal_fun fun _ _ z=>(Scale.legal_pow _).map
        ((((Scale.legal_probeMesh.app (legal_auto _)).app (legal_auto _))).map z))
      (legal_fun fun W _ z=>(Scale.legal_mul.map (legal_auto _ W)).app
        ((Scale.legal_pow _).map (((Scale.legal_probeMesh.app (legal_auto _)).app (legal_auto _)).map z)))
lemma TwoWay.reward_pow {n:ℕ} (hn:Even n) (hf:TwoWay f) :
    Reward (fun i=>f i^n) :=
  (hf.reward_abs.pow (fun _=>abs_nonneg _) n).congr fun _=>hn.pow_abs _
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
open Filter ShelfModel Transfer
lemma sub_val_internal {I:Obj.{u}} {q:IPred I} :
    IsInternal (fun z:ISub q=>ival z):=by
  obtain ⟨j,X,h⟩:=exists_rep_hy I
  obtain ⟨r,Q,t⟩:=(rep_arr h (rep_std _ Prop)).exists_rep q
  have a:=h.reidx r
  have b:=rep_isubtype a t
  obtain ⟨g,e⟩:=(rep_arr b a).exists_represented (fun _ z=>z.val)
  refine ⟨g,funext fun i => ?_⟩
  obtain ⟨v,Y,k⟩:=b.exists_rep i
  exact (rep_ival (a.reidx v) (t.reidx v) k).unique
    (rep_ieval (b.reidx v) (a.reidx v) (e.reidx v) k)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth Filter ShelfModel Transfer Transfer.Prog Lift
namespace Oracle
open HMeasure hiding eval
variable {S:Site} {full:Prop} (ω:Observer full)
variable {G:Scale} {I:Obj} (μ:HMeasure I) (r:(Arr I Read))
def blendStd {A:Type u} (m:FMeasure A) (t:A→Reader):Reader :=
  fun w=>m.eval (fun i=>t i w)
def blendTable (A:Obj.{u}) :
    Arr (HMeasure A) (Arr (Arr A Read) Read) :=
  Prog.read ((_:PUnit.{1})×(Type u))
    (fun ρ=>FMeasure ρ.2→(ρ.2→Reader)→Reader)
    (fun _=>blendStd) (push _ _ (fixed (Type u)) empty A)
    (Arr (HMeasure A) (Arr (Arr A Read) Read)) (by
      obtain ⟨j,X,h⟩:=exists_rep_hy A
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)
        (rep_arr (rep_hMeasure h) (rep_arr (rep_arr h (rep_read _)) (rep_read _))))
lemma blend_table_rep {j:Stage} {A:Obj.{u}} {X:Sample→Type u} (h:Rep j A X) :
    Rep j (blendTable A) (fun i => @blendStd (X i)) :=
  Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)
def blend (μ:HMeasure I) (t:Arr I Read):Read:=blendTable I μ t
lemma blend_rep {j:Stage} {A:Sample→Type u} {U:Obj.{u}} (h:Rep j U A)
    {m:HMeasure U} {M:∀ i,FMeasure (A i)} (hm:Rep j m M)
    {t:Arr U Read} {T:∀ i,A i→Reader} (ht:Rep j t T) :
    Rep j (blend m t) (fun i=>blendStd (M i) (T i)) :=
  rep_ieval (rep_arr h (rep_read _)) (rep_read _)
    (rep_ieval (rep_hMeasure h) (rep_arr (rep_arr h (rep_read _)) (rep_read _))
      (blend_table_rep h) hm) ht
@[simp] theorem blend_apply (w:Worlds) :
    blend μ r w=heval μ (fun i=>r i w):=by
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  obtain ⟨u,M,hm⟩:=(rep_hMeasure h).exists_rep μ
  obtain ⟨v,R,hr⟩:=(rep_arr (h.reidx u) (rep_read _)).exists_rep r
  obtain ⟨z,W,hw⟩:=(rep_std v.stage World).exists_rep w
  have h:=((h.reidx u).reidx v).reidx z
  have hm:=(hm.reidx v).reidx z
  have hr:=hr.reidx z
  exact (rep_ieval (rep_std _ World) (rep_std _ ℝ) (blend_rep h hm hr) hw).unique
    (rep_heval h hm _ (fun i a=>R (z i) a (W i)) fun _ p _ e =>
      rep_ieval (rep_std _ World) (rep_std _ ℝ)
        (rep_ieval (h.reidx p) (rep_read _) (hr.reidx p) e) (hw.reidx p))
lemma apply_blend (σ:Hy Form) :
    applyForm σ (blend μ r)=heval μ (fun i=>applyForm σ (r i)):=by
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  obtain ⟨u,M,hm⟩:=(rep_hMeasure h).exists_rep μ
  obtain ⟨v,R,hr⟩:=(rep_arr (h.reidx u) (rep_read _)).exists_rep r
  obtain ⟨z,F,hf⟩:=(rep_std v.stage Form).exists_rep σ
  have h:=((h.reidx u).reidx v).reidx z
  have hm:=(hm.reidx v).reidx z
  have hr:=hr.reidx z
  apply ((apply_rep hf (blend_rep h hm hr)).eq_iff
    (rep_heval h hm _ (fun i a=>F i (R (z i) a)) (fun _ p _ e =>
      apply_rep (hf.reidx p) (rep_ieval (h.reidx p) (rep_read _) (hr.reidx p) e)))).mpr
  refine Eventually.of_forall fun i => ?_
  have e:blendStd (M (v (z i))) (R (z i)) =
      ∑ a∈(M (v (z i))).supp,(M (v (z i))).weight a•R (z i) a:=by
    funext w
    rw [blendStd,FMeasure.eval_eq,Finset.sum_apply]
    rfl
  rw [e,map_sum,FMeasure.eval_eq]
  exact Finset.sum_congr rfl fun _ _=>(F i).map_smul _ _
lemma observer_legal:Legal (fun i=>ω.eval (r i)) :=
  legal_fun fun _ _ t=>ω.legal_eval.map ((legal_ieval_const r).map t)
lemma reader_legal (w:Worlds):Legal (fun i=>r i w) :=
  legal_fun fun P _ t=>(((legal_ieval.app (legal_auto Worlds)).app
    (legal_auto (fixed ℝ))).map ((legal_ieval_const r).map t)).app (legal_auto w P)
lemma form_legal (σ:Hy Form):Legal (fun i=>applyForm σ (r i)):=by
  refine legal_fun fun P x t => ?_
  have h:Plot (fun i=>asReader (r (x i))):=by
    simp_rw [← asReaders_apply]
    exact (legal_ieval_const (asReaders r)).map t
  exact Lift.plot_map₂ (fun (a:Form) (r:Reader)=>a r) (legal_auto σ P) h
lemma Guarded.between {x y z:Hy ℝ} (l:Guarded x) (u:Guarded y)
    (b:x≤z∧z≤y):Guarded z:=by
  have e:max z 0 ≤ max y 0:=max_le_max b.2 le_rfl
  refine ⟨?_,gap_of_base u.2 (Grow.base_of_le (by
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)];exact e))⟩
  rcases le_total z 0 with hz|hz
  · exact gap_of_base l.1 (Grow.base_of_le (by
      rw [abs_of_nonpos hz,abs_of_nonpos (b.1.trans hz)];exact neg_le_neg b.1))
  · exact gap_of_base u.1 (Grow.base_of_le (by
      rw [abs_of_nonneg hz,abs_of_nonneg (hz.trans b.2)];exact b.2))
variable [SlimSupport μ]
@[simp] theorem Observer.eval_blend :
    ω.eval (blend μ r)=heval μ (fun i=>ω.eval (r i)):=by
  have:=SlimSupport.test (μ:=μ)
  obtain ⟨s,rfl'⟩:IsInternal (fun x:SupportObj μ=>r (ival x)):=(isInternal_arr r).comp sub_val_internal
  obtain ⟨σ,e,h⟩:=((ω.see (blend μ r)).and (ω.seeAll s)).exists
  rw [← rfl'] at h
  have e':heval μ (fun i=>ω.eval (r i))=heval μ (fun i=>applyForm σ (r i)):=by
    refine heval_congr _ (observer_legal ω r) (form_legal r σ) (fun i hi => ?_)
    simpa using h (isub i (HFinset.mem_pred.mpr hi))
  rw [e,e']
  exact apply_blend μ r σ
lemma safe_blend [G.ModMass μ] (h:∀ i∈supp μ,Safe S G (r i)) :
    Safe S G (blend μ r) where
  guard l ω hw:=by
    rw [Observer.eval_blend]
    rcases heval_bounds μ (f:=fun i=>ω.eval (r i)) (observer_legal ω r) with b|⟨pos,i,hi,j,hj,b⟩
    · rw [b.2];exact l.guarded G.mod_zero
    · have d:=l.guarded (G.mod_mass μ)
      exact Guarded.between (d.mul ((h i hi).guard l ω hw) pos.le)
        (d.mul ((h j hj).guard l ω hw) pos.le) b
  const n w:=by
    rw [Observer.eval_blend,blend_apply]
    exact heval_congr _ (observer_legal master r) (reader_legal r w) fun i hi=>(h i hi).const n w
def mixStd {A:Type u} (m:FMeasure A) (t:A→Reader→Prop):Reader→Prop :=
  fun s=>∃ r:A→Reader,(∀ i∈m.supp,t i (r i))∧blendStd m r=s
def mixTable (A:Obj.{u}) :
    Arr (HMeasure A) (Arr (Arr A Menu) Menu) :=
  Prog.read ((_:PUnit.{1})×(Type u))
    (fun ρ=>FMeasure ρ.2→(ρ.2→Reader→Prop)→Reader→Prop)
    (fun _=>mixStd) (push _ _ (fixed (Type u)) empty A)
    (Arr (HMeasure A) (Arr (Arr A Menu) Menu)) (by
      obtain ⟨j,X,h⟩:=exists_rep_hy A
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)
        (rep_arr (rep_hMeasure h) (rep_arr (rep_arr h (rep_menu _)) (rep_menu _))))
lemma mix_table_rep {j:Stage} {A:Obj.{u}} {X:Sample→Type u} (h:Rep j A X) :
    Rep j (mixTable A) (fun i => @mixStd (X i)) :=
  Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)
def mix (μ:HMeasure I) (t:Arr I Menu):Menu:=mixTable I μ t
lemma mix_rep {j:Stage} {A:Sample→Type u} {U:Obj.{u}} (h:Rep j U A)
    {m:HMeasure U} {M:∀ i,FMeasure (A i)} (hm:Rep j m M)
    {t:Arr U Menu} {T:∀ i,A i→Reader→Prop} (ht:Rep j t T) :
    Rep j (mix m t) (fun i=>mixStd (M i) (T i)) :=
  rep_ieval (rep_arr h (rep_menu _)) (rep_menu _)
    (rep_ieval (rep_hMeasure h) (rep_arr (rep_arr h (rep_menu _)) (rep_menu _))
      (mix_table_rep h) hm) ht
omit [SlimSupport μ] in
lemma mem_mix {m:(Arr I Menu)} {s:Read} :
    s∈mix μ m ↔ ∃ r:(Arr I Read),(∀ i∈supp μ,r i∈m i)∧blend μ r=s:=by
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  obtain ⟨u,D,hd⟩:=(rep_hMeasure h).exists_rep μ
  obtain ⟨v,N,hn⟩:=(rep_arr (h.reidx u) (rep_menu _)).exists_rep m
  obtain ⟨w,F,hf⟩:=(rep_read v.stage).exists_rep s
  have h:=((h.reidx u).reidx v).reidx w
  have hd:=(hd.reidx v).reidx w
  have hn:=hn.reidx w
  refine (menu_truth (mix_rep h hd hn) hf).trans (Iff.symm ?_)
  unfold mixStd
  refine tr_ex (Arr I Read) _ _ _ (rep_arr h (rep_read _)) ?_
  intro r p R hr
  have a:=h.reidx p
  have t:=hd.reidx p
  refine tr_and _ _ _ _ ?_ ((blend_rep a t hr).eq_iff (hf.reidx p))
  refine tr_all I _ _ _ a ?_
  intro i z X hx
  have e:=a.reidx z
  exact tr_arrow _ _ _ _ (HFinset.rep_mem e (rep_supp e (t.reidx z)) hx)
    (menu_truth (rep_ieval e (rep_menu _) ((hn.reidx p).reidx z) hx)
      (rep_ieval e (rep_read _) (hr.reidx z) hx))
variable {m:(Arr I Menu)} {x:I→G.R}
lemma attain_supp (o:∀ i∈supp μ,Offers S (m i) (x i)) :
    ∃ p:(Arr I Read), ∀ i∈supp μ,p i∈m i∧AlmostEq G.v (master.eval (p i)) (x i).val:=by
  have:=SlimSupport.test (μ:=μ)
  obtain ⟨n,en⟩:IsInternal (fun j:SupportObj μ=>m (ival j)):=(isInternal_arr m).comp sub_val_internal
  obtain ⟨s,hs⟩:=select (S:=S) n (fun j=>by
    rw [← en]
    exact (o _ (HFinset.mem_pred.mp (ival_mem j))).viable)
  rw [← en] at hs
  refine ⟨icomp s m,fun i hi => ?_⟩
  have w:Winner G (m i) (s (m i)):=by
    simpa using hs (isub i (HFinset.mem_pred.mpr hi))
  rw [icomp_apply]
  exact ⟨w.mem,w.attains (o i hi)⟩
lemma offers_mix [G.ModMass μ] (o:∀ i∈supp μ,Offers S (m i) (x i)) :
    Offers S (mix μ m) (reval μ x):=by
  obtain ⟨p,hp⟩:=attain_supp μ o
  have e:=reval_approx_on μ (g:=fun i=>master.eval (p i)) (observer_legal master p)
    (fun i hi=>(hp i hi).2)
  constructor
  · intro s hs
    obtain ⟨r,hr,rfl⟩:=(mem_mix μ).mp hs
    exact safe_blend _ _ (fun i hi=>(o i hi).safe _ (hr i hi))
  · intro s hs
    obtain ⟨r,hr,rfl⟩:=(mem_mix μ).mp hs
    rw [Observer.eval_blend]
    refine AlmostLE.trans (heval_ale _ (G.mod_mass μ) (observer_legal master r) (observer_legal master p) ?_) e.le
    exact fun i hi=>((o i hi).le _ (hr i hi)).trans (hp i hi).2.symm.le
  · exact ⟨blend μ p,(mem_mix μ).mpr ⟨p,fun i hi=>(hp i hi).1,rfl⟩,
      by rw [Observer.eval_blend];exact e⟩
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
namespace RichRules
universe u v
section
variable {I:Obj.{u}} (α:I→Sort v)
def IfRule (P:(∀ i,α i)→Prop) :=
  ∀ (p:I→Prop) [∀ i,Decidable (p i)] (x y:∀ i,α i),
    IsPredicate p→P x→P y →
    P (fun i=>if p i then x i else y i)
variable (P:∀ (J:Obj.{u}) (r:J→I),(∀ j,α (r j))→Prop)
def DifRule :=
  ∀ (p:I→Prop) [∀ i,Decidable (p i)]
    (x:∀ i,p i→α i) (y:∀ i, ¬p i→α i),
    IsPredicate p →
    (∀ (J:Obj.{u}) (r:J→I),IsInternal r → ∀ h:∀ j,p (r j),
      P J r (fun j=>x (r j) (h j))) →
    (∀ (J:Obj.{u}) (r:J→I),IsInternal r → ∀ h:∀ j, ¬p (r j),
      P J r (fun j=>y (r j) (h j))) →
    P I (fun i=>i) (fun i=>if h:p i then x i h else y i h)
variable {α P}
lemma DifRule.of_split (split:∀ (q:IPred I) {x:∀ i,α i},
    P (ISub q) ival (fun a=>x (ival a)) →
    P (ISub (otherSide q)) ival (fun a=>x (ival a)) →
    P I (fun i=>i) x):DifRule α P:=by
  rintro p _ x y ⟨q,hq⟩ l r
  apply split q
  · have h:∀ a:ISub q,p (ival a):=fun a=>(hq _).mpr (ival_mem a)
    simpa only [dite_eq_left (h _)] using l _ ival sub_val_internal h
  · have h:∀ a:ISub (otherSide q), ¬p (ival a) :=
      fun a=>mt (hq _).mp (mem_other.mp (ival_mem a))
    simpa only [dite_eq_right (h _)] using r _ ival sub_val_internal h
lemma DifRule.ifRule (rule:DifRule α P)
    (pull:∀ {x},P I (fun i=>i) x →
      ∀ (J:Obj.{u}) (r:J→I),IsInternal r→P J r (fun j=>x (r j))) :
    IfRule α (P I (fun i=>i)):=by
  intro p _ x y hp hx hy
  exact rule p (fun i _=>x i) (fun i _=>y i) hp
    (fun _ _ h _=>pull hx _ _ h) (fun _ _ h _=>pull hy _ _ h)
end
lemma split_of_ifRule {I:Obj.{u}} {α:Sort v}
    (P:∀ J:Obj.{u},(J→α)→Prop)
    (hi:IfRule (fun _=>α) (P I))
    (pull:∀ {J x},P J x → ∀ r:(Arr I J),P I (fun i=>x (r i)))
    (q:IPred I) {x:I→α}
    (l:P (ISub q) (fun a=>x (ival a))) (r:P (ISub (otherSide q)) (fun a=>x (ival a))) :
    P I x:=by
  classical
  have full {p:IPred I} (h:P (ISub p) (fun a=>x (ival a))) (e:∀ i,i∈p) :
      P I x:=by
    obtain ⟨r,er⟩:∃ r:Arr I (ISub p), ∀ i,ival (r i)=i:=by
      have d i:iid I i∈p:=e _
      obtain ⟨t,w⟩:=predicate_lift (iid I) d
      refine ⟨t,fun i => ?_⟩
      have ee:=congrFun w i
      rw [← ee,ival_isub,iid_apply]
    simpa only [er] using pull h r
  by_cases h:∀ i,i∈q
  · exact full l h
  by_cases g:∀ i,i∈otherSide q
  · exact full r g
  obtain ⟨a,b,ha,hb⟩ :
      ∃ a:Arr I (ISub q), ∃ b:Arr I (ISub (otherSide q)),
        (∀ i,i∈q→ival (a i)=i)∧(∀ i,i∉q→ival (b i)=i):=by
    have liftSide {p:IPred I} (z:I) (hz:z∈p) :
        ∃ a:Arr I (ISub p), ∀ i,i∈p→ival (a i)=i:=by
      obtain ⟨t,ht,et⟩:=switch_exists p (iid I) (iconst I z)
      have d i:t i∈p:=by
        by_cases e:i∈p
        · rwa [ht i e,iid_apply]
        · rwa [et i e,iconst_apply]
      obtain ⟨f,w⟩:=predicate_lift t d
      refine ⟨f,fun i hi => ?_⟩
      have ee:=congrFun w i
      rw [← ee,ival_isub,ht i hi,iid_apply]
    obtain ⟨j,hj⟩:=not_forall.mp g
    obtain ⟨k,hk⟩:=not_forall.mp h
    obtain ⟨a,ha⟩:=liftSide j (not_not.mp (mt mem_other.mpr hj))
    obtain ⟨b,hb⟩:=liftSide k (mem_other.mpr hk)
    exact ⟨a,b,ha,fun i e=>hb i (mem_other.mpr e)⟩
  have eq:(fun i=>if i∈q then x (ival (a i)) else x (ival (b i)))=x:=by
    funext i;split
    · exact congrArg x (ha i ‹_›)
    · exact congrArg x (hb i ‹_›)
  exact eq ▸ hi (fun i=>i∈q) _ _ ⟨q,fun _ => .rfl⟩ (pull l a) (pull r b)
end RichRules
open RichRules
universe u v
variable {I:Obj} {G:Scale}
lemma Reward.split (q:IPred I) {x:I→G.R}
    (l:Reward (fun a:ISub q=>x (ival a)))
    (r:Reward (fun a:ISub (otherSide q)=>x (ival a))):Reward x :=
  split_of_ifRule (fun _=>Reward)
    (fun _ _ _ _ hp ha hb=>Reward.ite ha hb hp)
    (fun h r=>Reward.pull h r (isInternal_arr r)) q l r
lemma Global.split (q:IPred I) {x:I→G.R}
    (l:Global (fun a:ISub q=>x (ival a)))
    (r:Global (fun a:ISub (otherSide q)=>x (ival a))):Global x :=
  split_of_ifRule (fun _=>Global)
    (fun _ _ _ _ hp ha hb=>Global.ite ha hb hp)
    (fun h r=>Global.pull h r (isInternal_arr r)) q l r
lemma Penalty.split (q:IPred I) {x:I→G.R}
    (l:Penalty (fun a:ISub q=>x (ival a)))
    (r:Penalty (fun a:ISub (otherSide q)=>x (ival a))):Penalty x :=
  Reward.split q l r
lemma TwoWay.split (q:IPred I) {x:I→G.R}
    (l:TwoWay (fun a:ISub q=>x (ival a)))
    (r:TwoWay (fun a:ISub (otherSide q)=>x (ival a))):TwoWay x :=
  ⟨.split q l.1 r.1,.split q l.2 r.2⟩
lemma Knotted.split {α:I→Sort u} (q:IPred I) {x:∀ i,α i}
    (l:Knotted (fun a:ISub q=>x (ival a)))
    (r:Knotted (fun a:ISub (otherSide q)=>x (ival a))):Knotted x :=
  OnKernel.split q l r
lemma IsInternal.split {M:Obj} (q:IPred I) {x:I→M}
    (l:IsInternal (fun a:ISub q=>x (ival a)))
    (r:IsInternal (fun a:ISub (otherSide q)=>x (ival a))):IsInternal x:=by
  refine split_of_ifRule (fun _=>IsInternal) ?_
    (fun h r=>IsInternal.comp h (isInternal_arr r)) q l r
  rintro p _ _ _ ⟨p',hp⟩ ⟨a,rfl⟩ ⟨b,rfl⟩
  classical
  obtain ⟨d,hd,ed⟩:=switch_exists p' a b
  refine ⟨d,funext fun i => ?_⟩
  by_cases e:p i
  · exact (if_pos e).trans (hd i ((hp i).mp e)).symm
  · exact (if_neg e).trans (ed i (mt (hp i).mpr e)).symm
lemma Boxed.split {D:I→Obj} (q:IPred I) {x:∀ i,D i}
    (l:Boxed (fun a:ISub q=>x (ival a)))
    (r:Boxed (fun a:ISub (otherSide q)=>x (ival a))):Boxed x :=
  IsInternal.split q l r
lemma IsPredicate.split (q:IPred I) {x:I→Prop}
    (l:IsPredicate (fun a:ISub q=>x (ival a)))
    (r:IsPredicate (fun a:ISub (otherSide q)=>x (ival a))):IsPredicate x :=
  (predicate_iff x).mpr
    (IsInternal.split q ((predicate_iff _).mp l) ((predicate_iff _).mp r))
section
lemma Reward.difRule:DifRule (fun _:I=>G.R) (fun _ _=>Reward) :=
  DifRule.of_split Reward.split
lemma Reward.ifRule:IfRule (fun _:I=>G.R) Reward :=
  (Reward.difRule (I:=I) (G:=G)).ifRule (fun h _ r hr=>h.pull r hr)
end
section
lemma Penalty.difRule:DifRule (fun _:I=>G.R) (fun _ _=>Penalty) :=
  DifRule.of_split Penalty.split
lemma Penalty.ifRule:IfRule (fun _:I=>G.R) Penalty :=
  (Penalty.difRule (I:=I) (G:=G)).ifRule (fun h _ r hr=>h.pull r hr)
end
section
lemma TwoWay.difRule:DifRule (fun _:I=>G.R) (fun _ _=>TwoWay) :=
  DifRule.of_split TwoWay.split
lemma TwoWay.ifRule:IfRule (fun _:I=>G.R) TwoWay :=
  (TwoWay.difRule (I:=I) (G:=G)).ifRule (fun h _ r hr=>h.pull r hr)
end
section
lemma Global.difRule:DifRule (fun _:I=>G.R) (fun _ _=>Global) :=
  DifRule.of_split Global.split
lemma Global.ifRule:IfRule (fun _:I=>G.R) Global :=
  (Global.difRule (I:=I) (G:=G)).ifRule (fun h _ r hr=>h.pull r hr)
end
section
lemma IsPredicate.difRule:DifRule (fun _:I=>Prop) (fun _ _=>IsPredicate) :=
  DifRule.of_split IsPredicate.split
lemma IsPredicate.ifRule:IfRule (fun _:I=>Prop) IsPredicate :=
  (IsPredicate.difRule (I:=I)).ifRule (fun h _ _ hr=>h.pull hr)
end
section
variable {D:I→Obj}
lemma Boxed.difRule:DifRule (fun i=>(D i).El) (fun _ _=>Boxed) :=
  DifRule.of_split Boxed.split
lemma Boxed.ifRule:IfRule (fun i=>(D i).El) Boxed :=
  (Boxed.difRule (D:=D)).ifRule (fun h _ _ hr=>h.pull hr)
end
section
variable {α:I→Sort u}
lemma Knotted.difRule:DifRule α (fun _ _=>Knotted) :=
  DifRule.of_split Knotted.split
lemma Knotted.ifRule:IfRule α Knotted :=
  (Knotted.difRule (α:=α)).ifRule (fun h _ r hr=>h.pull r hr)
end
section
variable {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
lemma Petit.difRule:DifRule α (fun _ _=>Petit) :=
  DifRule.of_split Petit.split
lemma Petit.ifRule:IfRule α Petit :=
  (Petit.difRule (α:=α)).ifRule (fun h _ r hr=>h.pull r hr)
end
section
variable {I:Obj.{3}} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
  {U:RSpace} [∀ i,RLaw (α i) U]
lemma Richly.difRule:DifRule α (fun _ _=>Richly) :=
  DifRule.of_split (fun q=>Richly.split q)
lemma Richly.ifRule:IfRule α Richly :=
  (Richly.difRule (α:=α)).ifRule (fun h _ r hr=>h.pull r hr)
end
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
open Oracle HMeasure
variable {G:Scale} {I J:Obj} {f:I→J→G.R}
open Filter ShelfModel Transfer
lemma internal_heval_pair (m:Arr I (HMeasure J)) (r:Arr (ProdObj I J) (fixed ℝ)) :
    IsInternal (fun i=>heval (m i) (fun k=>r (ipair i k))):=by
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨u,M,hm⟩:=(rep_arr a (rep_hMeasure b)).exists_rep m
  obtain ⟨v,R,hr⟩:=(rep_arr (rep_prod (a.reidx u) (b.reidx u)) (rep_std _ ℝ)).exists_rep r
  have a:=(a.reidx u).reidx v
  have b:=(b.reidx u).reidx v
  obtain ⟨t,ht⟩:=(rep_arr a (rep_std _ ℝ)).exists_represented
    (fun n i=>(M (v n) i).eval (fun k=>R n (i,k)))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩:=a.exists_rep i
  have e:=rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) ((hm.reidx v).reidx z) hx
  refine (rep_heval (b.reidx z) e _ (fun n k=>R (z n) (X n,k)) ?_).unique
    (rep_ieval (a.reidx z) (rep_std _ ℝ) (ht.reidx z) hx)
  intro k p K hk
  have g:=(a.reidx z).reidx p
  have h:=(b.reidx z).reidx p
  exact rep_ieval (rep_prod g h) (rep_std _ ℝ) ((hr.reidx z).reidx p) (rep_ipair g h (hx.reidx p) hk)
lemma curry_arrow {C:Obj} (m:Arr (ProdObj I J) C) :
    ∃ n:Arr I (Arr J C), ∀ i j,n i j=m (ipair i j):=by
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨w,Y,c⟩:=(rep_std j (Type _)).exists_rep C
  obtain ⟨u,M,h⟩:=(rep_arr (rep_prod (a.reidx w) (b.reidx w)) c).exists_rep m
  have a:=(a.reidx w).reidx u
  have b:=(b.reidx w).reidx u
  have c:=c.reidx u
  obtain ⟨n,t⟩:=(rep_arr a (rep_arr b c)).exists_represented (fun i x y=>M i (x,y))
  refine ⟨n,fun i k => ?_⟩
  obtain ⟨p,X,hx⟩:=a.exists_rep i
  obtain ⟨v,Z,hz⟩:=(b.reidx p).exists_rep k
  have a:=(a.reidx p).reidx v
  have b:=(b.reidx p).reidx v
  have c:=(c.reidx p).reidx v
  exact (rep_ieval b c (rep_ieval a (rep_arr b c) ((t.reidx p).reidx v) (hx.reidx v)) hz).unique
    (rep_ieval (rep_prod a b) c ((h.reidx p).reidx v) (rep_ipair a b (hx.reidx v) hz))
lemma internal_mix (m:Arr I (HMeasure J)) (r:Arr I (Arr J Menu)) :
    IsInternal (fun i=>Oracle.mix (m i) (r i)):=by
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨u,M,hm⟩:=(rep_arr a (rep_hMeasure b)).exists_rep m
  obtain ⟨v,R,hr⟩:=(rep_arr (a.reidx u) (rep_arr (b.reidx u) (rep_menu _))).exists_rep r
  have a:=(a.reidx u).reidx v
  have b:=(b.reidx u).reidx v
  obtain ⟨t,ht⟩:=(rep_arr a (rep_menu _)).exists_represented
    (fun n i=>mixStd (M (v n) i) (R n i))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩:=a.exists_rep i
  have e:=rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) ((hm.reidx v).reidx z) hx
  have d:=rep_ieval (a.reidx z) (rep_arr (b.reidx z) (rep_menu _)) (hr.reidx z) hx
  exact (mix_rep (b.reidx z) e d).unique (rep_ieval (a.reidx z) (rep_menu _) (ht.reidx z) hx)
lemma internal_prob_measure (p:Arr I (HDist J)) :
    IsInternal (fun i=>HDist.measure (p i)):=by
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨u,M,hm⟩:=(rep_arr a (rep_hDist b)).exists_rep p
  have a:=a.reidx u
  have b:=b.reidx u
  obtain ⟨t,ht⟩:=(rep_arr a (rep_hMeasure b)).exists_represented (fun i x=>(M i x).toFMeasure)
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩:=a.exists_rep i
  exact (HDist.rep_measure (b.reidx z) (rep_ieval (a.reidx z) (rep_hDist (b.reidx z)) (hm.reidx z) hx)).unique
    (rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) (ht.reidx z) hx)
lemma internal_count_measure (p:Arr I (HFinset J)) :
    IsInternal (fun i=>HMeasure.count (p i)):=by
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨u,M,hm⟩:=(rep_arr a (rep_hFinset b)).exists_rep p
  have a:=a.reidx u
  have b:=b.reidx u
  obtain ⟨t,ht⟩:=(rep_arr a (rep_hMeasure b)).exists_represented (fun i x=>FMeasure.count (M i x))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩:=a.exists_rep i
  exact (HMeasure.rep_count (b.reidx z) (rep_ieval (a.reidx z) (rep_hFinset (b.reidx z)) (hm.reidx z) hx)).unique
    (rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) (ht.reidx z) hx)
lemma Global.reval {μ:I→HMeasure J}
    [∀ i,G.ModMass (μ i)] [∀ i,SlimSupport (μ i)]
    (hf:Global (fun z:(ProdObj I J)=>f (ifst z) (isnd z)))
    (hμ:IsInternal μ:=by assumption) :
    Global (fun i=>reval (μ i) (f i)):=by
  obtain ⟨μ,rfl⟩:=hμ
  obtain ⟨r,hr⟩:=hf
  refine of_approx (fun i=>heval (μ i) (fun j=>r (ipair i j))) (fun i => ?_) (internal_heval_pair μ r)
  exact reval_approx _ (legal_fun fun _ _ z=>(legal_ieval_const r).map ((legal_ipair.app (legal_auto i)).map z)) (fun j=>by simpa using hr (ipair i j))
lemma Reward.reval {μ:I→HMeasure J}
    [∀ i,G.ModMass (μ i)] [∀ i,SlimSupport (μ i)]
    (hf:Reward (fun z:(ProdObj I J)=>f (ifst z) (isnd z)))
    (hμ:IsInternal μ:=by assumption) :
    Reward (fun i=>reval (μ i) (f i)):=by
  obtain ⟨μ,rfl⟩:=hμ
  obtain ⟨S,m,o⟩:=hf
  obtain ⟨n,en⟩:∃ n:(Arr I (Arr J Menu)), ∀ i j,n i j=m (ipair i j):=curry_arrow m
  refine of_menus S (fun i=>Oracle.mix (μ i) (n i)) (fun i=>offers_mix _ (fun j _ => ?_)) (internal_mix μ n)
  rw [en]
  simpa using o (ipair i j)
lemma Global.rexpect {P:I→HDist J}
    [∀ i,SlimSupport (HDist.measure (P i))]
    (hf:Global (fun z:(ProdObj I J)=>f (ifst z) (isnd z)))
    (hP:IsInternal P:=by assumption) :
    Global (fun i=>rexpect (P i) (f i)):=by
  obtain ⟨P,rfl⟩:=hP
  exact .reval hf (internal_prob_measure P)
lemma Global.sumOn {s:I→HFinset J} [∀ i,G.Light (s i)]
    (hf:Global (fun z:(ProdObj I J)=>f (ifst z) (isnd z)))
    (hs:IsInternal s:=by assumption) :
    Global (fun i=>G.sumOn (s i) (f i)):=by
  obtain ⟨s,rfl⟩:=hs
  have:∀ i,SlimSupport (count (s i)):=fun i=>G.count_slim (s i)
  exact .reval hf (internal_count_measure s)
lemma Global.sum [G.Small J]
    (hf:Global (fun z:(ProdObj I J)=>f (ifst z) (isnd z))) :
    Global (fun i=>G.sum (f i)) :=
  have:=G.small_hFinite J
  .sumOn hf ⟨iconst I (HFinset.univ J),funext fun i=>(iconst_apply _ _).symm⟩
lemma Reward.rexpect {P:I→HDist J}
    [∀ i,SlimSupport (HDist.measure (P i))]
    (hf:Reward (fun z:(ProdObj I J)=>f (ifst z) (isnd z)))
    (hP:IsInternal P:=by assumption) :
    Reward (fun i=>rexpect (P i) (f i)):=by
  obtain ⟨P,rfl⟩:=hP
  exact .reval hf (internal_prob_measure P)
lemma Reward.sumOn {s:I→HFinset J} [∀ i,G.Light (s i)]
    (hf:Reward (fun z:(ProdObj I J)=>f (ifst z) (isnd z)))
    (hs:IsInternal s:=by assumption) :
    Reward (fun i=>G.sumOn (s i) (f i)):=by
  obtain ⟨s,rfl⟩:=hs
  have:∀ i,SlimSupport (count (s i)):=fun i=>G.count_slim (s i)
  exact .reval hf (internal_count_measure s)
lemma Reward.sum [G.Small J]
    (hf:Reward (fun z:(ProdObj I J)=>f (ifst z) (isnd z))) :
    Reward (fun i=>G.sum (f i)) :=
  have:=G.small_hFinite J
  .sumOn hf ⟨iconst I (HFinset.univ J),funext fun i=>(iconst_apply _ _).symm⟩
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {I:Obj.{u}}
variable {D:I→Obj.{v}}
lemma IsInternal.boxed_slot_pullback (h:IsInternal D)
    {J:Obj} {r:J→Extend D} (hr:IsInternal r) :
    Boxed (fun j=>h.slot (r j)) :=
  h.boxed_slot.pull hr
lemma IsInternal.index_pullback (h:IsInternal D)
    {J:Obj} {r:J→Extend D} (hr:IsInternal r) :
    IsInternal (fun j=>Extend.index (D:=D) (r j)) :=
  h.index_internal.comp hr
open Filter ShelfModel Transfer
lemma extend_rep {j:Stage} {A:Sample→Type u} (a:Rep j I A)
    {d:Arr I (fixed (Type v))} {T:∀ n,A n→Type v} (hd:Rep j d T) :
    Rep j (Extend (fun i=>d i)) (fun n=>Sigma (T n)):=by
  unfold Extend
  rw [opack_arr]
  exact rep_sigma a hd
lemma pair_extend_rep {j:Stage} {A:Sample→Type u} (a:Rep j I A)
    {d:Arr I (fixed (Type v))} {T:∀ n,A n→Type v} (hd:Rep j d T)
    {i:I} {X:∀ n,A n} (hi:Rep j i X)
    {k:d i} {K:∀ n,T n (X n)} (hk:Rep j k K) :
    Rep j ((isInternal_arr d).pair i k) (fun n=>(⟨X n,K n⟩:Sigma (T n))):=by
  have hd':Rep j (opack (fun i=>d i)) T:=by rw [opack_arr];exact hd
  exact rep_smk a hd' hi
    (rep_itransport (rep_ieval a (rep_std _ (Type v)) hd hi)
      (rep_ieval a (rep_std _ (Type v)) hd' hi) ((isInternal_arr d).opack_apply i).symm
      (fun _=>rfl) hk)
namespace Boxed
variable {E:I→Obj.{w}}
variable {f:∀ i,D i→E i}
lemma packed_exists (hD:IsInternal D) (hE:IsInternal E)
    (hf:Boxed (fun p:Extend D=>f (Extend.index p) (hD.slot p))) :
    ∃ g:∀ i,Arr (D i) (E i),Boxed g ∧ ∀ i k,g i k=f i k:=by
  obtain ⟨D,rfl⟩:=hD
  obtain ⟨E,rfl⟩:=hE
  let h:=isInternal_arr D
  obtain ⟨a,ea⟩:=hf
  have ea' (i) (k:ieval D i):a (h.pair i k)=ibox (f i k) :=
    (congrFun ea _).symm.trans (h.apply_pair (fun i k=>ibox (f i k)) i k)
  have m:∀ i k, ∃ x:ieval E i,a (h.pair i k)=ibox x:=fun i k=>⟨_,ea' i k⟩
  obtain ⟨b,hb⟩:∃ b:(Arr I Dyn), ∀ i, ∃ g:Arr (ieval D i) (ieval E i),
      ibox g=b i ∧ ∀ k,a (h.pair i k)=ibox (g k):=by
    obtain ⟨j,A,t⟩:=exists_rep_hy I
    obtain ⟨p,U,hU⟩:=(rep_arr t (rep_std _ (Type v))).exists_rep D
    obtain ⟨r,V,hV⟩:=(rep_arr (t.reidx p) (rep_std _ (Type w))).exists_rep E
    have t:=(t.reidx p).reidx r
    have d:=hU.reidx r
    obtain ⟨z,B,hB⟩:=(rep_arr (extend_rep t d) (rep_std _ GermKit.D.{w})).exists_rep a
    have t:=t.reidx z
    have d:=d.reidx z
    have e:=hV.reidx z
    have valid:=(tr_all I _ (fun i=>∀ k, ∃ x:ieval E i,a (h.pair i k)=ibox x)
      (fun n i=>∀ k, ∃ x:V (z n) i,B n ⟨i,k⟩=GermKit.D.mk _ x) t (by
      intro i u X hi
      have t:=t.reidx u
      have d:=d.reidx u
      have v:=rep_ieval t (rep_std _ (Type w)) (e.reidx u) hi
      refine tr_all _ _ _ _ (rep_ieval t (rep_std _ (Type v)) d hi) ?_
      intro k b K hk
      refine tr_ex _ _ _ _ (v.reidx b) ?_
      intro x c Y hx
      have t:=(t.reidx b).reidx c
      have d:=(d.reidx b).reidx c
      exact (rep_ieval (extend_rep t d) (rep_std _ GermKit.D.{w})
        (((hB.reidx u).reidx b).reidx c)
        (pair_extend_rep t d ((hi.reidx b).reidx c) (hk.reidx c))).eq_iff
          (rep_ibox ((v.reidx b).reidx c) hx))).mp m
    obtain ⟨w',_,good⟩:=reindex_of_eventually valid
    choose W hW using good
    have t:=t.reidx w'
    have d:=d.reidx w'
    have e:=e.reidx w'
    obtain ⟨b,hb⟩:=(rep_arr t (rep_std _ GermKit.D.{max v w})).exists_represented
      (fun n i=>GermKit.D.mk _ (W n i))
    refine ⟨b,fun i => ?_⟩
    obtain ⟨q,X,hi⟩:=t.exists_rep i
    have di:=rep_ieval (t.reidx q) (rep_std _ (Type v)) (d.reidx q) hi
    have ei:=rep_ieval (t.reidx q) (rep_std _ (Type w)) (e.reidx q) hi
    obtain ⟨g,hg⟩:=(rep_arr di ei).exists_represented (fun n=>W (q n) (X n))
    refine ⟨g,(rep_ibox (rep_arr di ei) hg).unique
      (rep_ieval (t.reidx q) (rep_std _ GermKit.D.{max v w}) (hb.reidx q) hi),?_⟩
    intro k
    obtain ⟨l,K,hk⟩:=di.exists_rep k
    have t:=(t.reidx q).reidx l
    have d:=(d.reidx q).reidx l
    apply ((rep_ieval (extend_rep t d) (rep_std _ GermKit.D.{w})
      (((hB.reidx w').reidx q).reidx l) (pair_extend_rep t d (hi.reidx l) hk)).eq_iff
      (rep_ibox (ei.reidx l) (rep_ieval (di.reidx l) (ei.reidx l) (hg.reidx l) hk))).mpr
    exact Eventually.of_forall fun _=>hW _ _ _
  choose g box spec using hb
  exact ⟨g,⟨b,funext box⟩,fun i k=>ibox_inj ((spec i k).symm.trans (ea' i k))⟩
lemma pack (hD:IsInternal D) (hE:IsInternal E)
    (hf:Boxed (fun p:Extend D=>f (Extend.index p) (hD.slot p))) :
    Boxed (fun i=>ipack (f i)):=by
  obtain ⟨g,hg,e⟩:=packed_exists hD hE hf
  convert hg using 1
  exact funext fun i=>by rw [← funext (e i)];exact opack_arr ..
lemma packed (hD:IsInternal D) (hE:IsInternal E)
    (hf:∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
      ∀ k:∀ j,D (r j),Boxed k→Boxed (fun j=>f (r j) (k j))) :
    Boxed (fun i=>ipack (f i)) :=
  pack hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)
lemma opacked (hD:IsInternal D) (hE:IsInternal E)
    (hf:∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
      ∀ k:∀ j,D (r j),Boxed k→Boxed (fun j=>f (r j) (k j))) :
    Boxed (fun i=>opack (f i)) :=
  packed hD hE hf
lemma opackedOn (hD:IsInternal D) (hE:IsInternal E)
    (p:∀ i,IPred (D i))
    (hf:∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
      ∀ k:∀ j,D (r j),Boxed k→Boxed (fun j=>f (r j) (k j))) :
    Boxed (fun i=>opackOn (p i) (f i)):=by
  obtain ⟨g,hg,e⟩:=packed_exists hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)
  convert hg using 1
  exact funext fun i=>by
    rw [← funext (e i),opackOn,ite_eq_left (isInternal_arr _)]
    exact opack_arr ..
lemma eq_pred {x y:∀ i,D i} (hx:Boxed x) (hy:Boxed y) :
    IsPredicate (fun i=>x i=y i):=by
  obtain ⟨x',hx⟩:=hx
  obtain ⟨y',hy⟩:=hy
  have e:(fun i=>x i=y i)=fun i=>x' i=y' i :=
    funext fun i=>by
      rw [← congrFun hx i, ← congrFun hy i]
      exact propext ⟨congrArg _,ibox_inj⟩
  rw [e]
  exact internal_equality (isInternal_arr x') (isInternal_arr y')
end Boxed
namespace IsPredicate
variable {p q:I→Prop}
lemma unary (hp:IsPredicate p) (f:Prop→Prop) :
    IsPredicate (fun i=>f (p i)) :=
  Petit.predicate ⟨legal_fun fun _ _ h=>(legal_truth_unary f).map (hp.legal.map h),
    hp.petit.small.mp fun _ _ e=>heq_of_eq (congrArg f (eq_of_heq e))⟩
lemma binary (hp:IsPredicate p) (hq:IsPredicate q) (f:Prop→Prop→Prop) :
    IsPredicate (fun i=>f (p i) (q i)) :=
  Petit.predicate ⟨legal_fun fun _ _ h=>((legal_truth_binary f).map (hp.legal.map h)).app (hq.legal.map h),
    (hp.petit.small.and hq.petit.small).mp fun _ _ e =>
      heq_of_eq (congrArg₂ f (eq_of_heq e.1) (eq_of_heq e.2))⟩
lemma neg (hp:IsPredicate p):IsPredicate (fun i=>¬ p i):=hp.unary _
lemma and (hp:IsPredicate p) (hq:IsPredicate q) :
    IsPredicate (fun i=>p i∧q i):=hp.binary hq _
lemma or (hp:IsPredicate p) (hq:IsPredicate q) :
    IsPredicate (fun i=>p i∨q i):=hp.binary hq _
lemma iff (hp:IsPredicate p) (hq:IsPredicate q) :
    IsPredicate (fun i=>p i↔q i):=hp.binary hq _
lemma imp (hp:IsPredicate p) (hq:IsPredicate q) :
    IsPredicate (fun i=>p i→q i):=hp.binary hq (fun a b=>a→b)
variable {p:∀ i,D i→Prop}
lemma exists_ (hD:IsInternal D)
    (h:∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
      ∀ k:∀ j,D (r j),Boxed k→IsPredicate (fun j=>p (r j) (k j))) :
    IsPredicate (fun i=>∃ k,p i k):=by
  obtain ⟨D,rfl⟩:=hD
  let hD:=isInternal_arr D
  obtain ⟨q,e⟩:=h _ _ hD.index_internal _ hD.boxed_slot
  have eq:p=fun i k=>hD.pair i k∈q :=
    funext fun i=>funext fun k =>
      (hD.apply_pair p i k).symm.trans (propext (e _))
  rw [eq]
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨r,T,d⟩:=(rep_arr a (rep_std _ (Type v))).exists_rep D
  obtain ⟨u,Q,t⟩:=(rep_arr (extend_rep (a.reidx r) d) (rep_std _ Prop)).exists_rep q
  have a:=(a.reidx r).reidx u
  have d:=d.reidx u
  obtain ⟨w,s⟩:=(rep_arr a (rep_std _ Prop)).exists_represented
    (fun n i=>∃ k,Q n ⟨i,k⟩)
  refine ⟨w,fun i => ?_⟩
  obtain ⟨z,X,hx⟩:=a.exists_rep i
  refine Iff.trans ?_ (rep_truth (rep_ieval (a.reidx z) (rep_std _ Prop) (s.reidx z) hx)).symm
  refine tr_ex _ _ _ _ (rep_ieval (a.reidx z) (rep_std _ (Type v)) (d.reidx z) hx) ?_
  intro k b Y hy
  have a:=(a.reidx z).reidx b
  have d:=(d.reidx z).reidx b
  exact rep_truth (rep_ieval (extend_rep a d) (rep_std _ Prop) ((t.reidx z).reidx b)
    (pair_extend_rep a d (hx.reidx b) hy))
lemma forall_ (hD:IsInternal D)
    (h:∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
      ∀ k:∀ j,D (r j),Boxed k→IsPredicate (fun j=>p (r j) (k j))) :
    IsPredicate (fun i=>∀ k,p i k):=by
  simpa using (exists_ (p:=fun i k=>¬p i k) hD
    (fun _ _ hr _ hk=>(h _ _ hr _ hk).neg)).neg
end IsPredicate
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
open Growth Oracle HMeasure
variable {G:Scale} {I:Obj.{u}} {D:I→Obj.{v}} {f:∀ i,D i→G.R}
variable {μ:∀ i,HMeasure (D i)} [∀ i,G.ModMass (μ i)] [∀ i,SlimSupport (μ i)]
def UnderBox (D:I→Obj.{v}) (f:∀ i,D i→G.R)
    (P:∀ J:Obj.{max u v},(J→G.R)→Prop) :=
  ∀ (J:Obj.{max u v}) (r:J→I),IsInternal r →
    ∀ k:∀ j,D (r j),Boxed k→P J (fun j=>f (r j) (k j))
lemma UnderBox.onExtend {P} (hf:UnderBox D f P)
    (h:IsInternal D):P _ (fun p:Extend D=>f (Extend.index p) (h.slot p)) :=
  hf _ _ h.index_internal _ h.boxed_slot
namespace RichRules
open ShelfModel Transfer Filter
lemma prove_internal {j:Stage} {A:Sample→Type u} {B:Sample→Type v}
    {J:Obj.{v}} {g:I→J} (a:Rep j I A) (b:Rep j J B) (H:∀ n,A n→B n)
    (p:∀ (i:I) (z:Reidx j) (X:∀ n,A (z n)),Rep z.stage i X →
      Rep z.stage (g i) (fun n=>H (z n) (X n))):IsInternal g:=by
  obtain ⟨d,e⟩:=(rep_arr a b).exists_represented H
  refine ⟨d,funext fun i => ?_⟩
  obtain ⟨z,X,h⟩:=a.exists_rep i
  exact (p i z X h).unique (rep_ieval (a.reidx z) (b.reidx z) (e.reidx z) h)
lemma sec_rep {j:Stage} {A:Sample→Type u} {T:∀ n,A n→Type v}
    {c:ISections D} {C:∀ n, ∀ i,T n i} {i:I} {X:∀ n,A n}
    (b:IsInternal D) (a:Rep j I A) (d:Rep j (opack D) T) (hd:Rep j (D i) (fun n=>T n (X n)))
    (t:Rep j c C) (hi:Rep j i X):Rep j (b.sec c i) (fun n=>C n (X n)) :=
  rep_itransport (rep_ieval a (rep_std _ (Type v)) d hi) hd (b.opack_apply i)
    (fun _=>rfl) (rep_deval a d t hi)
lemma pair_at (h:IsInternal D) (i:I):IsInternal (h.pair i) :=
  h.pair_internal (f:=fun _:D i=>i)
    ⟨iconst _ i,funext fun _=>(iconst_apply _ _).symm⟩
    (k:=fun k=>k) IsInternal.id.boxed
lemma heval_section (d:Arr I (fixed (Type v)))
    (b:IsInternal (fun i=>HMeasure (ieval d i))) (c:ISections (fun i=>HMeasure (ieval d i)))
    (g:Arr (Extend (fun i=>d i)) (fixed ℝ)) :
    IsInternal (fun i=>heval (b.sec c i) (fun k=>g ((isInternal_arr d).pair i k))):=by
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨p,T,h⟩:=(rep_arr a (rep_std _ (Type v))).exists_rep d
  obtain ⟨w,F,r⟩:=(rep_arr (extend_rep (a.reidx p) h) (rep_std _ ℝ)).exists_rep g
  have a:=(a.reidx p).reidx w
  have h:=h.reidx w
  have u:=opack_rep I (fixed (Type v)) (fun i=>HMeasure (ieval d i)) _ _
    (fun n i=>FMeasure (T (w n) i)) a (rep_std _ (Type v))
    (fun _ z _ hi=>rep_hMeasure (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩:=(rep_darr a u).exists_rep c
  have a:=a.reidx q
  have h:=h.reidx q
  refine prove_internal a (rep_std _ ℝ) (fun n i=>(C n i).eval (fun k=>F (q n) ⟨i,k⟩)) ?_
  intro i z X hx
  have a:=a.reidx z
  have h:=h.reidx z
  have l:=rep_ieval a (rep_std _ (Type v)) h hx
  have m:=sec_rep b a ((u.reidx q).reidx z) (rep_hMeasure l) (t.reidx z) hx
  refine rep_heval l m _ (fun n k=>F (q (z n)) ⟨X n,k⟩) ?_
  intro k y K hk
  exact rep_ieval (extend_rep (a.reidx y) (h.reidx y)) (rep_std _ ℝ) (((r.reidx q).reidx z).reidx y)
    (pair_extend_rep (a.reidx y) (h.reidx y) (hx.reidx y) hk)
lemma mix_section (d:Arr I (fixed (Type v)))
    (b:IsInternal (fun i=>HMeasure (ieval d i))) (c:ISections (fun i=>HMeasure (ieval d i)))
    (g:Arr (Extend (fun i=>d i)) (Menu)) :
    IsInternal (fun i=>mix (b.sec c i) (opack (fun k=>g ((isInternal_arr d).pair i k)))):=by
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨p,T,h⟩:=(rep_arr a (rep_std _ (Type v))).exists_rep d
  obtain ⟨w,F,r⟩:=(rep_arr (extend_rep (a.reidx p) h) (rep_menu _)).exists_rep g
  have a:=(a.reidx p).reidx w
  have h:=h.reidx w
  have u:=opack_rep I (fixed (Type v)) (fun i=>HMeasure (ieval d i)) _ _
    (fun n i=>FMeasure (T (w n) i)) a (rep_std _ (Type v))
    (fun _ z _ hi=>rep_hMeasure (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩:=(rep_darr a u).exists_rep c
  have a:=a.reidx q
  have h:=h.reidx q
  refine prove_internal a (rep_menu _) (fun n i=>mixStd (C n i) (fun k=>F (q n) ⟨i,k⟩)) ?_
  intro i z X hx
  have a:=a.reidx z
  have h:=h.reidx z
  have l:=rep_ieval a (rep_std _ (Type v)) h hx
  have m:=sec_rep b a ((u.reidx q).reidx z) (rep_hMeasure l) (t.reidx z) hx
  refine mix_rep l m (opack_rep _ _ _ _ _ (fun n k=>F (q (z n)) ⟨X n,k⟩) l (rep_menu _) ?_)
  intro k y K hk
  exact rep_ieval (extend_rep (a.reidx y) (h.reidx y)) (rep_menu _) (((r.reidx q).reidx z).reidx y)
    (pair_extend_rep (a.reidx y) (h.reidx y) (hx.reidx y) hk)
lemma reval_global (hD:IsInternal D) (hμ:Boxed μ)
    (hf:UnderBox D f (fun _=>Global)) :
    Global (fun i=>reval (μ i) (f i)):=by
  obtain ⟨D,rfl⟩:=hD
  obtain ⟨c,u,rfl⟩:=hμ.sections
  let hD:=isInternal_arr D
  obtain ⟨r,hr⟩:=hf.onExtend hD
  refine Global.of_approx (fun i=>heval (u.sec c i) (fun k=>r (hD.pair i k)))
    (fun i=>reval_approx _ ((isInternal_arr r).comp (pair_at hD i)).legal (fun k => ?_))
    (heval_section D u c r)
  simpa only [hD.apply_pair f] using hr (hD.pair i k)
lemma reval_reward (hD:IsInternal D) (hμ:Boxed μ)
    (hf:UnderBox D f (fun _=>Reward)) :
    Reward (fun i=>reval (μ i) (f i)):=by
  obtain ⟨D,rfl⟩:=hD
  obtain ⟨c,u,rfl⟩:=hμ.sections
  let hD:=isInternal_arr D
  obtain ⟨S,m,o⟩:=hf.onExtend hD
  refine Reward.of_menus S (fun i=>mix (u.sec c i) (opack (fun k=>m (hD.pair i k))))
    (fun i=>offers_mix _ (fun k _ => ?_)) (mix_section D u c m)
  have e:opack (fun j=>m (hD.pair i j)) k=m (hD.pair i k) :=
    ((isInternal_arr m).comp (pair_at hD i)).opack_apply k
  simpa only [e,hD.apply_pair f] using o (hD.pair i k)
lemma reval_penalty (hD:IsInternal D) (hμ:Boxed μ)
    (hf:UnderBox D f (fun _=>Penalty)) :
    Penalty (fun i=>reval (μ i) (f i)):=by
  refine (reval_reward (f:=fun i k => -f i k) hD hμ hf).congr (fun i => ?_)
  have p:Penalty (f i):=by
    simpa only [hD.apply_pair f] using
      (hf.onExtend hD).pull (hD.pair i) (pair_at hD i)
  simpa using reval_sub (μ i) (f:=fun _=>0) (legal_fun fun W _ _=>legal_auto _ W) p.legal
lemma reval_twoway (hD:IsInternal D) (hμ:Boxed μ)
    (hf:UnderBox D f (fun _=>TwoWay)) :
    TwoWay (fun i=>reval (μ i) (f i)):=by
  exact ⟨reval_reward hD hμ (fun J r e k h=>(hf J r e k h).1),
    reval_penalty hD hμ (fun J r e k h=>(hf J r e k h).2)⟩
variable {P:∀ i,HDist (D i)} {s:∀ i,HFinset (D i)}
lemma measure_boxed (hD:IsInternal D) (hP:Boxed P) :
    Boxed (fun i=>HDist.measure (P i)):=by
  obtain ⟨d,rfl⟩:=hD
  obtain ⟨c,b,rfl⟩:=hP.sections
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨p,T,h⟩:=(rep_arr a (rep_std _ (Type v))).exists_rep d
  have a:=a.reidx p
  have u:=opack_rep I (fixed (Type v)) (fun i=>HDist (ieval d i)) _ _
    (fun n i=>FProb (T n i)) a (rep_std _ (Type v))
    (fun _ z _ hi=>rep_hDist (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩:=(rep_darr a u).exists_rep c
  have a:=a.reidx q
  have h:=h.reidx q
  unfold Boxed
  refine prove_internal a (rep_std _ GermKit.D.{v})
    (fun n i=>GermKit.D.mk _ ((C n i).toFMeasure)) ?_
  intro i z X hx
  have a:=a.reidx z
  have l:=rep_ieval a (rep_std _ (Type v)) (h.reidx z) hx
  have m:=sec_rep b a ((u.reidx q).reidx z) (rep_hDist l) (t.reidx z) hx
  exact rep_ibox (rep_hMeasure l) (HDist.rep_measure l m)
lemma count_boxed (hD:IsInternal D) (hs:Boxed s) :
    Boxed (fun i=>count (s i)):=by
  obtain ⟨d,rfl⟩:=hD
  obtain ⟨c,b,rfl⟩:=hs.sections
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨p,T,h⟩:=(rep_arr a (rep_std _ (Type v))).exists_rep d
  have a:=a.reidx p
  have u:=opack_rep I (fixed (Type v)) (fun i=>HFinset (ieval d i)) _ _
    (fun n i=>Finset (T n i)) a (rep_std _ (Type v))
    (fun _ z _ hi=>rep_hFinset (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩:=(rep_darr a u).exists_rep c
  have a:=a.reidx q
  have h:=h.reidx q
  unfold Boxed
  refine prove_internal a (rep_std _ GermKit.D.{v})
    (fun n i=>GermKit.D.mk _ (FMeasure.count (C n i))) ?_
  intro i z X hx
  have a:=a.reidx z
  have l:=rep_ieval a (rep_std _ (Type v)) (h.reidx z) hx
  have m:=sec_rep b a ((u.reidx q).reidx z) (rep_hFinset l) (t.reidx z) hx
  exact rep_ibox (rep_hMeasure l) (rep_count l m)
lemma univ_boxed [∀ i,HFinite (D i)] (hD:IsInternal D) :
    Boxed (fun i=>HFinset.univ (D i)):=by
  obtain ⟨d,rfl⟩:=hD
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨p,T,h⟩:=(rep_arr a (rep_std _ (Type v))).exists_rep d
  have a:=a.reidx p
  have e:=(tr_all I _ (fun i=>IsHFinite (ieval d i)) (fun n i=>Finite (T n i)) a
    (fun _ z _ hi=>rep_finite (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))).mp
      (fun i=>(inferInstance:HFinite (ieval d i)).out)
  obtain ⟨q,_,w⟩:=reindex_of_eventually e
  have a:=a.reidx q
  have h:=h.reidx q
  unfold Boxed
  refine prove_internal a (rep_std _ GermKit.D.{v})
    (fun n i => letI := w n i
                letI:=Fintype.ofFinite (T (q n) i)
                GermKit.D.mk _ (Finset.univ:Finset (T (q n) i))) ?_
  intro i z X hx
  have l:=rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hx
  exact rep_ibox (rep_hFinset l) (HFinset.rep_allS l (inferInstance:HFinite (ieval d i)).out
    (fun n=>w (z n) (X n)))
lemma rexpect_global [∀ i,SlimSupport (HDist.measure (P i))]
    (hD:IsInternal D) (hP:Boxed P)
    (hf:UnderBox D f (fun _=>Global)) :
    Global (fun i=>rexpect (P i) (f i)) :=
  reval_global hD (measure_boxed hD hP) hf
lemma sumOn_global [∀ i,G.Light (s i)]
    (hD:IsInternal D) (hs:Boxed s)
    (hf:UnderBox D f (fun _=>Global)) :
    Global (fun i=>G.sumOn (s i) (f i)) :=
  have:∀ i,SlimSupport (count (s i)):=fun i=>G.count_slim (s i)
  reval_global hD (count_boxed hD hs) hf
lemma sum_global [∀ i,G.Small (D i)]
    (hD:IsInternal D)
    (hf:UnderBox D f (fun _=>Global)) :
    Global (fun i=>G.sum (f i)) :=
  have:∀ i,HFinite (D i):=fun _=>G.small_hFinite _
  sumOn_global hD (univ_boxed hD) hf
lemma rexpect_reward [∀ i,SlimSupport (HDist.measure (P i))]
    (hD:IsInternal D) (hP:Boxed P)
    (hf:UnderBox D f (fun _=>Reward)) :
    Reward (fun i=>rexpect (P i) (f i)) :=
  reval_reward hD (measure_boxed hD hP) hf
lemma sumOn_reward [∀ i,G.Light (s i)]
    (hD:IsInternal D) (hs:Boxed s)
    (hf:UnderBox D f (fun _=>Reward)) :
    Reward (fun i=>G.sumOn (s i) (f i)) :=
  have:∀ i,SlimSupport (count (s i)):=fun i=>G.count_slim (s i)
  reval_reward hD (count_boxed hD hs) hf
lemma sum_reward [∀ i,G.Small (D i)]
    (hD:IsInternal D)
    (hf:UnderBox D f (fun _=>Reward)) :
    Reward (fun i=>G.sum (f i)) :=
  have:∀ i,HFinite (D i):=fun _=>G.small_hFinite _
  sumOn_reward hD (univ_boxed hD) hf
lemma rexpect_penalty [∀ i,SlimSupport (HDist.measure (P i))]
    (hD:IsInternal D) (hP:Boxed P)
    (hf:UnderBox D f (fun _=>Penalty)) :
    Penalty (fun i=>rexpect (P i) (f i)) :=
  reval_penalty hD (measure_boxed hD hP) hf
lemma sumOn_penalty [∀ i,G.Light (s i)]
    (hD:IsInternal D) (hs:Boxed s)
    (hf:UnderBox D f (fun _=>Penalty)) :
    Penalty (fun i=>G.sumOn (s i) (f i)) :=
  have:∀ i,SlimSupport (count (s i)):=fun i=>G.count_slim (s i)
  reval_penalty hD (count_boxed hD hs) hf
lemma sum_penalty [∀ i,G.Small (D i)]
    (hD:IsInternal D)
    (hf:UnderBox D f (fun _=>Penalty)) :
    Penalty (fun i=>G.sum (f i)) :=
  have:∀ i,HFinite (D i):=fun _=>G.small_hFinite _
  sumOn_penalty hD (univ_boxed hD) hf
lemma rexpect_twoway [∀ i,SlimSupport (HDist.measure (P i))]
    (hD:IsInternal D) (hP:Boxed P)
    (hf:UnderBox D f (fun _=>TwoWay)) :
    TwoWay (fun i=>rexpect (P i) (f i)) :=
  reval_twoway hD (measure_boxed hD hP) hf
lemma sumOn_twoway [∀ i,G.Light (s i)]
    (hD:IsInternal D) (hs:Boxed s)
    (hf:UnderBox D f (fun _=>TwoWay)) :
    TwoWay (fun i=>G.sumOn (s i) (f i)) :=
  have:∀ i,SlimSupport (count (s i)):=fun i=>G.count_slim (s i)
  reval_twoway hD (count_boxed hD hs) hf
lemma sum_twoway [∀ i,G.Small (D i)]
    (hD:IsInternal D)
    (hf:UnderBox D f (fun _=>TwoWay)) :
    TwoWay (fun i=>G.sum (f i)) :=
  have:∀ i,HFinite (D i):=fun _=>G.small_hFinite _
  sumOn_twoway hD (univ_boxed hD) hf
end RichRules
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
lemma hoistAux {I:Obj} {α β:I→Sort u} {x:∀ i,α i} {y:∀ i,β i}
    (h:∀ i,x i ≍ y i):x ≍ y :=
  Function.hfunext rfl (by rintro i _ e;obtain rfl:=eq_of_heq e;exact h i)
example {I:Obj} (D:I→Obj) (x:∀ i,D i) (h:Petit D) (hx:Petit x) :
    Nonempty (∀ i,Subtype (· = x i)):=by
  exact ⟨fun _=>⟨_,rfl⟩⟩
lemma Knotted.proofs {I:Obj} {p:I→Prop} (x:∀ i,p i) :
    Knotted x:=OnKernel.all fun _ _=>proof_irrel_heq ..
end OAI.NumberTheory.RankCircuits.NSA
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA
variable {g:Scale}
structure Arena.Joint {P:Type 1} [Lattice P] [Add P] [SMul g.R P]
    (mass:g.R) (const:g.R→P) (pair:P→P → g.R) (X Y:P) where
  Rep:P→(g.R → g.R → g.R)→Prop
  Stat:g.R→(g.R → g.R → g.R)→Prop
  AE:(g.R → g.R→Prop)→Prop
  of_all {p}:(∀ x y,p x y)→AE p
  mp {p q}:AE p→AE (fun x y=>p x y→q x y)→AE q
  rep_X:Rep X (fun x _=>x)
  rep_Y:Rep Y (fun _ y=>y)
  rep_const (t):Rep (const t) (fun _ _=>t)
  rep_inf {Z f U k}:Rep Z f→Rep U k→Rep (Z⊓U) (fun x y=>min (f x y) (k x y))
  rep_sup {Z f U k}:Rep Z f→Rep U k→Rep (Z⊔U) (fun x y=>max (f x y) (k x y))
  rep_add {Z f U k}:Rep Z f→Rep U k→Rep (Z+U) (fun x y=>f x y+k x y)
  rep_smul (t) {Z f}:Rep Z f→Rep (t•Z) (fun x y=>max t 0*f x y)
  rep_le {Z f U k}:Rep Z f→Rep U k→(Z≤U↔AE (fun x y=>f x y≤k x y))
  stat_pair {Z f U k}:Rep Z f→Rep U k→Stat (pair Z U) (fun x y=>f x y*k x y)
  stat_mass:Stat mass (fun _ _=>1)
  stat_add {a f b k}:Stat a f→Stat b k→Stat (a+b) (fun x y=>f x y+k x y)
  stat_mul (a) {b k}:Stat b k→Stat (a*b) (fun x y=>a*k x y)
  stat_le {a f b k}:Stat a f→Stat b k→AE (fun x y=>f x y≤k x y)→a≤b
  strict {a f b k}:Stat a f→Stat b k→AE (fun x y=>f x y≤k x y) →
    b≤a→AE (fun x y=>f x y=k x y)
structure Arena (g:Scale) where
  Obj:Type 1
  Pt:Obj→Type 1
  objSpace:Space.{2}
  ptSpace:Space.{2}
  [lawObj:Law Obj objSpace]
  [lawPt:∀ V,Law (Pt V) ptSpace]
  [allObj:AllLegal Obj]
  [allPt:∀ V,AllLegal (Pt V)]
  [lattice:∀ V,Lattice (Pt V)]
  [add:∀ V,Add (Pt V)]
  [smul:∀ V,SMul g.R (Pt V)]
  weight:Obj → g.R
  constant:∀ V,g.R→Pt V
  pairing:∀ {V},Pt V→Pt V → g.R
  legal_weight:Legal weight
  legal_constant:Legal constant
  legal_pairing:Legal (@pairing)
  legal_sup:Legal (fun V (X Y:Pt V)=>X⊔Y)
  legal_inf:Legal (fun V (X Y:Pt V)=>X⊓Y)
  legal_add:Legal (fun V (X Y:Pt V)=>X+Y)
  legal_smul:Legal (fun V (a:g.R) (X:Pt V)=>a•X)
  joint_nonempty {V} (X Y:Pt V) :
    Nonempty (Arena.Joint (weight V) (constant V) pairing X Y)
  addPointOrder {V} {X Y Z U:Pt V}:X≤Y→Z≤U→X+Z≤Y+U
  superadd {V} (X Y Z:Pt V) :
    pairing X Z+pairing Y Z≤pairing (X+Y) Z
  sort_mono {V} (X Y Z U:Pt V) :
    pairing X Y+pairing Z U ≤
      pairing (X⊓Z) (Y⊓U)+pairing (X⊔Z) (Y⊔U)
  bounded {I:Probe} {V:I→Obj} {X:∀ i,Pt (V i)} :
    Legal V→Legal X → ∃ b,0≤b ∧ ∀ i,
      constant _ (-b)≤X i∧X i≤constant _ b
  rSpace:RSpace.{1}
  [rLaw:∀ V,RLaw (Pt V) rSpace]
  petit_ambient {I:NSA.Obj.{3}} {v:I→Obj} {x:∀ i,Pt (v i)} :
    Richly x→Petit v
  rich_petit {I:NSA.Obj.{3}} {v:I→Obj} {x:∀ i,Pt (v i)} :
    Petit v→Petit x→Richly x
  rich_add {I:NSA.Obj.{3}} {v:I→Obj} {x y:∀ i,Pt (v i)} :
    Richly x→Richly y→Richly (fun i=>x i+y i)
  rich_inf {I:NSA.Obj.{3}} {v:I→Obj} {x y:∀ i,Pt (v i)} :
    Richly x→Richly y→Richly (fun i=>x i⊓y i)
  rich_sup {I:NSA.Obj.{3}} {v:I→Obj} {x y:∀ i,Pt (v i)} :
    Richly x→Richly y→Richly (fun i=>x i⊔y i)
  rich_smul {I:NSA.Obj.{3}} {v:I→Obj} {x:∀ i,Pt (v i)} {a:I → g.R} :
    Petit a→Richly x→Richly (fun i=>a i•x i)
  twoway_pairing {I:NSA.Obj.{3}} {v:I→Obj} {x y:∀ i,Pt (v i)} :
    Richly x→Richly y→TwoWay (fun i=>pairing (x i) (y i))
namespace Arena
instance instObjLaw (A:Arena g):Law A.Obj A.objSpace:=A.lawObj
instance instPtLaw (A:Arena g) (V:A.Obj):Law (A.Pt V) A.ptSpace:=A.lawPt V
instance instObjAll (A:Arena g):AllLegal A.Obj:=A.allObj
instance instPtAll (A:Arena g) (V:A.Obj):AllLegal (A.Pt V):=A.allPt V
instance instLattice (A:Arena g) (V:A.Obj):Lattice (A.Pt V):=A.lattice V
instance instAdd (A:Arena g) (V:A.Obj):Add (A.Pt V):=A.add V
instance instSmul (A:Arena g) (V:A.Obj):SMul g.R (A.Pt V):=A.smul V
instance instRichLaw (A:Arena g) (V:A.Obj):RLaw (A.Pt V) A.rSpace:=A.rLaw V
namespace Obj
export Arena (Pt)
variable {A:Arena g} (V:A.Obj)
def mass:=A.weight V
def const (a:g.R):V.Pt:=A.constant V a
lemma legal_mass:Legal (mass (A:=A)):=A.legal_weight
lemma legal_const:Legal (const (A:=A)):=A.legal_constant
end Obj
namespace Pt
variable {A:Arena g} {V:A.Obj} (X Y:V.Pt)
instance:Zero V.Pt:=⟨V.const 0⟩
instance:Inhabited V.Pt:=⟨0⟩
def pair:=A.pairing X Y
def tr:=X.pair (V.const 1)
def box (a:g.R):Prop:=V.const (-a)≤X∧X≤V.const a
def shift (a:g.R):=X+V.const a
def clip (b:g.R):=(X⊔V.const (-b))⊓V.const b
def seg (t:g.R):=(1 - min (max t 0) 1)•X+min (max t 0) 1•Y
def d:=(X.pair X+Y.pair Y - 2*X.pair Y).sqrt
def norm:=X.d 0
def owe (a:g.R):=(X.shift a⊔Y).tr - Y.tr
def tail (a:g.R):=(X.shift a⊔Y).d Y
def d₁:=X.owe Y 0+Y.owe X 0
lemma legal_zero:Legal (fun V:A.Obj=>(0:V.Pt)):=by
  change Legal (fun V:A.Obj=>V.const 0)
  exact legal_fun fun W _ v=>(A.legal_constant.map v).app (legal_auto 0 W)
lemma legal_pair:Legal (@pair _ A):=A.legal_pairing
lemma legal_tr:Legal (@tr _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x =>
    (((legal_pair.map (v.reindex r0)).app x).app ((A.legal_constant.map (v.reindex r0)).app (legal_auto (1:g.R) W)))
lemma legal_shift:Legal (@shift _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ t =>
    (((A.legal_add.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app ((A.legal_constant.map ((v.reindex r0).reindex r1)).app t))
lemma legal_clip:Legal (@clip _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ t =>
    (((A.legal_inf.map ((v.reindex r0).reindex r1)).app (((A.legal_sup.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app ((A.legal_constant.map ((v.reindex r0).reindex r1)).app (Scale.legal_neg.map t)))).app ((A.legal_constant.map ((v.reindex r0).reindex r1)).app t))
lemma legal_seg:Legal (@seg _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ y=>plot_fun fun W r2 _ t =>
    (((A.legal_add.map (((v.reindex r0).reindex r1).reindex r2)).app (((A.legal_smul.map (((v.reindex r0).reindex r1).reindex r2)).app ((Scale.legal_sub.map (legal_auto (1:g.R) W)).app ((Scale.legal_min.map ((Scale.legal_max.map t).app (legal_auto (0:g.R) W))).app (legal_auto (1:g.R) W)))).app ((x.reindex r1).reindex r2))).app (((A.legal_smul.map (((v.reindex r0).reindex r1).reindex r2)).app ((Scale.legal_min.map ((Scale.legal_max.map t).app (legal_auto (0:g.R) W))).app (legal_auto (1:g.R) W))).app (y.reindex r2)))
lemma legal_d:Legal (@d _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ y =>
    (Scale.legal_sqrt.map ((Scale.legal_sub.map ((Scale.legal_add.map (((legal_pair.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app (x.reindex r1))).app (((legal_pair.map ((v.reindex r0).reindex r1)).app y).app y))).app ((Scale.legal_mul.map (legal_auto (2:g.R) W)).app (((legal_pair.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app y))))
lemma legal_norm:Legal (@norm _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x =>
    (((legal_d.map (v.reindex r0)).app x).app (legal_zero.map (v.reindex r0)))
lemma legal_owe:Legal (@owe _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ y=>plot_fun fun W r2 _ t =>
    ((Scale.legal_sub.map ((legal_tr.map (((v.reindex r0).reindex r1).reindex r2)).app (((A.legal_sup.map (((v.reindex r0).reindex r1).reindex r2)).app (((legal_shift.map (((v.reindex r0).reindex r1).reindex r2)).app ((x.reindex r1).reindex r2)).app t)).app (y.reindex r2)))).app ((legal_tr.map (((v.reindex r0).reindex r1).reindex r2)).app (y.reindex r2)))
lemma legal_tail:Legal (@tail _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ y=>plot_fun fun W r2 _ t =>
    (((legal_d.map (((v.reindex r0).reindex r1).reindex r2)).app (((A.legal_sup.map (((v.reindex r0).reindex r1).reindex r2)).app (((legal_shift.map (((v.reindex r0).reindex r1).reindex r2)).app ((x.reindex r1).reindex r2)).app t)).app (y.reindex r2))).app (y.reindex r2))
lemma legal_d₁:Legal (@d₁ _ A) :=
  legal_fun fun W _ v=>plot_fun fun W r0 _ x=>plot_fun fun W r1 _ y =>
    ((Scale.legal_add.map ((((legal_owe.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app y).app (legal_auto (0:g.R) W))).app ((((legal_owe.map ((v.reindex r0).reindex r1)).app y).app (x.reindex r1)).app (legal_auto (0:g.R) W)))
lemma add_le_add_pt {X Y Z U:V.Pt}:X≤Y→Z≤U→X+Z≤Y+U:=A.addPointOrder
lemma pair_superadd (Z:V.Pt):X.pair Z+Y.pair Z≤(X+Y).pair Z :=
  A.superadd ..
lemma pair_sort (Z U:V.Pt) :
    X.pair Y+Z.pair U≤(X⊓Z).pair (Y⊓U)+(X⊔Z).pair (Y⊔U) :=
  A.sort_mono ..
lemma bounded {I:NSA.Obj} [Testable I] {v:I→A.Obj} {x:∀ i,(v i).Pt}
    (lv:Legal v) (lx:Legal x):∃ b,0≤b ∧ ∀ i,(x i).box b:=by
  obtain ⟨P,r,s,e⟩:=Testable.exists_retract (A:=I)
  obtain ⟨b,p,h⟩:=A.bounded (V:=fun i=>v (r i)) (X:=fun i=>x (r i))
    (legal_fun fun _ _ t=>lv.map ((legal_ieval_const r).map t))
    (legal_fun fun _ _ t=>lx.map ((legal_ieval_const r).map t))
  exact ⟨b,p,fun i=>by rw [← e i];exact h _⟩
lemma exists_box:∃ b,0≤b∧X.box b :=
  let ⟨b,p,h⟩:=A.bounded (I:=Probe.solo) (V:=fun _=>V) (X:=fun _=>X)
    (legal_fun fun W _ _=>legal_auto V W) (legal_fun fun W _ _=>legal_auto X W)
  ⟨b,p,h (std .unit)⟩
abbrev Apt:=Joint V.mass V.const pair X Y
def joint:Apt X Y:=(A.joint_nonempty X Y).some
end Pt
end Arena
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena.Joint
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj} {X Y:V.Pt} (j:X.Apt Y)
variable {Z U:V.Pt} {a b:g.R} {f k:g.R → g.R → g.R} {p q:g.R → g.R→Prop}
lemma ae_mono (h:j.AE p) (imp:∀ x y,p x y→q x y):j.AE q :=
  j.mp h (j.of_all imp)
lemma ae_and:j.AE (fun x y=>p x y∧q x y)↔j.AE p∧j.AE q :=
  ⟨fun h=>⟨j.ae_mono h (fun _ _=>And.left),j.ae_mono h (fun _ _=>And.right)⟩,
    fun h=>j.mp h.2 (j.ae_mono h.1 (fun _ _=>And.intro))⟩
lemma rep_eq (hf:j.Rep Z f) (hk:j.Rep U k) :
    Z=U↔j.AE (fun x y=>f x y=k x y):=by
  simp only [le_antisymm_iff,j.ae_and,j.rep_le hf hk,j.rep_le hk hf]
lemma rep_box (a:g.R) (hf:j.Rep Z f) :
    Z.box a↔j.AE (fun x y => |f x y| ≤ a):=by
  simp only [Pt.box,abs_le,j.ae_and,j.rep_le (j.rep_const _) hf,j.rep_le hf (j.rep_const _)]
lemma rep_zero:j.Rep 0 (fun _ _=>0):=j.rep_const _
lemma rep_shift (a:g.R) (hf:j.Rep Z f) :
    j.Rep (Z.shift a) (fun x y=>f x y+a) :=
  j.rep_add hf (j.rep_const a)
lemma rep_clip (a:g.R) (hf:j.Rep Z f) :
    j.Rep (Z.clip a) (fun x y=>min (max (f x y) (-a)) a) :=
  j.rep_inf (j.rep_sup hf (j.rep_const _)) (j.rep_const _)
lemma rep_seg (t:g.R) (hf:j.Rep Z f) (hk:j.Rep U k) :
    j.Rep (Z.seg U t) (fun x y =>
      (1 - min (max t 0) 1)*f x y+min (max t 0) 1*k x y):=by
  let s:=min (max t 0) 1
  have pos:0 ≤ s:=le_min (le_max_right ..) zero_le_one
  have aux:=j.rep_add (j.rep_smul (1-s) hf) (j.rep_smul s hk)
  rw [max_eq_left pos,max_eq_left (sub_nonneg.mpr (min_le_right ..))] at aux
  exact aux
lemma stat_eq (hf:j.Stat a f) (hk:j.Stat b k)
    (h:j.AE (fun x y=>f x y=k x y)):a=b :=
  (j.stat_le hf hk (j.ae_mono h (fun _ _=>Eq.le))).antisymm
    (j.stat_le hk hf (j.ae_mono h (fun _ _=>Eq.ge)))
lemma stat_zero:j.Stat 0 (fun _ _=>0):=by
  simpa using j.stat_mul 0 j.stat_mass
lemma stat_const (m:V.mass=1) (t:g.R):j.Stat t (fun _ _=>t):=by
  simpa only [m,mul_one] using j.stat_mul t j.stat_mass
lemma stat_mul_right (b:g.R) (hf:j.Stat a f) :
    j.Stat (a*b) (fun x y=>f x y*b):=by
  simpa only [mul_comm b] using j.stat_mul b hf
lemma stat_div (b:g.R) (hf:j.Stat a f) :
    j.Stat (a/b) (fun x y=>f x y/b):=by
  simpa only [div_eq_mul_inv] using j.stat_mul_right b⁻¹ hf
lemma stat_neg (hf:j.Stat a f):j.Stat (-a) (fun x y => -f x y):=by
  simpa using j.stat_mul (-1) hf
lemma stat_sub (hf:j.Stat a f) (hk:j.Stat b k) :
    j.Stat (a-b) (fun x y=>f x y - k x y):=by
  simpa only [sub_eq_add_neg] using j.stat_add hf (j.stat_neg hk)
lemma stat_tr (hf:j.Rep Z f):j.Stat Z.tr f:=by
  simpa only [mul_one,Pt.tr] using j.stat_pair hf (j.rep_const 1)
lemma stat_d (hf:j.Rep Z f) (hk:j.Rep U k) :
    j.Stat (Z.d U^2) (fun x y=>(f x y - k x y)^2):=by
  let a:=Z.pair Z+U.pair U - 2*Z.pair U
  have s:j.Stat a (fun x y=>(f x y - k x y)^2):=by
    have:=j.stat_sub (j.stat_add (j.stat_pair hf hf) (j.stat_pair hk hk))
      (j.stat_mul 2 (j.stat_pair hf hk))
    convert this using 1
    ext
    ring
  have n:=j.stat_le j.stat_zero s (j.of_all (fun _ _=>sq_nonneg _))
  change j.Stat (a.sqrt^2) _
  rwa [a.sqrt_props.2,max_eq_left n]
lemma stat_norm (hf:j.Rep Z f) :
    j.Stat (Z.norm^2) (fun x y=>f x y^2):=by
  simpa only [sub_zero,Pt.norm] using j.stat_d hf j.rep_zero
private lemma hinge (x y a:g.R) :
    max (x+a) y - y=max (x-y+a) 0:=by
  by_cases h:x+a≤y
  · rw [max_eq_right h,max_eq_right (by linarith:x-y+a≤0),sub_self]
  · rw [max_eq_left (le_of_not_ge h),max_eq_left (by linarith:0≤x-y+a)];ring
lemma stat_owe (a:g.R) (hf:j.Rep Z f) (hk:j.Rep U k) :
    j.Stat (Z.owe U a) (fun x y=>max (f x y - k x y+a) 0):=by
  simpa only [hinge,Pt.owe] using
    j.stat_sub (j.stat_tr (j.rep_sup (j.rep_shift a hf) hk)) (j.stat_tr hk)
lemma stat_tail (a:g.R) (hf:j.Rep Z f) (hk:j.Rep U k) :
    j.Stat (Z.tail U a^2) (fun x y=>max (f x y - k x y+a) 0^2):=by
  simpa only [hinge,Pt.tail] using j.stat_d (j.rep_sup (j.rep_shift a hf) hk) hk
lemma stat_d₁ (hf:j.Rep Z f) (hk:j.Rep U k) :
    j.Stat (Z.d₁ U) (fun x y => |f x y - k x y|):=by
  unfold Pt.d₁
  convert j.stat_add (j.stat_owe 0 hf hk) (j.stat_owe 0 hk hf) using 1
  funext x y
  simp only [add_zero]
  rcases le_total (f x y) (k x y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)];ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)];ring
end OAI.NumberTheory.RankCircuits.Arena.Joint
end
section
section
namespace OAI.NumberTheory.RankCircuits
namespace Arena.Joint
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj} {X Y:V.Pt} (j:X.Apt Y)
lemma peel (q:g.R → g.R→Prop) {p} (hp:j.AE p) :
    j.AE (fun x y=>p x y→q x y)→j.AE q :=
  j.mp hp
lemma last (q:g.R → g.R→Prop) :
    (∀ x y,q x y)→j.AE q :=
  j.of_all
lemma scalarLE {a f b k} (hf:j.Stat a f) (hk:j.Stat b k) (h:a≤b) :
    j.AE (fun x y=>k x y≤f x y)→j.AE (fun x y=>f x y=k x y) :=
  fun gt=>j.ae_mono (j.strict hk hf gt h) (fun _ _=>Eq.symm)
lemma scalarEq {a f b k} (hf:j.Stat a f) (hk:j.Stat b k) (h:a=b) :
    j.AE (fun x y=>k x y≤f x y)→j.AE (fun x y=>f x y=k x y) :=
  j.scalarLE hf hk h.le
end Arena.Joint
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
lemma Obj.mass_nonneg (V:A.Obj):0≤V.mass:=by
  let j:=(0:V.Pt).joint 0
  exact j.stat_le j.stat_zero j.stat_mass (j.of_all fun _ _=>zero_le_one)
@[simp] theorem Obj.const_zero:V.const 0=0:=rfl
namespace Pt
variable (X Y:V.Pt)
lemma d_nonneg:0≤X.d Y:=(Scale.R.sqrt_props _).1
lemma norm_nonneg:0≤X.norm:=d_nonneg ..
lemma d₁_nonneg:0≤X.d₁ Y:=by
  let j:=X.joint Y
  exact j.stat_le j.stat_zero (j.stat_d₁ j.rep_X j.rep_Y) (j.of_all fun _ _=>abs_nonneg _)
lemma owe_nonneg (a:g.R):0≤X.owe Y a:=by
  let j:=X.joint Y
  exact j.stat_le j.stat_zero (j.stat_owe a j.rep_X j.rep_Y) (j.of_all fun _ _=>le_max_right _ _)
lemma tail_nonneg (a:g.R):0≤X.tail Y a:=d_nonneg ..
lemma d_comm:X.d Y=Y.d X:=by
  let j:=X.joint Y
  have e:=j.stat_eq (j.stat_d j.rep_X j.rep_Y) (j.stat_d j.rep_Y j.rep_X)
    (j.of_all fun _ _=>by ring)
  nlinarith [d_nonneg X Y,d_nonneg Y X]
@[simp] theorem d_eq_zero:X.d Y=0↔X=Y:=by
  let j:=X.joint Y
  constructor
  · intro h
    have e:=j.strict j.stat_zero (j.stat_d j.rep_X j.rep_Y)
      (j.of_all fun _ _=>sq_nonneg _) (by rw [h];simp)
    exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.ae_mono e (fun _ _ he=>sub_eq_zero.mp (sq_eq_zero_iff.mp he.symm)))
  · rintro rfl
    let k:=X.joint X
    exact sq_eq_zero_iff.mp (k.stat_eq (k.stat_d k.rep_X k.rep_X) k.stat_zero
      (k.of_all fun _ _=>by simp))
@[simp] theorem d_self:X.d X=0:=(d_eq_zero ..).mpr rfl
@[simp] theorem d_zero:X.d 0=X.norm:=rfl
@[simp] theorem zero_d:(0:V.Pt).d X=X.norm:=d_comm ..
@[simp] theorem norm_eq_zero:X.norm=0↔X=0:=d_eq_zero ..
@[simp] theorem norm_zero:(0:V.Pt).norm=0:=d_self _
lemma pair_comm:X.pair Y=Y.pair X:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_pair j.rep_X j.rep_Y) (j.stat_pair j.rep_Y j.rep_X)
  exact j.of_all fun x y=>by ring
@[simp] theorem pair_zero:X.pair 0=0:=by
  let j:=X.joint 0
  apply j.stat_eq (j.stat_pair j.rep_X j.rep_zero) j.stat_zero
  exact j.of_all fun x y=>by simp
@[simp] theorem zero_pair:(0:V.Pt).pair X=0:=by rw [pair_comm,pair_zero]
@[simp] theorem tr_zero:(0:V.Pt).tr=0:=by
  let j:=(0:V.Pt).joint 0
  apply j.stat_eq (j.stat_tr j.rep_zero) j.stat_zero
  exact j.of_all fun x y=>by rfl
@[simp] theorem pair_self:X.pair X=X.norm^2:=by
  let j:=X.joint 0
  apply j.stat_eq (j.stat_pair j.rep_X j.rep_X) (j.stat_norm j.rep_X)
  exact j.of_all fun x y=>by ring
lemma d_sq:X.d Y^2=X.norm^2+Y.norm^2 - 2*X.pair Y:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_d j.rep_X j.rep_Y) (j.stat_sub (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y)) (j.stat_mul 2 (j.stat_pair j.rep_X j.rep_Y)))
  exact j.of_all fun x y=>by ring
lemma d_sq_pair:X.d Y^2=X.pair X+Y.pair Y - 2*X.pair Y:=by rw [d_sq,pair_self,pair_self]
lemma d₁_comm:X.d₁ Y=Y.d₁ X:=by unfold d₁;rw [add_comm]
@[simp] theorem d₁_self:X.d₁ X=0:=by
  let j:=X.joint 0
  apply j.stat_eq (j.stat_d₁ j.rep_X j.rep_X) j.stat_zero
  exact j.of_all fun x y=>by simp
@[simp] theorem d₁_eq_zero:X.d₁ Y=0↔X=Y:=by
  let j:=X.joint Y
  refine ⟨fun h => ?_,by rintro rfl;exact d₁_self X⟩
  have e:=j.strict j.stat_zero (j.stat_d₁ j.rep_X j.rep_Y)
    (j.of_all fun _ _=>abs_nonneg _) h.le
  exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.ae_mono e (fun _ _ he=>sub_eq_zero.mp (abs_eq_zero.mp he.symm)))
@[simp] theorem add_zero_pt:X+0=X:=by
  let j:=X.joint 0
  apply (j.rep_eq (j.rep_add j.rep_X j.rep_zero) j.rep_X).mpr
  exact j.of_all fun x y=>by simp
@[simp] theorem zero_add_pt:0+X=X:=by
  let j:=X.joint 0
  apply (j.rep_eq (j.rep_add j.rep_zero j.rep_X) j.rep_X).mpr
  exact j.of_all fun x y=>by simp
lemma add_comm_pt:X+Y=Y+X:=by
  let j:=X.joint Y
  apply (j.rep_eq (j.rep_add j.rep_X j.rep_Y) (j.rep_add j.rep_Y j.rep_X)).mpr
  exact j.of_all fun x y=>by ring
@[simp] theorem zero_smul_pt:(0:g.R)•X=0:=by
  let j:=X.joint 0
  apply (j.rep_eq (j.rep_smul 0 j.rep_X) j.rep_zero).mpr
  exact j.of_all fun x y=>by simp
@[simp] theorem one_smul_pt:(1:g.R)•X=X:=by
  let j:=X.joint 0
  apply (j.rep_eq (j.rep_smul 1 j.rep_X) j.rep_X).mpr
  exact j.of_all fun x y=>by simp
@[simp] theorem smul_zero_pt (a:g.R):a•(0:V.Pt)=0:=by
  let j:=(0:V.Pt).joint 0
  apply (j.rep_eq (j.rep_smul a j.rep_zero) j.rep_zero).mpr
  exact j.of_all fun x y=>by simp
lemma smul_add_pt (a:g.R):a•(X+Y)=a•X+a•Y:=by
  let j:=X.joint Y
  apply (j.rep_eq (j.rep_smul a (j.rep_add j.rep_X j.rep_Y)) (j.rep_add (j.rep_smul a j.rep_X) (j.rep_smul a j.rep_Y))).mpr
  exact j.of_all fun x y=>by ring
@[simp] theorem shift_zero:X.shift 0=X:=by simp [shift]
@[simp] theorem zero_shift (a:g.R):(0:V.Pt).shift a=V.const a:=by simp [shift]
@[simp] theorem shift_shift (a b:g.R):(X.shift a).shift b=X.shift (a+b):=by
  let j:=X.joint 0
  apply (j.rep_eq (j.rep_shift b (j.rep_shift a j.rep_X)) (j.rep_shift (a+b) j.rep_X)).mpr
  exact j.of_all fun x y=>by ring
@[simp] theorem shift_neg_shift (a:g.R):(X.shift a).shift (-a)=X:=by simp
lemma shift_add (a:g.R):X.shift a+Y=(X+Y).shift a:=by
  let j:=X.joint Y
  apply (j.rep_eq (j.rep_add (j.rep_shift a j.rep_X) j.rep_Y) (j.rep_shift a (j.rep_add j.rep_X j.rep_Y))).mpr
  exact j.of_all fun x y=>by ring
lemma seg_eq {t:g.R} (h:0≤t) (k:t≤1):X.seg Y t=(1-t)•X+t•Y:=by simp only [seg,max_eq_left h,min_eq_left k]
@[simp] theorem seg_self (t:g.R):X.seg X t=X:=by
  let j:=X.joint 0
  apply (j.rep_eq (j.rep_seg t j.rep_X j.rep_X) j.rep_X).mpr
  exact j.of_all fun x y=>by ring
@[simp] theorem seg_zero:X.seg Y 0=X:=by simp [seg]
@[simp] theorem seg_one:X.seg Y 1=Y:=by simp [seg]
lemma seg_comm (t:g.R):X.seg Y t=Y.seg X (1-t):=by
  let j:=X.joint Y
  apply (j.rep_eq (j.rep_seg t j.rep_X j.rep_Y) (j.rep_seg (1-t) j.rep_Y j.rep_X)).mpr
  have h:min (max (1-t) 0) 1=1 - min (max t 0) 1:=by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h,min_eq_left zero_le_one,
        max_eq_left (by linarith:0≤1-t),min_eq_right (by linarith:1≤1-t)];ring
    rw [max_eq_left h]
    rcases le_total t 1 with k|k
    · rw [max_eq_left (sub_nonneg.mpr k),min_eq_left (by linarith:1-t≤1),min_eq_left k]
    · rw [max_eq_right (sub_nonpos.mpr k),min_eq_left zero_le_one,min_eq_right k];ring
  exact j.of_all fun _ _=>by rw [h];ring
@[simp] theorem tr_const (a:g.R):(V.const a).tr=a*V.mass:=by
  let j:=(0:V.Pt).joint 0
  apply j.stat_eq (j.stat_tr (j.rep_const a)) (j.stat_mul a j.stat_mass)
  exact j.of_all fun x y=>by simp
@[simp] theorem pair_const (a:g.R):X.pair (V.const a)=a*X.tr:=by
  let j:=X.joint 0
  apply j.stat_eq (j.stat_pair j.rep_X (j.rep_const a)) (j.stat_mul a (j.stat_tr j.rep_X))
  exact j.of_all fun x y=>by ring
@[simp] theorem const_pair (a:g.R):(V.const a).pair X=a*X.tr:=by rw [pair_comm,pair_const]
@[simp] theorem tr_add:(X+Y).tr=X.tr+Y.tr:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_tr (j.rep_add j.rep_X j.rep_Y)) (j.stat_add (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y))
  exact j.of_all fun x y=>by rfl
@[simp] theorem tr_shift (a:g.R):(X.shift a).tr=X.tr+a*V.mass:=by rw [shift,tr_add,tr_const]
@[simp] theorem tr_smul (t:g.R):(t•X).tr=max t 0*X.tr:=by
  let j:=X.joint 0
  apply j.stat_eq (j.stat_tr (j.rep_smul t j.rep_X)) (j.stat_mul (max t 0) (j.stat_tr j.rep_X))
  exact j.of_all fun x y=>by rfl
lemma tr_seg {t:g.R} (h:0≤t) (k:t≤1):(X.seg Y t).tr=(1-t)*X.tr+t*Y.tr:=by rw [seg_eq _ _ h k,tr_add,tr_smul,tr_smul,max_eq_left h,max_eq_left (sub_nonneg.mpr k)]
lemma tr_inf_add_tr_sup:(X⊓Y).tr+(X⊔Y).tr=X.tr+Y.tr:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_add (j.stat_tr (j.rep_inf j.rep_X j.rep_Y)) (j.stat_tr (j.rep_sup j.rep_X j.rep_Y))) (j.stat_add (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y))
  exact j.of_all fun x y=>by exact min_add_max _ _
@[simp] theorem pair_shift (a:g.R):X.pair (Y.shift a)=X.pair Y+a*X.tr:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_pair j.rep_X (j.rep_shift a j.rep_Y)) (j.stat_add (j.stat_pair j.rep_X j.rep_Y) (j.stat_mul a (j.stat_tr j.rep_X)))
  exact j.of_all fun x y=>by ring
@[simp] theorem shift_pair (a:g.R):(X.shift a).pair Y=X.pair Y+a*Y.tr:=by rw [pair_comm,pair_shift,pair_comm]
@[simp] theorem pair_smul (t:g.R):X.pair (t•Y)=max t 0*X.pair Y:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_pair j.rep_X (j.rep_smul t j.rep_Y)) (j.stat_mul (max t 0) (j.stat_pair j.rep_X j.rep_Y))
  exact j.of_all fun x y=>by ring
@[simp] theorem smul_pair (t:g.R):(t•X).pair Y=max t 0*X.pair Y:=by rw [pair_comm,pair_smul,pair_comm]
@[simp] theorem shift_le_shift (a:g.R):X.shift a≤Y.shift a↔X≤Y:=by
  let j:=X.joint Y
  rw [j.rep_le (j.rep_shift a j.rep_X) (j.rep_shift a j.rep_Y),j.rep_le j.rep_X j.rep_Y]
  simp
lemma owe_eq (a:g.R):X.owe Y a=(X.shift a⊔Y).tr - Y.tr:=rfl
@[simp] theorem owe_eq_zero (a:g.R):X.owe Y a=0↔X.shift a≤Y:=by
  let j:=X.joint Y
  rw [j.rep_le (j.rep_shift a j.rep_X) j.rep_Y]
  have s:=j.stat_owe a j.rep_X j.rep_Y
  constructor
  · intro h
    have e:=j.strict j.stat_zero s (j.of_all fun _ _=>le_max_right ..) h.le
    exact j.ae_mono e fun x y he=>by linarith [le_max_left (x-y+a) 0]
  · intro h
    exact j.stat_eq s j.stat_zero (j.ae_mono h fun x y he=>max_eq_right (by linarith))
@[simp] theorem owe_self (a:g.R):X.owe X a=max a 0*V.mass:=by
  let j:=X.joint 0
  exact j.stat_eq (j.stat_owe a j.rep_X j.rep_X) (j.stat_mul (max a 0) j.stat_mass)
    (j.of_all fun _ _=>by simp)
lemma owe_neg (a:g.R):X.owe Y a - Y.owe X (-a)=X.tr - Y.tr+a*V.mass:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_sub (j.stat_owe a j.rep_X j.rep_Y) (j.stat_owe (-a) j.rep_Y j.rep_X))
    (j.stat_add (j.stat_sub (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y)) (j.stat_mul a j.stat_mass))
  refine j.of_all fun x y => ?_
  rcases le_total (x-y+a) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith:0≤y-x+ -a)];ring
  · rw [max_eq_left h,max_eq_right (by linarith:y-x+ -a≤0)];ring
lemma owe_shift (a b:g.R):(X.shift b).owe Y a=X.owe Y (a+b):=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_owe a (j.rep_shift b j.rep_X) j.rep_Y) (j.stat_owe (a+b) j.rep_X j.rep_Y)
  exact j.of_all fun _ _=>by congr 1;ring
lemma owe_shift_right (a b:g.R):X.owe (Y.shift b) a=X.owe Y (a-b):=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_owe a j.rep_X (j.rep_shift b j.rep_Y)) (j.stat_owe (a-b) j.rep_X j.rep_Y)
  exact j.of_all fun _ _=>by congr 1;ring
@[simp] theorem owe_shift_shift (a b:g.R):(X.shift b).owe (Y.shift b) a=X.owe Y a:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_owe a (j.rep_shift b j.rep_X) (j.rep_shift b j.rep_Y)) (j.stat_owe a j.rep_X j.rep_Y)
  exact j.of_all fun _ _=>by congr 1;ring
lemma tail_eq (a:g.R):X.tail Y a=(X.shift a⊔Y).d Y:=rfl
@[simp] theorem tail_eq_zero (a:g.R):X.tail Y a=0↔X.shift a≤Y:=by simp [tail_eq]
lemma tail_sum (a:g.R):X.tail Y a^2+Y.tail X (-a)^2=(X.shift a).d Y^2:=by
  let j:=X.joint Y
  apply j.stat_eq (j.stat_add (j.stat_tail a j.rep_X j.rep_Y) (j.stat_tail (-a) j.rep_Y j.rep_X))
    (j.stat_d (j.rep_shift a j.rep_X) j.rep_Y)
  refine j.of_all fun x y => ?_
  rcases le_total (x-y+a) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith:0≤y-x+ -a)];ring
  · rw [max_eq_left h,max_eq_right (by linarith:y-x+ -a≤0)];ring
variable {X Y}
lemma tr_mono (h:X≤Y):X.tr≤Y.tr:=by
  let j:=X.joint Y
  exact j.stat_le (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y) ((j.rep_le j.rep_X j.rep_Y).mp h)
lemma eq_of_le_of_tr_ge (h:X≤Y) (e:Y.tr≤X.tr):X=Y:=by
  let j:=X.joint Y
  exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.strict (j.stat_tr j.rep_X) (j.stat_tr j.rep_Y)
    ((j.rep_le j.rep_X j.rep_Y).mp h) e)
lemma shift_mono (h:X≤Y) {a b:g.R} (e:a≤b):X.shift a≤Y.shift b:=by
  let j:=X.joint Y
  exact (j.rep_le (j.rep_shift a j.rep_X) (j.rep_shift b j.rep_Y)).mpr
    (j.ae_mono ((j.rep_le j.rep_X j.rep_Y).mp h) fun _ _ he=>add_le_add he e)
lemma smul_mono (h:X≤Y) (t:g.R):t•X≤t•Y:=by
  let j:=X.joint Y
  exact (j.rep_le (j.rep_smul t j.rep_X) (j.rep_smul t j.rep_Y)).mpr
    (j.ae_mono ((j.rep_le j.rep_X j.rep_Y).mp h) fun _ _ he =>
      mul_le_mul_of_nonneg_left he (le_max_right ..))
lemma seg_mono {U Z:V.Pt} (h:X≤Y) (k:U≤Z) (t:g.R) :
    X.seg U t≤Y.seg Z t :=
  (add_le_add_pt (smul_mono h _) (smul_mono k _))
lemma box.mono {a b:g.R} (h:X.box a) (e:a≤b):X.box b:=by
  let j:=X.joint 0
  exact (j.rep_box b j.rep_X).mpr (j.ae_mono ((j.rep_box a j.rep_X).mp h)
    fun _ _ e'=>e'.trans e)
lemma box.add {a b:g.R} (h:X.box a) (k:Y.box b):(X+Y).box (a+b):=by
  let j:=X.joint Y
  exact (j.rep_box _ (j.rep_add j.rep_X j.rep_Y)).mpr
    (j.ae_mono (j.ae_and.mpr ⟨(j.rep_box a j.rep_X).mp h,(j.rep_box b j.rep_Y).mp k⟩) fun _ _ e =>
      (abs_add_le ..).trans (add_le_add e.1 e.2))
lemma box.smul {a:g.R} (h:X.box a) (t:g.R):(t•X).box (max t 0*a):=by
  let j:=X.joint 0
  apply (j.rep_box _ (j.rep_smul t j.rep_X)).mpr
  refine j.ae_mono ((j.rep_box a j.rep_X).mp h) fun x _ e => ?_
  rw [abs_mul,abs_of_nonneg (le_max_right t 0)]
  exact mul_le_mul_of_nonneg_left e (le_max_right ..)
lemma box.seg {a:g.R} (h:X.box a) (k:Y.box a) (t:g.R) :
    (X.seg Y t).box a :=
  ⟨by simpa using seg_mono h.1 k.1 t,by simpa using seg_mono h.2 k.2 t⟩
lemma box.clip {a:g.R} (h:X.box a):X.clip a=X:=by rw [Pt.clip,sup_eq_left.mpr h.1,inf_eq_left.mpr h.2]
lemma box_zero {a:g.R} (h:0≤a):(0:V.Pt).box a:=by
  let j:=(0:V.Pt).joint 0
  exact (j.rep_box a j.rep_zero).mpr (j.of_all fun _ _=>by simpa using h)
lemma clip_box (X:V.Pt) {a:g.R} (h:0≤a):(X.clip a).box a:=by
  let j:=X.joint 0
  apply (j.rep_box a (j.rep_clip a j.rep_X)).mpr
  exact j.of_all fun _ _=>abs_le.mpr ⟨le_min (le_max_right ..) (by linarith),min_le_right ..⟩
lemma box.norm_sq {a:g.R} (h:X.box a):X.norm^2≤a^2*V.mass:=by
  let j:=X.joint 0
  apply j.stat_le (j.stat_norm j.rep_X) (j.stat_mul (a^2) j.stat_mass)
  refine j.ae_mono ((j.rep_box a j.rep_X).mp h) fun x _ e => ?_
  rw [mul_one,← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) e 2
lemma box.tail_zero {a b c:g.R} (h:X.box a) (k:Y.box b) (e:a+b+c≤0) :
    X.tail Y c=0:=by
  let j:=X.joint Y
  rw [tail_eq_zero,j.rep_le (j.rep_shift c j.rep_X) j.rep_Y]
  refine j.ae_mono (j.ae_and.mpr ⟨(j.rep_box a j.rep_X).mp h,(j.rep_box b j.rep_Y).mp k⟩) fun x y he => ?_
  linarith [(abs_le.mp he.1).2,(abs_le.mp he.2).1]
lemma box.d_sq_le {a b:g.R} (h:X.box a) (k:Y.box b) :
    X.d Y^2≤(a+b)*X.d₁ Y:=by
  let j:=X.joint Y
  apply j.stat_le (j.stat_d j.rep_X j.rep_Y) (j.stat_mul (a+b) (j.stat_d₁ j.rep_X j.rep_Y))
  refine j.ae_mono (j.ae_and.mpr ⟨(j.rep_box a j.rep_X).mp h,(j.rep_box b j.rep_Y).mp k⟩) fun x y e => ?_
  rw [← sq_abs (x-y),sq]
  exact mul_le_mul_of_nonneg_right ((abs_sub x y).trans (add_le_add e.1 e.2)) (abs_nonneg _)
lemma subsingleton_of_mass_zero (h:V.mass=0):Subsingleton V.Pt:=by
  constructor
  intro X Y
  let j:=X.joint Y
  have d:=j.strict j.stat_zero j.stat_mass (j.of_all fun _ _=>zero_le_one) h.le
  exact (j.rep_eq j.rep_X j.rep_Y).mpr (j.ae_mono d fun _ _ e=>(zero_ne_one e).elim)
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine
structure Kit (K:Type*) where
  add:K→K→K
  sub:K→K→K
  mul:K→K→K
  div:K→K→K
  neg:K→K
  inv:K→K
  zero:K
  one:K
  pow:K→Nat→K
  two:Nat
abbrev kit (K:Type*) [Field K]:Kit K :=
  ⟨HAdd.hAdd,HSub.hSub,HMul.hMul,HDiv.hDiv,Neg.neg,Inv.inv,0,1,HPow.hPow,2⟩
end OAI.NumberTheory.RankCircuits.Tally.Engine
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine
namespace Rule
variable {K:Type*} [Field K]
lemma addL (x y z:K):(x+y)*z=x*z+y*z:=add_mul x y z
lemma addR (x y z:K):z*(x+y)=z*x+z*y:=mul_add z x y
lemma subL (x y z:K):(x - y)*z=x*z - y*z:=sub_mul x y z
lemma subR (x y z:K):z*(x - y)=z*x - z*y:=mul_sub z x y
lemma negL (x z:K):(-x)*z = -(x*z):=neg_mul x z
lemma negR (x z:K):z*(-x) = -(z*x):=mul_neg z x
lemma leftL (c x z:K):(c*x)*z=c*(x*z):=mul_assoc c x z
lemma leftR (c x z:K):z*(c*x)=c*(z*x):=mul_left_comm z c x
lemma rightL (c x z:K):(x*c)*z=(x*z)*c:=mul_right_comm x c z
lemma rightR (c x z:K):z*(x*c)=(z*x)*c:=(mul_assoc z x c).symm
lemma divL (c x z:K):(x/c)*z=(x*z)/c:=by
  simpa only [div_eq_mul_inv] using rightL c⁻¹ x z
lemma divR (c x z:K):z*(x/c)=(z*x)/c:=by
  simpa only [div_eq_mul_inv] using rightR c⁻¹ x z
lemma comm (x y:K):x*y=y*x:=mul_comm x y
lemma inverse (x y:K):x/y=x*y⁻¹:=div_eq_mul_inv x y
lemma square (x:K):x^2=x*x:=pow_two x
end Rule
end OAI.NumberTheory.RankCircuits.Tally.Engine
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine
universe u v
lemma argEq {K:Type u} {ι:Sort v} (S:(ι→K)→K) (f g:ι→K)
    (h:∀ i,f i=g i):S f=S g :=
  congrArg S (funext h)
end OAI.NumberTheory.RankCircuits.Tally.Engine
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tally
open Growth
open Summator (Valid mass)
universe u v
variable {K:Type u} [Field K] [LinearOrder K] {ι:Sort v}
class Attains (S:(ι→K)→K) [Summator S] (full:Bool)
    (Q:outParam ((ι→Prop)→Prop)):Prop where
  sure {p}:(∀ i,p i)→Q p
  bound {p f}:Q p→Valid S f →
    (mass S=0∧S f=0) ∨
    (0 < mass S ∧ ∃ i,p i∧S f ≤ mass S*f i)
namespace Attains
variable (S:(ι→K)→K) [Summator S] (full:Bool)
  {Q:(ι→Prop)→Prop} [t:Attains S full Q]
include t
variable {p:ι→Prop} {f g:ι→K}
lemma diff (h:Q p) (hf:Valid S f) (hg:Valid S g) :
    (mass S=0∧S f - S g=0) ∨
    (0 < mass S ∧ ∃ i,p i∧S f - S g ≤ mass S*(f i - g i)):=by
  have k:=Sums.sub S (Sums.self S f hf) (Sums.self S g hg)
  rw [← k.eq]
  exact t.bound h k.valid
variable [IsStrictOrderedRing K]
lemma le (h:Q p) (hf:Valid S f) (hg:Valid S g) (r:∀ i,p i→f i≤g i) :
    S f≤S g:=by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · exact (sub_eq_zero.mp k.2).le
  · exact sub_nonpos.mp (k.trans (mul_nonpos_of_nonneg_of_nonpos e.le (sub_nonpos.mpr (r i hi))))
instance (priority:=low):Ascend S (· ≤ ·) full where
  Along:=Q
  surely:=t.sure
  lift _ {_ _} hf hg h:=le S full h hf hg fun _ e=>e
instance (priority:=low):Ascend S Eq full where
  Along:=Q
  surely:=t.sure
  lift _ {_ _} hf hg h:=(le S full h hf hg fun _ e=>e.le).antisymm
    (le S full h hg hf fun _ e=>e.ge)
instance (priority:=low) {m} [d:Display S m]:Ascend S (· < ·) full where
  Side:=0 < m
  Along:=Q
  surely:=t.sure
  lift pos {f g} hf hg h:=by
    rw [d.eq_mass] at pos
    rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
    · exact (pos.ne' k.1).elim
    · exact sub_neg.mp (k.trans_lt (mul_neg_of_pos_of_neg e (sub_neg.mpr hi)))
lemma ale {s} (h:Q p) (hf:Valid S f) (hg:Valid S g)
    (small:Grow s (mass S) 1) (r:∀ i,p i→AlmostLE s (f i) (g i)) :
    AlmostLE s (S f) (S g):=by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · exact AlmostLE.of_le (sub_eq_zero.mp k.2).le
  · have d:=((r i hi).mul_left_nonneg e.le small).add (AlmostLE.refl (S g - mass S*g i))
    rw [add_sub_cancel] at d
    exact (AlmostLE.of_le (by linarith only [k])).trans d
instance (priority:=low) (s) {m} [d:Display S m]:Ascend S (AlmostLE s) full where
  Side:=Grow s m 1
  Along:=Q
  surely:=t.sure
  lift small {_ _} hf hg h:=ale S full h hf hg (d.eq_mass ▸ small) fun _ e=>e
instance (priority:=low) (s) {m} [d:Display S m]:Ascend S (AlmostEq s) full where
  Side:=Grow s m 1
  Along:=Q
  surely:=t.sure
  lift small {_ _} hf hg h :=
    (ale S full h hf hg (d.eq_mass ▸ small) fun _ e=>e.le).antisymm
    (ale S full h hg hf (d.eq_mass ▸ small) fun _ e=>e.symm.le)
end Attains
end OAI.NumberTheory.RankCircuits.Tally
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth Filter ShelfModel Transfer Transfer.Prog Lift
def capMesh (G:Scale) (t:MeshIndex):=meshWeight t*G.v
variable {G:Scale}
lemma legal_capMesh:Legal G.capMesh:=by
  refine legal_fun fun W x h => ?_
  have e:Plot (fun i=>hval (x i)) :=
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto horizonN W)) h)
  exact Lift.plot_map₂ (fun a b:ℝ=>a*b) (Lift.plot_map₂ (fun a b:ℝ=>a/b)
    (Lift.plot_map (fun n:ℕ=>(n:ℝ)) e) (legal_auto horizonH W)) (legal_auto G.v W)
lemma capMesh_nonneg (t:MeshIndex):0≤G.capMesh t:=by
  exact mul_nonneg (meshWeight_bounds t).1 G.v_pos.le
lemma capMesh_mod (t:MeshIndex):G.Mod (G.capMesh t):=by
  exact (Mod.of_between G.mod_one (meshWeight_bounds t).1 (meshWeight_bounds t).2).mul (Grow.base_of_le le_rfl)
lemma capMesh_res_surject {x:G.R} (hx:0≤x) (h:x≤G.res G.v) :
    ∃ t,G.res (G.capMesh t)=x:=by
  obtain ⟨t,e⟩:=probeMesh_surject hx h
  refine ⟨t, ?_⟩
  unfold probeMesh probeDial res' at e
  unfold capMesh
  rw [res_mul (Mod.of_between G.mod_one (meshWeight_bounds t).1 (meshWeight_bounds t).2) (Grow.base_of_le le_rfl)]
  simpa only [zero_add,sub_zero] using e
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA HX Growth
def NSA.Scale.eye (g G:Scale):Obs G:=⟨min g G,min_le_right ..,1,zero_lt_one⟩
namespace HX
variable {g h G:Scale} {kx:Sig G} {C:HX G kx}
lemma Obs.eye_vanish {x:G.R} :
    (g.eye G).Vanish x↔g.Tiny x.val:=by
  change (min g G).Tiny x.val↔_
  rcases le_total g G with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e]
  refine ⟨fun h => ?_,fun h=>h.mono e⟩
  have x0:x=0:=vanish_top.mp h
  rw [x0,Scale.R.val_zero]
  exact g.tiny_zero
variable {X:C.Obj} {U V:X.Sub}
lemma Obj.Sub.leAt_eye:LeAt (g.eye G) U V↔g.Tiny (U.leak V).val:=by
  rw [leAt_iff_vanish,Obs.eye_vanish]
lemma LeAt.tiny (e:LeAt (g.eye G) U V):g.Tiny (U.leak V).val:=Obj.Sub.leAt_eye.mp e
lemma LeAt.weaken_eye (e:LeAt (g.eye G) U V) (hg:h≤g):LeAt (h.eye G) U V:=by
  exact Obj.Sub.leAt_eye.mpr (e.tiny.mono hg)
lemma EqAt.weaken_eye (e:EqAt (g.eye G) U V) (hg:h≤g):EqAt (h.eye G) U V :=
  ⟨e.1.weaken_eye hg,e.2.weaken_eye hg⟩
lemma LeAt.approx_dim (e:LeAt (g.eye G) U V):AlmostLE g.v U.dim.val V.dim.val:=by
  refine (AlmostLE.of_le (Scale.R.val_le.mpr (U.dim_le_add_leak V))).trans ?_
  apply AlmostEq.le
  unfold AlmostEq
  rw [Scale.R.val_add,add_sub_cancel_left]
  exact e.tiny
lemma EqAt.approx_dim (e:EqAt (g.eye G) U V):AlmostEq g.v U.dim.val V.dim.val:=by
  exact e.1.approx_dim.antisymm e.2.approx_dim
private lemma tiny_reverse_dim {a b c:Hy ℝ}
    (h:g.Tiny (b-c)) (e:AlmostLE g.v a b) (p:0≤a-c) :
    g.Tiny (a-c):=by
  have he:g.Tiny (max (a-b) 0):=e
  have u:a-c ≤ max (a-b) 0+(b-c):=by
    calc
      a-c=(a-b)+(b-c):=(sub_add_sub_cancel a b c).symm
      _≤_:=add_le_add_left (le_max_left _ _) _
  have v:=he.add h
  have l : |a-c| ≤ |max (a-b) 0+(b-c)| := by
    rw [abs_of_nonneg p,abs_of_nonneg (p.trans u)]
    exact u
  exact Grow.trans_much (Grow.of_abs_le l) v
lemma LeAt.eq_of_approx_dim (e:LeAt (g.eye G) U V)
    (d:AlmostLE g.v V.dim.val U.dim.val):EqAt (g.eye G) U V:=by
  refine ⟨e,Obj.Sub.leAt_eye.mpr ?_⟩
  have u:=e.tiny
  have v:=(Scale.R.val_le (x:=(0:G.R)) (y:=V.leak U)).mpr (V.leak_nonneg U)
  rw [Obj.Sub.leak,Scale.R.val_sub,inf_comm U V] at u
  rw [Obj.Sub.leak,Scale.R.val_sub,Scale.R.val_zero] at v
  rw [Obj.Sub.leak,Scale.R.val_sub]
  exact tiny_reverse_dim (a:=V.dim.val) (b:=U.dim.val) (c:=(V⊓U).dim.val) u d v
end HX
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tally
open Growth NSA NSA.HMeasure
universe u v
variable {I:Obj.{u}} {J:Obj.{v}} {G:Scale} (μ:HMeasure I)
abbrev moderateRes (G:Scale) (x:(fixed Real)) (_:G.Mod x):G.R:=G.res x
lemma legal_moderateRes:Legal (moderateRes G):=Scale.legal_res'
class Support (μ:HMeasure I) (s:outParam (HFinset I)):Prop where
  eq:supp μ=s
instance (priority:=low):Support μ (supp μ):=⟨rfl⟩
instance (s:HFinset I):Support (count s) s:=⟨supp_count s⟩
variable [SlimSupport μ]
section Hyper
instance:Summator (heval μ) where
  Valid:=Legal
  valid_const x:=legalK x
  valid_add hf hg:=legalR₂ (· + ·) hf hg
  valid_mul x {_} hf:=legalR₂ (· * ·) (legalK x) hf
  mass:=mass μ
  map_const:=heval_const μ
  map_add:=heval_add μ
  map_mul x {_}:=heval_mul μ x
instance (priority:=low):Display (heval μ) (mass μ):=⟨rfl⟩
instance (P:HDist I) [SlimSupport (HDist.measure P)]:Display (hexpect P) 1:=⟨(HDist.mass_eq P).symm⟩
instance (s:HFinset I) [SlimSupport (count s)]:Display (hsumOn s) (HFinset.card s:(fixed Real)) :=
  ⟨(mass_count s).symm⟩
instance (priority:=high) [HFinite I] [Testable I]:Display (hsum (I:=I)) (hcard I:(fixed Real)) :=
  ⟨(by rw [← HFinset.card_univ];exact (mass_count _).symm)⟩
instance {s} [h:Support μ s]:Attains (heval μ) false (fun p=>∀ i∈s,p i) where
  sure k i _:=k i
  bound {p f} hp hf:=by
    rcases heval_bounds μ hf with b | ⟨pos,_,_,i,hi,_,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩
instance (ν:HMeasure J) [SlimSupport ν] :
    Exchange (heval μ) (heval ν) where
  Side:=Legal
  swap {f} h _:=⟨h.flipPair.innerEval ν,(heval_comm ν μ h).symm⟩
end Hyper
section Residue
instance [G.ModMass μ]:Summator (reval (G:=G) μ) where
  Valid:=Legal
  valid_const x:=legalK x
  valid_add hf hg:=legal_bin Scale.legal_add hf hg
  valid_mul x {_} hf:=legal_bin Scale.legal_mul (legalK x) hf
  mass:=moderateRes G _ (G.mod_mass μ)
  map_const:=reval_const μ
  map_add:=reval_add μ
  map_mul x {_}:=reval_mul μ x
instance (priority:=low) [G.ModMass μ] :
    Display (reval μ) (moderateRes G _ (G.mod_mass μ)):=⟨rfl⟩
instance (P:HDist I) [SlimSupport (HDist.measure P)]:Display (rexpect (G:=G) P) 1:=by
  constructor
  change 1=G.res (mass (HDist.measure P))
  rw [HDist.mass_eq,Scale.res_one]
instance (s:HFinset I) [SlimSupport (count s)] [G.ModMass (count s)] :
    Display (reval (count s))
      (moderateRes G (HFinset.card s) (by rw [← mass_count];exact G.mod_mass _)) :=
  ⟨congrArg G.res (mass_count s).symm⟩
instance (priority:=high) [HFinite I] [Testable I] [G.ModMass (count (HFinset.univ I))] :
    Display (reval (count (HFinset.univ I))) (moderateRes G (hcard I)
      (by rw [← HFinset.card_univ, ← mass_count];exact G.mod_mass _)) :=
  ⟨congrArg G.res (by rw [mass_count,HFinset.card_univ])⟩
variable [G.ModMass μ]
lemma interval {f:I→G.R} (hf:Legal f) :
    (G.res (mass μ)=0∧reval μ f=0) ∨
    (0<G.res (mass μ) ∧ ∃ i∈supp μ,reval μ f≤G.res (mass μ)*f i):=by
  have e:0≤G.res (mass μ):=by
    rw [← reval_one μ]
    exact reval_nonneg μ (legalK 1) (fun _=>zero_le_one)
  have:Testable (SupportObj μ):=SlimSupport.test
  by_cases ne:Nonempty (SupportObj μ)
  · have l:Legal (fun i:SupportObj μ=>f (ival i)):=legal_subfun hf
    obtain ⟨j,hj⟩:=l.exists_max
    have u:reval μ f≤G.res (mass μ)*f (ival j):=by
      rw [← reval_const]
      refine reval_mono_on μ hf (legalK _) fun i hi => ?_
      simpa using hj (isub i (HFinset.mem_pred.mpr hi))
    rcases e.eq_or_lt with z|p
    · have n:Legal (fun i:SupportObj μ => -f (ival i)) :=
        legal_fun fun _ _ h=>Scale.legal_neg.map (l.map h)
      obtain ⟨k,hk⟩:=n.exists_max
      have d:G.res (mass μ)*f (ival k)≤reval μ f:=by
        rw [← reval_const]
        refine reval_mono_on μ (legalK _) hf fun i hi => ?_
        simpa using hk (isub i (HFinset.mem_pred.mpr hi))
      rw [← z,zero_mul] at u d
      exact .inl ⟨z.symm,u.antisymm d⟩
    · exact .inr ⟨p,_,HFinset.mem_pred.mp (ival_mem j),u⟩
  · have emp (i:I) (h:i∈supp μ):False :=
      ne ⟨isub i (HFinset.mem_pred.mpr h)⟩
    left
    constructor
    · rw [← reval_one μ,← reval_zero μ]
      exact reval_congr μ (legalK _) (legalK _) fun i h=>(emp i h).elim
    · rw [← reval_zero μ]
      exact reval_congr μ hf (legalK _) fun i h=>(emp i h).elim
instance {s} [h:Support μ s] :
    Attains (reval (G:=G) μ) false (fun p=>∀ i∈s,p i) where
  sure k i _:=k i
  bound {p f} hp hf:=by
    rcases interval μ hf with b | ⟨pos,i,hi,b⟩
    · exact .inl b
    · exact .inr ⟨pos,i,hp i (h.eq ▸ hi),b⟩
instance (ν:HMeasure J) [SlimSupport ν] [G.ModMass ν] :
    Exchange (reval (G:=G) μ) (reval ν) where
  Side:=Legal
  swap {f} h _:=⟨h.flipPair.innerReval ν,(reval_comm ν μ h).symm⟩
end Residue
end OAI.NumberTheory.RankCircuits.Tally
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
private lemma exists_min {a b:G.R} (ab:a≤b)
    {f:G.R→G.R} (h:Legal f) :
    ∃ x,a≤x∧x≤b ∧ ∀ y,a≤y→y≤b→f x≤f y:=by
  simpa using Legal.max_interval (f:=fun x => -f x) (legal_fun fun _ _ hx=>Scale.legal_neg.map (h.map hx)) ab
namespace Obj.Sub
variable {s t:G.R}
lemma depth_mono (e:U≤V) (t:G.R):U.depth t≤V.depth t:=by
  rw [depth_ker,depth_ker]
  exact dim_mono (inf_le_inf_right _ e)
lemma depth_mono_time (U:X.Sub) (e:s≤t):U.depth s≤U.depth t :=
  sub_le_sub le_rfl (dim_mono (U.roll_anti e))
lemma depth_nonneg (U:X.Sub) (t:G.R):0≤U.depth t:=by rw [depth_ker];exact dim_nonneg _
lemma depth_le (U:X.Sub) (t:G.R):U.depth t≤U.dim :=
  sub_le_self _ (dim_nonneg _)
lemma depth_zero (U:X.Sub):U.depth 0=0:=by simp [depth]
lemma depth_roll (U:X.Sub) (s0:0 ≤ s) (t0:0≤t) :
    (U.roll s).depth t=U.depth (s+t) - U.depth s:=by
  simp [depth,roll_roll _ s0 t0]
private lemma half (U:X.Sub) {a x b:G.R}
    (a0:0≤a) (ax:a≤x) (e:a+b=2*x) :
    U.depth a+U.depth b≤2*U.depth x:=by
  have h:=depth_mono (U.roll_anti ax) (x-a)
  rw [depth_roll _ (a0.trans ax) (sub_nonneg.mpr ax),
    depth_roll _ a0 (sub_nonneg.mpr ax),
    show x+(x-a)=b by linarith,add_sub_cancel] at h
  linarith
lemma depth_concave (U:X.Sub) {a b x:G.R}
    (a0:0≤a) (ax:a≤x) (xb:x≤b) :
    (b-x)*U.depth a+(x-a)*U.depth b≤(b-a)*U.depth x:=by
  obtain ⟨y,ay,yb,f⟩:=exists_min (ax.trans xb)
    (show Legal (fun y=>(b-a)*U.depth y - ((b-y)*U.depth a+(y-a)*U.depth b)) from
      legal_fun fun I y h =>
        (Scale.legal_sub.map
          ((Scale.legal_mul.map (legal_auto (b-a) I)).app
            (((Obj.Sub.legal_depth.map (legal_auto X I)).app (legal_auto U I)).app h))).app
          ((Scale.legal_add.map
            ((Scale.legal_mul.map ((Scale.legal_sub.map (legal_auto b I)).app h)).app
              (legal_auto (U.depth a) I))).app
            ((Scale.legal_mul.map ((Scale.legal_sub.map h).app (legal_auto a I))).app
              (legal_auto (U.depth b) I))))
  rcases le_total (2*y) (a+b) with h|h
  · (have j:=mul_le_mul_of_nonneg_left (U.half (b:=2*y-a) a0 ay (by linarith)) (sub_nonneg.mpr (ax.trans xb));have k:=f (2*y-a) (by linarith) (by linarith);linarith only [j,k,f x ax xb])
  · (have j:=mul_le_mul_of_nonneg_left (U.half (a:=2*y-b) (x:=y) (b:=b) (by linarith) (by linarith) (by linarith)) (sub_nonneg.mpr (ax.trans xb));have k:=f (2*y-b) (by linarith) (by linarith);linarith only [j,k,f x ax xb])
lemma depth_ratio (U:X.Sub) (s0:0 ≤ s) (st:s≤t) :
    s*U.depth t≤t*U.depth s:=by
  simpa only [depth_zero,mul_zero,zero_add,sub_zero] using U.depth_concave le_rfl s0 st
lemma depth_image_le (f:Hom X Y) (U:X.Sub) (t:G.R) :
    (f.image U).depth t≤U.depth t:=by
  have:=f.leak_image_le U (U.roll t)
  rw [f.image_roll,leak,inf_eq_right.mpr (roll_le_self ..),leak,
    inf_eq_right.mpr (roll_le_self ..)] at this
  exact this
lemma eq_bot_of_full_roll (nilp:U.roll B = ⊥) (pos:0<s)
    (full:U≤U.roll s):U = ⊥ := by
  rcases le_total B s with e|e
  · exact bot_unique (full.trans ((roll_anti U e).trans (le_of_eq nilp)))
  rw [← dim_eq_zero]
  have h:=U.depth_ratio pos.le e
  rw [depth,nilp,dim_bot,depth,(roll_le_self ..).antisymm full] at h
  nlinarith [U.dim_nonneg]
lemma le_of_full_roll (nilp:U.roll B≤V) (pos:0<s)
    (full:U≤U.roll s⊔V):U≤V:=by
  rw [← V.proj_ker, ← Hom.preimage_bot, ← Hom.image_le]
  apply le_of_eq (eq_bot_of_full_roll (B:=B) ?_ pos ?_)
  · rw [← Hom.image_roll]
    apply bot_unique
    simpa only [Hom.image_le,Hom.preimage_bot,proj_ker] using nilp
  · rw [← Hom.image_roll,Hom.image_le,Hom.preimage_image,proj_ker,sup_comm]
    exact full
lemma free_of_interval (b:0≤B) (h:∀ t,0≤t→t≤B →
    (U.roll t).dim=(B - t)*m):U.Free B m:=by
  have e:U.roll B = ⊥ := dim_eq_zero.mp (by rw [h B b le_rfl];ring)
  refine ⟨b, ?_⟩
  intro t
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,sub_zero,max_eq_left b,roll_nonpos _ ht]
    simpa using h 0 le_rfl b
  rw [max_eq_left ht]
  rcases le_total t B with g|g
  · rw [max_eq_left (sub_nonneg.mpr g)];exact h t ht g
  rw [max_eq_right (sub_nonpos.mpr g),bot_unique ((roll_anti U g).trans (le_of_eq e))]
  simp
lemma roll_chord (e:U.roll B = ⊥) (dim:U.dim=B*m)
    (t0:0≤t) (tb:t≤B) :
    (U.roll t).dim≤(B - t)*m:=by
  rcases (t0.trans tb).eq_or_lt with h|h
  · have:t=B:=by linarith
    rw [this,e];simp
  have g:=U.depth_ratio t0 tb
  rw [depth,depth,e,dim_bot] at g
  nlinarith
lemma free_of_lower (b:0≤B) (dim:U.dim=B*m) (e:U.roll B = ⊥)
    (h:∀ t,0≤t→t≤B→(B - t)*m≤(U.roll t).dim) :
    U.Free B m:=free_of_interval b fun t ht tb=>(roll_chord e dim ht tb).antisymm (h t ht tb)
lemma free_of_one (dim:U.dim=B*m) (e:U.roll B = ⊥)
    (s0:0<s) (sb:s<B)
    (h:(B-s)*m≤(U.roll s).dim) :
    U.Free B m:=by
  have b:=s0.trans sb
  have lo (t) (st:s≤t):U.depth t≤t*m:=by
    (have u:U.depth s ≤ s*m:=(by unfold depth;linarith);apply le_of_mul_le_mul_left _ s0;linarith only [U.depth_ratio s0.le st,mul_le_mul_of_nonneg_left u (s0.le.trans st)])
  apply free_of_lower b.le dim e
  intro t ht tb
  rcases le_total s t with st|ts
  · (simp only [depth] at *; linarith [lo t st])
  have g:=U.depth_concave ht ts sb.le
  have dB:U.depth B=B*m:=by simp [depth,dim,e]
  (simp only [depth] at *; nlinarith [lo s le_rfl,(B-t)*(s*m),(B-s)*(t*m)])
lemma free_of_ker (dim:U.dim=B*m) (e:U.roll B = ⊥)
    (s0:0<s) (sb:s<B)
    (h:U⊓X.rollKer s≤U.roll (B-s)) :
    U.Free B m:=by
  have n:B-s<B:=by linarith
  have p:0<B-s:=by positivity
  apply free_of_one dim e s0 sb
  rw [dim_roll]
  linarith [dim_mono h,roll_chord e dim p.le n.le]
end Obj.Sub
namespace Obj
variable {s t:G.R}
lemma depth_mono (X:C.Obj) (e:s≤t):X.depth s≤X.depth t :=
  Sub.depth_mono_time ⊤ e
lemma depth_nonneg (X:C.Obj) (t:G.R):0≤X.depth t:=Sub.depth_nonneg ⊤ _
lemma depth_le (X:C.Obj) (t:G.R):X.depth t≤X.dim:=Sub.depth_le ⊤ _
lemma depth_zero (X:C.Obj):X.depth 0=0:=Sub.depth_zero ⊤
lemma depth_concave (X:C.Obj) {a b x:G.R}
    (a0:0≤a) (ax:a≤x) (xb:x≤b) :
    (b-x)*X.depth a+(x-a)*X.depth b≤(b-a)*X.depth x :=
  Sub.depth_concave ⊤ a0 ax xb
lemma depth_ratio (X:C.Obj) (s0:0 ≤ s) (st:s≤t) :
    s*X.depth t≤t*X.depth s:=Sub.depth_ratio ⊤ s0 st
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
namespace Obj.Sub
lemma depth_image (f:Hom X Y) (U:X.Sub) (t:G.R) :
    (f.image U).depth t=U.leak (f.ker⊔U.roll t):=by
  rw [← Hom.preimage_image, ← Hom.leak_image,Hom.image_roll,leak,
    inf_eq_right.mpr (roll_le_self ..)]
  rfl
lemma dim_roll_image (f:Hom X Y) (U:X.Sub) (t:G.R) :
    ((f.image U).roll t).dim=(U.roll t).leak f.ker:=by
  rw [← Hom.image_roll,← leak_bot,Hom.leak_image,Hom.preimage_bot]
lemma Free.inf_roll (u:U.Free B m) (v:V.Free B k) (h:U≤V) (t:G.R) :
    U⊓V.roll t=U.roll t:=by
  have e:=u.inf_ker (B-t)
  have e':=v.inf_ker (B-t)
  rw [sub_sub_cancel] at e e'
  rw [← e', ← inf_assoc,inf_eq_left.mpr h,e]
lemma free_of_ker_image (f:Hom X Y) (u:(U⊓f.ker).Free B m)
    (v:(f.image U).Free B k) (e:U.roll B = ⊥) :
    U.Free B (m+k):=by
  apply free_of_lower u.nonneg _ e
  · intro t ht tb
    have h:=dim_mono (show (U⊓f.ker).roll t≤U.roll t⊓f.ker from
      le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
    rw [u.dim_roll] at h
    have d:=v.dim_roll t
    rw [dim_roll_image,leak] at d
    (rw [max_eq_left ht,max_eq_left (sub_nonneg.mpr tb)] at h d;linarith)
  · rw [mul_add, ← u.dim, ← v.dim,f.dim_inf_ker_add_image]
lemma Free.image (u:U.Free B m) (f:Hom X Y) (v:(U⊓f.ker).Free B k) :
    (f.image U).Free B (m-k) where
  nonneg:=u.nonneg
  dim_roll t:=by
    have e:(U⊓f.ker).roll t=U.roll t⊓f.ker:=by
      rw [← v.inf_roll u inf_le_left,inf_comm U,inf_assoc,
        inf_eq_right.mpr (roll_le_self ..),inf_comm]
    rw [dim_roll_image,leak,← e,v.dim_roll,u.dim_roll]
    ring
lemma Free.roll_inf_ker (u:U.Free B m) (f:Hom X Y)
    (w:(f.image U).Free B k) (t:G.R) :
    U.roll t⊓f.ker=(U⊓f.ker).roll t:=by
  apply le_antisymm _ (le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
  intro s x hx'
  obtain ⟨rx,kx⟩:=mem_inf.mp hx'
  obtain ⟨x,hx,rfl⟩:=mem_roll.mp rx
  have e:(f.image (U⊓X.rollKer t)).contains (f x):=by
    rw [u.inf_ker,f.image_roll, ← w.inf_ker,mem_inf]
    exact ⟨f.mem_image_of_mem hx,by rwa [mem_rollKer, ← Hom.apply_roll, ← Hom.mem_ker]⟩
  obtain ⟨y,hy,g⟩:=Hom.mem_image.mp e
  obtain ⟨hy,hk⟩:=mem_inf.mp hy
  exact mem_roll.mpr ⟨x-y,mem_inf.mpr ⟨U.sub_mem hx hy,by simp [g]⟩,
    by simp [mem_rollKer.mp hk]⟩
lemma Free.kernel (u:U.Free B m) (f:Hom X Y) (w:(f.image U).Free B k) :
    (U⊓f.ker).Free B (m-k) where
  nonneg:=u.nonneg
  dim_roll t:=by
    have e:=dim_roll_image f U t
    rw [w.dim_roll,leak,u.dim_roll,u.roll_inf_ker _ w] at e
    linarith
lemma free_image_iff {f:Hom X Y} (h:f.Injective) :
    (f.image U).Free B m↔U.Free B m:=by
  have eq (t:G.R):((f.image U).roll t).dim=(U.roll t).dim:=by
    rw [← f.image_roll,h.dim_image]
  constructor <;> intro e <;> refine ⟨e.nonneg,fun t => ?_⟩
  · rw [← eq,e.dim_roll]
  · rw [eq,e.dim_roll]
lemma free_obj:U.obj.Free B m↔U.Free B m:=by
  rw [Obj.Free, ← free_image_iff U.inc_injective,Hom.image_top,inc_range]
lemma depth_obj (U:X.Sub) (t:G.R):U.obj.depth t=U.depth t:=by
  rw [Obj.depth, ← U.inc_injective.dim_image,Hom.image_rollIm,inc_range,dim_obj];rfl
lemma depth_quo (U:X.Sub) (t:G.R) :
    U.quo.depth t=(⊤ : X.Sub).leak (U⊔X.rollIm t):=by
  have:=depth_image U.proj ⊤ t
  rwa [Hom.image_top,U.proj_surjective.range,proj_ker] at this
lemma Free.quo (u:U.Free B m) (h:X.Free B k):U.quo.Free B (k-m):=by
  have:=h.image U.proj (k:=m) (by simpa)
  rwa [Hom.image_top,U.proj_surjective.range] at this
lemma Free.mass_eq (u:U.Free B m) (h:U.dim=B*k):U.Free B k:=by
  apply free_of_interval u.nonneg
  intro t t0 tb
  rw [u.dim_roll]
  (rw [max_eq_left t0,max_eq_left (sub_nonneg.mpr tb)];by_cases hb:B=0 <;> first | (rw [show B-t=0 by linarith];simp) | (rw [mul_left_cancel₀ hb (u.dim.symm.trans h)]))
lemma Free.div (u:U.Free B m):U.Free B (U.dim/B) :=
  u.mass_eq (by (by_cases hb:B=0 <;> first | (rw [u.dim,hb];simp) | exact (mul_div_cancel₀ U.dim hb).symm))
lemma free_of_summand (w:(U⊔V).Free B k) (disj:U⊓V = ⊥) (dim:U.dim=B*m) :
    U.Free B m:=by
  have z:((U⊔V).roll B) = ⊥ := w.kill
  rw [roll_sup,sup_eq_bot_iff] at z
  apply free_of_lower w.nonneg dim z.1
  intro t t0 tb
  have d:V.dim=B*(k-m):=by
    have:=dim_inf_add_sup U V
    rw [disj,dim_bot,w.dim] at this
    linarith
  have h:=w.dim_roll t
  rw [roll_sup] at h
  (rw [max_eq_left t0,max_eq_left (sub_nonneg.mpr tb)] at h;linarith [roll_chord z.2 d t0 tb,dim_inf_add_sup (U.roll t) (V.roll t),dim_nonneg (U.roll t⊓V.roll t)])
lemma Free.image_prefix (u:U.Free B m) {t:G.R} (t0:0≤t) (tb:t≤B)
    (f:Hom X Y) (e:U⊓f.ker=U.roll t) :
    (f.image U).Free t m:=by
  apply free_of_interval t0
  intro r r0 rt
  have eq:U.roll r⊓f.ker=U.roll t :=
    le_antisymm ((inf_le_inf_right _ (roll_le_self ..)).trans (le_of_eq e))
      (le_inf (roll_anti U rt) (by rw [← e];exact inf_le_right))
  rw [dim_roll_image,leak,eq,u.dim_roll,u.dim_roll]
  rw [max_eq_left t0,max_eq_left r0,max_eq_left (sub_nonneg.mpr tb),
    max_eq_left (sub_nonneg.mpr (rt.trans tb))]
  ring
lemma Free.proj_prefix (u:U.Free B m) (h:X.Free B k)
    {t:G.R} (t0:0≤t) (tb:t≤B) :
    ((X.rollIm t).proj.image U).Free t m :=
  u.image_prefix t0 tb _ (by rw [proj_ker,u.inf_rollIm h])
end Obj.Sub
lemma Obj.Free.quo_prefix (h:X.Free B m) {t:G.R} (t0:0≤t) (tb:t≤B) :
    (X.rollIm t).quo.Free t m:=by
  have:=h.proj_prefix h t0 tb
  rwa [Hom.image_top,(X.rollIm t).proj_surjective.range] at this
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open EC
variable {m:ℕ} [NeZero m]
def strip (m b r:ℕ):Finset (ZMod m) :=
  (Finset.range (m/b+2)).biUnion fun i =>
    (Finset.Icc (-(r:ℤ)) r).image fun t:ℤ=>((i*b:ℕ):ZMod m)+t
omit [NeZero m] in
lemma strip_count (b r:ℕ) :
    (strip m b r).card≤(m/b+2)*(2*r+1):=by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _=>Finset.card_image_le).trans ?_)
  rw [Finset.sum_const,Finset.card_range,Int.card_Icc,smul_eq_mul]
  gcongr;omega
lemma peel {b r:ℕ} (hp:0<b) {x y:ZMod m} (ok:x∉strip m b r)
    (dy:(y-x).valMinAbs.natAbs≤r):y.val/b=x.val/b:=by
  let q:=x.val/b
  have low:q*b≤x.val:=Nat.div_mul_le_self ..
  have high:x.val<(q+1)*b:=(Nat.div_lt_iff_lt_mul hp).mp (lt_add_one q)
  have qm:q ≤ m/b:=Nat.div_le_div_right x.val_lt.le
  have far (a i:ℕ) (hi:i < m/b+2) (e:(a:ZMod m) = ↑(i*b)) :
      ¬ (-(r:ℤ)≤(x.val:ℤ) - a∧(x.val:ℤ) - a≤r):=by
    intro t
    refine ok (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_image.mpr
      ⟨_,Finset.mem_Icc.mpr t, ?_⟩⟩)
    rw [←e]
    simp
  have lo:q*b+r<x.val:=by
    have:=far (q*b) q (by omega) rfl;omega
  have hi:x.val+r<(q+1)*b:=by
    have:=far ((q+1)*b) (q+1) (by omega) rfl;omega
  have sz:x.val+r < m:=by
    have g:=far m 0 (Nat.succ_pos _) (by simp)
    have:=x.val_lt;omega
  let k:=(x.val:ℤ)+(y-x).valMinAbs
  have lk:0≤k:=by omega
  have cast:(k.toNat:ZMod m)=y:=by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg lk]
    simp [k,ZMod.coe_valMinAbs]
  have gy:y.val=k.toNat:=cast ▸ ZMod.val_natCast_of_lt (by omega)
  rw [gy]
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (show k.toNat<(q+1)*b by omega))
  · exact (Nat.le_div_iff_mul_le hp).mpr (show q*b≤k.toNat by omega)
lemma span_div {b:ℕ} (hp:0<b) {x y:ZMod m}
    (h:x.val/b=y.val/b):(y-x).valMinAbs.natAbs≤b:=by
  have half (x y:ZMod m) (h:x.val/b=y.val/b) (le:x.val≤y.val) :
      (y-x).valMinAbs.natAbs≤b:=by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    apply le_trans (min_le_left ..)
    have cast:((y.val-x.val:ℕ):ZMod m)=y-x:=by rw [Nat.cast_sub le];simp
    rw [← cast,ZMod.val_natCast_of_lt ((Nat.sub_le ..).trans_lt y.val_lt)]
    have lo:=Nat.div_mul_le_self x.val b
    have hi:y.val<(x.val/b+1)*b:=(Nat.div_lt_iff_lt_mul hp).mp (by rw [h];exact lt_add_one _)
    rw [add_mul,one_mul] at hi;omega
  rcases le_total x.val y.val with le|le
  · exact half x y h le
  rw [← neg_sub x y,ZMod.natAbs_valMinAbs_neg]
  exact half y x h.symm le
lemma grid_distance (x:Grid m) :
    m * ‖(x:Pt)‖ =
      max |((Grid.ofPair.symm x).1.valMinAbs:ℝ)|
          |((Grid.ofPair.symm x).2.valMinAbs:ℝ)| := by
  obtain ⟨⟨a,b⟩,rfl⟩:=Grid.ofPair.surjective x
  rw [Grid.ofPair.symm_apply_apply]
  have e:=Grid.pair_intCast (n:=m) a.valMinAbs b.valMinAbs
  rw [ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at e
  have mp:(0:ℝ) < m:=by exact_mod_cast NeZero.pos m
  change _ * ‖(Grid.pair (a,b):Pt)‖ = _
  have hz : ‖Z.mk (a.valMinAbs/m) (b.valMinAbs/m)‖ =
      max |(a.valMinAbs:ℝ)| |(b.valMinAbs:ℝ)| / m:=by
    rw [Z.norm_def,Z.u_mk,Z.v_mk,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
      abs_of_pos mp,max_div_div_right mp.le]
  rw [e,norm_pr,hz,mul_div_cancel₀ _ mp.ne']
  rw [hz,div_le_iff₀ mp,max_le_iff]
  have hh (y:ZMod m) : |(y.valMinAbs:ℝ)| ≤ 1/2*m:=by
    have:y.valMinAbs.natAbs*2 ≤ m:=(Nat.le_div_iff_mul_le (by decide)).mp (ZMod.natAbs_valMinAbs_le y)
    have : |(y.valMinAbs:ℝ)| * 2 ≤ m:=by simpa using Nat.cast_le (α:=ℝ) |>.mpr this
    linarith
  exact ⟨hh _,hh _⟩
lemma close_iff (x y:Grid m) (r:ℕ) :
    m*dist (y:Pt) (x:Pt)≤(r:ℝ) ↔
      ((Grid.ofPair.symm y).1 - (Grid.ofPair.symm x).1).valMinAbs.natAbs≤r ∧
      ((Grid.ofPair.symm y).2 - (Grid.ofPair.symm x).2).valMinAbs.natAbs≤r:=by
  rw [dist_eq_norm, ← AddSubgroup.coe_sub,grid_distance,map_sub,max_le_iff]
  simp only [Prod.fst_sub,Prod.snd_sub, ←Int.cast_abs, ←Int.natCast_natAbs,
    Int.cast_natCast,Nat.cast_le]
variable (a:ℕ) (s:Grid m ≃ Grid m)
abbrev Bin (m a:ℕ):=Fin (m/a+1)×Fin (m/a+1)
def segment (x:ZMod m):Fin (m/a+1) :=
  ⟨x.val/a,Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le)⟩
def bin (x:Grid m):Bin m a :=
  (segment a (Grid.ofPair.symm (s x)).1,segment a (Grid.ofPair.symm (s x)).2)
def face {m a} (j:Bin m a):ℕ×ℕ:=(j.1.val/a,j.2.val/a)
@[simp] lemma faced (x:Grid m) :
    face (bin a s x) =
      ((Grid.ofPair.symm (s x)).1.val/(a*a),(Grid.ofPair.symm (s x)).2.val/(a*a)):=by
  simp [face,bin,segment,Nat.div_div_eq_div_mul]
open Finset Classical
def rim (r:ℕ):Finset (Grid m) :=
  ((strip m (a*a) r ×ˢ univ) ∪ (univ ×ˢ strip m (a*a) r)).map
    (Grid.ofPair.toEquiv.trans s.symm).toEmbedding
end OAI.NumberTheory.RankCircuits.Glaze
end
noncomputable section
namespace OAI.NumberTheory.RFS.Photon
open OAI.NumberTheory.RankCircuits EC
variable {m d D:ℕ} [NeZero m] [NeZero d] [NeZero D]
def head (_h:m ∣ d) (x:ZMod d):ZMod m :=
  ((x.val/(d/m):ℕ):ZMod m)
lemma head_val (h:m ∣ d) (x:ZMod d) :
    (head h x).val=x.val/(d/m):=by
  have hp:0<d/m:=Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  unfold head
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul hp,Nat.mul_div_cancel' h]
  exact x.val_lt
omit [NeZero m] [NeZero d] in
lemma head_natCast (h:m ∣ d) (n:ℕ) :
    head h (n:ZMod d)=((n/(d/m):ℕ):ZMod m):=by
  rw [head,ZMod.val_natCast,show n % d=n % (m*(d/m)) by rw [Nat.mul_div_cancel' h],
    Nat.mod_mul_left_div_self,ZMod.natCast_mod]
lemma head_head (h:m ∣ d) (g:d ∣ D) (x:ZMod D) :
    head h (head g x)=head (h.trans g) x:=by
  have e:D/d*(d/m)=D/m:=by
    rw [← mul_left_inj' (NeZero.ne m),mul_assoc,Nat.div_mul_cancel h,Nat.div_mul_cancel g,
      Nat.div_mul_cancel (h.trans g)]
  rw [head,head_val,Nat.div_div_eq_div_mul,e];rfl
def incZ (_h:m ∣ d) (x:ZMod m):ZMod d:=((d/m*x.val:ℕ):ZMod d)
lemma head_add (h:m ∣ d) (x:ZMod d) (y:ZMod m) :
    head h (x+incZ h y)=head h x+y:=by
  have hp:0<d/m:=Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  rw [← ZMod.natCast_zmod_val x,incZ, ← Nat.cast_add,head_natCast,head_natCast,
    Nat.add_mul_div_left _ _ hp,Nat.cast_add,ZMod.natCast_zmod_val]
lemma incZ_circle (h:m ∣ d) (x:ZMod m) :
    ZMod.toAddCircle (incZ h x)=ZMod.toAddCircle x:=by
  rw [incZ,ZMod.toAddCircle_natCast]
  conv_rhs=>rw [← ZMod.natCast_zmod_val x,ZMod.toAddCircle_natCast]
  have e:((d/m:ℕ):ℝ)*m=d:=by exact_mod_cast Nat.div_mul_cancel h
  have hd:(d:ℝ)≠0:=by exact_mod_cast NeZero.ne d
  have hm:(m:ℝ)≠0:=by exact_mod_cast NeZero.ne m
  congr 1
  rw [Nat.cast_mul,div_eq_div_iff hd hm,mul_right_comm,e,mul_comm]
lemma coord_inc (h:m ∣ d) (x:Grid m) :
    Grid.ofPair.symm (Grid.inc h x) =
      (incZ h (Grid.ofPair.symm x).1,incZ h (Grid.ofPair.symm x).2):=by
  obtain ⟨p,rfl⟩:=Grid.ofPair.surjective x
  rw [Grid.ofPair.symm_apply_apply,AddEquiv.symm_apply_eq]
  apply Subtype.ext
  apply Pt.coord.injective
  simp [Grid.ofPair,Grid.coord_pair,incZ_circle]
def snap (h:m ∣ d) (x:Grid d):Grid m :=
  Grid.ofPair (head h (Grid.ofPair.symm x).1,head h (Grid.ofPair.symm x).2)
@[simp] lemma snap_zero (h:m ∣ d):snap h 0=0:=by
  simp [snap,head, ← Prod.mk_zero_zero]
lemma snap_add (h:m ∣ d) (x:Grid d) (y:Grid m) :
    snap h (x+Grid.inc h y)=snap h x+y:=by
  apply Grid.ofPair.symm.injective
  ext <;> simp [snap,coord_inc,head_add]
@[simp] lemma snap_inc (h:m ∣ d) (y:Grid m):snap h (Grid.inc h y)=y:=by
  simpa using snap_add h 0 y
@[simp] lemma snap_self (x:Grid m):snap (dvd_refl m) x=x :=
  snap_inc (dvd_refl m) x
lemma snap_snap (h:m ∣ d) (g:d ∣ D) (x:Grid D) :
    snap h (snap g x)=snap (h.trans g) x:=by simp [snap,head_head]
lemma snap_eq (h:m ∣ d) (x y:Grid d) :
    snap h x=snap h y ↔
      (Grid.ofPair.symm x).1.val/(d/m)=(Grid.ofPair.symm y).1.val/(d/m) ∧
      (Grid.ofPair.symm x).2.val/(d/m)=(Grid.ofPair.symm y).2.val/(d/m):=by
  simp only [snap,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  simp only [← head_val h,(ZMod.val_injective m).eq_iff]
lemma snap_close {h:m ∣ d} {x y:Grid d} (he:snap h x=snap h y) :
    dist (x:Pt) (y:Pt)≤1/m:=by
  have hp:0<d/m:=Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  obtain ⟨e₁,e₂⟩:=(snap_eq ..).mp he
  have hd:(0:ℝ)<d:=by exact_mod_cast NeZero.pos d
  rw [← mul_le_mul_iff_right₀ hd,mul_one_div, ← Nat.cast_div h
    (by exact_mod_cast NeZero.ne m),Glaze.close_iff]
  exact ⟨Glaze.span_div hp e₁.symm,Glaze.span_div hp e₂.symm⟩
lemma snap_dist (h:m ∣ d) (x:Grid d) :
    dist (x:Pt) (snap h x)≤1/m:=by
  rw [← Grid.coe_inc h]
  exact snap_close (snap_inc h (snap h x)).symm
open Finset Classical
def edge (_h:m ∣ d) (r:ℝ):Finset (Grid d) :=
  let s:=Glaze.strip d (d/m) ⌈d*r⌉₊
  ((s ×ˢ univ) ∪ (univ ×ˢ s)).map Grid.ofPair.toEquiv.toEmbedding
lemma agree_off_edge (h:m ∣ d) (x y:Grid d) (r:ℝ) (hx:x∉edge h r)
    (hxy:dist (x:Pt) (y:Pt)≤r):snap h x=snap h y:=by
  have hp:0<d/m:=Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hxy':d*dist (y:Pt) (x:Pt)≤(⌈d*r⌉₊ : ℝ):=by
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans (Nat.le_ceil _)
  obtain ⟨h₁,h₂⟩:=(Glaze.close_iff ..).mp hxy'
  obtain ⟨p,rfl⟩:=Grid.ofPair.surjective x
  simp [edge] at hx
  rw [snap_eq,Grid.ofPair.symm_apply_apply]
  rw [Grid.ofPair.symm_apply_apply] at h₁ h₂
  exact ⟨(Glaze.peel hp hx.1 h₁).symm,(Glaze.peel hp hx.2 h₂).symm⟩
lemma edge_card (h:m ∣ d) (r:ℝ) (hr:0≤r) :
    ((edge h r).card:ℝ)≤Nat.card (Grid d)*(18*m*(r+1/d)):=by
  have hp:0<d/m:=Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hs:=Glaze.strip_count (m:=d) (d/m) ⌈d*r⌉₊
  rw [show d/(d/m)=m from Nat.div_eq_of_eq_mul_right hp (Nat.div_mul_cancel h).symm] at hs
  have he:(edge h r).card≤2*d*((m+2)*(2*⌈d*r⌉₊ + 1)):=by
    rw [edge,card_map]
    refine (card_union_le ..).trans ?_
    rw [card_product,card_product,card_univ,ZMod.card]
    nlinarith only [Nat.mul_le_mul_left d hs]
  have hm:(1:ℝ) ≤ m:=by exact_mod_cast NeZero.pos m
  have hd:(0:ℝ)<d:=by exact_mod_cast NeZero.pos d
  rw [Nat.card_eq_fintype_card,Grid.card,Nat.cast_pow]
  calc
    _≤2*d*((m+2)*(2*(⌈d*r⌉₊ : ℝ)+1)):=by exact_mod_cast he
    _≤2*d*(3*m*(3*(d*r+1))):=by
      gcongr
      · linarith
      · linarith [mul_nonneg hd.le hr,Nat.ceil_lt_add_one (show 0≤(d:ℝ)*r by positivity)]
    _=_:=by field_simp;ring
lemma agree_via_snap (h:m ∣ d) (g:d ∣ D) (x y:Grid D) (r:ℝ)
    (hx:snap g x∉edge h (r+2/d)) (hxy:dist (x:Pt) (y:Pt)≤r) :
    snap (h.trans g) x=snap (h.trans g) y:=by
  rw [← snap_snap h g x, ← snap_snap h g y]
  apply agree_off_edge _ _ _ _ hx
  apply (dist_triangle4 _ (x:Pt) (y:Pt) _).trans
  rw [dist_comm _ (x:Pt)]
  rw [show r+2/(d:ℝ)=1/d+r+1/d by ring]
  exact add_le_add (add_le_add (snap_dist g x) hxy) (snap_dist g y)
end OAI.NumberTheory.RFS.Photon
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tropic.X
open Growth
variable (k:Kit)
def Gap (x:k.K):=(0<x→1≤x)∧(x<0→x ≤ -1)
namespace Gap
lemma pos (x:k.K) (h:Gap k x) (p:¬ x≤0):0≤x - 1 :=
  sub_nonneg.mpr (h.left (lt_of_not_ge p))
lemma neg (x:k.K) (h:Gap k x) (n:¬ 0≤x):x+1≤0 :=
  by simpa using add_le_add_left (h.right (lt_of_not_ge n)) 1
lemma lower (x:k.K) (h:Gap k x) (nz:x≠0):Grow 2 1 x:=by
  apply Grow.of_abs_le
  rw [abs_one]
  rcases lt_or_gt_of_ne nz with e|e
  · rw [abs_of_neg e]
    exact le_neg.mpr (h.right e)
  · rw [abs_of_pos e]
    exact h.left e
end Gap
structure Grid where
  scalar:Bool
  ring:Subring k.K
  g:k.K
  unit:scalar=true → ∀ x∈ring,Grow g x 1
  inv:scalar=true → ∀ x∈ring,x⁻¹∈ring
  discrete:scalar=false → ∀ x∈ring,Gap k x
namespace G
variable (r:Grid k)
def Mem (x:k.K):=x∈r.ring
lemma upper (x:k.K) (hx:Mem k r x) (h:r.scalar=true) :
    Grow r.g x 1:=r.unit h x hx
lemma gap (x:k.K) (hx:Mem k r x) (h:r.scalar=false) :
    Gap k x:=r.discrete h x hx
lemma lower (x:k.K) (hx:Mem k r x) (h:r.scalar=true) (nz:x≠0) :
    Grow r.g 1 x:=by
  exact Grow.inverse (r.unit h x⁻¹ (r.inv h x hx)) nz
lemma zero:Mem k r 0:=r.ring.zero_mem
lemma one:Mem k r 1:=r.ring.one_mem
lemma nat (n:ℕ):Mem k r n:=natCast_mem r.ring n
lemma int (n:ℤ):Mem k r n:=intCast_mem r.ring n
abbrev integerCast:ℤ→k.K:=Int.cast
lemma invert (x y:k.K) (hx:Mem k r x) (e:x⁻¹=y) (s:r.scalar=true):Mem k r y :=
  e ▸ r.inv s x hx
lemma pow (x y:k.K) (n:ℕ) (hx:Mem k r x) (e:x^n=y):Mem k r y :=
  e ▸ r.ring.pow_mem hx n
lemma add (x y z:k.K) (hx:Mem k r x) (hy:Mem k r y) (e:x+y=z):Mem k r z :=
  e ▸ r.ring.add_mem hx hy
lemma sub (x y z:k.K) (hx:Mem k r x) (hy:Mem k r y) (e:z+y=x):Mem k r z:=by
  rw [eq_sub_of_add_eq e]
  exact r.ring.sub_mem hx hy
lemma mul (x y z:k.K) (hx:Mem k r x) (hy:Mem k r y) (e:x*y=z):Mem k r z :=
  e ▸ r.ring.mul_mem hx hy
lemma hi (x y:k.K) (hx:Mem k r x) (hy:Mem k r y):Mem k r (max x y) :=
  (max_choice x y).elim (fun e=>e.symm ▸ hx) (fun e=>e.symm ▸ hy)
lemma lo (x y:k.K) (hx:Mem k r x) (hy:Mem k r y):Mem k r (min x y) :=
  (min_choice x y).elim (fun e=>e.symm ▸ hx) (fun e=>e.symm ▸ hy)
lemma abs' (x:k.K) (hx:Mem k r x):Mem k r |x| :=
  hi k r x (-x) hx (r.ring.neg_mem hx)
lemma multiple (x y:k.K) (m:ℕ) (hx:Mem k r x)
    (e:(1:ℕ)•y=m•x):Mem k r y:=by
  rw [one_nsmul] at e
  rw [e,nsmul_eq_mul]
  exact r.ring.mul_mem (nat k r m) hx
lemma scale (x y:k.K) (n m:ℕ) (hx:Mem k r x)
    (e:(n+1)•y=m•x) (h:r.scalar=true):Mem k r y:=by
  rw [nsmul_eq_mul,nsmul_eq_mul] at e
  have hn:=(Nat.cast_ne_zero (R:=k.K)).mpr (Nat.succ_ne_zero n)
  rw [← inv_mul_cancel_left₀ hn y,e]
  exact r.ring.mul_mem (r.inv h _ (nat k r _)) (r.ring.mul_mem (nat k r _) hx)
end G
namespace Grid
def lattice (D:Subring k.K) (h:∀ x∈D,Gap k x):Grid k where
  scalar:=false
  ring:=D
  g:=2
  unit:=by simp
  inv:=by simp
  discrete _:=h
def field (F:Subfield k.K) (g:k.K) (h:∀ x∈F,Grow g x 1):Grid k where
  scalar:=true
  ring:=F.toSubring
  g:=g
  unit _:=h
  inv _ _ hx:=F.inv_mem hx
  discrete:=by simp
lemma ints (n:ℤ):Gap k (n:k.K):=by
  constructor
  · intro h
    exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp h)
  · intro h
    have:n<0:=by exact_mod_cast h
    have:n ≤ -1:=by omega
    exact_mod_cast this
def integral:Grid k :=
  lattice k (Int.castRingHom k.K).range (by rintro _ ⟨n,rfl⟩;exact ints k n)
private lemma tinyNat (n:ℕ):Grow 2 (n:k.K) 1:=by
  induction n with
  | zero=>rw [Nat.cast_zero];exact Grow.zero _
  | succ n ih=>rw [Nat.cast_succ];exact ih.add Grow.rfl
private lemma tinyInt (n:ℤ):Grow 2 (n:k.K) 1:=by
  cases n with
  | ofNat n=>simpa using tinyNat k n
  | negSucc n =>
    rw [Int.cast_negSucc]
    simpa using (tinyNat k (n+1)).negLeft
private lemma denBound {R:Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (q:ℚ):1≤(q.den:R):=Nat.one_le_cast.mpr q.den_pos
def rational:Grid k :=
  field k (Rat.castHom k.K).fieldRange 2 (by
    rintro _ ⟨q,rfl⟩
    change Grow 2 (q:k.K) 1
    rw [Rat.cast_def]
    have hd:1≤(q.den:k.K):=denBound q
    exact Grow.divOne (tinyInt k q.num) hd)
end Grid
end OAI.NumberTheory.RankCircuits.Tropic.X
end
section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
lemma large_product {x:fixed ℝ} (h:Much 2 1 x) {v:ℝ} (hv:0<std v) :
    Much 2 1 (x*std v):=by
  have l:=h.mul_cancel_right hv.ne'
  rw [one_mul] at l
  exact ((trop_std v).2.resolve_left hv.ne').trans_much l
lemma large_nat {n:fixed ℕ} (h:Much 2 1 (n:fixed ℝ)):0<(n:fixed ℝ) :=
  (trop_hnatCast n).lt_of_ne (Ne.symm h.nonzero)
lemma small_double {x z:fixed ℝ} {v:ℝ}
    (p:0≤z) (e:z≤2*(x*std v)):Grow 2 z x:=by
  have h:=((Grow.twoBound 2).mulOne (trop_std v).1).mul (Grow.refl x)
  rw [one_mul,mul_assoc,mul_comm (std v)] at h
  exact (Grow.of_nonneg_le p e).trans h
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine
open NSA Growth
lemma strict_prob {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (0:K)<1:=zero_lt_one
end OAI.NumberTheory.RankCircuits.Tally.Engine
end
end
