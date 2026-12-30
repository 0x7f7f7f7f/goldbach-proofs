import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Box
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_FreeEuler
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P006
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P008
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P013
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
universe u v w
open Growth
namespace Oracle
abbrev Eye:=Observer Ready
def master:Eye:=has.choose
lemma spec:Spec master:=has.choose_spec
structure Site where
  contains:Eye→Prop
  often:master.around.Eventually contains
instance:Membership Eye Site:=⟨Site.contains⟩
def Site.all:Site:=⟨fun _=>True,Filter.Eventually.of_forall (fun _=>trivial)⟩
def Site.inter (S T:Site):Site :=
  ⟨fun t=>t∈S∧t∈T,S.often.and T.often⟩
def Guarded (x:(fixed Real)) :=
  Thin x∧Much (max x 0) 1 precision
structure Safe (S:Site) (G:Scale) (f:Read):Prop where
  guard:Low G → ∀ t∈S,Guarded (t.eval f)
  const:(¬Low G) → ∀ w,master.eval f=f w
structure Offers (S:Site) {G:Scale} (m:Menu) (x:G.R):Prop where
  safe:∀ f∈m,Safe S G f
  le:∀ f∈m,AlmostLE G.v (master.eval f) x.val
  attain:∃ f∈m,AlmostEq G.v (master.eval f) x.val
variable {S T:Site} {G:Scale} {m:Menu} {x:G.R}
lemma Offers.shrink (o:Offers S m x) (ss:∀ t∈T,t∈S):Offers T m x where
  safe f h :=
    let g:=o.safe f h
    ⟨fun l t ht=>g.guard l t (ss t ht),g.const⟩
  le:=o.le
  attain:=o.attain
lemma Offers.left (o:Offers S m x) (T:Site):Offers (S.inter T) m x :=
  o.shrink fun _ h=>h.1
lemma Offers.right (o:Offers T m x) (S:Site):Offers (S.inter T) m x :=
  o.shrink fun _ h=>h.2
end Oracle
def Reward {I:Obj} {G:Scale} (f:I→G.R) :=
  ∃ S:Oracle.Site, ∃ m:(Arr I Oracle.Menu), ∀ i,Oracle.Offers S (m i) (f i)
def Global {I:Obj} {G:Scale} (f:I→G.R) :=
  ∃ r:(Arr I (fixed Real)), ∀ i,AlmostEq G.v (r i) (f i).val
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth Lift ShelfModel Transfer Filter
namespace Oracle
def applyForm (σ:Hy Form) (f:Read):Hy ℝ:=coreApply σ f
def Normal (σ:Hy Form):=coreNormal σ
def Honors (σ:Hy Form) (t:Worlds):=coreHonors σ t
def subSet {α:Type u} (s t:Hy (Finset α)):=Truth (Lift.map₂ (· ⊆ ·) s t)
lemma subSet_rep {α:Type u} {j:Stage} {s t:Hy (Finset α)} {S T:Sample→Finset α}
    (hs:Rep j s S) (ht:Rep j t T) :
    Tr j (subSet s t) (fun i=>S i ⊆ T i) :=
  rep_truth (rep_map₂ (fun a b:Finset α=>a ⊆ b) hs ht)
lemma subSet.mem {α:Type u} {s t:Hy (Finset α)} {x:Hy α}
    (e:subSet s t) (h:inSet x s):inSet x t:=by
  obtain ⟨j,S,T,a,b⟩:=pair_rep_hy s t
  obtain ⟨r,X,f⟩:=(rep_std j α).exists_rep x
  have k:=((subSet_rep (a.reidx r) (b.reidx r)).mp e).and ((set_rep f (a.reidx r)).mp h)
  exact (set_rep f (b.reidx r)).mpr (k.mono fun _ q=>q.1 q.2)
lemma subSet_union {α:Type u} [DecidableEq α] (s t:Hy (Finset α)) :
    subSet s (unionSet s t)∧subSet t (unionSet s t):=by
  obtain ⟨j,S,T,a,b⟩:=pair_rep_hy s t
  have h:Rep j (unionSet s t) (fun i=>S i ∪ T i):=rep_map₂ (fun x y:Finset α=>x ∪ y) a b
  exact ⟨(subSet_rep a h).mpr (Eventually.of_forall fun _=>Finset.subset_union_left),
    (subSet_rep b h).mpr (Eventually.of_forall fun _=>Finset.subset_union_right)⟩
lemma honors_rep {j:Stage} {σ:Hy Form} {t:Worlds} {S:Sample→Form}
    {T:Sample→World} {W:Sample→ℝ} (hs:Rep j σ S) (ht:Rep j t T) (hw:Rep j width W) :
    Tr j (Honors σ t) (fun i=>Supports (S i) (fun w=>(w.card:ℝ)≤W i∧T i ⊆ w)) :=
  rep_truth (rep_map₂ (fun s (z:ℝ×World) =>
    Supports s (fun w=>(w.card:ℝ)≤z.1∧z.2 ⊆ w)) hs (rep_map₂ Prod.mk hw ht))
lemma Honors.mono {σ:Hy Form} {t t':Worlds}
    (h:Honors σ t') (ss:subSet t t'):Honors σ t:=by
  obtain ⟨j,T,U,a,b⟩:=pair_rep_hy t t'
  obtain ⟨r,S,f⟩:=(rep_std j Form).exists_rep σ
  obtain ⟨q,W,g⟩:=(rep_std r.stage ℝ).exists_rep width
  have l:=(a.reidx r).reidx q
  have k:=(b.reidx r).reidx q
  have m:=(honors_rep (f.reidx q) k g).mp h
  exact (honors_rep (f.reidx q) l g).mpr ((m.and ((subSet_rep l k).mp ss)).mono
    fun i e=>e.1.mono (fun _ p=>⟨p.1,Finset.Subset.trans e.2 p.2⟩))
namespace Observer
variable {full:Prop} (ω:Observer full) {I:Obj}
def Realizes (σ:Hy Form) (s:Hy (Finset Reader)) (t:Worlds) :=
  Normal σ∧(full→Honors σ t) ∧
  ∀ f:Read,inSet (asReader f) s→ω.eval f=applyForm σ f
lemma Realizes.mono {σ:Hy Form} {s s':Hy (Finset Reader)} {t t':Worlds}
    (h:ω.Realizes σ s' t') (ss:subSet s s') (st:subSet t t'):ω.Realizes σ s t:=by
  refine ⟨h.1,fun g=>(h.2.1 g).mono st,fun f hf=>h.2.2 f ?_⟩
  exact ss.mem hf
def realizations:Filter (Hy Form) where
  sets:={p | ∃ s t,Fits s∧Fits t ∧ ∀ σ,ω.Realizes σ s t→σ∈p}
  univ_sets:=⟨_,_,fits_empty,fits_empty,fun _ _=>trivial⟩
  sets_of_superset:=by
    rintro _ _ ⟨s,t,hs,ht,h⟩ ss
    exact ⟨s,t,hs,ht,fun σ r=>ss (h σ r)⟩
  inter_sets:=by
    classical
    rintro _ _ ⟨s,t,hs,ht,h⟩ ⟨s',t',hs',ht',h'⟩
    refine ⟨_,_,hs.union hs',ht.union ht',fun σ r =>
      ⟨h σ (r.mono ω ?_ ?_),h' σ (r.mono ω ?_ ?_)⟩⟩
    · exact (subSet_union _ _).1
    · exact (subSet_union _ _).1
    · exact (subSet_union _ _).2
    · exact (subSet_union _ _).2
instance:ω.realizations.NeBot:=by
  constructor
  intro g
  have:(∅ : Set _)∈ω.realizations:=by rw [g];simp
  obtain ⟨s,t,hs,ht,h⟩:=this
  obtain ⟨σ,r⟩:=ω.realize s t hs ht
  exact h σ r
open Filter
lemma normal:∀ᶠ σ in ω.realizations,Normal σ :=
  ⟨_,_,fits_empty,fits_empty,fun _ r=>r.1⟩
lemma honors (h:full) {t:Worlds} (ht:Fits t):∀ᶠ σ in ω.realizations,Honors σ t :=
  ⟨_,t,fits_empty,ht,fun _ r=>r.2.1 h⟩
lemma see (f:Read):∀ᶠ σ in ω.realizations,ω.eval f=applyForm σ f :=
  ⟨_,_,fits_singleton (asReader f),fits_empty,fun _ r=>r.2.2 f (in_one _)⟩
lemma seeAll [Testable I] (f:(Arr I Read)) :
    ∀ᶠ σ in ω.realizations, ∀ i,ω.eval (f i)=applyForm σ (f i):=by
  obtain ⟨s,hs,h⟩:=fits_range (asReaders f)
  refine ⟨s,_,hs,fits_empty,fun _ r i=>r.2.2 _ ?_⟩
  exact (h _).mpr ⟨i,asReaders_apply f i⟩
lemma legal_eval:Legal ω.eval:=by
  apply legal_fun
  intro I f hf
  obtain ⟨f,rfl⟩:=hf.internal
  obtain ⟨σ,hσ⟩:=(ω.seeAll f).exists
  rw [funext hσ]
  have k:Plot (fun i=>asReader (f i)):=by
    simp_rw [← asReaders_apply]
    exact (legal_ieval_const (asReaders f)).map (plot_id I)
  exact Lift.plot_map₂ (fun (a:Form) (r:Reader)=>a r) (legal_auto σ I) k
end Observer
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
def FintObj (I:Obj.{u}):Obj.{u} :=
  readType ((_:PUnit.{1})×(Type u)) (fun ρ=>Fintype ρ.2) (push _ _ (fixed (Type u)) empty I)
set_option maxHeartbeats 1500000 in
lemma rep_FintObj {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (FintObj I) (fun i=>Fintype (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
def DecEqObj (I:Obj.{u}):Obj.{u} :=
  readType ((_:PUnit.{1})×(Type u)) (fun ρ=>DecidableEq ρ.2) (push _ _ (fixed (Type u)) empty I)
set_option maxHeartbeats 1500000 in
lemma rep_DecEqObj {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (DecEqObj I) (fun i=>DecidableEq (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
class HIdx (I:Obj) where
  idxFin:FintObj I
  idxDec:DecEqObj I
export HIdx (idxFin idxDec)
def FintObjFin (d:Hy ℕ):FintObj (HFin d) :=
  Prog.read ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fintype (Fin ρ.2)) (fun ρ=>inferInstance) (push _ _ (fixed ℕ) empty d) (FintObj (HFin d)) (by
    obtain ⟨j,ad,hd⟩:=exists_rep_hy d
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hd) (rep_FintObj (rep_hfin hd)))
def DecEqObjFin (d:Hy ℕ):DecEqObj (HFin d) :=
  Prog.read ((_:PUnit.{1})×(ℕ)) (fun ρ=>DecidableEq (Fin ρ.2)) (fun ρ=>inferInstance) (push _ _ (fixed ℕ) empty d) (DecEqObj (HFin d)) (by
    obtain ⟨j,ad,hd⟩:=exists_rep_hy d
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hd) (rep_DecEqObj (rep_hfin hd)))
instance (d:Hy ℕ):HIdx (HFin d):=⟨FintObjFin d,DecEqObjFin d⟩
instance (priority:=50) (I:Obj) [HIdx I]:HFinite I:=by
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  obtain ⟨r,F,t⟩:=(rep_FintObj h).exists_rep (idxFin (I:=I))
  exact ⟨(rep_finite (h.reidx r)).mpr (Eventually.of_forall fun i => @Finite.of_fintype _ (F i))⟩
def HIdx.classical (I:Obj) [i:HFinite I]:HIdx I:=by
  apply Classical.choice
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  obtain ⟨r,_,e⟩:=reindex_of_eventually ((rep_finite h).mp i.out)
  exact ⟨⟨((rep_FintObj (h.reidx r)).exists_represented
      (fun a => @Fintype.ofFinite _ (e a))).choose,
    ((rep_DecEqObj (h.reidx r)).exists_represented
      (fun a=>Classical.typeDecidableEq _)).choose⟩⟩
instance (α:Type*) [Fintype α] [DecidableEq α]:HIdx (fixed α) :=
  ⟨((rep_FintObj (rep_std .first α)).exists_represented (fun _=>inferInstance)).choose,
    ((rep_DecEqObj (rep_std .first α)).exists_represented (fun _=>inferInstance)).choose⟩
instance {I:Obj.{u}} {J:Obj.{v}} [HIdx I] [HIdx J]:HIdx (ProdObj I J) :=
  HIdx.classical _
private lemma repr_unique {I:Obj.{u}} {j:Stage} {A:Sample→Type u} (hi:Rep j I A)
    (s:∀ i,Subsingleton (A i)) (x y:I):x=y:=by
  obtain ⟨r,X,hx⟩:=hi.exists_rep x
  obtain ⟨q,Y,hy⟩:=(hi.reidx r).exists_rep y
  exact ((hx.reidx q).eq_iff hy).mpr (Eventually.of_forall fun i=>(s _).elim ..)
instance (I:Obj):Subsingleton (HIdx I):=by
  constructor
  rintro ⟨f,d⟩ ⟨f',d'⟩
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  rw [repr_unique (rep_FintObj h) (fun _=>inferInstance) f f',
      repr_unique (rep_DecEqObj h) (fun _=>inferInstance) d d']
instance (I:Obj.{u}) :
    Law (HIdx I) ((internalSpace Dyn.{u}).prod (internalSpace Dyn.{u})) :=
  Law.pull fun i=>(@idxFin I i, @idxDec I i)
instance (I:Obj):AllLegal (HIdx I) :=
  ⟨fun i=>legal_all (@idxFin I i, @idxDec I i)⟩
lemma legal_idxFin:Legal (@idxFin) :=
  legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>h.1
lemma legal_idxDec:Legal (@idxDec) :=
  legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>h.2
lemma legal_idxMk:Legal (@HIdx.mk) :=
  legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>plot_fun fun _ r _ k=>⟨h.reindex r,k⟩
example:Legal (fun n=>idxFin (I:=HFin n)) :=
  legal_fun fun W _ h=>plot_read _ _ _ (plot_push _ _ (legal_auto empty W) h)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {I:Obj} {R:Type*}
open Filter Lift ShelfModel
private lemma arr_lift_exists {A:Type u} {B:Type v} {C:Type w} (op:A→B→C)
    (a:Arr I (fixed A)) (b:Arr I (fixed B)) :
    ∃ f:Arr I (fixed C), ∀ i,f i=Lift.map₂ op (a i) (b i):=by
  obtain ⟨j,K,h⟩:=exists_rep_hy I
  obtain ⟨r,F,u⟩:=(rep_arr h (rep_std j A)).exists_rep a
  obtain ⟨q,G,v⟩:=(rep_arr (h.reidx r) (rep_std _ B)).exists_rep b
  have t:=(h.reidx r).reidx q
  obtain ⟨f,w⟩:=(rep_arr t (rep_std _ C)).exists_represented (fun i k=>op (F (q i) k) (G i k))
  refine ⟨f,?_⟩
  intro i
  obtain ⟨s,X,e⟩:=t.exists_rep i
  have t:=t.reidx s
  exact ((rep_ieval t (rep_std _ C) (w.reidx s) e).eq_iff (rep_map₂ op
    (rep_ieval t (rep_std _ A) ((u.reidx q).reidx s) e)
    (rep_ieval t (rep_std _ B) (v.reidx s) e))).mpr (Eventually.of_forall fun _=>rfl)
def arrLift {A:Type u} {B:Type v} {C:Type w} (op:A→B→C)
    (a:Arr I (fixed A)) (b:Arr I (fixed B)):Arr I (fixed C) :=
  (arr_lift_exists op a b).choose
lemma arrLift_apply {A:Type u} {B:Type v} {C:Type w} (op:A→B→C)
    (a:Arr I (fixed A)) (b:Arr I (fixed B)) (i:I) :
    arrLift op a b i=Lift.map₂ op (a i) (b i):=(arr_lift_exists op a b).choose_spec _
instance [Zero R]:Zero (Arr I (fixed R)):=⟨iconst I 0⟩
instance [One R]:One (Arr I (fixed R)):=⟨iconst I 1⟩
instance [Add R]:Add (Arr I (fixed R)):=⟨arrLift (· + ·)⟩
instance [Mul R]:Mul (Arr I (fixed R)):=⟨arrLift (· * ·)⟩
instance [Sub R]:Sub (Arr I (fixed R)):=⟨arrLift (· - ·)⟩
instance [Neg R]:Neg (Arr I (fixed R)):=⟨fun a=>arrLift (fun x _ => -x) a a⟩
namespace Arr
@[simp] theorem zero_apply [Zero R] (i:I):(0:Arr I (fixed R)) i=0:=iconst_apply _ _
@[simp] theorem one_apply [One R] (i:I):(1:Arr I (fixed R)) i=1:=iconst_apply _ _
@[simp] theorem add_apply [Add R] (x y:Arr I (fixed R)) (i:I) :
    (x+y) i=x i+y i:=arrLift_apply (· + ·) x y i
@[simp] theorem mul_apply [Mul R] (x y:Arr I (fixed R)) (i:I) :
    (x*y) i=x i*y i:=arrLift_apply (· * ·) x y i
@[simp] theorem sub_apply [Sub R] (x y:Arr I (fixed R)) (i:I) :
    (x-y) i=x i - y i:=arrLift_apply (· - ·) x y i
@[simp] theorem neg_apply [Neg R] (x:Arr I (fixed R)) (i:I) :
    (-x) i = -x i:=by
  rw [show -x=arrLift (fun a _ => -a) x x from rfl,arrLift_apply]
  obtain ⟨j,X,h⟩:=exists_rep_hy (x i)
  exact ((rep_map₂ (fun a _ => -a) h h).eq_iff (pn h)).mpr (Eventually.of_forall fun _=>rfl)
end Arr
instance [AddCommMonoid R]:AddCommMonoid (Arr I (fixed R)) :=
  { add_assoc:=by intros;apply arr_ext;intro i;simp only [Arr.add_apply,add_assoc]
  , add_comm:=by intros;apply arr_ext;intro i;simp only [Arr.add_apply,add_comm]
  , add_zero:=by intros;apply arr_ext;intro i;simp
  , zero_add:=by intros;apply arr_ext;intro i;simp
  , nsmul:=nsmulRec }
instance [AddCommGroup R]:AddCommGroup (Arr I (fixed R)) where
  neg_add_cancel:=by intros;apply arr_ext;intro i;simp
  sub:=(· - ·)
  sub_eq_add_neg:=by intros;apply arr_ext;intro i;simp only [Arr.sub_apply,Arr.add_apply,Arr.neg_apply,sub_eq_add_neg]
  zsmul:=zsmulRec
instance [Semiring R]:Semiring (Arr I (fixed R)) where
  mul_assoc:=by intros;apply arr_ext;intro i;simp only [Arr.mul_apply,mul_assoc]
  one_mul:=by intros;apply arr_ext;intro i;simp
  mul_one:=by intros;apply arr_ext;intro i;simp
  left_distrib:=by intros;apply arr_ext;intro i;simp only [Arr.mul_apply,Arr.add_apply,mul_add]
  right_distrib:=by intros;apply arr_ext;intro i;simp only [Arr.mul_apply,Arr.add_apply,add_mul]
  zero_mul:=by intros;apply arr_ext;intro i;simp
  mul_zero:=by intros;apply arr_ext;intro i;simp
  natCast n:=iconst I (n:Hy R)
  natCast_zero:=by apply arr_ext;intro i;simp
  natCast_succ k:=by apply arr_ext;intro i;simp
  npow:=npowRec
instance [Ring R]:Ring (Arr I (fixed R)) where
  intCast k:=iconst I (k:Hy R)
  intCast_ofNat k:=by apply arr_ext;intro i;simp;exact (iconst_apply (k:Hy R) i).symm
  intCast_negSucc k:=by apply arr_ext;intro i;simp;exact (iconst_apply (k:Hy R) i).symm
instance [CommSemiring R]:CommSemiring (Arr I (fixed R)) where
  mul_comm:=by intros;apply arr_ext;intro i;simp only [Arr.mul_apply,mul_comm]
instance [CommRing R]:CommRing (Arr I (fixed R)) where
  mul_comm:=by intros;apply arr_ext;intro i;simp only [Arr.mul_apply,mul_comm]
variable {A:Type*}
instance [SMul A R]:SMul (Hy A) (Arr I (fixed R)) :=
  ⟨fun a x=>arrLift (· • ·) (iconst I a) x⟩
lemma grid_smul [SMul A R] (a:Hy A) (x:Arr I (fixed R)) (i:I) :
    (a•x) i=Lift.map₂ (· • ·) a (x i):=by
  rw [show a•x=arrLift (· • ·) (iconst I a) x from rfl,arrLift_apply,iconst_apply]
lemma Arr.smul_apply [Semiring R] (a:Hy R) (x:Arr I (fixed R)) (i:I) :
    (a•x) i=a*x i:=grid_smul a x i
lemma rep_arrLift {B:Type v} {C:Type w} {j:Stage} {K:Sample→Type u}
    {I:Obj.{u}} (hi:Rep j I K) (op:A→B→C)
    {a:Arr I (fixed A)} {b:Arr I (fixed B)}
    {F:∀ i,K i→A} {G:∀ i,K i→B} (ha:Rep j a F) (hb:Rep j b G) :
    Rep j (arrLift op a b) (fun i k=>op (F i k) (G i k)):=by
  obtain ⟨f,hf⟩:=(rep_arr hi (rep_std _ C)).exists_represented (fun i k=>op (F i k) (G i k))
  have e:arrLift op a b=f:=by
    apply arr_ext
    intro k
    obtain ⟨r,X,h⟩:=hi.exists_rep k
    rw [arrLift_apply]
    have t:=hi.reidx r
    exact ((rep_map₂ op (rep_ieval t (rep_std _ A) (ha.reidx r) h)
      (rep_ieval t (rep_std _ B) (hb.reidx r) h)).eq_iff
      (rep_ieval t (rep_std _ C) (hf.reidx r) h)).mpr (Eventually.of_forall fun _=>rfl)
  rw [e];exact hf
private lemma paction [SMul A R] {j:Stage} {a:Hy A} {x:Hy R}
    {F:Sample→A} {X:Sample→R} (ha:Rep j a F) (hx:Rep j x X) :
    Rep j (Lift.map₂ (· • ·) a x) (fun i=>F i•X i) :=
  rep_map₂ (fun s:A=>fun t:R=>s•t) ha hx
instance [Semiring A] [AddCommMonoid R] [Module A R] :
    Module (Hy A) (Arr I (fixed R)) :=
  { one_smul:=by
      intro a
      apply arr_ext;intro i;rw [grid_smul]
      obtain ⟨j,X,h⟩:=exists_rep_hy (a i)
      exact ((paction (po (α:=A) j) h).eq_iff h).mpr (Eventually.of_forall fun _=>one_smul _ _)
  , mul_smul:=by
      intro a b x
      apply arr_ext;intro i;rw [grid_smul,grid_smul,grid_smul]
      obtain ⟨j,F,G,f,g⟩:=pair_rep_hy a b
      obtain ⟨r,X,h⟩:=(rep_std j R).exists_rep (x i)
      have u:=f.reidx r
      have v:=g.reidx r
      exact ((paction (pm u v) h).eq_iff (paction u (paction v h))).mpr
        (Eventually.of_forall fun _=>mul_smul ..)
  , smul_zero:=by
      intro a
      apply arr_ext;intro i;rw [grid_smul,Arr.zero_apply]
      obtain ⟨j,F,f⟩:=exists_rep_hy a
      exact ((paction f (pz (α:=R) j)).eq_iff (pz _)).mpr (Eventually.of_forall fun _=>smul_zero _)
  , smul_add:=by
      intro a x y
      apply arr_ext;intro i;simp only [grid_smul,Arr.add_apply]
      obtain ⟨j,X,Y,u,v⟩:=pair_rep_hy (x i) (y i)
      obtain ⟨r,F,f⟩:=(rep_std j A).exists_rep a
      exact ((paction f (pa (u.reidx r) (v.reidx r))).eq_iff
        (pa (paction f (u.reidx r)) (paction f (v.reidx r)))).mpr
        (Eventually.of_forall fun _=>smul_add ..)
  , zero_smul:=by
      intro x
      apply arr_ext;intro i;rw [grid_smul,Arr.zero_apply]
      obtain ⟨j,X,h⟩:=exists_rep_hy (x i)
      exact ((paction (pz (α:=A) j) h).eq_iff (pz _)).mpr (Eventually.of_forall fun _=>zero_smul _ _)
  , add_smul:=by
      intro a b x
      apply arr_ext;intro i;simp only [grid_smul,Arr.add_apply]
      obtain ⟨j,F,G,f,g⟩:=pair_rep_hy a b
      obtain ⟨r,X,h⟩:=(rep_std j R).exists_rep (x i)
      exact ((paction (pa (f.reidx r) (g.reidx r)) h).eq_iff
        (pa (paction (f.reidx r) h) (paction (g.reidx r) h))).mpr
        (Eventually.of_forall fun _=>add_smul ..) }
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth ShelfModel Transfer Filter Lift
namespace Oracle
variable {full:Prop} (ω:Observer full)
lemma apply_rep {j:Stage} {σ:Hy Form} {S:Sample→Form}
    {f:Read} {F:Sample→Reader} (hs:Rep j σ S) (hf:Rep j f F) :
    Rep j (applyForm σ f) (fun i=>S i (F i)) :=
  rep_map₂ (fun (a:Form) (r:Reader)=>a r) hs (repr_reader hf)
lemma normal_rep {j:Stage} {σ:Hy Form} {S:Sample→Form} (hs:Rep j σ S) :
    Tr j (Normal σ) (fun i=>Supports (S i) (fun _=>True)) :=
  rep_truth (rep_map (fun a:Form=>Supports a (fun _=>True)) hs)
@[simp] theorem Observer.eval_const (x:Hy ℝ):ω.eval (iconst _ x)=x:=by
  obtain ⟨σ,h,e⟩:=(ω.normal.and (ω.see (iconst _ x))).exists
  rw [e]
  obtain ⟨j,S,X,s,u⟩:=pair_rep_hy σ x
  have f:=rep_iconst (rep_std j World) (rep_std j ℝ) u
  exact ((apply_rep s f).eq_iff u).mpr (((normal_rep s).mp h).mono fun _ w=>w.const _)
@[simp] theorem Observer.eval_add (f g:Read):ω.eval (f+g)=ω.eval f+ω.eval g:=by
  obtain ⟨σ,h,a,b⟩:=((ω.see (f+g)).and ((ω.see f).and (ω.see g))).exists
  rw [h,a,b]
  obtain ⟨j,S,s⟩:=exists_rep_hy σ
  obtain ⟨r,F,u⟩:=(rep_read j).exists_rep f
  obtain ⟨q,G,v⟩:=(rep_read r.stage).exists_rep g
  have s:=(s.reidx r).reidx q
  have u:=u.reidx q
  have t:Rep q.stage (f+g) (fun i=>F (q i)+G i) :=
    rep_arrLift (rep_std _ World) (fun a b:ℝ=>a+b) u v
  exact ((apply_rep s t).eq_iff (pa (apply_rep s u) (apply_rep s v))).mpr
    (Eventually.of_forall fun _=>map_add _ _ _)
@[simp] theorem Observer.eval_smul (x:Hy ℝ) (f:Read):ω.eval (x•f)=x*ω.eval f:=by
  obtain ⟨σ,h,e⟩:=((ω.see (x•f)).and (ω.see f)).exists
  rw [h,e]
  obtain ⟨j,S,X,s,u⟩:=pair_rep_hy σ x
  obtain ⟨r,F,v⟩:=(rep_read j).exists_rep f
  have s:=s.reidx r
  have u:=u.reidx r
  have t:Rep r.stage (x•f) (fun i=>X (r i)•F i) :=
    rep_arrLift (rep_std _ World) (fun a b:ℝ=>a*b)
      (rep_iconst (rep_std _ World) (rep_std _ ℝ) u) v
  exact ((apply_rep s t).eq_iff (pm u (apply_rep s v))).mpr
    (Eventually.of_forall fun i=>(S (r i)).map_smul _ _)
def Observer.functional:Read →ₗ[(fixed Real)] (fixed Real) where
  toFun:=ω.eval
  map_add':=ω.eval_add
  map_smul':=ω.eval_smul
@[simp] theorem Observer.functional_apply (f:Read):ω.functional f=ω.eval f:=rfl
@[simp] theorem Observer.eval_zero:ω.eval 0=0:=ω.functional.map_zero
@[simp] theorem Observer.eval_neg (f:Read):ω.eval (-f) = -ω.eval f:=map_neg ω.functional f
@[simp] theorem Observer.eval_sub (f g:Read):ω.eval (f-g)=ω.eval f - ω.eval g:=map_sub ω.functional f g
def Bounded (f:Read):=∃ b, ∀ w, |f w| ≤ b
lemma bounded_const (x:(fixed Real)):Bounded (iconst _ x) :=
  ⟨|x|, fun _=>by simp⟩
variable {f g:Read}
lemma Bounded.neg (hf:Bounded f):Bounded (-f) :=
  hf.imp fun _ h w=>by rw [Arr.neg_apply,abs_neg];exact h w
lemma Bounded.add (hf:Bounded f) (hg:Bounded g):Bounded (f+g) :=
  let ⟨a,ha⟩:=hf
  let ⟨b,hb⟩:=hg
  ⟨a+b,fun w=>by
    rw [Arr.add_apply]
    exact (abs_add_le ..).trans (add_le_add (ha w) (hb w))⟩
lemma Bounded.sub (hf:Bounded f) (hg:Bounded g):Bounded (f-g):=by
  rw [sub_eq_add_neg];exact hf.add hg.neg
lemma Bounded.smul (hf:Bounded f) (x:(fixed Real)):Bounded (x•f) :=
  let ⟨a,ha⟩:=hf
  ⟨|x| * a,fun w=>by
    rw [Arr.smul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)⟩
private lemma bounded_rep {j:Stage} {F:Sample→Reader} {b:Hy ℝ} {B:Sample→ℝ}
    (u:Rep j f F) (v:Rep j b B) (h:∀ w, |f w| ≤ b) :
    ∀ᶠ i in base j, ∀ w, |F i w| ≤ B i:=by
  refine (tr_all Worlds _ (fun w => |f w| ≤ b) (fun i w => |F i w| ≤ B i)
    (rep_std j World) ?_).mp h
  intro w r W e
  have t:=rep_ieval (rep_std _ World) (rep_std _ ℝ) (u.reidx r) e
  simpa only [abs_eq_max_neg] using ple (pmax t (pn t)) (v.reidx r)
lemma Observer.eval_nonneg (hf:Bounded f) (h:∀ w,0≤f w):0≤ω.eval f:=by
  obtain ⟨σ,n,e⟩:=(ω.normal.and (ω.see f)).exists
  rw [e]
  obtain ⟨b,hb⟩:=hf
  obtain ⟨j,S,B,s,u⟩:=pair_rep_hy σ b
  obtain ⟨r,F,v⟩:=(rep_read j).exists_rep f
  have s:=s.reidx r
  have a:=bounded_rep v (u.reidx r) hb
  have t:=(tr_all Worlds _ (fun w=>0≤f w) (fun i w=>0≤F i w) (rep_std r.stage World)
    (fun _ q _ hw=>ple (pz _) (rep_ieval (rep_std _ World) (rep_std _ ℝ) (v.reidx q) hw))).mp h
  apply (ple (pz _) (apply_rep s v)).mpr
  filter_upwards [(normal_rep s).mp n,a,t] with i hi ai ti
  exact hi.positive _ _ ai (fun w _=>ti w)
lemma Observer.eval_mono (hf:Bounded f) (hg:Bounded g)
    (h:∀ w,f w≤g w):ω.eval f≤ω.eval g :=
  sub_nonneg.mp ((ω.eval_sub ..) ▸ ω.eval_nonneg (hg.sub hf)
    (fun w=>by rw [Arr.sub_apply,sub_nonneg];exact h w))
lemma Observer.abs_eval_le {b:(fixed Real)} (h:∀ w, |f w| ≤ b) : |ω.eval f| ≤ b:=by
  have hf:Bounded f:=⟨b,h⟩
  rw [abs_le]
  exact ⟨(ω.eval_const (-b)).symm.le.trans (ω.eval_mono (bounded_const _) hf
      (fun w=>by rw [iconst_apply];exact (abs_le.mp (h w)).1)),
    (ω.eval_mono hf (bounded_const b)
      (fun w=>by rw [iconst_apply];exact (abs_le.mp (h w)).2)).trans (ω.eval_const b).le⟩
def Good (t w:Worlds):=rcard w≤width∧subSet t w
variable {t:Worlds}
lemma Observer.eval_nonneg_on (ready:full) (ht:Fits t) (hf:Bounded f)
    (h:∀ w,Good t w→0≤f w):0≤ω.eval f:=by
  obtain ⟨σ,n,e⟩:=((ω.honors ready ht).and (ω.see f)).exists
  rw [e]
  obtain ⟨b,hb⟩:=hf
  obtain ⟨j,S,B,s,u⟩:=pair_rep_hy σ b
  obtain ⟨r,F,v⟩:=(rep_read j).exists_rep f
  obtain ⟨q,T,d⟩:=(rep_std r.stage World).exists_rep t
  obtain ⟨z,W,l⟩:=(rep_std q.stage ℝ).exists_rep width
  have s:=((s.reidx r).reidx q).reidx z
  have d:=d.reidx z
  have v:=(v.reidx q).reidx z
  have a:=bounded_rep v (((u.reidx r).reidx q).reidx z) hb
  have p:=(tr_all Worlds _ (fun w=>Good t w→0≤f w)
    (fun i w=>((w.card:ℝ)≤W i∧T (z i) ⊆ w)→0≤F (q (z i)) w)
    (rep_std z.stage World) (by
      intro w k Y hw
      exact tr_arrow _ _ _ _ (tr_and _ _ _ _ (ple (card_rep hw) (l.reidx k))
        (subSet_rep (d.reidx k) hw)) (ple (pz _)
          (rep_ieval (rep_std _ World) (rep_std _ ℝ) (v.reidx k) hw)))).mp h
  apply (ple (pz _) (apply_rep s v)).mpr
  filter_upwards [(honors_rep s d l).mp n,a,p] with i hi ai pi
  exact hi.positive _ _ ai pi
lemma Observer.eval_mono_on (ready:full) (ht:Fits t) (hf:Bounded f) (hg:Bounded g)
    (h:∀ w,Good t w→f w≤g w):ω.eval f≤ω.eval g:=by
  rw [← sub_nonneg,← ω.eval_sub]
  apply ω.eval_nonneg_on ready ht (hg.sub hf)
  intro w hw
  rw [Arr.sub_apply,sub_nonneg];exact h w hw
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
variable {G:Scale} {I J:Obj}
variable {f g:I→G.R}
lemma Legal.global [Testable I] (hf:Legal f):Global f :=
  hf.approxRes
namespace Global
lemma congr (hf:Global f) (h:∀ i,f i=g i):Global g :=
  funext h ▸ hf
lemma of_approx (r:I→(fixed Real))
    (h:∀ i,AlmostEq G.v (r i) (f i).val)
    (hr:IsInternal r:=by assumption):Global f :=
  let ⟨r,e⟩:=hr
  ⟨r,e ▸ h⟩
lemma res {r:I→(fixed Real)} (hm:∀ i,G.Mod (r i))
    (hr:IsInternal r:=by assumption) :
    Global (fun i=>G.res (r i)) :=
  of_approx r (fun i=>Scale.res_approx (hm i)) hr
lemma legal (hf:Global f):Legal f :=
  let ⟨r,hr⟩:=hf
  legal_of_approx _ (legal_ieval_const r) hr
lemma const (x:G.R):Global (fun _:I=>x) :=
  ⟨iconst I x.val,fun i=>by rw [iconst_apply];exact AlmostEq.refl _⟩
lemma pull (hf:Global f) (u:J→I) (hu:IsInternal u:=by assumption) :
    Global (fun j=>f (u j)):=by
  obtain ⟨u,rfl⟩:=hu
  obtain ⟨r,h⟩:=hf
  exact ⟨icomp r u,fun j=>by rw [icomp_apply];exact h _⟩
lemma add (hf:Global f) (hg:Global g):Global (fun i=>f i+g i):=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  refine ⟨arrLift (fun a b:ℝ=>(· + ·) a b) r s,fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_add]
  exact (hr i).add (hs i)
lemma sub (hf:Global f) (hg:Global g):Global (fun i=>f i - g i):=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  refine ⟨arrLift (fun a b:ℝ=>(· - ·) a b) r s,fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_sub]
  exact (hr i).sub (hs i)
lemma max (hf:Global f) (hg:Global g):Global (fun i=>max (f i) (g i)):=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  refine ⟨arrLift (fun a b:ℝ=>Max.max a b) r s,fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_max]
  exact (hr i).max (hs i)
lemma min (hf:Global f) (hg:Global g):Global (fun i=>min (f i) (g i)):=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  refine ⟨arrLift (fun a b:ℝ=>Min.min a b) r s,fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_min]
  exact (hr i).min (hs i)
lemma mul (hf:Global f) (hg:Global g):Global (fun i=>f i*g i):=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  refine ⟨arrLift (fun a b:ℝ=>(· * ·) a b) r s,fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_mul]
  exact (hr i).mul (hs i) ((hr i).bounded (f i).mod) ((hs i).bounded (g i).mod)
lemma neg (hf:Global f):Global (fun i => -f i) :=
  ((const 0).sub hf).congr fun _=>zero_sub _
lemma abs (hf:Global f):Global (fun i => |f i|) :=
  hf.max hf.neg
lemma pow (hf:Global f) (n:ℕ):Global (fun i=>f i^n):=by
  induction n with
  | zero=>simp only [pow_zero];exact const _
  | succ n ih=>simp only [pow_succ];exact ih.mul hf
lemma div_const (hf:Global f) (x:G.R):Global (fun i=>f i/x):=by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)
lemma lift (hf:Global f) :
    ∃ r:(Arr I (fixed Real)),(∀ i,G.Mod (r i))∧f=fun i=>G.res (r i) :=
  let ⟨r,h⟩:=hf
  ⟨r,(fun i=>(h i).bounded (f i).mod),funext fun i=>(Scale.res_eq (h i)).symm⟩
private lemma mod_sqrt_global {x:Hy ℝ} (hx:G.Mod x):G.Mod (hsqrt x):=by
  have y:=(trop_hsqrt x).1
  have z:=(trop_hsqrt x).2
  have h:G.Mod (hsqrt x^2):=z.symm ▸ hx.max G.mod_zero
  rcases le_total (hsqrt x) 1 with e|e
  · exact Grow.of_abs_le (by rw [abs_of_nonneg y,abs_one];exact e)
  · exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonneg y,abs_of_nonneg (sq_nonneg _),pow_two]
      exact le_mul_of_one_le_right y e)) h
private lemma unary (a:Arr I (fixed ℝ)) (op:ℝ→ℝ) :
    IsInternal (fun i=>Lift.map op (a i)):=by
  refine ⟨arrLift (fun x _=>op x) a a,funext fun i => ?_⟩
  rw [arrLift_apply]
  obtain ⟨j,X,h⟩:=exists_rep_hy (a i)
  exact (Lift.rep_map op h).unique (Lift.rep_map₂ (fun x _=>op x) h h)
lemma sqrt (hf:Global f):Global (fun i=>(f i).sqrt):=by
  obtain ⟨r,h,rfl⟩:=hf.lift
  have m (i:I):G.Mod (hsqrt (r i)):=mod_sqrt_global (h i)
  have p:IsInternal (fun i=>hsqrt (r i)):=by
    have k:=unary r Real.sqrt
    simp_rw [Lift.map_eq] at k
    exact k
  exact (res m p).congr fun i=>Scale.res_sqrt (h i)
lemma inv (hf:Global f) (hne:∀ i,f i≠0):Global (fun i=>(f i)⁻¹):=by
  obtain ⟨r,h,rfl⟩:=hf.lift
  have n (i:I):¬ G.Tiny (r i):=by
    intro t
    apply hne i
    apply Scale.res_eq
    rw [Scale.R.val_zero,AlmostEq,sub_zero]
    exact t
  have m (i:I):G.Mod (r i)⁻¹:=Scale.mod_inv_of_nontiny (n i)
  exact (res m (unary r (·⁻¹))).congr fun i=>Scale.res_inv (h i) (n i)
lemma div (hf:Global f) (hg:Global g) (hne:∀ i,g i≠0) :
    Global (fun i=>f i/g i):=by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)
lemma lift_nonneg (hf:Global f) (nn:∀ i,0≤f i) :
    ∃ r:(Arr I (fixed Real)),(∀ i,0≤r i)∧(∀ i,AlmostEq G.v (r i) (f i).val):=by
  obtain ⟨s,h⟩:=hf
  refine ⟨arrLift (fun a b:ℝ=>Max.max a b) (iconst I 0) s,?_,?_⟩
  · intro i
    rw [arrLift_apply,iconst_apply]
    exact le_max_left (0:Hy ℝ) (s i)
  intro i
  rw [arrLift_apply,iconst_apply]
  have m:(0:Hy ℝ)≤(f i).val:=nn i
  have t:=(AlmostEq.refl (g:=G.v) 0).max (h i)
  rw [max_eq_right m] at t
  exact t
lemma ite {p:I→Prop} [DecidablePred p] (hf:Global f) (hg:Global g)
    (hp:IsPredicate p:=by assumption) :
    Global (fun i=>if p i then f i else g i):=by
  classical
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  obtain ⟨q,hq⟩:=hp
  obtain ⟨w,a,b⟩:=switch_exists q r s
  refine ⟨w,?_⟩
  intro i
  by_cases e:p i
  · simp only [if_pos e,a i ((hq i).mp e)]
    exact hr i
  · simp only [if_neg e,b i (mt (hq i).mpr e)]
    exact hs i
end Global
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth Scale Filter ShelfModel Lift
namespace Oracle
variable {S:Site} {G:Scale}
lemma precision_ge:2≤precision :=
  le_max_left ..
lemma precision_pos:0<precision:=zero_lt_two.trans_le precision_ge
lemma ceiling_ge:2*precision≤ceiling:=by
  obtain ⟨j,X,u⟩:=exists_rep_hy precision
  apply (ple (pm (rep_std j (2:ℝ)) u) (rep_map Real.exp u)).mpr
  filter_upwards [(ple (pz j) u).mp precision_pos.le] with i hx
  calc
    2*X i≤(X i/2+1)^2:=by nlinarith [sq_nonneg (X i/2 - 1)]
    _≤(Real.exp (X i/2))^2:=pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
    _=_:=by rw [sq,← Real.exp_add,add_halves]
private lemma transport_inj {A B:Obj} (e:A=B):Function.Injective (itransport A B e):=by
  subst e
  intro x y h
  simpa only [itransport_eq] using h
private lemma tiny_of_gap {x:Hy ℝ} (hx:0<x) (h:Much G.v 1 x):G.Tiny x⁻¹:=by
  intro e
  have t:=e.mul (Grow.refl x)
  rw [one_mul,inv_mul_cancel₀ hx.ne'] at t
  exact h t
private lemma gap_bound {g x y:Hy ℝ} (hy:0<y) (h:Much g x y) : |x| < y :=
  (Much.abs_lt h).trans_eq (abs_of_pos hy)
private lemma almost_of_tiny {x y t:Hy ℝ} (d:y - x≤t) (e:G.Tiny t) :
    AlmostLE G.v y x:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) (e.max G.tiny_zero)
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max d le_rfl
lemma Low.thin {x:Hy ℝ} (h:Low G) (m:G.Mod x):Thin x:=by
  have e:precision≤ceiling:=by linarith only [precision_pos,ceiling_ge]
  have u:Grow G.v precision ceiling:=Grow.of_abs_le (by
    rw [abs_of_pos precision_pos,abs_of_pos (precision_pos.trans_le e)];exact e)
  exact fun a=>h (u.trans (Grow.change a m))
lemma Wins.res {x y:Hy ℝ} (w:Wins x y) (h:Low G) (m:G.Mod y) :
    AlmostLE G.v y x:=by
  have d:y - x≤1/precision^2*(precision - y):=by unfold Wins at w;linarith
  have t:=tiny_of_gap precision_pos h
  apply almost_of_tiny d
  have e:1/precision^2*(precision - y)=precision⁻¹ - (precision⁻¹*precision⁻¹)*y:=by
    have p:=precision_pos.ne'
    field_simp
    <;> ring
  rw [e]
  exact t.sub ((t.mul_mod t.mod).mul_mod m)
private lemma pos_mod {x y:Hy ℝ} (h:AlmostLE G.v x y) (m:G.Mod y) :
    G.Mod (max x 0):=by
  have d:G.Tiny (max (x-y) 0):=h
  apply Mod.of_between (d.mod.add m.abs) (le_max_right ..)
  exact max_le (by linarith only [le_max_left (x-y) 0,le_abs_self y])
    (add_nonneg (le_max_right ..) (abs_nonneg _))
private lemma bounded_between {x y:Hy ℝ} (h:AlmostLE G.v x y) (m:G.Mod x)
    (u:G.Mod (max y 0)):G.Mod y:=by
  have d:G.Tiny (max (x-y) 0):=h
  have t:G.Mod (max (-y) 0):=by
    apply Mod.of_between (d.mod.add m.abs) (le_max_right ..)
    exact max_le (by linarith only [le_max_left (x-y) 0,neg_le_abs x])
      (add_nonneg (le_max_right ..) (abs_nonneg _))
  have e:y=max y 0 - max (-y) 0:=by
    rcases le_total y 0 with a|a
    · rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  exact e.symm ▸ u.sub t
structure Viable (S:Site) (G:Scale) (m:Menu):Prop where
  safe:∀ f∈m,Safe S G f
  upper:∀ f∈m,G.Mod (max (master.eval f) 0)
  has:∃ f∈m,G.Mod (master.eval f)
structure Winner (G:Scale) (m:Menu) (f:Read):Prop where
  mem:f∈m
  mod:G.Mod (master.eval f)
  beats:∀ g∈m,AlmostLE G.v (master.eval g) (master.eval f)
variable {m:Menu} {x:G.R} {f:Read}
lemma Offers.viable (o:Offers S m x):Viable S G m where
  safe:=o.safe
  upper g hg:=pos_mod (o.le g hg) x.mod
  has :=
    let ⟨g,hg,e⟩:=o.attain
    ⟨g,hg,e.bounded x.mod⟩
lemma Winner.attains (w:Winner G m f) (o:Offers S m x) :
    AlmostEq G.v (master.eval f) x.val:=by
  obtain ⟨g,hg,e⟩:=o.attain
  exact (o.le _ w.mem).antisymm (e.symm.le.trans (w.beats g hg))
lemma Viable.winner (v:Viable S G m) (mem:f∈m)
    (b:∀ g∈m,G.Mod (master.eval g)→AlmostLE G.v (master.eval g) (master.eval f)) :
    Winner G m f:=by
  have mf:G.Mod (master.eval f):=by
    obtain ⟨g,hg,mg⟩:=v.has
    exact bounded_between (b g hg mg) mg (v.upper _ mem)
  refine ⟨mem,mf,fun g hg => ?_⟩
  by_cases mg:G.Mod (master.eval g)
  · exact b g hg mg
  exact AlmostLE.of_le (le_of_not_ge fun e=>mg (bounded_between (AlmostLE.of_le e) mf (v.upper g hg)))
lemma Low.guarded {z:Hy ℝ} (h:Low G) (mz:G.Mod z):Guarded z :=
  ⟨h.thin mz,fun k=>h (Grow.change k (mz.max G.mod_zero))⟩
lemma Guarded.box {z:Hy ℝ} (h:Guarded z):Box z:=by
  have m:Grow (max z 0) (max z 0) 1:=Grow.base_of_le le_rfl
  have e:=gap_bound precision_pos (Grow.trans_much (m.add (Grow.refl 1)) h.2)
  have p:=precision_pos
  have c:=ceiling_ge
  constructor
  · linarith only [le_max_left z 0,(le_abs_self _).trans_lt e]
  · have a:Grow z (2*z) 1:=by
      have k:Grow z 2 1:=Grow.weaken (grow_std (2:ℝ))
      simpa only [mul_one] using k.mul (Grow.base_of_le (x:=z) le_rfl)
    have t:=gap_bound (show 0<ceiling from by linarith) (Grow.trans_much a h.1)
    linarith only [c,(abs_lt.mp t).1]
lemma Viable.nonempty (v:Viable S G m):∃ f,f∈m :=
  let ⟨g,hg,_⟩:=v.has
  ⟨g,hg⟩
lemma select_blank :
    ∃ p:(Arr Menu Read), ∀ (G:Scale) (m:Menu) {S:Site},
      Viable S G m→(∀ g∈m,master.eval g=g blank)→Winner G m (p m):=by
  obtain ⟨p,hp⟩:=optimizeBlank (1/horizonH) (one_div_pos.mpr horizon_inf.1)
  refine ⟨p,fun G m _ v e => ?_⟩
  have b (g) (hg:g∈m):g blank≤horizonH:=by
    rw [← e _ hg]
    exact (le_max_left _ _).trans ((le_abs_self _).trans (gap_bound horizon_inf.1 (Grow.trans_much (v.upper g hg) G.below)).le)
  obtain ⟨mem,win⟩:=hp m v.nonempty ⟨_,b⟩
  refine v.winner mem (fun g hg _ => ?_)
  rw [e g hg,e _ mem]
  exact almost_of_tiny (sub_le_iff_le_add'.mpr (win g hg)) (by rw [one_div];exact tiny_of_gap horizon_inf.1 G.below)
variable {I:Obj}
lemma select [Testable I] (m:(Arr I Menu)) (v:∀ i,Viable S G (m i)) :
    ∃ p:(Arr Menu Read), ∀ i,Winner G (m i) (p (m i)):=by
  by_cases l:Low G
  swap
  · obtain ⟨p,hp⟩:=select_blank
    exact ⟨p,fun i=>hp G _ (v i) (fun g hg=>((v i).safe g hg).const l _)⟩
  let a:=itransport _ _ (congrArg (Arr I) menu_type) m
  obtain ⟨s,hs,h⟩:=fits_range a
  have h' (m':Menu):inSet (asMenu m') s ↔ ∃ i,m i=m':=by
    rw [h]
    apply exists_congr
    intro i
    rw [show a i=asMenu (m i) from move_eval menu_type m i]
    exact (transport_inj menu_type).eq_iff
  obtain ⟨p,hp⟩:=spec.opt s hs (S.often.mono (fun t ht m' hm=>by
    obtain ⟨i,rfl⟩:=(h' m').mp hm
    exact ⟨(v i).nonempty,fun r hr=>(((v i).safe r hr).guard l t ht).box⟩))
  refine ⟨p,fun i => ?_⟩
  obtain ⟨mem,win⟩:=hp _ ((h' _).mpr ⟨i,rfl⟩)
  exact (v i).winner mem (fun g hg mg=>(win g hg).res l mg)
lemma attain [Testable I] {m:(Arr I Menu)} {x:I→G.R}
    (o:∀ i,Offers S (m i) (x i)) :
    ∃ p:(Arr I Read), ∀ i,p i∈m i∧AlmostEq G.v (master.eval (p i)) (x i).val:=by
  obtain ⟨p,hp⟩:=select m (fun i=>(o i).viable)
  exact ⟨icomp p m,fun i=>by rw [icomp_apply];exact ⟨(hp i).mem,(hp i).attains (o i)⟩⟩
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
open Oracle Filter Transfer ShelfModel Lift
variable {S:Site} {G:Scale} {I J:Obj} {f g:I→G.R}
lemma fixed_internal {A:Obj.{u}} {B:Obj.{v}} {X:Type u} {Y:Type v}
    (a:∀ j,Rep j A (fun _=>X)) (b:∀ j,Rep j B (fun _=>Y))
    (f:A→B) (F:X→Y)
    (p:∀ {j:Stage} {x:A} {Z:Sample→X},Rep j x Z→Rep j (f x) (fun i=>F (Z i))) :
    IsInternal f:=by
  obtain ⟨g,hg⟩:=(rep_arr (a .first) (b .first)).exists_represented (fun _=>F)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨r,W,h⟩:=(a .first).exists_rep x
  exact (p h).unique (rep_ieval (a _) (b _) (hg.reidx r) h)
private lemma blank_internal:IsInternal (fun f:Read=>f blank) :=
  fixed_internal rep_read (fun j=>rep_std j ℝ) _ (fun f=>f ∅)
    (fun h=>rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) h (rep_std _ (∅ : Oracle.World)))
private lemma const_internal:IsInternal (fun a:Hy ℝ=>iconst Worlds a) :=
  fixed_internal (fun j=>rep_std j ℝ) rep_read _ (fun a _=>a)
    (fun h=>rep_iconst (rep_std _ Oracle.World) (rep_std _ ℝ) h)
namespace Reward
lemma congr (hf:Reward f) (h:∀ i,f i=g i):Reward g :=
  funext h ▸ hf
lemma of_menus (S:Site) (m:I→Menu)
    (o:∀ i,Offers S (m i) (f i))
    (hm:IsInternal m:=by assumption):Reward f :=
  let ⟨m,e⟩:=hm
  ⟨S,m,e ▸ o⟩
lemma pull (hf:Reward f) (u:J→I) (hu:IsInternal u:=by assumption) :
    Reward (fun j=>f (u j)):=by
  obtain ⟨u,rfl⟩:=hu
  obtain ⟨S,m,o⟩:=hf
  exact ⟨S,icomp m u,fun j=>by rw [icomp_apply];exact o _⟩
lemma ite {p:I→Prop} [DecidablePred p] (hf:Reward f) (hg:Reward g)
    (hp:IsPredicate p:=by assumption) :
    Reward (fun i=>if p i then f i else g i):=by
  classical
  obtain ⟨S,m,om⟩:=hf
  obtain ⟨T,n,on⟩:=hg
  obtain ⟨q,hq⟩:=hp
  obtain ⟨w,a,b⟩:=switch_exists q m n
  refine ⟨S.inter T,w,?_⟩
  intro i
  by_cases e:p i
  · simp only [if_pos e,a i ((hq i).mp e)]
    exact (om i).left T
  · simp only [if_neg e,b i (mt (hq i).mpr e)]
    exact (on i).right S
lemma global [Testable I] (hf:Reward f):Global f:=by
  obtain ⟨S,m,o⟩:=hf
  obtain ⟨p,hp⟩:=attain o
  exact Global.of_approx (fun i=>master.eval (p i)) (fun i=>(hp i).2)
    (Legal.internal (legal_fun fun _ _ h=>master.legal_eval.map ((legal_ieval_const p).map h)))
lemma legal (hf:Reward f):Legal f:=by
  apply legal_fun
  intro J x hx
  exact plot_iff_legal.mpr ((hf.pull x hx.internal).global.legal)
lemma global_of_blank {m:(Arr I Menu)} (o:∀ i,Offers S (m i) (f i))
    (e:∀ i, ∀ g∈m i,master.eval g=g blank):Global f:=by
  obtain ⟨p,hp⟩:=select_blank
  refine Global.of_approx (fun i=>p (m i) blank) (fun i => ?_)
    (blank_internal.comp ((isInternal_arr p).comp (isInternal_arr m)))
  have w:=hp G _ (o i).viable (e i)
  rw [← e i _ w.mem]
  exact w.attains (o i)
lemma global_of_high (hf:Reward f) (h:¬Low G):Global f :=
  let ⟨_,_,o⟩:=hf
  global_of_blank o (fun i g hg=>((o i).safe g hg).const h _)
end Reward
namespace Oracle
def single (r:Read):Menu :=
  itransport _ _ menu_type.symm (Lift.map (fun y x:Reader=>x=y) (asReader r))
lemma single_rep {j:Stage} {r:Read} {R:Sample→Reader} (hr:Rep j r R) :
    Rep j (single r) (fun i x=>x=R i) :=
  rep_itransport (rep_std _ (Reader→Prop)) (rep_menu j) menu_type.symm (fun _=>rfl)
    (rep_map (fun y x:Reader=>x=y) (repr_reader hr))
lemma single_internal:IsInternal single :=
  fixed_internal rep_read rep_menu _ (fun y x=>x=y) (fun h=>single_rep h)
@[simp] theorem mem_single {r g:Read}:g∈single r↔g=r:=by
  obtain ⟨u,R,hr⟩:=(rep_read .first).exists_rep r
  obtain ⟨v,G,hg⟩:=(rep_read u.stage).exists_rep g
  have h:=hr.reidx v
  exact (rep_truth (rep_ieval (rep_read _) (rep_std _ Prop) (single_rep h) hg)).trans
    (hg.eq_iff h).symm
lemma offers_single {r:Read} {x:G.R}
    (e:AlmostEq G.v (master.eval r) x.val)
    (h:Safe S G r) :
    Offers S (single r) x where
  safe g hg:=by
    obtain rfl:=mem_single.mp hg
    exact h
  le g hg:=by obtain rfl:=mem_single.mp hg;exact e.le
  attain:=⟨r,mem_single.mpr rfl,e⟩
end Oracle
lemma Reward.of_eval (low:Low G) (r:I→Read)
    (e:∀ i,AlmostEq G.v (master.eval (r i)) (f i).val)
    (safe:∀ᶠ ω in master.around, ∀ i,Guarded (ω.eval (r i)))
    (hr:IsInternal r:=by assumption) :
    Reward f:=by
  obtain ⟨r,rfl⟩:=hr
  exact of_menus ⟨_,safe⟩ (fun i=>single (r i))
    (fun i=>offers_single (e i) ⟨(fun _ _ g=>g i),fun n=>(n low).elim⟩)
    (single_internal.comp (isInternal_arr r))
lemma Reward.res_eval (low:Low G) {r:I→Read}
    (m:∀ i,G.Mod (master.eval (r i)))
    (safe:∀ᶠ ω in master.around, ∀ i,Guarded (ω.eval (r i)))
    (hr:IsInternal r:=by assumption) :
    Reward (fun i=>G.res (master.eval (r i))) :=
  .of_eval low r (fun i=>Scale.res_approx (m i)) safe hr
lemma Global.reward (hf:Global f):Reward f:=by
  obtain ⟨r,h⟩:=hf
  refine Reward.of_menus Site.all (fun i=>single (iconst _ (r i)))
    (fun i=>offers_single (by simpa using h i) ⟨?_,by simp⟩)
    (single_internal.comp (const_internal.comp (isInternal_arr r)))
  intro l ω _
  rw [Observer.eval_const]
  exact l.guarded ((h i).bounded (f i).mod)
lemma Reward.const (x:G.R):Reward (fun _:I=>x) :=
  (Global.const x).reward
lemma Legal.reward [Testable I] (hf:Legal f):Reward f :=
  hf.global.reward
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth Filter ShelfModel Transfer Transfer.Prog Lift
variable {G:Scale} {I J:Obj} {f:I→G.R}
lemma curry_pred {p:J→I→Prop}
    (hp:IsPredicate (fun z:ProdObj J I=>p (ifst z) (isnd z))) :
    ∃ q:Arr J (IPred I),p=fun j i=>i∈q j:=by
  obtain ⟨r,hr⟩:=hp
  obtain ⟨k,A,B,a,b⟩:=pair_rep_hy J I
  obtain ⟨v,R,h⟩:=(rep_arr (rep_prod a b) (rep_std _ Prop)).exists_rep r
  have a:=a.reidx v
  have b:=b.reidx v
  obtain ⟨q,t⟩:=(rep_arr a (rep_arr b (rep_std _ Prop))).exists_represented
    (fun n x y=>R n (x,y))
  refine ⟨q,funext fun j=>funext fun i=>propext ?_⟩
  have e:=hr (ipair j i)
  simp only [ifst_ipair,isnd_ipair] at e
  rw [e]
  obtain ⟨u,X,hx⟩:=a.exists_rep j
  obtain ⟨w,Y,hy⟩:=(b.reidx u).exists_rep i
  have a:=(a.reidx u).reidx w
  have b:=(b.reidx u).reidx w
  have m:=rep_ieval (rep_prod a b) (rep_std _ Prop) ((h.reidx u).reidx w)
    (rep_ipair a b (hx.reidx w) hy)
  have z:=rep_ieval a (rep_arr b (rep_std _ Prop)) ((t.reidx u).reidx w) (hx.reidx w)
  exact (rep_truth m).trans (rep_truth (rep_ieval b (rep_std _ Prop) z hy)).symm
private lemma choose_arr {j:Stage} {A:Sample→Type u} {B:Sample→Type v}
    {I:Obj.{u}} {J:Obj.{v}} (a:Rep j I A) (b:Rep j J B)
    (P:J→I→Prop) (R:∀ n,B n→A n→Prop)
    (e:∀ (x:J) (y:I) (r:Reidx j) (X:∀ i,B (r i)) (Y:∀ i,A (r i)),
      Rep r.stage x X→Rep r.stage y Y→Tr r.stage (P x y) (fun i=>R (r i) (X i) (Y i)))
    (h:∀ x, ∃ y,P x y):∃ g:Arr J I, ∀ x,P x (g x):=by
  have f:=(tr_all J _ (fun x=>∃ y,P x y) (fun n x=>∃ y,R n x y) b (by
    intro x r X hx
    refine tr_ex I _ _ _ (a.reidx r) ?_
    intro y q Y hy
    exact e x y (r.comp q) _ _ (hx.reidx q) hy)).mp h
  obtain ⟨u,_,s⟩:=reindex_of_eventually f
  choose F hf using s
  obtain ⟨g,t⟩:=(rep_arr (b.reidx u) (a.reidx u)).exists_represented F
  refine ⟨g,?_⟩
  intro x
  obtain ⟨r,X,hx⟩:=(b.reidx u).exists_rep x
  have hg:=rep_ieval ((b.reidx u).reidx r) ((a.reidx u).reidx r) (t.reidx r) hx
  exact (e x (g x) (u.comp r) _ _ hx hg).mpr (Eventually.of_forall fun i=>hf _ _)
private lemma memP {j:Stage} {A:Sample→Type u} {I:Obj.{u}} (a:Rep j I A)
    {q:IPred I} {Q:∀ i,A i→Prop} {y:I} {Y:∀ i,A i}
    (hq:Rep j q Q) (hy:Rep j y Y):Tr j (y∈q) (fun i=>Q i (Y i)) :=
  rep_truth (rep_ieval a (rep_std _ Prop) hq hy)
namespace Oracle
variable {S:Site}
def poolFn {I:Obj.{u}} (m:Arr I Menu):Arr (IPred I) Menu :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Reader→Prop)) (fun ρ=>(ρ.1.2→Prop)→Reader→Prop) (fun ρ=>fun (q:ρ.1.2→Prop) (r:Reader)=>∃ k,q k∧ρ.2 k r) (push _ _ (Arr I Menu) (push _ _ (fixed (Type u)) empty I) m) (Arr (IPred I) Menu) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_arr hI (rep_menu j)).exists_rep m
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hm) (rep_arr (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)) (rep_menu r1.stage)))
set_option maxHeartbeats 1500000 in
lemma rep_poolFn {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:Arr I Menu} {am:(i:Sample)→(aI i)→Reader→Prop} (hm:Rep j m am) :
    Rep j (poolFn m) (fun i=>fun (q:(aI i)→Prop) (r:Reader)=>∃ k,q k∧(am i) k r) :=
  Transfer.Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm)
def pool (m:Arr I Menu) (q:IPred I):Menu:=poolFn m q
lemma mem_pool {m:Arr I Menu} {q:IPred I} {r:Read} :
    r∈pool m q ↔ ∃ i∈q,r∈m i:=by
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨u,M,h⟩:=(rep_arr a (rep_menu j)).exists_rep m
  obtain ⟨v,Q,g⟩:=(rep_arr (a.reidx u) (rep_std _ Prop)).exists_rep q
  obtain ⟨w,R,t⟩:=(rep_read v.stage).exists_rep r
  have a:=((a.reidx u).reidx v).reidx w
  have h:=(h.reidx v).reidx w
  have g:=g.reidx w
  have e:=rep_ieval (rep_arr a (rep_std _ Prop)) (rep_menu _) (rep_poolFn a h) g
  refine (memP (rep_read _) e t).trans (Iff.symm ?_)
  refine tr_ex I _ _ _ a ?_
  intro i z X hx
  have d:=rep_ieval (a.reidx z) (rep_menu _) (h.reidx z) hx
  exact tr_and _ _ _ _ (memP (a.reidx z) (g.reidx z) hx)
    (memP (rep_read _) d (t.reidx z))
variable {m:(Arr I Menu)} {q:IPred I}
lemma viable_pool (o:∀ i,Offers S (m i) (f i))
    (ne:∃ i,i∈q):Viable S G (pool m q) where
  safe r h :=
    let ⟨i,_,hi⟩:=mem_pool.mp h
    (o i).safe r hi
  upper r h :=
    let ⟨i,_,hi⟩:=mem_pool.mp h
    (o i).viable.upper r hi
  has :=
    let ⟨i,hi⟩:=ne
    let ⟨r,hr,b⟩:=(o i).viable.has
    ⟨r,mem_pool.mpr ⟨i,hi,hr⟩,b⟩
lemma offers_pool (o:∀ i,Offers S (m i) (f i))
    {x:G.R} (le:∀ i∈q,f i≤x) (eq:∃ i∈q,f i=x) :
    Offers S (pool m q) x where
  safe r h :=
    let ⟨i,_,hi⟩:=mem_pool.mp h
    (o i).safe r hi
  le r h :=
    let ⟨i,g,hi⟩:=mem_pool.mp h
    ((o i).le r hi).trans (.of_le (le i g))
  attain:=by
    obtain ⟨i,g,rfl⟩:=eq
    obtain ⟨r,h,e⟩:=(o i).attain
    exact ⟨r,mem_pool.mpr ⟨i,g,h⟩,e⟩
end Oracle
open Oracle
private lemma family_select (q:Arr J (IPred I)) (m:Arr I Menu) (w:Arr J Read)
    (h:∀ j, ∃ i∈q j,w j∈m i) :
    ∃ g:Arr J I, ∀ j,g j∈q j∧w j∈m (g j):=by
  obtain ⟨k,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨r,Q,hq⟩:=(rep_arr b (rep_arr a (rep_std k Prop))).exists_rep q
  obtain ⟨u,M,hm⟩:=(rep_arr (a.reidx r) (rep_menu _)).exists_rep m
  obtain ⟨v,W,hw⟩:=(rep_arr ((b.reidx r).reidx u) (Oracle.rep_read _)).exists_rep w
  have a:=((a.reidx r).reidx u).reidx v
  have b:=((b.reidx r).reidx u).reidx v
  have hq:=(hq.reidx u).reidx v
  have hm:=hm.reidx v
  refine choose_arr a b (fun j i=>i∈q j∧w j∈m i)
    (fun n j i=>Q (u (v n)) j i∧M (v n) i (W n j)) ?_ h
  intro x y z X Y hx hy
  have l:=rep_ieval (b.reidx z) (rep_arr (a.reidx z) (rep_std _ Prop)) (hq.reidx z) hx
  have n:=rep_ieval (b.reidx z) (Oracle.rep_read _) (hw.reidx z) hx
  have t:=rep_ieval (a.reidx z) (rep_menu _) (hm.reidx z) hy
  exact tr_and _ _ _ _ (memP (a.reidx z) l hy) (memP (Oracle.rep_read _) t n)
private lemma lift_pred (q:IPred I) :
    IsPredicate (fun z:ProdObj J I=>isnd z∈q):=by
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy J I
  obtain ⟨r,Q,h⟩:=(rep_arr b (rep_std j Prop)).exists_rep q
  have a:=a.reidx r
  have b:=b.reidx r
  obtain ⟨p,hp⟩:=(rep_arr (rep_prod a b) (rep_std _ Prop)).exists_represented
    (fun n z=>Q n z.2)
  refine ⟨p,fun z => ?_⟩
  obtain ⟨u,Z,t⟩:=(rep_prod a b).exists_rep z
  exact (memP (b.reidx u) (h.reidx u) (rep_isnd (a.reidx u) (b.reidx u) t)).trans
    (memP ((rep_prod a b).reidx u) (hp.reidx u) t).symm
lemma Reward.maximize [Testable J] (hf:Reward f) (p:J→I→Prop)
    (ne:∀ j, ∃ i,p j i)
    (hp:IsPredicate (fun z:(ProdObj J I)=>p (ifst z) (isnd z)):=by assumption) :
    ∃ g:(Arr J I), ∀ j,p j (g j) ∧ ∀ i,p j i→f i≤f (g j):=by
  obtain ⟨q,rfl⟩:=curry_pred hp
  obtain ⟨S,m,o⟩:=hf
  obtain ⟨n,en⟩:IsInternal (fun j=>pool m (q j)) :=
    (isInternal_arr (poolFn m)).comp (isInternal_arr q)
  obtain ⟨s,hs⟩:=select n (fun j=>by
    rw [← en]
    exact viable_pool o (ne j))
  rw [← en] at hs
  have h (j):=mem_pool.mp (hs j).mem
  obtain ⟨g,hg⟩:∃ g:(Arr J I), ∀ j,
      g j∈q j∧s (pool m (q j))∈m (g j):=by
    have e:∀ j, ∃ i∈q j,(icomp s (icomp (poolFn m) q)) j∈m i:=by
      intro j
      rw [icomp_apply,icomp_apply]
      exact h j
    simpa only [icomp_apply,pool] using family_select q m _ e
  refine ⟨g,fun j=>⟨(hg j).1,fun i hi=>Scale.R.le_iff.mpr ?_⟩⟩
  obtain ⟨r,hr,e⟩:=(o i).attain
  exact (e.symm.le.trans ((hs j).beats r (mem_pool.mpr ⟨i,hi,hr⟩))).trans
    ((o _).le _ (hg j).2)
lemma Reward.exists_maxOn (hf:Reward f) (p:I→Prop)
    (ne:∃ i,p i)
    (hp:IsPredicate p:=by assumption) :
    ∃ i,p i ∧ ∀ k,p k→f k≤f i:=by
  obtain ⟨q,hq⟩:=hp
  have:p=fun i=>i∈q:=funext fun i=>propext (hq i)
  subst p
  obtain ⟨g,hg⟩:=hf.maximize (fun (_:fixed Unit) i=>i∈q) (fun _=>ne) (lift_pred q)
  exact ⟨_,hg (std ())⟩
lemma Reward.exists_max [Nonempty I] (hf:Reward f):∃ i, ∀ k,f k≤f i:=by
  obtain ⟨i,_,h⟩:=hf.exists_maxOn (fun _=>True) (by simp)
    ⟨IPred.fullP,fun _=>iff_of_true trivial (IPred.mem_fullP _)⟩
  exact ⟨i,fun k=>h k trivial⟩
private lemma approx_internal (q:Arr J (IPred I)) (r:Arr I (fixed ℝ))
    (ne:∀ j, ∃ i,i∈q j) (bound:∀ i,r i≤horizonH) :
    ∃ g:Arr J I, ∀ j,g j∈q j ∧ ∀ i∈q j,r i≤r (g j)+1/horizonH:=by
  obtain ⟨k,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨u,Q,hq⟩:=(rep_arr b (rep_arr a (rep_std k Prop))).exists_rep q
  obtain ⟨v,R,hr⟩:=(rep_arr (a.reidx u) (rep_std _ ℝ)).exists_rep r
  obtain ⟨w,H,hh⟩:=(rep_std v.stage ℝ).exists_rep horizonH
  have a:=((a.reidx u).reidx v).reidx w
  have b:=((b.reidx u).reidx v).reidx w
  have hq:=(hq.reidx v).reidx w
  have hr:=hr.reidx w
  have e:=(tr_all J _ (fun j=>∃ i,i∈q j)
    (fun n j=>∃ i,Q (v (w n)) j i) b (by
      intro j z X hx
      have t:=rep_ieval (b.reidx z) (rep_arr (a.reidx z) (rep_std _ Prop)) (hq.reidx z) hx
      refine tr_ex I _ _ _ (a.reidx z) ?_
      intro i d Y hy
      exact memP ((a.reidx z).reidx d) (t.reidx d) hy)).mp ne
  have f:=(tr_all I _ (fun i=>r i≤horizonH) (fun n i=>R (w n) i≤H n) a
    (fun i z Y hy=>ple (rep_ieval (a.reidx z) (rep_std _ ℝ) (hr.reidx z) hy) (hh.reidx z))).mp bound
  have p:=(plt (pz _) hh).mp horizon_inf.1
  obtain ⟨d,_,t⟩:=reindex_of_eventually (e.and (f.and p))
  have best:=fun n x=>approx_exists _ (R (w (d n))) (one_div_pos.mpr (t n).2.2)
    ((t n).1 x) ⟨_,fun i _=>(t n).2.1 i⟩
  choose F hf using best
  obtain ⟨g,hg⟩:=(rep_arr (b.reidx d) (a.reidx d)).exists_represented F
  refine ⟨g,?_⟩
  intro j
  obtain ⟨z,X,hx⟩:=(b.reidx d).exists_rep j
  have b:=(b.reidx d).reidx z
  have a:=(a.reidx d).reidx z
  have g1:=rep_ieval b a (hg.reidx z) hx
  have q1:=rep_ieval b (rep_arr a (rep_std _ Prop)) ((hq.reidx d).reidx z) hx
  have r1:=(hr.reidx d).reidx z
  have g2:=rep_ieval a (rep_std _ ℝ) r1 g1
  have bnd:=pa g2 (pd (po _) ((hh.reidx d).reidx z))
  refine ⟨(memP a q1 g1).mpr (Eventually.of_forall fun n=>(hf _ _).1),?_⟩
  intro i hi
  obtain ⟨c,Y,hy⟩:=a.exists_rep i
  have l:=(memP (a.reidx c) (q1.reidx c) hy).mp hi
  exact (ple (rep_ieval (a.reidx c) (rep_std _ ℝ) (r1.reidx c) hy) (bnd.reidx c)).mpr
    (l.mono fun n e=>(hf _ _).2 _ e)
lemma Global.maximize (hf:Global f) (p:J→I→Prop)
    (ne:∀ j, ∃ i,p j i)
    (hp:IsPredicate (fun z:(ProdObj J I)=>p (ifst z) (isnd z)):=by assumption) :
    ∃ g:(Arr J I), ∀ j,p j (g j) ∧ ∀ i,p j i→f i≤f (g j):=by
  obtain ⟨q,rfl⟩:=curry_pred hp
  obtain ⟨r,hr⟩:=hf
  have b (i:I):r i≤horizonH:=by
    have m:=(hr i).bounded (f i).mod
    exact (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much m G.below)).le.trans_eq
      (abs_of_pos horizon_inf.1))
  obtain ⟨g,hg⟩:=approx_internal q r ne b
  refine ⟨g,fun j=>⟨(hg j).1,fun i hi=>Scale.R.le_iff.mpr ?_⟩⟩
  refine (hr i).symm.le.trans (AlmostLE.trans ?_ (hr (g j)).le)
  have d:=(hg j).2 i hi
  have t:G.Tiny (1/horizonH):=by
    rw [one_div]
    intro e
    have k:=e.mul (Grow.refl horizonH)
    rw [one_mul,inv_mul_cancel₀ horizon_inf.1.ne'] at k
    exact G.below k
  apply Grow.trans_much _ (t.max G.tiny_zero)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max (by linarith only [d]) le_rfl
variable {g:J→G.R}
lemma Reward.of_max (hf:Reward f) (p:J→I→Prop)
    (le:∀ j i,p j i→f i≤g j)
    (eq:∀ j, ∃ i,p j i∧f i=g j)
    (hp:IsPredicate (fun z:(ProdObj J I)=>p (ifst z) (isnd z)):=by assumption) :
    Reward g:=by
  obtain ⟨q,rfl⟩:=curry_pred hp
  obtain ⟨S,m,o⟩:=hf
  exact of_menus S (fun j=>pool m (q j)) (fun j=>offers_pool o (le j) (eq j))
    ((isInternal_arr (poolFn m)).comp (isInternal_arr q))
lemma Global.of_max (hf:Global f) (p:J→I→Prop)
    (le:∀ j i,p j i→f i≤g j)
    (eq:∀ j, ∃ i,p j i∧f i=g j)
    (hp:IsPredicate (fun z:(ProdObj J I)=>p (ifst z) (isnd z)):=by assumption) :
    Global g:=by
  obtain ⟨s,h⟩:=hf.maximize p (fun j=>(eq j).imp (fun _=>And.left)) hp
  refine (hf.pull s (isInternal_arr s)).congr fun j=>le_antisymm (le j _ (h j).1) ?_
  obtain ⟨i,hi,e⟩:=eq j
  exact e ▸ (h j).2 i hi
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open ShelfModel Filter Transfer
def Boxed {I:Obj} {D:I→Obj} (x:∀ i,D i) :=
  IsInternal (fun i=>ibox (x i))
variable {I:Obj.{u}} {D:I→Obj.{v}}
lemma IsInternal.opack_apply {J:Obj} {f:I→J} (h:IsInternal f) (i:I) :
    opack f i=f i:=ipack_apply_of_internal h i
def IsInternal.sec (h:IsInternal D) (x:ISections D) (i:I):D i :=
  itransport _ _ (h.opack_apply i) (deval (B:=opack D) x i)
lemma IsInternal.sec_ext (h:IsInternal D) {x y:ISections D}
    (e:∀ i,h.sec x i=h.sec y i):x=y:=by
  refine darr_ext (B:=opack D) fun i=>ibox_inj ?_
  simpa [sec] using congrArg ibox (e i)
variable {x:∀ i,D i}
lemma Boxed.family (hx:Boxed x):IsInternal D:=by
  have b:IsInternal (@Dyn.type.{v}) :=
    fixed_internal (fun j=>rep_std j GermKit.D.{v}) (fun j=>rep_std j (Type v))
      _ GermKit.D.type (fun h=>rep_dyn h)
  have k:IsInternal (fun i=>Dyn.type (ibox (x i))):=IsInternal.comp b hx
  simpa only [Dyn.type_ibox] using k
def Boxed.code (hx:Boxed x):ISections D :=
  Dyn.unpack (opack D) (opack fun i=>ibox (x i)) fun i=>by
    rw [IsInternal.opack_apply hx,hx.family.opack_apply,Dyn.type_ibox]
@[simp] theorem IsInternal.sec_code (h:IsInternal D) (hx:Boxed x) (i:I) :
    h.sec hx.code i=x i:=by
  apply ibox_inj
  unfold sec Boxed.code
  rw [ibox_itransport,Dyn.unpack_apply,IsInternal.opack_apply hx]
lemma Boxed.sections (hx:Boxed x) :
    ∃ y:ISections D, ∃ h:IsInternal D,x=h.sec y :=
  ⟨hx.code,hx.family,funext fun _=>(IsInternal.sec_code ..).symm⟩
lemma IsInternal.boxed {J:Obj} {f:I→J} (h:IsInternal f):Boxed f:=by
  unfold Boxed
  simp_rw [ibox_apply]
  exact (isInternal_arr (iboxFn J)).comp h
lemma Boxed.internal {J:Obj} {f:I→J} (h:Boxed f):IsInternal f:=by
  obtain ⟨g,e⟩:=h
  obtain ⟨w,z⟩:=unbox_arr (B:=J) g (fun i=>⟨f i,congrFun e i⟩)
  exact ⟨w,funext fun i=>ibox_inj ((congrFun e i).trans (z i).symm)⟩
lemma Boxed.pull (hx:Boxed x) {J:Obj} {u:J→I} (hu:IsInternal u) :
    Boxed (fun j=>x (u j)) :=
  IsInternal.comp hx hu
lemma Legal.isBoxed [Testable I] (hx:Legal x):Boxed x :=
  hx.boxed.internal
lemma Boxed.legal (hx:Boxed x):Legal x :=
  legal_fun fun _ _ h=>IsInternal.comp hx h.internal
def Extend (D:I→Obj.{v}):Obj:=ISigma (opack D)
def Extend.index (p:Extend D):I:=ISigma.fst (A:=opack D) p
namespace IsInternal
open Extend
def slot (h:IsInternal D) (p:Extend D):D (index p) :=
  itransport _ _ (h.opack_apply (index p)) (ISigma.snd p)
def pair (h:IsInternal D) (i:I) (k:D i):Extend D :=
  ISigma.mk i (itransport _ _ (h.opack_apply i).symm k)
@[simp] theorem index_pair (h:IsInternal D) (i:I) (k:D i):index (h.pair i k)=i:=by
  exact ISigma.fst_mk ..
@[simp] theorem boxed_slot_pair (h:IsInternal D) (i:I) (k:D i) :
    ibox (h.slot (h.pair i k))=ibox k:=by
  unfold slot pair
  refine Eq.trans (ibox_itransport _ _ _ _) ?_
  exact (ISigma.apply_mk (A:=opack D) (fun _ x=>ibox x) i
    (itransport _ _ (h.opack_apply i).symm k)).trans (ibox_itransport ..)
lemma slot_pair (h:IsInternal D) (i:I) (k:D i) :
    (⟨index (h.pair i k),h.slot (h.pair i k)⟩:Σ j,D j)=⟨i,k⟩:=by
  let aux {i j:I} {x:D i} {y:D j} (h:i=j) (e:ibox x=ibox y) :
      (⟨i,x⟩:Σ j,D j)=⟨j,y⟩:=by subst j;rw [ibox_inj e]
  apply aux (index_pair ..) (boxed_slot_pair ..)
lemma apply_pair (h:IsInternal D) {β:Sort w} (f:∀ i,D i→β)
    (i:I) (k:D i) :
    f (index (h.pair i k)) (h.slot (h.pair i k))=f i k :=
  congrArg (fun p:Σ j,D j=>f p.1 p.2) (slot_pair ..)
@[simp] theorem pair_slot (h:IsInternal D) (p:Extend D) :
    h.pair (index p) (h.slot p)=p:=by
  unfold pair slot
  let t:=ISigma.snd (A:=opack D) p
  have e:itransport _ _ (h.opack_apply (index p)).symm
      (itransport _ _ (h.opack_apply (index p)) t)=t :=
    ibox_inj ((ibox_itransport ..).trans (ibox_itransport ..))
  exact (congrArg (ISigma.mk (A:=opack D) (index p)) e).trans (ISigma.eta p)
private lemma sigma_fields (A:Arr I (fixed (Type v))) :
    IsInternal (fun p:ISigma A=>ISigma.fst p) ∧
    IsInternal (fun p:ISigma A=>ibox (ISigma.snd p)):=by
  obtain ⟨j,X,u⟩:=exists_rep_hy I
  obtain ⟨r,F,h⟩:=(rep_arr u (rep_std _ (Type v))).exists_rep A
  have a:=u.reidx r
  have b:=rep_sigma a h
  obtain ⟨g,m⟩:=(rep_arr b a).exists_represented (fun _ t=>t.1)
  obtain ⟨k,d⟩:=(rep_arr b (rep_std _ GermKit.D.{v})).exists_represented
    (fun n t=>GermKit.D.mk (F n t.1) t.2)
  refine ⟨⟨g,funext fun p => ?_⟩,⟨k,funext fun p => ?_⟩⟩
  · obtain ⟨q,Y,hp⟩:=b.exists_rep p
    exact (rep_sfst (a.reidx q) (h.reidx q) hp).unique
      (rep_ieval (b.reidx q) (a.reidx q) (m.reidx q) hp)
  · obtain ⟨q,Y,hp⟩:=b.exists_rep p
    have v:=rep_sfst (a.reidx q) (h.reidx q) hp
    have w:=rep_ieval (a.reidx q) (rep_std _ (Type v)) (h.reidx q) v
    exact (rep_ibox w (rep_ssnd (a.reidx q) (h.reidx q) hp)).unique
      (rep_ieval (b.reidx q) (rep_std _ GermKit.D.{v}) (d.reidx q) hp)
lemma boxed_slot (h:IsInternal D):Boxed h.slot:=by
  have e:(fun p=>ibox (h.slot p)) =
      (fun p:ISigma (opack D)=>ibox (ISigma.snd p)):=funext fun _=>ibox_itransport ..
  unfold Boxed
  rw [e]
  exact (sigma_fields (opack D)).2
lemma index_internal (h:IsInternal D):IsInternal (index (D:=D)) :=
  (sigma_fields (opack D)).1
private lemma sigma_pair {J:Obj} (A:Arr I (fixed (Type v))) (f:Arr J I)
    (k:∀ j,A (f j)) (h:Boxed k) :
    IsInternal (fun j=>ISigma.mk (A:=A) (f j) (k j)):=by
  obtain ⟨g,e⟩:=h
  have l:∀ j, ∃ y:icomp A f j,ibox y=g j:=fun j =>
    ⟨itransport _ _ (icomp_apply A f j).symm (k j),(ibox_itransport ..).trans (congrFun e j)⟩
  obtain ⟨d,hd⟩:=unbox_dep (B:=icomp A f) g l
  obtain ⟨j,X,Y,a,b⟩:=pair_rep_hy I J
  obtain ⟨r,F,hf⟩:=(rep_arr b a).exists_rep f
  obtain ⟨u,T,ht⟩:=(rep_arr (a.reidx r) (rep_std _ (Type v))).exists_rep A
  have a:=(a.reidx r).reidx u
  have b:=(b.reidx r).reidx u
  have hf:=hf.reidx u
  have c:=rep_icomp b a (rep_std _ (Type v)) ht hf
  obtain ⟨w,Z,hz⟩:=(rep_darr b c).exists_rep d
  have a:=a.reidx w
  have b:=b.reidx w
  have hf:=hf.reidx w
  have ht:=ht.reidx w
  obtain ⟨p,hp⟩:=(rep_arr b (rep_sigma a ht)).exists_represented
    (fun n y=>⟨F (u (w n)) y,Z n y⟩)
  refine ⟨p,funext fun i => ?_⟩
  have ek:k i=itransport _ _ (icomp_apply A f i) (d i) :=
    ibox_inj ((congrFun e i).trans ((ibox_itransport ..).trans (hd i)).symm)
  obtain ⟨q,L,hi⟩:=b.exists_rep i
  have t:=rep_ieval (b.reidx q) (a.reidx q) (hf.reidx q) hi
  have o:=rep_deval (b.reidx q) ((c.reidx w).reidx q) (hz.reidx q) hi
  have z:=rep_itransport (rep_ieval (b.reidx q) (rep_std _ (Type v)) ((c.reidx w).reidx q) hi)
    (rep_ieval (a.reidx q) (rep_std _ (Type v)) (ht.reidx q) t) (icomp_apply A f i) (fun _=>rfl) o
  change ISigma.mk (A:=A) (f i) (k i)=p i
  rw [ek]
  exact (rep_smk (a.reidx q) (ht.reidx q) t z).unique
    (rep_ieval (b.reidx q) ((rep_sigma a ht).reidx q) (hp.reidx q) hi)
lemma pair_internal (h:IsInternal D) {J:Obj} {f:J→I} (hf:IsInternal f)
    {k:∀ j,D (f j)} (hk:Boxed k) :
    IsInternal (fun j=>h.pair (f j) (k j)):=by
  obtain ⟨f,rfl⟩:=hf
  apply sigma_pair (opack D) f (fun i=>itransport _ _ (h.opack_apply _).symm (k i))
  unfold Boxed
  simp_rw [ibox_itransport]
  exact hk
variable (h:IsInternal D) {E:∀ i,D i→Sort w}
def curry (f:∀ p:Extend D,E (index p) (h.slot p)) (i:I) (k:D i):E i k :=
  cast (h.apply_pair E i k) (f (h.pair i k))
@[simp] theorem curry_slot (f:∀ p:Extend D,E (index p) (h.slot p)) (p:Extend D) :
    h.curry f (index p) (h.slot p)=f p:=by
  apply eq_of_heq
  unfold curry
  apply (cast_heq _ _).trans
  rw [pair_slot]
lemma forall_slot (R:∀ i,D i→Prop) :
    (∀ i k,R i k)↔(∀ p:Extend D,R (index p) (h.slot p)) :=
  ⟨fun g _=>g _ _,fun g i k=>(h.apply_pair R i k).mp (g _)⟩
lemma internal_slot_pull {J N:Obj} {F:∀ i,D i→N}
    (hF:IsInternal (fun p:Extend D=>F (index p) (h.slot p)))
    {u:J→I} (hu:IsInternal u) {k:∀ j,D (u j)} (hk:Boxed k) :
    IsInternal (fun j=>F (u j) (k j)):=by
  simpa only [Function.comp_def,h.apply_pair F] using
    IsInternal.comp hF (h.pair_internal hu hk)
lemma boxed_slot_pull {J:Obj} {F:∀ i,D i→Obj.{w}} {y:∀ i k,F i k}
    (hF:Boxed (fun p:Extend D=>y (index p) (h.slot p)))
    {u:J→I} (hu:IsInternal u) {k:∀ j,D (u j)} (hk:Boxed k) :
    Boxed (fun j=>y (u j) (k j)) :=
  h.internal_slot_pull (F:=fun i k=>ibox (y i k)) hF hu hk
include h in
lemma testable_extend [Testable I] [hD:∀ i,Testable (D i)]:Testable (Extend D):=by
  have:∀ i,Testable (ieval (opack D) i):=fun i=>by rw [h.opack_apply];exact hD i
  exact testable_sigma _ _
end IsInternal
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer
def OnKernel {I:Obj} (R:I→I→Prop) :=
  ∃ P:Probe, ∃ r:(Arr I P), ∀ i j,r i=r j→R i j
structure Petit {I:Obj} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    (x:∀ i,α i):Prop where
  legal:Legal x
  small:OnKernel (fun i j=>HEq (x i) (x j))
variable {I:Obj} {R W:I→I→Prop}
lemma OnKernel.mp (h:OnKernel R) (f:∀ i j,R i j→W i j):OnKernel W :=
  let ⟨_,_,h⟩:=h
  ⟨_,_,fun _ _ e=>f _ _ (h _ _ e)⟩
lemma OnKernel.pull (h:OnKernel R) {J:Obj} {f:J→I} (hf:IsInternal f) :
    OnKernel (fun i j=>R (f i) (f j)):=by
  obtain ⟨f,rfl⟩:=hf
  obtain ⟨_,r,h⟩:=h
  exact ⟨_,icomp r f,fun _ _ e=>h _ _ (by simpa using e)⟩
lemma OnKernel.test {J:Obj} [Testable J] {f:I→J} (hf:IsInternal f) :
    OnKernel (fun i j=>f i=f j):=by
  obtain ⟨f,rfl⟩:=hf
  obtain ⟨P,r,s,e⟩:=Testable.exists_retract (A:=J)
  exact ⟨P,icomp s f,fun _ _ h=>by simpa only [icomp_apply,e] using congrArg r h⟩
lemma OnKernel.all (h:∀ i j,R i j):OnKernel R :=
  ⟨.solo,iconst I (std .unit),fun _ _ _=>h _ _⟩
lemma pair_internal {A:Obj.{v}} {B:Obj.{w}} (r:Arr I A) (s:Arr I B) :
    IsInternal (fun i=>ipair (r i) (s i)):=by
  obtain ⟨k,X,Y,a,b⟩:=pair_rep_hy A B
  obtain ⟨v,Z,d⟩:=(rep_std k (Type _)).exists_rep I
  obtain ⟨p,F,f⟩:=(rep_arr d (a.reidx v)).exists_rep r
  obtain ⟨q,G,g⟩:=(rep_arr (d.reidx p) ((b.reidx v).reidx p)).exists_rep s
  have a:=((a.reidx v).reidx p).reidx q
  have b:=((b.reidx v).reidx p).reidx q
  have d:=(d.reidx p).reidx q
  obtain ⟨t,h⟩:=(rep_arr d (rep_prod a b)).exists_represented (fun n x=>(F (q n) x,G n x))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,W,w⟩:=d.exists_rep i
  have h1:=rep_ieval (d.reidx z) (a.reidx z) ((f.reidx q).reidx z) w
  have h2:=rep_ieval (d.reidx z) (b.reidx z) (g.reidx z) w
  exact (rep_ipair (a.reidx z) (b.reidx z) h1 h2).unique
    (rep_ieval (d.reidx z) ((rep_prod a b).reidx z) (h.reidx z) w)
lemma OnKernel.and (h:OnKernel R) (g:OnKernel W) :
    OnKernel (fun i j=>R i j∧W i j):=by
  obtain ⟨_,r,h⟩:=h
  obtain ⟨_,s,g⟩:=g
  apply (test (f:=fun i=>ipair (r i) (s i)) (pair_internal r s)).mp
  intro i j e
  exact ⟨h i j (by simpa using congrArg ifst e),g i j (by simpa using congrArg isnd e)⟩
lemma OnKernel.factor (h:OnKernel R) :
    ∃ P:Probe, ∃ u:(Arr P I), ∃ r:(Arr I P), ∀ i,R (u (r i)) i:=by
  obtain ⟨P,r,h⟩:=h
  obtain ⟨j,A,B,a,b⟩:=pair_rep_hy I P.obj
  obtain ⟨z,F,hf⟩:=(rep_arr a b).exists_rep r
  have a:=a.reidx z
  have b:=b.reidx z
  obtain ⟨t,ht⟩:=(rep_arr b (rep_std _ Prop)).exists_represented
    (fun n y=>∃ x,F n x=y)
  have l:=rep_isubtype b ht
  obtain ⟨u,g⟩:=(rep_arr l a).exists_represented (fun _ y=>y.property.choose)
  obtain ⟨v,k⟩:=(rep_arr a l).exists_represented (fun n x=>⟨F n x,x,rfl⟩)
  refine ⟨⟨ISub t,inferInstance⟩,u,v,fun i=>h _ _ ?_⟩
  obtain ⟨q,X,hx⟩:=a.exists_rep i
  have a:=a.reidx q
  have b:=b.reidx q
  have l:=l.reidx q
  have m:=rep_ieval a l (k.reidx q) hx
  have d:=rep_ieval l a (g.reidx q) m
  exact ((rep_ieval a b (hf.reidx q) d).eq_iff (rep_ieval a b (hf.reidx q) hx)).mpr
    (Eventually.of_forall fun n =>
      (show ∃ y,F (q n) y=F (q n) (X n) from ⟨X n,rfl⟩).choose_spec)
variable {α:I→Type u} {S:Space} [∀ i,Law (α i) S] {x:∀ i,α i}
lemma Legal.petit [Testable I] (h:Legal x):Petit x :=
  ⟨h,(OnKernel.test (f:=fun i:I=>i) ⟨iid I,funext fun _=>(iid_apply _).symm⟩).mp (by rintro i _ rfl;rfl)⟩
lemma Petit.pull (h:Petit x) {J:Obj} (f:J→I) (hf:IsInternal f:=by assumption) :
    Petit (fun j=>x (f j)) :=
  ⟨legal_fun fun _ _ w=>h.legal.map (hf.legal.map w),h.small.pull hf⟩
lemma Petit.factor {α:Type u} {S:Space} [Law α S] {x:I→α} (h:Petit x) :
    ∃ P:Probe, ∃ r:(Arr I P), ∃ y:P→α,Legal y∧x=fun i=>y (r i) :=
  let ⟨_,u,r,e⟩:=h.small.factor
  ⟨_,r,_,(h.pull u (isInternal_arr u)).legal,funext fun _=>(eq_of_heq (e _)).symm⟩
lemma Petit.internal {J:Obj} {x:I→J} (h:Petit x):IsInternal x:=by
  obtain ⟨_,r,_,l,rfl⟩:=h.factor
  exact l.internal.comp (isInternal_arr r)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Lift
def otherSide {I:Obj} (p:IPred I):IPred I:=arrLift (fun a _=>¬a) p p
lemma mem_other {I:Obj} {p:IPred I} {i:I}:i∈otherSide p↔i∉p:=by
  change Truth (ieval (otherSide p) i) ↔ ¬Truth (p i)
  rw [otherSide,arrLift_apply]
  obtain ⟨j,A,h⟩:=exists_rep_hy (p i)
  exact (rep_truth (rep_map₂ (fun a _=>¬a) h h)).trans
    (tr_not _ _ (rep_truth h)).symm
lemma predicate_lift {I J:Obj} {p:IPred I} (f:Arr J I)
    (h:∀ j,f j∈p):IsInternal (fun j=>isub _ (h j)):=by
  obtain ⟨k,A,B,a,b⟩:=pair_rep_hy I J
  obtain ⟨r,F,hf⟩:=(rep_arr b a).exists_rep f
  obtain ⟨q,P,hp⟩:=(rep_arr (a.reidx r) (rep_std _ Prop)).exists_rep p
  have a:=(a.reidx r).reidx q
  have b:=(b.reidx r).reidx q
  have hf:=hf.reidx q
  have u:=(tr_all J _ (fun j=>f j∈p) (fun i j=>P i (F (q i) j)) b
    (fun _ z _ hx=>rep_truth (rep_ieval (a.reidx z) (rep_std _ Prop) (hp.reidx z)
      (rep_ieval (b.reidx z) (a.reidx z) (hf.reidx z) hx)))).mp h
  obtain ⟨w,_,e⟩:=reindex_of_eventually u
  have a:=a.reidx w
  have b:=b.reidx w
  have hf:=hf.reidx w
  have hp:=hp.reidx w
  have d:=rep_isubtype a hp
  obtain ⟨g,hg⟩:=(rep_arr b d).exists_represented
    (fun i j=>⟨F (q (w i)) j,e i j⟩)
  refine ⟨g,funext fun j => ?_⟩
  obtain ⟨z,X,hx⟩:=b.exists_rep j
  have m:=rep_ieval (b.reidx z) (a.reidx z) (hf.reidx z) hx
  apply ival_inj
  rw [ival_isub]
  exact m.unique (rep_ival (a.reidx z) (hp.reidx z)
    (rep_ieval (b.reidx z) (d.reidx z) (hg.reidx z) hx))
private lemma sub_internal {I J:Obj} {p:IPred I} {f:J→I}
    (hf:IsInternal f) (h:∀ j,f j∈p):IsInternal (fun j=>isub _ (h j)):=by
  obtain ⟨f,rfl⟩:=hf
  exact predicate_lift f h
lemma Legal.split {I:Obj} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    (p:IPred I) {x:∀ i,α i}
    (l:Legal (fun j:ISub p=>x (ival j)))
    (r:Legal (fun j:ISub (otherSide p)=>x (ival j))):Legal x:=by
  refine legal_fun fun P f hf => ?_
  obtain ⟨f,rfl⟩:=hf.internal
  have aux {p:IPred I} (l:Legal (fun j:ISub p=>x (ival j))) (g:(Arr P P))
      (h:∀ j,f (g j)∈p):Plot (fun j=>x (f (g j))):=by
    have k:=l.map (x:=fun j=>isub _ (h j)) ((plot_internal _).mpr (sub_internal ((isInternal_arr f).comp (isInternal_arr g)) h))
    exact (congrArg (fun t:P→I=>Plot (fun j=>x (t j)))
      (show (fun j=>ival (isub _ (h j)))=fun j=>f (g j) from
       funext fun _=>ival_isub ..)).mp k
  apply plot_locality (icomp p f)
  · intro g h;exact aux l g (fun i=>by
      have u:=h i
      change Truth (ieval (icomp p f) (g i)) at u
      rwa [icomp_apply] at u)
  · intro g h;exact aux r g (fun i=>by
      apply mem_other.mpr
      have u:=h i
      change ¬Truth (ieval (icomp p f) (g i)) at u
      rwa [icomp_apply] at u)
structure RSpace where
  carrier:Type u
  live:∀ {I:Obj.{3}},(I→carrier)→Prop
  pull {I J:Obj.{3}} {x:I→carrier} (f:J→I) :
    live x→IsInternal f→live (fun j=>x (f j))
  split {I:Obj.{3}} (p:IPred I) {x:I→carrier} :
    live (fun j:ISub p=>x (ival j)) →
    live (fun j:ISub (otherSide p)=>x (ival j))→live x
class RLaw (α:Type u) (U:outParam RSpace.{v}) where
  mark:α→U.carrier
structure Richly {I:Obj.{3}} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    {U:RSpace} [∀ i,RLaw (α i) U] (x:∀ i,α i):Prop where
  legal:Legal x
  live:U.live (fun i=>RLaw.mark (x i))
section
variable {I J:Obj.{3}} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    {U:RSpace} [∀ i,RLaw (α i) U] {x:∀ i,α i}
lemma Richly.pull (h:Richly x) (f:J→I) (hf:IsInternal f:=by assumption) :
    Richly (fun j=>x (f j)):=by
  exact ⟨legal_fun fun _ _ v=>h.legal.map (hf.legal.map v),U.pull f h.live hf⟩
lemma Richly.split (p:IPred I)
    (l:Richly (fun j:ISub p=>x (ival j)))
    (r:Richly (fun j:ISub (otherSide p)=>x (ival j))):Richly x :=
  ⟨.split p l.legal r.legal,U.split p l.live r.live⟩
end
def RLaw.pull {α:Type u} {β:Type v} {U:RSpace}
    [RLaw β U] (f:α→β):RLaw α U :=
  ⟨fun x=>RLaw.mark (f x)⟩
instance {α:Type u} {U:RSpace} [RLaw α U] (p:α→Prop) :
    RLaw (Subtype p) U:=RLaw.pull Subtype.val
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
private lemma part_kernel {I:Obj} {R:I→I→Prop} (p:IPred I)
    (l:OnKernel (fun i j:ISub p=>R (ival i) (ival j))) :
    OnKernel (fun i j=>i∈p→j∈p→R i j):=by
  by_cases ne:∃ i,i∈p
  · obtain ⟨k,hk⟩:=ne
    obtain ⟨a,e,g⟩:=switch_exists p (iid I) (iconst I k)
    have m (i:I) (h:i∈p):a i=i:=(e i h).trans (iid_apply _)
    have t (i:I):a i∈p:=by
      by_cases h:i∈p
      · rwa [m i h]
      rw [g i h,iconst_apply];exact hk
    apply (l.pull (predicate_lift a t)).mp
    intro i j r hi hj
    simpa only [ival_isub,m i hi,m j hj] using r
  · exact OnKernel.all fun i _ hi _=>(ne ⟨i,hi⟩).elim
lemma OnKernel.split {I:Obj} {R:I→I→Prop} (p:IPred I)
    (l:OnKernel (fun i j:ISub p=>R (ival i) (ival j)))
    (r:OnKernel (fun i j:ISub (otherSide p)=>R (ival i) (ival j))) :
    OnKernel R:=by
  have a:=OnKernel.test (isInternal_arr p)
  apply (a.and ((part_kernel p l).and (part_kernel (otherSide p) r))).mp
  intro i j k
  have e:i∈p↔j∈p:=iff_of_eq (congrArg Truth k.1)
  by_cases h:i∈p
  · exact k.2.1 h (e.mp h)
  · exact k.2.2 (mem_other.mpr h) (mem_other.mpr (mt e.mpr h))
lemma Petit.split {I:Obj} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    (p:IPred I) {x:∀ i,α i}
    (l:Petit (fun j:ISub p=>x (ival j)))
    (r:Petit (fun j:ISub (otherSide p)=>x (ival j))):Petit x :=
  ⟨.split p l.legal r.legal,.split p l.small r.small⟩
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {G:Scale} {I J:Obj}
def Penalty (f:I→G.R):=Reward (fun i => - f i)
def TwoWay (f:I→G.R):=Reward f∧Penalty f
section
variable (α:I→Type u) {S:Space} [∀ i,Law (α i) S] {U:RSpace} [∀ i,RLaw (α i) U]
structure TokenRack where
  T:Obj.{3}
  ne:Nonempty T
  get:∀ i,T→α i
  rich {J:Obj.{3}} (f:J→I) (t:J→T) :
    IsInternal f→IsInternal t→Richly (fun j=>get (f j) (t j))
  surj (i):Function.Surjective (get i)
def Stocked:=Nonempty (TokenRack α)
structure TokenMint extends TokenRack α where
  lift {J:Obj.{3}} (f:J→I) (x:∀ j,α (f j)) :
    IsInternal f→Richly x → ∃ t:J→T,IsInternal t∧x=fun j=>get (f j) (t j)
def Minted:=Nonempty (TokenMint α)
variable {α}
lemma Minted.stocked (h:Minted α):Stocked α:=h.map TokenMint.toTokenRack
def TokenRack.pull (h:TokenRack α) (f:J→I) (hf:IsInternal f:=by assumption) :
    TokenRack (fun j=>α (f j)) where
  T:=h.T
  ne:=h.ne
  get j:=h.get (f j)
  rich _ t hg ht:=h.rich _ t (IsInternal.comp hf hg) ht
  surj _:=h.surj _
lemma Stocked.pull (h:Stocked α) (f:J→I) (hf:IsInternal f:=by assumption) :
    Stocked (fun j=>α (f j)):=Nonempty.map (fun q=>q.pull f hf) h
def TokenMint.pull (h:TokenMint α) (f:J→I) (hf:IsInternal f:=by assumption) :
    TokenMint (fun j=>α (f j)) where
  toTokenRack:=h.toTokenRack.pull f hf
  lift _ x hg:=h.lift _ x (IsInternal.comp hf hg)
lemma Minted.pull (h:Minted α) (f:J→I) (hf:IsInternal f:=by assumption) :
    Minted (fun j=>α (f j)):=Nonempty.map (fun q=>q.pull f hf) h
lemma Minted.of_probe [Testable I] (h:∀ (P:Probe) (r:(Arr P I)),
    Minted (fun i=>α (r i))):Minted α:=by
  obtain ⟨P,r,s,e⟩:=Testable.exists_retract (A:=I)
  exact Eq.mp (congrArg (fun g:I→I=>Minted (fun i=>α (g i))) (funext e))
    ((h P r).pull s (isInternal_arr s))
end
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
variable {G:Scale} {I J:Obj}
open Filter ShelfModel Transfer
lemma first_internal {A B:Obj}:IsInternal (fun x:ProdObj A B=>ifst x):=by
  obtain ⟨j,X,Y,h,k⟩:=pair_rep_hy A B
  have d:=rep_prod h k
  obtain ⟨g,e⟩:=(rep_arr d h).exists_represented (fun _ z=>z.1)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨r,F,t⟩:=d.exists_rep x
  exact (rep_ifst (h.reidx r) (k.reidx r) t).unique
    (rep_ieval (d.reidx r) (h.reidx r) (e.reidx r) t)
lemma second_internal {A B:Obj}:IsInternal (fun x:ProdObj A B=>isnd x):=by
  obtain ⟨j,X,Y,h,k⟩:=pair_rep_hy A B
  have d:=rep_prod h k
  obtain ⟨g,e⟩:=(rep_arr d k).exists_represented (fun _ z=>z.2)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨r,F,t⟩:=d.exists_rep x
  exact (rep_isnd (h.reidx r) (k.reidx r) t).unique
    (rep_ieval (d.reidx r) (k.reidx r) (e.reidx r) t)
lemma internal_equality {A B:Obj} {f g:A→B} (hf:IsInternal f) (hg:IsInternal g) :
    IsPredicate (fun a=>f a=g a):=by
  obtain ⟨f,rfl⟩:=hf
  obtain ⟨g,rfl⟩:=hg
  obtain ⟨j,X,Y,h,k⟩:=pair_rep_hy A B
  obtain ⟨u,F,s⟩:=(rep_arr h k).exists_rep f
  obtain ⟨v,H,t⟩:=((rep_arr h k).reidx u).exists_rep g
  have a:=(h.reidx u).reidx v
  have b:=(k.reidx u).reidx v
  obtain ⟨q,d⟩:=(rep_arr a (rep_std _ Prop)).exists_represented (fun i x=>F (v i) x=H i x)
  refine ⟨q,fun x => ?_⟩
  obtain ⟨r,Z,e⟩:=a.exists_rep x
  have a:=a.reidx r
  have b:=b.reidx r
  exact ((rep_ieval a b ((s.reidx v).reidx r) e).eq_iff
    (rep_ieval a b (t.reidx r) e)).trans
      (rep_truth (rep_ieval a (rep_std _ Prop) (d.reidx r) e)).symm
private lemma fst_predicate (I J:Obj) :
    IsPredicate (fun z:ProdObj I (ProdObj I J)=>ifst (isnd z)=ifst z) :=
  internal_equality (first_internal.comp second_internal) first_internal
lemma Reward.which_max [Testable I] {f:I→J→G.R} (ne:Nonempty J)
    (hf:Reward (fun p:(ProdObj I J)=>f (ifst p) (isnd p))) :
    ∃ t:(Arr I J), ∀ i y,f i y≤f i (t i):=by
  obtain ⟨s,h⟩:=hf.maximize (fun i p=>ifst p=i) (fun i=>⟨ipair i ne.some,by simp⟩) (fst_predicate I J)
  obtain ⟨t,e⟩:IsInternal (fun i=>isnd (s i)):=second_internal.comp (isInternal_arr s)
  refine ⟨t,fun i y => ?_⟩
  simpa only [ifst_ipair,isnd_ipair,(h i).1,congrFun e] using
    (h i).2 (ipair i y) (by simp)
lemma Reward.is_max {f:I→J→G.R} {g:I→G.R}
    (le:∀ i j,f i j≤g i) (eq:∀ i, ∃ j,f i j=g i)
    (hf:Reward (fun p:(ProdObj I J)=>f (ifst p) (isnd p))):Reward g :=
  hf.of_max (fun i p=>ifst p=i)
    (by rintro _ _ rfl;apply le)
    (fun i=>let ⟨j,e⟩:=eq i;⟨ipair i j,by simp,by simpa using e⟩) (fst_predicate I J)
section
variable {α:I→Type u} {S:Space} [∀ i,Law (α i) S] {U:RSpace} [∀ i,RLaw (α i) U]
def RewardOn (f:∀ i,α i→G.R) :=
  ∀ (J:Obj.{3}) (u:J→I),IsInternal u → ∀ x:(j:J)→α (u j),Richly x →
    Reward (fun j=>f (u j) (x j))
def PenaltyOn (f:∀ i,α i→G.R) :=
  ∀ (J:Obj.{3}) (u:J→I),IsInternal u → ∀ x:(j:J)→α (u j),Richly x →
    Penalty (fun j=>f (u j) (x j))
lemma Stocked.max [Testable I] (s:Stocked α) (f:∀ i,α i→G.R) (hf:RewardOn f) :
    ∃ x:(i:I)→α i,Legal x ∧ ∀ i y,f i y≤f i (x i):=by
  obtain ⟨z⟩:=s
  obtain ⟨P,r,u,e⟩:=Testable.exists_retract (A:=I)
  let g (p:P) (t:z.T):=f (r p) (z.get _ t)
  have a:IsInternal (fun p:ProdObj P z.T=>r (ifst p)) :=
    (isInternal_arr r).comp first_internal
  obtain ⟨t,h⟩:=Reward.which_max (f:=g) z.ne
    (hf _ _ a _ (z.rich _ _ a second_internal))
  have lz:Legal z.get:=by
    refine legal_fun fun W a ha=>plot_fun fun K b d hd => ?_
    exact plot_iff_legal.mpr (z.rich _ _ (ha.reindex b).internal hd.internal).legal
  refine ⟨fun i=>z.get i (t (u i)),?_,fun i y => ?_⟩
  · exact legal_fun fun _ _ w =>
      (lz.map w).app ((legal_ieval_const t).map ((legal_ieval_const u).map w))
  obtain ⟨v,rfl⟩:=z.surj i y
  have w:=h (u i) v
  unfold g at w
  rwa [e] at w
lemma Stocked.min [Testable I] (s:Stocked α) (f:∀ i,α i→G.R) (hf:PenaltyOn f) :
    ∃ x:(i:I)→α i,Legal x ∧ ∀ i y,f i (x i)≤f i y:=by
  simpa only [neg_le_neg_iff] using s.max (fun i y => -f i y) hf
end
section
variable {I:Obj.{3}}
variable {α:I→Type u} {S:Space} [∀ i,Law (α i) S] {U:RSpace} [∀ i,RLaw (α i) U]
lemma Stocked.reward (s:Stocked α) (f:∀ i,α i→G.R) {g:I→G.R}
    (le:∀ i x,f i x≤g i)
    (eq:∀ i, ∃ x,f i x=g i) (hf:RewardOn f):Reward g:=by
  obtain ⟨z⟩:=s
  refine Reward.is_max (f:=fun i t=>f i (z.get i t)) (fun _ _=>le _ _) (fun i => ?_)
    (hf _ _ first_internal _ (z.rich _ _ first_internal second_internal))
  exact (z.surj i).exists.mp (eq i)
lemma Stocked.penalty (s:Stocked α) (f:∀ i,α i→G.R) {g:I→G.R}
    (le:∀ i x,g i≤f i x)
    (eq:∀ i, ∃ x,f i x=g i) (hf:PenaltyOn f):Penalty g :=
  s.reward (fun i x => -f i x) (fun i x=>neg_le_neg (le i x))
    (by simpa only [neg_inj]) hf
end
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Filter ShelfModel Transfer Transfer.Prog Lift
variable {g:Scale} {f:g.R → g.R}
lemma interval_legal {a b:g.R} (h:a≤b) :
    ∃ p:(fixed Real) → g.R,Legal p∧(∀ x,a≤p x∧p x≤b) ∧
      ∀ y:g.R,a≤y→y≤b→p y.val=y:=by
  let r (x:(fixed Real)):=max a.val (min x b.val)
  have hm x:g.Mod (r x):=by
    rcases le_total (min x b.val) a.val with e|e
    · unfold r;rw [max_eq_left e];exact a.mod
    unfold r;rw [max_eq_right e]
    rcases le_total 0 (min x b.val) with t|t
    · exact Scale.Mod.of_between b.mod t (min_le_right ..)
    exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonpos t,abs_of_nonpos (e.trans t)]
      exact neg_le_neg e)) a.mod
  have l:Legal r:=legal_fun fun P _ hx =>
    Lift.plot_map₂ Max.max (legal_auto a.val P) (Lift.plot_map₂ Min.min hx (legal_auto b.val P))
  refine ⟨(fun x=>g.res (r x)),Scale.legal_res_of_mod l hm, ?_, ?_⟩
  · intro x
    have l:=(Scale.res_le_iff a.mod (hm x)).mpr (AlmostLE.of_le (le_max_left ..))
    have t:=(Scale.res_le_iff (hm x) b.mod).mpr
      (AlmostLE.of_le (max_le (show a.val≤b.val from h) (min_le_right ..)))
    rw [Scale.res_val] at l t
    exact ⟨l,t⟩
  · intro y ya yb
    change g.res (max a.val (min y.val b.val))=y
    rw [min_eq_left (show y.val≤b.val from yb),max_eq_right (show a.val≤y.val from ya),Scale.res_val]
abbrev MeshIndex:=HFin horizonN
instance:Nonempty MeshIndex:=by
  obtain ⟨j,N,h⟩:=exists_rep_hy horizonN
  exact (tr_nonempty _ _ (rep_hfin h)).mpr
    (((plt (pz _) h).mp (horizonN_gt 0)).mono fun _ e=>⟨⟨0,e⟩⟩)
def meshWeight (i:MeshIndex):Hy ℝ:=hval i/horizonH
private lemma mesh_rep {j:Stage} {N:Sample→ℕ} {i:MeshIndex}
    {F:∀ k,Fin (N k)} (h:Rep j horizonN N) (e:Rep j i F) :
    Rep j (meshWeight i) (fun k=>((F k).val:ℝ)/(N k:ℝ)) :=
  pd (phnat (α:=ℝ) (rep_hval h e)) (phnat (α:=ℝ) h)
lemma meshWeight_bounds (i:MeshIndex):0 ≤ meshWeight i∧meshWeight i≤1:=by
  obtain ⟨j,N,h⟩:=exists_rep_hy horizonN
  obtain ⟨r,F,e⟩:=(rep_hfin h).exists_rep i
  have d:=mesh_rep (h.reidx r) e
  constructor
  · exact (ple (pz _) d).mpr (Eventually.of_forall fun _=>by positivity)
  · exact (ple d (po _)).mpr (Eventually.of_forall fun k =>
      div_le_one_of_le₀ (Nat.cast_le.mpr (F k).isLt.le) (Nat.cast_nonneg _))
private lemma approx_fin {x:ℝ} {n:ℕ} (hx:0≤x) (hx':x≤1) (h:0<n) :
    ∃ i:Fin n, |(i.val:ℝ)/n - x| ≤ (n:ℝ)⁻¹:=by
  rcases hx'.eq_or_lt with e|e
  · subst x
    cases n with
    | zero=>exact (lt_irrefl _ h).elim
    | succ k =>
      refine ⟨⟨k,Nat.lt_succ_self k⟩,?_⟩
      simp only [Nat.cast_succ]
      rw [div_sub_one (by positivity:(k:ℝ)+1≠0)]
      simp [abs_div,abs_of_pos (show 0<(k:ℝ)+1 by positivity)]
  · have hn:0<(n:ℝ):=Nat.cast_pos.mpr h
    have z:=Nat.floor_le (mul_nonneg hx hn.le)
    have t:=Nat.lt_floor_add_one (x*n)
    have k:x*n<(n:ℝ):=by nlinarith
    refine ⟨⟨_,Nat.cast_lt.mp (z.trans_lt k)⟩,?_⟩
    dsimp
    rw [div_sub' hn.ne',abs_div,abs_of_pos hn,inv_eq_one_div]
    gcongr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma approx_meshWeight {x:Hy ℝ} (hx:0≤x) (hx':x≤1) :
    ∃ i:MeshIndex, |meshWeight i - x| ≤ horizonH⁻¹:=by
  obtain ⟨j,N,X,h,e⟩:=pair_rep_hy horizonN x
  refine (tr_ex MeshIndex _ (fun i => |meshWeight i - x| ≤ horizonH⁻¹)
    (fun k i => |((i:Fin (N k)).val:ℝ)/N k - X k| ≤ (N k:ℝ)⁻¹)
    (rep_hfin h) ?_).mpr ?_
  · intro i r F a
    have d:=ps (mesh_rep (h.reidx r) a) (e.reidx r)
    simpa only [horizonH,abs_eq_max_neg] using
      ple (pmax d (pn d)) (pii (phnat (α:=ℝ) (h.reidx r)))
  · filter_upwards [(ple (pz _) e).mp hx,(ple e (po _)).mp hx',
      (plt (pz _) h).mp (horizonN_gt 0)] with k a b c
    exact approx_fin a b c
open Scale
private lemma mesh_mod (i:MeshIndex):g.Mod (meshWeight i) :=
  Mod.of_between g.mod_one (meshWeight_bounds i).1 (meshWeight_bounds i).2
def Scale.probeDial (g:Scale) (i:MeshIndex):g.R:=g.res' (meshWeight i) (mesh_mod i)
lemma Scale.legal_probeDial:Legal g.probeDial:=by
  apply legal_res_of_mod (G:=g) (f:=meshWeight) _ mesh_mod
  refine legal_fun fun W x h => ?_
  have e:Plot (fun i=>hval (x i)) :=
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto horizonN W)) h)
  exact Lift.plot_map₂ (fun a b:ℝ=>a/b)
    (Lift.plot_map (fun n:ℕ=>(n:ℝ)) e) (legal_auto horizonH W)
lemma Scale.probeDial_bounds (i:MeshIndex):0≤g.probeDial i∧g.probeDial i≤1:=by
  have a:=(res_le_iff g.mod_zero (mesh_mod i)).mpr (AlmostLE.of_le (meshWeight_bounds i).1)
  have b:=(res_le_iff (mesh_mod i) g.mod_one).mpr (AlmostLE.of_le (meshWeight_bounds i).2)
  rw [res_zero] at a
  rw [res_one] at b
  exact ⟨a,b⟩
lemma Scale.probeDial_surject {x:g.R} (hp:0≤x) (hq:x≤1):∃ i,g.probeDial i=x:=by
  obtain ⟨i,h⟩:=approx_meshWeight (x:=x.val) hp hq
  refine ⟨i,res_eq ?_⟩
  have t:g.Tiny horizonH⁻¹:=by
    intro e
    have d:=e.mul (Grow.refl horizonH)
    rw [one_mul,inv_mul_cancel₀ horizon_inf.1.ne'] at d
    exact g.below d
  exact Grow.trans_much (Grow.of_abs_le (h.trans (le_abs_self _))) t
def Scale.probeMesh (a b:g.R) (i:MeshIndex):g.R:=a+g.probeDial i*(b-a)
lemma Scale.legal_probeMesh:Legal (@Scale.probeMesh g) :=
  legal_fun fun _ _ ha=>plot_fun fun _ r _ hb=>plot_fun fun _ s _ hi =>
    (legal_add.map ((ha.reindex r).reindex s)).app
      ((legal_mul.map (legal_probeDial.map hi)).app
        ((legal_sub.map (hb.reindex s)).app ((ha.reindex r).reindex s)))
lemma Scale.probeMesh_bounds {a b:g.R} (h:a≤b) (i:MeshIndex) :
    a≤probeMesh a b i∧probeMesh a b i≤b:=by
  obtain ⟨l,u⟩:=g.probeDial_bounds i
  unfold probeMesh
  constructor <;> nlinarith
lemma Scale.probeMesh_surject {a x b:g.R} (l:a≤x) (u:x≤b) :
    ∃ i,probeMesh a b i=x:=by
  rcases (l.trans u).eq_or_lt with e|e
  · subst b
    exact ⟨Classical.ofNonempty,by simp [probeMesh];exact le_antisymm l u⟩
  obtain ⟨i,h⟩:=probeDial_surject (x:=(x-a)/(b-a))
    (div_nonneg (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))
  exact ⟨i,by rw [probeMesh,h,div_mul_cancel₀ _ (sub_pos.mpr e).ne'];ring⟩
lemma Legal.max_interval (hf:Legal f) {a b:g.R} (h:a≤b) :
    ∃ x,a≤x∧x≤b ∧ ∀ y,a≤y→y≤b→f y≤f x:=by
  obtain ⟨i,t⟩:=Legal.exists_max (f:=fun i=>f (probeMesh a b i)) (legal_fun fun _ _ k=>hf.map (((legal_probeMesh.map (legal_auto a _)).app (legal_auto b _)).app k))
  refine ⟨_,(probeMesh_bounds h i).1,(probeMesh_bounds h i).2,fun y u v => ?_⟩
  obtain ⟨j,rfl⟩:=probeMesh_surject u v
  exact t j
lemma Legal.cut (hf:Legal f) (h:∀ x:g.R,0≤x→Much 2 1 x→Much 2 (f x) 1)
    (e:∃ b,0≤b∧f b≤0) {r:g.R} (rp:0<r) (ra:Grow 2 1 r) :
    ∃ x,0≤x∧Grow 2 x 1∧f x≤r:=by
  obtain ⟨b,bp,fb⟩:=e
  by_cases bl:Grow 2 b 1
  · exact ⟨_,bp,bl,fb.trans rp.le⟩
  by_contra! k
  let d:=r/2/b
  have bn:b≠0:=by rintro e;rw [e] at bl;exact bl (Grow.zero _)
  have dp:0<d:=div_pos (half_pos rp) (lt_of_le_of_ne bp (Ne.symm bn))
  have fee:d*b=r/2:=div_mul_cancel₀ _ bn
  have t:Legal (fun x=>min r (f x)+d*x) :=
    legal_fun fun W _ hx =>
      (legal_add.map ((legal_min.map (legal_auto r W)).app (hf.map hx))).app
        ((legal_mul.map (legal_auto d W)).app hx)
  obtain ⟨x,xp,xb,m⟩:=t.max_interval bp
  have u:=k 0 le_rfl (Grow.zero _)
  have ux:=m 0 le_rfl bp
  simp only [min_eq_left u.le,mul_zero,add_zero] at ux
  have dx:=mul_le_mul_of_nonneg_left xb dp.le
  have xl:Grow 2 x 1:=by
    by_contra z
    have a:=(h x xp z).trans_grow ra
    have q:=Much.abs_lt (Grow.trans_much (Grow.add (Grow.refl _) (Grow.refl _)) a)
    rw [abs_of_pos rp] at q
    linarith only [ux,dx,fee,(le_abs_self _).trans_lt q,min_le_right r (f x)]
  have l:=xl.add (Grow.refl 1)
  have p:=add_nonneg xp zero_le_one
  have y:x+1≤b:=(le_abs_self _).trans ((Much.abs_lt (Grow.trans_much l bl)).le.trans_eq
    (abs_of_nonneg bp))
  have v:=k (x+1) p l
  have vx:=m (x+1) p y
  simp only [min_eq_left v.le,mul_add,mul_one] at vx
  linarith only [vx,dp,min_le_left r (f x)]
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
def Knotted {I:Obj.{u}} {α:I→Sort v} (x:∀ i,α i) :=
  OnKernel (fun i j=>x i ≍ x j)
variable {I:Obj} {α:I→Sort u} {x:∀ i,α i}
lemma Knotted.pull {J:Obj} (h:Knotted x)
    (f:J→I) (hf:IsInternal f) :
    Knotted (fun j=>x (f j)):=OnKernel.pull h hf
lemma Knotted.const {A:Sort u} (x:A) :
    Knotted (fun _:I=>x):=OnKernel.all fun _ _ => .refl _
lemma Knotted.domain [Testable I]:Knotted x :=
  (OnKernel.test (f:=fun i:I=>i) ⟨iid I,funext fun _=>(iid_apply _).symm⟩).mp (by rintro i _ rfl;rfl)
namespace RichMeta.Knot
lemma plug {R Q:I→I→Prop} (h:OnKernel fun i j=>R i j→Q i j)
    (a:OnKernel R):OnKernel Q :=
  (h.and a).mp fun _ _ hh=>hh.1 hh.2
lemma proof {p q:Prop} (a:p) (b:q):a ≍ b :=
  proof_irrel_heq ..
lemma cod (A B:Sort u) (C:A→Sort v) (D:B→Sort v)
    (h:A ≍ B) (H:∀ x y,x ≍ y→C x ≍ D y) :
    C ≍ D:=by
  obtain rfl:=eq_of_heq h
  exact heq_of_eq (funext fun _=>eq_of_heq (H _ _ (.refl _)))
lemma piEq (A B:Sort u) (C:A→Sort v) (D:B→Sort v)
    (h:A ≍ B) (H:∀ x y,x ≍ y→C x ≍ D y) :
    (∀ x,C x) ≍ (∀ y,D y):=by
  have e:=cod _ _ _ _ h H
  obtain rfl:=eq_of_heq h
  obtain rfl:=eq_of_heq e
  rfl
lemma applyEq (A B:Sort u) (C:A→Sort v) (D:B→Sort v)
    (f:∀ x,C x) (g:∀ y,D y) (a:A) (b:B)
    (fg:f ≍ g) (ab:a ≍ b) (H:∀ x y,x ≍ y→C x ≍ D y) :
    f a ≍ g b:=by
  cases ab
  obtain rfl:=eq_of_heq (cod _ _ _ _ (.refl _) H)
  obtain rfl:=eq_of_heq fg
  rfl
lemma lambdaEq (A B:Sort u) (C:A→Sort v) (D:B→Sort v)
    (f:∀ x,C x) (g:∀ y,D y)
    (h:A ≍ B) (fg:∀ x y,x ≍ y→f x ≍ g y) :
    f ≍ g:=by
  exact Function.hfunext (eq_of_heq h) fg
def Open (R:I→I→Prop):Prop:=OnKernel R
end RichMeta.Knot
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {I:Obj}
section
variable {α:I→Type u} {S:Space} [∀ i,Law (α i) S] {x:∀ i,α i}
lemma Petit.knotted (h:Petit x):Knotted x:=h.small
lemma Petit.of_knotted (s:Knotted x) (h:Legal x):Petit x :=
  ⟨h,s⟩
end
lemma Petit.boxed {D:I→Obj} {x:∀ i,D i} (h:Petit x) (hd:Knotted D) :
    Boxed x:=by
  have aux {A B:Obj} {a:A} {b:B} (e:A=B) (h:HEq a b) :
      HEq (ibox a) (ibox b):=by
    subst B;rw [eq_of_heq h]
  have k:Petit (fun i=>ibox (x i)) :=
    ⟨h.legal.boxed,(OnKernel.and hd h.small).mp fun i j z=>aux (eq_of_heq z.1) z.2⟩
  exact k.internal
private lemma small_test {P:Probe} (B:P→Obj) (hb:IsInternal B)
    [∀ p,Testable (B p)] (r:(Arr I P))
    (x:∀ i,B (r i)) (h:Boxed x):Knotted x:=by
  have:=hb.testable_extend
  apply (OnKernel.test (hb.pair_internal (isInternal_arr r) h)).mp
  intro i j e
  have he:(⟨r i,x i⟩:Σ p,B p)=⟨r j,x j⟩:=by
    rw [← hb.slot_pair (r i) (x i), ← hb.slot_pair (r j) (x j),e]
  exact (Sigma.mk.inj he).2
lemma Boxed.knotted {D:I→Obj} [∀ i,Testable (D i)]
    {x:∀ i,D i} (h:Boxed x) (hd:Knotted D):Knotted x:=by
  obtain ⟨_,u,r,e⟩:=OnKernel.factor hd
  have t:=h.family.comp (isInternal_arr u)
  have H:D=fun i=>D (u (r i)):=funext fun i=>(eq_of_heq (e i)).symm
  revert x
  rw [H]
  intro x hx
  exact small_test _ t r x hx
lemma Boxed.petit {D:I→Obj} [∀ i,Testable (D i)]
    {x:∀ i,D i} (h:Boxed x) (hd:Knotted D):Petit x :=
  ⟨h.legal,h.knotted hd⟩
lemma IsInternal.id:IsInternal (fun i:I=>i):=⟨iid I,funext fun _=>(iid_apply _).symm⟩
lemma IsPredicate.pull {J:Obj} {p:I→Prop} (h:IsPredicate p)
    {f:J→I} (hf:IsInternal f) :
    IsPredicate (fun j=>p (f j)) :=
  (predicate_iff _).mpr (((predicate_iff _).mp h).comp hf)
lemma IsPredicate.petit {p:I→Prop} (h:IsPredicate p):Petit p:=by
  refine ⟨h.legal,?_⟩
  obtain ⟨q,h⟩:=h
  apply OnKernel.split q
  · apply OnKernel.all
    intro i j
    rw [h,h,eq_true (ival_mem i),eq_true (ival_mem j)]
  · apply OnKernel.all
    intro i j
    rw [h,h,eq_false (mem_other.mp (ival_mem i)),eq_false (mem_other.mp (ival_mem j))]
lemma Petit.predicate {p:I→Prop} (h:Petit p):IsPredicate p:=by
  obtain ⟨_,r,q,l,rfl⟩:=h.factor
  exact l.predicate.pull (isInternal_arr r)
lemma Boxed.isInternal_ibox {D:I→Obj} {x:∀ i,D i}
    (h:Boxed x):IsInternal (fun i=>ibox (x i)):=h
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
namespace RichMeta
universe u v w
open GermKit
open Transfer.Prog
variable {I:Obj}
variable {α:Type u} {β:Type v} {γ:Type w}
lemma internal_map (f:α→β) {x:I→Hy α} (h:IsInternal x) :
    IsInternal (fun i=>Lift.map f (x i)):=by
  obtain ⟨x,rfl⟩:=h
  refine ⟨arrLift (fun a _=>f a) x x,funext fun i => ?_⟩
  rw [arrLift_apply]
  obtain ⟨j,A,h⟩:=exists_rep_hy (x i)
  exact (Lift.rep_map f h).unique (Lift.rep_map₂ (fun a _=>f a) h h)
lemma internal_map₂ (f:α→β→γ) {x:I→Hy α} {y:I→Hy β}
    (hx:IsInternal x) (hy:IsInternal y) :
    IsInternal (fun i=>Lift.map₂ f (x i) (y i)):=by
  obtain ⟨x,rfl⟩:=hx
  obtain ⟨y,rfl⟩:=hy
  exact ⟨arrLift f x y,funext fun i=>(arrLift_apply f x y i).symm⟩
lemma internal_push (Γ:Type u) (A:Γ→Type v)
    {D:I→Obj} {e:I→Env Γ} {x:∀ i,D i}
    (he:IsInternal e) (hx:Boxed x) :
    IsInternal (fun i=>push Γ A (D i) (e i) (x i)):=by
  rw [push_impl]
  simpa only [pushImpl,Lift.map₂,germEquiv_ibox] using internal_map₂ (pushDyn A) he hx
lemma internal_assumeProof (Γ:Type u) (P:Γ→Prop)
    {p:I→Prop} {e:I→Env Γ} {x:∀ i,p i} (he:IsInternal e) :
    IsInternal (fun i=>assumeProof Γ P (p i) (e i) (x i)):=by
  rw [assumeProof_impl]
  exact internal_map (assertDyn P) he
lemma internal_readType (Γ:Type u) (F:Γ→Type v)
    {e:I→Env Γ} (he:IsInternal e) :
    IsInternal (fun i=>readType Γ F (e i)):=by
  rw [readType_impl]
  exact internal_map (fun γ=>Option.elim γ PEmpty F) he
lemma predicate_truth {x:I→Hy Prop} (hx:IsInternal x) :
    IsPredicate (fun i=>Truth (x i)):=by
  obtain ⟨x,rfl⟩:=hx
  exact ⟨x,fun _ => .rfl⟩
lemma predicate_readProp (Γ:Type u) (F:Γ→Prop)
    {e:I→Env Γ} (he:IsInternal e) :
    IsPredicate (fun i=>readProp Γ F (e i)):=by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact predicate_truth (internal_map _ he)
lemma boxed_read (Γ:Type u) (A:Γ→Type v) (f:∀ g,A g)
    {e:I→Env Γ} {D:I→Obj} {h:∀ i,Fits Γ A f (e i) (D i)}
    (he:IsInternal e) :
    Boxed (fun i=>read Γ A f (e i) (D i) (h i)):=by
  let g (o:Option Γ):GermKit.D:=o.elim ⟨PUnit,PUnit.unit⟩ (fun x=>⟨_,f x⟩)
  unfold Boxed
  convert internal_map g he using 1
  ext i
  apply (germEquiv _).injective
  rw [germEquiv_ibox,read_impl]
  unfold Transfer.Prog.readImpl
  dsimp only
  refine (payload_fromPayload (D i) (result f (e i)) (h i)).trans ?_
  rw [
    Lift.map,Equiv.apply_symm_apply]
  rfl
end RichMeta
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
variable {I:Obj.{3}}
variable {α:I→Type u} {S:Space} [∀ i,Law (α i) S] {U:RSpace} [∀ i,RLaw (α i) U]
variable {p:∀ i,α i→Prop}
lemma Richly.subtype {x:∀ i,α i} (hx:Richly x) (h:∀ i,p i (x i)) :
    Richly (fun i=>(⟨x i,h i⟩:Subtype (p i))):=⟨hx.legal,hx.live⟩
lemma Richly.subtype_val {x:∀ i,Subtype (p i)} (hx:Richly x) :
    Richly (fun i=>(x i).val):=⟨hx.legal,hx.live⟩
lemma Richly.of_subtype_val {x:∀ i,Subtype (p i)}
    (h:Richly (fun i=>(x i).val)) :
    Richly x:=⟨h.legal,h.live⟩
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
variable {G:Scale}
namespace Oracle
variable {S:Site}
variable {r s:Read} {m n:Menu} {x y:G.R}
open Filter Transfer ShelfModel Lift
lemma gap_of_base {a b c:Hy ℝ} (h:Much b 1 c) (u:Grow b a 1) :
    Much a 1 c:=fun k=>h (Grow.change k u)
lemma gap_combine {a b c:Hy ℝ} (h:Much a 1 c) (k:Much b 1 c) :
    Much (a+b) 1 c∧Much (a*b) 1 c:=by
  have aux {d:Hy ℝ} (l:Much d 1 c) (u:Grow d a 1) (v:Grow d b 1) :
      Much (a+b) 1 c∧Much (a*b) 1 c :=
    ⟨gap_of_base l (Grow.add u v),gap_of_base l (by simpa only [mul_one] using Grow.mul u v)⟩
  rcases le_total |a| |b| with e|e
  · exact aux k (Grow.base_of_le e) (Grow.base_of_le le_rfl)
  · exact aux h (Grow.base_of_le le_rfl) (Grow.base_of_le e)
lemma Guarded.add {a b:Hy ℝ} (h:Guarded a) (k:Guarded b) :
    Guarded (a+b):=by
  refine ⟨(gap_combine h.1 k.1).1,gap_of_base (gap_combine h.2 k.2).1 (Grow.base_of_le ?_)⟩
  rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))
lemma Guarded.mul {a b:Hy ℝ} (h:Guarded a) (k:Guarded b) (p:0≤a) :
    Guarded (a*b):=by
  refine ⟨(gap_combine h.1 k.1).2,gap_of_base (gap_combine h.2 k.2).2 (Grow.base_of_le ?_)⟩
  rw [max_eq_left p,abs_of_nonneg (le_max_right _ _),
    abs_of_nonneg (mul_nonneg p (le_max_right _ _))]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) p)
    (mul_nonneg p (le_max_right _ _))
lemma binary_internal {A:Obj.{u}} {B:Obj.{v}} {C:Obj.{w}}
    {X:Type u} {Y:Type v} {Z:Type w}
    (a:∀ j,Rep j A (fun _=>X)) (b:∀ j,Rep j B (fun _=>Y))
    (c:∀ j,Rep j C (fun _=>Z)) (f:A→B→C) (F:X→Y→Z)
    (p:∀ {j:Stage} {x:A} {y:B} {L:Sample→X} {N:Sample→Y},
      Rep j x L→Rep j y N→Rep j (f x y) (fun i=>F (L i) (N i)))
    {I:Obj} (r:Arr I A) (s:Arr I B) :
    IsInternal (fun i=>f (r i) (s i)):=by
  have d:=fixed_internal (fun j=>rep_prod (a j) (b j)) c
    (fun z=>f (ifst z) (isnd z)) (fun z=>F z.1 z.2)
    (fun h=>p (rep_ifst (a _) (b _) h) (rep_isnd (a _) (b _) h))
  simpa only [ifst_ipair,isnd_ipair] using d.comp (pair_internal r s)
lemma menu_truth {j:Stage} {M:Sample→Reader→Prop} {R:Sample→Reader}
    (hm:Rep j m M) (hr:Rep j r R):Tr j (r∈m) (fun i=>M i (R i)) :=
  rep_truth (rep_ieval (rep_read _) (rep_std _ Prop) hm hr)
lemma Safe.add (hr:Safe S G r) (hs:Safe S G s):Safe S G (r+s) where
  guard l ω hw:=by rw [Observer.eval_add];exact (hr.guard l ω hw).add (hs.guard l ω hw)
  const h w:=by rw [Observer.eval_add,hr.const h w,hs.const h w,Arr.add_apply]
lemma Safe.smul (hr:Safe S G r) {a:(fixed Real)} (nn:0≤a) (ha:Low G→Guarded a) :
    Safe S G (a•r) where
  guard l ω hw:=by rw [Observer.eval_smul];exact (ha l).mul (hr.guard l ω hw) nn
  const h w:=by rw [Observer.eval_smul,hr.const h w,Arr.smul_apply]
def plusFn (M:Reader→Prop) (N:Reader→Prop) (r:Reader):=∃ a b,M a∧N b∧a+b=r
def plus (m:Menu) (n:Menu):Menu :=
  itransport _ _ menu_type.symm (Lift.map₂ plusFn (asMenu m) (asMenu n))
lemma plus_rep {j:Stage} {m:Menu} {n:Menu} {M:Sample→Reader→Prop}
    {N:Sample→Reader→Prop} (hm:Rep j m M) (hn:Rep j n N) :
    Rep j (plus m n) (fun i=>plusFn (M i) (N i)) :=
  rep_itransport (rep_std _ (Reader→Prop)) (rep_menu j) menu_type.symm (fun _=>rfl)
    (rep_map₂ plusFn (repr_menu hm) (repr_menu hn))
lemma plus_internal {I:Obj} (c:Arr I (Menu)) (d:Arr I Menu) :
    IsInternal (fun i=>plus (c i) (d i)) :=
  binary_internal rep_menu rep_menu rep_menu plus plusFn (fun h g=>plus_rep h g) c d
lemma mem_plus:r∈plus m n ↔ ∃ a b,a∈m∧b∈n∧a+b=r:=by
  obtain ⟨u,M,hm⟩:=(rep_menu .first).exists_rep m
  obtain ⟨v,N,hn⟩:=(rep_menu u.stage).exists_rep n
  obtain ⟨w,R,hr⟩:=(rep_read v.stage).exists_rep r
  have hm:=(hm.reidx v).reidx w
  have hn:=hn.reidx w
  refine (menu_truth (plus_rep hm hn) hr).trans (Iff.symm ?_)
  unfold plusFn
  refine tr_ex Read _ _ _ (rep_read _) ?_
  intro a z A ha
  refine tr_ex Read _ _ _ (rep_read _) ?_
  intro b y B hb
  have ha:=ha.reidx y
  have d:Rep y.stage (a+b) (fun i=>A (y i)+B i) :=
    rep_arrLift (rep_std _ World) (fun x y:ℝ=>x+y) ha hb
  exact tr_and _ _ _ _ (menu_truth ((hm.reidx z).reidx y) ha)
    (tr_and _ _ _ _ (menu_truth ((hn.reidx z).reidx y) hb)
      (d.eq_iff ((hr.reidx z).reidx y)))
lemma Offers.plus (om:Offers S m x) (on:Offers S n y) :
    Offers S (plus m n) (x+y) where
  safe _ h :=
    let ⟨a,b,ha,hb,e⟩:=mem_plus.mp h
    e ▸ (om.safe a ha).add (on.safe b hb)
  le _ h:=by
    obtain ⟨a,b,ha,hb,rfl⟩:=mem_plus.mp h
    rw [Observer.eval_add]
    exact (om.le a ha).add (on.le b hb)
  attain:=by
    obtain ⟨a,ha,ea⟩:=om.attain
    obtain ⟨b,hb,eb⟩:=on.attain
    exact ⟨a+b,mem_plus.mpr ⟨_,_,ha,hb,rfl⟩,by rw [Observer.eval_add];exact ea.add eb⟩
def timesFn (M:ℝ) (N:Reader→Prop) (r:Reader):=∃ b,N b∧M•b=r
def times (a:Hy ℝ) (n:Menu):Menu :=
  itransport _ _ menu_type.symm (Lift.map₂ timesFn a (asMenu n))
lemma times_rep {j:Stage} {a:Hy ℝ} {n:Menu} {M:Sample→ℝ}
    {N:Sample→Reader→Prop} (hm:Rep j a M) (hn:Rep j n N) :
    Rep j (times a n) (fun i=>timesFn (M i) (N i)) :=
  rep_itransport (rep_std _ (Reader→Prop)) (rep_menu j) menu_type.symm (fun _=>rfl)
    (rep_map₂ timesFn hm (repr_menu hn))
lemma times_internal {I:Obj} (c:Arr I (fixed ℝ)) (d:Arr I Menu) :
    IsInternal (fun i=>times (c i) (d i)) :=
  binary_internal (fun j=>rep_std j ℝ) rep_menu rep_menu times timesFn (fun h g=>times_rep h g) c d
lemma mem_times {a:(fixed Real)}:r∈times a m ↔ ∃ s∈m,a•s=r:=by
  obtain ⟨u,M,hm⟩:=(rep_std .first ℝ).exists_rep a
  obtain ⟨v,N,hn⟩:=(rep_menu u.stage).exists_rep m
  obtain ⟨w,R,hr⟩:=(rep_read v.stage).exists_rep r
  have hm:=(hm.reidx v).reidx w
  have hn:=hn.reidx w
  refine (menu_truth (times_rep hm hn) hr).trans (Iff.symm ?_)
  unfold timesFn
  refine tr_ex Read _ _ _ (rep_read _) ?_
  intro b z B hb
  have d:Rep z.stage (a•b) (fun i=>M (v (w (z i)))•B i) :=
    rep_arrLift (rep_std _ World) (fun x y:ℝ=>x*y)
      (rep_iconst (rep_std _ World) (rep_std _ ℝ) (hm.reidx z)) hb
  exact tr_and _ _ _ _ (menu_truth (hn.reidx z) hb) (d.eq_iff (hr.reidx z))
lemma Offers.times (om:Offers S m x) {a:(fixed Real)} (ha:0≤a)
    (e:AlmostEq G.v a y.val) :
    Offers S (times a m) (y*x) where
  safe _ h :=
    let ⟨s,hs,es⟩:=mem_times.mp h
    es ▸ (om.safe s hs).smul ha (fun l=>l.guarded (e.bounded y.mod))
  le _ h:=by
    obtain ⟨s,hs,rfl⟩:=mem_times.mp h
    rw [Observer.eval_smul]
    exact ((om.le s hs).mul_left_nonneg ha (e.bounded y.mod)).trans (e.mul_right x.mod).le
  attain:=by
    obtain ⟨s,hs,es⟩:=om.attain
    refine ⟨a•s,mem_times.mpr ⟨_,hs,rfl⟩, ?_⟩
    rw [Observer.eval_smul]
    exact e.mul es (e.bounded y.mod) (es.bounded x.mod)
def eitherFn (M:Reader→Prop) (N:Reader→Prop) (r:Reader):=M r∨N r
def either (m:Menu) (n:Menu):Menu :=
  itransport _ _ menu_type.symm (Lift.map₂ eitherFn (asMenu m) (asMenu n))
lemma either_rep {j:Stage} {m:Menu} {n:Menu} {M:Sample→Reader→Prop}
    {N:Sample→Reader→Prop} (hm:Rep j m M) (hn:Rep j n N) :
    Rep j (either m n) (fun i=>eitherFn (M i) (N i)) :=
  rep_itransport (rep_std _ (Reader→Prop)) (rep_menu j) menu_type.symm (fun _=>rfl)
    (rep_map₂ eitherFn (repr_menu hm) (repr_menu hn))
lemma either_internal {I:Obj} (c:Arr I (Menu)) (d:Arr I Menu) :
    IsInternal (fun i=>either (c i) (d i)) :=
  binary_internal rep_menu rep_menu rep_menu either eitherFn (fun h g=>either_rep h g) c d
lemma mem_either:r∈either m n↔r∈m∨r∈n:=by
  obtain ⟨u,M,hm⟩:=(rep_menu .first).exists_rep m
  obtain ⟨v,N,hn⟩:=(rep_menu u.stage).exists_rep n
  obtain ⟨w,R,hr⟩:=(rep_read v.stage).exists_rep r
  have hm:=(hm.reidx v).reidx w
  have hn:=hn.reidx w
  refine (menu_truth (either_rep hm hn) hr).trans (Iff.symm ?_)
  unfold eitherFn
  exact tr_or _ _ _ _ (menu_truth hm hr) (menu_truth hn hr)
lemma Offers.either (om:Offers S m x) (on:Offers S n y) :
    Offers S (either m n) (max x y) where
  safe r h:=(mem_either.mp h).elim (om.safe r) (on.safe r)
  le r h:=by
    rw [Scale.R.val_max]
    rcases mem_either.mp h with h|h
    · exact (om.le r h).trans (.of_le (le_max_left ..))
    · exact (on.le r h).trans (.of_le (le_max_right ..))
  attain:=by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      obtain ⟨r,hr,e⟩:=on.attain
      exact ⟨r,mem_either.mpr (.inr hr),e⟩
    · rw [max_eq_left h]
      obtain ⟨r,hr,e⟩:=om.attain
      exact ⟨r,mem_either.mpr (.inl hr),e⟩
end Oracle
namespace Reward
open Oracle
variable {I:Obj} {f g:I→G.R}
lemma add (hf:Reward f) (hg:Reward g):Reward (fun i=>f i+g i) :=
  let ⟨S,m,om⟩:=hf
  let ⟨T,n,on⟩:=hg
  of_menus (S.inter T) (fun i=>plus (m i) (n i))
    (fun i=>((om i).left T).plus ((on i).right S))
    (plus_internal m n)
lemma sub (hf:Reward f) (hg:Global g):Reward (fun i=>f i - g i):=by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg.reward
lemma mul_left (hf:Reward f) (hg:Global g) (nn:∀ i,0≤g i) :
    Reward (fun i=>g i*f i) :=
  let ⟨S,m,om⟩:=hf
  let ⟨r,hr,e⟩:=hg.lift_nonneg nn
  of_menus S (fun i=>times (r i) (m i))
    (fun i=>(om i).times (hr i) (e i))
    (times_internal r m)
lemma mul_right (hf:Reward f) (hg:Global g) (nn:∀ i,0≤g i) :
    Reward (fun i=>f i*g i) :=
  (hf.mul_left hg nn).congr fun _=>mul_comm ..
lemma const_mul (hf:Reward f) {x:G.R} (hx:0≤x) :
    Reward (fun i=>x*f i) :=
  hf.mul_left (.const _) fun _=>hx
lemma mul_const (hf:Reward f) {x:G.R} (hx:0≤x) :
    Reward (fun i=>f i*x) :=
  hf.mul_right (.const _) fun _=>hx
lemma max (hf:Reward f) (hg:Reward g):Reward (fun i=>max (f i) (g i)) :=
  let ⟨S,m,om⟩:=hf
  let ⟨T,n,on⟩:=hg
  of_menus (S.inter T) (fun i=>either (m i) (n i))
    (fun i=>((om i).left T).either ((on i).right S))
    (either_internal m n)
end Reward
open Oracle
variable {H:Scale} {I:Obj} {f:I→H.R} {g:I→G.R}
lemma Global.coarsen (hf:Global f) (le:G≤H)
    (h:∀ i,AlmostEq G.v (f i).val (g i).val) :
    Global g :=
  let ⟨r,hr⟩:=hf
  ⟨r,fun i=>(AlmostEq.trans (fun k=>hr i (Grow.change k le)) (h i))⟩
lemma Reward.coarsen (hf:Reward f) (le:G≤H)
    (h:∀ i,AlmostEq G.v (f i).val (g i).val) :
    Reward g:=by
  by_cases l:Low H
  swap
  · exact ((hf.global_of_high l).coarsen le h).reward
  have l':Low G:=gap_of_base l le
  obtain ⟨S,m,o⟩:=hf
  refine ⟨S,m,fun i=>⟨fun r hr => ?_,fun r hr => ?_,?_⟩⟩
  · exact ⟨fun _=>((o i).safe r hr).guard l,fun n=>(n l').elim⟩
  · exact AlmostLE.trans (fun k=>(o i).le r hr (Grow.change k le)) (h i).le
  · obtain ⟨r,hr,e⟩:=(o i).attain
    exact ⟨r,hr,AlmostEq.trans (fun k=>e (Grow.change k le)) (h i)⟩
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum Set Scene
open scoped RealInnerProductSpace
variable {S:Scene} {F G:Frame S} {K:Type} {A:Type*} [CommRing K] [CommRing A] [Algebra K A]
structure Normal (S:Scene) where
  f:Frame S
  v:f.M
  ne:v≠0
namespace Normal
instance:Neg (Normal S):=⟨fun n=>⟨_, -n.v,neg_ne_zero.mpr n.ne⟩⟩
lemma neg_def (n:Normal S) : -n=⟨_, -n.v,neg_ne_zero.mpr n.ne⟩:=rfl
instance:InvolutiveNeg (Normal S) where
  neg_neg n:=by simp [neg_def]
def site (n:Normal S):=n.f.site n.v
def Same (n m:Normal S):=n.site=m.site∧(-n).site=(-m).site
lemma Same.symm {n m:Normal S} (h:Same n m):Same m n :=
  ⟨h.1.symm,h.2.symm⟩
lemma Same.neg {n m:Normal S} (h:Same n m):Same (-n) (-m) :=
  ⟨h.2,by simpa only [neg_neg] using h.1⟩
def horiz (F:Frame S):Normal S :=
  ⟨F,F.H,fun e=>one_ne_zero (α:=ℝ) (congrArg (·.fst) e)⟩
lemma horiz_same (F G:Frame S):Same (horiz F) (horiz G):=by
  constructor <;>
    simp [neg_def,site,horiz,Frame.site,Apt.site,Frame.H,Scene.up]
lemma inner_xy (r:ℝ) (x:F.E) (k:F.M) :
    ⟪xy r x,k⟫ = r*k.fst + ⟪x,k.snd⟫ := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]
lemma inner_horiz (k:F.M) : ⟪F.H,k⟫ = k.fst:=by
  simpa only [one_mul,inner_zero_left,add_zero] using! inner_xy 1 0 k
variable (p:Action S K A)
def cut (n:Normal S) (p:Action S K A) (c:ℝ):=p.e n.f (half n.v c)
lemma valid (n:Normal S) {c:ℝ} (hc:c≠0) :
    IsCut univ n.v c :=
  ⟨.univ,n.ne,fun _=>hc⟩
lemma split (n:Normal S) {c:ℝ} (hc:c≠0) (x:A) :
    n.cut p c x+(-n).cut p (-c) x=x:=by
  simpa only [univ_inter,p.univ] using! p.cut _ (n.valid hc) x
lemma Same.cut_eq {n m:Normal S} (h:Same n m) {c:ℝ} (hc:c≠0) :
    n.cut p c=m.cut p c:=by
  apply LinearMap.ext
  intro x
  simpa only [univ_inter] using!
    p.cross_eq (.cut .univ (n.valid hc) (m.valid hc) h.1 (fun _=>h.2)) x
lemma comm (n m:Normal S) (e:n.f=m.f) {c d:ℝ} (hc:c≠0) (hd:d≠0) :
    Function.Commute (n.cut p c) (m.cut p d):=by
  cases n;cases m;cases e
  intro x
  unfold cut
  rw [p.inter _ (isCell_half _ hc) (isCell_half _ hd),
    p.inter _ (isCell_half _ hd) (isCell_half _ hc),inter_comm]
end Normal
structure Below (n:Normal S) (p:Action S K A) (c:ℝ) (x:A):Prop where
  ne:c≠0
  eq:n.cut p c x=x
variable {p:Action S K A} {n m:Normal S} {c d:ℝ} {x y:A}
lemma Normal.below (n:Normal S) (p:Action S K A) (hc:c≠0) (x:A) :
    Below n p c (n.cut p c x) :=
  ⟨hc,p.idempotent _ (isCell_half _ hc) x⟩
namespace Below
lemma map (h:Below n p c x) (f:A→A) (hf:Function.Commute (n.cut p c) f) :
    Below n p c (f x) :=
  ⟨h.ne,by rw [hf x,h.eq]⟩
lemma cross (h:Below n p c x) (e:n.site=m.site):Below m p c x:=by
  have t:=Tandem.cut (both:=false) .univ (n.valid h.ne) (m.valid h.ne) e (by simp)
  simp only [univ_inter] at t
  exact ⟨h.ne,p.cross t h.eq⟩
lemma mono (h:Below n p c x) (hc:c≤d) (hd:d≠0):Below n p d x:=by
  refine ⟨hd,?_⟩
  rw [← h.eq]
  unfold Normal.cut
  rw [p.inter _ (isCell_half _ hd) (isCell_half _ h.ne),
    inter_eq_right.mpr ?_]
  exact fun _ a=>lt_of_lt_of_le a hc
lemma zero_cut (h:Below n p c x):(-n).cut p (-c) x=0:=by
  simpa only [h.eq,add_eq_left] using n.split p h.ne x
lemma zero (h:Below n p c x) (h':Below (-n) p d x) (e:c+d≤0):x=0 :=
  (h'.mono (show d ≤ -c by linarith) (neg_ne_zero.mpr h.ne)).eq.symm.trans h.zero_cut
lemma mul (h:Below n p c x) (g:Below n p d y) {b:ℝ} (hb:c+d≤b) (h0:b≠0) :
    Below n p b (x*y):=by
  refine ⟨h0,p.mul _ (isCell_half _ h.ne) (isCell_half _ g.ne) (isCell_half _ h0) ?_ h.eq g.eq⟩
  rintro _ ⟨k,hk,j,hj,rfl⟩
  simp only [mem_half,inner_add_right] at hk hj ⊢
  exact (add_lt_add hk hj).trans_le hb
lemma mix {v w z:F.M} {hv:v≠0} {hw:w≠0} {hz:z≠0}
    (h:Below ⟨F,v,hv⟩ p c x) (g:Below ⟨F,w,hw⟩ p d x) {b:ℝ} (hb:b≠0)
    (hm:∀ k, ⟪v,k⟫ < c → ⟪w,k⟫ < d → ⟪z,k⟫ < b) :
    Below ⟨F,z,hz⟩ p b x:=by
  have h₁:=isCell_half v h.ne
  have h₂:=isCell_half w g.ne
  have e:p.e F (half v c ∩ half w d) x=x :=
    (p.inter F h₁ h₂ x).symm.trans ((congrArg _ g.eq).trans h.eq)
  refine ⟨hb, ?_⟩
  change p.e F (half z b) x=x
  rw [← e,p.inter F (isCell_half _ hb) (h₁.inter h₂),inter_eq_right.mpr ?_]
  exact fun k hk=>hm k hk.1 hk.2
end Below
def Ceiling (n:Normal S) (p:Action S K A) (c:ℝ) (x:A) :=
  ∀ ⦃d:ℝ⦄, c<d→d≠0→Below n p d x
lemma Below.closure (h:Below n p c x):Ceiling n p c x :=
  fun _ hd=>h.mono hd.le
lemma nonzero_between (h:c<d):∃ t,c<t∧t<d∧t≠0:=by
  obtain ⟨t,ht,h'⟩:=exists_between h
  by_cases e:t=0
  · obtain ⟨s,hs,hs'⟩:=exists_between h'
    exact ⟨s,ht.trans hs,hs',by linarith⟩
  exact ⟨t,ht,h',e⟩
namespace Ceiling
lemma mono (h:Ceiling n p c x) (hc:c≤d):Ceiling n p d x :=
  fun _ h'=>h (hc.trans_lt h')
lemma zero (h:Ceiling n p c x) (g:Ceiling (-n) p d x) (e:c+d<0):x=0:=by
  obtain ⟨t,h₁,h₂,ht⟩:=nonzero_between (show c < -d by linarith)
  exact (h h₁ ht).zero (g (show d < -t by linarith) (neg_ne_zero.mpr ht)) (by norm_num)
lemma one:Ceiling n p 0 1 :=
  fun _ hd hd0=>⟨hd0,p.one _ (isCell_half _ hd0) (by rw [mem_half,inner_zero_right];exact hd)⟩
lemma cross (h:Ceiling n p c x) (e:n.site=m.site):Ceiling m p c x :=
  fun _ h' h0=>(h h' h0).cross e
lemma mul (h:Ceiling n p c x) (g:Ceiling n p d y):Ceiling n p (c+d) (x*y):=by
  intro b hb hb'
  obtain ⟨t,ht,ht',h0⟩:=nonzero_between (show c<b - d by linarith)
  obtain ⟨s,hs,hs',h0'⟩:=nonzero_between (show d<b - t by linarith)
  exact (h ht h0).mul (g hs h0') (by linarith) hb'
lemma mix {v w z:F.M} {hv:v≠0} {hw:w≠0} {hz:z≠0}
    (h:Ceiling ⟨F,v,hv⟩ p c x) (g:Ceiling ⟨F,w,hw⟩ p d x)
    {t:ℝ} (ht:0≤t) (m:∀ k, ⟪z,k⟫ = ⟪v,k⟫ + t*⟪w,k⟫) :
    Ceiling ⟨F,z,hz⟩ p (c+t*d) x:=by
  intro b hb hb'
  obtain ⟨a,ha,ha',ha0⟩:=nonzero_between (show c<b - t*d by linarith)
  obtain ⟨s,hs,hs',hs0⟩ :=
    nonzero_between (show d<(b - a+d)/(t+1) by (field_simp;nlinarith ))
  exact (h ha ha0).mix (g hs hs0) hb' (by intro k hv hw;rw [m];linarith [(lt_div_iff₀ (show 0<t+1 by linarith)).mp hs',mul_le_mul_of_nonneg_left hw.le ht])
end Ceiling
def hdir (S:Scene):Normal S := .horiz Classical.ofNonempty
lemma hdir_same (F:Frame S):(hdir S).Same (.horiz F):=Normal.horiz_same _ _
namespace Normal
lemma comm_cell (n:Normal S) (e:n.f=F) {U:Set F.M} (hu:IsCell U) (hc:c≠0) :
    Function.Commute (n.cut p c) (p.e F U):=by
  subst F
  intro x
  unfold cut
  rw [p.inter _ (isCell_half _ hc) hu,p.inter _ hu (isCell_half _ hc),inter_comm]
lemma Same.refl (n:Normal S):Same n n:=⟨rfl,rfl⟩
def Compatible (n m:Normal S):Prop :=
  ∃ a b,n.Same a∧m.Same b∧a.f=b.f
lemma Compatible.comm (h:Compatible n m) (hc:c≠0) (hd:d≠0) :
    Function.Commute (n.cut p c) (m.cut p d):=by
  obtain ⟨a,b,e,g,eq⟩:=h
  rw [e.cut_eq _ hc,g.cut_eq _ hd]
  exact a.comm _ b eq hc hd
lemma Compatible.symm (h:Compatible n m):Compatible m n:=by
  obtain ⟨a,b,e,g,eq⟩:=h
  exact ⟨b,a,g,e,eq.symm⟩
def Horizontal (n:Normal S):=n=hdir S∨n = - hdir S
lemma Horizontal.same (h:Horizontal n) (F:Frame S):∃ a,n.Same a∧a.f=F:=by
  rcases h with rfl|rfl
  · exact ⟨_,hdir_same F,rfl⟩
  · exact ⟨_,(hdir_same F).neg,rfl⟩
lemma Horizontal.compat (h:Horizontal n) (m:Normal S):Compatible n m:=by
  obtain ⟨a,e,eq⟩:=h.same m.f
  exact ⟨a,m,e,.refl m,eq⟩
lemma Horizontal.comm (h:Horizontal n) {U:Set F.M} (hu:IsCell U) (hc:c≠0) :
    Function.Commute (n.cut p c) (p.e F U):=by
  obtain ⟨a,e,eq⟩:=h.same F
  rw [e.cut_eq _ hc]
  exact a.comm_cell eq hu hc
lemma horiz_pos:(hdir S).Horizontal:=Or.inl rfl
lemma horiz_neg:(-hdir S).Horizontal:=Or.inr rfl
end Normal
structure Line where
  axis:Axis
  fst:Fin 3
  snd:Fin 3
  ne:fst≠snd
deriving DecidableEq
namespace Line
instance:Finite Line :=
  Finite.of_injective (fun l=>(l.axis,l.fst,l.snd))
    (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,g⟩ e;cases e;rfl)
instance:InvolutiveNeg Line where
  neg l:=⟨l.axis,l.snd,l.fst,l.ne.symm⟩
  neg_neg _:=rfl
variable (l:Line)
@[simp] lemma neg_axis:(-l).axis=l.axis:=rfl
@[simp] lemma neg_fst:(-l).fst=l.snd:=rfl
@[simp] lemma neg_snd:(-l).snd=l.fst:=rfl
def base (i:Axis):Line:=⟨i,0,1,by decide⟩
@[simp] lemma axis_base (i:Axis):(base i).axis=i:=rfl
def Fork (l m:Line):=l.axis=m.axis∧l.fst=m.fst
def Compatible (l m:Line):=l=m∨l = -m∨l.axis≠m.axis
namespace Compatible
variable {l m:Line}
lemma symm (h:l.Compatible m):m.Compatible l:=by
  rcases h with rfl|rfl|h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (neg_neg _).symm)
  · exact Or.inr (Or.inr h.symm)
lemma neg (h:l.Compatible m):(-l).Compatible m:=by
  rcases h with rfl|rfl|h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · exact Or.inr (Or.inr h)
lemma refl (l:Line):l.Compatible l:=Or.inl rfl
lemma diff (h:l.axis≠m.axis):l.Compatible m:=Or.inr (Or.inr h)
end Compatible
variable (T:Tripods S)
def apt:=(T.line l.axis _ _ l.ne).choose
def frame:=Frame.ofApt (l.apt T)
def wrap (F:Frame S) (x:F.E) (hx:x≠0) (c:ℝ):Normal S :=
  ⟨F,xy c x,fun e=>hx (congrArg (·.snd) e)⟩
def tilt:=wrap (l.frame T) (1:ℝ) (show (1:ℝ)≠0 from one_ne_zero)
lemma site_wrap (x:F.E) (hx:x≠0) :
    (wrap F x hx c).site=(c,F.apt.y x):=rfl
lemma site_neg_wrap (x:F.E) (hx:x≠0) :
    (-wrap F x hx c).site=(-c,F.apt.y (-x)):=rfl
lemma site:(l.tilt T c).site=(c,T.ray l.axis l.fst) :=
  Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.1
lemma site_neg:(-(l.tilt T c)).site=(-c,T.ray l.axis l.snd) :=
  Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.2
lemma tilt_flip (c:ℝ):((-l).tilt T c).Same (-l.tilt T (-c)):=by
  simp [Normal.Same,site_neg,site]
lemma flip (c:ℝ):((-l).tilt T (-c)).Same (-l.tilt T c):=by
  simpa using tilt_flip l T (-c)
variable {l r:Line}
lemma Fork.site (h:l.Fork r) (c:ℝ):(l.tilt T c).site=(r.tilt T c).site:=by
  rw [Line.site,Line.site,h.1,h.2]
lemma staffed (x:F.E) (hx:x≠0) (h:F.apt.y x=T.ray l.axis l.fst)
    (g:F.apt.y (-x)=T.ray l.axis l.snd) (c:ℝ) :
    (l.tilt T c).Same (wrap F x hx c):=by
  simp [Normal.Same,site,site_neg,site_wrap,site_neg_wrap,h,g]
lemma Compatible.tilt (e:l.Compatible r) (c d:ℝ) :
    (l.tilt T c).Compatible (r.tilt T d):=by
  rcases e with rfl|rfl|h
  · exact ⟨_,_,.refl _,.refl _,rfl⟩
  · exact ⟨_,_,r.tilt_flip T c,.refl _,rfl⟩
  obtain ⟨F,x,y,hx,hy,x1,x2,y1,y2⟩:=T.pair _ _ h _ _ _ _ l.ne r.ne
  exact ⟨_,_,staffed T x hx x1 x2 _,staffed T y hy y1 y2 _,rfl⟩
end Line
lemma Ceiling.tilt {T:Tripods S} {l:Line} {b t:ℝ}
    (h:Ceiling (l.tilt T c) p b x)
    (up:Ceiling (hdir S) p t x) (lo:Ceiling (-hdir S) p (-t) x) (d:ℝ) :
    Ceiling (l.tilt T d) p (b+(d-c)*t) x:=by
  let F:=l.frame T
  let u:F.E:=(1:ℝ)
  let w:ℝ→F.M:=fun a=>xy a u
  have ne (a:ℝ):w a≠0:=(l.tilt T a).ne
  have hh:Ceiling ⟨F,w c,ne c⟩ p b x:=h
  rcases le_total c d with e|e
  · exact hh.mix (up.cross (hdir_same F).1) (sub_nonneg.mpr e) (by
      intro k
      change ⟪xy d u,k⟫ = ⟪xy c u,k⟫ + _ * ⟪F.H,k⟫
      rw [Normal.inner_xy,Normal.inner_xy,Normal.inner_horiz]
      ring)
  rw [show (d-c)*t=(c-d)*(-t) by ring]
  exact hh.mix (lo.cross (hdir_same F).2) (sub_nonneg.mpr e) (by
    intro k
    change ⟪xy d u,k⟫ = ⟪xy c u,k⟫ + _ * ⟪-F.H,k⟫
    rw [Normal.inner_xy,Normal.inner_xy,inner_neg_left,Normal.inner_horiz]
    ring)
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
class EmbedStd (K:Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  up:ℝ→K
  mono:StrictMono up
  add (a b:ℝ):up (a+b)=up a+up b
  mul (a b:ℝ):up (a*b)=up a*up b
  zero:up 0=0
  one:up 1=1
instance:EmbedStd (fixed ℝ) where
  up:=std
  mono:=std_strictMono
  add:=std_add
  mul:=std_mul
  zero:=rfl
  one:=rfl
instance (g:Scale):EmbedStd g.R where
  up:=g.ofReal
  mono _ _ h:=Scale.R.val_lt.mp (std_strictMono h)
  add a b:=Scale.R.val_eq.mp (std_add a b)
  mul a b:=Scale.R.val_eq.mp (std_mul a b)
  zero:=rfl
  one:=rfl
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
namespace EmbedStd
variable (K) in
abbrev hom:ℝ →+* K where
  toFun:=up
  map_zero':=zero
  map_one':=one
  map_add':=add
  map_mul':=mul
lemma ofNat (n:ℕ) [n.AtLeastTwo]:(up (ofNat(n)):K)=ofNat(n) :=
  map_ofNat (hom K) n
lemma natCast (n:ℕ):(up (↑n):K) = ↑n :=
  map_natCast (hom K) n
lemma intCast (n:ℤ):(up (↑n):K) = ↑n :=
  map_intCast (hom K) n
lemma ratCast (n:ℚ):(up (↑n):K) = ↑n :=
  map_ratCast (hom K) n
lemma neg (a:ℝ):(up (-a):K) = -(up a) :=
  map_neg (hom K) a
lemma inv (a:ℝ):(up (a⁻¹):K)=(up a)⁻¹ :=
  map_inv₀ (hom K) a
lemma abs (a:ℝ):(up (|a|):K) = |(up a)| :=
  by rw [abs_eq_max_neg,abs_eq_max_neg,mono.monotone.map_max,neg]
lemma sub (a b:ℝ):(up (a-b):K)=(up a)-(up b) :=
  map_sub (hom K) a b
lemma div (a b:ℝ):(up (a/b):K)=(up a)/(up b) :=
  map_div₀ (hom K) a b
lemma pow (a:ℝ) (n:ℕ):(up (a^n):K)=(up a)^n :=
  map_pow (hom K) a n
lemma min (a b:ℝ):(up (min a b):K)=min (up a) (up b) :=
  mono.monotone.map_min
lemma max (a b:ℝ):(up (max a b):K)=max (up a) (up b) :=
  mono.monotone.map_max
lemma eq (a b:ℝ):(up a:K)=up b↔a=b:=mono.injective.eq_iff
lemma lt (a b:ℝ):(up a:K)<up b↔a<b:=mono.lt_iff_lt
lemma le (a b:ℝ):(up a:K)≤up b↔a≤b:=mono.le_iff_le
lemma bounded (a:ℝ):(Grow 2 ((up a:K)) 1):=by
  obtain ⟨n,h⟩:=pow_unbounded_of_one_lt |a| (by norm_num:(1:ℝ)<2)
  refine ⟨n, ?_⟩
  have l:=(le (K:=K) ..).mpr h.le
  rw [abs,pow,ofNat] at l
  simpa using l
lemma estimates (a:ℝ) :
    ((Grow 2 ((up a:K)) 1))∧((up a:K)=0∨(Grow 2 1 ((up a:K)))):=by
  have h:=bounded (K:=K) (a⁻¹)
  rw [inv] at h
  exact ⟨bounded _,or_iff_not_imp_left.mpr (Grow.inverse h)⟩
lemma hyper (a:ℝ):up a=std a:=rfl
lemma residue (g:Scale) (a:ℝ):up a=g.ofReal a:=rfl
lemma gap (a b:ℝ) :
    (AlmostEq 2 ((up a:K)) (up b))↔(up a:K)=up b:=by
  apply Iff.symm;apply AlmostEq.gapEq
  intro hn h
  have q:=(estimates (K:=K) (a-b)).2
  rw [sub] at q
  exact h (q.resolve_left (sub_ne_zero.mpr hn))
end EmbedStd
namespace St
variable (g:Scale)
lemma cast_zero:g.ofReal (0)=0 :=
  EmbedStd.zero (K:=g.R)
lemma cast_one:g.ofReal (1)=1 :=
  EmbedStd.one (K:=g.R)
lemma cast_ofNat (n:ℕ) [n.AtLeastTwo]:g.ofReal (ofNat(n))=ofNat(n) :=
  EmbedStd.ofNat (K:=g.R) n
lemma cast_natCast (n:ℕ):g.ofReal (↑n) = ↑n :=
  EmbedStd.natCast (K:=g.R) n
lemma cast_intCast (n:ℤ):g.ofReal (↑n) = ↑n :=
  EmbedStd.intCast (K:=g.R) n
lemma cast_ratCast (n:ℚ):g.ofReal (↑n) = ↑n :=
  EmbedStd.ratCast (K:=g.R) n
lemma cast_neg (a:ℝ):g.ofReal (-a) = -(g.ofReal a) :=
  EmbedStd.neg (K:=g.R) a
lemma cast_inv (a:ℝ):g.ofReal (a⁻¹)=(g.ofReal a)⁻¹ :=
  EmbedStd.inv (K:=g.R) a
lemma cast_abs (a:ℝ):g.ofReal (|a|) = |(g.ofReal a)| :=
  EmbedStd.abs (K:=g.R) a
lemma cast_add (a b:ℝ):g.ofReal (a+b)=(g.ofReal a)+(g.ofReal b) :=
  EmbedStd.add (K:=g.R) a b
lemma cast_mul (a b:ℝ):g.ofReal (a*b)=(g.ofReal a)*(g.ofReal b) :=
  EmbedStd.mul (K:=g.R) a b
lemma cast_sub (a b:ℝ):g.ofReal (a-b)=(g.ofReal a)-(g.ofReal b) :=
  EmbedStd.sub (K:=g.R) a b
lemma cast_div (a b:ℝ):g.ofReal (a/b)=(g.ofReal a)/(g.ofReal b) :=
  EmbedStd.div (K:=g.R) a b
lemma cast_pow (a:ℝ) (n:ℕ):g.ofReal (a^n)=(g.ofReal a)^n :=
  EmbedStd.pow (K:=g.R) a n
lemma cast_min (a b:ℝ):g.ofReal (min a b)=min (g.ofReal a) (g.ofReal b) :=
  EmbedStd.min (K:=g.R) a b
lemma cast_max (a b:ℝ):g.ofReal (max a b)=max (g.ofReal a) (g.ofReal b) :=
  EmbedStd.max (K:=g.R) a b
lemma cast_mono:StrictMono g.ofReal:=EmbedStd.mono (K:=g.R)
lemma cast_inj (a b):g.ofReal a=g.ofReal b↔a=b:=EmbedStd.eq (K:=g.R) ..
lemma cast_le (a b):g.ofReal a≤g.ofReal b↔a≤b:=EmbedStd.le (K:=g.R) ..
lemma cast_lt (a b):g.ofReal a<g.ofReal b↔a<b:=EmbedStd.lt (K:=g.R) ..
lemma estimates (a:ℝ) :
    ((Grow 2 (g.ofReal a) 1))∧(g.ofReal a=0∨(Grow 2 1 (g.ofReal a))) :=
  EmbedStd.estimates (K:=g.R) a
end St
open EmbedStd (up)
variable {x y:K} {a b:ℝ}
def HasSt (x:K) (a:ℝ):Prop:=(AlmostEq 2 x (up a))
lemma HasSt.bdd (h:HasSt x a):(Grow 2 x 1):=by exact AlmostEq.grow (AlmostEq.symm h) (EmbedStd.bounded _)
lemma bdd_by_real (h:(Grow 2 x 1)):∃ a, |x| ≤ up a:=by
  obtain ⟨n,h⟩:=h
  exact ⟨2^n,by rw [EmbedStd.pow,EmbedStd.ofNat];simpa using h⟩
lemma tiny_of_le_real (h:∀ a:ℝ,0<a → |x| ≤ up a):(Much 2 x 1):=by
  rintro ⟨n,hn⟩
  have t:=h (1/2/2^n) (by positivity)
  rw [EmbedStd.div,EmbedStd.div,EmbedStd.one,EmbedStd.pow,EmbedStd.ofNat] at t
  have z:=(le_div_iff₀' (by positivity:(0:K)<2^n)).mp t
  have r:(1:K)≤2^n * |x| := by simpa using hn
  exact (by norm_num:¬(1:K)≤1/2) (r.trans z)
def sts (x:K):ℝ:=sSup {a | up a≤x}
lemma has_sts (h:(Grow 2 x 1)):HasSt x (sts x):=by
  let S:Set ℝ:={a | up a≤x}
  obtain ⟨a,ha⟩:=bdd_by_real h
  have se:S.Nonempty:=by
    refine ⟨-a, ?_⟩
    change up (-a)≤_
    rw [EmbedStd.neg]
    exact (abs_le.mp ha).1
  have sb:BddAbove S:=⟨a,fun b hb=>(EmbedStd.le ..).mp
    (le_trans (by exact hb) (abs_le.mp ha).2)⟩
  apply tiny_of_le_real
  intro e he
  have bot:up (sts x - e)≤x:=by
    obtain ⟨b,bm,bw⟩:=exists_lt_of_lt_csSup se (sub_lt_self (sts x) he)
    exact ((EmbedStd.le ..).mpr bw.le).trans bm
  have top:x≤up (sts x+e):=by
    by_contra! q
    exact (lt_add_of_pos_right (sts x) he).not_ge (le_csSup sb q.le)
  rw [EmbedStd.add] at top
  rw [EmbedStd.sub] at bot
  rw [abs_le];constructor <;> linarith only [top,bot]
namespace HasSt
lemma eq (h:HasSt x a) (k:HasSt y b):a=b↔(AlmostEq 2 x y):=by
  rw [← EmbedStd.eq (K:=K), ← EmbedStd.gap]
  exact AlmostEq.moveEq h k
lemma le (h:HasSt x a) (k:HasSt y b):a≤b↔(AlmostLE 2 x y):=by
  rw [← EmbedStd.le (K:=K)]
  have he:(up a:K)≤up b↔AlmostLE 2 (up a:K) (up b) :=
    AlmostEq.gapLe (fun ne t=>ne ((EmbedStd.gap a b).mp t))
  exact he.trans (AlmostEq.moveLe h k)
lemma lt (h:HasSt x a) (k:HasSt y b):a<b ↔ ¬ (AlmostLE 2 y x):=by
  rw [← k.le h,not_le]
lemma unique (h:HasSt x a) (k:HasSt x b):a=b:=(h.eq k).mpr (.refl _)
lemma sts_eq (h:HasSt x a):sts x=a:=(has_sts h.bdd).unique h
lemma of_up (a:ℝ):HasSt (up a:K) a:=AlmostEq.refl _
lemma ofReal (g:Scale) (a:ℝ):HasSt (g.ofReal a) a:=of_up (K:=g.R) _
lemma of_std (a:ℝ):HasSt (std a) a:=of_up (K:=(fixed ℝ)) _
lemma of_approx (h:HasSt x a) (k:(AlmostEq 2 y x)):HasSt y a:=k.trans h
lemma zero:HasSt (0:K) (0):=by
  rw [HasSt,EmbedStd.zero]
  exact AlmostEq.refl _
lemma one:HasSt (1:K) (1):=by
  rw [HasSt,EmbedStd.one]
  exact AlmostEq.refl _
lemma ofNat (n:ℕ) [n.AtLeastTwo]:HasSt (ofNat(n):K) (ofNat(n)):=by
  rw [HasSt,EmbedStd.ofNat]
  exact AlmostEq.refl _
lemma natCast (n:ℕ):HasSt (↑n:K) (↑n):=by
  rw [HasSt,EmbedStd.natCast]
  exact AlmostEq.refl _
lemma intCast (n:ℤ):HasSt (↑n:K) (↑n):=by
  rw [HasSt,EmbedStd.intCast]
  exact AlmostEq.refl _
lemma ratCast (n:ℚ):HasSt (↑n:K) (↑n):=by
  rw [HasSt,EmbedStd.ratCast]
  exact AlmostEq.refl _
lemma neg (h:HasSt x a):HasSt (-x) (-a):=by
  rw [HasSt,EmbedStd.neg]
  exact AlmostEq.congrNeg h
lemma abs (h:HasSt x a):HasSt (|x|) (|a|):=by
  rw [HasSt,EmbedStd.abs]
  exact AlmostEq.congrAbs h
lemma add (h:HasSt x a) (k:HasSt y b):HasSt (x+y) (a+b):=by
  rw [HasSt,EmbedStd.add]
  exact AlmostEq.add h k
lemma mul (h:HasSt x a) (k:HasSt y b):HasSt (x*y) (a*b):=by
  rw [HasSt,EmbedStd.mul]
  exact AlmostEq.mul h k h.bdd k.bdd
lemma sub (h:HasSt x a) (k:HasSt y b):HasSt (x-y) (a-b):=by
  rw [HasSt,EmbedStd.sub]
  exact AlmostEq.congrSub h k
lemma pow (h:HasSt x a) (n:ℕ):HasSt (x^n) (a^n):=by
  rw [HasSt,EmbedStd.pow]
  exact AlmostEq.pow h h.bdd n
lemma min (h:HasSt x a) (k:HasSt y b):HasSt (min x y) (min a b):=by
  rw [HasSt,EmbedStd.min]
  exact AlmostEq.congrMin h k
lemma max (h:HasSt x a) (k:HasSt y b):HasSt (max x y) (max a b):=by
  rw [HasSt,EmbedStd.max]
  exact AlmostEq.congrMax h k
lemma inv (h:HasSt x a) (ha:a≠0):HasSt x⁻¹ a⁻¹:=by
  have k:=(h.eq zero).not.mp ha
  rw [HasSt,EmbedStd.inv]
  have hx:x≠0:=by intro he;apply k;exact AlmostEq.fromEq he
  have hy:(up a:K)≠0:=by intro he;apply k;exact AlmostEq.trans h (AlmostEq.fromEq he)
  rw [AlmostEq,inv_sub_inv hx hy]
  have t:¬ Much 2 x 1:=by
    intro ht;apply k;unfold AlmostEq;rw [sub_zero];exact ht
  have b:=EmbedStd.bounded (K:=K) a⁻¹
  rw [EmbedStd.inv] at b
  rw [div_eq_mul_inv,mul_inv_rev]
  exact Much.mul_bounded (AlmostEq.symm h) (b.mulOne (Grow.invNotTiny t))
lemma div (h:HasSt x a) (k:HasSt y b) (hb:b≠0):HasSt (x/y) (a/b):=by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv hb)
lemma val {g:Scale} {z:g.R}:HasSt z.val a↔HasSt z a:=Iff.rfl
end HasSt
lemma sts_val {g:Scale} (z:g.R):sts z.val=sts z:=rfl
end OAI.NumberTheory.RankCircuits.NSA
end
