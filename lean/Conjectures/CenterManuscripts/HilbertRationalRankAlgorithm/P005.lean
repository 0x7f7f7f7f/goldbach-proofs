import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P004
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
open Filter ShelfModel Transfer Transfer.Prog
variable {I:Obj.{u}}
def ISections (A:I→Obj.{v}):Obj:=DArr (opack A)
variable {A:I→Obj.{v}}
def evalSec [Testable I] (x:ISections A) (h:Legal A) (i:I):A i :=
  itransport _ _ (opack_apply h i)
    (deval (B:=opack A) x i)
def Dyn.type (x:Dyn.{v}):Obj.{v} :=
  readType ((_:PUnit.{1})×(GermKit.D.{v})) (fun ρ=>ρ.2.type) (push _ _ Dyn.{v} empty x)
set_option maxHeartbeats 1500000 in
lemma rep_dyn {j:Stage}
    {x:Dyn.{v}} {ax:(i:Sample)→GermKit.D.{v}} (hx:Rep j x ax) :
    Rep j (Dyn.type x) (fun i=>(ax i).type) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hx)
@[simp] theorem Dyn.type_ibox {B:Obj} (x:B):type (ibox x)=B:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy B
  obtain ⟨r,_,hx⟩:=h.exists_rep x
  exact (rep_dyn (rep_ibox (h.reidx r) hx)).unique (h.reidx r)
lemma Legal.boxed {x:∀ i,A i} (hx:Legal x):Legal (fun i=>ibox (x i)) :=
  legal_fun fun _ _ hi=>plot_ibox (hx.map hi)
lemma legal_dyn_type:Legal (@Dyn.type.{v}) :=
  legal_fun fun W _ h=>plot_readType _ _ (plot_push _ _ (legal_auto empty W) h)
lemma Legal.family {x:∀ i,A i} (hx:Legal x):Legal A:=by
  have t:Legal (fun i=>Dyn.type (ibox (x i))) :=
    legal_fun fun _ _ h=>legal_dyn_type.map (hx.boxed.map h)
  simpa using t
lemma tr_dyn {j:Stage} {a:Sample→Type u} (hi:Rep j I a)
    {A:Arr I (fixed (Type v))} {b:∀ i,a i→Type v} (hb:Rep j A b)
    {f:Arr I Dyn.{v}} {F:∀ i,a i→GermKit.D.{v}} (hf:Rep j f F) :
    Tr j (∀ i,Dyn.type (f i)=A i) (fun i=>∀ l,(F i l).type=b i l):=by
  apply tr_all _ _ _ _ hi
  intro i r X hx
  exact (rep_dyn (rep_ieval (hi.reidx r) (rep_std _ GermKit.D.{v}) (hf.reidx r) hx)).eq_iff
    (rep_ieval (hi.reidx r) (rep_std _ (Type v)) (hb.reidx r) hx)
def Dyn.unpack (A:Arr I (fixed (Type v))) (f:Arr I Dyn.{v}) (h:∀ i,Dyn.type (f i)=A i):DArr A :=
  Prog.read { ρ:((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(ρ.1.2→GermKit.D.{v})) // ∀ l,(ρ.2 l).type=ρ.1.2 l } (fun ρ=>(l:ρ.1.1.1.2)→ρ.1.1.2 l) (fun ρ=>fun l=>cast (ρ.2 l) (ρ.1.2 l).val) (assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(ρ.1.2→GermKit.D.{v})) (fun ρ=>∀ l,(ρ.2 l).type=ρ.1.2 l) (∀ i,Dyn.type (f i)=A i) (push _ _ (Arr I Dyn.{v}) (push _ _ (Arr I (fixed (Type v))) (push _ _ (fixed (Type u)) empty I) A) f) h) (DArr A) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_arr hI (rep_std j (Type v))).exists_rep A
    obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage GermKit.D.{v})).exists_rep f
    obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((tr_dyn ((hI.reidx r1).reidx r2) (hA.reidx r2) hf).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(ρ.1.2→GermKit.D.{v})) (fun ρ=>∀ l,(ρ.2 l).type=ρ.1.2 l) (∀ i,Dyn.type (f i)=A i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hf.reidx r3))) (rep_darr (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_unpack {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {A:Arr I (fixed (Type v))} {aA:(i:Sample)→(aI i)→Type v} (hA:Rep j A aA)
    {f:Arr I Dyn.{v}} {af:(i:Sample)→(aI i)→GermKit.D.{v}} (hf:Rep j f af)
    (h:∀ i,Dyn.type (f i)=A i) (ah:∀ i, ∀ l,((af i) l).type=(aA i) l) :
    Rep j (Dyn.unpack A f h) (fun i=>fun l=>cast ((ah i) l) ((af i) l).val) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(ρ.1.2→GermKit.D.{v})) (fun ρ=>∀ l,(ρ.2 l).type=ρ.1.2 l) (∀ i,Dyn.type (f i)=A i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hA) hf))
lemma Dyn.unpack_apply (A:Arr I (fixed (Type v))) (f:Arr I Dyn.{v})
    (h:∀ i,Dyn.type (f i)=A i) (i:I):ibox (unpack A f h i)=f i:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_arr hI (rep_std j (Type v))).exists_rep A
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage GermKit.D.{v})).exists_rep f
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep i
  obtain ⟨r4,_,ah⟩:=reindex_of_eventually ((tr_dyn (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3) (hf.reidx r3)).mp h)
  have hI:=((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hA:=(((hA.reidx r2).reidx r3).reidx r4)
  have hf:=((hf.reidx r3).reidx r4)
  have hk:=(hk.reidx r4)
  apply ((rep_ibox (rep_ieval hI (rep_std _ (Type v)) hA hk)
    (rep_deval hI hA (rep_unpack hI hA hf h ah) hk)).eq_iff
      (rep_ieval hI (rep_std _ GermKit.D.{v}) hf hk)).mpr
  have e (x:GermKit.D.{v}) (T:Type v) (h:x.type=T):GermKit.D.mk T (cast h x.val)=x:=by
    subst T;rfl
  exact Eventually.of_forall fun j=>e _ _ (ah j _)
@[simp] theorem ibox_itransport (A B:Obj) (h:A=B) (x:A) :
    ibox (itransport _ _ h x)=ibox x:=by subst B;rw [itransport_eq]
variable [Testable I]
def packSec (x:∀ i,A i) (hx:Legal x):ISections A :=
  Dyn.unpack (opack A) (opack fun i=>ibox (x i)) fun i=>by
    rw [opack_apply hx.boxed,opack_apply hx.family,Dyn.type_ibox]
@[simp] theorem eval_pack_sec (x:∀ i,A i) (hx:Legal x) (h:Legal A) (i:I) :
    evalSec (packSec x hx) h i=x i:=by
  apply ibox_inj
  unfold evalSec packSec
  rw [ibox_itransport,Dyn.unpack_apply,opack_apply hx.boxed]
lemma evalSec_ext (h:Legal A) {x y:ISections A}
    (e:∀ i,evalSec x h i=evalSec y h i):x=y:=by
  refine darr_ext (B:=opack A) fun i=>ibox_inj ?_
  simpa [evalSec] using congrArg ibox (e i)
lemma Legal.sections {x:∀ i,A i} (hx:Legal x) :
    ∃ y:ISections A, ∃ h,x=evalSec y h :=
  ⟨packSec x hx,hx.family,funext fun _=>(eval_pack_sec ..).symm⟩
lemma plot_deval {W:Probe} {B:W→Obj.{u}} {C:∀ i,Arr (B i) (fixed (Type v))}
    {x:∀ i,DArr (C i)} {k:∀ i,B i} (hb:Plot B) (hc:Plot C) (hx:Plot x)
    (hk:Plot k):Plot (fun i=>deval (x i) (k i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty W) hb) hc) hx) hk)
lemma plot_dyn_unpack {W:Probe} {B:W→Obj.{u}} {C:∀ i,Arr (B i) (fixed (Type v))}
    {f:∀ i,Arr (B i) Dyn.{v}} {h:∀ i k,Dyn.type (f i k)=C i k}
    (hb:Plot B) (hc:Plot C) (hf:Plot f) :
    Plot (fun i=>Dyn.unpack (C i) (f i) (h i)) :=
  plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) hb) hc) hf))
set_option maxHeartbeats 1500000 in
lemma legal_evalSec:Legal (@evalSec.{u,v}):=by
  apply legal_fun
  intro W B hb
  apply plot_fun
  intro T r C hc
  apply plot_fun
  intro X s d _
  have h:=(hb.reindex r).reindex s
  have:∀ i,Testable (B (r (s i))):=d
  have ho:=plot_opack h (legal_auto (fixed (Type v)) X) (hc.reindex s)
  apply plot_fun
  intro Y t x hx
  apply plot_fun
  intro Z q H _
  apply plot_fun
  intro U l k hk
  have hd:=plot_deval ((((h.reindex t).reindex q).reindex l))
    (((ho.reindex t).reindex q).reindex l) ((hx.reindex q).reindex l) hk
  have e:∀ i,ieval (opack (C (s (t (q (l i)))))) (k i)=C (s (t (q (l i)))) (k i) :=
    fun i=>opack_apply (H (l i)) _
  have eq:∀ (W:Probe) (A B:W→Obj.{v}) (x:∀ i,A i) (e:∀ i,A i=B i),
      Plot x→Plot (fun i=>itransport _ _ (e i) (x i)):=by
    intro W A B x e a
    obtain rfl:=funext e
    simpa [itransport_eq]
  exact eq _ _ _ _ e hd
set_option maxHeartbeats 1500000 in
lemma legal_packSec:Legal (@packSec.{u,v}):=by
  apply legal_fun
  intro W B hb
  apply plot_fun
  intro T r C hc
  apply plot_fun
  intro X s d _
  have h:=(hb.reindex r).reindex s
  have:∀ i,Testable (B (r (s i))):=d
  have ho:=plot_opack h (legal_auto (fixed (Type v)) X) (hc.reindex s)
  apply plot_fun
  intro Y t x hx
  have:∀ i,Testable (B (r (s (t i)))):=fun _=>d _
  have hu:=plot_opack (h.reindex t) (legal_auto Dyn.{v} Y)
    (f:=fun i j=>ibox (x i j)) (plot_fun fun _ e _ hk=>plot_ibox ((hx.reindex e).app hk))
  apply plot_fun
  intro Z q H _
  exact plot_dyn_unpack ((h.reindex t).reindex q) ((ho.reindex t).reindex q) (hu.reindex q)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
structure Knobs where
  Wire:Type 1
  Arr:Wire→Wire→Type
  ar:NSA.Obj.{0}→Prop
  [wireLaw:Law Wire (internalSpace Dyn.{1})]
  [arrLaw:∀ A B,Law (Arr A B) (internalSpace Dyn.{0})]
  [allWire:AllLegal Wire]
  [allArr:∀ A B,AllLegal (Arr A B)]
  [group:∀ A B,AddCommGroup (Arr A B)]
  prodCore:Wire→Wire→Wire
  idCore:∀ A,Arr A A
  compCore:∀ {A B D},Arr B D→Arr A B→Arr A D
  pairCore:∀ {A B D},Arr D A→Arr D B→Arr D (prodCore A B)
  fstCore:∀ A B,Arr (prodCore A B) A
  sndCore:∀ A B,Arr (prodCore A B) B
  inlCore:∀ A B,Arr A (prodCore A B)
  inrCore:∀ A B,Arr B (prodCore A B)
  piCore:∀ {I:NSA.Obj.{0}},(I→Wire)→Wire
  tupleCore:∀ {A} {I:NSA.Obj.{0}} {W:I→Wire},(∀ i,Arr A (W i))→Arr A (piCore W)
  evalCore:∀ {I:NSA.Obj.{0}} (W:I→Wire) (i:I),Arr (piCore W) (W i)
  diagCore:∀ (I:NSA.Obj.{0}) (A:Wire),Arr A (piCore (fun _:I=>A))
  singleCore:∀ {I:NSA.Obj.{0}} (W:I→Wire) (i:I),Arr (W i) (piCore W)
  subtotalCore:∀ {I:NSA.Obj.{0}} (A:Wire),IPred I→Arr (piCore (fun _:I=>A)) A
namespace Knobs
instance (K:Knobs):Law K.Wire (internalSpace Dyn.{1}):=K.wireLaw
instance (K:Knobs) (A B:K.Wire):Law (K.Arr A B) (internalSpace Dyn.{0}):=K.arrLaw A B
instance (K:Knobs):AllLegal K.Wire:=K.allWire
instance (K:Knobs) (A B:K.Wire):AllLegal (K.Arr A B):=K.allArr A B
instance (K:Knobs) (A B:K.Wire):AddCommGroup (K.Arr A B):=K.group A B
class Ar (K:Knobs) (I:NSA.Obj.{0}):Prop where
  size:K.ar I
variable {K:Knobs} {A B D E:K.Wire} {I:NSA.Obj.{0}}
def prod:K.Wire→K.Wire→K.Wire :=
  @prodCore K
def id:∀ A,K.Arr A A :=
  @idCore K
def Arr.comp:∀ {A B D},K.Arr B D→K.Arr A B→K.Arr A D :=
  @compCore K
def Arr.pair:∀ {A B D},K.Arr D A→K.Arr D B→K.Arr D (prod A B) :=
  @pairCore K
def fst:∀ A B,K.Arr (prod A B) A :=
  @fstCore K
def snd:∀ A B,K.Arr (prod A B) B :=
  @sndCore K
def inl:∀ A B,K.Arr A (prod A B) :=
  @inlCore K
def inr:∀ A B,K.Arr B (prod A B) :=
  @inrCore K
def pi:∀ {I:NSA.Obj.{0}},(I→K.Wire)→K.Wire :=
  @piCore K
def tuple:∀ {A} {I:NSA.Obj.{0}} {W:I→K.Wire},(∀ i,K.Arr A (W i))→K.Arr A (pi W) :=
  @tupleCore K
def eval:∀ {I:NSA.Obj.{0}} (W:I→K.Wire) (i:I),K.Arr (pi W) (W i) :=
  @evalCore K
def diag:∀ (I:NSA.Obj.{0}) (A:K.Wire),K.Arr A (pi (fun _:I=>A)) :=
  @diagCore K
def single:∀ {I:NSA.Obj.{0}} (W:I→K.Wire) (i:I),K.Arr (W i) (pi W) :=
  @singleCore K
def subtotal:∀ {I:NSA.Obj.{0}} (A:K.Wire),IPred I→K.Arr (pi (fun _:I=>A)) A :=
  @subtotalCore K
def Arr.prod (f:K.Arr A B) (g:K.Arr D E) :
    K.Arr (prod A D) (prod B E) :=
  (f.comp (fst _ _)).pair (g.comp (snd _ _))
def swap (A B:K.Wire):K.Arr (prod A B) (prod B A) :=
  (snd _ _).pair (fst _ _)
def add (A:K.Wire):K.Arr (prod A A) A:=fst _ _+snd _ _
def sub (A:K.Wire):K.Arr (prod A A) A:=fst _ _ - snd _ _
def block {W Z:I→K.Wire} (f:∀ i,K.Arr (W i) (Z i)) :
    K.Arr (pi W) (pi Z) :=
  tuple (fun i=>(f i).comp (eval W i))
def codiag (I:NSA.Obj.{0}) (A:K.Wire) :
    K.Arr (pi (fun _:I=>A)) A :=
  subtotal A IPred.fullP
class Coherent (K:Knobs):Prop where
  legal_zero:Legal (fun A B=>(0:K.Arr A B))
  legal_hadd:Legal (fun A B (f g:K.Arr A B)=>f+g)
  legal_neg:Legal (fun A B (f:K.Arr A B) => -f)
  legal_hsub:Legal (fun A B (f g:K.Arr A B)=>f-g)
  legal_prod:Legal (@prod K)
  legal_id:Legal (@id K)
  legal_comp:Legal (@Arr.comp K)
  legal_pair:Legal (@Arr.pair K)
  legal_fst:Legal (@fst K)
  legal_snd:Legal (@snd K)
  legal_inl:Legal (@inl K)
  legal_inr:Legal (@inr K)
  legal_pi:Legal (fun I [K.Ar I] => @pi K I)
  legal_tuple:Legal (fun A I [K.Ar I] => @tuple K A I)
  legal_eval:Legal (fun I [K.Ar I] => @eval K I)
  legal_diag:Legal (fun I [K.Ar I] => @diag K I)
  legal_single:Legal (fun I [K.Ar I] => @single K I)
  legal_subtotal:Legal (fun I [K.Ar I] => @subtotal K I)
  fst_inl (A B:K.Wire):(fst A B).comp (inl ..)=id A
  fst_inr (A B:K.Wire):(fst A B).comp (inr ..)=0
  snd_inl (A B:K.Wire):(snd A B).comp (inl ..)=0
  snd_inr (A B:K.Wire):(snd A B).comp (inr ..)=id B
  sum_id (A B:K.Wire) :
    (inl A B).comp (fst ..)+(inr A B).comp (snd ..)=id _
  fst_pair {A B D:K.Wire} (f:K.Arr D A) (g:K.Arr D B):(fst ..).comp (f.pair g)=f
  snd_pair {A B D:K.Wire} (f:K.Arr D A) (g:K.Arr D B):(snd ..).comp (f.pair g)=g
  eval_diag {I:NSA.Obj.{0}} [K.Ar I] (A:K.Wire) (i:I) :
    (eval (fun _=>A) i).comp (diag _ _)=id A
  subtotal_empty {I:NSA.Obj.{0}} [K.Ar I] {A:K.Wire} :
    subtotal (I:=I) A IPred.emptyP=0
  subtotal_plus {I:NSA.Obj.{0}} [K.Ar I] (A:K.Wire) {p:IPred I} {i:I} (hi:i∉p) :
    subtotal A (IPred.plus i p)=eval (fun _=>A) i+subtotal A p
  eval_tuple {I:NSA.Obj.{0}} [K.Ar I] {A:K.Wire} {W:I→K.Wire} {f:∀ i,K.Arr A (W i)} {i:I}
      (hW:Legal W) (hf:Legal f) :
    (eval W i).comp (tuple f)=f i
  eval_single_self {I:NSA.Obj.{0}} [K.Ar I] {W:I→K.Wire} {i:I} (hW:Legal W) :
    (eval W i).comp (single W i)=id _
  eval_single_of_ne {I:NSA.Obj.{0}} [K.Ar I] {W:I→K.Wire} {i j:I} (h:j≠i) (hW:Legal W) :
    (eval W j).comp (single W i)=0
  codiag_single {I:NSA.Obj.{0}} [K.Ar I] (A:K.Wire) (i:I) :
    (codiag I A).comp (single (fun _=>A) i)=id _
  comp_codiag {I:NSA.Obj.{0}} [K.Ar I] {A B:K.Wire} (f:K.Arr A B) :
    f.comp (codiag I A)=(codiag I B).comp (block (fun _=>f))
variable [K.Coherent]
set_option maxHeartbeats 1500000 in
lemma legal_Arr_prod:Legal (@Arr.prod K):=by
  exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Plot.app (Plot.app (Coherent.legal_fst J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) ‹Plot x_5›) (Plot.app (Plot.app (Coherent.legal_snd J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
set_option maxHeartbeats 1500000 in
lemma legal_swap:Legal (@swap K):=by
  exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Coherent.legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Coherent.legal_snd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Coherent.legal_fst J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
set_option maxHeartbeats 1500000 in
lemma legal_add:Legal (@add K):=by
  exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hadd J) (Plot.app (Plot.app (Coherent.legal_prod J) ‹Plot x›) ‹Plot x›)) ‹Plot x›) (Plot.app (Plot.app (Coherent.legal_fst J) ‹Plot x›) ‹Plot x›)) (Plot.app (Plot.app (Coherent.legal_snd J) ‹Plot x›) ‹Plot x›)
set_option maxHeartbeats 1500000 in
lemma legal_sub:Legal (@sub K):=by
  exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hsub J) (Plot.app (Plot.app (Coherent.legal_prod J) ‹Plot x›) ‹Plot x›)) ‹Plot x›) (Plot.app (Plot.app (Coherent.legal_fst J) ‹Plot x›) ‹Plot x›)) (Plot.app (Plot.app (Coherent.legal_snd J) ‹Plot x›) ‹Plot x›)
set_option maxHeartbeats 1500000 in
lemma legal_block:Legal (fun I [K.Ar I] => @block K I):=by
  exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_tuple J_4) (Plot.app (Plot.app (Plot.app (Coherent.legal_pi J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Plot.app (Coherent.legal_pi J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_eval J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) ‹Plot x_5›))
set_option maxHeartbeats 1500000 in
lemma legal_codiag:Legal (fun I [K.Ar I] => @codiag K I):=by
  exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_subtotal J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i=>x_1 (ieval r_1 i))) ‹Plot x_2›) (Transfer.Prog.plot_read ((_:PUnit.{1})×Type) (fun ρ=>ρ.2→Prop) (fun ρ x=>True) (Transfer.Prog.plot_push PUnit.{1} (fun ρ=>Type) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
end Knobs
structure Sig (G:Scale) extends Knobs where
  [coherent:toKnobs.Coherent]
  arity {I:NSA.Obj.{0}} [G.Small I]:toKnobs.Ar I
variable {G:Scale}
instance instSigCoherent (K:Sig G):K.toKnobs.Coherent:=K.coherent
instance instSigArity (K:Sig G) {I:NSA.Obj.{0}}
    [NSA.Scale.Small G I]:K.toKnobs.Ar I:=K.arity
end OAI.NumberTheory.RankCircuits.HX
end
section
section
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
structure StdWire where
  G:Type
  [group:AddCommGroup G]
namespace StdWire
instance:CoeSort StdWire Type:=⟨G⟩
instance (A:StdWire):AddCommGroup A:=A.group
abbrev hom (A B:StdWire):StdWire:=⟨A →+ B⟩
abbrev prod (A B:StdWire):StdWire:=⟨A×B⟩
abbrev pi {I:Type} (A:I→StdWire):StdWire:=⟨∀ i,A i⟩
end StdWire
abbrev Wire:=Hy StdWire
namespace Wire
def G (A:Wire):NSA.Obj.{0}:=Lift.map StdWire.G A
instance:CoeSort Wire Type:=⟨fun A=>A.G⟩
lemma rep_G {j:Stage} {A:Wire} {a:Sample→StdWire} (h:Rep j A a) :
    Rep j (G A) (fun i=>(a i).G):=Lift.rep_map StdWire.G h
lemma legal_G:Legal G:=legal_fun fun _ _ h=>Lift.plot_map _ h
def wzero (A:Wire):A :=
  Prog.read ((_:PUnit.{1})×(StdWire)) (fun ρ=>ρ.2) (fun ρ=>(0:ρ.2)) (push _ _ (fixed StdWire) empty A) (G A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) (rep_G hA))
set_option maxHeartbeats 1500000 in
lemma rep_wzero {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA) :
    Rep j (wzero A) (fun i=>(0:(aA i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA)
def wadd {A:Wire} (x y:A):A :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(StdWire)))×(ρ.2)))×(ρ.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2+ρ.2) (push _ _ (G A) (push _ _ (G A) (push _ _ (fixed StdWire) empty A) x) y) (G A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
    obtain ⟨r2,ay,hy⟩:=(rep_G (hA.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_G ((hA.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_wadd {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {x:G A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax)
    {y:G A} {ay:(i:Sample)→(aA i)} (hy:Rep j y ay) :
    Rep j (wadd x y) (fun i=>(ax i)+(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hx) hy)
def wneg {A:Wire} (x:A):A :=
  Prog.read ((ρ:((_:PUnit.{1})×(StdWire)))×(ρ.2)) (fun ρ=>ρ.1.2) (fun ρ => -ρ.2) (push _ _ (G A) (push _ _ (fixed StdWire) empty A) x) (G A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hA.reidx r1)) hx) (rep_G (hA.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_wneg {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {x:G A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (wneg x) (fun i => -(ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hx)
def wsub {A:Wire} (x y:A):A :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(StdWire)))×(ρ.2)))×(ρ.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 - ρ.2) (push _ _ (G A) (push _ _ (G A) (push _ _ (fixed StdWire) empty A) x) y) (G A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
    obtain ⟨r2,ay,hy⟩:=(rep_G (hA.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_G ((hA.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_wsub {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {x:G A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax)
    {y:G A} {ay:(i:Sample)→(aA i)} (hy:Rep j y ay) :
    Rep j (wsub x y) (fun i=>(ax i) - (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hx) hy)
instance instZero (A:Wire):Zero A:=⟨wzero A⟩
instance instAdd (A:Wire):Add A:=⟨wadd⟩
instance instNeg (A:Wire):Neg A:=⟨wneg⟩
instance instSub (A:Wire):Sub A:=⟨wsub⟩
instance (A:Wire):AddCommGroup A :=
  { nsmul:=nsmulRec
  , zsmul:=zsmulRec
  , sub_eq_add_neg:=by
      intro x y
      obtain ⟨j,aA,hA⟩:=exists_rep_hy A
      obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
      obtain ⟨r2,ay,hy⟩:=(rep_G (hA.reidx r1)).exists_rep y
      have hA:=((hA.reidx r1).reidx r2)
      have hx:=(hx.reidx r2)
      exact ((rep_wsub hA hx hy).eq_iff (rep_wadd hA hx (rep_wneg hA hy))).mpr (Eventually.of_forall fun _=>sub_eq_add_neg _ _)
  , zero_add:=by
      intro x
      obtain ⟨j,aA,hA⟩:=exists_rep_hy A
      obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
      have hA:=(hA.reidx r1)
      exact ((rep_wadd hA (rep_wzero hA) hx).eq_iff (hx)).mpr (Eventually.of_forall fun _=>zero_add _)
  , add_zero:=by
      intro x
      obtain ⟨j,aA,hA⟩:=exists_rep_hy A
      obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
      have hA:=(hA.reidx r1)
      exact ((rep_wadd hA hx (rep_wzero hA)).eq_iff (hx)).mpr (Eventually.of_forall fun _=>add_zero _)
  , add_assoc:=by
      intro x y z
      obtain ⟨j,aA,hA⟩:=exists_rep_hy A
      obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
      obtain ⟨r2,ay,hy⟩:=(rep_G (hA.reidx r1)).exists_rep y
      obtain ⟨r3,az,hz⟩:=(rep_G ((hA.reidx r1).reidx r2)).exists_rep z
      have hA:=(((hA.reidx r1).reidx r2).reidx r3)
      have hx:=((hx.reidx r2).reidx r3)
      have hy:=(hy.reidx r3)
      exact ((rep_wadd hA (rep_wadd hA hx hy) hz).eq_iff (rep_wadd hA hx (rep_wadd hA hy hz))).mpr (Eventually.of_forall fun _=>add_assoc _ _ _)
  , add_comm:=by
      intro x y
      obtain ⟨j,aA,hA⟩:=exists_rep_hy A
      obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
      obtain ⟨r2,ay,hy⟩:=(rep_G (hA.reidx r1)).exists_rep y
      have hA:=((hA.reidx r1).reidx r2)
      have hx:=(hx.reidx r2)
      exact ((rep_wadd hA hx hy).eq_iff (rep_wadd hA hy hx)).mpr (Eventually.of_forall fun _=>add_comm _ _)
  , neg_add_cancel:=by
      intro x
      obtain ⟨j,aA,hA⟩:=exists_rep_hy A
      obtain ⟨r1,ax,hx⟩:=(rep_G hA).exists_rep x
      have hA:=(hA.reidx r1)
      exact ((rep_wadd hA (rep_wneg hA hx) hx).eq_iff (rep_wzero hA)).mpr (Eventually.of_forall fun _=>neg_add_cancel _)
  }
def functionWire (A B:Wire):Wire:=Lift.map₂ StdWire.hom A B
def prodW (A B:Wire):Wire:=Lift.map₂ StdWire.prod A B
abbrev Arr (A B:Wire):Type:=functionWire A B
lemma rep_arrW {j:Stage} {A B:Wire} {a b:Sample→StdWire}
    (ha:Rep j A a) (hb:Rep j B b) :
    Rep j (G (functionWire A B)) (fun i=>a i →+ b i) :=
  rep_G (Lift.rep_map₂ StdWire.hom ha hb)
lemma rep_prodW {j:Stage} {A B:Wire} {a b:Sample→StdWire}
    (ha:Rep j A a) (hb:Rep j B b) :
    Rep j (prodW A B) (fun i=>(a i).prod (b i)) :=
  Lift.rep_map₂ StdWire.prod ha hb
end Wire
variable {A B D:Wire} {I:NSA.Obj.{0}} {W Z:I→Wire}
namespace Wire
namespace Arr
def apply (f:Wire.Arr A B) (x:A):B :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(StdWire)))×(StdWire)))×(ρ.1.2 →+ ρ.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (push _ _ (G A) (push _ _ (G (functionWire A B)) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) f) x) (G B) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    obtain ⟨r2,af,hf⟩:=(rep_arrW (hA.reidx r1) hB).exists_rep f
    obtain ⟨r3,ax,hx⟩:=(rep_G ((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hf.reidx r3)) hx) (rep_G ((hB.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_apply {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB)
    {f:G (functionWire A B)} {af:(i:Sample)→(aA i) →+ (aB i)} (hf:Rep j f af)
    {x:G A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (apply f x) (fun i=>(af i) (ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB) hf) hx)
instance:CoeFun ((Wire.Arr A B)) (fun _=>A→B):=⟨apply⟩
end Arr
def stdEval {I:Type} (A:I→StdWire)
    (i:I) (B:StdWire):StdWire.pi A →+ B:=by
  classical
  exact if h:A i=B then h ▸ Pi.evalAddMonoidHom (fun j=>(A j).G) i else 0
@[simp] theorem stdEval_self {I:Type} (A:I→StdWire)
    (i:I):stdEval A i (A i)=Pi.evalAddMonoidHom (fun j=>(A j).G) i:=by
  simp [stdEval]
section std
open Classical
variable {J:Type} (Z:StdWire)
def stdSubtotal (p:J→Prop):(J→Z) →+ Z :=
  if _:Finite J then
    letI:=Fintype.ofFinite J
    ∑ j with p j,Pi.evalAddMonoidHom _ j
  else 0
@[simp] theorem stdSubtotal_apply [Fintype J] (p:J→Prop) (x:J→Z) :
    stdSubtotal Z p x = ∑ j with p j,x j:=by
  rw [stdSubtotal,dite_eq_left (by infer_instance)]
  rw [Subsingleton.elim (Fintype.ofFinite J) (inferInstance:Fintype J)]
  simp
end std
open Classical in
def stdTuple {I:Type} (A:StdWire) (W:I→StdWire)
    (f:I→GermKit.D):A →+ StdWire.pi W :=
  AddMonoidHom.pi fun i =>
    if h:(f i).type=(A →+ W i) then cast h (f i).val else 0
@[simp] theorem stdTuple_box {I:Type} (A:StdWire) (W:I→StdWire)
    (f:∀ i,A →+ W i) :
    stdTuple A W (fun i=>⟨_,f i⟩)=AddMonoidHom.pi f:=by
  simp [stdTuple]
open Classical in
def stdSingle {I:Type} (W:I→StdWire) (i:I) (A:StdWire):A →+ StdWire.pi W :=
  if h:W i=A then h ▸ AddMonoidHom.single (fun i=>(W i).G) i else 0
open Classical in
@[simp] theorem stdSingle_self {I:Type} (W:I→StdWire) (i:I) :
    stdSingle W i (W i)=AddMonoidHom.single (fun i=>(W i).G) i:=by
  simp [stdSingle]
def idW (A:Wire):Wire.Arr A A :=
  Prog.read ((_:PUnit.{1})×(StdWire)) (fun ρ=>ρ.2 →+ ρ.2) (fun ρ=>AddMonoidHom.id ρ.2) (push _ _ (fixed StdWire) empty A) (G (functionWire A A)) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) (rep_arrW hA hA))
set_option maxHeartbeats 1500000 in
lemma rep_idW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA) :
    Rep j (idW A) (fun i=>AddMonoidHom.id (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA)
def fstW (A B:Wire):Wire.Arr (prodW A B) A :=
  Prog.read ((_:((_:PUnit.{1})×(StdWire)))×(StdWire)) (fun ρ=>StdWire.prod ρ.1.2 ρ.2 →+ ρ.1.2) (fun ρ=>AddMonoidHom.fst ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) (G (functionWire (prodW A B) A)) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hA.reidx r1)) hB) (rep_arrW (rep_prodW (hA.reidx r1) hB) (hA.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_fstW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB) :
    Rep j (fstW A B) (fun i=>AddMonoidHom.fst (aA i) (aB i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB)
def sndW (A B:Wire):Wire.Arr (prodW A B) B :=
  Prog.read ((_:((_:PUnit.{1})×(StdWire)))×(StdWire)) (fun ρ=>StdWire.prod ρ.1.2 ρ.2 →+ ρ.2) (fun ρ=>AddMonoidHom.snd ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) (G (functionWire (prodW A B) B)) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hA.reidx r1)) hB) (rep_arrW (rep_prodW (hA.reidx r1) hB) hB))
set_option maxHeartbeats 1500000 in
lemma rep_sndW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB) :
    Rep j (sndW A B) (fun i=>AddMonoidHom.snd (aA i) (aB i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB)
def inlW (A B:Wire):Wire.Arr A (prodW A B) :=
  Prog.read ((_:((_:PUnit.{1})×(StdWire)))×(StdWire)) (fun ρ=>ρ.1.2 →+ StdWire.prod ρ.1.2 ρ.2) (fun ρ=>AddMonoidHom.inl ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) (G (functionWire A (prodW A B))) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hA.reidx r1)) hB) (rep_arrW (hA.reidx r1) (rep_prodW (hA.reidx r1) hB)))
set_option maxHeartbeats 1500000 in
lemma rep_inlW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB) :
    Rep j (inlW A B) (fun i=>AddMonoidHom.inl (aA i) (aB i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB)
def inrW (A B:Wire):Wire.Arr B (prodW A B) :=
  Prog.read ((_:((_:PUnit.{1})×(StdWire)))×(StdWire)) (fun ρ=>ρ.2 →+ StdWire.prod ρ.1.2 ρ.2) (fun ρ=>AddMonoidHom.inr ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) (G (functionWire B (prodW A B))) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hA.reidx r1)) hB) (rep_arrW hB (rep_prodW (hA.reidx r1) hB)))
set_option maxHeartbeats 1500000 in
lemma rep_inrW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB) :
    Rep j (inrW A B) (fun i=>AddMonoidHom.inr (aA i) (aB i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB)
def compW {A B D:Wire} (g:Wire.Arr B D) (f:Wire.Arr A B):Wire.Arr A D :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StdWire)))×(StdWire)))×(StdWire)))×(ρ.1.2 →+ ρ.2)))×(ρ.1.1.1.2 →+ ρ.1.1.2)) (fun ρ=>ρ.1.1.1.1.2 →+ ρ.1.1.2) (fun ρ=>ρ.1.2.comp ρ.2) (push _ _ (G (functionWire A B)) (push _ _ (G (functionWire B D)) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) D) g) f) (G (functionWire A D)) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    obtain ⟨r2,aD,hD⟩:=(rep_std r1.stage StdWire).exists_rep D
    obtain ⟨r3,ag,hg⟩:=(rep_arrW (hB.reidx r2) hD).exists_rep g
    obtain ⟨r4,af,hf⟩:=(rep_arrW (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hA.reidx r1).reidx r2).reidx r3).reidx r4)) (((hB.reidx r2).reidx r3).reidx r4)) ((hD.reidx r3).reidx r4)) (hg.reidx r4)) hf) (rep_arrW ((((hA.reidx r1).reidx r2).reidx r3).reidx r4) ((hD.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_compW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB)
    {D:Hy StdWire} {aD:(i:Sample)→StdWire} (hD:Rep j D aD)
    {g:G (functionWire B D)} {ag:(i:Sample)→(aB i) →+ (aD i)} (hg:Rep j g ag)
    {f:G (functionWire A B)} {af:(i:Sample)→(aA i) →+ (aB i)} (hf:Rep j f af) :
    Rep j (compW g f) (fun i=>(ag i).comp (af i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB) hD) hg) hf)
def pairW {A B D:Wire} (f:Wire.Arr D A) (g:Wire.Arr D B):Wire.Arr D (prodW A B) :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StdWire)))×(StdWire)))×(StdWire)))×(ρ.2 →+ ρ.1.1.2)))×(ρ.1.2 →+ ρ.1.1.2)) (fun ρ=>ρ.1.1.2 →+ StdWire.prod ρ.1.1.1.1.2 ρ.1.1.1.2) (fun ρ=>ρ.1.2.prod ρ.2) (push _ _ (G (functionWire D B)) (push _ _ (G (functionWire D A)) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) (push _ _ (fixed StdWire) empty A) B) D) f) g) (G (functionWire D (prodW A B))) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
    obtain ⟨r2,aD,hD⟩:=(rep_std r1.stage StdWire).exists_rep D
    obtain ⟨r3,af,hf⟩:=(rep_arrW hD ((hA.reidx r1).reidx r2)).exists_rep f
    obtain ⟨r4,ag,hg⟩:=(rep_arrW (hD.reidx r3) ((hB.reidx r2).reidx r3)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hA.reidx r1).reidx r2).reidx r3).reidx r4)) (((hB.reidx r2).reidx r3).reidx r4)) ((hD.reidx r3).reidx r4)) (hf.reidx r4)) hg) (rep_arrW ((hD.reidx r3).reidx r4) (rep_prodW ((((hA.reidx r1).reidx r2).reidx r3).reidx r4) (((hB.reidx r2).reidx r3).reidx r4))))
set_option maxHeartbeats 1500000 in
lemma rep_pairW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {B:Hy StdWire} {aB:(i:Sample)→StdWire} (hB:Rep j B aB)
    {D:Hy StdWire} {aD:(i:Sample)→StdWire} (hD:Rep j D aD)
    {f:G (functionWire D A)} {af:(i:Sample)→(aD i) →+ (aA i)} (hf:Rep j f af)
    {g:G (functionWire D B)} {ag:(i:Sample)→(aD i) →+ (aB i)} (hg:Rep j g ag) :
    Rep j (pairW f g) (fun i=>(af i).prod (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hB) hD) hf) hg)
def piW {I:NSA.Obj.{0}} (w:NSA.Arr I (fixed StdWire)):Wire :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type 0)))×(ρ.2→StdWire)) (fun ρ=>StdWire) (fun ρ=>StdWire.pi ρ.2) (push _ _ (NSA.Arr I (fixed StdWire)) (push _ _ (fixed (Type 0)) empty I) w) (fixed StdWire) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aw,hw⟩:=(rep_arr hI (rep_std j StdWire)).exists_rep w
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hw) (rep_std r1.stage StdWire))
set_option maxHeartbeats 1500000 in
lemma rep_piW {j:Stage}
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {w:NSA.Arr I (fixed StdWire)} {aw:(i:Sample)→(aI i)→StdWire} (hw:Rep j w aw) :
    Rep j (piW w) (fun i=>StdWire.pi (aw i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hw)
def evW {I:NSA.Obj.{0}} (w:NSA.Arr I (fixed StdWire)) (k:I) (A:Wire):Wire.Arr (piW w) A :=
  Prog.read ((_:((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(ρ.2→StdWire)))×(ρ.1.2)))×(StdWire)) (fun ρ=>StdWire.pi ρ.1.1.2 →+ ρ.2) (fun ρ=>stdEval ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ I (push _ _ (NSA.Arr I (fixed StdWire)) (push _ _ (fixed (Type 0)) empty I) w) k) A) (G (functionWire (piW w) A)) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aw,hw⟩:=(rep_arr hI (rep_std j StdWire)).exists_rep w
    obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep k
    obtain ⟨r3,aA,hA⟩:=(rep_std r2.stage StdWire).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hw.reidx r2).reidx r3)) (hk.reidx r3)) hA) (rep_arrW (rep_piW (((hI.reidx r1).reidx r2).reidx r3) ((hw.reidx r2).reidx r3)) hA))
set_option maxHeartbeats 1500000 in
lemma rep_evW {j:Stage}
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {w:NSA.Arr I (fixed StdWire)} {aw:(i:Sample)→(aI i)→StdWire} (hw:Rep j w aw)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak)
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA) :
    Rep j (evW w k A) (fun i=>stdEval (aw i) (ak i) (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hw) hk) hA)
def singW {I:NSA.Obj.{0}} (w:NSA.Arr I (fixed StdWire)) (k:I) (A:Wire):Wire.Arr A (piW w) :=
  Prog.read ((_:((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(ρ.2→StdWire)))×(ρ.1.2)))×(StdWire)) (fun ρ=>ρ.2 →+ StdWire.pi ρ.1.1.2) (fun ρ=>stdSingle ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ I (push _ _ (NSA.Arr I (fixed StdWire)) (push _ _ (fixed (Type 0)) empty I) w) k) A) (G (functionWire A (piW w))) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aw,hw⟩:=(rep_arr hI (rep_std j StdWire)).exists_rep w
    obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep k
    obtain ⟨r3,aA,hA⟩:=(rep_std r2.stage StdWire).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hw.reidx r2).reidx r3)) (hk.reidx r3)) hA) (rep_arrW hA (rep_piW (((hI.reidx r1).reidx r2).reidx r3) ((hw.reidx r2).reidx r3))))
set_option maxHeartbeats 1500000 in
lemma rep_singW {j:Stage}
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {w:NSA.Arr I (fixed StdWire)} {aw:(i:Sample)→(aI i)→StdWire} (hw:Rep j w aw)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak)
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA) :
    Rep j (singW w k A) (fun i=>stdSingle (aw i) (ak i) (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hw) hk) hA)
def tupW (A:Wire) {I:NSA.Obj.{0}} (w:NSA.Arr I (fixed StdWire)) (f:NSA.Arr I Dyn.{0}):Wire.Arr A (piW w) :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(StdWire)))×(Type 0)))×(ρ.2→StdWire)))×(ρ.1.2→GermKit.D.{0})) (fun ρ=>ρ.1.1.1.2 →+ StdWire.pi ρ.1.2) (fun ρ=>stdTuple ρ.1.1.1.2 ρ.1.2 ρ.2) (push _ _ (NSA.Arr I Dyn.{0}) (push _ _ (NSA.Arr I (fixed StdWire)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StdWire) empty A) I) w) f) (G (functionWire A (piW w))) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aI,hI⟩:=(rep_std j (Type 0)).exists_rep I
    obtain ⟨r2,aw,hw⟩:=(rep_arr hI (rep_std r1.stage StdWire)).exists_rep w
    obtain ⟨r3,af,hf⟩:=(rep_arr (hI.reidx r2) (rep_std r2.stage GermKit.D.{0})).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hw.reidx r3)) hf) (rep_arrW (((hA.reidx r1).reidx r2).reidx r3) (rep_piW ((hI.reidx r2).reidx r3) (hw.reidx r3))))
set_option maxHeartbeats 1500000 in
lemma rep_tupW {j:Stage}
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {w:NSA.Arr I (fixed StdWire)} {aw:(i:Sample)→(aI i)→StdWire} (hw:Rep j w aw)
    {f:NSA.Arr I Dyn.{0}} {af:(i:Sample)→(aI i)→GermKit.D.{0}} (hf:Rep j f af) :
    Rep j (tupW A w f) (fun i=>stdTuple (aA i) (aw i) (af i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hA) hI) hw) hf)
def fixedW (I:NSA.Obj.{0}) (A:Wire):=piW (opack fun _:I=>A)
lemma rep_fixedW {j:Stage} {I:NSA.Obj.{0}} {i:Sample→Type} (hi:Rep j I i)
    {A:Wire} {a:Sample→StdWire} (ha:Rep j A a) :
    Rep j (fixedW I A) (fun n=>StdWire.pi fun _:i n=>a n) :=
  rep_piW hi (opack_rep _ _ _ _ _ _ hi (rep_std _ StdWire) (fun _ r _ _=>ha.reidx r))
def stdDiag (I:Type) (A:StdWire):A →+ StdWire.pi (fun _:I=>A) where
  toFun x _:=x
  map_zero':=rfl
  map_add' _ _:=rfl
def diagW (I:NSA.Obj.{0}) (A:Wire):Wire.Arr A (fixedW I A) :=
  Prog.read ((_:((_:PUnit.{1})×(Type 0)))×(StdWire)) (fun ρ=>ρ.2 →+ StdWire.pi (fun _:ρ.1.2=>ρ.2)) (fun ρ=>stdDiag ρ.1.2 ρ.2) (push _ _ (fixed StdWire) (push _ _ (fixed (Type 0)) empty I) A) (G (functionWire A (fixedW I A))) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hA) (rep_arrW hA (rep_fixedW (hI.reidx r1) hA)))
set_option maxHeartbeats 1500000 in
lemma rep_diagW {j:Stage}
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA) :
    Rep j (diagW I A) (fun i=>stdDiag (aI i) (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hA)
def subtotalW {I:NSA.Obj.{0}} (A:Wire) (p:IPred I):Wire.Arr (fixedW I A) A :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type 0)))×(StdWire)))×(ρ.1.2→Prop)) (fun ρ=>StdWire.pi (fun _:ρ.1.1.2=>ρ.1.2) →+ ρ.1.2) (fun ρ=>stdSubtotal ρ.1.2 ρ.2) (push _ _ (IPred I) (push _ _ (fixed StdWire) (push _ _ (fixed (Type 0)) empty I) A) p) (G (functionWire (fixedW I A) A)) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
    obtain ⟨r2,ap,hp⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep p
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hA.reidx r2)) hp) (rep_arrW (rep_fixedW ((hI.reidx r1).reidx r2) (hA.reidx r2)) (hA.reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_subtotalW {j:Stage}
    {I:Obj.{0}} {aI:(i:Sample)→Type 0} (hI:Rep j I aI)
    {A:Hy StdWire} {aA:(i:Sample)→StdWire} (hA:Rep j A aA)
    {p:IPred I} {ap:(i:Sample)→(aI i)→Prop} (hp:Rep j p ap) :
    Rep j (subtotalW A p) (fun i=>stdSubtotal (aA i) (ap i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hA) hp)
end Wire
open Wire in
abbrev ordinary:Knobs where
  Wire:=Wire
  Arr:=Wire.Arr
  ar:=Testable
  prodCore:=prodW
  idCore:=idW
  fstCore:=fstW
  sndCore:=sndW
  inlCore:=inlW
  inrCore:=inrW
  compCore:=compW
  pairCore:=pairW
  piCore W:=piW (opack W)
  evalCore W i:=evW (opack W) i (W i)
  diagCore:=diagW
  tupleCore {A _ W} f:=tupW A (opack W) (opack fun i=>ibox (f i))
  singleCore W i:=singW (opack W) i (W i)
  subtotalCore A p:=subtotalW A p
abbrev Wire.prod (A B:Wire):Wire := @Knobs.prod ordinary A B
namespace Wire
abbrev id (A:Wire):(Wire.Arr A A) := @Knobs.id ordinary A
abbrev fst (A B:Wire):(Wire.Arr (Wire.prod A B) A) := @Knobs.fst ordinary A B
abbrev snd (A B:Wire):(Wire.Arr (Wire.prod A B) B) := @Knobs.snd ordinary A B
abbrev inl (A B:Wire):(Wire.Arr A (Wire.prod A B)) := @Knobs.inl ordinary A B
abbrev inr (A B:Wire):(Wire.Arr B (Wire.prod A B)) := @Knobs.inr ordinary A B
abbrev swap (A B:Wire):(Wire.Arr (Wire.prod A B) (Wire.prod B A)) := @Knobs.swap ordinary A B
abbrev add (A:Wire):(Wire.Arr (Wire.prod A A) A) := @Knobs.add ordinary A
abbrev sub (A:Wire):(Wire.Arr (Wire.prod A A) A) := @Knobs.sub ordinary A
namespace Arr
abbrev comp (g:(Wire.Arr B D)) (f:(Wire.Arr A B)):(Wire.Arr A D) := @Knobs.Arr.comp ordinary _ _ _ g f
abbrev pair (f:(Wire.Arr D A)) (g:(Wire.Arr D B)):(Wire.Arr D (Wire.prod A B)) := @Knobs.Arr.pair ordinary _ _ _ f g
abbrev prod {E:Wire} (f:(Wire.Arr A B)) (g:(Wire.Arr D E)) :
    (Wire.Arr (Wire.prod A D) (Wire.prod B E)) := @Knobs.Arr.prod ordinary _ _ _ _ f g
end Arr
abbrev pi (A:I→Wire):Wire := @Knobs.pi ordinary _ A
abbrev eval (A:I→Wire) (i:I):Wire.Arr (pi A) (A i) := @Knobs.eval ordinary _ A i
abbrev diag (I:NSA.Obj.{0}) (A:Wire) :
    Wire.Arr A (pi fun _:I=>A) := @Knobs.diag ordinary I A
abbrev subtotal (A:Wire) (p:IPred I) :
    Wire.Arr (pi fun _:I=>A) A := @Knobs.subtotal ordinary _ A p
abbrev codiag (I:NSA.Obj.{0}) (A:Wire) :
    Wire.Arr (pi fun _:I=>A) A := @Knobs.codiag ordinary I A
abbrev tuple (f:∀ i,Wire.Arr A (W i)):Wire.Arr A (pi W) := @Knobs.tuple ordinary _ _ _ f
abbrev block (f:∀ i,Wire.Arr (W i) (Z i)):Wire.Arr (pi W) (pi Z) := @Knobs.block ordinary _ _ _ f
abbrev single (W:I→Wire) (i:I):Wire.Arr (W i) (pi W) := @Knobs.single ordinary _ W i
lemma legal_zero:Legal (fun A:Wire=>(0:A)) :=
  legal_fun fun W1 a1 h1 =>
  plot_read _ _ _ (plot_push _ _ (legal_auto empty W1) h1)
lemma legal_hadd:Legal (fun (A:Wire) (x y:A)=>x+y) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W3) ((h1.reindex r2).reindex r3)) (h2.reindex r3)) h3)
lemma legal_neg:Legal (fun (A:Wire) (x:A) => -x) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W2) (h1.reindex r2)) h2)
lemma legal_hsub:Legal (fun (A:Wire) (x y:A)=>x-y) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W3) ((h1.reindex r2).reindex r3)) (h2.reindex r3)) h3)
lemma legal_functionWire:Legal (@functionWire) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  Lift.plot_map₂ StdWire.hom (h1.reindex r2) h2
lemma legal_prod:Legal (@prod) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  Lift.plot_map₂ StdWire.prod (h1.reindex r2) h2
lemma legal_id:Legal (@id) :=
  legal_fun fun W1 a1 h1 =>
  plot_read _ _ _ (plot_push _ _ (legal_auto empty W1) h1)
lemma legal_fst:Legal (@fst) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W2) (h1.reindex r2)) h2)
lemma legal_snd:Legal (@snd) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W2) (h1.reindex r2)) h2)
lemma legal_inl:Legal (@inl) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W2) (h1.reindex r2)) h2)
lemma legal_inr:Legal (@inr) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W2) (h1.reindex r2)) h2)
lemma legal_Arr_apply:Legal (@Arr.apply) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_fun fun W4 r4 a4 h4 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W4) (((h1.reindex r2).reindex r3).reindex r4)) ((h2.reindex r3).reindex r4)) (h3.reindex r4)) h4)
lemma legal_Arr_comp:Legal (@Arr.comp) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_fun fun W4 r4 a4 h4 =>
  plot_fun fun W5 r5 a5 h5 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W5) ((((h1.reindex r2).reindex r3).reindex r4).reindex r5)) (((h2.reindex r3).reindex r4).reindex r5)) ((h3.reindex r4).reindex r5)) (h4.reindex r5)) h5)
lemma legal_Arr_pair:Legal (@Arr.pair) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_fun fun W4 r4 a4 h4 =>
  plot_fun fun W5 r5 a5 h5 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W5) ((((h1.reindex r2).reindex r3).reindex r4).reindex r5)) (((h2.reindex r3).reindex r4).reindex r5)) ((h3.reindex r4).reindex r5)) (h4.reindex r5)) h5)
lemma legal_diag:Legal (@diag) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W2) (h1.reindex r2)) h2)
lemma legal_subtotal:Legal (@subtotal) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W3) ((h1.reindex r2).reindex r3)) (h2.reindex r3)) h3)
lemma legal_add:Legal (@add) :=
  legal_fun fun W1 a1 h1 =>
  (((legal_hadd W1).app (((legal_functionWire W1).app (((legal_prod W1).app h1).app h1)).app h1)).app (((legal_fst W1).app h1).app h1)).app (((legal_snd W1).app h1).app h1)
lemma legal_sub:Legal (@sub) :=
  legal_fun fun W1 a1 h1 =>
  (((legal_hsub W1).app (((legal_functionWire W1).app (((legal_prod W1).app h1).app h1)).app h1)).app (((legal_fst W1).app h1).app h1)).app (((legal_snd W1).app h1).app h1)
lemma legal_swap:Legal (@swap) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  (((((legal_Arr_pair W2).app h2).app (h1.reindex r2)).app (((legal_prod W2).app (h1.reindex r2)).app h2)).app (((legal_snd W2).app (h1.reindex r2)).app h2)).app (((legal_fst W2).app (h1.reindex r2)).app h2)
lemma legal_Arr_prod:Legal (@Arr.prod) :=
  legal_fun fun W1 a1 h1 =>
  plot_fun fun W2 r2 a2 h2 =>
  plot_fun fun W3 r3 a3 h3 =>
  plot_fun fun W4 r4 a4 h4 =>
  plot_fun fun W5 r5 a5 h5 =>
  plot_fun fun W6 r6 a6 h6 =>
  (((((legal_Arr_pair W6).app ((((h2.reindex r3).reindex r4).reindex r5).reindex r6)).app ((h4.reindex r5).reindex r6)).app (((legal_prod W6).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((h3.reindex r4).reindex r5).reindex r6))).app ((((((legal_Arr_comp W6).app (((legal_prod W6).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((h3.reindex r4).reindex r5).reindex r6))).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app ((((h2.reindex r3).reindex r4).reindex r5).reindex r6)).app (h5.reindex r6)).app (((legal_fst W6).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((h3.reindex r4).reindex r5).reindex r6)))).app ((((((legal_Arr_comp W6).app (((legal_prod W6).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((h3.reindex r4).reindex r5).reindex r6))).app (((h3.reindex r4).reindex r5).reindex r6)).app ((h4.reindex r5).reindex r6)).app h6).app (((legal_snd W6).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((h3.reindex r4).reindex r5).reindex r6)))
lemma plot_packedW {T:Probe} {J:T→NSA.Obj.{0}} {f:∀ i,J i→Wire}
    (h:Plot J) (t:∀ i,Testable (J i)) (l:Plot f) :
    Plot (fun i=>opack (f i)) :=
  plot_opack h (legal_auto (fixed StdWire) T) l
lemma legal_pi:Legal (fun (I:NSA.Obj) [Testable I] => @pi I) :=
  legal_fun fun _ _ hi=>plot_fun fun _ r t _=>plot_fun fun V q _ hw =>
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty V) ((hi.reindex r).reindex q))
      (plot_packedW ((hi.reindex r).reindex q) (fun i=>t (q i)) hw))
lemma legal_eval:Legal (fun (I:NSA.Obj) [Testable I] => @eval I) :=
  legal_fun fun _ _ hi=>plot_fun fun _ r t _=>plot_fun fun _ q _ hw =>
    plot_fun fun V s _ hk =>
      plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
        (legal_auto empty V) (((hi.reindex r).reindex q).reindex s))
        ((plot_packedW ((hi.reindex r).reindex q) (fun i=>t (q i)) hw).reindex s))
        hk) ((hw.reindex s).app hk))
lemma legal_single:Legal (fun (I:NSA.Obj) [Testable I] => @single I) :=
  legal_fun fun _ _ hi=>plot_fun fun _ r t _=>plot_fun fun _ q _ hw =>
    plot_fun fun V s _ hk =>
      plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
        (legal_auto empty V) (((hi.reindex r).reindex q).reindex s))
        ((plot_packedW ((hi.reindex r).reindex q) (fun i=>t (q i)) hw).reindex s))
        hk) ((hw.reindex s).app hk))
lemma legal_codiag:Legal (@codiag) :=
  legal_fun fun _ _ hi=>plot_fun fun V r _ ha =>
    ((legal_subtotal.map (hi.reindex r)).app ha).app
      (plot_read _ _ _ (plot_push _ _ (legal_auto empty V) (hi.reindex r)))
lemma legal_tuple:Legal (fun A (I:NSA.Obj) [Testable I] => @tuple A I):=by
  apply legal_fun
  intro T a ha
  apply plot_fun
  intro U r b hb
  apply plot_fun
  intro X s t _
  apply plot_fun
  intro Y q w hw
  apply plot_fun
  intro Z v f hf
  have l:=((hb.reindex s).reindex q).reindex v
  have:∀ i,Testable (b (s (q (v i)))):=fun i=>t _
  have hx:=plot_opack l (legal_auto Dyn.{0} Z)
    (f:=fun i k=>ibox (f i k)) (plot_fun fun _ z _ hk=>plot_ibox ((hf.reindex z).app hk))
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty Z) ((((ha.reindex r).reindex s).reindex q).reindex v)) l)
      (plot_packedW l (fun i=>t (q (v i))) (hw.reindex v))) hx)
lemma legal_block:Legal (fun (I:NSA.Obj) [Testable I] => @block I):=by
  apply legal_fun
  intro T a ha
  apply plot_fun
  intro U s t _
  apply plot_fun
  intro X q w hw
  apply plot_fun
  intro Y r z hz
  apply plot_fun
  intro Z v f hf
  have l:=(((ha.reindex s).reindex q).reindex r).reindex v
  have ht:=plot_proof (fun i=>t (q (r (v i))))
  have a1:=(hw.reindex r).reindex v
  have a2:=hz.reindex v
  have hpi:=((legal_pi.map l).app ht).app a1
  have he:=((legal_eval.map l).app ht).app a1
  refine ((((legal_tuple.map hpi).app l).app ht).app a2).app ?_
  apply plot_fun
  intro D u k hk
  exact ((((legal_Arr_comp.map (hpi.reindex u)).app ((a1.reindex u).app hk)).app
    ((a2.reindex u).app hk)).app ((hf.reindex u).app hk)).app ((he.reindex u).app hk)
lemma rep_fnW {j:Stage} {A B:Wire} {a b:Sample→StdWire}
    (ha:Rep j A a) (hb:Rep j B b) :
    Rep j (functionWire A B) (fun i=>StdWire.hom (a i) (b i)) :=
  Lift.rep_map₂ StdWire.hom ha hb
lemma rep_constOp {j:Stage} {I:NSA.Obj.{0}} {i:Sample→Type} (hi:Rep j I i)
    {A:Wire} {a:Sample→StdWire} (ha:Rep j A a) :
    Rep j (opack fun _:I=>A) (fun n (_:i n)=>a n) :=
  opack_rep _ _ _ _ _ _ hi (rep_std _ StdWire) (fun _ r _ _=>ha.reidx r)
@[simp] theorem eval_diag (A:Wire) (i:I) :
    (eval (fun _=>A) i).comp (diag _ _)=id A:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
  have hI:=((hI.reidx r1).reidx r2)
  have hA:=(hA.reidx r2)
  have e:=rep_evW hI (rep_constOp hI hA) hk hA
  apply ((rep_compW hA (rep_fixedW hI hA) hA e (rep_diagW hI hA)).eq_iff (rep_idW hA)).mpr
  exact Eventually.of_forall fun j=>by
    rw [stdEval_self]
    rfl
@[simp] theorem subtotal_empty [fin:HFinite I] :
    subtotal (I:=I) A IPred.emptyP=0:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
  have hI:=(hI.reidx r1)
  apply ((rep_subtotalW hI hA (IPred.rep_emptyP hI)).eq_iff
    (rep_wzero (rep_fnW (rep_fixedW hI hA) hA))).mpr
  filter_upwards [(rep_finite hI).mp fin.out] with i h
  letI:=Fintype.ofFinite (aI (r1 i))
  apply AddMonoidHom.ext
  intro x
  simp [stdSubtotal_apply]
private lemma stdplus {J:Type} [Finite J] (A:StdWire) (p:J→Prop) (i:J) (hi:¬p i) :
    stdSubtotal A (fun j=>j=i∨p j)=stdEval (fun _:J=>A) i A+stdSubtotal A p:=by
  classical
  letI:=Fintype.ofFinite J
  dsimp [StdWire.pi]
  ext j x
  by_cases hj:j=i
  · subst j;simp [hi]
  · simp [hj,Ne.symm hj]
lemma subtotal_plus [fin:HFinite I] (A:Wire) {p:IPred I} {i:I} (hi:i∉p) :
    subtotal A (IPred.plus i p)=eval (fun _=>A) i+subtotal A p:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
  obtain ⟨r2,ap,hp⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep p
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep i
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hA:=((hA.reidx r2).reidx r3)
  have hp:=(hp.reidx r3)
  have w:=rep_evW hI (rep_constOp hI hA) hk hA
  apply ((rep_subtotalW hI hA (IPred.rep_plus hI hk hp)).eq_iff
    (rep_wadd (rep_fnW (rep_fixedW hI hA) hA) w (rep_subtotalW hI hA hp))).mpr
  filter_upwards [(rep_finite hI).mp fin.out,
    (tr_not _ _ (rep_truth (rep_ieval hI (rep_std _ Prop) hp hk))).mp hi] with j hj he
  exact stdplus _ _ _ he
private lemma stdsingle {J:Type} (W:J→StdWire) (i:J) :
    (stdEval W i (W i)).comp (stdSingle W i (W i))=AddMonoidHom.id _:=by
  classical
  ext;simp
private lemma stdne {J:Type} (W:J→StdWire) (i j:J) (h:j≠i) :
    (stdEval W j (W j)).comp (stdSingle W i (W i))=0:=by
  classical
  ext;simp [h]
lemma eval_single_self [Testable I] {i:I} (hW:Legal W:=by assumption) :
    (eval W i).comp (single W i)=Wire.id _:=by
  obtain ⟨w,rfl⟩:=hW.internal
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aw,hw⟩:=(rep_arr hI (rep_std j StdWire)).exists_rep w
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
  have hI:=((hI.reidx r1).reidx r2)
  have hw:=(hw.reidx r2)
  have e:=rep_ieval hI (rep_std _ StdWire) hw hk
  have u:=rep_compW e (rep_piW hI hw) e (rep_evW hI hw hk e) (rep_singW hI hw hk e)
  change compW (evW (opack fun k=>w k) i (w i)) (singW (opack fun k=>w k) i (w i))=idW _
  rw [opack_arr]
  exact (u.eq_iff (rep_idW e)).mpr (Eventually.of_forall fun _=>stdsingle _ _)
lemma eval_single_of_ne [Testable I] {i j:I} (h:j≠i) (hW:Legal W:=by assumption) :
    (eval W j).comp (single W i)=0:=by
  obtain ⟨w,rfl⟩:=hW.internal
  obtain ⟨stage0,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aw,hw⟩:=(rep_arr hI (rep_std stage0 StdWire)).exists_rep w
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
  obtain ⟨r3,al,hl⟩:=(((hI.reidx r1).reidx r2)).exists_rep j
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hw:=((hw.reidx r2).reidx r3)
  have hk:=(hk.reidx r3)
  have e:=rep_ieval hI (rep_std _ StdWire) hw hk
  have f:=rep_ieval hI (rep_std _ StdWire) hw hl
  have u:=rep_compW e (rep_piW hI hw) f (rep_evW hI hw hl f) (rep_singW hI hw hk e)
  change compW (evW (opack fun k=>w k) j (w j)) (singW (opack fun k=>w k) i (w i))=0
  rw [opack_arr]
  apply (u.eq_iff (rep_wzero (rep_fnW e f))).mpr
  exact ((tr_not _ _ (hl.eq_iff hk)).mp h).mono fun _ hj=>stdne _ _ _ hj
private lemma stdcodiag_single {J:Type} [Finite J] (A:StdWire) (i:J) :
    (stdSubtotal A (fun _:J=>True)).comp (stdSingle (fun _:J=>A) i A)=AddMonoidHom.id A:=by
  classical
  letI:=Fintype.ofFinite J
  ext;simp
lemma codiag_single [fin:HFinite I] (A:Wire) (i:I) :
    (codiag I A).comp (single (fun _=>A) i)=Wire.id _:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
  have hI:=((hI.reidx r1).reidx r2)
  have hA:=(hA.reidx r2)
  have e:=rep_singW hI (rep_constOp hI hA) hk hA
  apply ((rep_compW hA (rep_fixedW hI hA) hA (rep_subtotalW hI hA (IPred.rep_fullP hI)) e).eq_iff
    (rep_idW hA)).mpr
  filter_upwards [(rep_finite hI).mp fin.out] with j hj
  exact stdcodiag_single _ _
private lemma stdTuple_eval {J:Type} (A:StdWire) (W:J→StdWire)
    (f:J→GermKit.D.{0}) (i:J) (h:(f i).type=(A →+ W i)) :
    GermKit.D.mk _ ((stdEval W i (W i)).comp (stdTuple A W f))=f i:=by
  rw [stdEval_self]
  have e:(Pi.evalAddMonoidHom (fun j=>(W j).G) i).comp (stdTuple A W f) =
      (cast h (f i).val:A →+ W i):=by
    ext;simp [stdTuple,h]
  rw [e]
  have t:∀ T (q:(f i).type=T),GermKit.D.mk T (cast q (f i).val)=f i:=by
    rintro _ rfl;rfl
  exact t _ h
set_option maxHeartbeats 2000000 in
lemma eval_tuple [Testable I] {f:∀ i,Wire.Arr A (W i)} {i:I}
    (hW:Legal W:=by assumption) (hf:Legal f:=by assumption) :
    (eval W i).comp (tuple f)=f i:=by
  obtain ⟨w,rfl⟩:=hW.internal
  obtain ⟨b,hb⟩:=(show Legal (fun k=>ibox (f k)) from hf.boxed).internal
  apply ibox_inj
  change ibox (compW (evW (opack fun k=>w k) i (w i))
    (tupW A (opack fun k=>w k) (opack fun k=>ibox (f k))))=ibox (f i)
  rw [hb,opack_arr,opack_arr,congrFun hb i]
  have h:Dyn.type (b i)=G (functionWire A (w i)):=by
    rw [← congrFun hb i,Dyn.type_ibox]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
  obtain ⟨r2,aw,hw⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage StdWire)).exists_rep w
  obtain ⟨r3,ab,hb⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage GermKit.D.{0})).exists_rep b
  obtain ⟨r4,ak,hk⟩:=((((hI.reidx r1).reidx r2).reidx r3)).exists_rep i
  have hI:=((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hA:=(((hA.reidx r2).reidx r3).reidx r4)
  have hw:=((hw.reidx r3).reidx r4)
  have hb:=(hb.reidx r4)
  have hi:=rep_ieval hI (rep_std _ StdWire) hw hk
  have hbi:=rep_ieval hI (rep_std _ GermKit.D.{0}) hb hk
  have e:=rep_compW hA (rep_piW hI hw) hi (rep_evW hI hw hk hi) (rep_tupW hA hI hw hb)
  apply ((rep_ibox (rep_arrW hA hi) e).eq_iff hbi).mpr
  exact (((rep_dyn hbi).eq_iff (rep_arrW hA hi)).mp h).mono fun n t=>stdTuple_eval _ _ _ _ t
lemma eval_block [Testable I] {f:∀ i,Wire.Arr (W i) (Z i)} {i:I}
    (hW:Legal W:=by assumption) (hZ:Legal Z:=by assumption) (hf:Legal f:=by assumption) :
    (eval Z i).comp (block f)=(f i).comp (eval W i):=by
  refine eval_tuple hZ ?_
  have e:Legal (eval W):=((legal_eval.app (legal_auto I)).app (legal_auto (inferInstance:Testable I))).app hW
  exact legal_fun fun P _ u =>
    ((((legal_Arr_comp.map (legal_auto (pi W) P)).app (hW.map u)).app (hZ.map u)).app
      (hf.map u)).app (e.map u)
private lemma stdcomp {J:Type} [Finite J] (A B:StdWire) (f:A →+ B) :
    f.comp (stdSubtotal A (fun _:J=>True)) =
      (stdSubtotal B (fun _:J=>True)).comp
        (stdTuple (StdWire.pi fun _:J=>A) (fun _=>B)
          (fun i=>GermKit.D.mk _ (f.comp (stdEval (fun _:J=>A) i A)))):=by
  classical
  letI:=Fintype.ofFinite J
  rw [stdTuple_box]
  apply AddMonoidHom.ext
  intro x
  simp
set_option maxHeartbeats 2500000 in
lemma comp_codiag [fin:HFinite I] (f:Wire.Arr A B) :
    f.comp (codiag I A)=(codiag I B).comp (block (fun _=>f)):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_std j StdWire).exists_rep A
  obtain ⟨r2,aB,hB⟩:=(rep_std r1.stage StdWire).exists_rep B
  obtain ⟨r3,af,hf⟩:=(rep_arrW (hA.reidx r2) hB).exists_rep f
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hA:=((hA.reidx r2).reidx r3)
  have hB:=(hB.reidx r3)
  have u:=rep_fixedW hI hA
  have v:=rep_fixedW hI hB
  have w:=rep_constOp hI hA
  have t:=IPred.rep_fullP hI
  have e:=rep_compW u hA hB hf (rep_subtotalW hI hA t)
  have q:=opack_rep I Dyn.{0} (fun i=>ibox (f.comp (eval (fun _:I=>A) i))) _ _
    (fun i k=>GermKit.D.mk _ ((af i).comp (stdEval (fun _:aI (r1 (r2 (r3 i)))=>aA (r2 (r3 i))) k
      (aA (r2 (r3 i)))))) hI (rep_std _ GermKit.D.{0}) (by
      intro k l y hy
      have m:=hA.reidx l
      have n:=hB.reidx l
      exact rep_ibox (rep_arrW (u.reidx l) n)
        (rep_compW (u.reidx l) m n (hf.reidx l) (rep_evW (hI.reidx l) (w.reidx l) hy m)))
  apply (e.eq_iff (rep_compW u v hB (rep_subtotalW hI hB t)
    (rep_tupW u hI (rep_constOp hI hB) q))).mpr
  filter_upwards [(rep_finite hI).mp fin.out] with j hj
  exact stdcomp _ _ _
lemma fst_inl (A B:Wire):(fst A B).comp (inl A B)=id A:=by
  obtain ⟨_,_,_,ha,hb⟩:=pair_rep_hy A B
  exact (rep_compW ha (rep_prodW ha hb) ha (rep_fstW ha hb)
    (rep_inlW ha hb)).unique (rep_idW ha)
lemma fst_inr (A B:Wire):(fst A B).comp (inr A B)=0:=by
  obtain ⟨_,_,_,ha,hb⟩:=pair_rep_hy A B
  exact (rep_compW hb (rep_prodW ha hb) ha (rep_fstW ha hb)
    (rep_inrW ha hb)).unique (rep_wzero (rep_fnW hb ha))
lemma snd_inl (A B:Wire):(snd A B).comp (inl A B)=0:=by
  obtain ⟨_,_,_,ha,hb⟩:=pair_rep_hy A B
  exact (rep_compW ha (rep_prodW ha hb) hb (rep_sndW ha hb)
    (rep_inlW ha hb)).unique (rep_wzero (rep_fnW ha hb))
lemma snd_inr (A B:Wire):(snd A B).comp (inr A B)=id B:=by
  obtain ⟨_,_,_,ha,hb⟩:=pair_rep_hy A B
  exact (rep_compW hb (rep_prodW ha hb) hb (rep_sndW ha hb)
    (rep_inrW ha hb)).unique (rep_idW hb)
lemma sum_id (A B:Wire) :
    (inl A B).comp (fst A B)+(inr A B).comp (snd A B)=id _:=by
  obtain ⟨_,_,_,ha,hb⟩:=pair_rep_hy A B
  have p:=rep_prodW ha hb
  have f:=rep_compW p ha p (rep_inlW ha hb) (rep_fstW ha hb)
  have g:=rep_compW p hb p (rep_inrW ha hb) (rep_sndW ha hb)
  apply ((rep_wadd (rep_fnW p p) f g).eq_iff (rep_idW p)).mpr
  exact Eventually.of_forall fun i=>by
    dsimp [StdWire.prod]
    ext <;> simp
lemma fst_pair (f:Wire.Arr D A) (g:Wire.Arr D B) :
    (fst A B).comp (f.pair g)=f:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
  obtain ⟨r2,aD,hD⟩:=(rep_std r1.stage StdWire).exists_rep D
  obtain ⟨r3,af,hf⟩:=(rep_arrW hD ((hA.reidx r1).reidx r2)).exists_rep f
  obtain ⟨r4,ag,hg⟩:=(rep_arrW (hD.reidx r3) ((hB.reidx r2).reidx r3)).exists_rep g
  have hA:=((((hA.reidx r1).reidx r2).reidx r3).reidx r4)
  have hB:=(((hB.reidx r2).reidx r3).reidx r4)
  have hD:=((hD.reidx r3).reidx r4)
  have hf:=(hf.reidx r4)
  exact (rep_compW hD (rep_prodW hA hB) hA (rep_fstW hA hB)
    (rep_pairW hA hB hD hf hg)).unique hf
lemma snd_pair (f:Wire.Arr D A) (g:Wire.Arr D B) :
    (snd A B).comp (f.pair g)=g:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j StdWire).exists_rep B
  obtain ⟨r2,aD,hD⟩:=(rep_std r1.stage StdWire).exists_rep D
  obtain ⟨r3,af,hf⟩:=(rep_arrW hD ((hA.reidx r1).reidx r2)).exists_rep f
  obtain ⟨r4,ag,hg⟩:=(rep_arrW (hD.reidx r3) ((hB.reidx r2).reidx r3)).exists_rep g
  have hA:=((((hA.reidx r1).reidx r2).reidx r3).reidx r4)
  have hB:=(((hB.reidx r2).reidx r3).reidx r4)
  have hD:=((hD.reidx r3).reidx r4)
  have hf:=(hf.reidx r4)
  exact (rep_compW hD (rep_prodW hA hB) hB (rep_sndW hA hB)
    (rep_pairW hA hB hD hf hg)).unique hg
end Wire
instance {I:NSA.Obj.{0}} [Testable I]:ordinary.Ar I:=⟨inferInstance⟩
private lemma toTest {I:NSA.Obj.{0}} [a:ordinary.Ar I]:Testable I:=a.size
set_option maxHeartbeats 3000000 in
instance:ordinary.Coherent where
  legal_zero :=
    legal_fun fun W1 a1 h1 =>
    plot_fun fun W2 r2 a2 h2 =>
    (Wire.legal_zero W2).app (((Wire.legal_functionWire W2).app (h1.reindex r2)).app h2)
  legal_hadd :=
    legal_fun fun W1 a1 h1 =>
    plot_fun fun W2 r2 a2 h2 =>
    plot_fun fun W3 r3 a3 h3 =>
    plot_fun fun W4 r4 a4 h4 =>
    (((Wire.legal_hadd W4).app (((Wire.legal_functionWire W4).app (((h1.reindex r2).reindex r3).reindex r4)).app ((h2.reindex r3).reindex r4))).app (h3.reindex r4)).app h4
  legal_neg :=
    legal_fun fun W1 a1 h1 =>
    plot_fun fun W2 r2 a2 h2 =>
    plot_fun fun W3 r3 a3 h3 =>
    ((Wire.legal_neg W3).app (((Wire.legal_functionWire W3).app ((h1.reindex r2).reindex r3)).app (h2.reindex r3))).app h3
  legal_hsub :=
    legal_fun fun W1 a1 h1 =>
    plot_fun fun W2 r2 a2 h2 =>
    plot_fun fun W3 r3 a3 h3 =>
    plot_fun fun W4 r4 a4 h4 =>
    (((Wire.legal_hsub W4).app (((Wire.legal_functionWire W4).app (((h1.reindex r2).reindex r3).reindex r4)).app ((h2.reindex r3).reindex r4))).app (h3.reindex r4)).app h4
  legal_prod:=Wire.legal_prod
  legal_id:=Wire.legal_id
  legal_comp:=Wire.legal_Arr_comp
  legal_pair:=Wire.legal_Arr_pair
  legal_fst:=Wire.legal_fst
  legal_snd:=Wire.legal_snd
  legal_inl:=Wire.legal_inl
  legal_inr:=Wire.legal_inr
  legal_pi:=legal_fun fun _ _ hi=>plot_fun fun _ r a _ =>
      (Wire.legal_pi.map (hi.reindex r)).app (plot_proof fun i => @toTest _ (a i))
  legal_tuple:=legal_fun fun _ _ ha=>plot_fun fun _ r _ hi=>plot_fun fun _ q a _ =>
      ((Wire.legal_tuple.map ((ha.reindex r).reindex q)).app (hi.reindex q)).app
        (plot_proof fun i => @toTest _ (a i))
  legal_eval:=legal_fun fun _ _ hi=>plot_fun fun _ r a _ =>
      (Wire.legal_eval.map (hi.reindex r)).app (plot_proof fun i => @toTest _ (a i))
  legal_diag:=legal_fun fun _ _ hi=>plot_fun fun _ r a _ =>
      (Wire.legal_diag.map (hi.reindex r))
  legal_single:=legal_fun fun _ _ hi=>plot_fun fun _ r a _ =>
      (Wire.legal_single.map (hi.reindex r)).app (plot_proof fun i => @toTest _ (a i))
  legal_subtotal:=legal_fun fun _ _ hi=>plot_fun fun _ r a _ =>
      (Wire.legal_subtotal.map (hi.reindex r))
  fst_inl:=Wire.fst_inl
  fst_inr:=Wire.fst_inr
  snd_inl:=Wire.snd_inl
  snd_inr:=Wire.snd_inr
  sum_id:=Wire.sum_id
  fst_pair:=Wire.fst_pair
  snd_pair:=Wire.snd_pair
  eval_diag A i:=Wire.eval_diag A i
  subtotal_empty {_} _ {_} := @Wire.subtotal_empty _ _ (@Testable.finite _ toTest)
  subtotal_plus {_} _ := @Wire.subtotal_plus _ (@Testable.finite _ toTest)
  eval_tuple {_} _ {_ _} := @Wire.eval_tuple _ _ _ toTest
  eval_single_self {_} _ {_} := @Wire.eval_single_self _ _ toTest
  eval_single_of_ne {_} _ {_} := @Wire.eval_single_of_ne _ _ toTest
  codiag_single {_} _ := @Wire.codiag_single _ (@Testable.finite _ toTest)
  comp_codiag {_} _ {_ _} := @Wire.comp_codiag _ _ _ (@Testable.finite _ toTest)
abbrev ordinarySig (G:Scale):Sig G where
  toKnobs:=ordinary
  arity {I} _:=⟨Scale.Small.testable G I⟩
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA HX
structure HX (G:Scale) (kx:Sig G:=ordinarySig G) where
  Pin:Obs G→kx.Wire→Type 1
  [group:∀ s A,AddCommGroup (Pin s A)]
  Zone:kx.Wire→Type 1
  repr:∀ {A} (s:Obs G),Zone A→AddSubgroup (Pin s A)
  length:∀ {A},Zone A→G.R
  act:∀ {s A B},(kx.Arr A B)→Pin s A→Pin s B
  act_add {s A B} (f:kx.Arr A B) (x y:Pin s A) :
    act f (x+y)=act f x+act f y
  act_id {s A} (x:Pin s A) :
    act (Knobs.id A) x=x
  act_comp {s A B D} (g:kx.Arr B D) (f:kx.Arr A B) (x:Pin s A) :
    act (g.comp f) x=act g (act f x)
  act_add_map {s A B} (f g:kx.Arr A B) (x:Pin s A) :
    act (f+g) x=act f x+act g x
  ext {A} (U V:Zone A):repr ⊤ U=repr ⊤ V→U=V
  length_mono {A} (U V:Zone A) :
    repr ⊤ U≤repr ⊤ V→length U≤length V
  detect {A} (s) (U V:Zone A) :
    repr ⊤ U≤repr ⊤ V →
    (repr s V≤repr s U↔s.Vanish (length V - length U))
  botZone:∀ A,Zone A
  imageZone:∀ {A B},Zone A→(kx.Arr A B)→Zone B
  cutZone:∀ {A B},Zone A→(kx.Arr A B)→Zone A
  prodZone:∀ {A B},Zone A→Zone B→Zone (Knobs.prod A B)
  repr_bot (A s):repr s (botZone A) = ⊥
  repr_image {A B} (U:Zone A) (f:kx.Arr A B) {s} (y:Pin s B) :
    y∈repr s (imageZone U f) ↔ ∃ x∈repr s U,act f x=y
  repr_cut {A B} (U:Zone A) (f:kx.Arr A B) {s} (x:Pin s A) :
    x∈repr s (cutZone U f)↔x∈repr s U∧act f x=0
  repr_prod {A B} (U:Zone A) (V:Zone B) {s} (z:Pin s (Knobs.prod A B)) :
    z∈repr s (prodZone U V) ↔
      act (Knobs.fst A B) z∈repr s U∧act (Knobs.snd A B) z∈repr s V
  rank_length {A B} (U:Zone A) (f:kx.Arr A B) :
    length (cutZone U f)+length (imageZone U f)=length U
  pinSpace:Obs G→Space.{2}
  zoneSpace:Space.{2}
  [pinLaw:∀ s A,Law (Pin s A) (pinSpace s)]
  [zoneLaw:∀ A,Law (Zone A) zoneSpace]
  [pinAll:∀ s A,AllLegal (Pin s A)]
  [zoneAll:∀ A,AllLegal (Zone A)]
  legal_zero (s):Legal (fun A=>(0:Pin s A))
  legal_add (s):Legal (fun A (x y:Pin s A)=>x+y)
  legal_act (s):Legal (@act s)
  legal_length:Legal (@length)
  legal_botZone:Legal botZone
  legal_imageZone:Legal (@imageZone)
  legal_cutZone:Legal (@cutZone)
  legal_prodZone:Legal (@prodZone)
  lift_image {s} {I:Probe} {A B:I→kx.Wire} {U:∀ i,Zone (A i)}
      {f:∀ i,kx.Arr (A i) (B i)} {y:∀ i,Pin s (B i)} :
    Legal A→Legal B→Legal U→Legal f→Legal y →
    (∀ i,y i∈repr s (imageZone (U i) (f i))) →
    ∃ x:∀ i,Pin s (A i),Legal x ∧ ∀ i,x i∈repr s (U i)∧act (f i) (x i)=y i
  tuple:∀ {s:Obs G} {I:NSA.Obj.{0}} [s.q.Small I] {A:I→kx.Wire},
    (∀ i,Pin s (A i))→Pin s (Knobs.pi A)
  piZone:∀ {I:NSA.Obj.{0}} [G.Small I] {A:I→kx.Wire},
    (∀ i,Zone (A i))→Zone (Knobs.pi A)
  legal_tuple (s):Legal (@tuple s)
  legal_piZone:Legal (@piZone)
  tuple_eval {s:Obs G} {I:NSA.Obj.{0}} [s.q.Small I] {A:I→kx.Wire} (h:Legal A)
      {x:∀ i,Pin s (A i)} (hx:Legal x) (i:I) :
    act (Knobs.eval A i) (tuple x)=x i
  tuple_ext {s:Obs G} {I:NSA.Obj.{0}} [s.q.Small I] {A:I→kx.Wire} (h:Legal A)
      (x y:Pin s (Knobs.pi A)) :
    (∀ i,act (Knobs.eval A i) x=act (Knobs.eval A i) y)→x=y
  repr_pi {s:Obs G} {I:NSA.Obj.{0}} [s.q.Small I] [G.Small I] {A:I→kx.Wire}
      (h:Legal A) {U:∀ i,Zone (A i)} (hU:Legal U)
      (x:Pin s (Knobs.pi A)) :
    x∈repr s (piZone U) ↔ ∀ i,act (Knobs.eval A i) x∈repr s (U i)
  rplot:∀ {I:NSA.Obj.{3}} {A:I→kx.Wire},(∀ i,Zone (A i))→Prop:=fun _=>True
namespace HX
variable {G:NSA.Scale} {kx:Sig G}
instance instGroup (C:HX G kx) (s:Obs G) (A:kx.Wire):AddCommGroup (C.Pin s A) :=
  C.group s A
instance instPinLaw (C:HX G kx) (s:Obs G) (A:kx.Wire):Law (C.Pin s A) (C.pinSpace s) :=
  C.pinLaw s A
instance instZoneLaw (C:HX G kx) (A:kx.Wire):Law (C.Zone A) C.zoneSpace :=
  C.zoneLaw A
instance instPinAll (C:HX G kx) (s:Obs G) (A:kx.Wire):AllLegal (C.Pin s A) :=
  C.pinAll s A
instance instZoneAll (C:HX G kx) (A:kx.Wire):AllLegal (C.Zone A) :=
  C.zoneAll A
lemma legal_piZone_joint (C:HX G kx):Legal (@C.piZone):=C.legal_piZone
lemma legal_tuple_joint (C:HX G kx) (s:Obs G):Legal (@C.tuple s):=C.legal_tuple s
end HX
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
@[simp] theorem actIdSimp (x:C.Pin s A):C.act (Knobs.id A) x=x:=C.act_id x
@[simp] theorem actCompSimp (g:kx.Arr B D) (f:kx.Arr A B) (x:C.Pin s A) :
    C.act (g.comp f) x=C.act g (C.act f x):=C.act_comp g f x
@[simp] theorem actAddSimp (f:kx.Arr A B) (x y:C.Pin s A) :
    C.act f (x+y)=C.act f x+C.act f y:=C.act_add f x y
@[simp] theorem actAddMapSimp (f g:kx.Arr A B) (x:C.Pin s A) :
    C.act (f+g) x=C.act f x+C.act g x:=C.act_add_map f g x
@[simp] theorem act_zero (f:kx.Arr A B):C.act (s:=s) f 0=0:=by
  simpa using C.act_add f (0:C.Pin s A) 0
@[simp] theorem act_zero_map (x:C.Pin s A):C.act (0:kx.Arr A B) x=0:=by
  simpa using C.act_add_map (0:kx.Arr A B) 0 x
@[simp] theorem act_neg (f:kx.Arr A B) (x:C.Pin s A):C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← act_add,neg_add_cancel,act_zero])
@[simp] theorem act_neg_map (f:kx.Arr A B) (x:C.Pin s A):C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← act_add_map,neg_add_cancel,act_zero_map])
@[simp] theorem act_sub (f:kx.Arr A B) (x y:C.Pin s A) :
    C.act f (x-y)=C.act f x - C.act f y:=by simp [sub_eq_add_neg]
@[simp] theorem act_sub_map (f g:kx.Arr A B) (x:C.Pin s A) :
    C.act (f-g) x=C.act f x - C.act g x:=by simp [sub_eq_add_neg]
lemma legal_neg:Legal (fun A (x:C.Pin s A) => -x):=by
  simpa using show Legal (fun A (x:C.Pin s A)=>C.act (-Knobs.id A) x) from by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_1) (Plot.reindex a r)) (Plot.reindex a r)) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_neg J_1) (Plot.reindex a r)) (Plot.reindex a r)) (Plot.app (Knobs.Coherent.legal_id J_1) (Plot.reindex a r)))) a_1)
lemma legal_sub:Legal (fun A (x y:C.Pin s A)=>x-y):=by
  simp only [sub_eq_add_neg];exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (C.legal_add s J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (legal_neg J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))
namespace Pin
def fst (z:C.Pin s (Knobs.prod A B)):C.Pin s A:=C.act (Knobs.fst ..) z
def snd (z:C.Pin s (Knobs.prod A B)):C.Pin s B:=C.act (Knobs.snd ..) z
def pair (x:C.Pin s A) (y:C.Pin s B):C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl ..) x+C.act (Knobs.inr ..) y
lemma legal_fst:Legal (@fst G kx C s):=by unfold fst;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_2) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2)
lemma legal_snd:Legal (@snd G kx C s):=by unfold snd;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_2) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2)
lemma legal_pair:Legal (@pair G kx C s):=by unfold pair;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (C.legal_add s J_3) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Knobs.Coherent.legal_inl J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.reindex a_2 r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Knobs.Coherent.legal_inr J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) a_3))
variable (x:C.Pin s A) (y:C.Pin s B) (z:C.Pin s (Knobs.prod A B))
@[simp] theorem fst_pair:(x.pair y).fst=x:=by
  unfold pair fst
  rw [act_add, ← act_comp, ← act_comp]
  have h:(Knobs.fst A B).comp (Knobs.inl ..)=Knobs.id A:=Knobs.Coherent.fst_inl _ _
  have g:(Knobs.fst A B).comp (Knobs.inr ..)=0:=Knobs.Coherent.fst_inr _ _
  rw [h,g];simp
@[simp] theorem snd_pair:(x.pair y).snd=y:=by
  unfold pair snd
  rw [act_add, ← act_comp, ← act_comp]
  have h:(Knobs.snd A B).comp (Knobs.inl ..)=0:=Knobs.Coherent.snd_inl _ _
  have g:(Knobs.snd A B).comp (Knobs.inr ..)=Knobs.id B:=Knobs.Coherent.snd_inr _ _
  rw [h,g];simp
@[simp] theorem eta:z.fst.pair z.snd=z:=by
  unfold pair fst snd
  rw [← act_comp, ← act_comp, ← act_add_map]
  suffices (Knobs.inl A B).comp (Knobs.fst ..)+(Knobs.inr A B).comp (Knobs.snd ..) =
      Knobs.id _ from by rw [this,act_id]
  exact Knobs.Coherent.sum_id A B
lemma ext {z z':C.Pin s (Knobs.prod A B)} (h:z.fst=z'.fst) (g:z.snd=z'.snd) :
    z=z':=by
  rw [← z.eta,h,g,eta]
lemma ext_iff {z z':C.Pin s (Knobs.prod A B)} :
    z=z'↔z.fst=z'.fst∧z.snd=z'.snd :=
  ⟨by rintro rfl;exact ⟨rfl,rfl⟩,fun h=>Pin.ext h.1 h.2⟩
@[simp] theorem pair_inj {x x':C.Pin s A} {y y':C.Pin s B} :
    x.pair y=x'.pair y'↔x=x'∧y=y':=by
  rw [Pin.ext_iff];simp
variable (z':C.Pin s (Knobs.prod A B))
@[simp] theorem fst_zero:(0:C.Pin s (Knobs.prod A B)).fst=0:=act_zero _
@[simp] theorem fst_add:(z+z').fst=z.fst+z'.fst:=C.act_add _ _ _
@[simp] theorem fst_neg:(-z).fst = -z.fst:=act_neg _ _
@[simp] theorem fst_sub:(z-z').fst=z.fst - z'.fst:=act_sub _ _ _
@[simp] theorem snd_zero:(0:C.Pin s (Knobs.prod A B)).snd=0:=act_zero _
@[simp] theorem snd_add:(z+z').snd=z.snd+z'.snd:=C.act_add _ _ _
@[simp] theorem snd_neg:(-z).snd = -z.snd:=act_neg _ _
@[simp] theorem snd_sub:(z-z').snd=z.snd - z'.snd:=act_sub _ _ _
@[simp] theorem pair_zero:(0:C.Pin s A).pair (0:C.Pin s B)=0:=by apply Pin.ext <;> simp
@[simp] theorem pair_eq_zero:x.pair y=0↔x=0∧y=0:=by
  rw [Pin.ext_iff];simp
lemma exists_pair {p:C.Pin s (Knobs.prod A B)→Prop} :
    (∃ z,p z) ↔ ∃ x y,p (pair x y) :=
  ⟨fun ⟨z,h⟩=>⟨z.fst,z.snd,by simpa⟩,fun ⟨_,_,h⟩=>⟨_,h⟩⟩
lemma forall_pair {p:C.Pin s (Knobs.prod A B)→Prop} :
    (∀ z,p z) ↔ ∀ x y,p (pair x y) :=
  ⟨fun h _ _=>h _,fun h z=>by simpa using h z.fst z.snd⟩
end Pin
@[simp] theorem act_fst (z:C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.fst ..) z=z.fst:=rfl
@[simp] theorem act_snd (z:C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.snd ..) z=z.snd:=rfl
@[simp] theorem act_pair (f:kx.Arr D A) (g:kx.Arr D B) (x:C.Pin s D) :
    C.act (f.pair g) x=(C.act f x).pair (C.act g x):=by
  have h:(Knobs.fst ..).comp (f.pair g)=f:=Knobs.Coherent.fst_pair _ _
  have k:(Knobs.snd ..).comp (f.pair g)=g:=Knobs.Coherent.snd_pair _ _
  apply Pin.ext
  · rw [Pin.fst_pair, ← act_fst, ← act_comp,h]
  · rw [Pin.snd_pair, ← act_snd, ← act_comp,k]
@[simp] theorem act_prod {E:kx.Wire} (f:kx.Arr A B) (g:kx.Arr D E) (z:C.Pin s (Knobs.prod A D)) :
    C.act (f.prod g) z=(C.act f z.fst).pair (C.act g z.snd):=by
  simp [Knobs.Arr.prod]
@[simp] theorem act_swap (z:C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.swap ..) z=z.snd.pair z.fst:=by
  have:Knobs.swap A B=(Knobs.snd _ _).pair (Knobs.fst _ _):=rfl
  simp [this]
@[simp] theorem act_inl (x:C.Pin s A) :
    C.act (Knobs.inl A B) x=x.pair 0:=by
  simp [Pin.pair]
@[simp] theorem act_inr (y:C.Pin s B) :
    C.act (Knobs.inr A B) y=Pin.pair 0 y:=by
  simp [Pin.pair]
@[simp] theorem act_wireAdd (z:C.Pin s (Knobs.prod A A)) :
    C.act (Knobs.add A) z=z.fst+z.snd:=by simp [Knobs.add]
@[simp] theorem act_wireSub (z:C.Pin s (Knobs.prod A A)) :
    C.act (Knobs.sub A) z=z.fst - z.snd:=by simp [Knobs.sub]
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
namespace Zone
def contains (U:C.Zone A) (x:C.Pin s A):Prop:=x∈C.repr s U
variable (U:C.Zone A) {x y:C.Pin s A}
@[simp] theorem zero_mem:(U).contains ((0:C.Pin s A)):=(C.repr s U).zero_mem
lemma add_mem (hx:(U).contains (x)) (hy:(U).contains (y)):(U).contains (x+y):=(C.repr s U).add_mem hx hy
lemma neg_mem (hx:(U).contains (x)):(U).contains (-x):=(C.repr s U).neg_mem hx
lemma sub_mem (hx:(U).contains (x)) (hy:(U).contains (y)):(U).contains (x - y):=(C.repr s U).sub_mem hx hy
@[simp] theorem neg_mem_iff:(U).contains (-x)↔(U).contains (x):=(C.repr s U).neg_mem_iff
variable {U} {V:C.Zone A}
lemma ext (h:∀ x:C.Pin ⊤ A,(U).contains (x)↔(V).contains (x)):U=V :=
  C.ext U V (SetLike.ext h)
instance:PartialOrder (C.Zone A) where
  le U V:=∀ ⦃s⦄ ⦃x:C.Pin s A⦄, (U).contains (x)→(V).contains (x)
  le_refl _:=fun _ _=>id
  le_trans _ _ _ h g:=fun _ _ x=>g (h x)
  le_antisymm _ _ h g:=ext fun _=>⟨fun x=>h x,fun x=>g x⟩
@[simp] theorem mem_botRaw:(C.botZone A).contains (x)↔x=0:=by
  change x∈C.repr s (C.botZone A)↔_
  simp [C.repr_bot]
instance:OrderBot (C.Zone A) where
  bot:=C.botZone A
  bot_le U:=by
    intro s x hx
    rw [mem_botRaw.mp hx]
    simp
@[simp] theorem mem_bot:((⊥ : C.Zone A)).contains (x)↔x=0:=mem_botRaw
def image (U:C.Zone A) (f:kx.Arr A B):C.Zone B:=C.imageZone U f
def ker (U:C.Zone A) (f:kx.Arr A B):C.Zone A:=C.cutZone U f
def prod (U:C.Zone A) (V:C.Zone B):C.Zone (Knobs.prod A B) :=
  C.prodZone U V
lemma mem_image {f:kx.Arr A B} {y:C.Pin s B} :
    (U.image f).contains (y) ↔ ∃ x,(U).contains (x)∧C.act f x=y:=C.repr_image ..
@[simp] theorem mem_ker {f:kx.Arr A B} :
    (U.ker f).contains (x)↔(U).contains (x)∧C.act f x=0:=C.repr_cut ..
@[simp] theorem mem_prod {V:C.Zone B} {z:C.Pin s (Knobs.prod A B)} :
    (U.prod V).contains (z)↔(U).contains (z.fst)∧(V).contains (z.snd):=C.repr_prod ..
lemma legal_bot:Legal (fun A=>(⊥ : C.Zone A)):=C.legal_botZone
lemma legal_image:Legal (@image G kx C):=C.legal_imageZone
lemma legal_ker:Legal (@ker G kx C):=C.legal_cutZone
lemma legal_prod:Legal (@prod G kx C):=C.legal_prodZone
instance:Min (C.Zone A) :=
  ⟨fun U V=>((U.prod V).ker (Knobs.sub _)).image (Knobs.fst ..)⟩
instance:Max (C.Zone A) :=
  ⟨fun U V=>(U.prod V).image (Knobs.add _)⟩
@[simp] theorem mem_inf:(U⊓V).contains (x)↔(U).contains (x)∧(V).contains (x):=by
  change (((U.prod V).ker (Knobs.sub _)).image (Knobs.fst ..)).contains (x)↔_
  simp [mem_image,Pin.exists_pair,sub_eq_zero]
lemma mem_sup :
    (U⊔V).contains (x) ↔ ∃ y,(U).contains (y) ∧ ∃ z,(V).contains (z)∧y+z=x:=by
  change ((U.prod V).image (Knobs.add _)).contains (x)↔_
  simp [mem_image,Pin.exists_pair,and_assoc]
instance:Lattice (C.Zone A) where
  sup:=(· ⊔ ·)
  inf:=(· ⊓ ·)
  inf_le_left _ _:=fun _ _ h=>(mem_inf.mp h).1
  inf_le_right _ _:=fun _ _ h=>(mem_inf.mp h).2
  le_inf _ _ _ h g:=fun _ _ hx=>mem_inf.mpr ⟨h hx,g hx⟩
  le_sup_left _ V:=fun _ _ hx=>mem_sup.mpr ⟨_,hx,0,V.zero_mem,add_zero _⟩
  le_sup_right U _:=fun _ _ hx=>mem_sup.mpr ⟨0,U.zero_mem,_,hx,zero_add _⟩
  sup_le _ _ W h g:=by
    intro s x hx
    obtain ⟨_,hy,_,hz,rfl⟩:=mem_sup.mp hx
    exact W.add_mem (h hy) (g hz)
lemma legal_inf:Legal (fun A (U V:C.Zone A)=>U⊓V):=by exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_2) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker J_2) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›)) (Plot.app (Knobs.legal_sub J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))
lemma legal_sup:Legal (fun A (U V:C.Zone A)=>U⊔V):=by exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_2) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›)) (Plot.app (Knobs.legal_add J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))
lemma le_iff:U≤V ↔ ∀ ⦃x:C.Pin ⊤ A⦄, (U).contains (x)→(V).contains (x):=by
  refine ⟨fun h _ hx=>h hx,fun h=>inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left,fun hx=>⟨hx,h hx⟩⟩
instance:ObsOrder (C.Zone A) G where
  holds s U V:=∀ ⦃x:C.Pin s A⦄, (U).contains (x)→(V).contains (x)
  holdsTop _ _:=le_iff.symm
  spec _ _ _ h:=fun _ hx=>h hx
  transitive _ _ _ _ h g:=fun _ hx=>g (h hx)
lemma leAt_iff:LeAt s U V ↔ ∀ ⦃x:C.Pin s A⦄, (U).contains (x)→(V).contains (x) := .rfl
lemma eqAt_iff:EqAt s U V ↔ ∀ x:C.Pin s A,(U).contains (x)↔(V).contains (x) :=
  ⟨fun h _=>⟨fun hx=>h.1 hx,fun hx=>h.2 hx⟩,
    fun h=>⟨fun x=>(h x).mp,fun x=>(h x).mpr⟩⟩
lemma eqAt_mem (h:EqAt s U V):(U).contains (x)↔(V).contains (x):=eqAt_iff.mp h x
def dim (U:C.Zone A):G.R:=C.length U
lemma legal_dim:Legal (@dim G kx C):=C.legal_length
def whereIn (U:C.Zone A) (f:kx.Arr A B) (V:C.Zone B):C.Zone A :=
  ((U.prod V).ker (f.comp (Knobs.fst ..) - Knobs.snd _ _)).image (Knobs.fst ..)
lemma legal_whereIn:Legal (@whereIn G kx C):=by unfold whereIn;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hsub J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)))) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4)
  (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3))
@[simp] theorem mem_whereIn {V:C.Zone B} {f:kx.Arr A B} :
    (U.whereIn f V).contains (x)↔(U).contains (x)∧(V).contains (C.act f x):=by
  simp [whereIn,mem_sup,mem_image,Pin.exists_pair,sub_eq_zero]
end Zone
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
namespace Zone
variable {U V:C.Zone A}
def leak (U V:C.Zone A):G.R:=U.dim - (U⊓V).dim
lemma legal_leak:Legal (@leak G kx C):=by unfold leak;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (legal_dim J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_dim J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (legal_inf J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) a_2)))
lemma leAt_iff_vanish:LeAt s U V↔s.Vanish (U.leak V):=by
  have h:U⊓V≤U:=inf_le_left
  refine Iff.trans ?_ (C.detect s _ _ (by intro x hx;exact h hx))
  constructor
  · intro g x hx
    exact mem_inf.mpr ⟨hx,g hx⟩
  · intro g x hx
    exact (mem_inf.mp (g hx)).2
@[simp] theorem leak_eq_zero:U.leak V=0↔U≤V:=by
  rw [← vanish_top, ← leAt_iff_vanish,leAt_top]
lemma dim_mono (h:U≤V):U.dim≤V.dim :=
  C.length_mono _ _ (by intro x hx;exact h hx)
lemma eq_of_le_of_dim_ge (h:U≤V) (d:V.dim≤U.dim):U=V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak,inf_eq_right.mpr h,sub_eq_zero]
    exact le_antisymm d (dim_mono h)))
lemma leak_nonneg (U V:C.Zone A):0≤U.leak V :=
  sub_nonneg.mpr (dim_mono inf_le_left)
lemma dim_ker_add_image (U:C.Zone A) (f:kx.Arr A B) :
    (U.ker f).dim+(U.image f).dim=U.dim :=
  C.rank_length ..
@[simp] theorem image_bot (f:kx.Arr A B):(⊥ : C.Zone A).image f = ⊥ := by
  apply Zone.ext;intro x
  simp [mem_image,mem_sup,eq_comm]
@[simp] theorem ker_bot (f:kx.Arr A B):(⊥ : C.Zone A).ker f = ⊥ := by
  apply Zone.ext;intro x
  simp +contextual
@[simp] theorem dim_bot:(⊥ : C.Zone A).dim=0:=by
  simpa using dim_ker_add_image (⊥ : C.Zone A) (Knobs.id _)
lemma dim_nonneg (U:C.Zone A):0≤U.dim :=
  dim_bot ▸ dim_mono (bot_le (a:=U))
@[simp] theorem dim_eq_zero:U.dim=0↔U = ⊥ :=
  ⟨fun h=>(eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl;exact dim_bot⟩
lemma dim_image_le (U:C.Zone A) (f:kx.Arr A B):(U.image f).dim≤U.dim :=
  (le_add_of_nonneg_left (dim_nonneg _)).trans_eq (dim_ker_add_image U f)
lemma image_le_iff {f:kx.Arr A B} {V:C.Zone B} :
    U.image f≤V ↔ ∀ ⦃x:C.Pin ⊤ A⦄, (U).contains (x)→(V).contains (C.act f x):=by
  simp [le_iff,mem_image,mem_sup]
lemma act_mem_image {x:C.Pin s A} (f:kx.Arr A B) (hx:(U).contains (x)) :
    (U.image f).contains (C.act f x):=mem_image.mpr ⟨_,hx,rfl⟩
lemma image_mono (f:kx.Arr A B) (h:U≤V):U.image f≤V.image f :=
  image_le_iff.mpr fun _ hx=>act_mem_image f (h hx)
lemma dim_image_of_inj {f:kx.Arr A B}
    (h:∀ ⦃x:C.Pin ⊤ A⦄, (U).contains (x)→C.act f x=0→x=0) :
    (U.image f).dim=U.dim:=by
  have g:U.ker f = ⊥ := by
    apply le_antisymm _ bot_le
    rw [le_iff]
    simpa using h
  simpa [g] using dim_ker_add_image U f
lemma dim_eq_of_image (V:C.Zone B) (f:kx.Arr A B)
    (he:U.image f=V)
    (hinj:∀ ⦃x:C.Pin ⊤ A⦄, (U).contains (x)→C.act f x=0→x=0) :
    U.dim=V.dim:=by rw [← he,dim_image_of_inj hinj]
@[simp] theorem exists_mem (U:C.Zone A):∃ x:C.Pin s A,(U).contains (x):=⟨0,U.zero_mem⟩
@[simp] theorem prod_image_fst (U:C.Zone A) (V:C.Zone B) :
    (U.prod V).image (Knobs.fst ..)=U:=by
  apply Zone.ext;intro x
  simp [mem_image,mem_sup,Pin.exists_pair]
@[simp] theorem prod_image_snd (U:C.Zone A) (V:C.Zone B) :
    (U.prod V).image (Knobs.snd ..)=V:=by
  apply Zone.ext;intro x
  simp [mem_image,mem_sup,Pin.exists_pair]
@[simp] theorem dim_prod (U:C.Zone A) (V:C.Zone B) :
    (U.prod V).dim=U.dim+V.dim:=by
  rw [← dim_ker_add_image _ (Knobs.snd ..),prod_image_snd,add_left_inj]
  apply dim_eq_of_image _ (Knobs.fst ..)
  · apply Zone.ext;intro x
    simp [mem_image,mem_sup,Pin.exists_pair]
  · simp +contextual [Pin.forall_pair]
lemma dim_inf_add_sup (U V:C.Zone A) :
    (U⊓V).dim+(U⊔V).dim=U.dim+V.dim:=by
  rw [← dim_prod U V, ← dim_ker_add_image (U.prod V) (Knobs.add _)]
  change _=_+(U⊔V).dim
  rw [add_left_inj]
  symm
  apply dim_eq_of_image _ (Knobs.fst ..)
  · apply Zone.ext;intro x
    simp [mem_image,mem_sup,Pin.exists_pair, ← neg_eq_iff_add_eq_zero]
  · simp +contextual [Pin.forall_pair]
    rintro _ y _ _ h rfl;simpa using h
lemma leak_eq (U V:C.Zone A):U.leak V=(U⊔V).dim - V.dim:=by
  unfold leak
  linarith [dim_inf_add_sup U V]
instance:IsModularLattice (C.Zone A) where
  sup_inf_le_assoc_of_le:=by
    intro U V W h s a ha
    obtain ⟨z,g⟩:=mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩:=mem_sup.mp z
    exact mem_sup.mpr ⟨_,hx,_,mem_inf.mpr ⟨hy,by simpa using W.sub_mem g (h hx)⟩,rfl⟩
lemma dim_whereIn (U:C.Zone A) (f:kx.Arr A B) (V:C.Zone B) :
    (U.whereIn f V).dim=U.dim - (U.image f).leak V:=by
  have im:(U.whereIn f V).image f=U.image f⊓V:=by
    apply Zone.ext;intro x
    simp [mem_image,mem_sup]
    constructor
    · rintro ⟨x,⟨h,k⟩,rfl⟩
      exact ⟨⟨x,h,rfl⟩,k⟩
    · rintro ⟨⟨x,h,rfl⟩,k⟩
      exact ⟨x,⟨h,k⟩,rfl⟩
  have ker:(U.whereIn f V).ker f=U.ker f:=by
    apply Zone.ext;intro x
    simp +contextual
  rw [← dim_ker_add_image _ f,im,ker]
  unfold leak
  linarith [dim_ker_add_image U f]
end Zone
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G}
protected structure Obj (C:HX G kx) where
  wire:kx.Wire
  num:C.Zone wire
  den:C.Zone wire
  le:den≤num
namespace Obj
variable {C:HX G kx} {s:Obs G}
instance:Law C.Obj
    ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)) :=
  Law.pull (β:=(Σ A:kx.Wire,C.Zone A×C.Zone A)) (fun X=>⟨X.wire,X.num,X.den⟩)
instance:AllLegal C.Obj :=
  ⟨fun X I=>⟨legal_all X.wire I,legal_all X.num I,legal_all X.den I⟩⟩
lemma legal_mk:Legal (@Obj.mk G kx C):=by
  refine legal_fun fun T1 A hA =>
    plot_fun fun T2 r2 U hU =>
    plot_fun fun T3 r3 V hV =>
    plot_fun fun I r4 h hh => ?_
  have hA:=(((hA.reindex r2).reindex r3).reindex r4)
  have hU:=((hU.reindex r3).reindex r4)
  have hV:=(hV.reindex r4)
  exact ⟨hA,hU,hV⟩
lemma legal_wire:Legal (@wire G kx C):=legal_fun fun _ _ h=>h.1
lemma legal_num:Legal (@num G kx C):=legal_fun fun _ _ h=>h.2.1
lemma legal_den:Legal (@den G kx C):=legal_fun fun _ _ h=>h.2.2
def El (X:C.Obj) (s:Obs G):Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)
instance (X:C.Obj):AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))
def view (X:C.Obj) (p:C.Pin s X.wire) (h:(X.num).contains (p)):X.El s :=
  QuotientAddGroup.mk (⟨p,h⟩:C.repr s X.num)
variable {X:C.Obj} {p q:C.Pin s X.wire}
lemma El.ind {motive:X.El s→Prop} (x:X.El s)
    (view:∀ p h,motive (X.view p h)):motive x :=
  QuotientAddGroup.induction_on x (fun p=>view p.1 p.2)
@[simp] theorem view_eq {h:(X.num).contains (p)} {k:(X.num).contains (q)} :
    X.view p h=X.view q k↔(X.den).contains (p - q) :=
  QuotientAddGroup.eq_iff_sub_mem
@[simp] theorem view_zero (X:C.Obj) :
    X.view 0 X.num.zero_mem=(0:X.El s):=rfl
@[simp] theorem view_eq_zero {h:(X.num).contains (p)} :
    X.view p h=0↔(X.den).contains (p):=by rw [← view_zero,view_eq,sub_zero]
@[simp] theorem add_view {h:(X.num).contains (p)} {k:(X.num).contains (q)} :
    X.view p h+X.view q k=X.view (p+q) (X.num.add_mem h k):=rfl
@[simp] theorem neg_view {h:(X.num).contains (p)} :
    -X.view p h=X.view (-p) (X.num.neg_mem h):=rfl
@[simp] theorem sub_view {h:(X.num).contains (p)} {k:(X.num).contains (q)} :
    X.view p h - X.view q k=X.view (p-q) (X.num.sub_mem h k):=rfl
lemma exists_view {P:X.El s→Prop} :
    (∃ x,P x) ↔ ∃ p h,P (X.view p h):=by
  constructor
  · rintro ⟨x,H⟩
    induction x using El.ind
    exact ⟨_,_,H⟩
  · exact fun ⟨_,_,H⟩=>⟨_,H⟩
lemma forall_view {P:X.El s→Prop} :
    (∀ x,P x) ↔ ∀ p h,P (X.view p h) :=
  ⟨fun H _ _=>H _,fun H x=>El.ind x H⟩
instance:Law (X.El s) (C.pinSpace s).witness :=
  Law.present (fun p x=>∃ h,x=X.view p h)
lemma legal_view:Legal (@view G kx C s):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 p hp =>
    plot_fun fun I r3 h hh => ?_
  let X:=fun j=>X (r2 (r3 j))
  have hp:=(hp.reindex r3)
  let p:=fun j=>p (r3 j)
  exact (plot_present (fun i p x=>∃ h,x=(X i).view p h) _).mpr
    ⟨p,hp,fun i=>⟨h i,rfl⟩⟩
instance:AllLegal (X.El s):=⟨by
  intro x
  induction x using El.ind
  rename_i hx1 hx2;exact (fun I=>Plot.app (Plot.app (Plot.app (legal_view I) (legal_auto X I)) (legal_auto hx1 I)) (plot_proof fun i=>hx2))⟩
lemma plot_el {I:Probe} {X:I→C.Obj} {x:∀ i,(X i).El s} (hx:Plot x) :
    ∃ p:∀ i,C.Pin s (X i).wire,Plot p ∧
      ∃ h:∀ i,((X i).num).contains (p i),x=fun i=>(X i).view (p i) (h i):=by
  obtain ⟨p,hp,H⟩:=(plot_present (fun i p x=>∃ h,x=(X i).view p h) _).mp hx
  choose h e using H
  exact ⟨p,hp,h,funext e⟩
lemma legal_zero:Legal (fun X:C.Obj=>(0:X.El s)):=by
  simp only [← view_zero];exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (legal_view J) a) (Plot.app (C.legal_zero s J) (Plot.app (legal_wire J) a))) (plot_proof fun i=>Zone.zero_mem (x i).num))
lemma legal_add :
    Legal (fun (X:C.Obj) (x y:X.El s)=>x+y):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 x hx =>
    plot_fun fun I r3 y hy => ?_
  have hX:=((hX.reindex r2).reindex r3)
  let X:=fun j=>X (r2 (r3 j))
  have hx:=(hx.reindex r3)
  suffices aux:∀ x:∀ i,(X i).El s,Plot x→Plot (fun i=>x i+y i) from aux _ hx
  intro x hx
  obtain ⟨p,hp,h,rfl⟩:=plot_el hx
  obtain ⟨q,hq,k,rfl⟩:=plot_el hy
  simp only [add_view]
  exact (Plot.app (Plot.app (Plot.app (legal_view I) hX) (Plot.app (Plot.app (Plot.app (C.legal_add s I) (Plot.app (legal_wire I) hX)) hp) hq)) (plot_proof fun i=>Zone.add_mem (X i).num (h i) (k i)))
lemma legal_neg:Legal (fun (X:C.Obj) (x:X.El s) => -x):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun I r2 x hx => ?_
  have hX:=(hX.reindex r2)
  let X:=fun j=>X (r2 j)
  obtain ⟨p,hp,h,rfl⟩:=plot_el hx
  simp only [neg_view]
  exact (Plot.app (Plot.app (Plot.app (legal_view I) hX) (Plot.app (Plot.app (HX.legal_neg I) (Plot.app (legal_wire I) hX)) hp)) (plot_proof fun i=>Zone.neg_mem (X i).num (h i)))
lemma legal_sub :
    Legal (fun (X:C.Obj) (x y:X.El s)=>x - y):=by
  simp only [sub_eq_add_neg];exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (legal_add J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (legal_neg J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
namespace Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
protected structure Sub (X:C.Obj) where
  zone:C.Zone X.wire
  lo:X.den≤zone
  hi:zone≤X.num
namespace Sub
instance:Law X.Sub C.zoneSpace:=Law.pull zone
instance:AllLegal X.Sub:=⟨fun U=>legal_all U.zone⟩
lemma legal_mk:Legal (@Obj.Sub.mk G kx C):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 U hU =>
    plot_fun fun T3 r3 lo hlo =>
    plot_fun fun I r4 hi hhi => ?_
  have hU:=((hU.reindex r3).reindex r4)
  exact hU
lemma legal_zone:Legal (@zone G kx C):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun I r2 U hU => ?_
  exact hU
lemma zone_injective:Function.Injective (@zone G kx C X):=by
  rintro ⟨z,_,_⟩ ⟨z',_,_⟩ h
  change z=z' at h;subst z;rfl
variable {U V:X.Sub} {x y:X.El s}
@[simp] theorem zone_inj:U.zone=V.zone↔U=V:=zone_injective.eq_iff
def contains (U:X.Sub) (x:X.El s):Prop :=
  ∃ p, ∃ h:(U.zone).contains (p),x=X.view p (U.hi h)
@[simp] theorem view_mem {p:C.Pin s X.wire} {h:(X.num).contains (p)} :
    (U).contains (X.view p h)↔(U.zone).contains (p):=by
  constructor
  · rintro ⟨q,k,e⟩
    simpa using U.zone.add_mem (U.lo (view_eq.mp e)) k
  · exact fun hp=>⟨p,hp,rfl⟩
@[simp] theorem zero_mem (U:X.Sub):(U).contains ((0:X.El s)):=⟨0,U.zone.zero_mem,rfl⟩
lemma add_mem (U:X.Sub) (hx:(U).contains (x)) (hy:(U).contains (y)):(U).contains (x+y):=by
  obtain ⟨p,h,rfl⟩:=hx
  obtain ⟨q,k,rfl⟩:=hy
  exact ⟨_,U.zone.add_mem h k,rfl⟩
@[simp] theorem neg_mem_iff:(U).contains (-x)↔(U).contains (x):=by induction x using El.ind;simp
lemma neg_mem (U:X.Sub) (hx:(U).contains (x)):(U).contains (-x):=neg_mem_iff.mpr hx
lemma sub_mem (U:X.Sub) (hx:(U).contains (x)) (hy:(U).contains (y)):(U).contains (x - y) :=
  sub_eq_add_neg x y ▸ U.add_mem hx (U.neg_mem hy)
@[simp] theorem exists_mem (U:X.Sub):∃ x:X.El s,(U).contains (x):=⟨0,U.zero_mem⟩
lemma ext (h:∀ x:X.El ⊤, (U).contains (x)↔(V).contains (x)):U=V:=by
  apply zone_injective
  apply Zone.ext;intro p
  constructor
  · intro hp;exact view_mem.mp ((h (X.view p (U.hi hp))).mp (view_mem.mpr hp))
  · intro hp;exact view_mem.mp ((h (X.view p (V.hi hp))).mpr (view_mem.mpr hp))
instance:PartialOrder X.Sub where
  le U V:=∀ ⦃s⦄ ⦃x:X.El s⦄, (U).contains (x)→(V).contains (x)
  le_refl _:=fun _ _=>id
  le_trans _ _ _ h g:=fun _ _ x=>g (h x)
  le_antisymm _ _ h g:=ext fun _=>⟨fun x=>h x,fun x=>g x⟩
instance:Bot X.Sub:=⟨⟨X.den,le_rfl,X.le⟩⟩
instance:Top X.Sub:=⟨⟨X.num,X.le,le_rfl⟩⟩
@[simp] theorem zone_bot:(⊥ : X.Sub).zone=X.den:=rfl
@[simp] theorem zone_top:(⊤ : X.Sub).zone=X.num:=rfl
@[simp] theorem mem_bot:((⊥ : X.Sub)).contains (x)↔x=0:=by
  induction x using El.ind;simp
@[simp] theorem mem_top:((⊤ : X.Sub)).contains (x):=by
  induction x using El.ind with | view p h=>simpa
instance:BoundedOrder X.Sub where
  bot_le _:=by intro s x hx;rw [mem_bot.mp hx];simp
  le_top _:=fun _ _ _=>mem_top
instance:Min X.Sub:=⟨fun U V =>
  ⟨_,le_inf U.lo V.lo,inf_le_left.trans U.hi⟩⟩
instance:Max X.Sub:=⟨fun U V =>
  ⟨_,U.lo.trans le_sup_left,sup_le U.hi V.hi⟩⟩
@[simp] theorem zone_inf (U V:X.Sub):(U⊓V).zone=U.zone⊓V.zone:=rfl
@[simp] theorem zone_sup (U V:X.Sub):(U⊔V).zone=U.zone⊔V.zone:=rfl
@[simp] theorem mem_inf:(U⊓V).contains (x)↔(U).contains (x)∧(V).contains (x):=by
  induction x using El.ind;simp
lemma mem_sup :
    (U⊔V).contains (x) ↔ ∃ y,(U).contains (y) ∧ ∃ z,(V).contains (z)∧y+z=x:=by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩:=Zone.mem_sup.mp (show (U.zone⊔V.zone).contains (p) from h)
    exact ⟨X.view q (U.hi hq),view_mem.mpr hq,
      X.view r (V.hi hr),view_mem.mpr hr,rfl⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩
    rw [add_view,view_mem,zone_sup]
    exact Zone.mem_sup.mpr ⟨q,hq,r,hr,rfl⟩
lemma legal_bot:Legal (fun X:C.Obj=>(⊥ : X.Sub)):=by exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a) (Plot.app (legal_den J) a)) (plot_proof fun i=>instBot._proof_1)) (plot_proof fun i=>(x i).le))
lemma legal_top:Legal (fun X:C.Obj=>(⊤ : X.Sub)):=by exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) a) (Plot.app (legal_num J) a)) (plot_proof fun i=>(x i).le)) (plot_proof fun i=>instTop._proof_1))
instance:Lattice X.Sub where
  sup:=(· ⊔ ·)
  inf:=(· ⊓ ·)
  inf_le_left _ _:=fun _ _ h=>(mem_inf.mp h).1
  inf_le_right _ _:=fun _ _ h=>(mem_inf.mp h).2
  le_inf _ _ _ h g:=fun _ _ hx=>mem_inf.mpr ⟨h hx,g hx⟩
  le_sup_left _ V:=fun _ _ hx=>mem_sup.mpr ⟨_,hx,0,V.zero_mem,add_zero _⟩
  le_sup_right U _:=fun _ _ hx=>mem_sup.mpr ⟨0,U.zero_mem,_,hx,zero_add _⟩
  sup_le _ _ W h g:=by
    intro s x hx
    obtain ⟨_,hy,_,hz,rfl⟩:=mem_sup.mp hx
    exact W.add_mem (h hy) (g hz)
lemma legal_inf:Legal (fun (X:C.Obj) (U V:X.Sub)=>U⊓V):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Zone.legal_inf J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))) (plot_proof fun i=>instMin._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i=>instMin._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))
lemma legal_sup:Legal (fun (X:C.Obj) (U V:X.Sub)=>U⊔V):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2))) (plot_proof fun i=>instMax._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i=>instMax._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))
lemma le_iff:U≤V ↔ ∀ ⦃x:X.El ⊤⦄, (U).contains (x)→(V).contains (x):=by
  refine ⟨fun h _ hx=>h hx,fun h=>inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left,fun hx=>⟨hx,h hx⟩⟩
instance:ObsOrder X.Sub G where
  holds s U V:=∀ ⦃x:X.El s⦄, (U).contains (x)→(V).contains (x)
  holdsTop _ _:=le_iff.symm
  spec _ _ _ h:=fun _ hx=>h hx
  transitive _ _ _ _ h g:=fun _ hx=>g (h hx)
lemma leAt_iff:LeAt s U V ↔ ∀ ⦃x:X.El s⦄, (U).contains (x)→(V).contains (x) := .rfl
lemma eqAt_iff:EqAt s U V ↔ ∀ x:X.El s,(U).contains (x)↔(V).contains (x) :=
  ⟨fun h _=>⟨fun hx=>h.1 hx,fun hx=>h.2 hx⟩,
    fun h=>⟨fun x=>(h x).mp,fun x=>(h x).mpr⟩⟩
lemma eqAt_mem (h:EqAt s U V):(U).contains (x)↔(V).contains (x):=eqAt_iff.mp h x
lemma leAt_zone:LeAt s U.zone V.zone↔LeAt s U V:=by
  simp only [Zone.leAt_iff,leAt_iff,forall_view,view_mem]
  exact ⟨fun h p _ hp=>h hp,fun h p hp=>h p (U.hi hp) hp⟩
@[simp] theorem zone_le:U.zone≤V.zone↔U≤V:=by
  rw [← leAt_top,leAt_zone,leAt_top]
def dim (U:X.Sub):G.R:=U.zone.dim - X.den.dim
lemma legal_dim:Legal (@dim G kx C):=by unfold dim;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Zone.legal_dim J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (Plot.app (legal_zone J_1) (Plot.reindex a r)) a_1))) (Plot.app (Plot.app (Zone.legal_dim J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_den J_1) (Plot.reindex a r))))
@[simp] theorem dim_bot:(⊥ : X.Sub).dim=0:=by simp [dim]
def leak (U V:X.Sub):G.R:=U.dim - (U⊓V).dim
lemma legal_leak:Legal (@leak G kx C):=by unfold leak;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (legal_dim J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (legal_dim J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (legal_inf J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) a_2)))
@[simp] theorem leak_zone (U V:X.Sub):U.zone.leak V.zone=U.leak V:=by
  simp [Zone.leak,leak,dim]
lemma leAt_iff_vanish:LeAt s U V↔s.Vanish (U.leak V):=by
  rw [← leAt_zone,Zone.leAt_iff_vanish,leak_zone]
@[simp] theorem leak_eq_zero:U.leak V=0↔U≤V:=by
  rw [← vanish_top, ← leAt_iff_vanish,leAt_top]
lemma dim_mono (h:U≤V):U.dim≤V.dim :=
  sub_le_sub (Zone.dim_mono (zone_le.mpr h)) le_rfl
lemma eq_of_le_of_dim_ge (h:U≤V) (d:V.dim≤U.dim):U=V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak,inf_eq_right.mpr h,sub_eq_zero]
    exact le_antisymm d (dim_mono h)))
lemma leak_nonneg (U V:X.Sub):0≤U.leak V :=
  sub_nonneg.mpr (dim_mono inf_le_left)
lemma dim_nonneg (U:X.Sub):0≤U.dim :=
  dim_bot ▸ dim_mono (bot_le (a:=U))
@[simp] theorem dim_eq_zero:U.dim=0↔U = ⊥ :=
  ⟨fun h=>(eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl;exact dim_bot⟩
lemma dim_inf_add_sup (U V:X.Sub) :
    (U⊓V).dim+(U⊔V).dim=U.dim+V.dim:=by
  unfold dim
  rw [zone_inf,zone_sup]
  linarith [Zone.dim_inf_add_sup U.zone V.zone]
lemma leak_eq (U V:X.Sub):U.leak V=(U⊔V).dim - V.dim:=by
  unfold leak
  linarith [dim_inf_add_sup U V]
instance:IsModularLattice X.Sub where
  sup_inf_le_assoc_of_le:=by
    intro U V W h s a ha
    obtain ⟨z,g⟩:=mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩:=mem_sup.mp z
    exact mem_sup.mpr ⟨_,hx,_,mem_inf.mpr ⟨hy,by simpa using W.sub_mem g (h hx)⟩,rfl⟩
end Sub
def dim (X:C.Obj):G.R:=(⊤ : X.Sub).dim
lemma legal_dim:Legal (@dim G kx C):=by unfold dim;exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Sub.legal_dim J) a) (Plot.app (Sub.legal_top J) a))
@[simp] theorem Sub.dim_top:(⊤ : X.Sub).dim=X.dim:=rfl
lemma dim_nonneg (X:C.Obj):0≤X.dim:=Sub.dim_nonneg _
lemma Sub.dim_le (U:X.Sub):U.dim≤X.dim:=Sub.dim_mono le_top
def hull (X:C.Obj) (U:C.Zone X.wire):X.Sub :=
  ⟨U⊓X.num⊔X.den,le_sup_right,sup_le inf_le_right X.le⟩
lemma legal_hull:Legal (@hull G kx C):=by unfold hull;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_1) (Plot.reindex a r)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (Plot.app (Plot.app (Zone.legal_inf J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) a_1) (Plot.app (legal_num J_1) (Plot.reindex a r)))) (Plot.app (legal_den J_1) (Plot.reindex a r)))) (plot_proof fun i=>hull._proof_1 (x (ieval r i)) (x_1 i))) (plot_proof fun i=>hull._proof_2 (x (ieval r i)) (x_1 i)))
lemma mem_hull {U:C.Zone X.wire} {x:X.El s} :
    (X.hull U).contains (x) ↔ ∃ p,(U).contains (p) ∧ ∃ h,X.view p h=x:=by
  constructor
  · rintro ⟨p,h,rfl⟩
    change (U⊓X.num⊔X.den).contains (p) at h
    obtain ⟨q,hq,r,hr,rfl⟩:=Zone.mem_sup.mp h
    obtain ⟨hu,hn⟩:=Zone.mem_inf.mp hq
    exact ⟨q,hu,hn,view_eq.mpr (by simpa)⟩
  · rintro ⟨p,h,k,rfl⟩
    rw [Sub.view_mem]
    exact (show U⊓X.num≤(X.hull U).zone from le_sup_left) (Zone.mem_inf.mpr ⟨h,k⟩)
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
open Obj
structure Descends (X Y:C.Obj) (f:kx.Arr X.wire Y.wire):Prop where
  num_image:X.num.image f≤Y.num
  den_image:X.den.image f≤Y.den
namespace Descends
variable {f:kx.Arr X.wire Y.wire} {p:C.Pin s X.wire}
lemma num (h:Descends X Y f) (hp:(X.num).contains (p)):(Y.num).contains (C.act f p) :=
  h.num_image (Zone.act_mem_image _ hp)
lemma den (h:Descends X Y f) (hp:(X.den).contains (p)):(Y.den).contains (C.act f p) :=
  h.den_image (Zone.act_mem_image _ hp)
lemma mk' (hn:∀ ⦃p:C.Pin ⊤ X.wire⦄, (X.num).contains (p)→(Y.num).contains (C.act f p))
    (hd:∀ ⦃p:C.Pin ⊤ X.wire⦄, (X.den).contains (p)→(Y.den).contains (C.act f p)) :
    Descends X Y f :=
  ⟨Zone.image_le_iff.mpr hn,Zone.image_le_iff.mpr hd⟩
lemma id (X:C.Obj):Descends X X (Knobs.id _):=by apply mk' <;> simp
lemma zero (X Y:C.Obj):Descends X Y 0:=by apply mk' <;> simp
lemma comp {g:kx.Arr Y.wire Z.wire} (hg:Descends Y Z g) (hf:Descends X Y f) :
    Descends X Z (g.comp f) :=
  mk' (fun _ hp=>by rw [act_comp];exact hg.num (hf.num hp))
    (fun _ hp=>by rw [act_comp];exact hg.den (hf.den hp))
lemma add {g:kx.Arr X.wire Y.wire} (hf:Descends X Y f) (hg:Descends X Y g) :
    Descends X Y (f+g):=by
  apply mk' <;> intro p hp <;> rw [act_add_map]
  · exact Y.num.add_mem (hf.num hp) (hg.num hp)
  · exact Y.den.add_mem (hf.den hp) (hg.den hp)
lemma neg (h:Descends X Y f):Descends X Y (-f):=by
  apply mk' <;> intro p hp <;> simp
  · exact h.num hp
  · exact h.den hp
lemma sub {g:kx.Arr X.wire Y.wire} (hf:Descends X Y f) (hg:Descends X Y g) :
    Descends X Y (f-g):=sub_eq_add_neg f g ▸ hf.add hg.neg
end Descends
namespace Obj
def lift {α:Sort*} (g:∀ p:C.Pin s X.wire,(X.num).contains (p)→α)
    (h:∀ p q hp hq,(X.den).contains (p-q) → g p hp=g q hq) :
    X.El s→α :=
  Quotient.lift (fun p=>g p.1 p.2) (by
    intro p q e
    have hv:X.view p.1 p.2=X.view q.1 q.2:=Quotient.sound e
    exact h _ _ _ _ (view_eq.mp hv))
end Obj
namespace Descends
variable {f:kx.Arr X.wire Y.wire} (h:Descends X Y f)
def act:X.El s→Y.El s :=
  Obj.lift (fun _ hp=>Y.view _ (h.num hp)) fun p q _ _ e=>by
    rw [view_eq, ← act_sub]
    exact h.den e
@[simp] theorem act_view (p:C.Pin s X.wire) (hp:(X.num).contains (p)) :
    h.act (X.view p hp)=Y.view (C.act f p) (h.num hp):=rfl
lemma legal_act:Legal (@act G kx C s):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 Y hY =>
    plot_fun fun T3 r3 f hf =>
    plot_fun fun T4 r4 h hh =>
    plot_fun fun I r5 x hx => ?_
  have hX:=((((hX.reindex r2).reindex r3).reindex r4).reindex r5)
  have hY:=(((hY.reindex r3).reindex r4).reindex r5)
  have hf:=((hf.reindex r4).reindex r5)
  let h:=fun j=>h (r5 j)
  obtain ⟨p,hp,k,rfl⟩:=plot_el hx
  simp only [act_view]
  exact (Plot.app (Plot.app (Plot.app (legal_view I) hY) (Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s I) (Plot.app (legal_wire I) hX)) (Plot.app (legal_wire I) hY)) hf) hp)) (plot_proof fun i=>num (h i) (k i)))
def push (U:X.Sub):Y.Sub :=
  ⟨U.zone.image f⊔Y.den,le_sup_right,sup_le
    ((Zone.image_mono f U.hi).trans h.num_image) Y.le⟩
def pull (V:Y.Sub):X.Sub :=
  ⟨X.num.whereIn f V.zone,
    by
      intro s x hx;rw [Zone.mem_whereIn]
      exact ⟨X.le hx,V.lo (h.den hx)⟩,
    by intro s x hx;exact (Zone.mem_whereIn.mp hx).1⟩
lemma legal_push:Legal (@push G kx C):=by unfold push;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3))) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))) (Plot.app (Plot.app (Sub.legal_zone J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) a_4)) (Plot.reindex (Plot.reindex a_2 r_2) r_3))) (Plot.app (legal_den J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)))) (plot_proof fun i=>push._proof_1 (x_4 i))) (plot_proof fun i=>push._proof_2 (x_3 (ieval r_3 i)) (x_4 i)))
lemma legal_pull:Legal (@pull G kx C):=by unfold pull;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_whereIn J_4) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3))) (Plot.app (legal_wire J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))) (Plot.app (legal_num J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Sub.legal_zone J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) a_4))) (plot_proof fun i=>pull._proof_1 (x_3 (ieval r_3 i)) (x_4 i))) (plot_proof fun i=>pull._proof_2 (x_4 i)))
lemma mem_push {U:X.Sub} {y:Y.El s} :
    (h.push U).contains (y) ↔ ∃ x,(U).contains (x)∧h.act x=y:=by
  constructor
  · rintro ⟨p,hp,rfl⟩
    change (U.zone.image f⊔Y.den).contains (p) at hp
    obtain ⟨_,ha,q,hq,rfl⟩:=Zone.mem_sup.mp hp
    obtain ⟨p,k,rfl⟩:=Zone.mem_image.mp ha
    exact ⟨X.view p (U.hi k),Sub.view_mem.mpr k,by simpa⟩
  · rintro ⟨_,⟨p,k,rfl⟩,rfl⟩
    rw [act_view,Sub.view_mem]
    exact (show U.zone.image f≤(h.push U).zone from le_sup_left) (Zone.act_mem_image f k)
@[simp] theorem mem_pull {V:Y.Sub} {x:X.El s} :
    (h.pull V).contains (x)↔(V).contains (h.act x):=by
  induction x using El.ind with
  | view p k =>
    rw [Sub.view_mem,act_view,Sub.view_mem]
    simp [pull,k]
lemma dim (U:X.Sub) :
    (U⊓h.pull ⊥).dim+(h.push U).dim=U.dim:=by
  have e:(U⊓h.pull ⊥).zone=U.zone.whereIn f Y.den:=by
    apply Zone.ext;intro p
    simp [pull]
    exact fun hx _=>U.hi hx
  unfold Sub.dim
  rw [e,Zone.dim_whereIn,Zone.leak_eq]
  change _+((U.zone.image f⊔Y.den).dim - _)=_
  abel
end Descends
end OAI.NumberTheory.RankCircuits.HX
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
universe u v
lemma constPlot {α:Sort u} {S:Space.{v}} [Law α S] [AllLegal α]
    {x:α} {I:Probe}:Plot (fun _:I=>x):=legal_auto x I
lemma quickPlot {I:Probe} {α:I→Sort u} {S:Space.{v}} [∀ i,Law (α i) S] (x:∀ i,α i)
    (h:Plot x:=by
      try dsimp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start,Pin21.im]
      repeat' first
        | (with_reducible assumption)
        | (with_reducible apply Transfer.Prog.plot_push)
        | (with_reducible exact emptyPlot _)
        | (with_reducible (apply constMap₃;assumption))
        | (with_reducible (apply constMap₂;assumption))
        | (with_reducible (apply constMap;assumption))
        | (with_reducible apply constPlot)
        | (apply Transfer.Prog.plot_read)
        | (with_reducible (apply Legal.plot;assumption))):Plot x:=h
lemma byPlot {α:Sort u} {S:Space.{v}} [Law α S] (f:α)
    (h:Legal f:=by
      first
        | with_reducible assumption
        | apply legal_fun
          intro J x a
          first
            | with_reducible apply plot_fun
              intro K t y b
              first
                | with_reducible apply plot_fun
                  intro M s z c
                  first
                    | with_reducible apply plot_fun
                      intro N r w d
                      have ax:=((a.reindex t).reindex s).reindex r
                      have by':=(b.reindex s).reindex r
                      have cz:=c.reindex r
                      exact quickPlot _
                    | have ax:=(a.reindex t).reindex s
                      have by':=b.reindex s
                      exact quickPlot _
                | have ax:=a.reindex t
                  exact quickPlot _
            | exact quickPlot _
        | exact legal_auto _):Legal f:=h
end
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
