import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_MixedTate_Elliptic_J
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Shared_TatePeriod
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
def HFinset (I:Obj.{u}):Obj :=
  readType ((_:PUnit.{1})×(Type u)) (fun ρ=>Finset ρ.2) (push _ _ (fixed (Type u)) empty I)
set_option maxHeartbeats 1500000 in
lemma rep_hFinset {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (HFinset I) (fun i=>Finset (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
def HMeasure (I:Obj.{u}):Obj :=
  readType ((_:PUnit.{1})×(Type u)) (fun ρ=>FMeasure ρ.2) (push _ _ (fixed (Type u)) empty I)
set_option maxHeartbeats 1500000 in
lemma rep_hMeasure {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (HMeasure I) (fun i=>FMeasure (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
def HDist (I:Obj.{u}):Obj :=
  readType ((_:PUnit.{1})×(Type u)) (fun ρ=>FProb ρ.2) (push _ _ (fixed (Type u)) empty I)
set_option maxHeartbeats 1500000 in
lemma rep_hDist {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (HDist I) (fun i=>FProb (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
variable {I:Obj.{u}} {J:Obj.{v}}
namespace HFinset
open Classical
def mem (s:HFinset I) (k:I):Prop :=
  readProp ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)))×(ρ.1.2)) (fun ρ=>ρ.2∈ρ.1.2) (push _ _ I (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) k)
set_option maxHeartbeats 1500000 in
lemma rep_mem {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak) :
    Tr j (mem s k) (fun i=>(ak i)∈(as i)) :=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hs) hk)
instance:Membership I (HFinset I):=⟨mem⟩
instance:HasSubset (HFinset I):=⟨fun s t=>∀ ⦃i⦄, i∈s→i∈t⟩
def emptySet (I:Obj.{u}):HFinset I :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun ρ=>Finset ρ.2) (fun ρ=>(∅ : Finset ρ.2)) (push _ _ (fixed (Type u)) empty I) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) (rep_hFinset hI))
set_option maxHeartbeats 1500000 in
lemma rep_emptySet {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (emptySet I) (fun i=>(∅ : Finset (aI i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
instance:EmptyCollection (HFinset I):=⟨emptySet I⟩
def sing (k:I):HFinset I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)) (fun ρ=>Finset ρ.1.2) (fun ρ=>({ρ.2}:Finset ρ.1.2)) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hk) (rep_hFinset (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_sing {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak) :
    Rep j (sing k) (fun i=>({(ak i)}:Finset (aI i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hk)
instance:Singleton I (HFinset I):=⟨sing⟩
def ins (k:I) (s:HFinset I):HFinset I :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)))×(Finset ρ.1.2)) (fun ρ=>Finset ρ.1.1.2) (fun ρ=>insert ρ.1.2 ρ.2) (push _ _ (HFinset I) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) s) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
    obtain ⟨r2,as,hs⟩:=(rep_hFinset (hI.reidx r1)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hk.reidx r2)) hs) (rep_hFinset ((hI.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_ins {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as) :
    Rep j (ins k s) (fun i=>insert (ak i) (as i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hk) hs)
instance:Insert I (HFinset I):=⟨ins⟩
def binary (f:∀ X:Type u,Finset X→Finset X→Finset X) (s t:HFinset I):HFinset I :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)))×(Finset ρ.1.2)) (fun ρ=>Finset ρ.1.1.2) (fun ρ=>f ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (HFinset I) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) t) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    obtain ⟨r2,aT,ht⟩:=(rep_hFinset (hI.reidx r1)).exists_rep t
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hs.reidx r2)) ht) (rep_hFinset ((hI.reidx r1).reidx r2)))
instance:Union (HFinset I):=⟨binary (fun _ a b=>a ∪ b)⟩
instance:Inter (HFinset I):=⟨binary (fun _ a b=>a ∩ b)⟩
instance:SDiff (HFinset I):=⟨binary (fun _ a b=>a \ b)⟩
variable {s t:HFinset I}
lemma ext:(∀ k,k∈s↔k∈t)→s=t:=by
  intro h
  obtain ⟨j,a,ha⟩:=exists_rep_hy I
  obtain ⟨r,S,hs⟩:=(rep_hFinset ha).exists_rep s
  obtain ⟨q,T,ht⟩:=(rep_hFinset (ha.reidx r)).exists_rep t
  have hi:=(ha.reidx r).reidx q
  apply ((hs.reidx q).eq_iff ht).mpr
  have e:=tr_all _ _ (fun k=>k∈s↔k∈t) (fun i k=>k∈S (q i)↔k∈T i) hi
    (fun k w K hk=>tr_iff _ _ _ _ (rep_mem (hi.reidx w) ((hs.reidx q).reidx w) hk)
      (rep_mem (hi.reidx w) (ht.reidx w) hk))
  exact (e.mp h).mono fun _=>Finset.ext
def card (s:HFinset I):fixed Nat :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) (fun _=>ℕ) (fun ρ=>ρ.2.card) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) (fixed ℕ) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hs) (rep_std r1.stage ℕ))
set_option maxHeartbeats 1500000 in
lemma rep_card {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as) :
    Rep j (card s) (fun i=>(as i).card) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hs)
def pred (s:HFinset I):IPred I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) (fun ρ=>ρ.1.2→Prop) (fun ρ=>fun k=>k∈ρ.2) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) (IPred I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hs) (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)))
set_option maxHeartbeats 1500000 in
lemma rep_pred {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as) :
    Rep j (pred s) (fun i=>fun k=>k∈(as i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hs)
instance (s:HFinset I):HFinite (ISub (pred s)):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  refine ⟨(rep_finite (rep_isubtype (hI.reidx r1) (rep_pred (hI.reidx r1) hs))).mpr ?_⟩
  exact Eventually.of_forall fun _=>inferInstance
@[simp] theorem mem_pred {i:I}:i∈pred s↔i∈s:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
  exact (rep_truth (rep_ieval ((hI.reidx r1).reidx r2) (rep_std r2.stage Prop) (rep_pred ((hI.reidx r1).reidx r2) (hs.reidx r2)) hk)).trans (rep_mem ((hI.reidx r1).reidx r2) (hs.reidx r2) hk).symm
@[simp] theorem hcard_sub (s:HFinset I):hcard (ISub (pred s))=card s:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  apply ((rep_hcard (rep_isubtype (hI.reidx r1) (rep_pred (hI.reidx r1) hs))).eq_iff (rep_card (hI.reidx r1) hs)).mpr
  exact Eventually.of_forall fun _=>by simp
def product (s:HFinset I) (t:HFinset J):HFinset (ProdObj I J) :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Finset ρ.1.2)))×(Finset ρ.1.2)) (fun ρ=>Finset (ρ.1.1.1.2×ρ.1.1.2)) (fun ρ=>ρ.1.2 ×ˢ ρ.2) (push _ _ (HFinset J) (push _ _ (HFinset I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) J) s) t) (HFinset (ProdObj I J)) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aJ,hJ⟩:=(rep_std j (Type v)).exists_rep J
    obtain ⟨r2,as,hs⟩:=(rep_hFinset (hI.reidx r1)).exists_rep s
    obtain ⟨r3,aT,ht⟩:=(rep_hFinset (hJ.reidx r2)).exists_rep t
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hJ.reidx r2).reidx r3)) (hs.reidx r3)) ht) (rep_hFinset (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hJ.reidx r2).reidx r3))))
set_option maxHeartbeats 1500000 in
lemma rep_product {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {J:Obj.{v}} {aJ:(i:Sample)→Type v} (hJ:Rep j J aJ)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as)
    {t:HFinset J} {aT:(i:Sample)→Finset (aJ i)} (ht:Rep j t aT) :
    Rep j (product s t) (fun i=>(as i) ×ˢ (aT i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hJ) hs) ht)
def allS (I:Obj.{u}) (h:IsHFinite I):HFinset I :=
  Prog.read { ρ:((_:PUnit.{1})×(Type u)) // Finite ρ.2 } (fun ρ=>Finset ρ.1.2) (fun ρ=>letI:=ρ.2;letI:=Fintype.ofFinite ρ.1.2;(Finset.univ:Finset ρ.1.2)) (assumeProof ((_:PUnit.{1})×(Type u)) (fun ρ=>Finite ρ.2) (IsHFinite I) (push _ _ (fixed (Type u)) empty I) h) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,_,ah⟩:=reindex_of_eventually ((rep_finite hI).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_:PUnit.{1})×(Type u)) (fun ρ=>Finite ρ.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1))) (rep_hFinset (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_allS {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    (h:IsHFinite I) (ah:∀ i,Finite (aI i)) :
    Rep j (allS I h) (fun i=>letI:=(ah i);letI:=Fintype.ofFinite (aI i);(Finset.univ:Finset (aI i))) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_:PUnit.{1})×(Type u)) (fun ρ=>Finite ρ.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI))
def univ (I:Obj) [h:HFinite I]:HFinset I:=allS I h.out
@[simp] theorem mem_univ [h:HFinite I] (i:I):i∈univ I:=by
  obtain ⟨j,a,ha⟩:=exists_rep_hy I
  obtain ⟨r,X,hx⟩:=ha.exists_rep i
  obtain ⟨s,_,hs⟩:=reindex_of_eventually ((rep_finite (ha.reidx r)).mp h.out)
  have hi:=(ha.reidx r).reidx s
  apply (rep_mem hi (rep_allS hi h.out hs) (hx.reidx s)).mpr
  exact Eventually.of_forall fun k=>by
    letI:=hs k
    letI:=Fintype.ofFinite (a (r (s k)))
    exact Finset.mem_univ _
@[simp] theorem card_univ [h:HFinite I]:card (univ I)=hcard I:=by
  obtain ⟨j,a,ha⟩:=exists_rep_hy I
  obtain ⟨r,_,hr⟩:=reindex_of_eventually ((rep_finite ha).mp h.out)
  have hi:=ha.reidx r
  apply ((rep_card hi (rep_allS hi h.out hr)).eq_iff (rep_hcard hi)).mpr
  exact Eventually.of_forall fun i=>by
    letI:=hr i
    letI:=Fintype.ofFinite (a (r i))
    simp [Nat.card_eq_fintype_card]
@[simp] theorem mem_singleton {k l:I}:k∈({l}:HFinset I)↔k=l:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
  obtain ⟨r2,al,hl⟩:=((hI.reidx r1)).exists_rep l
  exact (rep_mem ((hI.reidx r1).reidx r2) (rep_sing ((hI.reidx r1).reidx r2) hl) (hk.reidx r2)).trans ((eventually_congr
    (Eventually.of_forall fun _=>Finset.mem_singleton)).trans ((hk.reidx r2).eq_iff hl).symm)
@[simp] theorem mem_insert {k l:I}:k∈insert l s↔k=l∨k∈s:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
  obtain ⟨r2,al,hl⟩:=((hI.reidx r1)).exists_rep l
  obtain ⟨r3,as,hs⟩:=(rep_hFinset ((hI.reidx r1).reidx r2)).exists_rep s
  exact (rep_mem (((hI.reidx r1).reidx r2).reidx r3) (rep_ins (((hI.reidx r1).reidx r2).reidx r3) (hl.reidx r3) hs) ((hk.reidx r2).reidx r3)).trans ((eventually_congr
    (Eventually.of_forall fun _=>Finset.mem_insert)).trans
    (tr_or _ _ _ _ (((hk.reidx r2).reidx r3).eq_iff (hl.reidx r3)) (rep_mem (((hI.reidx r1).reidx r2).reidx r3) hs ((hk.reidx r2).reidx r3))).symm)
lemma card_le [h:HFinite I] (s:HFinset I):card s≤hcard I:=by
  obtain ⟨j,a,ha⟩:=exists_rep_hy I
  obtain ⟨r,S,hs⟩:=(rep_hFinset ha).exists_rep s
  have hi:=ha.reidx r
  apply (ple (rep_card hi hs) (rep_hcard hi)).mpr
  filter_upwards [(rep_finite hi).mp h.out] with i e
  letI:=Fintype.ofFinite (a (r i))
  simpa [Nat.card_eq_fintype_card] using Finset.card_le_card (Finset.subset_univ (S i))
end HFinset
namespace HMeasure
def eval (m:HMeasure I) (f:Arr I (fixed ℝ)):fixed ℝ :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×(ρ.1.2→ℝ)) (fun ρ=>ℝ) (fun ρ=>ρ.1.2.eval ρ.2) (push _ _ (Arr I (fixed ℝ)) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) f) (fixed ℝ) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2)) hf) (rep_std r2.stage ℝ))
set_option maxHeartbeats 1500000 in
lemma rep_eval {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {f:Arr I (fixed ℝ)} {af:(i:Sample)→(aI i)→ℝ} (hf:Rep j f af) :
    Rep j (eval m f) (fun i=>(am i).eval (af i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm) hf)
def mass (m:HMeasure I):fixed ℝ :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>ℝ) (fun ρ=>ρ.2.mass) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) (fixed ℝ) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hm) (rep_std r1.stage ℝ))
set_option maxHeartbeats 1500000 in
lemma rep_mass {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am) :
    Rep j (mass m) (fun i=>(am i).mass) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm)
def weight (m:HMeasure I) (k:I):fixed ℝ :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×(ρ.1.2)) (fun ρ=>ℝ) (fun ρ=>ρ.1.2.weight ρ.2) (push _ _ I (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) k) (fixed ℝ) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2)) hk) (rep_std r2.stage ℝ))
set_option maxHeartbeats 1500000 in
lemma rep_weight {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak) :
    Rep j (weight m k) (fun i=>(am i).weight (ak i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm) hk)
def supp (m:HMeasure I):HFinset I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>Finset ρ.1.2) (fun ρ=>ρ.2.supp) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) (HFinset I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hm) (rep_hFinset (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_supp {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am) :
    Rep j (supp m) (fun i=>(am i).supp) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm)
def count (s:HFinset I):HMeasure I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) (fun ρ=>FMeasure ρ.1.2) (fun ρ=>FMeasure.count ρ.2) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) (HMeasure I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hs) (rep_hMeasure (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_count {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as) :
    Rep j (count s) (fun i=>FMeasure.count (as i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hs)
def dirac (k:I):HMeasure I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)) (fun ρ=>FMeasure ρ.1.2) (fun ρ=>FMeasure.dirac ρ.2) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) (HMeasure I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hk) (rep_hMeasure (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_dirac {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak) :
    Rep j (dirac k) (fun i=>FMeasure.dirac (ak i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hk)
lemma mass_nonneg (m:HMeasure I):0 ≤ mass m:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  exact (ple (pz r1.stage) (rep_mass (hI.reidx r1) hm)).mpr (Eventually.of_forall fun i=>(am i).mass_nonneg)
lemma weight_nonneg (m:HMeasure I) (k:I):0≤weight m k:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep k
  exact (ple (pz r2.stage) (rep_weight ((hI.reidx r1).reidx r2) (hm.reidx r2) hk)).mpr (Eventually.of_forall fun i=>(am (r2 i)).weight_nonneg (ak i))
lemma mem_supp {m:HMeasure I} {k:I}:k∈supp m↔0<weight m k:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep k
  exact (HFinset.rep_mem ((hI.reidx r1).reidx r2) (rep_supp ((hI.reidx r1).reidx r2) (hm.reidx r2)) hk).trans ((eventually_congr
    (Eventually.of_forall fun i=>(am (r2 i)).mem_supp_iff_pos)).trans (plt (pz r2.stage) (rep_weight ((hI.reidx r1).reidx r2) (hm.reidx r2) hk)).symm)
variable {K:Obj.{v}}
lemma tr_nemp {j:Stage} {a:Sample→Type u} (hi:Rep j I a)
    {s:HFinset I} {S:∀ i,Finset (a i)} (hs:Rep j s S) :
    Tr j (∃ i,i∈s) (fun i=>(S i).Nonempty) :=
  tr_ex _ _ (fun i=>i∈s) (fun i k=>k∈S i) hi
    fun _ r _ hk=>HFinset.rep_mem (hi.reidx r) (hs.reidx r) hk
lemma exists_mem_supp {m:HMeasure I}:(∃ i,i∈supp m)↔0 < mass m:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  exact (tr_nemp (hI.reidx r1) (rep_supp (hI.reidx r1) hm)).trans ((eventually_congr
    (Eventually.of_forall fun i=>(am i).supp_nonempty_iff)).trans (plt (pz r1.stage) (rep_mass (hI.reidx r1) hm)).symm)
lemma tr_density {j:Stage} {a:Sample→Type u} (hi:Rep j I a)
    {m:HMeasure I} {M:∀ i,FMeasure (a i)} (hm:Rep j m M)
    {f:Arr I (fixed ℝ)} {F:∀ i,a i→ℝ} (hf:Rep j f F) :
    Tr j (∀ k∈supp m,0≤f k) (fun i=>∀ k∈(M i).supp,0≤F i k):=by
  apply tr_all _ _ _ _ hi
  intro k r x hx
  exact tr_arrow _ _ _ _ (HFinset.rep_mem (hi.reidx r) ((rep_supp hi hm).reidx r) hx)
    (ple (pz _) (rep_ieval (hi.reidx r) (rep_std _ ℝ) (hf.reidx r) hx))
def mapArr (m:HMeasure I) (g:Arr I K):HMeasure K :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(FMeasure ρ.1.2)))×(ρ.1.1.2→ρ.1.2)) (fun ρ=>FMeasure ρ.1.1.2) (fun ρ=>ρ.1.2.map ρ.2) (push _ _ (Arr I K) (push _ _ (HMeasure I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) m) g) (HMeasure K) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
    obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hm.reidx r3)) hg) (rep_hMeasure ((hK.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_mapArr {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {g:Arr I K} {ag:(i:Sample)→(aI i)→(aK i)} (hg:Rep j g ag) :
    Rep j (mapArr m g) (fun i=>(am i).map (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hK) hm) hg)
def map (m:HMeasure I) (g:I→K):HMeasure K:=mapArr m (opack g)
def bindArr (m:HMeasure I) (b:Arr I (HMeasure K)):HMeasure K :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(FMeasure ρ.1.2)))×(ρ.1.1.2→FMeasure ρ.1.2)) (fun ρ=>FMeasure ρ.1.1.2) (fun ρ=>ρ.1.2.bind ρ.2) (push _ _ (Arr I (HMeasure K)) (push _ _ (HMeasure I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) m) b) (HMeasure K) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
    obtain ⟨r3,ab,hb⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hm.reidx r3)) hb) (rep_hMeasure ((hK.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_bindArr {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {b:Arr I (HMeasure K)} {ab:(i:Sample)→(aI i)→FMeasure (aK i)} (hb:Rep j b ab) :
    Rep j (bindArr m b) (fun i=>(am i).bind (ab i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hK) hm) hb)
def bind (m:HMeasure I) (b:I→HMeasure K):HMeasure K:=bindArr m (opack b)
def prod (m:HMeasure I) (n:HMeasure K):HMeasure (ProdObj I K) :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(FMeasure ρ.1.2)))×(FMeasure ρ.1.2)) (fun ρ=>FMeasure (ρ.1.1.1.2×ρ.1.1.2)) (fun ρ=>ρ.1.2.prod ρ.2) (push _ _ (HMeasure K) (push _ _ (HMeasure I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) m) n) (HMeasure (ProdObj I K)) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
    obtain ⟨r3,an,hn⟩:=(rep_hMeasure (hK.reidx r2)).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hm.reidx r3)) hn) (rep_hMeasure (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3))))
set_option maxHeartbeats 1500000 in
lemma rep_measureProd {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {n:HMeasure K} {an:(i:Sample)→FMeasure (aK i)} (hn:Rep j n an) :
    Rep j (prod m n) (fun i=>(am i).prod (an i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hK) hm) hn)
def density (m:HMeasure I) (f:Arr I (fixed ℝ)) (h:∀ i∈supp m,0≤f i):HMeasure I :=
  Prog.read { ρ:((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×(ρ.1.2→ℝ)) // ∀ x∈ρ.1.2.supp,0≤ρ.2 x } (fun ρ=>FMeasure ρ.1.1.1.2) (fun ρ=>ρ.1.1.2.density ρ.1.2 ρ.2) (assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×(ρ.1.2→ℝ)) (fun ρ=>∀ x∈ρ.1.2.supp,0≤ρ.2 x) (∀ i∈supp m,0≤f i) (push _ _ (Arr I (fixed ℝ)) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) f) h) (HMeasure I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
    obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((tr_density ((hI.reidx r1).reidx r2) (hm.reidx r2) hf).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×(ρ.1.2→ℝ)) (fun ρ=>∀ x∈ρ.1.2.supp,0≤ρ.2 x) (∀ i∈supp m,0≤f i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hm.reidx r2).reidx r3)) (hf.reidx r3))) (rep_hMeasure (((hI.reidx r1).reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_density {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {f:Arr I (fixed ℝ)} {af:(i:Sample)→(aI i)→ℝ} (hf:Rep j f af)
    (h:∀ i∈supp m,0≤f i) (ah:∀ i, ∀ x∈(am i).supp,0≤(af i) x) :
    Rep j (density m f h) (fun i=>(am i).density (af i) (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×(ρ.1.2→ℝ)) (fun ρ=>∀ x∈ρ.1.2.supp,0≤ρ.2 x) (∀ i∈supp m,0≤f i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm) hf))
def normalize (m:HMeasure I) (h:0 < mass m):HDist I :=
  Prog.read { ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) // 0<ρ.2.mass } (fun ρ=>FProb ρ.1.1.2) (fun ρ=>ρ.1.2.normalize ρ.2) (assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>0<ρ.2.mass) (0 < mass m) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) h) (HDist I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually ((plt (pz r1.stage) (rep_mass (hI.reidx r1) hm)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>0<ρ.2.mass) (0 < mass m) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2))) (rep_hDist ((hI.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_normalize {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    (h:0 < mass m) (ah:∀ i,0<(am i).mass) :
    Rep j (normalize m h) (fun i=>(am i).normalize (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>0<ρ.2.mass) (0 < mass m) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm))
@[simp] theorem mass_count (s:HFinset I):mass (count s)=HFinset.card s:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  exact ((rep_mass (hI.reidx r1) (rep_count (hI.reidx r1) hs)).eq_iff (phnat (α:=ℝ) (HFinset.rep_card (hI.reidx r1) hs))).mpr (Eventually.of_forall fun _=>FMeasure.mass_count _)
@[simp] theorem supp_count (s:HFinset I):supp (count s)=s:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
  exact ((rep_supp (hI.reidx r1) (rep_count (hI.reidx r1) hs)).eq_iff (hs)).mpr (Eventually.of_forall fun _=>FMeasure.supp_count _)
@[simp] theorem mass_dirac (k:I):mass (dirac k)=1:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
  exact ((rep_mass (hI.reidx r1) (rep_dirac (hI.reidx r1) hk)).eq_iff (po r1.stage)).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem mass_map (m:HMeasure I) (g:I→K):mass (map m g)=mass m:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep (opack g)
  exact ((rep_mass ((hK.reidx r2).reidx r3) (rep_mapArr (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3) (hm.reidx r3) hg)).eq_iff (rep_mass (((hI.reidx r1).reidx r2).reidx r3) (hm.reidx r3))).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem mass_prod (m:HMeasure I) (n:HMeasure K):mass (prod m n)=mass m*mass n:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,an,hn⟩:=(rep_hMeasure (hK.reidx r2)).exists_rep n
  exact ((rep_mass (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3)) (rep_measureProd (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3) (hm.reidx r3) hn)).eq_iff (pm (rep_mass (((hI.reidx r1).reidx r2).reidx r3) (hm.reidx r3)) (rep_mass ((hK.reidx r2).reidx r3) hn))).mpr (Eventually.of_forall fun _=>FMeasure.mass_prod _ _)
end HMeasure
open HMeasure
namespace HDist
variable {K:Obj.{v}}
def measure (P:HDist I):HMeasure I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(FProb ρ.2)) (fun ρ=>FMeasure ρ.1.2) (fun ρ=>ρ.2.toFMeasure) (push _ _ (HDist I) (push _ _ (fixed (Type u)) empty I) P) (HMeasure I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aP,hP⟩:=(rep_hDist hI).exists_rep P
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hP) (rep_hMeasure (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_measure {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {P:HDist I} {aP:(i:Sample)→FProb (aI i)} (hP:Rep j P aP) :
    Rep j (measure P) (fun i=>(aP i).toFMeasure) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hP)
@[simp] theorem mass_eq (P:HDist I):mass (measure P)=1:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aP,hP⟩:=(rep_hDist hI).exists_rep P
  exact ((rep_mass (hI.reidx r1) (rep_measure (hI.reidx r1) hP)).eq_iff (po r1.stage)).mpr (Eventually.of_forall fun i=>(aP i).mass_eq_one)
lemma exists_mem (P:HDist I):∃ i,i∈supp (measure P):=by simp [exists_mem_supp]
lemma nonempty (P:HDist I):Nonempty I:=⟨(exists_mem P).choose⟩
lemma measure_inj {P Q:HDist I}:measure P=measure Q→P=Q:=by
  intro e
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aP,hP⟩:=(rep_hDist hI).exists_rep P
  obtain ⟨r2,aQ,hQ⟩:=(rep_hDist (hI.reidx r1)).exists_rep Q
  apply ((hP.reidx r2).eq_iff hQ).mpr
  exact (((rep_measure ((hI.reidx r1).reidx r2) (hP.reidx r2)).eq_iff (rep_measure ((hI.reidx r1).reidx r2) hQ)).mp e).mono fun i h=>by
    cases p:aP (r2 i)
    cases q:aQ i
    rw [p,q] at h
    exact (FProb.mk.injEq ..).mpr h
def mk (m:HMeasure I) (h:mass m=1):HDist I :=
  Prog.read { ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) // ρ.2.mass=1 } (fun ρ=>FProb ρ.1.1.2) (fun ρ=>FProb.mk ρ.1.2 ρ.2) (assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>ρ.2.mass=1) (mass m=1) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) h) (HDist I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually (((rep_mass (hI.reidx r1) hm).eq_iff (po r1.stage)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>ρ.2.mass=1) (mass m=1) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2))) (rep_hDist ((hI.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_mk {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    (h:mass m=1) (ah:∀ i,(am i).mass=1) :
    Rep j (mk m h) (fun i=>FProb.mk (am i) (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)) (fun ρ=>ρ.2.mass=1) (mass m=1) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm))
def uniform (s:HFinset I) (h:∃ i,i∈s):HDist I :=
  Prog.read { ρ:((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) // ρ.2.Nonempty } (fun ρ=>FProb ρ.1.1.2) (fun ρ=>FProb.uniform ρ.1.2 ρ.2) (assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) (fun ρ=>ρ.2.Nonempty) (∃ i,i∈s) (push _ _ (HFinset I) (push _ _ (fixed (Type u)) empty I) s) h) (HDist I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually ((tr_nemp (hI.reidx r1) hs).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) (fun ρ=>ρ.2.Nonempty) (∃ i,i∈s) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hs.reidx r2))) (rep_hDist ((hI.reidx r1).reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_uniform {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {s:HFinset I} {as:(i:Sample)→Finset (aI i)} (hs:Rep j s as)
    (h:∃ i,i∈s) (ah:∀ i,(as i).Nonempty) :
    Rep j (uniform s h) (fun i=>FProb.uniform (as i) (ah i)) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((_:PUnit.{1})×(Type u)))×(Finset ρ.2)) (fun ρ=>ρ.2.Nonempty) (∃ i,i∈s) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hs))
def unif (I:Obj) [HFinite I] [Nonempty I]:HDist I :=
  uniform (HFinset.univ I) ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
def dirac (k:I):HDist I :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)) (fun ρ=>FProb ρ.1.2) (fun ρ=>FProb.dirac ρ.2) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) (HDist I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hI.reidx r1)) hk) (rep_hDist (hI.reidx r1)))
set_option maxHeartbeats 1500000 in
lemma rep_dirac {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak) :
    Rep j (dirac k) (fun i=>FProb.dirac (ak i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hk)
def mapArr (P:HDist I) (g:Arr I K):HDist K :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(FProb ρ.1.2)))×(ρ.1.1.2→ρ.1.2)) (fun ρ=>FProb ρ.1.1.2) (fun ρ=>ρ.1.2.map ρ.2) (push _ _ (Arr I K) (push _ _ (HDist I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) P) g) (HDist K) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,aP,hP⟩:=(rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hP.reidx r3)) hg) (rep_hDist ((hK.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_mapArr {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {P:HDist I} {aP:(i:Sample)→FProb (aI i)} (hP:Rep j P aP)
    {g:Arr I K} {ag:(i:Sample)→(aI i)→(aK i)} (hg:Rep j g ag) :
    Rep j (mapArr P g) (fun i=>(aP i).map (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hK) hP) hg)
def map (P:HDist I) (g:I→K):HDist K:=mapArr P (opack g)
def bindArr (P:HDist I) (b:Arr I (HDist K)):HDist K :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(FProb ρ.1.2)))×(ρ.1.1.2→FProb ρ.1.2)) (fun ρ=>FProb ρ.1.1.2) (fun ρ=>ρ.1.2.bind ρ.2) (push _ _ (Arr I (HDist K)) (push _ _ (HDist I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) P) b) (HDist K) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,aP,hP⟩:=(rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3,ab,hb⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_hDist (hK.reidx r2))).exists_rep b
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hP.reidx r3)) hb) (rep_hDist ((hK.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_bindArr {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {P:HDist I} {aP:(i:Sample)→FProb (aI i)} (hP:Rep j P aP)
    {b:Arr I (HDist K)} {ab:(i:Sample)→(aI i)→FProb (aK i)} (hb:Rep j b ab) :
    Rep j (bindArr P b) (fun i=>(aP i).bind (ab i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hK) hP) hb)
def bind (P:HDist I) (b:I→HDist K):HDist K:=bindArr P (opack b)
def prod (P:HDist I) (Q:HDist K):HDist (ProdObj I K) :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(FProb ρ.1.2)))×(FProb ρ.1.2)) (fun ρ=>FProb (ρ.1.1.1.2×ρ.1.1.2)) (fun ρ=>ρ.1.2.prod ρ.2) (push _ _ (HDist K) (push _ _ (HDist I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) K) P) Q) (HDist (ProdObj I K)) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,aP,hP⟩:=(rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3,aQ,hQ⟩:=(rep_hDist (hK.reidx r2)).exists_rep Q
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hK.reidx r2).reidx r3)) (hP.reidx r3)) hQ) (rep_hDist (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3))))
set_option maxHeartbeats 1500000 in
lemma rep_distProd {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {P:HDist I} {aP:(i:Sample)→FProb (aI i)} (hP:Rep j P aP)
    {Q:HDist K} {aQ:(i:Sample)→FProb (aK i)} (hQ:Rep j Q aQ) :
    Rep j (prod P Q) (fun i=>(aP i).prod (aQ i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hK) hP) hQ)
@[simp] theorem measure_mk (m:HMeasure I) (h):measure (mk m h)=m:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  obtain ⟨r2,_,ah⟩:=reindex_of_eventually (((rep_mass (hI.reidx r1) hm).eq_iff (po r1.stage)).mp h)
  exact (rep_measure ((hI.reidx r1).reidx r2) (rep_mk ((hI.reidx r1).reidx r2) (hm.reidx r2) h ah)).unique (hm.reidx r2)
end HDist
def heval (μ:HMeasure I) (f:I→(fixed Real)):(fixed Real) :=
  eval μ (opackOn (HFinset.pred (supp μ)) f)
abbrev hsumOn (s:HFinset I) (f:I→(fixed Real)):(fixed Real):=heval (count s) f
abbrev hsum [HFinite I] (f:I→(fixed Real)):(fixed Real):=hsumOn (HFinset.univ I) f
abbrev hexpect (P:HDist I) (f:I→(fixed Real)):(fixed Real):=heval (HDist.measure P) f
namespace HMeasure
abbrev SupportObj (μ:HMeasure I):=ISub (HFinset.pred (supp μ))
class SlimSupport (μ:HMeasure I):Prop where
  test:Testable (SupportObj μ)
instance (priority:=low) slim_of_testable (μ:HMeasure I) [Testable I]:SlimSupport μ :=
  ⟨inferInstance⟩
open Classical
def pad (m:HMeasure I) (g:Arr (SupportObj m) (fixed ℝ)):Arr I (fixed ℝ) :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(FMeasure ρ.2)))×((Subtype (fun k=>k∈ρ.2.supp))→ℝ)) (fun ρ=>ρ.1.1.2→ℝ) (fun ρ=>fun k=>if w:k∈ρ.1.2.supp then ρ.2 ⟨k,w⟩ else 0) (push _ _ (Arr (SupportObj m) (fixed ℝ)) (push _ _ (HMeasure I) (push _ _ (fixed (Type u)) empty I) m) g) (Arr I (fixed ℝ)) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
    obtain ⟨r2,ag,hg⟩:=(rep_arr (rep_isubtype ((hI.reidx r1)) (HFinset.rep_pred (hI.reidx r1) (rep_supp (hI.reidx r1) hm))) (rep_std r1.stage ℝ)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hm.reidx r2)) hg) (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)))
set_option maxHeartbeats 1500000 in
lemma rep_pad {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {m:HMeasure I} {am:(i:Sample)→FMeasure (aI i)} (hm:Rep j m am)
    {g:Arr (SupportObj m) (fixed ℝ)} {ag:(i:Sample)→(Subtype (fun k=>k∈(am i).supp))→ℝ} (hg:Rep j g ag) :
    Rep j (pad m g) (fun i=>fun k=>if w:k∈(am i).supp then (ag i) ⟨k,w⟩ else 0) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hm) hg)
lemma pad_apply (m:HMeasure I) (g:Arr (SupportObj m) (fixed ℝ)) (k:I)
    (h:k∈HFinset.pred (supp m)):pad m g k=g (isub k h):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  obtain ⟨r2,ag,hg⟩:=(rep_arr (rep_isubtype ((hI.reidx r1)) (HFinset.rep_pred (hI.reidx r1) (rep_supp (hI.reidx r1) hm))) (rep_std r1.stage ℝ)).exists_rep g
  obtain ⟨r3,ak,hk⟩:=(((hI.reidx r1).reidx r2)).exists_rep k
  obtain ⟨r4,_,ah⟩:=reindex_of_eventually ((HFinset.rep_mem (((hI.reidx r1).reidx r2).reidx r3) (rep_supp (((hI.reidx r1).reidx r2).reidx r3) ((hm.reidx r2).reidx r3)) hk).mp (HFinset.mem_pred.mp h))
  have p:=HFinset.rep_pred ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (rep_supp ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hm.reidx r2).reidx r3).reidx r4))
  apply ((rep_ieval ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (rep_std r4.stage ℝ) (rep_pad ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hm.reidx r2).reidx r3).reidx r4) ((hg.reidx r3).reidx r4)) (hk.reidx r4)).eq_iff
    (rep_ieval (rep_isubtype ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) p) (rep_std r4.stage ℝ) ((hg.reidx r3).reidx r4) (rep_isub ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) p (hk.reidx r4) h ah))).mpr
  exact Eventually.of_forall fun i=>dite_eq_left (ah i)
lemma plot_ival {W:Probe} {A:W→Obj.{u}} {p:∀ i,IPred (A i)}
    {x:∀ i,ISub (p i)} (ha:Plot A) (hp:Plot p) (hx:Plot x) :
    Plot (fun i=>ival (x i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hp) hx)
lemma legal_ival {p:IPred I}:Legal (fun i:ISub p=>ival i) :=
  legal_fun fun W _ h=>plot_ival (legal_auto I W) (legal_auto p W) h
lemma legal_subfun {p:IPred I} {A:Type v} {Y:Space} [Law A Y]
    {f:I→A} (hf:Legal f):Legal (fun j:ISub p=>f (ival j)) :=
  legal_fun fun _ _ h=>hf.map (legal_ival.map h)
def padPack (μ:HMeasure I) (f:I→(fixed Real)):(Arr I (fixed Real)) :=
  pad μ (ipack (fun j=>f (ival j)))
lemma padPack_spec (μ:HMeasure I) [SlimSupport μ] {f:I→(fixed Real)} (hf:Legal f)
    (i:I) (hi:i∈supp μ):padPack μ f i=f i:=by
  have:=SlimSupport.test (μ:=μ)
  rw [padPack,pad_apply _ _ _ (HFinset.mem_pred.mpr hi),
    ipack_apply (legal_subfun hf),ival_isub]
end HMeasure
lemma Legal.on_supp (μ:HMeasure I) [SlimSupport μ] {f:I→(fixed Real)} (hf:Legal f) :
    ∃ a:(Arr I (fixed Real)), ∀ i∈supp μ,a i=f i :=
  ⟨_,padPack_spec μ hf⟩
lemma heval_eq_eval (μ:HMeasure I) {f:I→(fixed Real)} (a:(Arr I (fixed Real)))
    (ha:∀ i∈supp μ,a i=f i):heval μ f=eval μ a:=by
  have aux {b:Arr I (fixed ℝ)} (e:∀ k∈supp μ,b k=a k):eval μ b=eval μ a:=by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep μ
    obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
    obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
    have hi:=(((hI.reidx r1).reidx r2).reidx r3)
    have hu:=rep_supp (((hI.reidx r1).reidx r2).reidx r3) ((hm.reidx r2).reidx r3)
    apply ((rep_eval hi ((hm.reidx r2).reidx r3) hg).eq_iff (rep_eval hi ((hm.reidx r2).reidx r3) (hf.reidx r3))).mpr
    have h:=tr_all _ _ (fun k=>k∈supp μ→b k=a k)
      (fun i k=>k∈(am (r2 (r3 i))).supp→ag i k=af (r3 i) k) hi (by
        intro k r a hk
        exact tr_arrow _ _ _ _ (HFinset.rep_mem (hi.reidx r) (hu.reidx r) hk)
          ((rep_ieval (hi.reidx r) (rep_std _ ℝ) (hg.reidx r) hk).eq_iff
            (rep_ieval (hi.reidx r) (rep_std _ ℝ) ((hf.reidx r3).reidx r) hk)))
    exact (h.mp e).mono fun _ he=>FMeasure.congr _ he
  apply aux
  intro i hi
  rw [opackOn_spec ⟨a,fun _ h=>ha _ (HFinset.mem_pred.mp h)⟩ i (HFinset.mem_pred.mpr hi),ha i hi]
lemma heval_arr (m:HMeasure I) (f:Arr I (fixed ℝ)) :
    heval m f=eval m f:=heval_eq_eval m f (fun _ _=>rfl)
lemma rep_heval {j:Stage} {a:Sample→Type u} (hi:Rep j I a)
    {m:HMeasure I} {M:∀ i,FMeasure (a i)} (hm:Rep j m M)
    (f:I→fixed ℝ) (F:∀ i,a i→ℝ)
    (h:∀ (k:I) (r:Reidx j) (x:∀ i,a (r i)),Rep r.stage k x →
      Rep r.stage (f k) (fun i=>F (r i) (x i))) :
    Rep j (heval m f) (fun i=>(M i).eval (F i)) :=
  rep_eval hi hm (opackOn_rep _ _ _ _ _ _ hi (rep_std j ℝ) h _)
lemma plot_supp {W:Probe} {A:W→Obj.{u}} {m:∀ i,HMeasure (A i)}
    (ha:Plot A) (hm:Plot m):Plot (fun i=>supp (m i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm)
lemma plot_pred {W:Probe} {A:W→Obj.{u}} {s:∀ i,HFinset (A i)}
    (ha:Plot A) (hs:Plot s):Plot (fun i=>HFinset.pred (s i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hs)
lemma plot_support {W:Probe} {A:W→Obj.{u}} {m:∀ i,HMeasure (A i)}
    (ha:Plot A) (hm:Plot m):Plot (fun i=>SupportObj (m i)) :=
  plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) (plot_pred ha (plot_supp ha hm)))
lemma plot_pad {W:Probe} {A:W→Obj.{u}} {m:∀ i,HMeasure (A i)}
    {g:∀ i,Arr (SupportObj (m i)) (fixed ℝ)} (ha:Plot A) (hm:Plot m) (hg:Plot g) :
    Plot (fun i=>pad (m i) (g i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm) hg)
lemma plot_eval {W:Probe} {A:W→Obj.{u}} {m:∀ i,HMeasure (A i)}
    {f:∀ i,Arr (A i) (fixed ℝ)} (ha:Plot A) (hm:Plot m) (hf:Plot f) :
    Plot (fun i=>eval (m i) (f i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm) hf)
lemma plot_heval {P:Probe} {K:P→Obj} {μ:∀ i,HMeasure (K i)}
    [∀ i,SlimSupport (μ i)] {f:∀ i,K i→(fixed Real)}
    (lK:Plot K) (lμ:Plot μ) (lf:Plot f) :
    Plot (fun i=>heval (μ i) (f i)):=by
  rw [funext fun i=>heval_eq_eval _ _ (padPack_spec (μ i) (lf.legal i))]
  have:∀ i,Testable (SupportObj (μ i)):=fun _=>SlimSupport.test
  refine plot_eval lK lμ (plot_pad lK lμ (plot_ipack (plot_support lK lμ) (legal_auto (fixed ℝ) P) ?_))
  exact plot_fun fun W r x hx=>(lf.reindex r).app
    (plot_ival (lK.reindex r) ((plot_pred lK (plot_supp lK lμ)).reindex r) hx)
lemma legalK {X:Type u} {Y:Type v} {U V:Space} [Law X U] [Law Y V] [AllLegal Y]
    (y:Y):Legal (fun _:X=>y):=legal_fun fun W _ _=>legal_auto y W
lemma legalR₂ {f g:I→fixed ℝ} (b:ℝ→ℝ→ℝ) (hf:Legal f) (hg:Legal g) :
    Legal (fun k=>Lift.map₂ b (f k) (g k)) :=
  legal_fun fun _ _ h=>Lift.plot_map₂ b (hf.map h) (hg.map h)
lemma legalR_sq {f:I→fixed ℝ} (hf:Legal f):Legal (fun k=>f k^2) :=
  legal_fun fun _ _ h=>Lift.plot_map (fun x:ℝ=>x^2) (hf.map h)
section
variable (μ:HMeasure I)
lemma heval_const (c:fixed ℝ):heval μ (fun _=>c)=mass μ*c:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep μ
  obtain ⟨r2,ac,hc⟩:=(rep_std r1.stage ℝ).exists_rep c
  have hI:=((hI.reidx r1).reidx r2)
  have hm:=(hm.reidx r2)
  apply ((rep_heval hI hm (fun _=>c) (fun i _=>ac i) (fun _ r _ _=>hc.reidx r)).eq_iff
    (pm (rep_mass hI hm) hc)).mpr
  exact Eventually.of_forall fun _=>FMeasure.eval_const _ _
@[simp] theorem heval_one:heval μ (fun _=>1)=mass μ:=by rw [heval_const,mul_one]
@[simp] theorem heval_zero:heval μ (fun _=>0)=0:=by rw [heval_const,mul_zero]
lemma hexpect_const (P:HDist I) (c:(fixed Real)):hexpect P (fun _=>c)=c:=by
  rw [hexpect,heval_const,HDist.mass_eq,one_mul]
section
variable [SlimSupport μ] {f g:I→(fixed Real)}
lemma heval_mono_on (hf:Legal f) (hg:Legal g) :
    (∀ i∈supp μ,f i≤g i)→heval μ f≤heval μ g:=by
  obtain ⟨a,ha⟩:=hf.on_supp μ
  obtain ⟨b,hb⟩:=hg.on_supp μ
  rw [heval_eq_eval _ a ha,heval_eq_eval _ b hb]
  intro h
  have t:∀ i∈supp μ,a i≤b i:=by
    intro i hi
    rw [ha i hi,hb i hi]
    exact h i hi
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep μ
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hm:=((hm.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  apply (ple (rep_eval hI hm hf) (rep_eval hI hm hg)).mpr
  have hsup:=rep_supp hI hm
  have v:=tr_all _ _ (fun k=>k∈supp μ→a k≤b k)
    (fun i k=>k∈(am (r2 (r3 i))).supp→af (r3 i) k≤ag i k) hI (by
      intro k r x hx
      exact tr_arrow _ _ _ _ (HFinset.rep_mem (hI.reidx r) (hsup.reidx r) hx)
        (ple (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx)
          (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx)))
  exact (v.mp t).mono fun _ e=>FMeasure.mono_on _ e
lemma heval_mono (hf:Legal f) (hg:Legal g) (h:∀ i,f i≤g i) :
    heval μ f≤heval μ g:=heval_mono_on μ hf hg fun i _=>h i
lemma heval_congr (hf:Legal f) (hg:Legal g) (h:∀ i∈supp μ,f i=g i) :
    heval μ f=heval μ g :=
  (heval_mono_on μ hf hg fun i hi=>(h i hi).le).antisymm
    (heval_mono_on μ hg hf fun i hi=>(h i hi).ge)
lemma heval_add (hf:Legal f) (hg:Legal g) :
    heval μ (fun i=>f i+g i)=heval μ f+heval μ g:=by
  obtain ⟨a,ha⟩:=hf.on_supp μ
  obtain ⟨b,hb⟩:=hg.on_supp μ
  rw [← heval_congr μ (f:=fun i=>a i+b i) (g:=fun i=>f i+g i)
    (legalR₂ (· + ·) (legal_ieval_const a) (legal_ieval_const b)) (legalR₂ (· + ·) hf hg)
    (fun i hi=>by rw [ha i hi,hb i hi]),heval_eq_eval _ a ha,heval_eq_eval _ b hb]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep μ
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hm:=((hm.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  have u:=rep_heval hI hm (fun k=>a k+b k) (fun i k=>af (r3 i) k+ag i k)
    (fun _ r _ hx=>pa (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx)
      (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx))
  exact (u.eq_iff (pa (rep_eval hI hm hf) (rep_eval hI hm hg))).mpr
    (Eventually.of_forall fun _=>FMeasure.eval_add _ _ _)
lemma heval_sub (hf:Legal f) (hg:Legal g) :
    heval μ (fun i=>f i - g i)=heval μ f - heval μ g:=by
  rw [eq_sub_iff_add_eq, ← heval_add μ (f:=fun i=>f i - g i) (legalR₂ (· - ·) hf hg) hg]
  simp
lemma heval_mul (c:fixed ℝ) (hf:Legal f) :
    heval μ (fun i=>c*f i)=c*heval μ f:=by
  obtain ⟨a,ha⟩:=hf.on_supp μ
  rw [← heval_congr μ (f:=fun i=>c*a i) (g:=fun i=>c*f i)
    (legalR₂ (· * ·) (legalK c) (legal_ieval_const a)) (legalR₂ (· * ·) (legalK c) hf)
    (fun i hi=>by rw [ha i hi]),heval_eq_eval _ a ha]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep μ
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3,ac,hc⟩:=(rep_std r2.stage ℝ).exists_rep c
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hm:=((hm.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  have u:=rep_heval hI hm (fun k=>c*a k) (fun i k=>ac i*af (r3 i) k)
    (fun _ r _ hx=>pm (hc.reidx r) (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx))
  exact (u.eq_iff (pm hc (rep_eval hI hm hf))).mpr
    (Eventually.of_forall fun _=>FMeasure.eval_mul _ _ _)
lemma heval_cs (hf:Legal f) (hg:Legal g) :
    heval μ (fun i=>f i*g i)^2 ≤
      heval μ (fun i=>f i^2)*heval μ (fun i=>g i^2):=by
  obtain ⟨a,ha⟩:=hf.on_supp μ
  obtain ⟨b,hb⟩:=hg.on_supp μ
  have la:=legal_ieval_const a
  have lb:=legal_ieval_const b
  rw [← heval_congr μ (f:=fun i=>a i*b i) (g:=fun i=>f i*g i)
      (legalR₂ (· * ·) la lb) (legalR₂ (· * ·) hf hg) (fun i hi=>by rw [ha i hi,hb i hi]),
    ← heval_congr μ (legalR_sq la) (legalR_sq hf) (fun i hi=>by rw [ha i hi]),
    ← heval_congr μ (legalR_sq lb) (legalR_sq hg) (fun i hi=>by rw [hb i hi])]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep μ
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep a
  obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep b
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hm:=((hm.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  have u:=rep_heval hI hm (fun k=>a k*b k) (fun i k=>af (r3 i) k*ag i k)
    (fun _ r _ hx=>pm (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx)
      (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx))
  have v:=rep_heval hI hm (fun k=>a k^2) (fun i k=>af (r3 i) k^2)
    (fun _ r _ hx=>pnp 2 (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hf.reidx r) hx))
  have w:=rep_heval hI hm (fun k=>b k^2) (fun i k=>ag i k^2)
    (fun _ r _ hx=>pnp 2 (rep_ieval (hI.reidx r) (rep_std _ ℝ) (hg.reidx r) hx))
  exact (ple (pnp 2 u) (pm v w)).mpr (Eventually.of_forall fun _=>FMeasure.cs _ _ _)
end
end
variable {K:Obj.{v}}
section
variable [Testable I] {f:I→fixed ℝ} (m:HMeasure I)
lemma heval_dirac (i:I) (hf:Legal f):heval (dirac i) f=f i:=by
  obtain ⟨f,rfl⟩:=hf.internal
  rw [heval_arr]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ak,hk⟩:=hI.exists_rep i
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
  have hI:=((hI.reidx r1).reidx r2)
  have hk:=(hk.reidx r2)
  exact (rep_eval hI (rep_dirac hI hk) hf).unique (rep_ieval hI (rep_std _ ℝ) hf hk)
lemma heval_normalize (h) (hf:Legal f) :
    hexpect (normalize m h) f=heval m f/mass m:=by
  obtain ⟨f,rfl⟩:=hf.internal
  rw [hexpect,heval_arr,heval_arr]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,am,hm⟩:=(rep_hMeasure hI).exists_rep m
  obtain ⟨r2,af,hf⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage ℝ)).exists_rep f
  obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((plt (pz r2.stage) (rep_mass ((hI.reidx r1).reidx r2) (hm.reidx r2))).mp h)
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hm:=((hm.reidx r2).reidx r3)
  have hf:=(hf.reidx r3)
  apply ((rep_eval hI (HDist.rep_measure hI (rep_normalize hI hm h ah)) hf).eq_iff
    (pd (rep_eval hI hm hf) (rep_mass hI hm))).mpr
  exact Eventually.of_forall fun i=>FMeasure.eval_normalize _ (ah i) _
variable [Testable K] {k:K→fixed ℝ}
lemma heval_map {g:I→K} (hg:Legal g) (hk:Legal k) :
    heval (HMeasure.map m g) k=heval m (fun i=>k (g i)):=by
  obtain ⟨g,rfl⟩:=hg.internal
  obtain ⟨k,rfl⟩:=hk.internal
  rw [heval_arr,HMeasure.map,opack_arr]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep g
  obtain ⟨r4,ak,hk⟩:=(rep_arr ((hK.reidx r2).reidx r3) (rep_std r3.stage ℝ)).exists_rep k
  have hI:=((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK:=(((hK.reidx r2).reidx r3).reidx r4)
  have hm:=((hm.reidx r3).reidx r4)
  have hg:=(hg.reidx r4)
  apply (rep_eval hK (rep_mapArr hI hK hm hg) hk).unique
  exact rep_heval hI hm _ (fun i x=>ak i (ag (r4 i) x))
    (fun _ r _ hx=>rep_ieval (hK.reidx r) (rep_std _ ℝ) (hk.reidx r)
      (rep_ieval (hI.reidx r) (hK.reidx r) (hg.reidx r) hx))
lemma heval_bind {ν:I→HMeasure K} (hν:Legal ν) (hk:Legal k) :
    heval (bind m ν) k=heval m (fun i=>heval (ν i) k):=by
  obtain ⟨b,rfl⟩:=hν.internal
  obtain ⟨k,rfl⟩:=hk.internal
  simp only [heval_arr,HMeasure.bind,opack_arr]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,ab,hb⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
  obtain ⟨r4,ak,hk⟩:=(rep_arr ((hK.reidx r2).reidx r3) (rep_std r3.stage ℝ)).exists_rep k
  have hI:=((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK:=(((hK.reidx r2).reidx r3).reidx r4)
  have hm:=((hm.reidx r3).reidx r4)
  have hb:=(hb.reidx r4)
  apply (rep_eval hK (rep_bindArr hI hK hm hb) hk).unique
  exact rep_heval hI hm _ (fun i x=>(ab (r4 i) x).eval (ak i))
    (fun _ r _ hx=>rep_eval (hK.reidx r)
      (rep_ieval (hI.reidx r) (rep_hMeasure (hK.reidx r)) (hb.reidx r) hx) (hk.reidx r))
end
private lemma supp_product {A:Type u} {B:Type v} (μ:FMeasure A) (ν:FMeasure B) :
    (μ.prod ν).supp=μ.supp ×ˢ ν.supp:=by
  classical
  ext ⟨i,j⟩
  rw [Finset.mem_product,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,
    ← mul_ne_zero_iff]
  refine iff_of_eq (congrArg (· ≠ (0:ℝ)) ?_)
  rw [FMeasure.weight,FMeasure.eval_prod, ← μ.spike]
  congr 1;funext x
  by_cases h:i=x
  · subst x;simp [FMeasure.weight]
  · simp [h]
lemma HMeasure.supp_prod (m:HMeasure I) (n:HMeasure K) :
    supp (prod m n)=HFinset.product (supp m) (supp n):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,an,hn⟩:=(rep_hMeasure (hK.reidx r2)).exists_rep n
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hK:=((hK.reidx r2).reidx r3)
  have hm:=(hm.reidx r3)
  exact ((rep_supp (rep_prod hI hK) (rep_measureProd hI hK hm hn)).eq_iff
    (HFinset.rep_product hI hK (rep_supp hI hm) (rep_supp hK hn))).mpr
      (Eventually.of_forall fun _=>supp_product _ _)
lemma HMeasure.prod_mem {m:HMeasure I} {n:HMeasure K} {k:I} {l:K}
    (hi:k∈supp m) (hj:l∈supp n):ipair k l∈supp (prod m n):=by
  rw [supp_prod]
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,an,hn⟩:=(rep_hMeasure (hK.reidx r2)).exists_rep n
  obtain ⟨r4,ak,hk⟩:=((((hI.reidx r1).reidx r2).reidx r3)).exists_rep k
  obtain ⟨r5,al,hl⟩:=((((hK.reidx r2).reidx r3).reidx r4)).exists_rep l
  have hI:=(((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have hK:=((((hK.reidx r2).reidx r3).reidx r4).reidx r5)
  have hm:=(((hm.reidx r3).reidx r4).reidx r5)
  have hn:=((hn.reidx r4).reidx r5)
  have hk:=(hk.reidx r5)
  have s:=rep_supp hI hm
  have t:=rep_supp hK hn
  apply (HFinset.rep_mem (rep_prod hI hK) (HFinset.rep_product hI hK s t) (rep_ipair hI hK hk hl)).mpr
  exact (((HFinset.rep_mem hI s hk).mp hi).and ((HFinset.rep_mem hK t hl).mp hj)).mono
    fun _ h=>Finset.mem_product.mpr h
lemma hcard_prod (I:Obj.{u}) (K:Obj.{v}) :
    hcard (ProdObj I K)=hcard I*hcard K:=by
  obtain ⟨_,_,_,h,g⟩:=pair_rep_hy I K
  exact ((rep_hcard (rep_prod h g)).eq_iff (pm (rep_hcard h) (rep_hcard g))).mpr
    (Eventually.of_forall fun _=>Nat.card_prod _ _)
lemma HFinset.card_product (s:HFinset I) (t:HFinset K) :
    HFinset.card (HFinset.product s t)=HFinset.card s*HFinset.card t:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,as,hs⟩:=(rep_hFinset (hI.reidx r1)).exists_rep s
  obtain ⟨r3,aT,ht⟩:=(rep_hFinset (hK.reidx r2)).exists_rep t
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hK:=((hK.reidx r2).reidx r3)
  have hs:=(hs.reidx r3)
  exact ((HFinset.rep_card (rep_prod hI hK) (HFinset.rep_product hI hK hs ht)).eq_iff
    (pm (HFinset.rep_card hI hs) (HFinset.rep_card hK ht))).mpr
      (Eventually.of_forall fun _=>Finset.card_product _ _)
instance slim_prod (m:HMeasure I) (n:HMeasure K) [SlimSupport m] [SlimSupport n] :
    SlimSupport (prod m n):=by
  have:Testable (SupportObj m):=SlimSupport.test
  have:Testable (SupportObj n):=SlimSupport.test
  refine ⟨inferInstance,?_⟩
  have h:hcard (SupportObj (prod m n))=hcard (ProdObj (SupportObj m) (SupportObj n)):=by
    unfold SupportObj
    rw [supp_prod,HFinset.hcard_sub,HFinset.card_product,hcard_prod,HFinset.hcard_sub,HFinset.hcard_sub]
  rw [h]
  exact Testable.card
variable {K:Obj.{v}}
lemma legal_ipair:Legal (fun i:I=>fun k:K=>ipair i k) :=
  legal_fun fun _ _ hi=>plot_fun fun W r _ hk=>plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto I W)) (legal_auto K W)) (hi.reindex r)) hk)
lemma legal_ifst:Legal (fun z:ProdObj I K=>ifst z) :=
  legal_fun fun W _ hz=>plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) (legal_auto I W)) (legal_auto K W)) hz)
lemma legal_isnd:Legal (fun z:ProdObj I K=>isnd z) :=
  legal_fun fun W _ hz=>plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) (legal_auto I W)) (legal_auto K W)) hz)
lemma Legal.uncurryPair {A:Type w} {Y:Space} [Law A Y]
    {f:I→K→A} (hf:Legal f):Legal (fun z=>f (ifst z) (isnd z)) :=
  legal_fun fun _ _ h=>(hf.map (legal_ifst.map h)).app (legal_isnd.map h)
lemma Legal.curryPair {A:Type w} {Y:Space} [Law A Y]
    {f:ProdObj I K→A} (hf:Legal f):Legal (fun i k=>f (ipair i k)) :=
  legal_fun fun _ _ h=>plot_fun fun _ r _ hk=>hf.map ((legal_ipair.map (h.reindex r)).app hk)
lemma Legal.flipPair {A:Type w} {Y:Space} [Law A Y]
    {f:I→K→A} (hf:Legal f):Legal (fun k i=>f i k) :=
  legal_fun fun _ _ hk=>plot_fun fun _ r _ hi=>(hf.map hi).app (hk.reindex r)
lemma Legal.innerEval (n:HMeasure K) [SlimSupport n]
    {f:I→K→fixed ℝ} (hf:Legal f):Legal (fun i=>heval n (f i)) :=
  legal_fun fun W _ h=>plot_heval (legal_auto K W) (legal_auto n W) (hf.map h)
private lemma eval_both (m:HMeasure I) (n:HMeasure K) (a:Arr (ProdObj I K) (fixed ℝ)) :
    eval (prod m n) a=heval m (fun i=>heval n (fun k=>a (ipair i k))) ∧
    eval (prod m n) a=heval n (fun k=>heval m (fun i=>a (ipair i k))):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
  obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3,an,hn⟩:=(rep_hMeasure (hK.reidx r2)).exists_rep n
  obtain ⟨r4,aa,ha⟩:=(rep_arr (rep_prod (((hI.reidx r1).reidx r2).reidx r3) ((hK.reidx r2).reidx r3)) (rep_std r3.stage ℝ)).exists_rep a
  have hI:=((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK:=(((hK.reidx r2).reidx r3).reidx r4)
  have hm:=((hm.reidx r3).reidx r4)
  have hn:=(hn.reidx r4)
  have e:=rep_eval (rep_prod hI hK) (rep_measureProd hI hK hm hn) ha
  constructor
  · apply e.unique
    refine rep_heval hI hm _ (fun i x=>(an (r4 i)).eval (fun y=>aa i (x,y))) ?_
    intro x r X hx
    refine rep_heval (hK.reidx r) (hn.reidx r) _ (fun i y=>aa (r i) (X i,y)) ?_
    intro y s Y hy
    have u:=(hI.reidx r).reidx s
    have v:=(hK.reidx r).reidx s
    exact rep_ieval (rep_prod u v) (rep_std _ ℝ) ((ha.reidx r).reidx s) (rep_ipair u v (hx.reidx s) hy)
  · have l:=rep_heval hK hn (fun k=>heval m (fun i=>a (ipair i k)))
      (fun i y=>(am (r3 (r4 i))).eval (fun x=>aa i (x,y))) (by
        intro y r Y hy
        refine rep_heval (hI.reidx r) (hm.reidx r) _ (fun i x=>aa (r i) (x,Y i)) ?_
        intro x s X hx
        have u:=(hI.reidx r).reidx s
        have v:=(hK.reidx r).reidx s
        exact rep_ieval (rep_prod u v) (rep_std _ ℝ) ((ha.reidx r).reidx s) (rep_ipair u v hx (hy.reidx s)))
    exact (e.eq_iff l).mpr (Eventually.of_forall fun i =>
      FMeasure.eval_comm _ _ (fun x y=>aa i (x,y)))
lemma heval_prod (μ:HMeasure I) (ν:HMeasure K) [SlimSupport μ] [SlimSupport ν]
    {f:ProdObj I K→fixed ℝ} (hf:Legal f) :
    heval (prod μ ν) f=heval μ (fun i=>heval ν (fun k=>f (ipair i k))):=by
  obtain ⟨a,ha⟩:=hf.on_supp (prod μ ν)
  have la:=(legal_ieval_const a).curryPair
  have l:=hf.curryPair
  rw [heval_eq_eval _ a ha,(eval_both μ ν a).1]
  exact heval_congr μ (la.innerEval ν) (l.innerEval ν) fun i hi =>
    heval_congr ν (la.app (legal_auto i)) (l.app (legal_auto i)) (fun _ hj=>ha _ (prod_mem hi hj))
lemma Legal.internal_pair [Testable (ProdObj I K)] {L:Obj}
    {f:I→K→L} (hf:Legal f) :
    ∃ g:Arr (ProdObj I K) L,f=fun i j=>g (ipair i j):=by
  obtain ⟨g,h⟩:=hf.uncurryPair.internal
  exact ⟨g,by rw [← h];simp⟩
lemma heval_comm (μ:HMeasure I) (ν:HMeasure K) [SlimSupport μ] [SlimSupport ν]
    {f:I→K→fixed ℝ} (hf:Legal f) :
    heval μ (fun i=>heval ν (f i))=heval ν (fun k=>heval μ (fun i=>f i k)):=by
  obtain ⟨a,ha⟩:=hf.uncurryPair.on_supp (prod μ ν)
  have h i k (hi:i∈supp μ) (hj:k∈supp ν):a (ipair i k)=f i k :=
    by simpa using ha _ (prod_mem hi hj)
  have l:=(legal_ieval_const a).curryPair
  have e:=eval_both μ ν a
  refine Eq.trans ?_ ((e.1.symm.trans e.2).trans ?_)
  · exact heval_congr μ (hf.innerEval ν) (l.innerEval ν) fun i hi =>
      heval_congr ν (hf.app (legal_auto i)) (l.app (legal_auto i)) (fun k hk=>(h i k hi hk).symm)
  · exact heval_congr ν (l.flipPair.innerEval μ) (hf.flipPair.innerEval μ) fun k hk =>
      heval_congr μ (l.flipPair.app (legal_auto k)) (hf.flipPair.app (legal_auto k)) (fun i hi=>h i k hi hk)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
open Growth HMeasure
variable {I:Obj.{u}} {J:Obj.{v}} {G:Scale}
class Scale.ModMass (G:Scale) (μ:HMeasure I):Prop where
  bound:G.Mod (mass μ)
lemma Scale.mod_mass (G:Scale) (μ:HMeasure I) [G.ModMass μ]:G.Mod (mass μ) :=
  ModMass.bound
instance (G:Scale) (P:HDist I):G.ModMass (HDist.measure P) :=
  ⟨by rw [HDist.mass_eq];exact G.mod_one⟩
instance (G:Scale) (i:I):G.ModMass (dirac i) :=
  ⟨by rw [mass_dirac];exact G.mod_one⟩
instance (μ:HMeasure I) (ν:HMeasure J) [G.ModMass μ] [G.ModMass ν] :
    G.ModMass (prod μ ν) :=
  ⟨by rw [mass_prod];exact (G.mod_mass μ).mul (G.mod_mass ν)⟩
instance (μ:HMeasure I) [G.ModMass μ] (k:I→J):G.ModMass (HMeasure.map μ k) :=
  ⟨by rw [mass_map];exact G.mod_mass μ⟩
section
variable (μ:HMeasure I) [SlimSupport μ] {f g:I→(fixed Real)}
omit [SlimSupport μ] in
private lemma bounds_aux (f:(Arr I (fixed Real))) :
    (mass μ=0∧eval μ f=0) ∨
    (0 < mass μ ∧ ∃ i∈supp μ, ∃ j∈supp μ,
      mass μ*f i≤eval μ f∧eval μ f ≤ mass μ*f j):=by
  obtain ⟨j,a,hi⟩:=exists_rep_hy I
  obtain ⟨r,m,hm⟩:=(rep_hMeasure hi).exists_rep μ
  obtain ⟨t,b,hb⟩:=(rep_arr (hi.reidx r) (rep_std _ ℝ)).exists_rep f
  have u:=(hi.reidx r).reidx t
  have v:=hm.reidx t
  have w:=rep_mass u v
  have e:=rep_eval u v hb
  rcases (mass_nonneg μ).eq_or_lt with z|z
  · left
    refine ⟨z.symm,(e.eq_iff (pz _)).mpr ?_⟩
    filter_upwards [(w.eq_iff (pz _)).mp z.symm] with i h
    have q:(m (t i)).supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (by rw [FMeasure.supp_nonempty_iff,h];simp)
    simp [FMeasure.eval_eq,q]
  right
  obtain ⟨s,_,hs⟩:=reindex_of_eventually ((plt (pz _) w).mp z)
  have hi:=u.reidx s
  have hu:=(rep_supp u v).reidx s
  have ne i:=(m (t (s i))).supp_nonempty_iff.mpr (hs i)
  choose x hx hmin using fun i=>Finset.exists_min_image _ (b (s i)) (ne i)
  choose y hy hmax using fun i=>Finset.exists_max_image _ (b (s i)) (ne i)
  obtain ⟨l,hl⟩:=hi.exists_represented x
  obtain ⟨k,hk⟩:=hi.exists_represented y
  refine ⟨z,l,(HFinset.rep_mem hi hu hl).mpr (Eventually.of_forall hx),
    k,(HFinset.rep_mem hi hu hk).mpr (Eventually.of_forall hy),?_,?_⟩
  · apply (ple (pm (w.reidx s) (rep_ieval hi (rep_std _ ℝ) (hb.reidx s) hl)) (e.reidx s)).mpr
    exact Eventually.of_forall fun i=>by
      rw [← FMeasure.eval_const]
      exact FMeasure.mono_on _ (hmin i)
  · apply (ple (e.reidx s) (pm (w.reidx s) (rep_ieval hi (rep_std _ ℝ) (hb.reidx s) hk))).mpr
    exact Eventually.of_forall fun i=>by
      rw [← FMeasure.eval_const]
      exact FMeasure.mono_on _ (hmax i)
lemma heval_bounds (hf:Legal f) :
    (mass μ=0∧heval μ f=0) ∨
    (0 < mass μ ∧ ∃ i∈supp μ, ∃ j∈supp μ,
      mass μ*f i≤heval μ f∧heval μ f ≤ mass μ*f j):=by
  obtain ⟨a,ha⟩:=hf.on_supp μ
  rw [heval_eq_eval _ _ ha]
  rcases bounds_aux μ a with h | ⟨p,i,hi,j,hj,k⟩
  · exact Or.inl h
  · right
    exact ⟨p,i,hi,j,hj,by rwa [← ha i hi, ← ha j hj]⟩
lemma heval_mod [G.ModMass μ] (hf:Legal f) (h:∀ i∈supp μ,G.Mod (f i)) :
    G.Mod (heval μ f):=by
  rcases heval_bounds μ hf with h₀ | ⟨_,i,hi,j,hj,hb⟩
  · rw [h₀.2];exact G.mod_zero
  · have u:=(G.mod_mass μ).mul (h i hi)
    have v:=(G.mod_mass μ).mul (h j hj)
    rcases le_total (heval μ f) 0 with e|e
    · exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonpos e,abs_of_nonpos (hb.1.trans e)]
                                           exact neg_le_neg hb.1)) u
    · exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg e,abs_of_nonneg (e.trans hb.2)]
                                           exact hb.2)) v
lemma heval_ale {s:(fixed Real)} (hm:Grow s (mass μ) 1)
    (hf:Legal f) (hg:Legal g) (h:∀ i∈supp μ,AlmostLE s (f i) (g i)) :
    AlmostLE s (heval μ f) (heval μ g):=by
  have b:=heval_bounds μ (f:=fun i=>f i - g i) (legalR₂ (· - ·) hf hg)
  rw [heval_sub μ hf hg] at b
  rcases b with h₀ | ⟨p,_,_,j,hj,_,hb⟩
  · exact AlmostLE.of_le (sub_nonpos.mp h₀.2.le)
  · have w:=(h j hj).mul_left_nonneg p.le hm
    apply Grow.trans_much _ w
    apply Grow.of_abs_le
    rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..),← mul_sub]
    exact max_le_max_right _ hb
lemma heval_aeq {s:(fixed Real)} (hm:Grow s (mass μ) 1)
    (hf:Legal f) (hg:Legal g) (h:∀ i∈supp μ,AlmostEq s (f i) (g i)) :
    AlmostEq s (heval μ f) (heval μ g):=by
  exact (heval_ale μ hm hf hg (fun i hi=>(h i hi).le)).antisymm
    (heval_ale μ hm hg hf (fun i hi=>(h i hi).symm.le))
end
def reval (μ:HMeasure I) [G.ModMass μ] (f:I→G.R):G.R:=by
  classical
  exact if h:∃ g:I→(fixed Real),Legal g ∧ ∀ i∈supp μ,AlmostEq G.v (g i) (f i).val
    then G.res (heval μ h.choose) else 0
abbrev rexpect (P:HDist I) (f:I→G.R):G.R :=
  reval (HDist.measure P) f
section
variable (μ:HMeasure I) [SlimSupport μ] [G.ModMass μ]
lemma reval_approx_on {f:I→G.R} {g:I→(fixed Real)} (hg:Legal g)
    (h:∀ i∈supp μ,AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (heval μ g) (reval μ f).val:=by
  have e:=Exists.intro g (And.intro hg h) (p:=fun g:I→(fixed Real) =>
    Legal g ∧ ∀ i∈supp μ,AlmostEq G.v (g i) (f i).val)
  have t:=heval_aeq μ (G.mod_mass μ) hg e.choose_spec.1
    (fun i hi=>(h i hi).trans (e.choose_spec.2 i hi).symm)
  have b:=heval_mod μ (G:=G) e.choose_spec.1 (fun i hi =>
    AlmostEq.bounded (e.choose_spec.2 i hi) (f i).mod)
  have q:reval μ f=G.res (heval μ e.choose):=dif_pos e
  rw [q]
  exact t.trans (Scale.res_approx b)
lemma reval_approx {f:I→G.R} {g:I→(fixed Real)} (hg:Legal g)
    (h:∀ i,AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (heval μ g) (reval μ f).val :=
  reval_approx_on μ hg fun i _=>h i
lemma reval_res_on {g:I→(fixed Real)} (hg:Legal g) (hm:∀ i∈supp μ,G.Mod (g i)) :
    reval μ (fun i=>G.res (g i))=G.res (heval μ g) :=
  (Scale.res_eq (reval_approx_on μ hg (fun i hi=>Scale.res_approx (hm i hi)))).symm
lemma reval_res {g:I→(fixed Real)} (hg:Legal g) (hm:∀ i,G.Mod (g i)) :
    reval μ (fun i=>G.res (g i))=G.res (heval μ g) :=
  reval_res_on μ hg (fun i _=>hm i)
end
lemma plot_reval {P:Probe} {K:P→Obj} {μ:∀ i,HMeasure (K i)}
    [∀ i,SlimSupport (μ i)] {f:∀ i,K i→G.R} {mass:∀ i,G.ModMass (μ i)}
    (lK:Plot K) (lμ:Plot μ) (lf:Plot f) :
    Plot (fun i=>reval (μ i) (f i)):=by
  have:∀ i,Testable (SupportObj (μ i)):=fun _=>SlimSupport.test
  have sk:=plot_support lK lμ
  have lp:Plot (fun i=>fun x:SupportObj (μ i)=>f i (ival x)) :=
    plot_fun fun _ r _ hx=>(lf.reindex r).app
      (plot_ival (lK.reindex r) ((plot_pred lK (plot_supp lK lμ)).reindex r) hx)
  obtain ⟨g,hg,h⟩:=Legal.approxRes2 (J:=fun i=>SupportObj (μ i))
    (plot_iff_legal.mp lp) (plot_iff_legal.mp sk)
  have e:=plot_pad lK lμ (plot_iff_legal.mpr hg)
  have w:=((legal_ieval.map lK).app (legal_auto (fixed ℝ) P)).app e
  apply plot_iff_legal.mpr (legal_of_approx (fun i=>heval (μ i) (pad (μ i) (g i)))
    (plot_iff_legal.mp (plot_heval lK lμ w)) ?_)
  intro i
  apply reval_approx_on (μ i) (legal_ieval_const _)
  intro x hx
  have t:=HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ t]
  simpa only [ival_isub] using h i (isub x t)
lemma Legal.innerReval (n:HMeasure J) [SlimSupport n] [G.ModMass n]
    {f:I→J→G.R} (hf:Legal f):Legal (fun i=>reval n (f i)) :=
  legal_fun fun W _ h=>plot_reval (legal_auto J W) (legal_auto n W) (hf.map h)
lemma legal_bin {A:Type v} {Y:Space} [Law A Y] {f g:I→A} {b:A→A→A}
    (l:Legal b) (hf:Legal f) (hg:Legal g):Legal (fun i=>b (f i) (g i)) :=
  legal_fun fun _ _ h=>(l.map (hf.map h)).app (hg.map h)
lemma Legal.approxRes_on (μ:HMeasure I) [SlimSupport μ] {f:I→G.R} (hf:Legal f) :
    ∃ g:(Arr I (fixed Real)), ∀ x∈supp μ,AlmostEq G.v (g x) (f x).val:=by
  have:Testable (SupportObj μ):=SlimSupport.test
  obtain ⟨g,h⟩:=Legal.approxRes (f:=fun x:SupportObj μ=>f (ival x)) (legal_subfun hf)
  refine ⟨pad μ g,fun x hx => ?_⟩
  have e:=HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ e]
  simpa only [ival_isub] using h (isub x e)
section
variable (μ:HMeasure I) [SlimSupport μ] [G.ModMass μ] {f g:I→G.R}
lemma reval_mono_on (hf:Legal f) (hg:Legal g) (h:∀ i∈supp μ,f i≤g i) :
    reval μ f≤reval μ g:=by
  obtain ⟨a,ha⟩:=hf.approxRes_on μ
  obtain ⟨b,hb⟩:=hg.approxRes_on μ
  have la:=legal_ieval_const a
  have lb:=legal_ieval_const b
  have s:=reval_approx_on μ la ha
  have t:=reval_approx_on μ lb hb
  have u:=heval_ale μ (G.mod_mass μ) la lb
    (fun i hi=>((ha i hi).congr_le (hb i hi)).mpr (Scale.R.le_iff.mp (h i hi)))
  exact Scale.R.le_iff.mpr ((s.congr_le t).mp u)
lemma reval_mono (hf:Legal f) (hg:Legal g) (h:∀ i,f i≤g i) :
    reval μ f≤reval μ g:=reval_mono_on μ hf hg fun i _=>h i
lemma reval_congr (hf:Legal f) (hg:Legal g) (h:∀ i∈supp μ,f i=g i) :
    reval μ f=reval μ g :=
  (reval_mono_on μ hf hg fun i hi=>(h i hi).le).antisymm
    (reval_mono_on μ hg hf fun i hi=>(h i hi).ge)
lemma reval_const (c:G.R):reval μ (fun _=>c)=G.res (mass μ)*c:=by
  simpa only [Scale.res_val,heval_const,Scale.res_mul (G.mod_mass μ) c.mod] using
    reval_res μ (g:=fun _=>c.val) (legalK c.val) (fun _=>c.mod)
@[simp] theorem reval_zero:reval μ (fun _=>(0:G.R))=0:=by rw [reval_const,mul_zero]
@[simp] theorem reval_one:reval μ (fun _=>(1:G.R))=G.res (mass μ):=by
  rw [reval_const,mul_one]
@[simp] theorem rexpect_const (P:HDist I) [SlimSupport (HDist.measure P)] (c:G.R) :
    rexpect P (fun _=>c)=c:=by
  rw [rexpect,reval_const,HDist.mass_eq,Scale.res_one,one_mul]
lemma reval_add (hf:Legal f) (hg:Legal g) :
    reval μ (fun i=>f i+g i)=reval μ f+reval μ g:=by
  obtain ⟨a,ha⟩:=hf.approxRes_on μ
  obtain ⟨b,hb⟩:=hg.approxRes_on μ
  have la:=legal_ieval_const a
  have lb:=legal_ieval_const b
  have t:=reval_approx_on μ (f:=fun i=>f i+g i) (g:=fun i=>a i+b i)
    (legalR₂ (· + ·) la lb) (fun i hi=>(ha i hi).add (hb i hi))
  rw [heval_add μ la lb] at t
  exact Scale.R.eq_iff.mpr (t.symm.trans ((reval_approx_on μ la ha).add (reval_approx_on μ lb hb)))
lemma reval_sub (hf:Legal f) (hg:Legal g) :
    reval μ (fun i=>f i - g i)=reval μ f - reval μ g:=by
  rw [eq_sub_iff_add_eq, ← reval_add μ (f:=fun i=>f i - g i) (legal_bin Scale.legal_sub hf hg) hg]
  simp
private lemma mulval {x y:G.R} {a b:(fixed Real)}
    (h:AlmostEq G.v a x.val) (k:AlmostEq G.v b y.val) :
    AlmostEq G.v (a*b) (x*y).val:=by
  rw [Scale.R.val_mul]
  exact (h.symm.mul k.symm x.mod y.mod).symm
private lemma sqval {x:G.R} {a:(fixed Real)}
    (h:AlmostEq G.v a x.val) :
    AlmostEq G.v (a^2) (x^2).val:=by
  rw [pow_two,pow_two]
  exact mulval h h
lemma reval_mul (c:G.R) (hf:Legal f) :
    reval μ (fun i=>c*f i)=c*reval μ f:=by
  obtain ⟨a,ha⟩:=hf.approxRes_on μ
  have l:=legal_ieval_const a
  have t:=reval_approx_on μ (f:=fun i=>c*f i) (g:=fun i=>c.val*a i)
    (legalR₂ (· * ·) (legalK c.val) l) (fun i hi=>mulval (.refl _) (ha i hi))
  rw [heval_mul μ _ l] at t
  exact Scale.R.eq_iff.mpr (t.symm.trans (mulval (x:=c) (.refl _) (reval_approx_on μ l ha)))
lemma reval_nonneg (hf:Legal f) (h:∀ i,0≤f i):0≤reval μ f:=by
  rw [← reval_zero μ]
  exact reval_mono μ (legalK 0) hf h
lemma reval_cs (hf:Legal f) (hg:Legal g) :
    reval μ (fun i=>f i*g i)^2 ≤
      reval μ (fun i=>f i^2)*reval μ (fun i=>g i^2):=by
  obtain ⟨a,ha⟩:=hf.approxRes_on μ
  obtain ⟨b,hb⟩:=hg.approxRes_on μ
  have la:=legal_ieval_const a
  have lb:=legal_ieval_const b
  have ma:=reval_approx_on μ (f:=fun i=>f i^2) (g:=fun i=>a i^2) (legalR_sq la)
    (fun i hi=>sqval (ha i hi))
  have mb:=reval_approx_on μ (f:=fun i=>g i^2) (g:=fun i=>b i^2) (legalR_sq lb)
    (fun i hi=>sqval (hb i hi))
  have m:=reval_approx_on μ (f:=fun i=>f i*g i) (g:=fun i=>a i*b i)
    (legalR₂ (· * ·) la lb) (fun i hi=>mulval (ha i hi) (hb i hi))
  exact Scale.R.le_iff.mpr (((sqval m).congr_le (mulval ma mb)).mp
    (AlmostLE.of_le (heval_cs μ la lb)))
end
variable {K:Obj.{v}}
lemma plot_mass {W:Probe} {A:W→Obj.{u}} {m:∀ i,HMeasure (A i)}
    (ha:Plot A) (hm:Plot m):Plot (fun i=>mass (m i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm)
lemma plot_measure {W:Probe} {A:W→Obj.{u}} {m:∀ i,HDist (A i)}
    (ha:Plot A) (hm:Plot m):Plot (fun i=>HDist.measure (m i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm)
lemma Legal.integral {X:Type w} {Y:Space} [Law X Y]
    {m:X→HMeasure I} [∀ i,SlimSupport (m i)] (hm:Legal m)
    {f:I→fixed ℝ} (hf:Legal f):Legal (fun i=>heval (m i) f) :=
  legal_fun fun W _ hx=>plot_heval (legal_auto I W) (hm.map hx) (hf W)
section
variable [Testable I] [Testable K] (μ:HMeasure I) [G.ModMass μ]
lemma reval_dirac (i:I) {f:I→G.R} (hf:Legal f) :
    reval (dirac i) f=f i:=by
  obtain ⟨a,h,rfl⟩:=hf.liftRes
  rw [reval_res _ (legal_ieval_const a) h,heval_dirac _ (legal_ieval_const a)]
lemma reval_map {g:I→K} {f:K→G.R} (hg:Legal g) (hf:Legal f) :
    reval (HMeasure.map μ g) f=reval μ (fun i=>f (g i)):=by
  obtain ⟨a,h,rfl⟩:=hf.liftRes
  have la:=legal_ieval_const a
  rw [reval_res _ la h,heval_map μ hg la,
    reval_res _ (g:=fun i=>a (g i)) (legal_fun fun _ _ hi=>la.map (hg.map hi)) (fun i=>h (g i))]
omit [Testable K] in
lemma modMass_bind {ν:I→HMeasure K} [∀ i,G.ModMass (ν i)] (hν:Legal ν) :
    G.ModMass (bind μ ν):=by
  obtain ⟨b,rfl⟩:=hν.internal
  constructor
  have e:mass (bind μ b)=heval μ (fun i=>mass (b i)):=by
    rw [HMeasure.bind,opack_arr]
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,am,hm⟩:=(rep_hMeasure (hI.reidx r1)).exists_rep μ
    obtain ⟨r3,ab,hb⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
    have hI:=(((hI.reidx r1).reidx r2).reidx r3)
    have hK:=((hK.reidx r2).reidx r3)
    have hm:=(hm.reidx r3)
    apply (rep_mass hK (rep_bindArr hI hK hm hb)).unique
    exact rep_heval hI hm _ (fun i x=>(ab i x).mass)
      (fun _ r _ hx=>rep_mass (hK.reidx r)
        (rep_ieval (hI.reidx r) (rep_hMeasure (hK.reidx r)) (hb.reidx r) hx))
  rw [e]
  exact heval_mod μ (legal_fun fun W _ h =>
    plot_mass (legal_auto K W) ((legal_ieval_const b).map h)) (fun i _=>G.mod_mass _)
lemma reval_bind {ν:I→HMeasure K} [∀ i,G.ModMass (ν i)]
    [G.ModMass (bind μ ν)] {f:K→G.R} (hν:Legal ν) (hf:Legal f) :
    reval (bind μ ν) f=reval μ (fun i=>reval (ν i) f):=by
  obtain ⟨a,ha⟩:=hf.approxRes
  have l:=legal_ieval_const a
  have h:=reval_approx (bind μ ν) l ha
  rw [heval_bind μ hν l] at h
  exact Scale.R.eq_iff.mpr (h.symm.trans (reval_approx μ (hν.integral l)
    (fun i=>reval_approx (ν i) l ha)))
omit [Testable I] [Testable K]
variable [SlimSupport μ]
lemma reval_prod (ν:HMeasure K) [G.ModMass ν] [SlimSupport ν]
    {f:ProdObj I K→G.R} (hf:Legal f) :
    reval (prod μ ν) f=reval μ (fun i=>reval ν (fun j=>f (ipair i j))):=by
  obtain ⟨a,ha⟩:=hf.approxRes_on (prod μ ν)
  have l:=legal_ieval_const a
  have h:=reval_approx_on (prod μ ν) l ha
  rw [heval_prod μ ν l] at h
  exact Scale.R.eq_iff.mpr (h.symm.trans (reval_approx_on μ (l.curryPair.innerEval ν)
    (fun i hi=>reval_approx_on ν (l.curryPair.app (legal_auto i)) (fun j hj=>ha _ (prod_mem hi hj)))))
lemma reval_comm (ν:HMeasure K) [G.ModMass ν] [SlimSupport ν]
    {f:I→K→G.R} (hf:Legal f) :
    reval μ (fun i=>reval ν (f i))=reval ν (fun j=>reval μ (fun i=>f i j)):=by
  obtain ⟨a,h⟩:=hf.uncurryPair.approxRes_on (prod μ ν)
  have ha i j (hi:i∈supp μ) (hj:j∈supp ν) :
      AlmostEq G.v (a (ipair i j)) (f i j).val :=
    by simpa using h _ (prod_mem hi hj)
  have l:=(legal_ieval_const a).curryPair
  have t:=reval_approx_on μ (f:=fun i=>reval ν (f i)) (l.innerEval ν)
    (fun i hi=>reval_approx_on ν (l.app (legal_auto i)) (fun j hj=>ha i j hi hj))
  rw [heval_comm μ ν l] at t
  exact Scale.R.eq_iff.mpr (t.symm.trans (reval_approx_on ν (l.flipPair.innerEval μ)
    (fun j hj=>reval_approx_on μ (l.flipPair.app (legal_auto j)) (fun i hi=>ha i j hi hj))))
end
section
variable [Testable I] [Testable K] (P:HDist I)
lemma rexpect_dirac (i:I) {f:I→G.R} (hf:Legal f) :
    rexpect (HDist.dirac i) f=f i:=by
  have e:HDist.measure (HDist.dirac i)=dirac i:=by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ak,hk⟩:=hI.exists_rep i
    have hI:=(hI.reidx r1)
    exact (HDist.rep_measure hI (HDist.rep_dirac hI hk)).unique (rep_dirac hI hk)
  simp only [rexpect,e]
  exact reval_dirac i hf
lemma rexpect_map {g:I→K} {f:K→G.R} (hg:Legal g) (hf:Legal f) :
    rexpect (HDist.map P g) f=rexpect P (fun i=>f (g i)):=by
  have e:HDist.measure (HDist.map P g)=HMeasure.map (HDist.measure P) g:=by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,aP,hP⟩:=(rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3,ag,hg⟩:=(rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep (opack g)
    have hI:=(((hI.reidx r1).reidx r2).reidx r3)
    have hK:=((hK.reidx r2).reidx r3)
    have hP:=(hP.reidx r3)
    exact (HDist.rep_measure hK (HDist.rep_mapArr hI hK hP hg)).unique
      (rep_mapArr hI hK (HDist.rep_measure hI hP) hg)
  simp only [rexpect,e]
  exact reval_map _ hg hf
lemma rexpect_bind {Q:I→HDist K} {f:K→G.R} (hQ:Legal Q) (hf:Legal f) :
    rexpect (HDist.bind P Q) f=rexpect P (fun i=>rexpect (Q i) f):=by
  obtain ⟨b,rfl⟩:=hQ.internal
  have e:HDist.measure (HDist.bind P b) =
      bind (HDist.measure P) (fun i=>HDist.measure (b i)):=by
    rw [HDist.bind,opack_arr]
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,aP,hP⟩:=(rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3,ab,hb⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_hDist (hK.reidx r2))).exists_rep b
    have hI:=(((hI.reidx r1).reidx r2).reidx r3)
    have hK:=((hK.reidx r2).reidx r3)
    have hP:=(hP.reidx r3)
    apply (HDist.rep_measure hK (HDist.rep_bindArr hI hK hP hb)).unique
    apply rep_bindArr hI hK (HDist.rep_measure hI hP)
    exact opack_rep _ _ _ _ _ _ hI (rep_hMeasure hK)
      (fun _ r _ h=>HDist.rep_measure (hK.reidx r)
        (rep_ieval (hI.reidx r) (rep_hDist (hK.reidx r)) (hb.reidx r) h))
  have l:Legal (fun i=>HDist.measure (b i)) :=
    legal_fun fun W _ h=>plot_measure (legal_auto K W) ((legal_ieval_const b).map h)
  have:=modMass_bind (G:=G) (HDist.measure P) l
  simp only [rexpect,e]
  exact reval_bind _ l hf
lemma rexpect_prod (Q:HDist K) [Testable (ProdObj I K)]
    {f:ProdObj I K→G.R} (hf:Legal f) :
    rexpect (HDist.prod P Q) f=rexpect P (fun i=>rexpect Q (fun j=>f (ipair i j))):=by
  have e:HDist.measure (HDist.prod P Q)=prod (HDist.measure P) (HDist.measure Q):=by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aK,hK⟩:=(rep_std j (Type v)).exists_rep K
    obtain ⟨r2,aP,hP⟩:=(rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3,aQ,hQ⟩:=(rep_hDist (hK.reidx r2)).exists_rep Q
    have hI:=(((hI.reidx r1).reidx r2).reidx r3)
    have hK:=((hK.reidx r2).reidx r3)
    have hP:=(hP.reidx r3)
    exact (HDist.rep_measure (rep_prod hI hK) (HDist.rep_distProd hI hK hP hQ)).unique
      (rep_measureProd hI hK (HDist.rep_measure hI hP) (HDist.rep_measure hK hQ))
  simp only [rexpect,e]
  exact reval_prod _ _ hf
end
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
open Growth HMeasure
variable {I:Obj.{u}} {J:Obj.{v}} {G:Scale}
namespace Scale
lemma Mod.of_between {x y:Hy ℝ} (hy:G.Mod y) (hx:0≤x) (h:x≤y):G.Mod x :=
  Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)];exact h)) hy
lemma small_of_card_le [HFinite I] [G.Small J] (h:hcard I≤hcard J):G.Small I :=
  ⟨inferInstance,(G.small_mod J).of_between (trop_hnatCast _) (hnatCast_le.mpr h)⟩
lemma small_of_injection [G.Small J] (f:Arr I J)
    (hf:∀ x y,f x=f y→x=y):G.Small I:=by
  have hj:=G.small_hFinite J
  obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy I J
  obtain ⟨r,F,e⟩:=(rep_arr ha hb).exists_rep f
  have u:=ha.reidx r
  have v:=hb.reidx r
  have inj:∀ᶠ i in base r.stage,Function.Injective (F i):=by
    have p:=tr_all _ _ (fun x=>∀ y,f x=f y→x=y)
      (fun i x=>∀ y,F i x=F i y→x=y) u (by
        intro x s X hx
        have w:=u.reidx s
        have h:=rep_ieval w (v.reidx s) (e.reidx s) hx
        apply tr_all _ _ _ _ w
        intro y t Y hy
        exact tr_arrow _ _ _ _ ((h.reidx t).eq_iff
          (rep_ieval (w.reidx t) ((v.reidx s).reidx t) ((e.reidx s).reidx t) hy))
          ((hx.reidx t).eq_iff hy))
    exact (p.mp hf).mono fun _ h _ _=>h _ _
  have both:=((rep_finite v).mp hj.out).and inj
  have:HFinite I:=⟨(rep_finite u).mpr (both.mono fun i h=>by
    have:=h.1
    exact Finite.of_injective _ h.2)⟩
  exact small_of_card_le (J:=J) ((ple (rep_hcard u) (rep_hcard v)).mpr (both.mono fun i h=>by
    have:=h.1
    exact Nat.card_le_card_of_injective _ h.2))
instance [G.Small I] (p:IPred I):G.Small (ISub p):=by
  have:=Small.testable G I
  refine small_of_injection (J:=I) (opack ival) ?_
  intro x y h
  rw [opack_apply (legal_ival (p:=p)),opack_apply (legal_ival (p:=p))] at h
  exact ival_inj h
instance [G.Small I] [G.Small J]:G.Small (ProdObj I J):=by
  have:=G.small_hFinite I
  have:=G.small_hFinite J
  refine ⟨inferInstance,?_⟩
  rw [hcard_prod,hnatCast_mul]
  exact (G.small_mod I).mul (G.small_mod J)
instance (α:Type u) [Finite α]:G.Small (fixed α):=by
  refine ⟨inferInstance,?_⟩
  have h:(hcard (fixed α):fixed ℝ)=std (Nat.card α:ℝ) :=
    (phnat (α:=ℝ) (rep_hcard (rep_std .first α))).unique (rep_std .first _)
  rw [h];exact G.mod_std _
lemma Small.mono {H:Scale} (h:G.Small I) (e:G≤H):H.Small I :=
  ⟨h.finite,h.mod.mono e⟩
lemma small_hFin {n:(fixed Nat)} (h:G.Mod n):G.Small (HFin n) :=
  ⟨inferInstance,by rwa [hcard_hFin]⟩
class Light (G:Scale) (s:HFinset I):Prop where
  bound:G.Mod (HFinset.card s)
lemma light_mod (G:Scale) (s:HFinset I) [G.Light s]:G.Mod (HFinset.card s) :=
  Light.bound
instance [G.Small I] (s:HFinset I):G.Light s:=by
  have:=G.small_hFinite I
  exact ⟨(G.small_mod I).of_between (trop_hnatCast _) (hnatCast_le.mpr (HFinset.card_le s))⟩
instance (s:HFinset I) [G.Light s]:G.ModMass (count s) :=
  ⟨by rw [mass_count];exact G.light_mod _⟩
instance (priority:=low) light_small (G:Scale) (s:HFinset I) [G.Light s]:G.Small (ISub (HFinset.pred s)) :=
  ⟨inferInstance,by rw [HFinset.hcard_sub];exact G.light_mod s⟩
lemma light_of_subset {s t:HFinset I} [G.Light t] (h:s ⊆ t):G.Light s:=by
  obtain ⟨j,a,hi⟩:=exists_rep_hy I
  obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
  obtain ⟨q,T,ht⟩:=(rep_hFinset (hi.reidx r)).exists_rep t
  have hi:=(hi.reidx r).reidx q
  have hs:=hs.reidx q
  have d:=tr_all _ _ (fun k=>k∈s→k∈t) (fun i k=>k∈S (q i)→k∈T i) hi
    (fun _ u _ hx=>tr_arrow _ _ _ _ (HFinset.rep_mem (hi.reidx u) (hs.reidx u) hx)
      (HFinset.rep_mem (hi.reidx u) (ht.reidx u) hx))
  refine ⟨(G.light_mod t).of_between (trop_hnatCast _) (hnatCast_le.mpr ?_)⟩
  apply (ple (HFinset.rep_card hi hs) (HFinset.rep_card hi ht)).mpr
  exact (d.mp fun _ hx=>h hx).mono fun i e=>Finset.card_le_card fun _=>e _
instance (i:I) (s:HFinset I) [G.Light s]:G.Light (insert i s):=by
  refine ⟨((G.light_mod s).add G.mod_one).of_between (trop_hnatCast _) ?_⟩
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ak,hk⟩:=hI.exists_rep i
  obtain ⟨r2,as,hs⟩:=(rep_hFinset (hI.reidx r1)).exists_rep s
  have hI:=((hI.reidx r1).reidx r2)
  have hk:=(hk.reidx r2)
  apply (ple (phnat (α:=ℝ) (HFinset.rep_card hI (HFinset.rep_ins hI hk hs)))
    (pa (phnat (α:=ℝ) (HFinset.rep_card hI hs)) (po _))).mpr
  exact Eventually.of_forall fun j=>by
    classical
    exact_mod_cast Finset.card_insert_le _ _
instance:G.Light (∅ : HFinset I):=by
  obtain ⟨_,_,h⟩:=exists_rep_hy I
  have e:(HFinset.card (∅ : HFinset I):fixed ℝ)=0 :=
    ((phnat (α:=ℝ) (HFinset.rep_card h (HFinset.rep_emptySet h))).eq_iff (pz _)).mpr
      (Eventually.of_forall fun _=>by simp)
  exact ⟨e.symm ▸ G.mod_zero⟩
instance (i:I):G.Light ({i}:HFinset I):=by
  obtain ⟨_,_,h⟩:=exists_rep_hy I
  obtain ⟨r,_,hi⟩:=h.exists_rep i
  have h:=h.reidx r
  have e:(HFinset.card ({i}:HFinset I):fixed ℝ)=1 :=
    ((phnat (α:=ℝ) (HFinset.rep_card h (HFinset.rep_sing h hi))).eq_iff (po _)).mpr
      (Eventually.of_forall fun _=>by simp)
  exact ⟨e.symm ▸ G.mod_one⟩
instance (s:HFinset I) [t:Testable (ISub (HFinset.pred s))]:SlimSupport (count s) :=
  ⟨by unfold SupportObj;rwa [supp_count]⟩
abbrev sumOn (s:HFinset I) [G.Light s] (f:I→G.R):G.R:=reval (count s) f
abbrev sum [G.Small I] (f:I→G.R):G.R :=
  letI:=G.small_hFinite I
  sumOn (HFinset.univ I) f
lemma count_slim (G:Scale) (s:HFinset I) [G.Light s]:SlimSupport (count s):=by
  have:=Small.testable G (ISub (HFinset.pred s))
  exact inferInstance
lemma plot_count {W:Probe} {A:W→Obj.{u}} {s:∀ i,HFinset (A i)}
    (ha:Plot A) (hs:Plot s):Plot (fun i=>count (s i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hs)
lemma plot_univ {W:Probe} {A:W→Obj.{u}} [∀ i,HFinite (A i)]
    (ha:Plot A):Plot (fun i=>HFinset.univ (A i)) :=
  plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (legal_auto empty W) ha))
lemma legal_sumOn :
    Legal (fun (K:Obj.{u}) (s:HFinset K) [G.Light s]=>sumOn (G:=G) s):=by
  apply legal_fun
  intro W A h
  apply plot_fun
  intro T r s hs
  apply plot_fun
  intro U q d _
  apply plot_fun
  intro V l f hf
  have:∀ i,G.Light (s (q (l i))):=fun i=>d _
  have:∀ i,SlimSupport (count (s (q (l i)))):=fun _=>count_slim G _
  exact plot_reval (((h.reindex r).reindex q).reindex l)
    (((plot_count (h.reindex r) hs).reindex q).reindex l) hf
lemma legal_sum :
    Legal (fun (K:Obj.{u}) [G.Small K]=>sum (G:=G) (I:=K)):=by
  apply legal_fun
  intro W A h
  apply plot_fun
  intro V r d _
  have:∀ i,G.Small (A (r i)):=d
  have:∀ i,HFinite (A (r i)):=fun _=>G.small_hFinite _
  have q:=h.reindex r
  exact ((legal_sumOn.map q).app (plot_univ q)).app
    (plot_proof (fun i=>inferInstanceAs (G.Light (HFinset.univ (A (r i))))))
section
variable (s:HFinset I) [G.Light s] {f g:I→G.R}
lemma sumOn_const (c:G.R) :
    sumOn s (fun _=>c)=G.res (HFinset.card s)*c:=by
  have:=count_slim G s
  rw [sumOn,reval_const,mass_count]
lemma sumOn_add (hf:Legal f) (hg:Legal g) :
    sumOn s (fun i=>f i+g i)=sumOn s f+sumOn s g :=
  let _:=count_slim G s
  reval_add _ hf hg
lemma sumOn_sub (hf:Legal f) (hg:Legal g) :
    sumOn s (fun i=>f i - g i)=sumOn s f - sumOn s g :=
  let _:=count_slim G s
  reval_sub _ hf hg
lemma sumOn_mul (c:G.R) (hf:Legal f) :
    sumOn s (fun i=>c*f i)=c*sumOn s f :=
  let _:=count_slim G s
  reval_mul _ _ hf
lemma sumOn_mono (hf:Legal f) (hg:Legal g) (h:∀ i∈s,f i≤g i) :
    sumOn s f ≤ sumOn s g :=
  let _:=count_slim G s
  reval_mono_on _ hf hg (by simpa using h)
lemma sumOn_congr (hf:Legal f) (hg:Legal g) (h:∀ i∈s,f i=g i) :
    sumOn s f=sumOn s g :=
  let _:=count_slim G s
  reval_congr _ hf hg (by simpa using h)
lemma sumOn_nonneg (hf:Legal f) (h:∀ i∈s,0≤f i):0 ≤ sumOn s f:=by
  have:=count_slim G s
  rw [← reval_zero (count s)]
  exact sumOn_mono _ (legalK 0) hf h
lemma sumOn_approx {g:I→(fixed Real)} (hg:Legal g)
    (h:∀ i∈s,AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (hsumOn s g) (sumOn s f).val :=
  let _:=count_slim G s
  reval_approx_on _ hg (by simpa using h)
lemma sumOn_res {g:I→(fixed Real)} (hg:Legal g) (h:∀ i∈s,G.Mod (g i)) :
    sumOn s (fun i=>G.res (g i))=G.res (hsumOn s g) :=
  let _:=count_slim G s
  reval_res_on _ hg (by simpa using h)
lemma sumOn_insert {i:I} (hi:i∉s) (hf:Legal f) :
    sumOn (insert i s) f=f i+sumOn s f:=by
  have:=count_slim G (insert i s)
  obtain ⟨a,h⟩:=hf.approxRes_on (count (insert i s))
  rw [supp_count] at h
  have e:hsumOn (insert i s) a=a i+hsumOn s a:=by
    rw [hsumOn,hsumOn,heval_arr,heval_arr]
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
    obtain ⟨r3,af,hf⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep a
    have hI:=(((hI.reidx r1).reidx r2).reidx r3)
    have hs:=((hs.reidx r2).reidx r3)
    have hk:=(hk.reidx r3)
    have t:=rep_eval hI (rep_count hI (HFinset.rep_ins hI hk hs)) hf
    apply (t.eq_iff (pa (rep_ieval hI (rep_std _ ℝ) hf hk) (rep_eval hI (rep_count hI hs) hf))).mpr
    filter_upwards [(tr_not _ _ (HFinset.rep_mem hI hs hk)).mp hi] with j hj
    classical
    simpa only [FMeasure.eval_count] using Finset.sum_insert (f:=af j) hj
  have l:=legal_ieval_const a
  have v:=sumOn_approx (insert i s) l h
  rw [e] at v
  exact R.eq_iff.mpr (v.symm.trans ((h i (by simp)).add
    (sumOn_approx s (f:=f) l (fun j hj=>h j (by simp [hj])))))
lemma sumOn_empty (hf:Legal f):sumOn ∅ f=0:=by
  have empty:∀ k:I,k∉(∅ : HFinset I):=by
    intro k
    obtain ⟨_,_,hi⟩:=exists_rep_hy I
    obtain ⟨r,_,hk⟩:=hi.exists_rep k
    have h:=hi.reidx r
    exact (tr_not _ _ (HFinset.rep_mem h (HFinset.rep_emptySet h) hk)).mpr
      (Eventually.of_forall fun _=>Finset.notMem_empty _)
  rw [sumOn_congr _ hf (g:=fun _=>0) (legalK 0) (fun i hi=>(empty i hi).elim)]
  have:=count_slim G (∅ : HFinset I)
  exact reval_zero _
open Classical in
lemma legal_spike {A:Type v} {Y:Space} [Law A Y] [AllLegal A] [Zero A]
    (i:I) (c:A):Legal (fun j:I=>if i=j then c else 0) :=
  legal_fun fun W _ hj=>plot_ite (((legal_internal_eq.map (legal_auto I W)).app
    (legal_auto i W)).app hj) (legal_auto c W) (legal_auto 0 W)
open Classical in
lemma sumOn_spike {i:I} (hi:i∈s) (c:G.R) :
    sumOn s (fun j=>if i=j then c else 0)=c:=by
  have h:=sumOn_approx s (legal_spike i c.val)
    (f:=fun j=>if i=j then c else 0) (fun j _=>by
      by_cases hij:i=j
      · rw [if_pos hij,if_pos hij];exact AlmostEq.refl _
      · rw [if_neg hij,if_neg hij,R.val_zero];exact AlmostEq.refl _)
  have e:hsumOn s (fun j=>if i=j then c.val else 0)=c.val:=by
    let x:=c.val
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,as,hs⟩:=(rep_hFinset hI).exists_rep s
    obtain ⟨r2,ak,hk⟩:=((hI.reidx r1)).exists_rep i
    obtain ⟨r3,ax,hx⟩:=(rep_std r2.stage ℝ).exists_rep x
    have hI:=(((hI.reidx r1).reidx r2).reidx r3)
    have hs:=((hs.reidx r2).reidx r3)
    have hk:=(hk.reidx r3)
    have t:=rep_heval hI (rep_count hI hs) (fun j=>if i=j then x else 0)
      (fun j l=>if ak (r3 j)=l then ax j else 0) (by
        intro l u Y hy
        rw [ite_internal]
        exact rep_icond (rep_std _ ℝ) (rep_truthData _ _ ((hk.reidx u).eq_iff hy)) (hx.reidx u) (pz _))
    apply (t.eq_iff hx).mpr
    filter_upwards [(HFinset.rep_mem hI hs hk).mp hi] with j hj
    simp [hj]
  rw [e] at h
  exact R.eq_iff.mpr h.symm
lemma single_le_sumOn (hf:Legal f) (h:∀ i∈s,0≤f i) {i:I} (hi:i∈s) :
    f i ≤ sumOn s f:=by
  rw [← sumOn_spike s hi (f i)]
  apply sumOn_mono _ (legal_spike i (f i)) hf
  intro j hj;split
  · exact le_of_eq (congrArg _ ‹_›)
  · exact h j hj
lemma sumOn_lt (hf:Legal f) (hg:Legal g)
    (h:∀ i∈s,f i≤g i) (e:∃ i∈s,f i<g i) :
    sumOn s f<sumOn s g:=by
  obtain ⟨i,hi,hlt⟩:=e
  rw [← sub_pos, ← sumOn_sub s hg hf]
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (single_le_sumOn _ (legal_bin legal_sub hg hf)
    (fun i hi=>sub_nonneg.mpr (h i hi)) hi)
end
section
variable [G.Small I] {f g:I→G.R}
lemma sum_const (c:G.R) :
    sum (fun _:I=>c)=G.res (hcard I)*c:=by
  have:=G.small_hFinite I
  simpa only [HFinset.card_univ] using sumOn_const (HFinset.univ I) c
lemma sum_add (hf:Legal f) (hg:Legal g) :
    sum (fun i=>f i+g i)=sum f+sum g :=
  sumOn_add _ hf hg
lemma sum_sub (hf:Legal f) (hg:Legal g) :
    sum (fun i=>f i - g i)=sum f - sum g :=
  sumOn_sub _ hf hg
lemma sum_mul (c:G.R) (hf:Legal f) :
    sum (fun i=>c*f i)=c*sum f :=
  sumOn_mul _ _ hf
lemma sum_mono (hf:Legal f) (hg:Legal g) (h:∀ i,f i≤g i) :
    sum f ≤ sum g :=
  sumOn_mono _ hf hg (fun i _=>h i)
lemma sum_nonneg (hf:Legal f) (h:∀ i,0≤f i):0 ≤ sum f :=
  sumOn_nonneg _ hf (fun i _=>h i)
open Classical in
lemma sum_spike (i:I) (c:G.R) :
    sum (fun j=>if i=j then c else 0)=c :=
  let _:=G.small_hFinite I
  sumOn_spike _ (HFinset.mem_univ i) c
lemma single_le_sum (hf:Legal f) (h:∀ i,0≤f i) (i:I):f i ≤ sum f :=
  let _:=G.small_hFinite I
  single_le_sumOn _ hf (fun i _=>h i) (HFinset.mem_univ _)
lemma sum_lt (hf:Legal f) (hg:Legal g)
    (h:∀ i,f i≤g i) (e:∃ i,f i<g i) :
    sum f<sum g :=
  let _:=G.small_hFinite I
  sumOn_lt _ hf hg (fun i _=>h i)
    (let ⟨i,hi⟩:=e;⟨i,HFinset.mem_univ _,hi⟩)
lemma sum_approx [HFinite I] {g:I→(fixed Real)} (hg:Legal g)
    (h:∀ i,AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (hsum g) (sum f).val :=
  sumOn_approx _ hg fun i _=>h i
lemma sum_res [HFinite I] {g:I→(fixed Real)} (hg:Legal g) (h:∀ i,G.Mod (g i)) :
    sum (fun i=>G.res (g i))=G.res (hsum g) :=
  sumOn_res _ hg fun i _=>h i
end
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open NSA Filter ShelfModel Transfer Transfer.Prog
universe u
variable {I:Obj.{u}}
namespace IPred
def fullP {I:Obj.{u}}:IPred I :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (fun ρ=>fun _:ρ.2=>True) (push _ _ (fixed (Type u)) empty I) (IPred I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) (rep_arr hI (rep_std j Prop)))
set_option maxHeartbeats 1500000 in
lemma rep_fullP {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (fullP (I:=I)) (fun i=>fun _:(aI i)=>True) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
def emptyP {I:Obj.{u}}:IPred I :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (fun ρ=>fun _:ρ.2=>False) (push _ _ (fixed (Type u)) empty I) (IPred I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) (rep_arr hI (rep_std j Prop)))
set_option maxHeartbeats 1500000 in
lemma rep_emptyP {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI) :
    Rep j (emptyP (I:=I)) (fun i=>fun _:(aI i)=>False) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI)
def plus (k:I) (s:IPred I):IPred I :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)))×(ρ.1.2→Prop)) (fun ρ=>ρ.1.1.2→Prop) (fun ρ=>fun l=>l=ρ.1.2∨ρ.2 l) (push _ _ (IPred I) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) s) (IPred I) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
    obtain ⟨r2,as,hs⟩:=(rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((hI.reidx r1).reidx r2)) (hk.reidx r2)) hs) (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage Prop)))
set_option maxHeartbeats 1500000 in
lemma rep_plus {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak)
    {s:IPred I} {as:(i:Sample)→(aI i)→Prop} (hs:Rep j s as) :
    Rep j (plus k s) (fun i=>fun l=>l=(ak i)∨(as i) l) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hk) hs)
@[simp] theorem mem_fullP (i:I):i∈(fullP:IPred I):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy I
  obtain ⟨r,x,hx⟩:=h.exists_rep i
  have h:=h.reidx r
  exact (rep_truth (rep_ieval h (rep_std _ Prop) (rep_fullP h) hx)).mpr
    (Eventually.of_forall fun _=>trivial)
@[simp] theorem mem_emptyP (i:I):i∉(emptyP:IPred I):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy I
  obtain ⟨r,x,hx⟩:=h.exists_rep i
  have h:=h.reidx r
  exact (tr_not _ _ (rep_truth (rep_ieval h (rep_std _ Prop) (rep_emptyP h) hx))).mpr
    (Eventually.of_forall fun _=>not_false)
@[simp] theorem mem_plus {s:IPred I} {k l:I}:l∈plus k s↔l=k∨l∈s:=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,ak,hk⟩:=hI.exists_rep k
  obtain ⟨r2,al,hl⟩:=((hI.reidx r1)).exists_rep l
  obtain ⟨r3,as,hs⟩:=(rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage Prop)).exists_rep s
  have hI:=(((hI.reidx r1).reidx r2).reidx r3)
  have hk:=((hk.reidx r2).reidx r3)
  have hl:=(hl.reidx r3)
  exact (rep_truth (rep_ieval hI (rep_std _ Prop) (rep_plus hI hk hs) hl)).trans
    (tr_or _ _ _ _ (hl.eq_iff hk) (rep_truth (rep_ieval hI (rep_std _ Prop) hs hl))).symm
lemma legal_plus:Legal (fun k:I=>fun s=>plus k s) :=
  legal_fun fun _ _ hk=>plot_fun fun W r _ hs =>
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto I W)) (hk.reindex r)) hs)
end IPred
open IPred Growth HMeasure
private lemma tr_lt {j:Stage} {a:Sample→Type u} (hi:Rep j I a)
    {p:Arr I (IPred I)} {P:∀ i,a i→a i→Prop} (hp:Rep j p P)
    {x y:I} {X Y:∀ i,a i} (hx:Rep j x X) (hy:Rep j y Y) :
    Tr j (x∈p y) (fun i=>P i (Y i) (X i)) :=
  rep_truth (rep_ieval hi (rep_std _ Prop) (rep_ieval hi (rep_arr hi (rep_std _ Prop)) hp hy) hx)
private lemma tr_sto {j:Stage} {a:Sample→Type u} (hi:Rep j I a)
    {p:Arr I (IPred I)} {P:∀ i,a i→a i→Prop} (hp:Rep j p P) :
    Tr j ((∀ i,i∉p i)∧(∀ i j k,i∈p j→j∈p k→i∈p k) ∧
        ∀ i j,i∉p j→j∉p i→i=j)
      (fun n=>(∀ i, ¬ P n i i)∧(∀ i j k,P n j i→P n k j→P n k i) ∧
        ∀ i j, ¬ P n j i → ¬ P n i j→i=j):=by
  refine tr_and _ _ _ _ ?_ (tr_and _ _ _ _ ?_ ?_)
  · apply tr_all _ _ _ _ hi
    exact fun _ r _ h=>tr_not _ _ (tr_lt (hi.reidx r) (hp.reidx r) h h)
  · apply tr_all _ _ _ _ hi
    intro x r X hx
    apply tr_all _ _ _ _ (hi.reidx r)
    intro y s Y hy
    apply tr_all _ _ _ _ ((hi.reidx r).reidx s)
    intro z t Z hz
    have a:=((hi.reidx r).reidx s).reidx t
    have b:=((hp.reidx r).reidx s).reidx t
    have e:=(hx.reidx s).reidx t
    have f:=hy.reidx t
    exact tr_arrow _ _ _ _ (tr_lt a b e f) (tr_arrow _ _ _ _ (tr_lt a b f hz) (tr_lt a b e hz))
  · apply tr_all _ _ _ _ hi
    intro x r X hx
    apply tr_all _ _ _ _ (hi.reidx r)
    intro y s Y hy
    have a:=(hi.reidx r).reidx s
    have b:=(hp.reidx r).reidx s
    have e:=hx.reidx s
    exact tr_arrow _ _ _ _ (tr_not _ _ (tr_lt a b e hy))
      (tr_arrow _ _ _ _ (tr_not _ _ (tr_lt a b hy e)) (e.eq_iff hy))
private lemma exists_sto (I:Obj.{u}):∃ p:Arr I (IPred I),(∀ i,i∉p i) ∧
      (∀ i j k,i∈p j→j∈p k→i∈p k) ∧
      ∀ i j,i∉p j→j∉p i→i=j:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy I
  let o (i:Sample):LinearOrder (a i):=WellOrderingRel.isWellOrder.linearOrder
  let P (i:Sample) (x y:a i):=(o i).lt y x
  obtain ⟨p,hp⟩:=(rep_arr h (rep_arr h (rep_std j Prop))).exists_represented P
  refine ⟨p,(tr_sto h hp).mpr (Eventually.of_forall fun i => ?_)⟩
  letI:=o i
  exact ⟨lt_irrefl,fun _ _ _=>lt_trans,fun _ _ a b=>le_antisymm (le_of_not_gt b) (le_of_not_gt a)⟩
private lemma sum_chain₀ {I:Type*} [LinearOrder I] (f:(I→Prop)→ℝ)
    (s:Finset I) (down:∀ i j,i<j→j∈s→i∈s) :
    ∑ j∈s,(f (fun i=>i=j∨i<j) - f (fun i=>i<j)) =
      f (fun i=>i∈s) - f (fun _=>False):=by
  induction s using Finset.induction_on_max with
  | empty=>simp
  | @insert a s h ih =>
    have e (i):i∈s↔i<a :=
      ⟨h i,fun l=>Finset.mem_of_mem_insert_of_ne
        (down _ _ l (Finset.mem_insert_self ..)) l.ne⟩
    rw [Finset.sum_insert (by simp [e]),ih (fun i j k m=>(e i).mpr (k.trans (h j m)))]
    simp only [Finset.mem_insert,e]
    ring
private lemma chain_set₀ {I:Type u} [Finite I] (p:I→I→Prop) :
    ∃ s:Finset (I→Prop),(fun _=>True)∈s∧(fun _=>False)∈s ∧
      (∀ i,p i∈s∧(fun j=>j=i∨p i j)∈s) ∧
      (s.card:ℝ)≤(Nat.card I:ℝ)+Nat.card I+1+1:=by
    classical
    let:=Fintype.ofFinite I
    let q (i:I):=fun j=>j=i∨p i j
    refine ⟨insert _ (insert _ ((Finset.univ.image p) ∪ (Finset.univ.image q))),
      Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
      fun i => ?_,?_⟩
    · constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_insert_of_mem
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))
    · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      norm_cast
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
private lemma chain_set [fin:HFinite I] (p:Arr I (IPred I)) :
    ∃ s:HFinset (IPred I),fullP∈s∧emptyP∈s ∧
      (∀ i,p i∈s∧plus i (p i)∈s) ∧
      (HFinset.card s:fixed ℝ)≤(hcard I:fixed ℝ)+hcard I+1+1:=by
  obtain ⟨j,a,hi⟩:=exists_rep_hy I
  obtain ⟨r,P,hp⟩:=(rep_arr hi (rep_arr hi (rep_std j Prop))).exists_rep p
  obtain ⟨q,_,hfin⟩:=reindex_of_eventually ((rep_finite (hi.reidx r)).mp fin.out)
  have hi:=(hi.reidx r).reidx q
  have hp:=hp.reidx q
  have u:=rep_arr hi (rep_std _ Prop)
  choose S hf he ht hc using fun i => @chain_set₀ _ (hfin i) (P (q i))
  obtain ⟨s,hs⟩:=(rep_hFinset u).exists_represented S
  refine ⟨s,(HFinset.rep_mem u hs (rep_fullP hi)).mpr (Eventually.of_forall hf),
    (HFinset.rep_mem u hs (rep_emptyP hi)).mpr (Eventually.of_forall he),?_,?_⟩
  · intro i
    obtain ⟨l,x,hx⟩:=hi.exists_rep i
    have t:=rep_ieval (hi.reidx l) (u.reidx l) (hp.reidx l) hx
    exact ⟨(HFinset.rep_mem (u.reidx l) (hs.reidx l) t).mpr
        (Eventually.of_forall fun n=>(ht (l n) (x n)).1),
      (HFinset.rep_mem (u.reidx l) (hs.reidx l) (rep_plus (hi.reidx l) hx t)).mpr
        (Eventually.of_forall fun n=>(ht (l n) (x n)).2)⟩
  · have b:=phnat (α:=ℝ) (rep_hcard hi)
    exact (ple (phnat (α:=ℝ) (HFinset.rep_card u hs))
      (pa (pa (pa b b) (po _)) (po _))).mpr (Eventually.of_forall hc)
private lemma chain_eval [fin:HFinite I] (p:Arr I (IPred I)) (ir:∀ i,i∉p i)
    (tr:∀ i j k,i∈p j→j∈p k→i∈p k)
    (tot:∀ i j,i∉p j→j∉p i→i=j) (g:Arr (IPred I) (fixed ℝ)) :
    hsum (fun j=>g (plus j (p j)) - g (p j))=g fullP - g emptyP:=by
  classical
  obtain ⟨j,a,hi⟩:=exists_rep_hy I
  have u:=rep_arr hi (rep_std _ Prop)
  obtain ⟨r,P,hp⟩:=(rep_arr hi u).exists_rep p
  obtain ⟨t,F,hf⟩:=(rep_arr (u.reidx r) (rep_std _ ℝ)).exists_rep g
  have hi:=(hi.reidx r).reidx t
  obtain ⟨q,_,finq⟩:=reindex_of_eventually ((rep_finite hi).mp fin.out)
  have hi:=hi.reidx q
  have u:=rep_arr hi (rep_std _ Prop)
  have hp:=(hp.reidx t).reidx q
  have hf:=hf.reidx q
  have h:=rep_count hi (HFinset.rep_allS hi fin.out finq)
  have e:=rep_heval hi h (fun k=>g (plus k (p k)) - g (p k))
    (fun i k=>F (q i) (fun x=>x=k∨P (t (q i)) k x) - F (q i) (P (t (q i)) k)) (by
      intro k l K hk
      have a:=hi.reidx l
      have b:=u.reidx l
      have r:=rep_ieval a b (hp.reidx l) hk
      exact ps (rep_ieval b (rep_std _ ℝ) (hf.reidx l) (rep_plus a hk r))
        (rep_ieval b (rep_std _ ℝ) (hf.reidx l) r))
  apply (e.eq_iff (ps (rep_ieval u (rep_std _ ℝ) hf (rep_fullP hi))
    (rep_ieval u (rep_std _ ℝ) hf (rep_emptyP hi)))).mpr
  filter_upwards [(tr_sto hi hp).mp ⟨ir,tr,tot⟩] with i hw
  let A:=a (r (t (q i)))
  let R (x y:A):=P (t (q i)) y x
  have:IsStrictTotalOrder A R:={ irrefl:=hw.1,trans:=hw.2.1,trichotomous:=hw.2.2 }
  letI:=linearOrderOfSTO R
  letI:Finite A:=finq i
  letI:=Fintype.ofFinite A
  simpa only [FMeasure.eval_count,Finset.mem_univ] using! sum_chain₀ (F (q i)) Finset.univ (by simp)
lemma sum_chain {I:Obj} {G:Scale} [G.Small I]
    (p:I→IPred I) (ir:∀ i,i∉p i)
    (tr:∀ i j k,i∈p j→j∈p k→i∈p k)
    (tot:∀ i j,i∉p j→j∉p i→i=j)
    (f:IPred I→G.R) (lp:Legal p:=by assumption) (lf:Legal f:=by assumption) :
    Scale.sum (fun j=>f (plus j (p j)) - f (p j))=f fullP - f emptyP:=by
  have:=G.small_hFinite I
  have:=Scale.Small.testable G I
  obtain ⟨p,rfl⟩:=lp.internal
  obtain ⟨s,hf,he,hs,k⟩:=chain_set p
  have d:=G.small_mod I
  have:G.Light s:=⟨(((d.add d).add G.mod_one).add G.mod_one).of_between (trop_hnatCast _) k⟩
  have:=G.count_slim s
  obtain ⟨g,h⟩:=lf.approxRes_on (count s)
  rw [supp_count] at h
  have lg:=legal_ieval_const g
  have lp:=legal_ieval_const p
  have l:Legal (fun j=>g (plus j (p j)) - g (p j)) :=
    legalR₂ (· - ·)
      (legal_fun fun _ _ w=>lg.map ((legal_plus.map w).app (lp.map w)))
      (legal_fun fun _ _ w=>lg.map (lp.map w))
  have e:=Scale.sum_approx (f:=fun j=>f (plus j (p j)) - f (p j))
    l (fun j=>(h _ (hs j).2).sub (h _ (hs j).1))
  rw [chain_eval p ir tr tot g] at e
  exact Scale.R.eq_iff.mpr (e.symm.trans ((h _ hf).sub (h _ he)))
lemma Scale.sum_nonpos_thru {G g:Scale} (hg:g≤G) [g.Small I] [G.Small I]
    (f:I→G.R) (lf:Legal f) (h:∀ i,AlmostLE g.v (f i) 0) :
    AlmostLE g.v (Scale.sum f) 0:=by
  have:=G.small_hFinite I
  have:=Scale.Small.testable G I
  obtain ⟨a,ha⟩:=lf.approxRes
  have la:=legal_ieval_const a
  have z:=Scale.sum_approx la ha
  have e:AlmostLE g.v (hsum a) (hsum (fun _:I=>0)) :=
    heval_ale _ (g.mod_mass _) la (legalK 0)
      (fun i _=>(AlmostEq.le (Scale.Tiny.mono (G:=G) (ha i) hg)).trans (h i))
  have t:hsum (fun _:I=>0)=0:=heval_zero _
  rw [t] at e
  have b:AlmostEq g.v (hsum a) (Scale.sum f).val:=Scale.Tiny.mono (G:=G) z hg
  exact b.symm.le.trans e
lemma ipred_telescope_thru {G g:Scale} (hg:g≤G)
    [g.Small I]
    (μ:IPred I→G.R) (h:∀ s i,i∉s→AlmostLE g.v (μ (plus i s)) (μ s))
    (hμ:Legal μ:=by assumption) :
    AlmostLE g.v (μ fullP) (μ emptyP):=by
  have:G.Small I:=Scale.Small.mono (by infer_instance) hg
  obtain ⟨p,ir,tr,tot⟩:=exists_sto I
  have lp:=legal_ieval_const p
  have e:=Scale.sum_nonpos_thru hg (fun j=>μ (plus j (p j)) - μ (p j))
    (legal_bin Scale.legal_sub (legal_fun fun _ _ w=>hμ.map ((legal_plus.map w).app (lp.map w)))
      (legal_fun fun _ _ w=>hμ.map (lp.map w))) (fun j=>by
        rw [Scale.R.val_sub]
        unfold AlmostLE
        rw [sub_zero]
        exact h _ _ (ir j))
  rw [sum_chain p ir tr tot μ lp hμ,Scale.R.val_sub] at e
  unfold AlmostLE at e
  rwa [sub_zero] at e
lemma ipred_telescope {G:Scale} [G.Small I]
    (μ:IPred I→G.R) (h:∀ s i,i∉s→μ (plus i s)≤μ s)
    (hμ:Legal μ:=by assumption) :
    μ fullP≤μ emptyP :=
  Scale.R.le_iff.mpr (ipred_telescope_thru (le_refl G) μ
    (fun s i hi=>Scale.R.le_iff.mp (h s i hi)) hμ)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
open UpperHalfPlane MatrixGroups PeriodPair Filter Topology
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable {τ τ':ℍ} {z t:ℂ}
lemma indep_real (τ:ℍ) {a b c d:ℝ}
    (e:a*(τ:ℂ)+b=c*(τ:ℂ)+d):a=c∧b=d:=by
  have e₁:=congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e
def stdPair (τ:ℍ):PeriodPair where
  ω₁:=τ
  ω₂:=1
  indep:=by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)
@[simp] lemma std_fst (τ:ℍ):(stdPair τ).ω₁=τ:=rfl
@[simp] lemma std_snd (τ:ℍ):(stdPair τ).ω₂=1:=rfl
abbrev lat (τ:ℍ):Submodule ℤ ℂ:=(stdPair τ).lattice
lemma mem_lat:z∈lat τ ↔ ∃ a b:ℤ,a*(τ:ℂ)+b=z:=by
  simp [lat,mem_lattice]
lemma tau_mem (τ:ℍ):(τ:ℂ)∈lat τ:=(stdPair τ).ω₁_mem_lattice
lemma one_lat (τ:ℍ):(1:ℂ)∈lat τ:=(stdPair τ).ω₂_mem_lattice
lemma indep_int (τ:ℍ) {a b c d:ℤ}
    (e:a*(τ:ℂ)+b=c*(τ:ℂ)+d):a=c∧b=d:=by
  have h:(a:ℝ)=c∧(b:ℝ)=d:=indep_real τ (by simpa)
  exact_mod_cast h
lemma indep_rat (τ:ℍ) {a b c d:ℚ}
    (e:a*(τ:ℂ)+b=c*(τ:ℂ)+d):a=c∧b=d:=by
  have h:(a:ℝ)=c∧(b:ℝ)=d:=indep_real τ (by simpa)
  exact_mod_cast h
def latEquiv (τ:ℍ):(Fin 2→ℤ) ≃ lat τ :=
  (finTwoArrowEquiv ℤ).trans (stdPair τ).latticeEquivProd.symm.toEquiv
lemma latEquiv_apply (τ:ℍ) (v:Fin 2→ℤ) :
    (latEquiv τ v:ℂ)=v 0*(τ:ℂ)+v 1:=by
  simpa using! (stdPair τ).latticeEquiv_symm_apply (v 0,v 1)
lemma tors_mem (τ:ℍ) (a b n:ℤ) (hn:n≠0) :
    (a*(τ:ℂ)+b)/n∈lat τ↔n ∣ a∧n ∣ b:=by
  have h:(n:ℂ)≠0:=by exact_mod_cast hn
  rw [mem_lat]
  constructor
  · rintro ⟨u,v,e⟩
    have:a=n*u∧b=n*v:=by
      apply indep_int τ
      push_cast
      linear_combination (div_eq_iff h).mp e.symm
    exact ⟨⟨_,this.1⟩,⟨_,this.2⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u,v,(eq_div_iff h).mpr (by push_cast;ring)⟩
variable (γ:SL(2,ℤ))
lemma denom_SL (τ:ℍ):denom γ τ=(γ 1 0:ℂ)*τ+γ 1 1:=by
  simpa using ModularGroup.denom_apply γ τ
lemma denom_mul (τ:ℍ) :
    denom γ τ*((γ•τ:ℍ):ℂ)=(γ 0 0:ℂ)*τ+γ 0 1:=by
  rw [coe_specialLinearGroup_apply]
  have e:_:=mul_div_cancel₀ ((γ 0 0:ℂ)*τ+γ 0 1) (denom_ne_zero γ τ)
  simpa [denom_SL] using e
open Matrix in
lemma denom_linv (τ:ℍ) (v:Fin 2→ℤ) :
    denom γ τ*(v 0*((γ•τ:ℍ):ℂ)+v 1) =
      (v ᵥ* γ.val) 0*(τ:ℂ)+(v ᵥ* γ.val) 1:=by
  rw [mul_add,mul_left_comm _ (v 0:ℂ),denom_mul,denom_SL]
  simp only [vecMul,dotProduct,Fin.sum_univ_two]
  push_cast
  ring
open Matrix in
lemma denom_latEquiv (τ:ℍ) (v:Fin 2→ℤ) :
    denom γ τ*(latEquiv (γ•τ) v:ℂ)=(latEquiv τ (v ᵥ* γ.val):ℂ):=by
  rw [latEquiv_apply,denom_linv,latEquiv_apply]
open Matrix in
lemma std_scale (τ:ℍ) :
    LatticeScale (stdPair (γ•τ)) (stdPair τ) (denom γ τ) where
  ne:=denom_ne_zero _ _
  mem z:=by
    constructor
    · intro h
      obtain ⟨v,hv⟩:=(latEquiv τ).surjective ⟨_,h⟩
      have e:(latEquiv (γ•τ) (v ᵥ* γ⁻¹.val):ℂ)=z:=by
        apply mul_left_cancel₀ (denom_ne_zero γ τ)
        rw [denom_latEquiv,vecMul_vecMul]
        have hi:γ⁻¹.val*γ.val=1 :=
          congrArg (fun δ:SL(2,ℤ)=>δ.val) (inv_mul_cancel γ)
        rw [hi,vecMul_one,hv]
      exact e ▸ (latEquiv _ _).property
    · intro h
      obtain ⟨v,hv⟩:=(latEquiv (γ•τ)).surjective ⟨_,h⟩
      have e:(latEquiv (γ•τ) v:ℂ)=z:=congrArg Subtype.val hv
      rw [← e,denom_latEquiv]
      exact (latEquiv _ _).property
private lemma det_scale {a b c d:ℤ}
    (h:a*(τ:ℂ)+b=t*τ') (j:c*(τ:ℂ)+d=t) :
    ((a*d - b*c:ℤ):ℝ)*τ.im=Complex.normSq t*τ'.im:=by
  have e:(a*(τ:ℂ)+b)*starRingEnd ℂ (c*(τ:ℂ)+d) =
      (Complex.normSq t:ℂ)*τ':=by
    rw [h,j,mul_right_comm,Complex.mul_conj]
  have g:=congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g
private lemma scale_im_le (s:LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im≤Complex.normSq t*τ'.im:=by
  obtain ⟨a,b,h⟩:=mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩:=mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e:=det_scale h j
  have hpos:0<((a*d - b*c:ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp:0<a*d - b*c:=by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1≤a*d - b*c by omega))
lemma LatticeScale.im_eq (s:LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im=Complex.normSq t*τ'.im:=by
  refine le_antisymm (scale_im_le s) ?_
  have h:=scale_im_le s.inv
  rwa [map_inv₀,le_inv_mul_iff₀ (Complex.normSq_pos.mpr s.ne)] at h
lemma LatticeScale.modular (s:LatticeScale (stdPair τ') (stdPair τ) t) :
    ∃ γ:SL(2,ℤ),γ•τ=τ'∧denom γ τ=t:=by
  obtain ⟨a,b,h⟩:=mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩:=mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e:=det_scale h j
  have ed:((a*d - b*c:ℤ):ℝ)=1 :=
    mul_right_cancel₀ τ.im_ne_zero (by rw [e,one_mul, ← s.im_eq])
  have ed':a*d - b*c=1:=by exact_mod_cast ed
  let γ:SL(2,ℤ):=⟨!![a,b;c,d],by simpa [Matrix.det_fin_two]⟩
  have hd:denom γ τ=t:=by rw [denom_SL];exact j
  refine ⟨γ,UpperHalfPlane.ext (mul_left_cancel₀ (denom_ne_zero γ τ) ?_),hd⟩
  rw [denom_mul,hd]
  exact h
open ModularForm EisensteinSeries
lemma std_G (τ:ℍ) {k:ℕ} (hk:3≤k) :
    (stdPair τ).G k=2*riemannZeta k*E hk τ:=by
  calc
    _ = ∑' v,eisSummand k v τ:=by
      unfold PeriodPair.G
      rw [← (latEquiv τ).tsum_eq]
      refine tsum_congr fun v => ?_
      rw [latEquiv_apply,eisSummand,zpow_neg,zpow_natCast]
    _=_:=by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
        show E hk τ=1/2*eisensteinSeries (N:=1) 0 k τ from rfl]
      ring
lemma tate_sq:(tatePeriod)^2 = -4*(Real.pi:ℂ)^2:=by
  rw [tatePeriod,mul_pow,Complex.I_sq]
  ring
lemma std_g₂ (τ:ℍ):(stdPair τ).g₂=(tatePeriod)^4*E₄ τ/12:=by
  rw [g₂,std_G τ (by decide),show (tatePeriod)^4=((tatePeriod)^2)^2 from by ring,tate_sq]
  norm_num [riemannZeta_four,E₄];ring
lemma zeta_six:riemannZeta 6=(Real.pi:ℂ)^6/945:=by
  have h:=riemannZeta_two_mul_nat (by decide:3≠0)
  norm_num [show bernoulli 6=1/42 by decide +kernel] at h
  rw [h];ring
lemma std_g₃ (τ:ℍ):(stdPair τ).g₃ = -((tatePeriod)^6)*E₆ τ/216:=by
  rw [g₃,std_G τ (by decide),show (tatePeriod)^6=((tatePeriod)^2)^3 from by ring,tate_sq]
  norm_num [zeta_six,E₆];ring
lemma std_disc (τ:ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃=(tatePeriod)^12*ModularForm.discriminant τ:=by
  rw [disc,std_g₂,std_g₃,discriminant_eq_E₄_cube_sub_E₆_sq];ring
lemma j_pairJ (τ:ℍ):j τ=pairJ (stdPair τ):=by
  rw [j,pairJ,invariant,std_disc,std_g₂,
    show 1728*((tatePeriod)^4*E₄ τ/12)^3=(tatePeriod)^12*(E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]
lemma j_eq_iff:j τ=j τ' ↔ ∃ γ:SL(2,ℤ),γ•τ=τ':=by
  rw [j_pairJ,j_pairJ,eq_comm,pairJ_eq]
  constructor
  · rintro ⟨_,s⟩;obtain ⟨g,h,_⟩:=s.modular;exact ⟨g,h⟩
  · rintro ⟨g,rfl⟩;exact ⟨_,std_scale g τ⟩
lemma j_smul (τ:ℍ):j (γ•τ)=j τ:=(j_eq_iff.mpr ⟨γ,rfl⟩).symm
open scoped Manifold
lemma holo_j:MDiff j :=
  (E₄.holo'.pow _).div CuspForm.discriminant.holo' discriminant_ne_zero
lemma limit_q {Γ:Subgroup (GL (Fin 2) ℝ)} {k:ℤ} {F:Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f:F) {h:ℝ} (hh:0<h) (hΓ:h∈Γ.strictPeriods) :
    Tendsto (⇑f) atImInfty (𝓝 ((qExpansion h f).coeff 0)):=by
  simpa [qExpansion_coeff] using
    (((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).congr
        (fun z=>SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne'))
lemma limit_E₄:Tendsto (⇑E₄) atImInfty (𝓝 1):=by
  simpa only [E₄,E_qExpansion_coeff_zero _ (by decide:Even 4)] using
    limit_q E₄ one_pos one_mem_strictPeriods_SL
lemma limit_E₆:Tendsto (⇑E₆) atImInfty (𝓝 1):=by
  simpa only [E₆,E_qExpansion_coeff_zero _ (by decide:Even 6)] using
    limit_q E₆ one_pos one_mem_strictPeriods_SL
lemma limit_j_inv (c:ℂ):Tendsto (fun z=>1/(j z - c)) atImInfty (𝓝 0):=by
  have d:Tendsto (ModularForm.discriminant) atImInfty (𝓝 0):=discriminant_isZeroAtImInfty
  have h:Tendsto (fun z=>(ModularForm.discriminant) z/(E₄ z^3 - c*(ModularForm.discriminant) z)) atImInfty (𝓝 0):=by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j,div_sub' (discriminant_ne_zero z),mul_comm c]
  simp
open scoped ModularForm
lemma surj_j:Function.Surjective j:=by
  intro c
  by_contra! h
  let f z:=1/(j z - c)
  have hs (γ:SL(2,ℤ)):f ∣[(0:ℤ)] γ=f:=by
    funext z
    rw [SL_slash_apply,show f (γ•z)=f z by simp only [f,j_smul]]
    simp
  let F:CuspForm 𝒮ℒ 0:={
    toFun:=f
    holo':=mdifferentiable_const.div (holo_j.sub mdifferentiable_const)
      (fun z=>sub_ne_zero.mpr (h z))
    slash_action_eq':=by rintro _ ⟨γ,rfl⟩;exact hs γ
    zero_at_cusps':=by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      change IsZeroAtImInfty (f ∣[(0:ℤ)] γ)
      rw [hs]
      exact limit_j_inv c
  }
  obtain ⟨a,ha⟩:=ModularFormClass.levelOne_weight_zero_const F
  change f=_ at ha
  have:a=0:=tendsto_nhds_unique (show Tendsto f atImInfty (𝓝 a) by
    rw [ha];exact tendsto_const_nhds) (limit_j_inv c)
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (h UpperHalfPlane.I))
    ((congrFun ha _).trans this)
lemma JTheory.assemblyStep:JTheory:=⟨holo_j,j_eq_iff,surj_j⟩
lemma exists_scale_of_j {L:PeriodPair} (h:j τ=pairJ L) :
    ∃ a,LatticeScale (stdPair τ) L a :=
  pairJ_eq.mp ((j_pairJ _).symm.trans h)
lemma exists_scale_std (L:PeriodPair):∃ τ a,LatticeScale (stdPair τ) L a:=by
  obtain ⟨τ,h⟩:=surj_j (pairJ L)
  exact ⟨τ,exists_scale_of_j h⟩
lemma uniformizing_pair (p q:ℂ) (h:disc p q≠0) :
    ∃ L:PeriodPair,L.g₂=p∧L.g₃=q:=by
  obtain ⟨τ,hτ⟩:=surj_j (invariant p q)
  rw [j_pairJ] at hτ
  obtain ⟨t,ht,hp,hq⟩:=scale_of_invariant (disc_ne _) h hτ
  have s:=scalePair_scale (stdPair τ) t ht
  exact ⟨_,s.g₂.trans hp.symm,s.g₃.trans hq.symm⟩
def ex (z:ℂ):ℂ:=Complex.exp ((tatePeriod)*z)
lemma ex_add (z t:ℂ):ex (z+t)=ex z*ex t:=by
  rw [ex,mul_add,Complex.exp_add];rfl
lemma ex_sub (z t:ℂ):ex (z-t)=ex z/ex t:=by
  rw [ex,mul_sub,Complex.exp_sub];rfl
@[simp] lemma ex_neg (z:ℂ):ex (-z)=(ex z)⁻¹:=by simp [ex,Complex.exp_neg]
@[simp] lemma ex_zero:ex 0=1:=by simp [ex]
@[simp] lemma ex_one:ex 1=1:=by simp [ex]
@[simp] lemma ex_ne (z:ℂ):ex z≠0:=Complex.exp_ne_zero _
lemma ex_nat (n:ℕ) (z:ℂ):ex (n*z)=ex z^n:=by
  simp [ex,mul_left_comm (tatePeriod),Complex.exp_nat_mul]
lemma ex_int (n:ℤ) (z:ℂ):ex (n*z)=ex z^n:=by
  simp [ex,mul_left_comm (tatePeriod),Complex.exp_int_mul]
@[simp] lemma ex_ic (n:ℤ):ex n=1:=by simpa using ex_int n 1
@[simp] lemma ex_nc (n:ℕ):ex n=1:=by simpa using ex_nat n 1
lemma ex_eq_one:ex z=1 ↔ ∃ n:ℤ,z=n:=by
  rw [ex,Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm (tatePeriod)]
  exact mul_left_inj' tatePeriod_ne_zero
lemma ex_half:ex (1/2) = -1:=by
  rw [ex,tatePeriod,show 2*(Real.pi:ℂ)*Complex.I*(1/2)=Real.pi*Complex.I by ring,
    Complex.exp_pi_mul_I]
lemma ex_q (h:ℝ) (z:ℂ):ex (z/h)=Function.Periodic.qParam h z:=by
  rw [ex,tatePeriod,Function.Periodic.qParam, ← mul_div_assoc]
lemma ex_lt (τ:ℍ) : ‖ex τ‖ < 1:=norm_exp_two_pi_I_lt_one τ
lemma ex_lt' (h:0<z.im) : ‖ex z‖ < 1:=ex_lt ⟨_,h⟩
lemma ex_deriv (z:ℂ):HasDerivAt ex ((tatePeriod)*ex z) z:=by
  rw [mul_comm]
  simpa [ex] using! ((hasDerivAt_id' z).const_mul (tatePeriod)).cexp
lemma ex_ana (z:ℂ):AnalyticAt ℂ ex z:=by unfold ex;fun_prop
lemma ex_ana_comp {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f:E→ℂ} {x} (h:AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t=>ex (f t)) x:=(ex_ana _).comp h
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
