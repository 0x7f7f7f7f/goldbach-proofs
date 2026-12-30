import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_MixedTate_Elliptic_J
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Shared_TatePeriod
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_Transcendence_Geo_Analytic_SCV
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P004
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
abbrev Obj.prod (X Y:C.Obj):C.Obj where
  wire:=Knobs.prod X.wire Y.wire
  num:=X.num.prod Y.num
  den:=X.den.prod Y.den
  le:=by intro s z h;rw [Zone.mem_prod] at h ⊢; exact ⟨X.le h.1,Y.le h.2⟩
lemma Obj.legal_prod:Legal (@prod G kx C):=by unfold prod;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1)) (Plot.app (legal_num J_1) (Plot.reindex a r))) (Plot.app (legal_num J_1) a_1))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1)) (Plot.app (legal_den J_1) (Plot.reindex a r))) (Plot.app (legal_den J_1) a_1))) (plot_proof fun i=>prod._proof_1 (x (ieval r i)) (x_1 i)))
namespace Descends
lemma fst (X Y:C.Obj):Descends ((Obj.prod X Y)) X (Knobs.fst ..):=by
  constructor <;> simp [Obj.prod]
lemma snd (X Y:C.Obj):Descends ((Obj.prod X Y)) Y (Knobs.snd ..):=by
  constructor <;> simp [Obj.prod]
lemma pair {f:kx.Arr X.wire Y.wire} {g:kx.Arr X.wire Z.wire}
    (hf:Descends X Y f) (hg:Descends X Z g) :
    Descends X ((Obj.prod Y Z)) (f.pair g):=by
  apply mk' <;> simp [Obj.prod]
  · exact fun _ hx=>⟨hf.num hx,hg.num hx⟩
  · exact fun _ hx=>⟨hf.den hx,hg.den hx⟩
lemma inl (X Y:C.Obj):Descends X ((Obj.prod X Y)) (Knobs.inl ..):=by
  apply mk' <;> simp [Obj.prod]
lemma inr (X Y:C.Obj):Descends Y ((Obj.prod X Y)) (Knobs.inr ..):=by
  apply mk' <;> simp [Obj.prod]
end Descends
namespace Obj
namespace El
def fst (z:((Obj.prod X Y)).El s):X.El s:=(Descends.fst X Y).act z
def snd (z:((Obj.prod X Y)).El s):Y.El s:=(Descends.snd X Y).act z
def pair (x:X.El s) (y:Y.El s):((Obj.prod X Y)).El s :=
  (Descends.inl X Y).act x+(Descends.inr X Y).act y
lemma legal_fst:Legal (@fst G kx C s):=by unfold fst;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_2) (Plot.app (Plot.app (legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>Descends.fst (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2)
lemma legal_snd:Legal (@snd G kx C s):=by unfold snd;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_2) (Plot.app (Plot.app (legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>Descends.snd (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2)
lemma legal_pair:Legal (@pair G kx C s):=by unfold pair;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (legal_add J_3) (Plot.app (Plot.app (legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.app (legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Knobs.Coherent.legal_inl J_3) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)))) (plot_proof fun i=>Descends.inl (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))))) (Plot.reindex a_2 r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (Plot.app (legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Knobs.Coherent.legal_inr J_3) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)))) (plot_proof fun i=>Descends.inr (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))))) a_3))
@[simp] theorem view_fst (p:C.Pin s ((Obj.prod X Y)).wire) (h:(((Obj.prod X Y)).num).contains (p)) :
    (((Obj.prod X Y)).view p h).fst=X.view p.fst (Zone.mem_prod.mp h).1:=rfl
@[simp] theorem view_snd (p:C.Pin s ((Obj.prod X Y)).wire) (h:(((Obj.prod X Y)).num).contains (p)) :
    (((Obj.prod X Y)).view p h).snd=Y.view p.snd (Zone.mem_prod.mp h).2:=rfl
@[simp] theorem pair_view (p:C.Pin s X.wire) (q:C.Pin s Y.wire)
    (h:(X.num).contains (p)) (k:(Y.num).contains (q)) :
    (X.view p h).pair (Y.view q k) =
      ((Obj.prod X Y)).view (p.pair q) (by simp [prod,h,k]):=rfl
variable (x:X.El s) (y:Y.El s) (z z':((Obj.prod X Y)).El s)
@[simp] theorem fst_pair:(x.pair y).fst=x:=by
  induction x using El.ind;induction y using El.ind;simp
@[simp] theorem snd_pair:(x.pair y).snd=y:=by
  induction x using El.ind;induction y using El.ind;simp
@[simp] theorem eta:z.fst.pair z.snd=z:=by
  induction z using El.ind;simp
lemma ext {z z':((Obj.prod X Y)).El s} (h:z.fst=z'.fst) (g:z.snd=z'.snd) :
    z=z':=by rw [← z.eta,h,g,eta]
lemma ext_iff {z z':(Obj.prod X Y).El s} :
    z=z'↔z.fst=z'.fst∧z.snd=z'.snd :=
  ⟨by rintro rfl;exact ⟨rfl,rfl⟩,fun h=>El.ext h.1 h.2⟩
@[simp] theorem pair_inj {x x':X.El s} {y y':Y.El s} :
    x.pair y=x'.pair y'↔x=x'∧y=y':=by
  rw [El.ext_iff];simp
@[simp] theorem fst_zero:(0:((Obj.prod X Y)).El s).fst=0:=by
  rw [← view_zero,view_fst,view_eq_zero];simp
@[simp] theorem fst_add:(z+z').fst=z.fst+z'.fst:=by
  induction z using El.ind;induction z' using El.ind;simp
@[simp] theorem fst_neg:(-z).fst = -z.fst:=by induction z using El.ind;simp
@[simp] theorem fst_sub:(z-z').fst=z.fst - z'.fst:=by simp [sub_eq_add_neg]
@[simp] theorem snd_zero:(0:((Obj.prod X Y)).El s).snd=0:=by
  rw [← view_zero,view_snd,view_eq_zero];simp
@[simp] theorem snd_add:(z+z').snd=z.snd+z'.snd:=by
  induction z using El.ind;induction z' using El.ind;simp
@[simp] theorem snd_neg:(-z).snd = -z.snd:=by induction z using El.ind;simp
@[simp] theorem snd_sub:(z-z').snd=z.snd - z'.snd:=by simp [sub_eq_add_neg]
@[simp] theorem pair_zero:(0:X.El s).pair (0:Y.El s)=0:=by apply El.ext <;> simp
@[simp] theorem pair_eq_zero:x.pair y=0↔x=0∧y=0:=by
  rw [El.ext_iff];simp
lemma exists_pair {p:((Obj.prod X Y)).El s→Prop} :
    (∃ z,p z) ↔ ∃ x y,p (pair x y) :=
  ⟨fun ⟨z,h⟩=>⟨z.fst,z.snd,by simpa⟩,fun ⟨_,_,h⟩=>⟨_,h⟩⟩
lemma forall_pair {p:((Obj.prod X Y)).El s→Prop} :
    (∀ z,p z) ↔ ∀ x y,p (pair x y) :=
  ⟨fun h _ _=>h _,fun h z=>by simpa using h z.fst z.snd⟩
end El
namespace Sub
def prod (U:X.Sub) (V:Y.Sub):((Obj.prod X Y)).Sub where
  zone:=U.zone.prod V.zone
  lo:=by intro s z h;rw [Zone.mem_prod] at h ⊢; exact ⟨U.lo h.1,V.lo h.2⟩
  hi:=by intro s z h;rw [Zone.mem_prod] at h ⊢; exact ⟨U.hi h.1,V.hi h.2⟩
lemma legal_prod:Legal (@prod G kx C):=by unfold prod;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (Plot.app (Obj.legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J_3) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (legal_zone J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex a_2 r_2))) (Plot.app (Plot.app (legal_zone J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) a_3))) (plot_proof fun i=>prod._proof_1 (x_2 (ieval r_2 i)) (x_3 i))) (plot_proof fun i=>prod._proof_2 (x_2 (ieval r_2 i)) (x_3 i)))
@[simp] theorem mem_prod {z:((Obj.prod X Y)).El s} {U:X.Sub} {V:Y.Sub} :
    (U.prod V).contains (z)↔(U).contains (z.fst)∧(V).contains (z.snd):=by
  induction z using El.ind;simp [prod]
@[simp] theorem dim_prod (U:X.Sub) (V:Y.Sub) :
    (U.prod V).dim=U.dim+V.dim:=by
  simp [dim,prod]
  abel
end Sub
@[simp] theorem dim_prod:((Obj.prod X Y)).dim=X.dim+Y.dim :=
  Sub.dim_prod (⊤ : X.Sub) (⊤ : Y.Sub)
end Obj
namespace Descends
open Obj
@[simp] theorem fst_act (z:((Obj.prod X Y)).El s):(fst X Y).act z=z.fst:=rfl
@[simp] theorem snd_act (z:((Obj.prod X Y)).El s):(snd X Y).act z=z.snd:=rfl
lemma comp_act {f:kx.Arr X.wire Y.wire} {g:kx.Arr Y.wire Z.wire}
    (hg:Descends Y Z g) (hf:Descends X Y f) (x:X.El s) :
    (hg.comp hf).act x=hg.act (hf.act x):=by
  induction x using El.ind
  simp
lemma pair_act {f:kx.Arr X.wire Y.wire} {g:kx.Arr X.wire Z.wire}
    (hf:Descends X Y f) (hg:Descends X Z g) (x:X.El s) :
    (hf.pair hg).act x=(hf.act x).pair (hg.act x):=by
  induction x using El.ind
  simp
@[simp] theorem id_act (x:X.El s):(id X).act x=x:=by
  induction x using El.ind
  simp
@[simp] theorem inl_act (x:X.El s):(inl X Y).act x=x.pair 0:=by
  induction x using El.ind
  rw [← Y.view_zero,El.pair_view]
  simp
@[simp] theorem inr_act (y:Y.El s):(inr X Y).act y=El.pair 0 y:=by
  induction y using El.ind
  rw [← X.view_zero,El.pair_view]
  simp
end Descends
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
namespace Obj.Sub
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
def dom (R:((Obj.prod X Y)).Sub):X.Sub:=(Descends.fst X Y).push R
def range (R:((Obj.prod X Y)).Sub):Y.Sub:=(Descends.snd X Y).push R
def inv (R:((Obj.prod X Y)).Sub):((Obj.prod Y X)).Sub :=
  ((Descends.snd Y X).pair (Descends.fst Y X)).pull R
def vert (R:((Obj.prod X Y)).Sub):Y.Sub:=(Descends.inr X Y).pull R
def ker (R:((Obj.prod X Y)).Sub):X.Sub:=(Descends.inl X Y).pull R
def relImage (R:((Obj.prod X Y)).Sub) (U:X.Sub):Y.Sub :=
  (R⊓U.prod ⊤).range
def relPreimage (R:((Obj.prod X Y)).Sub) (V:Y.Sub):X.Sub :=
  (R⊓(⊤ : X.Sub).prod V).dom
open Descends in
def after (S:((Obj.prod Y Z)).Sub) (R:((Obj.prod X Y)).Sub):((Obj.prod X Z)).Sub :=
  ((fst X _).pair ((snd Y Z).comp (snd ..))).push
    (((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
      (snd ..).pull S)
open Descends in
def pair (R:((Obj.prod X Y)).Sub) (S:((Obj.prod X Z)).Sub):((Obj.prod X (Obj.prod Y Z))).Sub :=
  ((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
    ((fst X _).pair ((snd Y Z).comp (snd ..))).pull S
lemma legal_dom:Legal (@dom G kx C):=by unfold dom;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_push J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>Descends.fst (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2
lemma legal_range:Legal (@range G kx C):=by unfold range;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_push J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>Descends.snd (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2
lemma legal_inv:Legal (@inv G kx C):=by unfold inv;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :) :) (@plot_proof J_2 (fun i=>Descends (Obj.prod (x_1 (ieval r_1 i)) (x (ieval r (ieval r_1 i)))) (Obj.prod (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i))) (Knobs.Arr.pair (Knobs.snd (x_1 (ieval r_1 i)).wire (x (ieval r (ieval r_1 i))).wire) (Knobs.fst (x_1 (ieval r_1 i)).wire (x (ieval r (ieval r_1 i))).wire))) fun i=>inv._proof_1) :) a_2 :)
lemma legal_vert:Legal (@vert G kx C):=by unfold vert;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_2) (Plot.reindex a_1 r_1)) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (Knobs.Coherent.legal_inr J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>Descends.inr (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2
lemma legal_ker:Legal (@ker G kx C):=by unfold ker;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) (Plot.app (Plot.app (Knobs.Coherent.legal_inl J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex a_1 r_1)))) (plot_proof fun i=>Descends.inl (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2
lemma legal_relImage:Legal (@relImage G kx C):=by unfold relImage;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (legal_range J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (Plot.app (Plot.app (legal_inf J_3) (Plot.app
  (Plot.app (Obj.legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.reindex a_2 r_2)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_3)
  (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) a_3) (Plot.app (legal_top J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2))))
lemma legal_relPreimage:Legal (@relPreimage G kx C):=by unfold relPreimage;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (legal_dom J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (Plot.app (Plot.app
  (legal_inf J_3) (Plot.app (Plot.app (Obj.legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.reindex a_2 r_2)) (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (legal_top J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) a_3))
set_option maxHeartbeats 2000000 in
lemma legal_after:Legal (@after G kx C):=by unfold after;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_push J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i=>Descends (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i)))) (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.snd (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i=>after._proof_1) :) (Plot.app (Plot.app (Plot.app
  (legal_inf J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4)
  (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
  (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app
  (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app
  (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i=>Descends (Obj.prod (x (ieval r
  (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
  (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.fst (x_1 (ieval r_1 (ieval r_2
  (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i =>
  after._proof_2) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app
  (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i=>Descends
  (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))
  (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)) fun i=>after._proof_3) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :)
set_option maxHeartbeats 2000000 in
lemma legal_pair:Legal (@pair G kx C):=by unfold pair;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>(Plot.app (Plot.app (Plot.app (legal_inf J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i=>Descends (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.fst (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i=>after._proof_2) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
  (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app
  (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app
  (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app
  (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i=>Descends (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2
  (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i)))) (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1
  (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.snd (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2
  (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i=>after._proof_1) :) a_4 :) :)
variable {R:((Obj.prod X Y)).Sub} {x:X.El s} {y:Y.El s}
lemma mem_dom:(R.dom).contains (x) ↔ ∃ y,(R).contains (x.pair y):=by
  simp [dom,Obj.mem_hull,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Zone.mem_image,El.exists_pair]
lemma mem_range:(R.range).contains (y) ↔ ∃ x,(R).contains (El.pair x y):=by
  simp [range,Obj.mem_hull,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Zone.mem_image,Obj.Sub.mem_dom,El.exists_pair]
@[simp] theorem mem_vert:(R.vert).contains (y)↔(R).contains (El.pair 0 y):=by simp [vert]
@[simp] theorem mem_ker:(R.ker).contains (x)↔(R).contains (x.pair 0):=by simp [ker]
@[simp] theorem mem_inv {z:((Obj.prod Y X)).El s} :
    (R.inv).contains (z)↔(R).contains (z.snd.pair z.fst):=by
  rw [inv,Descends.mem_pull,Descends.pair_act]
  rfl
lemma mem_relImage {U:X.Sub} :
    (R.relImage U).contains (y) ↔ ∃ x,(U).contains (x)∧(R).contains (x.pair y):=by
  simp [relImage,Obj.mem_hull,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Zone.mem_image,Obj.Sub.mem_dom,and_comm]
lemma mem_relPreimage {V:Y.Sub} :
    (R.relPreimage V).contains (x) ↔ ∃ y,(V).contains (y)∧(R).contains (x.pair y):=by
  simp [relPreimage,Obj.Sub.mem_relImage,Obj.mem_hull,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Zone.mem_image,Obj.Sub.mem_dom,and_comm]
open Descends in
private lemma act12 (z:((Obj.prod X (Obj.prod Y Z))).El s) :
    ((fst X _).pair ((fst Y Z).comp (snd ..))).act z=z.fst.pair z.snd.fst:=by
  rw [pair_act (fst ..) ((fst Y Z).comp (snd ..)),comp_act (fst Y Z) (snd ..)];rfl
open Descends in
private lemma act13 (z:((Obj.prod X (Obj.prod Y Z))).El s) :
    ((fst X _).pair ((snd Y Z).comp (snd ..))).act z=z.fst.pair z.snd.snd:=by
  rw [pair_act (fst ..) ((snd Y Z).comp (snd ..)),comp_act (snd Y Z) (snd ..)];rfl
lemma mem_after {S:((Obj.prod Y Z)).Sub} {z:((Obj.prod X Z)).El s} :
    (S.after R).contains (z) ↔ ∃ y,(R).contains (z.fst.pair y)∧(S).contains (El.pair y z.snd):=by
  rw [after,Descends.mem_push]
  simp [act12,act13,El.exists_pair,El.ext_iff]
@[simp] theorem mem_pair {S:((Obj.prod X Z)).Sub} {z:((Obj.prod X (Obj.prod Y Z))).El s} :
    (R.pair S).contains (z)↔(R).contains (z.fst.pair z.snd.fst)∧(S).contains (z.fst.pair z.snd.snd):=by
  simp [pair,act12,act13]
lemma dim_vert_add_dom (R:((Obj.prod X Y)).Sub) :
    R.vert.dim+R.dom.dim=R.dim:=by
  have k:R⊓(Descends.fst X Y).pull ⊥ = (⊥ : X.Sub).prod R.vert:=by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h:x=0 <;> simp [h]
  simpa [k,dom] using (Descends.fst X Y).dim R
lemma dim_ker_add_range (R:((Obj.prod X Y)).Sub) :
    R.ker.dim+R.range.dim=R.dim:=by
  have k:R⊓(Descends.snd X Y).pull ⊥ = R.ker.prod ⊥ := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h:y=0 <;> simp [h]
  simpa [k,range] using (Descends.snd X Y).dim R
lemma zone_dom (R:((Obj.prod X Y)).Sub) :
    R.dom.zone=R.zone.image (Knobs.fst ..):=by
  change R.zone.image _⊔X.den=_
  apply sup_eq_left.mpr
  intro s x hx
  apply Zone.mem_image.mpr
  exact ⟨x.pair 0,R.lo (by simpa [Obj.prod]),by simp⟩
end Obj.Sub
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G}
lemma Zone.lift_image {I:NSA.Obj} [Testable I] {A B:I→kx.Wire}
    (U:∀ i,C.Zone (A i)) (f:∀ i,kx.Arr (A i) (B i)) (y:∀ i,C.Pin s (B i))
    (h:∀ i,((U i).image (f i)).contains (y i))
    (hA:Legal A) (hB:Legal B)
    (hU:Legal U) (hf:Legal f) (hy:Legal y) :
    ∃ x:∀ i,C.Pin s (A i),Legal x ∧ ∀ i,(U i).contains (x i)∧C.act (f i) (x i)=y i:=by
  obtain ⟨J,r,t,e⟩:=Testable.exists_retract (A:=I)
  obtain ⟨x,hx,g⟩:=C.lift_image
    (A:=fun j=>A (r j)) (B:=fun j=>B (r j))
    (U:=fun j=>U (r j)) (f:=fun j=>f (r j)) (y:=fun j=>y (r j))
    (by exact fun I_1=>plot_fun fun J_1 r_1 x a=>Plot.app (hA J_1) (Plot.app (legal_ieval_const r J_1) a)) (by exact fun I_1=>plot_fun fun J_1 r_1 x a=>Plot.app (hB J_1) (Plot.app (legal_ieval_const r J_1) a))
      (by exact fun I_1=>plot_fun fun J_1 r_1 x a=>Plot.app (hU J_1) (Plot.app (legal_ieval_const r J_1) a)) (by exact fun I_1=>plot_fun fun J_1 r_1 x a=>Plot.app (hf J_1) (Plot.app (legal_ieval_const r J_1) a))
      (by exact fun I_1=>plot_fun fun J_1 r_1 x a=>Plot.app (hy J_1) (Plot.app (legal_ieval_const r J_1) a)) (fun _=>h _)
  let P (k:I→I):=∃ x:∀ i,C.Pin s (A (k i)),Legal x ∧
    ∀ i,(U (k i)).contains (x i)∧C.act (f (k i)) (x i)=y (k i)
  have hp:P (fun i=>r (t i)):=⟨fun i=>x (t i),by exact fun I_1=>plot_fun fun J_1 r_1 x_1 a=>Plot.app (hx J_1) (Plot.app (legal_ieval_const t J_1) a),fun i=>g _⟩
  rw [funext e] at hp
  exact hp
namespace Obj
variable {I:NSA.Obj} [Testable I] {X Y:I→C.Obj}
lemma lift_view {x:∀ i,(X i).El s} (hx:Legal x) :
    ∃ p:∀ i,C.Pin s (X i).wire,Legal p ∧
      ∃ h:∀ i,((X i).num).contains (p i),x=fun i=>(X i).view (p i) (h i):=by
  obtain ⟨p,hp,g⟩ :=
    (legal_family_present_iff (fun i p x=>∃ h,x=(X i).view p h) x).mp hx
  choose h hh using g
  exact ⟨p,hp,h,funext hh⟩
lemma Sub.lift_dom (R:∀ i,(Obj.prod (X i) (Y i)).Sub) (x:∀ i,(X i).El s)
    (h:∀ i,((R i).dom).contains (x i))
    (hX:Legal X) (hY:Legal Y)
    (hR:Legal R) (hx:Legal x) :
    ∃ y:∀ i,(Y i).El s,Legal y ∧ ∀ i,(R i).contains ((x i).pair (y i)):=by
  obtain ⟨p,hp,k,rfl⟩:=lift_view hx
  obtain ⟨z,hz,g⟩:=Zone.lift_image (hA:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) a)) (Plot.app (hY J) a)))
    (hB:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a))
    (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_zone J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) a)) (Plot.app (hY J) a))) (Plot.app (hR J) a))
    (hf:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (legal_wire J) (Plot.app (hX J) a))) (Plot.app (legal_wire J) (Plot.app (hY J) a))) (hy:=by exact fun I=>hp I) (fun i =>
    (R i).zone)
    (fun i=>Knobs.fst ..) p (by simpa [Sub.zone_dom] using h)
  let w (i:I):=(Obj.prod (X i) (Y i)).view (z i) ((R i).hi (g i).1)
  refine ⟨fun i=>(w i).snd,by unfold w;exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (El.legal_snd J) (Plot.app (hX J) a)) (Plot.app (hY J) a)) (Plot.app (Plot.app (Plot.app (legal_view J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) a)) (Plot.app (hY J) a))) (Plot.app (hz J) a)) (plot_proof fun i=>(R (x i)).hi (g (x i)).left)),fun i => ?_⟩
  have e:(w i).fst=(X i).view (p i) (k i):=by
    unfold w
    rw [El.view_fst,view_eq, ← act_fst,(g i).2]
    simp
  dsimp only
  rw [← e,El.eta]
  exact Sub.view_mem.mpr (g i).1
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
namespace Obj.Sub
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
structure IsGraph (R:((Obj.prod X Y)).Sub) (s:Obs G):Prop where
  total:∀ x:X.El s, ∃ y,(R).contains (x.pair y)
  single:∀ ⦃x:X.El s⦄ ⦃y z⦄, (R).contains (x.pair y)→(R).contains (x.pair z)→y=z
variable {R:((Obj.prod X Y)).Sub}
lemma isGraph_iff :
    R.IsGraph s↔LeAt s ⊤ R.dom∧LeAt s R.vert ⊥ := by
  constructor
  · intro h
    exact ⟨fun x _=>mem_dom.mpr (h.total x),fun _ hy =>
      mem_bot.mpr (h.single (mem_vert.mp hy) (by simp))⟩
  · rintro ⟨h,k⟩
    refine ⟨fun _=>mem_dom.mp (h mem_top), ?_⟩
    intro x y z hy hz
    apply sub_eq_zero.mp (mem_bot.mp (k (mem_vert.mpr ?_)))
    rw [show El.pair 0 (y-z)=x.pair y - x.pair z by apply El.ext <;> simp]
    exact R.sub_mem hy hz
lemma IsGraph.atObs (h:R.IsGraph ⊤) (s:Obs G):R.IsGraph s:=by
  rw [isGraph_iff] at *
  exact ⟨.of_le (leAt_top.mp h.1), .of_le (leAt_top.mp h.2)⟩
lemma isGraph_of_iff (f:X.El s→Y.El s)
    (h:∀ x y,(R).contains (x.pair y)↔f x=y):R.IsGraph s where
  total x:=⟨_,(h x _).mpr rfl⟩
  single:=fun _ _ _ ha hb=>((h _ _).mp ha).symm.trans ((h _ _).mp hb)
namespace IsGraph
def run (h:R.IsGraph s) (x:X.El s):Y.El s:=(h.total x).choose
variable (h:R.IsGraph s)
lemma mem (x:X.El s):(R).contains (x.pair (h.run x)):=(h.total x).choose_spec
lemma mem_iff {x:X.El s} {y}:(R).contains (x.pair y)↔h.run x=y :=
  ⟨fun k=>h.single (h.mem _) k,by rintro rfl;exact h.mem x⟩
@[simp] theorem run_zero:h.run 0=0:=h.mem_iff.mp (by simp)
@[simp] theorem run_add (x y:X.El s):h.run (x+y)=h.run x+h.run y:=by
  apply h.mem_iff.mp
  have e:(x+y).pair (h.run x+h.run y) =
      x.pair (h.run x)+y.pair (h.run y):=by apply El.ext <;> simp
  rw [e]
  exact R.add_mem (h.mem x) (h.mem y)
@[simp] theorem run_neg (x:X.El s):h.run (-x) = -h.run x :=
  eq_neg_of_add_eq_zero_left (by rw [← run_add];simp)
@[simp] theorem run_sub (x y:X.El s):h.run (x-y)=h.run x - h.run y:=by
  simp [sub_eq_add_neg]
lemma legal_run:Legal (@run G kx C s):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→HX.Obj C),Plot x → ∀ (x_1:NSA.Obj.El ↑I→HX.Obj C),Plot x_1 → ∀ (x_2:(i:NSA.Obj.El ↑I)→Obj.Sub (Obj.prod (x i) (x_1 i))),Plot x_2 → ∀ (x_3:∀ (i:NSA.Obj.El ↑I),IsGraph
    (x_2 i) s),Plot x_3 → ∀ (x_4:(i:NSA.Obj.El ↑I)→El (x i) s),Plot x_4→Plot fun i=>run (x_3 i) (x_4 i) from fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun
    fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>h J_4 (fun j=>x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) (fun j=>x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) (fun j=>x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) (fun j=>x_3 (ieval r_3 j))
    (Plot.reindex ‹Plot x_3› r_3) x_4 ‹Plot x_4›
  refine fun I X hX Y hY R hR h hh x hx=>(?_:Plot fun i=>run (h i) (x i))
  obtain ⟨y,hy,m⟩:=Sub.lift_dom (hX:=by exact fun I_1=>Plot.asLegal hX I_1) (hY:=by exact fun I_1=>Plot.asLegal hY I_1) (hR:=by exact fun I_1=>Plot.asLegal hR I_1) (hx:=by exact fun I_1=>Plot.asLegal hx I_1) R x (fun i =>
    mem_dom.mpr ((h i).total _))
  have e:(fun i=>(h i).run (x i))=y :=
    funext fun i=>(h i).mem_iff.mp (m i)
  rw [e]
  exact plot_iff_legal.mpr hy
end IsGraph
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
structure Hom (X Y:C.Obj) where
  graph:((Obj.prod X Y)).Sub
  isGraph:graph.IsGraph ⊤
open Obj
namespace Hom
lemma graph_injective:Function.Injective (@graph G kx C X Y):=by
  intro ⟨r,_⟩ ⟨t,_⟩ h
  change r=t at h
  subst t;rfl
@[simp] theorem graph_inj {f g:(Hom X Y)}:f.graph=g.graph↔f=g :=
  graph_injective.eq_iff
instance:Law ((Hom X Y)) C.zoneSpace:=Law.pull graph
instance:AllLegal ((Hom X Y)):=⟨fun f=>legal_all f.graph⟩
lemma legal_mk:Legal (@Hom.mk G kx C):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 Y hY =>
    plot_fun fun T3 r3 R hR =>
    plot_fun fun I r4 h hh => ?_
  have hR:=(hR.reindex r4)
  exact hR
lemma legal_graph:Legal (@graph G kx C):=by
  refine legal_fun fun T1 X hX =>
    plot_fun fun T2 r2 Y hY =>
    plot_fun fun I r3 f hf => ?_
  exact hf
def apply (f:(Hom X Y)) {s} (x:X.El s):Y.El s:=(f.isGraph.atObs s).run x
instance:CoeFun ((Hom X Y)) (fun _=>∀ {s},X.El s→Y.El s):=⟨apply⟩
lemma legal_apply:Legal (fun (X Y:C.Obj) (f:(Hom X Y)) (x:X.El s)=>f x):=by
  unfold apply;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.IsGraph.legal_run J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (Plot.app (Plot.app (legal_graph J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex a_2 r_2))) (plot_proof fun i=>apply._proof_1 (x_2 (ieval r_2 i)))) a_3)
lemma pair_mem_graph {x:X.El s} {y:Y.El s} {f:(Hom X Y)} :
    (f.graph).contains (x.pair y)↔f x=y:=(f.isGraph.atObs s).mem_iff
@[simp] theorem mem_graph {z:((Obj.prod X Y)).El s} {f:(Hom X Y)} :
    (f.graph).contains (z)↔f z.fst=z.snd:=by rw [← pair_mem_graph,El.eta]
lemma ext {f g:(Hom X Y)} (h:∀ x:X.El ⊤, f x=g x):f=g :=
  graph_injective (Sub.ext fun z=>by simp [h])
lemma congr {f g:(Hom X Y)} (h:f=g) (x:X.El s):f x=g x:=by rw [h]
@[simp] theorem apply_zero (f:(Hom X Y)):f (0:X.El s)=0:=Sub.IsGraph.run_zero _
@[simp] theorem apply_add (f:(Hom X Y)) (x y:X.El s):f (x+y)=f x+f y :=
  Sub.IsGraph.run_add _ _ _
@[simp] theorem apply_neg (f:(Hom X Y)) (x:X.El s):f (-x) = -f x :=
  Sub.IsGraph.run_neg _ _
@[simp] theorem apply_sub (f:(Hom X Y)) (x y:X.El s):f (x-y)=f x - f y :=
  Sub.IsGraph.run_sub _ _ _
end Hom
def Obj.Sub.toHom (R:((Obj.prod X Y)).Sub) (h:R.IsGraph ⊤):(Hom X Y):=⟨R,h⟩
lemma Obj.Sub.legal_toHom:Legal (@toHom G kx C):=Hom.legal_mk
@[simp] theorem Obj.Sub.graph_toHom (R:((Obj.prod X Y)).Sub) (h:R.IsGraph ⊤) :
    (R.toHom h).graph=R:=rfl
lemma Obj.Sub.toHom_apply {R:((Obj.prod X Y)).Sub} {h:R.IsGraph ⊤}
    {x:X.El s} {y:Y.El s}:R.toHom h x=y↔(R).contains (x.pair y):=Hom.pair_mem_graph.symm
namespace Hom
def comp (g:(Hom Y Z)) (f:(Hom X Y)):(Hom X Z) where
  graph:=g.graph.after f.graph
  isGraph:=Sub.isGraph_of_iff (fun x=>g (f x)) (by simp [Sub.mem_after])
def pair (f:(Hom X Y)) (g:(Hom X Z)):(Hom X (Obj.prod Y Z)) where
  graph:=f.graph.pair g.graph
  isGraph:=Sub.isGraph_of_iff (fun x=>(f x).pair (g x)) (by simp [El.ext_iff])
lemma legal_comp:Legal (@comp G kx C):=by unfold comp;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_after J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (legal_graph J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.reindex a_3 r_3))) (Plot.app (Plot.app (Plot.app (legal_graph J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) a_4))) (plot_proof fun i=>comp._proof_1 (x_3 (ieval r_3 i)) (x_4 i)))
lemma legal_pair:Legal (@pair G kx C):=by unfold pair;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.app (Plot.app (legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pair J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (legal_graph J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex a_3 r_3))) (Plot.app (Plot.app (Plot.app (legal_graph J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) a_4))) (plot_proof fun i=>pair._proof_1 (x_3 (ieval r_3 i)) (x_4 i)))
@[simp] theorem comp_apply (g:(Hom Y Z)) (f:(Hom X Y)) (x:X.El s) :
    g.comp f x=g (f x):=by
  rw [← pair_mem_graph];simp [comp,Sub.mem_after]
@[simp] theorem pair_apply (f:(Hom X Y)) (g:(Hom X Z)) (x:X.El s) :
    f.pair g x=(f x).pair (g x):=by rw [← pair_mem_graph];simp [pair]
end Hom
namespace Descends
variable {f:kx.Arr X.wire Y.wire} (h:Descends X Y f)
def hom:(Hom X Y) where
  graph:=((id X).pair h).push ⊤
  isGraph:=Sub.isGraph_of_iff h.act (by simp [Descends.mem_push,pair_act (id X) h])
lemma legal_hom:Legal (@hom G kx C):=by unfold hom;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_mk J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_push J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.app (legal_prod J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_3) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (Knobs.Coherent.legal_id J_3) (Plot.app (legal_wire J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)))) (Plot.reindex a_2 r_2))) (plot_proof fun i=>hom._proof_1 (x_3 i))) (Plot.app (Sub.legal_top J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)))) (plot_proof fun i=>hom._proof_2 (x_3 i)))
lemma hom_apply (x:X.El s):h.hom x=h.act x:=by
  rw [← Hom.pair_mem_graph]
  simp [hom,Descends.mem_push,pair_act (id X) h]
@[simp] theorem hom_view (p:C.Pin s X.wire) (hp:(X.num).contains (p)) :
    h.hom (X.view p hp)=Y.view (C.act f p) (h.num hp):=by rw [hom_apply,act_view]
end Descends
namespace Hom
def id (X:C.Obj):(Hom X X):=(Descends.id X).hom
def fst (X Y:C.Obj):(Hom (Obj.prod X Y) X):=(Descends.fst X Y).hom
def snd (X Y:C.Obj):(Hom (Obj.prod X Y) Y):=(Descends.snd X Y).hom
def inl (X Y:C.Obj):(Hom X (Obj.prod X Y)):=(Descends.inl X Y).hom
def inr (X Y:C.Obj):(Hom Y (Obj.prod X Y)):=(Descends.inr X Y).hom
def swap (X Y:C.Obj):(Hom (Obj.prod X Y) (Obj.prod Y X)):=(snd ..).pair (fst ..)
lemma legal_id:Legal (@id G kx C):=by unfold id;exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J) a) a) (Plot.app (Knobs.Coherent.legal_id J) (Plot.app (legal_wire J) a))) (plot_proof fun i=>Descends.id (x i)))
lemma legal_fst:Legal (@fst G kx C):=by unfold fst;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.reindex a r)) a_1)) (Plot.reindex a r)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i=>Descends.fst (x (ieval r i)) (x_1 i)))
lemma legal_snd:Legal (@snd G kx C):=by unfold snd;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.reindex a r)) a_1)) a_1) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i=>Descends.snd (x (ieval r i)) (x_1 i)))
lemma legal_inl:Legal (@inl G kx C):=by unfold inl;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.reindex a r)) (Plot.app (Plot.app (legal_prod J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_inl J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i=>Descends.inl (x (ieval r i)) (x_1 i)))
lemma legal_inr:Legal (@inr G kx C):=by unfold inr;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) a_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_inr J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i=>Descends.inr (x (ieval r i)) (x_1 i)))
lemma legal_swap:Legal (@swap G kx C):=by unfold swap;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.reindex a r)) a_1)) a_1) (Plot.reindex a r)) (Plot.app (Plot.app (legal_snd J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_fst J_1) (Plot.reindex a r)) a_1))
variable (x:X.El s) (y:Y.El s) (z:((Obj.prod X Y)).El s)
@[simp] theorem id_apply:id X x=x:=by simp [id,Descends.hom_apply]
@[simp] theorem fst_apply:fst X Y z=z.fst:=by simp [fst,Descends.hom_apply]
@[simp] theorem snd_apply:snd X Y z=z.snd:=by simp [snd,Descends.hom_apply]
@[simp] theorem inl_apply:inl X Y x=x.pair 0:=by simp [inl,Descends.hom_apply]
@[simp] theorem inr_apply:inr X Y y=El.pair 0 y:=by simp [inr,Descends.hom_apply]
@[simp] theorem swap_apply:swap X Y z=z.snd.pair z.fst:=by simp [swap]
def plus (X:C.Obj):(Hom (Obj.prod X X) X) :=
  ((Descends.fst X X).add (Descends.snd ..)).hom
lemma legal_plus:Legal (@plus G kx C):=by unfold plus;exact (fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J) (Plot.app (Plot.app (legal_prod J) a) a)) a) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hadd J) (Plot.app (legal_wire J) (Plot.app (Plot.app (legal_prod J) a) a))) (Plot.app (legal_wire J) a)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (legal_wire J) a)) (Plot.app (legal_wire J) a))) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J) (Plot.app (legal_wire J) a)) (Plot.app (legal_wire J) a)))) (plot_proof fun i=>plus._proof_1 (x i)))
@[simp] theorem plus_apply (z:((Obj.prod X X)).El s) :
    plus X z=z.fst+z.snd:=by
  induction z using El.ind;simp [plus]
instance:Zero ((Hom X Y)):=⟨(Descends.zero X Y).hom⟩
instance:Add ((Hom X Y)):=⟨fun f g=>(plus Y).comp (f.pair g)⟩
instance:Neg ((Hom X Y)):=⟨fun f=>f.comp ((Descends.id X).neg.hom)⟩
@[simp] theorem zero_apply:(0:(Hom X Y)) x=0:=by
  induction x using El.ind
  change (Descends.zero X Y).hom _=_
  simp
@[simp] theorem add_apply (f g:(Hom X Y)) (x:X.El s) :
    (f+g) x=f x+g x:=by change (plus Y).comp _ x=_;simp
@[simp] theorem neg_apply (f:(Hom X Y)) (x:X.El s):(-f) x = -f x:=by
  change f.comp _ x=_
  rw [comp_apply, ← apply_neg]
  congr 1
  induction x using El.ind;simp
instance:AddCommGroup ((Hom X Y)) :=
  { nsmul:=nsmulRec
  , zsmul:=zsmulRec
  , add_assoc:=fun _ _ _=>ext fun _=>by simp [add_assoc]
  , zero_add:=fun _=>ext fun _=>by simp
  , add_zero:=fun _=>ext fun _=>by simp
  , neg_add_cancel:=fun _=>ext fun _=>by simp
  , add_comm:=fun _ _=>ext fun _=>by simp [add_comm] }
@[simp] theorem sub_apply (f g:(Hom X Y)) (x:X.El s) :
    (f - g) x=f x - g x:=by simp [sub_eq_add_neg]
lemma legal_zero:Legal (fun X Y:C.Obj=>(0:(Hom X Y))):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.reindex a r)) a_1) (Plot.app (Plot.app (Knobs.Coherent.legal_zero J_1) (Plot.app (legal_wire J_1) (Plot.reindex a r))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i=>Descends.zero (x (ieval r i)) (x_1 i)))
lemma legal_add:Legal (fun (X Y:C.Obj) (f g:(Hom X Y))=>f+g):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.app (legal_prod J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.app (legal_plus J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex a_2 r_2)) a_3))
lemma legal_neg:Legal (fun (X Y:C.Obj) (f:(Hom X Y)) => -f):=by exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)) a_2) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_neg J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Knobs.Coherent.legal_id J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))))) (plot_proof fun i=>instNeg._proof_1)))
lemma legal_sub:Legal (fun (X Y:C.Obj) (f g:(Hom X Y))=>f-g):=by
  simp only [sub_eq_add_neg];exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (legal_add J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex a_2 r_2)) (Plot.app (Plot.app (Plot.app (legal_neg J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) a_3))
variable {W:C.Obj}
def prod (f:(Hom X Y)) (g:(Hom Z W)):(Hom (Obj.prod X Z) (Obj.prod Y W)) :=
  (f.comp (fst ..)).pair (g.comp (snd ..))
def copair (f:(Hom X Z)) (g:(Hom Y Z)):(Hom (Obj.prod X Y) Z) :=
  f.comp (fst ..)+g.comp (snd ..)
lemma legal_prod:Legal (@prod G kx C):=by unfold prod;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex a_3 r_3) r_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4)) (Plot.reindex a_4 r_4)) (Plot.app (Plot.app (legal_fst J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4)) (Plot.reindex (Plot.reindex a_3 r_3) r_4)) a_5) (Plot.app (Plot.app (legal_snd J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4)) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4))))
lemma legal_copair:Legal (@copair G kx C):=by unfold copair;exact (fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (legal_add J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) (Plot.reindex a_3 r_3)) (Plot.app (Plot.app (legal_fst J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) a_4) (Plot.app (Plot.app (legal_snd J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3))))
@[simp] theorem prod_apply (f:(Hom X Y)) (g:(Hom Z W)) (z:((Obj.prod X Z)).El s) :
    f.prod g z=(f z.fst).pair (g z.snd):=by simp [prod]
@[simp] theorem copair_apply (f:(Hom X Z)) (g:(Hom Y Z)) (z:((Obj.prod X Y)).El s) :
    f.copair g z=f z.fst+g z.snd:=by simp [copair]
@[simp] theorem id_comp (f:(Hom X Y)):(id Y).comp f=f:=by apply Hom.ext;intro x;simp
@[simp] theorem comp_id (f:(Hom X Y)):f.comp (id X)=f:=by apply Hom.ext;intro x;simp
lemma comp_assoc (h:(Hom Z W)) (g:(Hom Y Z)) (f:(Hom X Y)) :
    (h.comp g).comp f=h.comp (g.comp f):=by apply Hom.ext;intro x;simp
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
open Obj
namespace Hom
def image (f:(Hom X Y)) (U:X.Sub):Y.Sub:=f.graph.relImage U
def preimage (f:(Hom X Y)) (V:Y.Sub):X.Sub:=f.graph.relPreimage V
def ker (f:(Hom X Y)):X.Sub:=f.preimage ⊥
def range (f:(Hom X Y)):Y.Sub:=f.image ⊤
def rank (f:(Hom X Y)):G.R:=f.range.dim
lemma legal_image:Legal (@image G kx C):=by unfold image;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_relImage J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.app (Plot.app (Plot.app (legal_graph J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex ‹Plot x_2› r_2))) ‹Plot x_3›
lemma legal_preimage:Legal (@preimage G kx C):=by unfold preimage;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_relPreimage J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.app (Plot.app (Plot.app (legal_graph J_3) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2)) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex ‹Plot x_2› r_2))) ‹Plot x_3›
lemma legal_ker:Legal (@ker G kx C):=by unfold ker;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_preimage J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›) (Plot.app (Sub.legal_bot J_2) (Plot.reindex ‹Plot x_1› r_1))
lemma legal_range:Legal (@range G kx C):=by unfold range;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›) (Plot.app (Sub.legal_top J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))
lemma legal_rank:Legal (@rank G kx C):=by unfold rank;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Sub.legal_dim J_2) (Plot.reindex ‹Plot x_1› r_1)) (Plot.app (Plot.app (Plot.app (legal_range J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›)
variable {f:(Hom X Y)} {U U':X.Sub} {V V':Y.Sub} {x:X.El s} {y:Y.El s}
lemma mem_image:(f.image U).contains (y) ↔ ∃ x,(U).contains (x)∧f x=y:=by
  simp [image,Obj.Sub.mem_relImage,Obj.mem_hull,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
@[simp] theorem mem_preimage:(f.preimage V).contains (x)↔(V).contains (f x):=by
  simp [preimage,Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
@[simp] theorem mem_ker:(f.ker).contains (x)↔f x=0:=by simp [ker]
lemma mem_range:(f.range).contains (y) ↔ ∃ x,f x=y:=by simp [range,Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
lemma mem_image_of_mem (f:(Hom X Y)) (hx:(U).contains (x)):(f.image U).contains (f x) :=
  mem_image.mpr ⟨x,hx,rfl⟩
@[simp] theorem apply_mem_range (f:(Hom X Y)) (x:X.El s):(f.range).contains (f x) :=
  mem_range.mpr ⟨x,rfl⟩
lemma image_leAt:LeAt s (f.image U) V↔LeAt s U (f.preimage V):=by
  simp [Sub.leAt_iff,Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
lemma image_le:f.image U≤V↔U≤f.preimage V:=by
  rw [← leAt_top,image_leAt,leAt_top]
lemma image_le_iff :
    f.image U≤V ↔ ∀ ⦃x:X.El ⊤⦄, (U).contains (x)→(V).contains (f x):=by
  simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom,Sub.le_iff]
lemma map_mem (h:f.image U≤V) (hx:(U).contains (x)):(V).contains (f x) :=
  h (f.mem_image_of_mem hx)
variable (f)
lemma gc:GaloisConnection f.image f.preimage:=fun _ _=>image_le
lemma image_mono (h:U≤U'):f.image U≤f.image U':=f.gc.monotone_l h
lemma preimage_mono (h:V≤V'):f.preimage V≤f.preimage V':=f.gc.monotone_u h
@[simp] theorem image_bot:f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top:f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_top:f.image ⊤ = f.range:=rfl
@[simp] theorem preimage_bot:f.preimage ⊥ = f.ker:=rfl
lemma image_sup (U U':X.Sub) :
    f.image (U⊔U')=f.image U⊔f.image U':=f.gc.l_sup
lemma preimage_inf (V V':Y.Sub) :
    f.preimage (V⊓V')=f.preimage V⊓f.preimage V':=f.gc.u_inf
lemma image_inf_preimage (U:X.Sub) (V:Y.Sub) :
    f.image (U⊓f.preimage V)=f.image U⊓V:=by
  apply Sub.ext;intro t
  simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
  constructor
  · rintro ⟨x,⟨h,k⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,k⟩
  · rintro ⟨⟨x,h,rfl⟩,k⟩
    exact ⟨x,⟨h,k⟩,rfl⟩
lemma preimage_sup_image (V:Y.Sub) (U:X.Sub) :
    f.preimage (V⊔f.image U)=f.preimage V⊔U:=by
  apply Sub.ext;intro x
  simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
  constructor
  · rintro ⟨y,h,z,k,e⟩
    refine ⟨x-z, ?_,z,k,sub_add_cancel ..⟩
    rwa [apply_sub, ← e,add_sub_cancel_right]
  · rintro ⟨x₁,h,x₂,k,rfl⟩
    exact ⟨_,h,x₂,k,by simp⟩
lemma image_preimage (V:Y.Sub):f.image (f.preimage V)=f.range⊓V:=by
  simpa using f.image_inf_preimage ⊤ V
lemma preimage_image (U:X.Sub):f.preimage (f.image U)=f.ker⊔U:=by
  simpa using f.preimage_sup_image ⊥ U
lemma ker_le_preimage (V:Y.Sub):f.ker≤f.preimage V :=
  f.preimage_mono bot_le
lemma image_le_range (U:X.Sub):f.image U≤f.range:=f.image_mono le_top
lemma image_comp (g:(Hom Y Z)) (f:(Hom X Y)) (U:X.Sub) :
    (g.comp f).image U=g.image (f.image U):=by
  apply Sub.ext;intro t
  simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
lemma preimage_comp (g:(Hom Y Z)) (f:(Hom X Y)) (W:Z.Sub) :
    (g.comp f).preimage W=f.preimage (g.preimage W):=by apply Sub.ext;intro t;simp
lemma dim_inf_ker_add_image (U:X.Sub) :
    (U⊓f.ker).dim+(f.image U).dim=U.dim:=by
  let R:=f.graph⊓U.prod ⊤
  have d:R.dom=U:=by apply Sub.ext;intro t;simp [R,Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
  have v:R.vert = ⊥ := by apply Sub.ext;intro t;simp [R,eq_comm]
  have k:R.ker=U⊓f.ker:=by apply Sub.ext;intro t;simp [R,and_comm]
  change _+R.range.dim=_
  rw [← k,R.dim_ker_add_range,← R.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add]
lemma dim_ker_add_range :
    f.ker.dim+f.range.dim=X.dim:=by
  simpa using f.dim_inf_ker_add_image ⊤
lemma dim_image_le (U:X.Sub):(f.image U).dim≤U.dim :=
  (le_add_of_nonneg_left (Sub.dim_nonneg _)).trans_eq (f.dim_inf_ker_add_image U)
lemma leak_image (U:X.Sub) (V:Y.Sub) :
    (f.image U).leak V=U.leak (f.preimage V):=by
  have h:=f.dim_inf_ker_add_image (U⊓f.preimage V)
  rw [inf_assoc,inf_eq_right.mpr (f.ker_le_preimage V),image_inf_preimage] at h
  unfold Sub.leak
  linarith [f.dim_inf_ker_add_image U]
lemma dim_graph:f.graph.dim=X.dim:=by
  have d:f.graph.dom = ⊤ := by apply Sub.ext;intro t;simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom]
  have v:f.graph.vert = ⊥ := by apply Sub.ext;intro t;simp [eq_comm]
  rw [← Sub.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add,Sub.dim_top]
lemma rank_le_left:f.rank≤X.dim:=f.dim_image_le _
lemma rank_le_right:f.rank≤Y.dim:=Sub.dim_le _
lemma rank_nonneg:0≤f.rank:=Sub.dim_nonneg _
end Hom
namespace Descends
variable {f:kx.Arr X.wire Y.wire} (h:Descends X Y f)
lemma push_eq_image (U:X.Sub):h.push U=h.hom.image U:=by
  apply Sub.ext;intro t;simp [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom,hom_apply]
lemma pull_eq_preimage (V:Y.Sub):h.pull V=h.hom.preimage V:=by
  apply Sub.ext;intro t;simp [hom_apply]
lemma zone_image (U:X.Sub) :
    (h.hom.image U).zone=U.zone.image f⊔Y.den:=by rw [← push_eq_image];rfl
lemma zone_preimage (V:Y.Sub) :
    (h.hom.preimage V).zone=X.num.whereIn f V.zone:=by rw [← pull_eq_preimage];rfl
end Descends
namespace Hom
variable {I:NSA.Obj} [Testable I] {X Y:I→C.Obj}
lemma lift_image (f:∀ i,Hom (X i) (Y i)) (U:∀ i,(X i).Sub)
    (y:∀ i,(Y i).El s) (h:∀ i,((f i).image (U i)).contains (y i))
    (hX:Legal X) (hY:Legal Y)
    (hf:Legal f) (hU:Legal U) (hy:Legal y) :
    ∃ x:∀ i,(X i).El s,Legal x ∧ ∀ i,(U i).contains (x i)∧f i (x i)=y i:=by
  have t:=Sub.lift_dom (hX:=by exact fun I=>hY I) (hY:=by exact fun I=>hX I) (hR:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Sub.legal_inv J) (Plot.app (hX J) ‹Plot x›)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) ‹Plot x›)) (Plot.app
    (hY J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_prod J) (Plot.app (hX J) ‹Plot x›)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hU J) ‹Plot x›)) (Plot.app (Sub.legal_top J) (Plot.app (hY J) ‹Plot x›)))) (Plot.app
    (Plot.app (Plot.app (legal_graph J) (Plot.app (hX J) ‹Plot x›)) (Plot.app (hY J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)))) (hx:=by exact fun I=>hy I) (fun i=>((U i).prod ⊤ ⊓ (f i).graph).inv) y
    (by simpa [Obj.Sub.mem_relImage,Obj.mem_hull,Hom.mem_image,Descends.mem_push,Obj.Sub.mem_sup,Zone.mem_sup,Obj.Sub.mem_range,Obj.Sub.mem_relPreimage,Hom.mem_range,Obj.Sub.mem_after,Zone.mem_image,Obj.Sub.mem_dom] using h)
  simpa using t
lemma lift_range (f:∀ i,Hom (X i) (Y i)) (y:∀ i,(Y i).El s)
    (h:∀ i,((f i).range).contains (y i))
    (hX:Legal X) (hY:Legal Y)
    (hf:Legal f) (hy:Legal y) :
    ∃ x:∀ i,(X i).El s,Legal x ∧ ∀ i,f i (x i)=y i:=by
  simpa using lift_image (hX:=by exact fun I=>hX I) (hY:=by exact fun I=>hY I) (hf:=by exact fun I=>hf I) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Sub.legal_top J) (Plot.app (hX J) ‹Plot x›))
    (hy:=by exact fun I=>hy I) f (fun _=>⊤) y h
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {A B D:kx.Wire}
variable {I:NSA.Obj.{0}}
namespace Pin
variable {W:I→kx.Wire}
def eval (x:C.Pin s (Knobs.pi W)) (i:I):C.Pin s (W i) :=
  C.act (Knobs.eval W i) x
lemma legal_eval:Legal (fun (I:NSA.Obj) [kx.Ar I] => @eval G kx C s I):=by unfold eval;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J_4) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.reindex (Plot.reindex a_2 r_2) r_3))) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) a_4)) (Plot.reindex a_3 r_3)
@[simp] theorem act_eval (x:C.Pin s (Knobs.pi W)) (i:I) :
    C.act (Knobs.eval W i) x=x.eval i:=rfl
variable (x y:C.Pin s (Knobs.pi W)) (i:I)
@[simp] theorem eval_zero:(0:C.Pin s (Knobs.pi W)).eval i=0:=act_zero _
@[simp] theorem eval_add:(x+y).eval i=x.eval i+y.eval i:=C.act_add ..
@[simp] theorem eval_neg:(-x).eval i = -x.eval i:=act_neg ..
@[simp] theorem eval_sub:(x-y).eval i=x.eval i - y.eval i:=act_sub ..
variable [s.q.Small I]
def pi (p:∀ i,C.Pin s (W i)):C.Pin s (Knobs.pi W):=C.tuple p
lemma legal_pi:Legal (@pi G kx C s):=by unfold pi;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (C.legal_tuple s J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_2 (ieval r_2 i))) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) a_3
@[simp] theorem eval_pi {p:∀ i,C.Pin s (W i)}
    (hW:Legal W) (hp:Legal p) :
    (pi p).eval i=p i:=C.tuple_eval hW hp i
lemma pi_ext {x y:C.Pin s (Knobs.pi W)}
    (h:∀ i,x.eval i=y.eval i) (hW:Legal W):x=y :=
  C.tuple_ext hW _ _ h
@[simp] theorem pi_eta (hW:Legal W):pi (fun i=>x.eval i)=x:=by
  refine pi_ext (hW:=by exact fun I=>hW I) ?_
  have:=s.small I
  exact of_eq_true
          (Eq.trans
            (forall_congr fun i =>
              Eq.trans
                (congrFun'
                  (congrArg Eq
                    (eval_pi i (id fun I=>hW I) (id fun I_1=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i=>kx.arity)) (hW J)) (legal_auto x J)) a)))
                  (eval x i))
                (eq_self (eval x i)))
            (implies_true (NSA.Obj.El I)))
@[simp] theorem pi_zero (hW:Legal W) :
    pi (fun i=>(0:C.Pin s (W i)))=0:=by
  refine pi_ext (hW:=by exact fun I=>hW I) ?_
  exact of_eq_true
          (Eq.trans
            (forall_congr fun i =>
              Eq.trans
                (congr
                  (congrArg Eq
                    (eval_pi i (id fun I=>hW I) (id fun I_1=>plot_fun fun J r x a=>Plot.app (C.legal_zero s J) (Plot.app (hW J) a))))
                  (eval_zero i))
                (eq_self 0))
            (implies_true (NSA.Obj.El I)))
end Pin
namespace Zone
open Classical
variable [G.Small I] {W:I→kx.Wire}
def pi (U:∀ i,C.Zone (W i)):C.Zone (Knobs.pi W) :=
  if Legal W∧Legal U then C.piZone U else ⊥
lemma legal_pi:Legal (@pi G kx C):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→Obj),Plot x → ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Scale.Small G (x i)),Plot x_1 → ∀ (x_2:(i:NSA.Obj.El ↑I)→NSA.Obj.El
    (x i)→kx.Wire),Plot x_2 → ∀ (x_3:(i:NSA.Obj.El ↑I)→(i_1:NSA.Obj.El (x i))→C.Zone (x_2 i i_1)),Plot x_3→Plot fun i=>pi (x_3 i) from fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun
    fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>h J_3 (fun j=>x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j=>x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex
    (Plot.reindex a_1 r_1) r_2) (fun j=>x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun T I hI _m _hm W hW U hU=>(?_:Plot fun i=>pi (U i))
  simp only [pi,if_pos (And.intro (hW.legal _) (hU.legal _))]
  exact Plot.app (Plot.app (Plot.app (Plot.app (C.legal_piZone T) hI) (plot_proof fun i=>_m i)) hW) hU
variable {U V:∀ i,C.Zone (W i)}
@[simp] theorem mem_pi [s.q.Small I] {x:C.Pin s (Knobs.pi W)}
    (hW:Legal W) (hU:Legal U) :
    (pi U).contains (x) ↔ ∀ i,(U i).contains (x.eval i):=by
  rw [pi,if_pos ⟨hW,hU⟩]
  exact C.repr_pi hW hU x
lemma image_eval_pi_le (U:∀ i,C.Zone (W i)) (i:I) :
    (pi U).image (Knobs.eval W i)≤U i:=by
  rw [image_le_iff]
  intro x hx
  by_cases h:Legal W∧Legal U
  · exact (mem_pi h.1 h.2).mp hx i
  rw [pi,if_neg h,mem_bot] at hx
  simp [hx]
lemma eval_mem {x:C.Pin s (Knobs.pi W)} (h:(pi U).contains (x)) (i:I) :
    (U i).contains (x.eval i) :=
  image_eval_pi_le U i (act_mem_image _ h)
lemma pi_mono (h:∀ i,U i≤V i)
    (hW:Legal W) (hV:Legal V) :
    pi U≤pi V:=by
  rw [le_iff]
  intro x hx
  rw [mem_pi (hW:=by exact fun I=>hW I) (hU:=by exact fun I=>hV I)]
  exact fun i=>h i (eval_mem hx i)
@[simp] theorem pi_bot :
    pi (fun i=>(⊥ : C.Zone (W i))) = ⊥ := by
  by_cases hW:Legal W
  · apply Zone.ext;intro x
    rw [mem_bot,mem_pi (hW:=by exact fun I=>hW I) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_bot J) (Plot.app (hW J) a))]
    simp only [mem_bot]
    exact ⟨fun h=>Pin.pi_ext (hW:=by exact fun I=>hW I) (fun i=>by simp [h]),fun h=>by simp [h]⟩
  simp [pi,hW]
end Zone
variable [G.Small I]
namespace Obj
open Classical
def piNum (X:I→C.Obj):C.Zone (Knobs.pi fun i=>(X i).wire) :=
  if Legal X then Zone.pi (fun i=>(X i).num)
  else Zone.pi (fun i=>(X i).den)
lemma legal_piNum:Legal (@piNum G kx C):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→Obj),Plot x → ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Scale.Small G (x i)),Plot x_1 → ∀ (x_2:(i:NSA.Obj.El ↑I)→NSA.Obj.El (x i)→HX.Obj C),Plot x_2→Plot fun i=>piNum (x_2 i) from
    fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>h J_2 (fun j=>x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j=>x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun T I hI _m _hm X hX=>(?_:Plot fun i=>piNum (X i))
  simp only [piNum,if_pos (hX.legal _)]
  exact Plot.app
          (Plot.app (Plot.app (Plot.app (Zone.legal_pi T) hI) (plot_proof fun i=>_m i))
            (plot_fun fun J r x a =>
              Plot.app (legal_wire J)
                (Plot.app (Plot.reindex hX r) a)))
          (plot_fun fun J r x a =>
            Plot.app (legal_num J)
              (Plot.app (Plot.reindex hX r) a))
abbrev pi (X:I→C.Obj):C.Obj where
  wire:=Knobs.pi fun i=>(X i).wire
  den:=Zone.pi fun i=>(X i).den
  num:=piNum X
  le:=by
    by_cases hX:Legal X
    · rw [piNum,if_pos hX]
      exact Zone.pi_mono (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a)) (hV:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_num J) (Plot.app (hX J) a)) (fun i=>(X i).le)
    rw [piNum,if_neg hX]
lemma legal_pi:Legal (@pi G kx C):=by unfold pi;exact fun (I:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (Arr ↑J ↑I)) (x:NSA.Obj.El ↑J→Obj) (a:Plot x)=>plot_fun fun (J_1:Probe) (r:NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1:∀ (j:NSA.Obj.El ↑J_1),Scale.Small G (x (ieval r j))) (a_1:Plot x_1)=>plot_fun fun (J_2:Probe) (r_1:NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2:(j:NSA.Obj.El ↑J_2)→NSA.Obj.El (x (ieval r (ieval r_1 j)))→HX.Obj C) (a_2:Plot x_2)=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun (i:NSA.Obj.El ↑J_2)=>kx.arity)) (plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a:Plot x_3)=>Plot.app (legal_wire J_3) (Plot.app (Plot.reindex a_2 r_2) a)))) (Plot.app (Plot.app (Plot.app (legal_piNum J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun (i:NSA.Obj.El ↑J_2)=>x_1 (ieval r_1 i))) a_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun (i:NSA.Obj.El ↑J_2)=>x_1 (ieval r_1 i))) (plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a:Plot x_3)=>Plot.app (legal_wire J_3) (Plot.app (Plot.reindex a_2 r_2) a))) (plot_fun fun (J_3:Probe) (r_2:NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3:(j:NSA.Obj.El ↑J_3)→NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a:Plot x_3)=>Plot.app (legal_den J_3) (Plot.app (Plot.reindex a_2 r_2) a)))) (plot_proof fun (i:NSA.Obj.El ↑J_2) =>
  (fun {G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj} [Scale.Small G I] (X:NSA.Obj.El I→HX.Obj C)=>if hX:Legal X then Eq.mpr (id (congrArg (fun (_a:C.Zone (Knobs.pi fun (i:NSA.Obj.El I)=>(X i).wire))=>(Zone.pi fun
  (i:NSA.Obj.El I)=>(X i).den)≤_a) (piNum.eq_1 X))) (Eq.mpr (id (congrArg (fun (_a:C.Zone (Knobs.pi fun (i:NSA.Obj.El I)=>(X i).wire))=>(Zone.pi fun (i:NSA.Obj.El I)=>(X i).den)≤_a) (if_pos hX))) (Zone.pi_mono (fun
  (i:NSA.Obj.El I)=>(X i).le) (fun (I_1:Probe)=>plot_fun fun (J:Probe) (r:NSA.Obj.El (Arr ↑J ↑I_1)) (x:NSA.Obj.El ↑J→NSA.Obj.El I) (a:Plot x)=>Plot.app (legal_wire J) (Plot.app (hX J) a)) fun (I_1:Probe)=>plot_fun
  fun (J:Probe) (r:NSA.Obj.El (Arr ↑J ↑I_1)) (x:NSA.Obj.El ↑J→NSA.Obj.El I) (a:Plot x)=>Plot.app (legal_num J) (Plot.app (hX J) a))) else Eq.mpr (id (congrArg (fun (_a:C.Zone (Knobs.pi fun (i:NSA.Obj.El I)=>(X i).wire)) =>
  (Zone.pi fun (i:NSA.Obj.El I)=>(X i).den)≤_a) (piNum.eq_1 X))) (Eq.mpr (id (congrArg (fun (_a:C.Zone (Knobs.pi fun (i:NSA.Obj.El I)=>(X i).wire))=>(Zone.pi fun (i:NSA.Obj.El I)=>(X i).den)≤_a) (if_neg hX))) (le_refl
  (Zone.pi fun (i:NSA.Obj.El I)=>(X i).den)))) (x_2 i))
end Obj
variable {X:I→C.Obj}
namespace Obj
lemma pi_wire :
    (Obj.pi X).wire=Knobs.pi fun i=>(X i).wire:=rfl
lemma pi_den :
    (Obj.pi X).den=Zone.pi fun i=>(X i).den:=rfl
lemma pi_num (hX:Legal X) :
    (Obj.pi X).num=Zone.pi fun i=>(X i).num :=
  if_pos hX
lemma pi_num_not (hX:¬ Legal X) :
    (Obj.pi X).num=(Obj.pi X).den :=
  if_neg hX
end Obj
lemma Descends.eval (X:I→C.Obj) (i:I) :
    Descends (Obj.pi X) (X i) (Knobs.eval (fun i=>(X i).wire) i):=by
  constructor
  · by_cases hX:Legal X
    · rw [Obj.pi_num (hX:=by exact fun I=>hX I)]
      exact Zone.image_eval_pi_le ..
    rw [Obj.pi_num_not hX,Obj.pi_den]
    exact (Zone.image_eval_pi_le ..).trans (X i).le
  · rw [Obj.pi_den]
    exact Zone.image_eval_pi_le ..
def Hom.eval (X:I→C.Obj) (i:I):Hom (Obj.pi X) (X i) :=
  (Descends.eval X i).hom
lemma Hom.legal_eval:Legal (@Hom.eval G kx C):=by unfold Hom.eval;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_3) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a))) (Plot.app (Plot.reindex a_2 r_2) a_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>kx.arity)) (plot_fun fun J_4 r_3 x_4 a=>Plot.app (Obj.legal_wire J_4) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a))) a_3)) (plot_proof fun i=>Descends.eval (x_2 (ieval r_2 i)) (x_3 i))
namespace Obj.El
def eval (x:(Obj.pi X).El s) (i:I):(X i).El s :=
  Hom.eval X i x
lemma legal_eval:Legal (@eval G kx C s):=by unfold eval;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J_4) (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) a))) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)) a_4)) (Plot.reindex a_3 r_3)
section
variable (x y:(Obj.pi X).El s) (i:I)
@[simp] theorem eval_zero:(0:(Obj.pi X).El s).eval i=0:=Hom.apply_zero _
@[simp] theorem eval_add:(x+y).eval i=x.eval i+y.eval i:=Hom.apply_add ..
@[simp] theorem eval_neg:(-x).eval i = -x.eval i:=Hom.apply_neg ..
@[simp] theorem eval_sub:(x-y).eval i=x.eval i - y.eval i:=Hom.apply_sub ..
@[simp] theorem eval_view (p:C.Pin s (Obj.pi X).wire) (hp:((Obj.pi X).num).contains (p)) :
    ((Obj.pi X).view p hp).eval i=(X i).view (p.eval i) ((Descends.eval X i).num hp):=by
  simp only [eval,Hom.eval]
  simp
end
lemma pi_ext [s.q.Small I] {x y:(Obj.pi X).El s}
    (h:∀ i,x.eval i=y.eval i):x=y:=by
  induction x using El.ind with | view p hp =>
  induction y using El.ind with | view r hr =>
  rw [view_eq]
  by_cases hX:Legal X
  · rw [pi_den,Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a)) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_den J) (Plot.app (hX J) a))]
    intro i
    rw [Pin.eval_sub]
    have hh:=h i
    rw [eval_view,eval_view] at hh
    exact (Obj.view_eq (X:=X i) (p:=p.eval i) (q:=r.eval i)).mp hh
  · rw [← pi_num_not hX]
    exact Zone.sub_mem _ hp hr
open Classical in
def pi [s.q.Small I] (x:∀ i,(X i).El s):(Obj.pi X).El s :=
  if h:∃ y:(Obj.pi X).El s, ∀ i,y.eval i=x i then h.choose else 0
variable [s.q.Small I]
lemma pi_eq {x:∀ i,(X i).El s} {y:(Obj.pi X).El s}
    (h:∀ i,y.eval i=x i):pi x=y:=by
  have e:∃ y:(Obj.pi X).El s, ∀ i,y.eval i=x i:=⟨y,h⟩
  rw [pi,dif_pos e]
  exact pi_ext fun i=>(e.choose_spec i).trans (h i).symm
@[simp] theorem pi_eta (x:(Obj.pi X).El s):pi (fun i=>x.eval i)=x :=
  pi_eq fun _=>rfl
@[simp] theorem pi_zero:pi (fun i=>(0:(X i).El s))=0:=pi_eq fun i=>eval_zero i
lemma pi_mem_num {p:∀ i,C.Pin s (X i).wire}
    (k:∀ i,((X i).num).contains (p i))
    (hX:Legal X) (hp:Legal p) :
    ((Obj.pi X).num).contains (Pin.pi p):=by
  rw [pi_num (hX:=by exact fun I=>hX I),Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a)) (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_num J) (Plot.app
    (hX J) a))]
  exact Eq.mpr
          (id
            (forall_congr fun i =>
              congrArg (Zone.contains (X i).num)
                (Pin.eval_pi i
                  (id fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a))
                  (id fun I=>hp I))))
          k
lemma pi_view (p:∀ i,C.Pin s (X i).wire) (k:∀ i,((X i).num).contains (p i))
    (hX:Legal X) (hp:Legal p) :
    pi (fun i=>(X i).view (p i) (k i))=(Obj.pi X).view (Pin.pi p) (pi_mem_num k hX hp):=by
  apply pi_eq
  exact of_eq_true
          (Eq.trans
            (forall_congr fun i =>
              Eq.trans
                (congrFun'
                  (congrArg Eq
                    (Eq.trans (eval_view i (Pin.pi p) (pi_mem_num k hX hp)) (view.congr_simp (X i) (Pin.eval (Pin.pi p) i) (p i) (Pin.eval_pi i (id fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a)) (id fun I=>hp I)) (Descends.num (Descends.eval X i) (pi_mem_num k hX hp)))))
                  (view (X i) (p i) (k i)))
                (eq_self
                  (view (X i) (p i)
                    (Pin.eval_pi i (id fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a)) (id fun I=>hp I) ▸ Descends.num (Descends.eval X i) (pi_mem_num k hX hp)))))
            (implies_true (NSA.Obj.El I)))
@[simp] theorem eval_pi {x:∀ i,(X i).El s} {i:I}
    (hX:Legal X) (hx:Legal x) :
    (pi x).eval i=x i:=by
  letI:Testable I:=Scale.Small.testable G I
  obtain ⟨p,hp,k,rfl⟩:=lift_view hx
  rw [pi_view (hX:=by exact fun I=>hX I) (hp:=by exact fun I=>hp I) p k]
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans (eval_view i (Pin.pi p) (pi_mem_num k (fun I=>hX I) fun I=>hp I))
                  (view.congr_simp (X i) (Pin.eval (Pin.pi p) i) (p i)
                    (Pin.eval_pi i (id fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a)) (id fun I=>hp I))
                    (Descends.num (Descends.eval X i) (pi_mem_num k (fun I=>hX I) fun I=>hp I)))))
              (view (X i) (p i) (k i)))
            (eq_self
              (view (X i) (p i)
                (Pin.eval_pi i
                    (id fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hX J) a))
                    (id fun I=>hp I) ▸
                  Descends.num (Descends.eval X i) (pi_mem_num k (fun I=>hX I) fun I=>hp I)))))
end Obj.El
namespace Obj
lemma lift_view₂ {T:Probe} {J:T→NSA.Obj.{0}} {Y:∀ t,J t→C.Obj}
    [∀ i,Testable (J i)] {x:∀ t i,(Y t i).El s}
    (hx:Legal x) (hJ:Legal J) :
    ∃ p:∀ t i,C.Pin s (Y t i).wire,Legal p ∧
    ∃ k:∀ t i,((Y t i).num).contains (p t i),
      x=fun t i=>(Y t i).view (p t i) (k t i):=by
  have sel:∃ p:∀ t i,C.Pin s (Y t i).wire,Legal p ∧
      ∀ t i, ∃ k,x t i=(Y t i).view (p t i) k:=by
    apply select2 hJ (fun t i p=>∃ k,x t i=(Y t i).view p k)
    intro K _ t ht i hi
    obtain ⟨p,hp,k,H⟩:=lift_view (x:=fun j=>x (t j) (i j)) (by exact fun I=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (hx J_1) (Plot.app (ht J_1) a)) (Plot.app (hi J_1) a))
    exact ⟨p,hp,fun j=>⟨k j,congrFun H j⟩⟩
  obtain ⟨p,hp,k⟩:=sel
  exact ⟨p,hp,fun t i=>(k t i).choose,funext fun t=>funext fun i=>(k t i).choose_spec⟩
lemma El.legal_pi:Legal (@El.pi G kx C s):=by
  suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I→Obj),Plot x → ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Scale.Small G (x i)),Plot x_1 → ∀ (x_2:(i:NSA.Obj.El ↑I)→NSA.Obj.El
    (x i)→HX.Obj C),Plot x_2 → ∀ (x_3:∀ (i:NSA.Obj.El ↑I),Scale.Small s.q (x i)),Plot x_3 → ∀ (x_4:(i:NSA.Obj.El ↑I)→(i_1:NSA.Obj.El (x i))→El (x_2 i i_1) s),Plot x_4→Plot fun i=>pi (x_4 i) from fun I=>plot_fun
    fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>h J_4 (fun j=>x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex
    (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) (fun j=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j=>x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex
    (Plot.reindex a_2 r_2) r_3) (fun j=>x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun T J hJ m hm Y hY n hn x hx=>(?_:Plot fun i=>pi (x i))
  letI:∀ i,Testable (J i):=fun i => @Scale.Small.testable G (J i) (m i)
  obtain ⟨p,hp,k,rfl⟩:=lift_view₂ hx.asLegal hJ.asLegal
  have hpp:=plot_iff_legal.mpr hp
  simp only [El.pi_view (hX:=hY.legal _) (hp:=hpp.legal _)]
  exact Plot.app
          (Plot.app
            (Plot.app (legal_view T)
              (Plot.app (Plot.app (Plot.app (Obj.legal_pi T) hJ) (plot_proof fun i=>m i))
                (plot_fun fun J_1 r x a =>
                  Plot.app
                    (Plot.reindex hY r) a)))
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Pin.legal_pi T) hJ)
                  (plot_fun fun J_1 r x a =>
                    Plot.app (legal_wire J_1) (Plot.app (Plot.reindex hY r) a)))
                (plot_proof fun i=>n i))
              (Plot.app (Plot.asLegal hpp T) (plot_id T))))
          (plot_proof fun i=>pi_mem_num (k i) (Plot.legal hY i) (Plot.legal hpp i))
namespace El
variable [s.q.Small I]
lemma exists_pi {p:(Obj.pi X).El s→Prop} (hX:Legal X) :
    (∃ x,p x) ↔ ∃ a,Legal a∧p (pi a) :=
  ⟨fun ⟨x,h⟩=>⟨x.eval,by exact fun I_1=>Plot.app (Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hX I_1)) (legal_auto x I_1),by simpa⟩,
    fun ⟨_,_,h⟩=>⟨_,h⟩⟩
lemma forall_pi {p:(Obj.pi X).El s→Prop} (hX:Legal X) :
    (∀ x,p x) ↔ ∀ a,Legal a→p (pi a) :=
  ⟨fun h _ _=>h _,fun h x=>by simpa using h x.eval (by exact fun I_1=>Plot.app (Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hX I_1)) (legal_auto x I_1))⟩
end El
end Obj
end OAI.NumberTheory.RankCircuits.HX
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G}
variable {I:NSA.Obj.{0}} [G.Small I] {X:I→C.Obj}
@[simp] theorem Hom.eval_apply
    (x:(Obj.pi X).El s) (i:I) :
    Hom.eval X i x=x.eval i:=rfl
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj} {A B:I→C.Obj}
namespace Obj.Sub
def pi (U:∀ i,(A i).Sub):(Obj.pi A).Sub :=
  (Obj.pi A).hull (Zone.pi fun i=>(U i).zone)
lemma legal_pi:Legal (@pi G kx C):=by unfold pi;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (legal_hull J_3) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a=>Plot.app (legal_wire J_4) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a))) (plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (legal_zone J_4) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a)) (Plot.app (Plot.reindex a_3 r_3) a)))
variable {U V:∀ i,(A i).Sub}
lemma zone_pi (hA:Legal A) (hU:Legal U) :
    (pi U).zone=Zone.pi fun i=>(U i).zone:=by
  simp only [pi,hull]
  rw [piNum,if_pos hA,inf_eq_left.mpr,sup_eq_left.mpr]
  · exact Zone.pi_mono (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hV:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_zone J) (Plot.app (hA J) a)) (Plot.app
      (hU J) a)) (fun i=>(U i).lo)
  · exact Zone.pi_mono (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a)) (hV:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_num J) (Plot.app (hA J) a)) (fun i=>(U i).hi)
lemma eval_mem {x:(Obj.pi A).El s} (h:(pi U).contains (x)) (i:I):(U i).contains (x.eval i):=by
  rw [pi,Obj.mem_hull] at h
  obtain ⟨p,k,hp,rfl⟩:=h
  rw [El.eval_view]
  exact (view_mem (X:=A i) (U:=U i) (p:=p.eval i)).mpr (Zone.eval_mem k i)
@[simp] theorem mem_pi [s.q.Small I] {x:(Obj.pi A).El s}
    (hA:Legal A) (hU:Legal U) :
    (pi U).contains (x) ↔ ∀ i,(U i).contains (x.eval i):=by
  induction x using El.ind with | view p hp =>
  simp only [El.eval_view,view_mem]
  rw [zone_pi (hA:=by exact fun I=>hA I) (hU:=by exact fun I=>hU I),Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (legal_wire J) (Plot.app (hA J) a))
    (hU:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_zone J) (Plot.app (hA J) a)) (Plot.app (hU J) a))]
  exact forall_congr' fun i=>(view_mem (X:=A i) (U:=U i) (p:=p.eval i)).symm
lemma pi_mono (h:∀ i,U i≤V i)
    (hA:Legal A) (hV:Legal V) :
    pi U≤pi V:=by
  rw [le_iff];intro x hx
  rw [mem_pi (hA:=by exact fun I=>hA I) (hU:=by exact fun I=>hV I)]
  exact fun i=>h i (eval_mem hx i)
@[simp] theorem pi_bot :
    pi (fun i=>(⊥ : (A i).Sub)) = ⊥ := by
  rw [eq_bot_iff,le_iff]
  intro x hx
  rw [mem_bot]
  apply El.pi_ext;intro i
  simpa using eval_mem hx i
@[simp] theorem pi_top (hA:Legal A) :
    pi (fun i=>(⊤ : (A i).Sub)) = ⊤ := by
  apply Obj.Sub.ext;intro p4_2;exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_pi (id fun I=>hA I) (id fun I_1=>plot_fun fun J r x a=>(Plot.app (legal_top J) (Plot.app (hA J) a :) :)))) (Eq.trans (forall_congr fun i =>
    eq_true mem_top) (implies_true (NSA.Obj.El I))))) (eq_true mem_top)) (iff_self True))
lemma pi_inf
    (hA:Legal A) (hU:Legal U) (hV:Legal V) :
    pi (fun i=>U i⊓V i)=pi U⊓pi V:=by
  apply Obj.Sub.ext;intro p4_2;(exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_pi (id fun I=>hA I) (id fun I_1=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app (legal_inf J) (Plot.app (hA J) a :) :) (Plot.app
    (hU J) a :) :) (Plot.app (hV J) a :) :)))) (Eq.trans (forall_congr fun i=>propext mem_inf) (propext forall_and)))) (Eq.trans (propext mem_inf) (congr (congrArg And (propext (mem_pi (id fun I=>hA I) (id fun I=>hU I)))) (propext
    (mem_pi (id fun I=>hA I) (id fun I=>hV I)))))) (iff_self ((∀ (x:NSA.Obj.El I),contains (U x) (El.eval p4_2 x)) ∧ ∀ (x:NSA.Obj.El I),contains (V x) (El.eval p4_2 x)))))
end Obj.Sub
lemma Descends.diag (I:NSA.Obj.{0}) [G.Small I] (X:C.Obj) :
    Descends X (Obj.pi fun _:I=>X) (Knobs.diag I X.wire):=by
  apply Descends.mk'
  · rw [Obj.pi_num (hX:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X J)]
    intro p hp
    rw [Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X.wire J) (hU:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X.num J)]
    intro i
    rwa [Pin.eval, ← act_comp,Knobs.Coherent.eval_diag,act_id]
  · rw [Obj.pi_den]
    intro p hp
    rw [Zone.mem_pi (hW:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X.wire J) (hU:=by exact fun I_1=>plot_fun fun J r x a=>legal_auto X.den J)]
    intro i
    rwa [Pin.eval, ← act_comp,Knobs.Coherent.eval_diag,act_id]
namespace Hom
def diag (I:NSA.Obj.{0}) [G.Small I] (X:C.Obj):(Hom X (Obj.pi fun _:I=>X)) :=
  (Descends.diag I X).hom
lemma legal_diag:Legal (@diag G kx C):=by unfold diag;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_2) a_2) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun i=>x_1 (ieval r_1 i))) (plot_fun fun J_3 r_2 x_3 a=>Plot.reindex a_2 r_2))) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_diag J_2) (Plot.reindex (Plot.reindex a r) r_1)) (plot_proof fun i=>kx.arity)) (Plot.app (Obj.legal_wire J_2) a_2))) (plot_proof fun i=>Descends.diag (x (ieval r (ieval r_1 i))) (x_2 i))
@[simp] theorem eval_diag (x:X.El s) (i:I):(diag I X x).eval i=x:=by
  induction x using Obj.El.ind with | view p hp =>
  simp [diag]
  simp [Pin.eval, ← act_comp,Knobs.Coherent.eval_diag]
end Hom
def Obj.Sub.meet (U:I→X.Sub):X.Sub :=
  (Hom.diag I X).preimage (pi U)
namespace Obj.Sub
lemma legal_meet:Legal (@meet G kx C):=by unfold meet;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.reindex a_2 r_2)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a=>Plot.reindex (Plot.reindex a_2 r_2) r_3))) (Plot.app (Plot.app (Plot.app (Hom.legal_diag J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_1 (ieval r_1 (ieval r_2 i)))) (Plot.reindex a_2 r_2))) (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_pi J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (plot_proof fun i=>x_1 (ieval r_1
  (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a=>Plot.reindex (Plot.reindex a_2 r_2) r_3)) a_3)
variable {U V:I→X.Sub}
@[simp] theorem mem_meet [s.q.Small I] {x:X.El s}
    (hU:Legal U) :
    (((Obj.Sub.meet U))).contains (x) ↔ ∀ i,(U i).contains (x):=by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Iff
                (Eq.trans (propext Hom.mem_preimage)
                  (Eq.trans
                    (propext (mem_pi (id fun I_1=>plot_fun fun J r x a=>legal_auto X J) (id fun I_1=>plot_fun fun J r x a=>(Plot.app (hU J) a :))))
                    (forall_congr fun i=>congrArg (contains (U i)) (Hom.eval_diag x i)))))
              (∀ (i:NSA.Obj.El I),contains (U i) x))
            (iff_self (∀ (i:NSA.Obj.El I),contains (U i) x)))
lemma meet_le (U:I→X.Sub) (i:I):((Obj.Sub.meet U))≤U i:=by
  intro s x hx
  rw [meet,Hom.mem_preimage] at hx
  simpa using eval_mem hx i
lemma le_meet {W:X.Sub} (h:∀ i,W≤U i)
    (hU:Legal U) :
    W≤(Obj.Sub.meet U):=by
  rw [le_iff];intro x hx;rw [mem_meet (hU:=by exact fun I=>hU I)];exact fun i=>h i hx
lemma le_meet_iff {W:X.Sub} (hU:Legal U) :
    (W≤(Obj.Sub.meet U)) ↔ ∀ i,W≤U i :=
  ⟨fun h i=>h.trans (meet_le U i),fun h=>le_meet (hU:=by exact fun I=>hU I) h⟩
lemma meet_mono (h:∀ i,U i≤V i) (hV:Legal V) :
    ((Obj.Sub.meet U))≤(Obj.Sub.meet V) :=
  le_meet (hU:=by exact fun I=>hV I) fun i=>(meet_le U i).trans (h i)
lemma leAt_meet_iff [s.q.Small I] {W:X.Sub}
    (hU:Legal U) :
    (LeAt s W (Obj.Sub.meet U)) ↔ ∀ i,LeAt s W (U i):=by
  simp only [leAt_iff,mem_meet hU];exact ⟨fun h i _ hx=>h hx i,fun h _ hx i=>h i hx⟩
@[simp] theorem meet_top:(Obj.Sub.meet fun _:I=>(⊤ : X.Sub)) = ⊤ := by
  apply Obj.Sub.ext;intro p4_2;exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_meet (id fun I_1=>plot_fun fun J r x a=>legal_auto ⊤ J))) (Eq.trans (implies_congr (Eq.refl (NSA.Obj.El I)) (eq_true mem_top)) (implies_true
    (NSA.Obj.El I))))) (eq_true mem_top)) (iff_self True))
lemma meet_inf (hU:Legal U) (hV:Legal V) :
    (Obj.Sub.meet fun i=>(U i⊓V i))=((Obj.Sub.meet U))⊓((Obj.Sub.meet V)):=by
  apply Obj.Sub.ext;intro p4_2;(exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_meet (id fun I_1=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app (legal_inf J) (legal_auto X J) :) (Plot.app (hU J) a :) :)
    (Plot.app (hV J) a :) :)))) (Eq.trans (forall_congr fun i=>propext mem_inf) (propext forall_and)))) (Eq.trans (propext mem_inf) (congr (congrArg And (propext (mem_meet (id fun I=>hU I)))) (propext (mem_meet (id fun I=>hV I))))))
    (iff_self ((∀ (x:NSA.Obj.El I),contains (U x) p4_2) ∧ ∀ (x:NSA.Obj.El I),contains (V x) p4_2))))
lemma pi_eq_meet {U:∀ i,(A i).Sub}
    (hA:Legal A) (hU:Legal U) :
    pi U=Obj.Sub.meet fun i=>(Hom.eval A i).preimage (U i):=by
  apply Obj.Sub.ext;intro p4_2;(exact of_eq_true (Eq.trans (congr (congrArg Iff (propext (mem_pi (id fun I=>hA I) (id fun I=>hU I)))) (Eq.trans (propext (mem_meet (id fun I_1=>plot_fun fun J r x a=>(Plot.app (Plot.app (Plot.app
    (Plot.app (Hom.legal_preimage J) (legal_auto (Obj.pi fun i=>A i) J) :) (Plot.app (hA J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small G I›) :)
    (hA J) :) a :) :) (Plot.app (hU J) a :) :)))) (forall_congr fun i=>propext Hom.mem_preimage))) (iff_self (∀ (i:NSA.Obj.El I),contains (U i) (El.eval p4_2 i)))))
end Obj.Sub
lemma Hom.preimage_meet (f:(Hom X Y)) {U:I→Y.Sub}
    (hU:Legal U) :
    f.preimage ((Obj.Sub.meet U))=Obj.Sub.meet fun i=>f.preimage (U i):=by
  apply Obj.Sub.ext
  intro x
  have h:Legal (fun i=>f.preimage (U i)) :=
    legal_fun fun J t ht =>
      (((Hom.legal_preimage.map (legal_auto X J)).app (legal_auto Y J)).app
        (legal_auto f J)).app (hU.map ht)
  rw [Hom.mem_preimage,Obj.Sub.mem_meet hU,Obj.Sub.mem_meet h]
  exact forall_congr' fun i=>Hom.mem_preimage.symm
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
open WeierstrassCurve
variable {G:Type} [AddCommGroup G]
abbrev Pull (n:ℕ) (Q:G):={P:G // n•P=Q}
def Fibrous (G:Type) [AddCommGroup G]:Prop :=
  ∀ n:ℕ,n≠0 → ∀ Q:G,Nat.card (Pull n Q)=n^2
class Geometry:Prop where
  fibrous {F:Type} [Field F] [CharZero F] [IsAlgClosed F]
    (E:WeierstrassCurve F) [E.IsElliptic]:Fibrous (Pt E)
namespace Pull
variable {H:Type} [AddCommGroup H] {n:ℕ} {Q:G}
def map (f:G →+ H) (P:Pull n Q):Pull n (f Q) :=
  ⟨f P,by rw [← map_nsmul,P.prop]⟩
lemma map_injective {f:G →+ H} (hf:Function.Injective f) :
    Function.Injective (map (n:=n) (Q:=Q) f) :=
  fun _ _ he=>Subtype.ext (hf (congrArg Subtype.val he))
end Pull
namespace Fibrous
variable {n:ℕ}
lemma finite (h:Fibrous G) (hn:n≠0) (Q:G):Finite (Pull n Q) :=
  Nat.finite_of_card_ne_zero (by rw [h n hn];exact pow_ne_zero _ hn)
lemma divide (h:Fibrous G) (hn:n≠0) (Q:G):∃ P,n•P=Q:=by
  have hp:0<Nat.card (Pull n Q):=by rw [h n hn];exact pow_pos (Nat.pos_of_ne_zero hn) _
  obtain ⟨P⟩:=(Nat.card_pos_iff.mp hp).1
  exact ⟨P,P.prop⟩
lemma infinite (h:Fibrous G):Infinite G:=by
  refine ⟨fun _ => ?_⟩
  have hle:=Nat.card_le_card_of_injective (α:=Pull (Nat.card G+1) (0:G))
    Subtype.val Subtype.val_injective
  rw [h _ (Nat.succ_ne_zero _)] at hle
  nlinarith
lemma fill {T:Type} (h:Fibrous G) (hn:n≠0) (f:T→G)
    (hc:Nat.card T=n^2) (hf:Function.Injective f)
    {Q:G} (hQ:∀ t,n•f t=Q)
    {P:G} (hP:n•P=Q):∃ t,f t=P:=by
  let g:T→Pull n Q:=fun t=>⟨f t,hQ t⟩
  have:=Nat.finite_of_card_ne_zero (α:=T) (by rw [hc];exact pow_ne_zero _ hn)
  have:=h.finite hn Q
  obtain ⟨e⟩:=Finite.card_eq.mp (hc.trans (h n hn Q).symm)
  have hg:Function.Injective g:=fun _ _ h=>hf (congrArg Subtype.val h)
  obtain ⟨t,ht⟩:=(Finite.injective_iff_surjective_of_equiv e).mp hg ⟨P,hP⟩
  exact ⟨t,congrArg Subtype.val ht⟩
lemma reflect {H:Type} [AddCommGroup H] (h:Fibrous G) (h':Fibrous H)
    (hn:n≠0) (f:G →+ H) (hf:Function.Injective f)
    {Q:G} {P:H} (hP:n•P=f Q) :
    ∃ P',n•P'=Q∧f P'=P:=by
  obtain ⟨P',hP'⟩:=h'.fill hn (fun R:Pull n Q=>f R) (h n hn Q)
    (hf.comp Subtype.val_injective) (fun R=>(Pull.map f R).prop) hP
  exact ⟨P',P'.prop,hP'⟩
end Fibrous
end OAI.NumberTheory.RankCircuits.XL.Reef
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Filter Metric Set
open scoped Topology
variable {X E ι:Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x:X} {s:Set X} {g:ι→X→E} {f:X→E}
lemma analyticOnNhd_of_limit [FiniteDimensional ℂ X] [CompleteSpace E]
    {l:Filter ι} [l.NeBot] (hf:TendstoLocallyUniformlyOn g f l s)
    (hg:∀ᶠ i in l,DifferentiableOn ℂ (g i) s) (hs:IsOpen s) :
    AnalyticOnNhd ℂ f s:=by
  have hc:=hf.continuousOn (hg.mono fun _ h↦h.continuousOn).frequently
  intro x hx
  refine analyticAt_of_lines ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  refine ⟨hc.continuousAt (hs.mem_nhds hy),fun v ↦ ?_⟩
  let φ (z:ℂ):=y+z•v
  have hd:Differentiable ℂ φ:=by unfold φ;fun_prop
  have ho:=hs.preimage hd.continuous
  have ht:MapsTo φ (φ ⁻¹' s) s:=fun _ h↦h
  have hlim:=(hf.comp φ ht hd.continuous.continuousOn).differentiableOn
    (hg.mono fun _ h↦h.comp hd.differentiableOn ht) ho
  exact hlim.differentiableAt (ho.mem_nhds (show φ 0∈s by simpa [φ] using hy))
lemma tendsto_joint_of_bdd {l:Filter ι} {C:ℝ} {a:E}
    (hb:∀ᶠ p in l ×ˢ 𝓝 x,DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C)
    (ha:Tendsto (fun i↦g i x) l (𝓝 a)) :
    Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 a):=by
  obtain ⟨t,ht,u,hu,h⟩:=mem_prod_iff.mp hb
  obtain ⟨r,hr,hr'⟩:=Metric.mem_nhds_iff.mp hu
  have he:=(tendsto_iff_dist_tendsto_zero.mp
    (show Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd)).const_mul ((C+C)/r)
  rw [mul_zero] at he
  refine (ha.comp tendsto_fst).congr_dist (squeeze_zero' (.of_forall fun _↦dist_nonneg) ?_ he)
  filter_upwards [prod_mem_prod ht (ball_mem_nhds x hr)]
  rintro ⟨i,y⟩ ⟨hi,hy⟩
  have hz:=fun z (hz:z∈ball x r) ↦ @h (i,z) ⟨hi,hr' hz⟩
  rw [dist_comm]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z h'↦(hz z h').1.differentiableWithinAt)
    (fun z h'↦(dist_le_norm_add_norm ..).trans <| add_le_add (hz z h').2 (hz x (mem_ball_self hr)).2)
    hy
lemma tendstoLocallyUniformlyOn_of_joint
    {A B:Type*} [TopologicalSpace A] [UniformSpace B] {g:ι→A→B} {f:A→B}
    {s:Set A} {l:Filter ι} [l.NeBot] (hs:IsOpen s)
    (h:∀ x∈s,Tendsto (Function.uncurry g) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn g f l s:=by
  refine hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  have hc:Tendsto f (𝓝 x) (𝓝 (f x)):=by
    refine (closed_nhds_basis _).tendsto_right_iff.mpr ?_
    rintro T ⟨hT,hc⟩
    have hTx:∀ᶠ y in 𝓝 x, ∀ᶠ i in l,g i y∈T :=
      (((h x hx).comp tendsto_prod_swap).eventually (eventually_mem_set.mpr hT)).curry
    filter_upwards [hs.mem_nhds hx,hTx] with y hy hyt
    have ht:Tendsto (fun i↦g i y) l (𝓝 (f y)) :=
      (h y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact hc.mem_of_tendsto ht hyt
  exact ((hc.comp tendsto_snd).prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)
lemma analyticAt_of_joint [FiniteDimensional ℂ X] [CompleteSpace E]
    {l:Filter ι} [l.NeBot]
    (hd:∀ᶠ p in l ×ˢ 𝓝 x,DifferentiableAt ℂ (g p.1) p.2)
    (h:∀ᶠ y in 𝓝 x,Tendsto (Function.uncurry g) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    AnalyticAt ℂ f x:=by
  obtain ⟨t,ht,u,hu,hd⟩:=mem_prod_iff.mp hd
  obtain ⟨V,⟨hx,hVo⟩,hV⟩:=(nhds_basis_opens x).mem_iff.mp (inter_mem hu h)
  have htend:TendstoLocallyUniformlyOn g f l V :=
    tendstoLocallyUniformlyOn_of_joint hVo (fun _ hy↦(hV hy).2)
  refine analyticOnNhd_of_limit htend ?_ hVo _ hx
  filter_upwards [ht] with i hi using fun y hy ↦
    (@hd (i,y) ⟨hi,(hV hy).1⟩).differentiableWithinAt
lemma tendsto_limUnder_compact {A:Type*} [TopologicalSpace A] [Nonempty A]
    {l:Ultrafilter ι} {f:ι→A} {K:Set A}
    (hK:IsCompact K) (hf:∀ᶠ i in (l:Filter ι),f i∈K) :
    Tendsto f (l:Filter ι) (𝓝 (limUnder (l:Filter ι) f)):=by
  obtain ⟨x,_,hx⟩:=hK.ultrafilter_le_nhds' (l.map f) hf
  exact tendsto_nhds_limUnder ⟨x,hx⟩
variable [FiniteDimensional ℂ E] {l:Ultrafilter ι} {C:ℝ}
lemma tendsto_ultralim
    (hb:∀ᶠ p in (l:Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    Tendsto (Function.uncurry g) ((l:Filter ι) ×ˢ 𝓝 x)
      (𝓝 (limUnder (l:Filter ι) fun i↦g i x)):=by
  let:=FiniteDimensional.proper ℂ E
  refine tendsto_joint_of_bdd hb
    (tendsto_limUnder_compact (isCompact_closedBall (0:E) C) ?_)
  filter_upwards [hb.curry] with i hi
  simpa only [mem_closedBall,dist_zero_right] using hi.self_of_nhds.2
lemma analyticAt_ultralim [FiniteDimensional ℂ X]
    (hb:∀ᶠ p in (l:Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℂ (g p.1) p.2 ∧ ‖g p.1 p.2‖ ≤ C) :
    AnalyticAt ℂ (fun y↦limUnder (l:Filter ι) fun i↦g i y) x:=by
  let:=FiniteDimensional.proper ℂ E
  refine analyticAt_of_joint (hb.mono fun _ h↦h.1) ?_
  obtain ⟨t,ht,u,hu,h⟩:=mem_prod_iff.mp hb
  filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
  exact tendsto_ultralim (mem_prod_iff.mpr ⟨_,ht,u,hy,h⟩)
end OAI.NumberTheory.Transcendence.Analytic
end
