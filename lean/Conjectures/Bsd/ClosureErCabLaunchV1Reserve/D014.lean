import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B010
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B056
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 2048 in
abbrev Reel.knobs (r:Reel):Knobs where
 Wire:=Cable r
 Arr:=Cable.Link
 ar:=r.L.Small
 prodCore:=Cable.prod
 idCore:=Cable.id
 compCore:=Cable.comp
 pairCore:=Cable.pair
 fstCore:=Cable.fst
 sndCore:=Cable.snd
 inlCore:=Cable.inl
 inrCore:=Cable.inr
 piCore:=Cable.pi
 tupleCore:=Cable.tuple
 evalCore:=Cable.eval
 diagCore:=Cable.diag
 singleCore:=Cable.single
 subtotalCore:=Cable.subtotal
namespace Cable
variable {r:Reel} {a b c:r.knobs.Wire} {I:NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
abbrev core:r.knobs.Wire→ r.K.Wire:=w
set_option synthInstance.maxSize 2048 in
abbrev up:r.knobs.Arr a b→ r.K.Arr (core a) (core b):=baseMap
theorem legal_core:Legal (@core r):=legal_w
theorem legal_up:Legal (@up r):=legal_base
open Knobs
set_option synthInstance.maxSize 2048 in
theorem core_prod:core (Knobs.prod a b)=Knobs.prod (core a) (core b):=rfl
theorem core_pi (A:I→ r.knobs.Wire):
 core (Knobs.pi A)=Knobs.pi (fun i=>core (A i)):=rfl
theorem up_id:up (Knobs.id a)=Knobs.id (core a):=rfl
theorem up_comp (g:r.knobs.Arr b c) (f:r.knobs.Arr a b):
 up (g.comp f)=(up g).comp (up f):=rfl
theorem up_zero:up (0:r.knobs.Arr a b)=0:=rfl
set_option synthInstance.maxSize 2048 in
theorem up_add (f g:r.knobs.Arr a b):up (f+g)=up f+up g:=rfl
theorem up_neg (f:r.knobs.Arr a b):up (-f)= -up f:=rfl
set_option synthInstance.maxSize 2048 in
theorem up_sub (f g:r.knobs.Arr a b):up (f-g)=up f-up g:=rfl
theorem up_pair (f:r.knobs.Arr c a) (g:r.knobs.Arr c b):
 up (f.pair g)=(up f).pair (up g):=rfl
set_option synthInstance.maxSize 2048 in
theorem up_fst:up (Knobs.fst a b)=Knobs.fst (core a) (core b):=rfl
set_option synthInstance.maxSize 2048 in
theorem up_snd:up (Knobs.snd a b)=Knobs.snd (core a) (core b):=rfl
set_option synthInstance.maxSize 2048 in
theorem up_inl:up (Knobs.inl a b)=Knobs.inl (core a) (core b):=rfl
set_option synthInstance.maxSize 2048 in
theorem up_inr:up (Knobs.inr a b)=Knobs.inr (core a) (core b):=rfl
section
variable [r.L.Small I] {A:I→ r.knobs.Wire}
set_option synthInstance.maxSize 2048 in
theorem up_tuple {f: ∀i,r.knobs.Arr a (A i)} (hA:Legal A) (hf:Legal f):
 up (Knobs.tuple f)=Knobs.tuple (fun i=>up (f i)):=tuple_map hA hf
theorem up_eval (hA:Legal A) (i:I):
 up (Knobs.eval A i)=Knobs.eval (fun i=>core (A i)) i:=eval_map hA i
theorem up_single (hA:Legal A) (i:I):
 up (Knobs.single A i)=Knobs.single (fun i=>core (A i)) i:=single_map hA i
set_option synthInstance.maxSize 2048 in
theorem up_diag:up (Knobs.diag I a)=Knobs.diag I (core a):=diag_map
theorem up_subtotal (p:IPred I):
 up (Knobs.subtotal a p)=Knobs.subtotal (core a) p:=subtotal_map p
end
set_option synthInstance.maxSize 2048 in
theorem plotUp {P:Probe} {a b:P→ r.knobs.Wire} {f: ∀p,r.knobs.Arr (a p) (b p)}
 (h:Plot (fun p=>up (f p))):Plot f:=h
set_option synthInstance.maxSize 2048 in
theorem byUp {f g:r.knobs.Arr a b} (e:up f=up g):f= g:=byBase e
private theorem legComp:Legal (@Arr.comp r.knobs):=by
 apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro p2 r2 b2 hb2;apply plot_fun;intro p3 r3 c3 hc3;apply plot_fun;intro p4 r4 g4 hg4;apply plot_fun;intro P r5 f hf;have ha:=((((ha1.reindex r2).reindex r3).reindex r4).reindex r5);have hb:=(((hb2.reindex r3).reindex r4).reindex r5);have hc:=((hc3.reindex r4).reindex r5);have hg:=(hg4.reindex r5)
 refine plotUp ?_
 dsimp only [up_comp]
 exact (((((Coherent.legal_comp.map (legal_core.map ha)).app (legal_core.map hb)).app (legal_core.map hc)).app hg).app hf)
set_option synthInstance.maxSize 2048 in
private theorem smallAr [h:r.knobs.Ar I]:r.L.Small I:=h.size
local instance [h:r.knobs.Ar I]:r.L.Small I:=smallAr
private theorem legEval:
  Legal (fun I [r.knobs.Ar I]=> @Knobs.eval r.knobs I):=by
 apply legal_fun;intro p1 I1 hI1;apply plot_fun;intro p2 r2 h2 _h2;apply plot_fun;intro p3 r3 A3 hA3;apply plot_fun;intro P r4 i hi;have hI:=(((hI1.reindex r2).reindex r3).reindex r4);let h:=fun i:P=>h2 (r3 (r4 (i)));have hA:=(hA3.reindex r4)
 refine plotUp ?_
 simp only [up_eval (hA.legal _)]
 dsimp only [core_pi]
 exact ((((Coherent.legal_eval.map hI).app (plot_proof fun j:P=>@Sig.arity _ r.K _ ((h j).size.mono r.le))).app (plot_fun fun _ s _ u=>legal_core.map ((hA.reindex s).app u))).app hi)
set_option synthInstance.maxSize 2048 in
instance arLow [r.L.Small I]:r.knobs.Ar I:=⟨inferInstance⟩
theorem up_block [r.L.Small I] {A B:I→ r.knobs.Wire}
  {f: ∀i,r.knobs.Arr (A i) (B i)} (hA:Legal A) (hB:Legal B) (hf:Legal f):
  up (Knobs.block f)=Knobs.block (fun i=>up (f i)):=by
 unfold block
 have E:=((legEval.app (legal_auto I)).app (show Legal (arLow (r:=r) (I:=I)) from
  fun _=>plot_proof fun _=>arLow (r:=r) (I:=I))).app hA
 rw [up_tuple hB (legal_fun fun P i h=>
  ((((legComp.map (legal_auto (Knobs.pi A) P)).app (hA.map h)).app (hB.map h)).app (hf.map h)).app (E.map h))]
 simp only [up_comp,up_eval hA]<;>rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2400000 in
instance:r.knobs.Coherent where
 legal_zero:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro P r2 b hb;have ha:=(ha1.reindex r2)
  refine plotUp ?_
  dsimp only [up_zero]
  exact ((Coherent.legal_zero.map (legal_core.map ha)).app (legal_core.map hb))
 legal_hadd:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro p2 r2 b2 hb2;apply plot_fun;intro p3 r3 f3 hf3;apply plot_fun;intro P r4 g hg;have ha:=(((ha1.reindex r2).reindex r3).reindex r4);have hb:=((hb2.reindex r3).reindex r4);have hf:=(hf3.reindex r4)
  refine plotUp ?_
  dsimp only [up_add]
  exact ((((Coherent.legal_hadd.map (legal_core.map ha)).app (legal_core.map hb)).app hf).app hg)
 legal_neg:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro p2 r2 b2 hb2;apply plot_fun;intro P r3 f hf;have ha:=((ha1.reindex r2).reindex r3);have hb:=(hb2.reindex r3)
  refine plotUp ?_
  dsimp only [up_neg]
  exact (((Coherent.legal_neg.map (legal_core.map ha)).app (legal_core.map hb)).app hf)
 legal_hsub:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro p2 r2 b2 hb2;apply plot_fun;intro p3 r3 f3 hf3;apply plot_fun;intro P r4 g hg;have ha:=(((ha1.reindex r2).reindex r3).reindex r4);have hb:=((hb2.reindex r3).reindex r4);have hf:=(hf3.reindex r4)
  refine plotUp ?_
  dsimp only [up_sub]
  exact ((((Coherent.legal_hsub.map (legal_core.map ha)).app (legal_core.map hb)).app hf).app hg)
 legal_id:=by
  apply legal_fun;intro P a ha
  refine plotUp ?_
  dsimp only [up_id]
  exact (Coherent.legal_id.map (legal_core.map ha))
 legal_pair:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro p2 r2 b2 hb2;apply plot_fun;intro p3 r3 c3 hc3;apply plot_fun;intro p4 r4 f4 hf4;apply plot_fun;intro P r5 g hg;have ha:=((((ha1.reindex r2).reindex r3).reindex r4).reindex r5);have hb:=(((hb2.reindex r3).reindex r4).reindex r5);have hc:=((hc3.reindex r4).reindex r5);have hf:=(hf4.reindex r5)
  refine plotUp ?_
  dsimp only [up_pair,core_prod]
  exact (((((Coherent.legal_pair.map (legal_core.map ha)).app (legal_core.map hb)).app (legal_core.map hc)).app hf).app hg)
 legal_fst:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro P r2 b hb;have ha:=(ha1.reindex r2)
  refine plotUp ?_
  dsimp only [up_fst,core_prod]
  exact ((Coherent.legal_fst.map (legal_core.map ha)).app (legal_core.map hb))
 legal_snd:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro P r2 b hb;have ha:=(ha1.reindex r2)
  refine plotUp ?_
  dsimp only [up_snd,core_prod]
  exact ((Coherent.legal_snd.map (legal_core.map ha)).app (legal_core.map hb))
 legal_inl:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro P r2 b hb;have ha:=(ha1.reindex r2)
  refine plotUp ?_
  dsimp only [up_inl,core_prod]
  exact ((Coherent.legal_inl.map (legal_core.map ha)).app (legal_core.map hb))
 legal_inr:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro P r2 b hb;have ha:=(ha1.reindex r2)
  refine plotUp ?_
  dsimp only [up_inr,core_prod]
  exact ((Coherent.legal_inr.map (legal_core.map ha)).app (legal_core.map hb))
 legal_comp:=legComp
 legal_prod:=legal_prod
 legal_eval:=legEval
 legal_pi:=by
  apply legal_fun;intro p1 I1 hI1;apply plot_fun;intro P r2 h _h;have hI:=(hI1.reindex r2)
  exact (Cable.legal_pi.map hI).app (plot_proof fun i=>(h i).size)
 legal_tuple:=by
  apply legal_fun;intro p1 a1 ha1;apply plot_fun;intro p2 r2 I2 hI2;apply plot_fun;intro p3 r3 h3 _h3;apply plot_fun;intro p4 r4 A4 hA4;apply plot_fun;intro P r5 f hf;have ha:=((((ha1.reindex r2).reindex r3).reindex r4).reindex r5);have hI:=(((hI2.reindex r3).reindex r4).reindex r5);let h:=fun i:P=>h3 (r4 (r5 (i)));have hA:=(hA4.reindex r5)
  refine plotUp ?_
  simp only [up_tuple (hA.legal _) (hf.legal _)]
  dsimp only [core_pi]
  exact (((((Coherent.legal_tuple.map (legal_core.map ha)).app hI).app (plot_proof fun j:P=>@Sig.arity _ r.K _ ((h j).size.mono r.le))).app (plot_fun fun _ s _ u=>legal_core.map ((hA.reindex s).app u))).app hf)
 legal_diag:=by
  apply legal_fun;intro p1 I1 hI1;apply plot_fun;intro p2 r2 h2 _h2;apply plot_fun;intro P r3 a ha;have hI:=((hI1.reindex r2).reindex r3);let h:=fun i:P=>h2 (r3 (i))
  refine plotUp ?_
  simp only [up_diag]
  dsimp only [core_pi]
  exact (((Coherent.legal_diag.map hI).app (plot_proof fun j:P=>@Sig.arity _ r.K _ ((h j).size.mono r.le))).app (legal_core.map ha))
 legal_single:=by
  apply legal_fun;intro p1 I1 hI1;apply plot_fun;intro p2 r2 h2 _h2;apply plot_fun;intro p3 r3 A3 hA3;apply plot_fun;intro P r4 i hi;have hI:=(((hI1.reindex r2).reindex r3).reindex r4);let h:=fun i:P=>h2 (r3 (r4 (i)));have hA:=(hA3.reindex r4)
  refine plotUp ?_
  simp only [up_single (hA.legal _)]
  dsimp only [core_pi]
  exact ((((Coherent.legal_single.map hI).app (plot_proof fun j:P=>@Sig.arity _ r.K _ ((h j).size.mono r.le))).app (plot_fun fun _ s _ u=>legal_core.map ((hA.reindex s).app u))).app hi)
 legal_subtotal:=by
  apply legal_fun;intro p1 I1 hI1;apply plot_fun;intro p2 r2 h2 _h2;apply plot_fun;intro p3 r3 a3 ha3;apply plot_fun;intro P r4 p hp;have hI:=(((hI1.reindex r2).reindex r3).reindex r4);let h:=fun i:P=>h2 (r3 (r4 (i)));have ha:=(ha3.reindex r4)
  refine plotUp ?_
  simp only [up_subtotal]
  dsimp only [core_pi]
  exact ((((Coherent.legal_subtotal.map hI).app (plot_proof fun j:P=>@Sig.arity _ r.K _ ((h j).size.mono r.le))).app (legal_core.map ha)).app hp)
 fst_inl a b:=byUp (Coherent.fst_inl (core a) (core b))
 fst_inr a b:=byUp (Coherent.fst_inr (core a) (core b))
 snd_inl a b:=byUp (Coherent.snd_inl (core a) (core b))
 snd_inr a b:=byUp (Coherent.snd_inr (core a) (core b))
 sum_id a b:=byUp (Coherent.sum_id (core a) (core b))
 fst_pair f g:=byUp (Coherent.fst_pair (up f) (up g))
 snd_pair f g:=byUp (Coherent.snd_pair (up f) (up g))
 eval_diag a i:=byUp (by
  rw [up_comp,up_eval (legal_fun fun _ _ _=>(legal_auto _).plot),up_diag]
  exact Coherent.eval_diag _ _)
 subtotal_empty:=byUp (by rw [up_subtotal];exact Coherent.subtotal_empty)
 subtotal_plus a _ _ hi:=byUp (by
  rw [up_add,up_subtotal,up_subtotal,up_eval (legal_fun fun _ _ _=>(legal_auto _).plot)]
  exact Coherent.subtotal_plus _ hi)
 eval_tuple hA hf:=byUp (by
  rw [up_comp,up_eval hA,up_tuple hA hf]
  exact Coherent.eval_tuple (legal_fun fun _ _ h=>legal_core.map (hA.map h)) (legal_fun fun _ _ h=>hf.map h))
 eval_single_self hA:=byUp (by
  rw [up_comp,up_eval hA,up_single hA]
  exact Coherent.eval_single_self (legal_fun fun _ _ h=>legal_core.map (hA.map h)))
 eval_single_of_ne h hA:=byUp (by
  rw [up_comp,up_eval hA,up_single hA]
  exact Coherent.eval_single_of_ne h (legal_fun fun _ _ h=>legal_core.map (hA.map h)))
 codiag_single a i:=byUp (by
  rw [up_comp,up_single (legal_fun fun _ _ _=>(legal_auto _).plot),codiag,up_subtotal]
  exact Coherent.codiag_single _ _)
 comp_codiag f:=byUp (by
  rw [up_comp,up_comp,up_block (legal_fun fun _ _ _=>(legal_auto _).plot) (legal_fun fun _ _ _=>(legal_auto _).plot) (legal_fun fun _ _ _=>(legal_auto _).plot)]
  unfold codiag
  rw [up_subtotal,up_subtotal]
  exact Coherent.comp_codiag (up f))
end Cable
set_option synthInstance.maxSize 2048 in
abbrev Reel.sig (r:Reel):Sig r.L where
 toKnobs:=r.knobs
 arity:=inferInstance
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Cable
set_option synthInstance.maxSize 2048 in
structure Wall (r:Reel) (B:HX r.G r.K) (J:NSA.Obj.{0}) where
 get: ∀a:r.sig.Wire,J→B.Zone (core a)
 legal_get:Legal get
 image {a b} (f:r.sig.Arr a b) (j):(get a j).image (up f)≤ get b j
 prod (a b j):get (Knobs.prod a b) j=(get a j).prod (get b j)
 pi {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire} (j) (hA:Legal A):
  get (Knobs.pi A) j=Zone.pi (fun i=>get (A i) j)
structure Hall (r:Reel) where
 B:HX r.G r.K
 J:NSA.Obj.{0}
 [small:r.G.Small J]
 n:Wall r B J
 d:Wall r B J
 le (a j):d.get a j≤n.get a j
instance {r:Reel} (h:Hall r):r.G.Small h.J:=h.small
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤ :Obs G).q.Small I:=topSmall
namespace Hall
variable {r:Reel} (h:Hall r) {a b c:r.sig.Wire}
set_option synthInstance.maxSize 2048 in
abbrev room (a:r.sig.Wire) (j:h.J):h.B.Obj:=
 ⟨core a,h.n.get a j,h.d.get a j,h.le a j⟩
set_option synthInstance.maxSize 2048 in
theorem legal_room:Legal h.room:=by
 refine legal_fun fun _ _ u=>plot_fun fun _ s _ v=>?_
 have a:=u.reindex s
 exact ⟨legal_core.map a,(h.n.legal_get.map a).app v,(h.d.legal_get.map a).app v⟩
open Obj
theorem desc (f:r.sig.Arr a b) (j:h.J):
   Descends (h.room a j) (h.room b j) (up f):=
 ⟨h.n.image f j,h.d.image f j⟩
set_option synthInstance.maxSize 2048 in
def step (f:r.sig.Arr a b) (j:h.J):(OAI.NumberTheory.RankCircuits.HX.Hom (h.room a j) (h.room b j)):=
 (h.desc f j).hom
set_option synthInstance.maxSize 2048 in
theorem legal_step:Legal (@step r h):=by
 refine legal_fun fun _ _ u=>plot_fun fun _ s _ v=>plot_fun fun _ t f w=>?_
 have a:=(u.reindex s).reindex t
 have b:=v.reindex t
 refine plot_fun fun _ d j k=>?_
 have X:=(h.legal_room.map (a.reindex d)).app k
 have Y:=(h.legal_room.map (b.reindex d)).app k
 have F:=(((legal_up.map a).app b).app w).reindex d
 exact (((Descends.legal_hom.map X).app Y).app F).app (plot_proof fun i=>h.desc (f (d i)) (j i))
set_option synthInstance.maxSize 2048 in
@[simp] theorem step_view (f:r.sig.Arr a b) (j:h.J) {s:Obs r.G}
  (x:h.B.Pin s (h.room a j).wire) (hx:(((h.room a j).num).contains x)):
  h.step f j ((h.room a j).view x hx)=
   (h.room b j).view (h.B.act (up f) x) ((h.desc f j).num hx):=
 (h.desc f j).hom_view ..
set_option synthInstance.maxSize 2048 in
@[simp] theorem step_id (j):h.step (Knobs.id a) j=Hom.id _:=rfl
set_option synthInstance.maxSize 2048 in
@[simp] theorem step_zero (j):h.step (0:r.sig.Arr a b) j=0:=rfl
set_option synthInstance.maxSize 2048 in
@[simp] theorem step_comp (g:r.sig.Arr b c) (f:r.sig.Arr a b) (j):
  h.step (g.comp f) j=(h.step g j).comp (h.step f j):=by
 apply Hom.ext;intro x
 induction x using El.ind
 simp [up_comp,HX.act_comp]
@[simp] theorem step_add (f g:r.sig.Arr a b) (j):
  h.step (f+g) j=h.step f j+h.step g j:=by
 apply Hom.ext;intro x
 induction x using El.ind
 simp
 rw [up_add,HX.act_add_map]
 simp
set_option synthInstance.maxSize 2048 in
abbrev box (a:r.sig.Wire):h.B.Obj:=Obj.pi (h.room a)
set_option synthInstance.maxSize 2048 in
theorem legal_box:Legal h.box:=by
 refine legal_fun fun _ _ a=>?_
 exact ((Obj.legal_pi.app (legal_auto h.J)).app (show Legal h.small from fun _=>plot_proof fun _=>h.small)).map (h.legal_room.map a)
set_option synthInstance.maxSize 2048 in
def shift (f:r.sig.Arr a b):(OAI.NumberTheory.RankCircuits.HX.Hom (h.box a) (h.box b)):=Hom.block (h.step f)
set_option synthInstance.maxSize 2048 in
theorem legal_shift:Legal (@shift r h):=by
 refine legal_fun fun _ _ u=>plot_fun fun _ s _ v=>plot_fun fun _ t f w=>?_
 have a:=(u.reindex s).reindex t
 have b:=v.reindex t
 have F:=((h.legal_step.map a).app b).app w
 exact ((((Hom.legal_block.app (legal_auto h.J)).app (show Legal h.small from fun _=>plot_proof fun _=>h.small)).map
  (h.legal_room.map a)).app (h.legal_room.map b)).app F
set_option synthInstance.maxSize 2048 in
@[simp] theorem eval_shift (f:r.sig.Arr a b) {s:Obs r.G} (x:(h.box a).El s)
 (j:h.J):
 (h.shift f x).eval j=h.step f j (x.eval j):=Hom.eval_block
  (h.legal_room.app (legal_auto a)) (h.legal_room.app (legal_auto b))
  (((h.legal_step.app (legal_auto a)).app (legal_auto b)).app (legal_auto f))
@[simp] theorem shift_id:h.shift (Knobs.id a)=Hom.id _:=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
set_option synthInstance.maxSize 2048 in
@[simp] theorem shift_zero:h.shift (0:r.sig.Arr a b)=0:=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
set_option synthInstance.maxSize 2048 in
@[simp] theorem shift_comp (g:r.sig.Arr b c) (f:r.sig.Arr a b):
  h.shift (g.comp f)=(h.shift g).comp (h.shift f):=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
@[simp] theorem shift_add (f g:r.sig.Arr a b):
  h.shift (f+g)=h.shift f+h.shift g:=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
 rw [step_add]
 simp
set_option synthInstance.maxSize 2048 in
def boost (f:r.sig.Arr a b):r.K.Arr (h.box a).wire (h.box b).wire:=
 Knobs.block (fun _:h.J=>up f)
set_option synthInstance.maxSize 2048 in
theorem legal_boost:Legal (@boost r h):=by
 refine legal_fun fun _ _ u=>plot_fun fun _ s _ v=>plot_fun fun _ t f w=>?_
 have a:=(u.reindex s).reindex t
 have b:=v.reindex t
 have ar:=@Sig.arity _ r.K h.J h.small
 have F:=((legal_up.map a).app b).app w
 exact ((((Knobs.legal_block.app (legal_auto h.J)).app
  (show Legal ar from fun _=>plot_proof fun _=>ar)).map
  (plot_fun fun _ d _ _=>(legal_core.map a).reindex d)).app
  (plot_fun fun _ d _ _=>(legal_core.map b).reindex d)).app
  (plot_fun fun _ d _ _=>F.reindex d)
set_option synthInstance.maxSize 2048 in
theorem packs (f:r.sig.Arr a b):Descends (h.box a) (h.box b) (h.boost f):=
 Descends.block (h.desc f) (h.legal_room.app (legal_auto a))
  (h.legal_room.app (legal_auto b)) (legal_fun fun _ _ _=>(legal_auto (up f)).plot)
theorem packs_hom (f:r.sig.Arr a b):
  (h.packs f).hom=h.shift f:=
 Descends.hom_block (h.desc f) (h.legal_room.app (legal_auto a))
  (h.legal_room.app (legal_auto b)) (legal_fun fun _ _ _=>(legal_auto (up f)).plot)
end Hall
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
structure Film (h:Hall r) (a:r.sig.Wire) where
 still:∀ j,(h.room a j).Sub
 legal_still:Legal still
theorem Film.ext  {x y:Film h a}
  (h0:x.still=y.still):x=y:=by
 cases x
 cases y
 cases h0
 rfl
def Hall.filmSpace (h:Hall r):Space.{2}:=
 (internalSpace Dyn.{0}).hom h.B.zoneSpace
namespace Film
instance:Law (Film h a) h.filmSpace:=Law.pull still
instance:AllLegal (Film h a):=⟨fun U=>U.legal_still⟩
theorem legal_mk:Legal (@mk r h):=
 legal_fun fun _ _ _=>plot_fun fun _ _ _ u=>plot_fun fun _ d _ _=>u.reindex d
theorem legal_still_fn:Legal (@still r h):=
 legal_fun fun _ _ _=>plot_fun fun _ _ _ u=>u
private theorem lr45 (h:Hall r) (a:r.sig.Wire):Legal (h.room a):=h.legal_room.app (legal_auto a)
private theorem ls45 (h:Hall r) (f:r.sig.Arr a b):Legal (h.step f):=
 ((h.legal_step.app (legal_auto a)).app (legal_auto b)).app (legal_auto f)
def montage (U:Film h a):(h.box a).Sub:=
 Sub.pi U.still
theorem legal_montage:Legal (@montage r h):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ u=>
  (((Sub.legal_pi.app (legal_auto h.J)).app (show Legal h.small from fun _=>plot_proof fun _=>h.small)).map
 (h.legal_room.map (p.reindex d))).app ((legal_still_fn.map (p.reindex d)).app u)
@[simp] theorem mem_montage {s:Obs r.G} [s.q.Small h.J] (U:Film h a)
  (x:(h.box a).El s):
  ((U.montage).contains x)↔ ∀j,((U.still j).contains (x.eval j)):=by
 unfold montage
 exact Sub.mem_pi (lr45 h a) U.legal_still
def frame (U:Film h a) (j:h.J):h.B.Zone (core a):=
 (U.still j).zone
theorem legal_frame:Legal (@frame r h):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ u=>plot_fun fun _ t _ w=>
 (Sub.legal_zone.map ((h.legal_room.map ((p.reindex d).reindex t)).app w)).app
  ((((legal_still_fn.map (p.reindex d)).app u).reindex t).app w)
theorem lo (U:Film h a) (j):h.d.get a j≤U.frame j:=(U.still j).lo
theorem hi (U:Film h a) (j):U.frame j≤h.n.get a j:=(U.still j).hi
theorem montage_zone (U:Film h a):
  U.montage.zone=Zone.pi U.frame:=
 Sub.zone_pi (lr45 h a) U.legal_still
theorem byFrame {U V:Film h a} (e:∀ j,U.frame j=V.frame j):U=V:=by
 apply Film.ext;funext j
 exact Sub.zone_injective (e j)
instance:Bot (Film h a):=⟨⟨fun _=> ⊥,legal_fun fun _ _ j=>Sub.legal_bot.map ((lr45 h a).map j)⟩⟩
instance:Top (Film h a):=⟨⟨fun _=> ⊤,legal_fun fun _ _ j=>Sub.legal_top.map ((lr45 h a).map j)⟩⟩
instance:Min (Film h a):=
 ⟨fun U V=>⟨fun j=>U.still j⊓V.still j,legal_fun fun _ _ j=>
 ((Sub.legal_inf.map ((lr45 h a).map j)).app (U.legal_still.map j)).app (V.legal_still.map j)⟩⟩
theorem legal_bot:Legal (fun a=>(⊥:Film h a)):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ w=>Sub.legal_bot.map ((h.legal_room.map (p.reindex d)).app w)
theorem legal_top:Legal (fun a=>(⊤:Film h a)):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ w=>Sub.legal_top.map ((h.legal_room.map (p.reindex d)).app w)
theorem legal_inf:Legal (fun a (U V:Film h a)=>U⊓V):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ u=>plot_fun fun _ t _ v=>plot_fun fun _ e _ w=>by
 have a:=((p.reindex d).reindex t).reindex e
 have f:=(legal_still_fn (h:=h)).map a
 exact ((Sub.legal_inf.map ((h.legal_room.map a).app w)).app
  ((f.app ((u.reindex t).reindex e)).app w)).app ((f.app (v.reindex e)).app w)
@[simp] theorem still_bot (j):(⊥:Film h a).still j=⊥:=rfl
@[simp] theorem still_top (j):(⊤:Film h a).still j=⊤:=rfl
@[simp] theorem still_inf (U V:Film h a) (j):
 (U⊓V).still j=U.still j⊓V.still j:=rfl
@[simp] theorem frame_bot (j):(⊥:Film h a).frame j=h.d.get a j:=rfl
@[simp] theorem frame_top (j):(⊤:Film h a).frame j=h.n.get a j:=rfl
@[simp] theorem frame_inf (U V:Film h a) (j):
 (U⊓V).frame j=U.frame j⊓V.frame j:=rfl
@[simp] theorem montage_bot:(⊥:Film h a).montage=⊥:=Sub.pi_bot
@[simp] theorem montage_top:(⊤:Film h a).montage=⊤:=Sub.pi_top (lr45 h a)
@[simp] theorem montage_inf (U V:Film h a):
  (U⊓V).montage=U.montage⊓V.montage:=
 Sub.pi_inf (lr45 h a) U.legal_still V.legal_still
def image (U:Film h a) (f:r.sig.Arr a b):Film h b:=
 ⟨fun j=>(h.step f j).image (U.still j),legal_fun fun _ _ j=>
 (((Hom.legal_image.map ((lr45 h a).map j)).app ((lr45 h b).map j)).app
 ((ls45 h f).map j)).app (U.legal_still.map j)⟩
def pre (V:Film h b) (f:r.sig.Arr a b):Film h a:=
 ⟨fun j=>(h.step f j).preimage (V.still j),legal_fun fun _ _ j=>
 (((Hom.legal_preimage.map ((lr45 h a).map j)).app ((lr45 h b).map j)).app
 ((ls45 h f).map j)).app (V.legal_still.map j)⟩
def ker (U:Film h a) (f:r.sig.Arr a b):Film h a:=
 U⊓pre ⊥ f
def prod (U:Film h a) (V:Film h b):Film h (Knobs.prod a b):=
 U.pre (Knobs.fst _ _)⊓V.pre (Knobs.snd _ _)
theorem legal_image:Legal (@image r h):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ q=>plot_fun fun _ t _ u=>plot_fun fun _ e _ v=>plot_fun fun _ l _ w=>by
 have a:=(((p.reindex d).reindex t).reindex e).reindex l
 have b:=((q.reindex t).reindex e).reindex l
 have y:=(((h.legal_step.map a).app b).app (v.reindex l)).app w
 exact (((Hom.legal_image.map ((h.legal_room.map a).app w)).app ((h.legal_room.map b).app w)).app y).app
  (((legal_still_fn.map a).app ((u.reindex e).reindex l)).app w)
theorem legal_pre:Legal (@pre r h):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ q=>plot_fun fun _ t _ u=>plot_fun fun _ e _ v=>plot_fun fun _ l _ w=>by
 have a:=(((p.reindex d).reindex t).reindex e).reindex l
 have b:=((q.reindex t).reindex e).reindex l
 have y:=(((h.legal_step.map a).app b).app (v.reindex l)).app w
 exact (((Hom.legal_preimage.map ((h.legal_room.map a).app w)).app ((h.legal_room.map b).app w)).app y).app
  (((legal_still_fn.map b).app ((u.reindex e).reindex l)).app w)
theorem legal_ker:Legal (@ker r h):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ q=>plot_fun fun _ t _ u=>plot_fun fun _ e _ v=>by
 have a:=((p.reindex d).reindex t).reindex e
 have b:=(q.reindex t).reindex e
 exact ((legal_inf.map a).app (u.reindex e)).app
  ((((legal_pre.map a).app b).app (legal_bot.map b)).app v)
theorem legal_prod:Legal (@prod r h):=
 legal_fun fun _ _ p=>plot_fun fun _ d _ q=>plot_fun fun _ t _ u=>plot_fun fun _ e _ v=>by
 have a:=((p.reindex d).reindex t).reindex e
 have b:=(q.reindex t).reindex e
 have c:=(Knobs.Coherent.legal_prod.map a).app b
 exact ((legal_inf.map c).app ((((legal_pre.map c).app a).app (u.reindex e)).app
  ((Knobs.Coherent.legal_fst.map a).app b))).app ((((legal_pre.map c).app b).app v).app
  ((Knobs.Coherent.legal_snd.map a).app b))
section
variable (U:Film h a) (V:Film h b) (f:r.sig.Arr a b) (j:h.J)
@[simp] theorem still_image:(U.image f).still j=(h.step f j).image (U.still j):=rfl
@[simp] theorem still_pre:(V.pre f).still j=(h.step f j).preimage (V.still j):=rfl
@[simp] theorem still_ker:(U.ker f).still j=U.still j⊓(h.step f j).ker:=rfl
@[simp] theorem montage_image:
  (U.image f).montage=(h.shift f).image U.montage:=
 (Hom.image_block_pi (lr45 h a) (lr45 h b) (ls45 h f) U.legal_still).symm
@[simp] theorem montage_pre:
  (V.pre f).montage=(h.shift f).preimage V.montage:=
 (Hom.preimage_block_pi (lr45 h a) (lr45 h b) (ls45 h f) V.legal_still).symm
@[simp] theorem montage_ker:
  (U.ker f).montage=U.montage⊓(h.shift f).ker:=by
 rw [ker,montage_inf,montage_pre,montage_bot]
 rfl
@[simp] theorem montage_prod:
  (U.prod V).montage=
   (h.shift (Knobs.fst a b)).preimage U.montage⊓
   (h.shift (Knobs.snd a b)).preimage V.montage:=by
 simp [prod]
@[simp] theorem frame_image:
  (U.image f).frame j=(U.frame j).image (up f)⊔h.d.get b j:=
 (h.desc f j).zone_image (U.still j)
@[simp] theorem frame_pre:
  (V.pre f).frame j=(h.n.get a j).whereIn (up f) (V.frame j):=
 (h.desc f j).zone_preimage (V.still j)
@[simp] theorem frame_ker:
  (U.ker f).frame j=(U.frame j).whereIn (up f) (h.d.get b j):=by
 apply Zone.ext;intro x
 rw [ker,frame_inf,frame_pre,frame_bot]
 simp
 exact fun hx _=>U.hi j hx
@[simp] theorem frame_prod:
  (U.prod V).frame j=(U.frame j).prod (V.frame j):=by
 rw [prod,frame_inf,frame_pre,frame_pre,h.n.prod]
 change (((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.fst _ _) _⊓
     ((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.snd _ _) _)=_
 apply Zone.ext;intro x
 simp
 exact ⟨fun p=>⟨p.1.2,p.2.2⟩,fun ⟨hu,hv⟩=>
  let hn:=And.intro (U.hi j hu) (V.hi j hv)
  ⟨⟨hn,hu⟩,⟨hn,hv⟩⟩⟩
end
end Film
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
namespace Film
def showFrames (Z:h.J→h.B.Zone (core a)) (l:Legal Z)
   (lo:∀ j,h.d.get a j≤Z j) (hi:∀ j,Z j≤h.n.get a j):
   Film h a:=
 ⟨fun j=>⟨Z j,lo j,hi j⟩,legal_fun fun _ _ j=>l.map j⟩
theorem legal_showFrames:Legal (@showFrames r h):=
 legal_fun fun _ _ _=>plot_fun fun _ _ _ z=>plot_fun fun _ d _ _=>plot_fun fun _ t _ _=>plot_fun fun _ e _ _=>
 ((z.reindex d).reindex t).reindex e
variable {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire}
private theorem lw45 (hA:Legal A):Legal (fun i=>core (A i)):=
 legal_fun fun _ _ i=>legal_core.map (hA.map i)
private theorem lf45 {U:∀ i,Film h (A i)} (hA:Legal A) (hU:Legal U) (j:h.J):
 Legal (fun i=>(U i).frame j):=
 legal_fun fun _ _ i=>((legal_frame.map (hA.map i)).app (hU.map i)).app (legal_auto j).plot
open Classical in
def pi (U:∀ i,Film h (A i)):Film h (Knobs.pi A):=
 if k:Legal A∧Legal U then
  showFrames (fun j=>Zone.pi (fun i=>(U i).frame j))
   (by
    refine legal_fun fun _ _ j=>?_
    exact (((Zone.legal_pi.app (legal_auto I)).app
     (show Legal (inferInstance:r.G.Small I) from fun _=>plot_proof fun _=>(inferInstance:r.G.Small I))).app
     (lw45 k.1)).map (plot_fun fun _ t _ i=>((legal_frame.map (k.1.map i)).app (k.2.map i)).app (j.reindex t)))
   (by
    rcases k with ⟨hA,hU⟩
    intro j;rw [h.d.pi j hA]
    exact Zone.pi_mono (fun i=>(U i).lo j) (lw45 hA) (lf45 hA hU j))
   (by
    rcases k with ⟨hA,hU⟩
    intro j;rw [h.n.pi j hA]
    exact Zone.pi_mono (fun i=>(U i).hi j) (lw45 hA)
     (legal_fun fun _ _ i=>(h.n.legal_get.map (hA.map i)).app (legal_auto j).plot))
 else ⊥
private theorem pl45 {P:Probe} {a:P→ r.sig.Wire} {U:∀ i,Film h (a i)}
 (u:Plot (fun i j=>(U i).frame j)):Plot U:=u
theorem legal_pi:Legal (@pi r h):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ d m _=>plot_fun fun _ t _ q=>plot_fun fun _ e _ u=>?_
 have a:=q.reindex e
 simp only [pi,dite_eq_left (And.intro (a.legal _) (u.legal _))]
 refine pl45 (plot_fun fun _ l _ j=>?_)
 have i:=(((p.reindex d).reindex t).reindex e).reindex l
 have b:=a.reindex l
 have c:=u.reindex l
 exact (((Zone.legal_pi.map i).app (plot_proof fun x=>(m (t (e (l x)))).mono r.le)).app
  (plot_fun fun _ s _ y=>legal_core.map ((b.reindex s).app y))).app
  (plot_fun fun _ s _ y=>((legal_frame.map ((b.reindex s).app y)).app
   ((c.reindex s).app y)).app (j.reindex s))
variable {U:∀ i,Film h (A i)}
theorem frame_pi (hA:Legal A) (hU:Legal U) (j):
  (pi U).frame j=Zone.pi (fun i=>(U i).frame j):=by
 rw [pi,dite_eq_left ⟨hA,hU⟩]
 rfl
theorem pi_bot (hA:Legal A):
  pi (fun i=>(⊥:Film h (A i)))=⊥:=by
 apply byFrame
 intro j
 rw [frame_pi hA (legal_fun fun _ _ i=>legal_bot.map (hA.map i)),frame_bot]
 exact (h.d.pi j hA).symm
theorem still_pi_mem (hA:Legal A) (hU:Legal U) (j) (x:(h.room (Knobs.pi A) j).El ⊤):
  (((pi U).still j).contains x)↔ ∀i,(((U i).still j).contains (h.step (Knobs.eval A i) j x)):=by
 induction x using El.ind with | view p hp=>
 simp only [Hall.step_view,Sub.view_mem,up_eval hA]
 change (((pi U).frame j).contains p)↔
  ∀i,(((U i).frame j).contains (h.B.act (Knobs.eval (fun k=>core (A k)) i) p))
 rw [frame_pi hA hU]
 exact Zone.mem_pi (lw45 hA) (lf45 hA hU j)
theorem lm45 (hA:Legal A) (hU:Legal U):
 Legal (fun i=>(h.shift (Knobs.eval A i)).preimage (U i).montage):=by
 have E:=((Knobs.Coherent.legal_eval.app (legal_auto I)).app
  (show Legal (arLow (r:=r) (I:=I)) from fun _=>plot_proof fun _=>arLow (r:=r) (I:=I))).app hA
 refine legal_fun fun _ _ i=>?_
 have a:=hA.map i
 have c:=legal_auto (Knobs.pi A)
 have f:=((h.legal_shift.app c).map a).app (E.map i)
 exact (((Hom.legal_preimage.app (h.legal_box.app c)).map (h.legal_box.map a)).app f).app
  ((legal_montage.map a).app (hU.map i))
theorem montage_pi (hA:Legal A) (hU:Legal U):
  (pi U).montage=
   (OAI.NumberTheory.RankCircuits.HX.Obj.Sub.meet (fun i=>(h.shift (Knobs.eval A i)).preimage (U i).montage)):=by
 apply Sub.ext;intro x
 rw [mem_montage,Sub.mem_meet (lm45 hA hU)]
 simp only [still_pi_mem hA hU,Hom.mem_preimage,mem_montage,Hall.eval_shift]
 exact forall_comm
end Film
namespace Hall
variable (h:Hall r) {s:Obs r.G} {I:NSA.Obj.{0}}
 [r.L.Small I] [s.q.Small I] {A:I→ r.sig.Wire}
theorem mem_pi {U:∀ i,Film h (A i)} (hA:Legal A) (hU:Legal U)
  (x:(h.box (Knobs.pi A)).El s):
  (((Film.pi U).montage).contains x)↔ ∀i,(((U i).montage).contains (h.shift (Knobs.eval A i) x)):=by
 rw [Film.montage_pi hA hU,Sub.mem_meet (Film.lm45 hA hU)];simp only [Hom.mem_preimage]
theorem joint (hA:Legal A) (x y:(h.box (Knobs.pi A)).El s)
  (e:∀ i,h.shift (Knobs.eval A i) x=h.shift (Knobs.eval A i) y):
  x=y:=by
 have:(((Film.pi (fun i=>(⊥:Film h (A i)))).montage).contains (x-y)):=
  (h.mem_pi hA (legal_fun fun _ _ i=>Film.legal_bot.map (hA.map i)) _).mpr fun i=>by simp [e]
 simpa [Film.pi_bot hA,sub_eq_zero] using this
def tuple (x:∀ i,(h.box (A i)).El s):(h.box (Knobs.pi A)).El s:=
 El.sum (fun i=>h.shift (Knobs.single A i) (x i))
theorem legal_tuple:
   Legal (fun I [r.L.Small I] [s.q.Small I]=>
    @tuple r h s I inferInstance):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ d m _=>plot_fun fun _ t _ y=>
  plot_fun fun _ e _ q=>plot_fun fun _ l _ x=>?_
 have i:=(((p.reindex d).reindex t).reindex e).reindex l
 have a:=q.reindex l
 have ar:=plot_proof fun j=>@Sig.arity _ r.sig _ (m (t (e (l j))))
 have c:=((Knobs.Coherent.legal_pi.map i).app ar).app a
 have f:=((Knobs.Coherent.legal_single.map i).app ar).app a
 refine (((El.legal_sum.map (h.legal_box.map c)).app i).app ((y.reindex e).reindex l)).app ?_
 refine plot_fun fun _ v _ j=>?_
 have b:=(a.reindex v).app j
 have k:=c.reindex v
 have w:=((h.legal_shift.map b).app k).app ((f.reindex v).app j)
 exact (((Hom.legal_apply.map (h.legal_box.map b)).app (h.legal_box.map k)).app w).app ((x.reindex v).app j)
theorem tuple_get (hA:Legal A) {x:∀ i,(h.box (A i)).El s} (hx:Legal x) (i:I):
   h.shift (Knobs.eval A i) (h.tuple x)=x i:=by
 have E:=((Knobs.Coherent.legal_single.app (legal_auto I)).app
   (show Legal (arLow (r:=r) (I:=I)) from fun _=>plot_proof fun _=>arLow (r:=r) (I:=I))).app hA
 have L:Legal (fun j=>h.shift (Knobs.single A j) (x j)):=by
   refine legal_fun fun _ _ j=>?_
   have a:=hA.map j
   have c:=legal_auto (Knobs.pi A)
   have f:=((h.legal_shift.map a).app c.plot).app (E.map j)
   exact (((Hom.legal_apply.map (h.legal_box.map a)).app (h.legal_box.app c).plot).app f).app (hx.map j)
 rw [tuple,Hom.apply_sum (h.shift (Knobs.eval A i)) L,El.sum_eq_single i]
 · rw [←Hom.comp_apply, ←shift_comp,Knobs.Coherent.eval_single_self hA]
   simp
 · intro j ne
   rw [←Hom.comp_apply, ←shift_comp,
    Knobs.Coherent.eval_single_of_ne (Ne.symm ne) hA]
   simp
end Hall
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
set_option synthInstance.maxSize 2048 in
class Sized (h:Hall r) (t:Tune r.G r.L):Prop where
 fits (a:r.sig.Wire):t.Fits (h.box a).dim
namespace Film
set_option synthInstance.maxSize 2048 in
def len (U:Film h a) (t:Tune r.G r.L):r.L.R:=
 t.score U.montage.dim
set_option synthInstance.maxSize 2048 in
def Same (t:Tune r.G r.L) (U V:Film h a):Prop:=
 EqAt (t.zoom ⊤) U.montage V.montage
variable {U V W:Film h a}
set_option synthInstance.maxSize 2048 in
@[simp] theorem Same.refl:U.Same t U:=EqAt.refl _
set_option synthInstance.maxSize 2048 in
theorem Same.symm (e:U.Same t V):V.Same t U:=EqAt.symm e
set_option synthInstance.maxSize 2048 in
theorem Same.trans (e:U.Same t V) (f:V.Same t W):U.Same t W:=EqAt.trans e f
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
theorem fits_dim (U:Film h a):t.Fits U.montage.dim:=
 (Sized.fits (h:=h) (t:=t) a).of_le U.montage.dim_nonneg (Sub.dim_mono le_top)
set_option synthInstance.maxSize 2048 in
theorem span_dim (U:Film h a):t.Span U.montage.dim (U.len t):=U.fits_dim.span
set_option synthInstance.maxSize 2048 in
theorem legal_len:Legal (fun a (U:Film h a)=>U.len t):=by
 apply legal_fun;intro p₁ a₁ ha₁;apply plot_fun;intro P r₂ U hU;let a:=fun t:P=>a₁ (r₂ t);have ha:=ha₁.reindex r₂
 apply plot_iff_legal.mpr
 exact Tune.legal_score
  (plot_iff_legal.mp ((Sub.legal_dim.map (h.legal_box.map ha)).app ((legal_montage.map ha).app hU))) (fun i=>(U i).fits_dim)
theorem span_leak (U V:Film h a):
  t.Span (U.montage.leak V.montage) (U.len t-(U⊓V).len t):=by
 unfold Sub.leak
 rw [←montage_inf]
 exact U.span_dim.sub (U⊓V).span_dim
theorem incl_iff (U V:Film h a) (s:Obs r.L):
  LeAt (t.zoom s) U.montage V.montage↔s.Vanish (U.len t-(U⊓V).len t):=
 Sub.leAt_iff_vanish.trans ((U.span_leak V).vanish s)
theorem incl_top:
  LeAt (t.zoom ⊤) U.montage V.montage↔U.len t=(U⊓V).len t:=by
 rw [incl_iff,vanish_top,sub_eq_zero]
set_option synthInstance.maxSize 2048 in
theorem len_mono (e:LeAt (t.zoom ⊤) U.montage V.montage):U.len t≤V.len t:=by
 rw [incl_top.mp e]
 apply (U⊓V).span_dim.le V.span_dim
 rw [montage_inf]
 exact Sub.dim_mono inf_le_right
set_option synthInstance.maxSize 2048 in
theorem Same.len (e:U.Same t V):U.len t=V.len t:=
 le_antisymm (len_mono e.1) (len_mono e.2)
set_option synthInstance.maxSize 2048 in
theorem detect (e:LeAt (t.zoom ⊤) U.montage V.montage) (s:Obs r.L):
  LeAt (t.zoom s) V.montage U.montage↔s.Vanish (V.len t-U.len t):=by
 have q:V⊓U=U⊓V:=by apply byFrame;simp [inf_comm]
 rw [incl_iff,q,←incl_top.mp e]
set_option synthInstance.maxSize 2048 in
theorem specialize (e:LeAt (t.zoom ⊤) U.montage V.montage) (s:Obs r.L):
  LeAt (t.zoom s) U.montage V.montage:=by
 rw [incl_iff,incl_top.mp e,sub_self]
 rw [s.vanish_iff,zero_div]
 exact s.q.tiny_zero
set_option synthInstance.maxSize 2048 in
theorem Same.mem (e:U.Same t V) {s:Obs r.L} (x:(h.box a).El (t.zoom s)):
   ((U.montage).contains x)↔((V.montage).contains x):=
 ⟨fun hx=>specialize e.1 s hx,fun hx=>specialize e.2 s hx⟩
theorem rank (U:Film h a) (f:r.sig.Arr a b):
  (U.ker f).len t+(U.image f).len t=U.len t:=by
 apply ((U.ker f).span_dim.add (U.image f).span_dim).eq U.span_dim
 rw [montage_ker,montage_image,Hom.dim_inf_ker_add_image]
omit [Sized h t] in
theorem same_of_mem
   (e: ∀x:(h.box a).El (t.zoom ⊤),((U.montage).contains x)↔((V.montage).contains x)):
   U.Same t V:=
 ⟨fun x=>(e x).mp,fun x=>(e x).mpr⟩
set_option synthInstance.maxSize 2048 in
theorem Same.image (e:U.Same t V) (f:r.sig.Arr a b):
  (U.image f).Same t (V.image f):=
 same_of_mem (by simp [Hom.mem_image,e.mem])
set_option synthInstance.maxSize 2048 in
theorem Same.ker (e:U.Same t V) (f:r.sig.Arr a b):
  (U.ker f).Same t (V.ker f):=
 same_of_mem (by simp [e.mem])
set_option synthInstance.maxSize 2048 in
theorem Same.prod (e:U.Same t V) {X Y:Film h b} (k:X.Same t Y):
  (U.prod X).Same t (V.prod Y):=
 same_of_mem (by simp [e.mem,k.mem])
set_option synthInstance.maxSize 2048 in
theorem Same.pi {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire}
  {U V: ∀i,Film h (A i)} (hA:Legal A) (hU:Legal U) (hV:Legal V)
  (e: ∀i,(U i).Same t (V i)):
  (pi U).Same t (pi V):=by
 have:(t.zoom ⊤).q.Small I:=inferInstanceAs (r.L.Small I)
 refine same_of_mem fun x=> ?_
 rw [h.mem_pi hA hU,h.mem_pi hA hV]
 exact forall_congr' fun i=>(e i).mem _
end Film
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
set_option synthInstance.maxSize 2048 in
def Rush (q:Compiler h.B) (d:h.J→(fixed ℝ))
  {I:NSA.Obj.{3}} {A:I→ r.sig.Wire} (U: ∀i,Film h (A i)):Prop:=
 ∀ ⦃K:NSA.Obj.{3}⦄ (u:K→I),IsInternal u→
  ∀j:K→h.J,IsInternal j→
    q.Fast (fun k=>d (j k)) (fun k=>(U (u k)).frame (j k))
namespace Rush
variable {q:Compiler h.B} {d e:h.J→(fixed ℝ)}
variable {I:NSA.Obj.{3}}
section
variable {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}
set_option synthInstance.maxSize 2048 in
theorem pull (hU:Rush q d U) {K:NSA.Obj.{3}} (u:K→I) (hu:IsInternal u):
  Rush q d (fun k=>U (u k)):=
 fun _ _ hv=>hU _ (hu.comp hv)
set_option synthInstance.maxSize 2048 in
theorem relax (hU:Rush q d U) (le: ∀j,d j≤e j):Rush q e U:=
 fun _ u hu j hj=>(hU u hu j hj).relax (fun _=>le _)
set_option synthInstance.maxSize 2048 in
theorem legal (hU:Rush q d U) (hA:Legal A):Legal U:=by
 suffices Legal (fun i j=>(U i).still j) from
  legal_fun fun K u hu=>this.map hu
 apply legal_fun;intro p₁ u₁ hu₁;apply plot_fun;intro K r₂ j hj;let u:=fun t:K=>u₁ (r₂ t);have hu:=hu₁.reindex r₂
 exact plot_iff_legal.mpr ((hU u hu.internal j hj.internal).legal (plot_iff_legal.mp (legal_core.map (hA.map hu))))
end
private theorem core54 {P:Probe} {A:P→ r.sig.Wire} (e:Legal A):Legal (fun p=>core (A p)):=
 legal_fun fun _ _ w=>legal_core.map (e.map w)
variable {P:Probe} (g:I→P)
section
variable (A B:P→ r.sig.Wire) {U: ∀i,Film h (A (g i))}
theorem product {V: ∀i,Film h (B (g i))}
  (hU:Rush q d U) (hV:Rush q d V)
  (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]) (hB:Legal B:=by solve_by_elim [legal_auto]):
  Rush q (fun j=>d j+4) (fun i=>(U i).prod (V i)):=by
 intro K u hu j hj
 simp only [Film.frame_prod]
 dsimp only [core_prod]
 exact (hU u hu j hj).product (fun k=>g (u k))
  (fun p=>core (A p)) (fun p=>core (B p)) (hV u hu j hj) (hg.comp hu) (core54 hA) (core54 hB)
theorem inf {V: ∀i,Film h (A (g i))}
  (hU:Rush q d U) (hV:Rush q d V)
  (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]):
  Rush q (fun j=>d j+12) (fun i=>U i⊓V i):=
 fun _ u hu j hj=>(hU u hu j hj).inf _ (fun p=>core (A p)) (hV u hu j hj) (hg.comp hu) (core54 hA)
theorem io (f: ∀p,r.sig.Arr (A p) (B p))
   (hU:Rush q d U) (low:Rush q d (fun p=>(⊥:Film h (B p))))
   (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]) (hB:Legal B:=by solve_by_elim [legal_auto])
   (hf:Legal f:=by solve_by_elim [legal_auto]):
   Rush q (fun j=>d j+12) (fun i=>(U i).image (f (g i)))∧
   Rush q (fun j=>d j+12) (fun i=>(U i).ker (f (g i))):=by
 constructor
 · intro K u hu j hj
   simp only [Film.frame_image]
   have n:=(hU u hu j hj).image _ (fun p=>core (A p)) (fun p=>core (B p))
    (fun p=>up (f p)) (hg.comp hu) (core54 hA) (core54 hB)
    (legal_fun fun _ _ w=>((legal_up.map (hA.map w)).app (hB.map w)).app (hf.map w))
   exact (n.sup _ (fun p=>core (B p))
    ((low _ (hg.comp hu) j hj).relax (by intro;linarith))
    (hg.comp hu) (core54 hB)).relax (by intro;linarith)
 · intro K u hu j hj
   simp only [Film.frame_ker]
   exact (hU u hu j hj).whereIn _ (fun p=>core (A p)) (fun p=>core (B p))
    (fun p=>up (f p)) (low _ (hg.comp hu) j hj) (hg.comp hu) (core54 hA) (core54 hB)
    (legal_fun fun _ _ w=>((legal_up.map (hA.map w)).app (hB.map w)).app (hf.map w))
end
set_option synthInstance.maxSize 2048 in
theorem montage (A:P→ r.sig.Wire) {U: ∀i,Film h (A (g i))}
  (hU:Rush q d U) (hg:IsInternal g)
  (D:(fixed ℝ)) (pos:0≤D) (le: ∀j,d j≤D) (hA:Legal A:=by solve_by_elim [legal_auto]):
  q.Fast (fun _=>D+4) (fun i=>(U i).montage.zone):=by
 simp only [Film.montage_zone]
 exact q.fast_pi g (fun p (_:h.J)=>core (A p)) _ (fun _=>pos)
  (fun u hu j hj=>(hU u hu j hj.internal).relax (fun _=>le _)) hg
  (legal_fun fun _ _ _=>(legal_auto h.J).plot)
  (legal_fun fun _ _ w=>plot_fun fun _ s _ _=>((core54 hA).map w).reindex s)
set_option synthInstance.maxSize 2048 in
theorem pi {D:P→NSA.Obj.{0}} [∀p,r.L.Small (D p)] (A: ∀p,D p→ r.sig.Wire)
  (U: ∀i k,Film h (A (g i) k))
  (hU: ∀{K:NSA.Obj.{3}} (u:K→I),IsInternal u→
   ∀k: ∀x,D (g (u x)),Boxed k→Rush q d (fun x=>U (u x) (k x)))
  (leg: ∀i,Legal (U i))
  (pos: ∀j,0≤d j)
  (hg:IsInternal g) (hD:Legal D:=by solve_by_elim [legal_auto]) (hA:Legal A:=by solve_by_elim [legal_auto]):
  Rush q (fun j=>d j+4) (fun i=>Film.pi (U i)):=by
 intro K u hu j hj
 have a (i):Legal (A (g i)):=hA.app (legal_auto (g i))
 simp only [Film.frame_pi (a _) (leg _)]
 dsimp only [core_pi]
 refine q.fast_pi _ (fun p k=>core (A p k)) _ (fun _=>pos _) ?_ (hg.comp hu) hD
  (legal_fun fun _ _ w=>plot_fun fun _ s _ l=>legal_core.map (((hA.map w).reindex s).app l))
 intro M v hv k hk
 exact hU _ (hu.comp hv) k hk (fun x=>x) ⟨iid M,funext fun x=>(iid_apply x).symm⟩ _ (hj.comp hv)
set_option synthInstance.maxSize 2048 in
open Filter ShelfModel Transfer GermKit in
theorem split {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}
  (p p':IPred I) (cp: ∀i,i∈ p'↔i∉ p)
  (l:Rush q d (fun x:ISub p=>U (ival x)))
  (rgt:Rush q d (fun x:ISub p'=>U (ival x))):
  Rush q d U:=by
 intro K u hu j hj
 obtain ⟨u,rfl⟩:=hu
 have half (p:IPred I) (l:Rush q d (fun x:ISub p=>U (ival x))):
   q.Fast (fun x:ISub (icomp p u)=>d (j (ival x)))
    (fun x=>(U (u (ival x))).frame (j (ival x))):=by
  obtain ⟨j0,_,_,hk,hi⟩:=pair_rep_hy K I
  obtain ⟨d0,_,hp⟩:=(rep_arr hi (rep_std j0 Prop)).exists_rep p
  obtain ⟨e,F,hf⟩:=((rep_arr hk hi).reidx d0).exists_rep u
  have a:=(hk.reidx d0).reidx e
  have b:=(hi.reidx d0).reidx e
  have c:=hp.reidx e
  have y:=rep_icomp a b (rep_std e.stage Prop) c hf
  have m:=rep_isubtype a y
  have n:=rep_isubtype b c
  obtain ⟨v,f⟩:=(rep_arr m n).exists_represented (fun i x=>⟨F i x.val,x.property⟩)
  have hv (x):ival (v x)=u (ival x):=by
   obtain ⟨w,_,z⟩:=m.exists_rep x
   apply ((rep_ival (b.reidx w) (c.reidx w) (rep_ieval (m.reidx w) (n.reidx w)
    (f.reidx w) z)).eq_iff (rep_ieval (a.reidx w) (b.reidx w) (hf.reidx w)
    (rep_ival (a.reidx w) (y.reidx w) z))).mpr
   exact Eventually.of_forall fun _=>rfl
  have iv:IsInternal (fun x:ISub (icomp p u)=>ival x):=by
   obtain ⟨w,hw⟩:=(rep_arr m a).exists_represented (fun _ x=>x.val)
   refine ⟨w,funext fun x=>?_⟩
   obtain ⟨l,_,z⟩:=m.exists_rep x
   apply ((rep_ival (a.reidx l) (y.reidx l) z).eq_iff
    (rep_ieval (m.reidx l) (a.reidx l) (hw.reidx l) z)).mpr
   exact Eventually.of_forall fun _=>rfl
  let Goal (i:ISub (icomp p u)→I):=q.Fast (fun x=>d (j (ival x)))
   (fun x=>(U (i x)).frame (j (ival x)))
  change Goal (fun x=>u (ival x))
  rw [←funext hv]
  exact l _ (isInternal_arr v) _ (hj.comp iv)
 exact q.split (icomp p u) (icomp p' u)
  (by
   intro i
   change Truth (icomp p' u i)↔ ¬Truth (icomp p u i)
   rw [icomp_apply,icomp_apply]
   exact cp _) (half _ l) (half _ rgt)
end Rush
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
set_option synthInstance.maxSize 2048 in
structure Playbill (h:Hall r) (t:Tune r.G r.L) where
 OK: ∀{a:r.sig.Wire},Film h a→Prop
 sat {a':r.sig.Wire} {U V:Film h a'}:U.Same t V→OK U→OK V
 bot {a':r.sig.Wire}:OK (⊥:Film h a')
 top {a':r.sig.Wire}:OK (⊤:Film h a')
 image {x y} {U:Film h x} (f:r.sig.Arr x y):OK U→OK (U.image f)
 ker {x y} {U:Film h x} (f:r.sig.Arr x y):OK U→OK (U.ker f)
 prod {x y} {U:Film h x} {V:Film h y}:OK U→OK V→OK (U.prod V)
 pi {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}:
  Legal A→Legal U→(∀i,OK (U i))→OK (Film.pi U)
 Stock: ∀{I:NSA.Obj.{3}} {A:I→ r.sig.Wire},(∀i,Film h (A i))→Prop
set_option synthInstance.maxSize 2048 in
abbrev Hall.seat (h:Hall r) (t:Tune r.G r.L) (s:Obs r.L) (a:r.sig.Wire):=
 (h.box a).El (t.zoom s)
set_option synthInstance.maxSize 2048 in
def Film.seen (U:Film h a) (t:Tune r.G r.L) (s:Obs r.L):
  AddSubgroup (h.seat t s a):={
 carrier:={x | ((U.montage).contains x)},add_mem':=U.montage.add_mem
 zero_mem':=U.montage.zero_mem
 neg_mem':=U.montage.neg_mem }
set_option synthInstance.maxSize 2048 in
structure Slide (p:Playbill h t) (a:r.sig.Wire):Type 1 where
 repr: ∀s,AddSubgroup (h.seat t s a)
 length:r.L.R
 source: ∃U:Film h a,p.OK U∧repr=U.seen t∧length=U.len t
set_option synthInstance.maxSize 2048 in
theorem Slide.ext {p:Playbill h t} {x y:Slide p a}
  (h0:x.repr=y.repr) (h1:x.length=y.length):x=y:=by
 cases x
 cases y
 cases h0
 cases h1
 rfl
variable {p:Playbill h t}
set_option synthInstance.maxSize 2048 in
structure Plays (U:Film h a) (u:Slide p a):Prop where
 repr:u.repr=U.seen t
 size:u.length=U.len t
set_option synthInstance.maxSize 2048 in
def Slide.out (u:Slide p a):Film h a:=u.source.choose
set_option synthInstance.maxSize 2048 in
theorem Slide.play (u:Slide p a):Plays u.out u:=
 ⟨u.source.choose_spec.2.1,u.source.choose_spec.2.2⟩
set_option synthInstance.maxSize 2048 in
theorem Slide.out_ok (u:Slide p a):p.OK u.out:=
 u.source.choose_spec.1
set_option synthInstance.maxSize 2048 in
instance:Law (Slide p a) h.filmSpace.witness:=
 Law.present Plays
set_option synthInstance.maxSize 2048 in
instance:AllLegal (Slide p a):=
 ⟨fun u=>legal_present (legal_all u.out) u.play⟩
set_option synthInstance.maxSize 2048 in
theorem Plays.plot {I:Probe} {A:I→ r.sig.Wire} {u: ∀i,Slide p (A i)}:
  Plot u↔ ∃U: ∀i,Film h (A i),Plot U∧ ∀i,Plays (U i) (u i):=
 plot_present _ u
set_option synthInstance.maxSize 2048 in
theorem Plays.legal {I:NSA.Obj} [Testable I] {A:I→ r.sig.Wire} {u: ∀i,Slide p (A i)}:
  Legal u↔ ∃U: ∀i,Film h (A i),Legal U∧ ∀i,Plays (U i) (u i):=
 legal_family_present_iff _ u
set_option synthInstance.maxSize 2048 in
def Playbill.cast (p:Playbill h t) (U:Film h a) (ok:p.OK U):Slide p a:=
 ⟨_,_,U,ok,rfl,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Playbill.plays (p:Playbill h t) (U:Film h a) (ok:p.OK U):
   Plays U (p.cast U ok):=
 ⟨rfl,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Playbill.legal_cast (p:Playbill h t):Legal (fun a=>p.cast (a:=a)):=by
 apply legal_fun;intro p₁ a₁ ha₁;apply plot_fun;intro p₂ r₂ U₂ hU₂;let a₂:=fun t:p₂=>a₁ (r₂ t);have ha₂:=ha₁.reindex r₂;apply plot_fun;intro P r₃ ok hok;let a:=fun t:P=>a₂ (r₃ t);have ha:=ha₂.reindex r₃;let U:=fun t:P=>U₂ (r₃ t);have hU:=hU₂.reindex r₃
 exact Plays.plot.mpr ⟨_,hU,fun _=>p.plays ..⟩
namespace Plays
variable {U V:Film h a} {u v:Slide p a}
set_option synthInstance.maxSize 2048 in
theorem watch (e:Plays U u) {s} (x:h.seat t s a):
  x∈u.repr s↔((U.montage).contains x):=by
 rw [e.repr];rfl
set_option synthInstance.maxSize 2048 in
theorem eq (e:Plays U u) (k:Plays U v):u=v:=
 Slide.ext (e.repr.trans k.repr.symm) (e.size.trans k.size.symm)
set_option synthInstance.maxSize 2048 in
theorem incl (e:Plays U u) (k:Plays V v) (s):
  u.repr s≤v.repr s↔LeAt (t.zoom s) U.montage V.montage:=by
 rw [e.repr,k.repr];rfl
set_option synthInstance.maxSize 2048 in
theorem same_of (e:Plays U u) (k:Plays V v) (h:u.repr ⊤ =v.repr ⊤):
   U.Same t V:=
 ⟨(e.incl k _).mp h.le,(k.incl e _).mp h.ge⟩
set_option synthInstance.maxSize 2048 in
theorem same (e:Plays U u) (k:Plays V u):U.Same t V:=
 e.same_of k rfl
set_option synthInstance.maxSize 2048 in
theorem ok (e:Plays U u):p.OK U:=p.sat (u.play.same e) u.out_ok
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
theorem of_same (e:Plays U u) (k:U.Same t V):Plays V u:=
 ⟨funext fun _=>SetLike.ext fun x=>(e.watch x).trans (k.mem x),
   e.size.trans k.len⟩
set_option synthInstance.maxSize 2048 in
theorem equate (e:Plays U u) (k:Plays V v):u=v↔U.Same t V:=
 ⟨fun h=>e.same_of k (by rw [h]),fun g=>(e.of_same g).eq k⟩
end Plays
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
theorem Slide.by_top (u v:Slide p a) (e:u.repr ⊤ =v.repr ⊤):u=v:=
 (u.play.equate v.play).mpr (u.play.same_of v.play e)
set_option synthInstance.maxSize 2048 in
theorem Slide.legal_length:Legal (@length r h t p):=by
 apply legal_fun;intro p₁ a₁ ha₁;apply plot_fun;intro P r₂ u hu;let a:=fun t:P=>a₁ (r₂ t);have ha:=ha₁.reindex r₂
 obtain ⟨U,hU,e⟩:=Plays.plot.mp hu
 simp only [(e _).size]
 exact (Film.legal_len.map ha).app hU
end OAI.NumberTheory.EllipticRank.Low
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ:Type w₁) where
 data:Env Γ
 holds:(j:Stage)→(Sample→Γ)→Prop
 valid: ∃j s,Models j data s∧holds j s
 move: ∀{j s},holds j s→ ∀r:Reidx j,holds r.stage (fun i=>s (r i))
private abbrev wdBase:CapturePack Unit where
 data:=empty
 holds _ _:=True
 valid:=⟨.first,_,models_empty,trivial⟩
 move _ _:=trivial
private abbrev wdPush {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Type w₂)
  {I:Obj.{w₂}} (x:I)
  (hr: ∀j s,b.holds j s→Rep j I (fun i=>F (s i)):=by
    intro j s h
    casesm*_∧_
    solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]):
  CapturePack (Sigma F) where
 data:=push _ F _ b.data x
 holds j u:=b.holds j (fun i=>(u i).1)∧Rep j x (fun i=>(u i).2)
 valid:=by
  obtain ⟨j,s,m,h⟩:=b.valid
  obtain ⟨r,y,k⟩:=(hr j s h).exists_rep x
  exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
 move h r:=⟨b.move h.1 r,h.2.reidx r⟩
private abbrev wdProof {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Prop)
  {p:Prop} (x:p)
  (hr: ∀j s,b.holds j s→Tr j p (fun i=>F (s i)):=by
    intro j s h
    casesm*_∧_
    solve_by_elim (maxDepth:=32) [tr_readProp,tr_nonempty,tr_not,rep_std,rep_readType,models_push,models_empty,rep_read]):
  CapturePack (Subtype F) where
 data:=assumeProof _ F _ b.data x
 holds j u:=b.holds j (fun i=>(u i).1)
 valid:=by
  obtain ⟨j,s,m,h⟩:=b.valid
  obtain ⟨r,_,k⟩:=reindex_of_eventually ((hr j s h).mp x)
  exact ⟨_,_,models_assumeProof Γ F p b.data x _ k (m.reidx r),b.move h r⟩
 move h r:=b.move h r
private abbrev wdRead {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Type w₂)
 (f: ∀u,F u) {I:Obj.{w₂}}
 (hr: ∀j s,b.holds j s→Rep j I (fun i=>F (s i)):=by
  intro j s h
  casesm*_∧_
  solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]):
 I:=read _ F f b.data I (by
  obtain ⟨j,s,m,h⟩:=b.valid
  exact fits _ _ _ _ _ _ m (hr j s h))
end
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdPoint {p:Prop}
  (s:{q:Sample→Prop // Tr .first p q}:=by
   refine ⟨?_,?r⟩
   case r=>
    solve_by_elim (maxDepth:=48) [tr_eq,tr_and,tr_or,tr_not,tr_arrow,tr_iff,
     tr_fact,tr_all,tr_ex,tr_nonempty,tr_std,tr_readProp,rep_read,rep_readType,
     models_push,models_assumeProof,models_empty,rep_std,Rep.reidx])
  (h: ∀i,s.val i):p:=
 Transfer.finish p _ s.property h
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally
abbrev Rule (α:Type*):=Weights→(Pin→α)→α→Prop
variable {α β:Type*} {S T:Space} [Law α S] [Law β T]
variable {r:Rule α} {x:α} {c:(fixed ℝ)}
structure Subharmonic (r:Rule α) (A:α→Prop)
  {g:Scale} (f:α→ g.R) (ε:g.R):Prop where
 legal:Legal (fun x:Subtype A=>f x.val)
 nonneg:0≤ε
 step (w:Weights) (u:Pin→α) (v:α):(∀p,A (u p))→A v→ r w u v→
  f v≤w.E (fun p=>f (u p))+ε
def Certificate (r:Rule α) (x:α) (c:(fixed ℝ)) (A:α→Prop):=
 ∀{g:Scale},g.Mod c→ ∀{f ε},Subharmonic r A (g:=g) f ε→
  ∀{y},A y→f y≤f x+g.res c*ε
def Reach (r:Rule α) (x:α) (c:(fixed ℝ)) (y:α):Prop:=
 0≤c∧ ∃A:α→Prop,A y∧Certificate r x c A
variable {g:Scale} {f:α→ g.R} {ε:g.R}
theorem Subharmonic.pull {s:Rule β} {A:α→Prop} {B:β→Prop}
  (hf:Subharmonic r A f ε)
  (h:β→α)
  (l:Legal (fun x:Subtype B=>h x.val))
  (m: ∀x,B x→A (h x))
  (step: ∀w u v,(∀p,B (u p))→B v→s w u v→ r w (fun p=>h (u p)) (h v)):
  Subharmonic s B (fun x=>f (h x)) ε where
 legal:=by
  let h' (x:Subtype B):Subtype A:=⟨h x.val,m x.val x.property⟩
  have lh' :Legal h' :=by
   change Legal (fun x:Subtype B=>(⟨h x.val,m _ x.property⟩:Subtype A))
   exact legal_fun fun _ _ hx=>l.map hx
  exact legal_fun fun _ _ hx=>hf.legal.map (lh'.map hx)
 nonneg:=hf.nonneg
 step w u v hu hv hs:=
  hf.step w (fun p=>h (u p)) (h v) (fun p=>m _ (hu p)) (m _ hv) (step w u v hu hv hs)
theorem Subharmonic.restrict {A B:α→Prop} (h:Subharmonic r A f ε)
  (m: ∀x,B x→A x):Subharmonic r B f ε:=
 h.pull id (legal_fun fun _ _ hx=>hx) m (fun _ _ _ _ _=>id)
namespace Reach
variable {y:α}
theorem nonneg (h:Reach r x c y):0≤c:=h.1
theorem bound (h:Reach r x c y) (m:g.Mod c)
  (sub:Subharmonic r (Reach r x c) f ε):
  f y≤f x+g.res c*ε:=by
 rcases h with ⟨p,A,hy,ha⟩
 exact ha m (sub.restrict (fun _ hz=>⟨p,A,hz,ha⟩)) hy
theorem principle (h:Reach r x c y) (m:g.Mod c)
  (f:α→ g.R) (l:Legal (fun x:Subtype (Reach r x c)=>f x.val))
  (step: ∀w u v,(∀p,Reach r x c (u p))→Reach r x c v→ r w u v→
    f v≤w.E (fun p=>f (u p))):
  f y≤f x:=by
 have s:Subharmonic r (Reach r x c) f 0:=
  ⟨l,le_rfl,fun w u v a b d=>by simpa using step w u v a b d⟩
 simpa using h.bound m s
theorem self (r:Rule α) (x:α):Reach r x 0 x:=by
 refine ⟨le_rfl,(· =x),rfl,?_⟩
 intro _ _ f ε _ y hy
 subst y
 simp
theorem mono (h:Reach r x c y) {d} (e:c≤d):Reach r x d y:=by
 have p:=h.nonneg
 refine ⟨p.trans e,Reach r x c,h,?_⟩
 intro k m f ε hf z hz
 have mc:=Scale.Mod.of_between m p e
 have t:=(Scale.res_le_iff mc m).mpr (Growth.AlmostLE.of_le e)
 exact (hz.bound mc hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right t hf.nonneg))
set_option maxHeartbeats 500000 in
theorem map (h:Reach r x c y) {s:Rule β} (f:α→β)
  (l:Legal (fun z:Subtype (Reach r x c)=>f z.val))
  (step: ∀w u v,(∀p,Reach r x c (u p))→Reach r x c v→ r w u v→
   s w (fun p=>f (u p)) (f v)):
  Reach s (f x) c (f y):=by
 refine ⟨h.nonneg,(fun b=> ∃z,Reach r x c z∧b=f z),⟨_,h,rfl⟩,?_⟩
 intro k m F ε hF b hb
 obtain ⟨z,t,rfl⟩:=hb
 exact t.bound (g:=k) (f:=fun i=>F (f i)) (ε:=ε) m
  (hF.pull (B:=Reach r x c) f l (fun _ a=>⟨_,a,rfl⟩) step)
theorem weaken (h:Reach r x c y) {s:Rule α}
  (step: ∀w u v,r w u v→s w u v):
  Reach s x c y:=
 h.map (fun z=>z) (legal_fun fun _ _ hx=>hx) (fun w u v _ _=>step w u v)
theorem trans {d z} (h:Reach r x c y) (j:Reach r y d z):
  Reach r x (c+d) z:=by
 refine ⟨add_nonneg h.nonneg j.nonneg,
  (fun a=>Reach r x c a∨Reach r y d a),Or.inr j,?_⟩
 intro k m F ε s a ha
 have p:=h.nonneg
 have q:=j.nonneg
 have mc:=Scale.Mod.of_between m p (le_add_of_nonneg_right q)
 have md:=Scale.Mod.of_between m q (le_add_of_nonneg_left p)
 have t₁ {b} (b' :Reach r x c b):=
  b'.bound (g:=k) mc (s.restrict (fun _=>Or.inl))
 rw [Scale.res_add mc md,add_mul, ←add_assoc]
 cases ha with
 | inl a'=>
  have nd:0≤k.res d:=by
   rw [←Scale.res_zero (G:=k)]
   exact (Scale.res_le_iff k.mod_zero md).mpr (Growth.AlmostLE.of_le q)
  exact (t₁ a').trans (le_add_of_nonneg_right (mul_nonneg nd s.nonneg))
 | inr a'=>
  exact (a'.bound md (s.restrict (fun _=>Or.inr))).trans (add_le_add (t₁ h) le_rfl)
theorem gate {u:Pin→α} (h: ∀p,Reach r x c (u p)) {w}
   (step:r w u y):
   Reach r x (c+1) y:=by
 have p:=(h .a).nonneg
 refine ⟨add_nonneg p zero_le_one,(fun a=>Reach r x c a∨a=y),Or.inr rfl,?_⟩
 intro k m F ε s a ha
 have mc:=Scale.Mod.of_between m p (le_add_of_nonneg_right zero_le_one)
 rw [Scale.res_add mc k.mod_one,Scale.res_one,add_mul,one_mul,←add_assoc]
 have t {b} (b' :Reach r x c b):=
   b'.bound (g:=k) mc (s.restrict (fun _=>Or.inl))
 rcases ha with ha|ha
 · exact (t ha).trans (le_add_of_nonneg_right s.nonneg)
 subst a
 apply (s.step w u y (fun i=> .inl (h i)) (.inr rfl) step).trans
 refine add_le_add ?_ le_rfl
 have ws:=w.res_spec k
 exact le_trans (add_le_add (add_le_add
   (mul_le_mul_of_nonneg_left (t (h .a)) ws.1)
   (mul_le_mul_of_nonneg_left (t (h .b)) ws.2.1))
   (mul_le_mul_of_nonneg_left (t (h .c)) ws.2.2.1)) (w.E_const (F x+k.res c* ε)).le
end Reach
end OAI.NumberTheory.RankCircuits.Dynamo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square
variable {E:Env}
namespace Keys
variable {J:Job E} {L:Type*} (A:Action J L) (I:Type*)
def wind:Action J (L×I) where
 go z i:=(A.go z i.1,i.2)
 color _:=()
 zero _:=by rw [A.zero]
 add _ _ _:=by rw [A.add]
 inv _ _:=rfl
theorem mat_wind (f:Board J→J.K):
  mat (wind A I) f=Pas.strand I (mat A f):=by
 classical
 rw [mat_eq,mat_eq]
 ext ⟨i,u⟩ ⟨j,v⟩
 rw [Pas.strand_apply]
 by_cases h:u=v<;> simp [Spectral.Shift.mat,wind,h]
end Keys
open NSA.Pin21
namespace Console
variable {L:Obj} (A:Console E L)
def wind (I:Obj):Console E ((NSA.ProdObj L I)):=by
 refine (im (ad (ad (ad (ad start (job E)) L) I) A) _).pick ?_
 rintro ⟨⟨⟨⟨_,J⟩,L⟩,I⟩,A⟩
 exact Keys.wind A I
set_option maxHeartbeats 1200000 in
theorem mat_wind (I:Obj) (f:Wave E):
  (A.wind I).mat f=(field E).strand I (A.mat f):=by
 refine (askM (ad (ad (ad (ad (ad start (job E)) L) I) A) f) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,J⟩,L⟩,I⟩,A⟩,f⟩
 exact Keys.mat_wind A I f
set_option maxHeartbeats 1200000 in
theorem cast_const (I:Obj) (f:Wave E):
  A.cast (iconst I f)=(field E).ditto I (A.mat f):=by
 refine (askM (ad (ad (ad (ad (ad start (job E)) L) I) A) f) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,J⟩,L⟩,I⟩,A⟩,f⟩
 rfl
end Console
variable {z:Archive}
def spool (l:Level) (A:Console z.E (Actor z.E)):Torch z where
 level:=l
 keys:=(A.wind _).wind _
def sky (A:ActorMat z.E):z.main.mat:=z.mainLift (awaken z.E A)
theorem sky_clone:NF.Clones (sky (z:=z)):=
 z.mainLift_clone.comp (awaken_clone z.E)
theorem spool_vertical (l:Level) (A:Console z.E (Actor z.E)) (f:Wave z.E):
  (spool (z:=z) l A).vertical (iconst _ f)=sky (A.mat f):=by
 rw [Torch.vertical,Console.cast_const]
 unfold spool
 simp only [Console.mat_wind]
 rfl
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix hiding mul_inv_rev
variable {I:Obj} [HIdx I]
open OAI.NumberTheory.RankCircuits.NSA.Pin21
private abbrev ix31 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
set_option maxHeartbeats 1200000 in
open Classical in
theorem hm_one_apply (i j:I):
   hm (1:HGL I ℝ) i j=if i=j then 1 else 0:=by
 rw [hm_one]
 split
 · rename_i h
   subst j
   refine (askM (ad (ix31 I) i ⟨_,here2⟩) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,f⟩,d⟩,i⟩
   letI:Fintype I:=f
   letI:DecidableEq I:=d
   exact Matrix.one_apply_eq ..
 · rename_i h
   revert h
   refine (askM (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,prev here2⟩) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,i⟩,j⟩
   letI:Fintype I:=f
   letI:DecidableEq I:=d
   exact fun e=>Matrix.one_apply_ne e
omit [HIdx I] in
@[simp] theorem htrans_htrans_sq (A:HMatrix I I ℝ):htrans (htrans A)=A:=by
 apply HMatrix.ext;intro i j;rw [htrans_apply,htrans_apply]
set_option maxHeartbeats 1200000 in
theorem htrans_mul_sq (A B:HMatrix I I ℝ):
  htrans (A*B)=htrans B*htrans A:=by
 refine (askM (ad (ad (ix31 I) A (HMatrix.matImage ℝ here2 here2)) B
  (HMatrix.matImage ℝ (prev here2) (prev here2))) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,A⟩,B⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 exact transpose_mul ..
set_option maxHeartbeats 1200000 in
private lemma md31 (A B:HMatrix I I ℝ) (i j:I):
  (A*B) i j=hdot (hrow A i) (hcol B j):=by
 refine (askM (ad (ad (ad (ad (ix31 I) A (HMatrix.matImage ℝ here2 here2)) B
  (HMatrix.matImage ℝ (prev here2) (prev here2))) i ⟨_,prev (prev here2)⟩) j ⟨_,prev (prev (prev here2))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,A⟩,B⟩,i⟩,j⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 rfl
def FixedOff (p:IPred I) (g:HGL I ℝ):Prop:=
 ∀i j,(i∉ p∨j∉ p)→hm g i j=hm (1:HGL I ℝ) i j
variable {g k:HGL I ℝ} {p:IPred I}
theorem fixedOff_one (p:IPred I):FixedOff p 1:=fun _ _ _=>rfl
theorem FixedOff.mono (h:FixedOff p g) {q:IPred I} (le: ∀i,i∈ p→i∈q):
 FixedOff q g:=fun i j t=>h i j (t.imp (mt (le i)) (mt (le j)))
theorem FixedOff.row (h:FixedOff p g) (k:HGL I ℝ) {i:I} (hi:i∉ p) (j:I):
  hm (g*k) i j=hm k i j:=by
 have e:hrow (hm g) i=hrow (hm (1:HGL I ℝ)) i:=by
  apply arr_ext
  intro l
  rw [hrow_apply,hrow_apply,h i l (.inl hi)]
 rw [hm_mul,md31,e,←md31,hm_one,one_mul]
theorem FixedOff.col (h:FixedOff p g) (k:HGL I ℝ) {j:I} (hj:j∉ p) (i:I):
  hm (k*g) i j=hm k i j:=by
 have e:hcol (hm g) j=hcol (hm (1:HGL I ℝ)) j:=by
  apply arr_ext
  intro l
  rw [hcol_apply,hcol_apply,h l j (.inr hj)]
 rw [hm_mul,md31,e,←md31,hm_one,mul_one]
theorem FixedOff.mul (h:FixedOff p g) (h' :FixedOff p k):
   FixedOff p (g*k):=by
 rintro i j (hi | hj)
 · exact (h.row _ hi _).trans (h' _ _ (.inl hi))
 · exact (h'.col _ hj _).trans (h _ _ (.inr hj))
theorem FixedOff.inv (h:FixedOff p g):FixedOff p (g⁻¹):=by
 rintro i j (hi | hj)
 · rw [←h.row _ hi,mul_inv_cancel]
 · rw [←h.col _ hj,inv_mul_cancel]
def Turn (g:HGL I ℝ):Prop:=htrans (hm g)=hm g⁻¹
theorem turn_one:Turn (1:HGL I ℝ):=by
 unfold Turn
 rw [inv_one]
 apply HMatrix.ext
 intro i j
 rw [htrans_apply,hm_one_apply,hm_one_apply,eq_comm (a:=j)]
theorem turn_iff:Turn g↔htrans (hm g)*hm g=1:=by
 constructor
 · intro h
   rw [h,←hm_mul,inv_mul_cancel,hm_one]
 · intro h
   unfold Turn
   exact calc
    _=htrans (hm g)*hm g*hm g⁻¹:=by
     rw [mul_assoc,←hm_mul,mul_inv_cancel,hm_one,mul_one]
    _=_:=by rw [h,one_mul]
theorem Turn.mul (h:Turn g) (h' :Turn k):Turn (g*k):=by
 unfold Turn
 rw [hm_mul,htrans_mul_sq,h,h',mul_inv_rev,hm_mul]
theorem Turn.inv (h:Turn g):Turn g⁻¹:=by
 unfold Turn;rw [inv_inv,←h,htrans_htrans_sq]
private abbrev mx31 (A:HMatrix I I ℝ):=ad (ix31 I) A (HMatrix.matImage ℝ here2 here2)
set_option maxHeartbeats 1600000 in
theorem Turn.det (h:Turn g): |hdet (hm g)| =1:=by
 rw [turn_iff] at h
 rw [←sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow,pow_two]
 generalize hm g=A at h ⊢
 revert h
 refine (askM (mx31 A) _).use ?_
 rintro ⟨⟨⟨⟨_,I⟩,f⟩,d⟩,A⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 intro h
 change Aᵀ*A=1 at h
 change A.det*A.det=1
 have sq:=congrArg Matrix.det h
 rw [det_mul,det_transpose,det_one] at sq
 exact sq
set_option maxHeartbeats 1600000 in
theorem Turn.dot (h:Turn g) (x y:(NSA.Arr I ((fixed ℝ)))):
  hdot (hmvec (hm g) x) (hmvec (hm g) y)=hdot x y:=by
 rw [turn_iff] at h
 generalize hm g=A at h ⊢
 revert h
 refine (askM (ad (ad (mx31 A) x (HMatrix.vecImage ℝ (prev here2))) y
  (HMatrix.vecImage ℝ (prev (prev here2)))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,A⟩,x⟩,y⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 intro h
 change Aᵀ*A=1 at h
 change dotProduct (A.mulVec x) (A.mulVec y)=dotProduct x y
 rw [←vecMul_transpose,←dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]
theorem Turn.hvnorm (h:Turn g) (x:(NSA.Arr I ((fixed ℝ)))):
  hvnorm (hmvec (hm g) x)=hvnorm x:=by
 rw [←sq_eq_sq₀ (hvnorm_nonneg _) (hvnorm_nonneg _),hvnorm_sq,hvnorm_sq,h.dot]
set_option maxHeartbeats 1600000 in
theorem Turn.entry (h:Turn g) (i j:I): |hm g i j| ≤1:=by
 let x:=hsingle j (1:(fixed ℝ))
 have:hmvec (hm g) x i=hm g i j:=by
  unfold x
  generalize hm g=A
  refine (askM (ad (ad (mx31 A) i ⟨_,prev here2⟩) j ⟨_,prev (prev here2)⟩) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,A⟩,i⟩,j⟩
  letI:Fintype I:=f
  letI:DecidableEq I:=d
  simp [mulVec]
 rw [←this]
 exact (entry_le_hvnorm ..).trans_eq (by unfold x;rw [h.hvnorm,hvnorm_hsingle,abs_one])
theorem Turn.mild (h:Turn g) {G:Scale} (hi:G.Mod (hcard I)):Mild G g:=
 ⟨hfrob_mod hi hi (fun i j=>Growth.Grow.of_abs_le ((h.entry i j).trans (le_abs_self _))),
   hfrob_mod hi hi (fun i j=>Growth.Grow.of_abs_le ((h.inv.entry i j).trans (le_abs_self _)))⟩
end OAI.NumberTheory.RankCircuits.NSA
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
instance:NeZero markerCount:=⟨markerCount_pos.ne'⟩
private abbrev ctx31:=ad start markerCount
private abbrev ctx31k (k:Hy ℕ):=ad ctx31 k
instance:Nonempty Marker:=by
 have p:=markerCount_pos
 revert p
 refine (ask ctx31 _).use ?_
 rintro ⟨_,n⟩ h
 exact ⟨⟨0,h⟩⟩
def pool (k:Hy ℕ):IPred Marker:=by
 refine (im (ctx31k k) _).pick ?_
 rintro ⟨⟨_,n⟩,b⟩ i
 exact i.val+b<n
def retired (k:Hy ℕ):IPred Marker:=by
 refine (im (ctx31k k) _).pick ?_
 rintro ⟨⟨_,n⟩,b⟩ i
 exact ¬i.val+b<n
theorem mem_pool (i:Marker) (k:Hy ℕ):
  i∈ pool k↔hval i+k< markerCount:=by
 refine (ask (ad (ctx31k k) i) _).use ?_
 intro
 rfl
theorem mem_retired (i:Marker) (k:Hy ℕ):
  i∈retired k↔i∉ pool k:=by
 refine (ask (ad (ctx31k k) i) _).use ?_
 intro
 rfl
theorem pool_anti {k l:Hy ℕ} (le:k≤l) {i:Marker} (hi:i∈ pool l):i∈ pool k:=
 (mem_pool i k).mpr ((add_le_add le_rfl le).trans_lt ((mem_pool i l).mp hi))
@[simp] theorem mem_pool_zero (i:Marker):i∈ pool 0:=by
 rw [mem_pool,add_zero]
 exact P743Read.ltIndex i
private abbrev wp31 (k:Hy ℕ):=(ask (ctx31k k) _).keep markerCount_pos
private def wi31 (k:Hy ℕ):Image (wp31 k) Marker:=im (wp31 k) _
private def wf31 (k:Hy ℕ):∀ u,(wi31 k).ty u:=by
 rintro ⟨⟨⟨_,n⟩,b⟩,p⟩
 exact ⟨n-1-b,(show ∀x y:ℕ,0<x→x-1-y<x by intros;omega) n b p⟩
def wick (k:Hy ℕ):Marker:=(wi31 k).pick (wf31 k)
theorem pool_card (k:Hy ℕ):hcard (ISub (pool k))=markerCount-k:=by
 refine (ask (ctx31k k) _).use ?_
 rintro ⟨⟨_,n⟩,b⟩
 change Nat.card {i:Fin n // i.val+b<n}=n-b
 rw [←Nat.card_fin (n-b)]
 exact Nat.card_congr {
  toFun:=fun ⟨⟨i,_⟩,h⟩=>⟨i,by dsimp at h;omega⟩
  invFun:=fun ⟨i,_⟩=>⟨⟨i,by omega⟩,by dsimp;omega⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl }
theorem pool_retired_card (k:Hy ℕ):
  hcard (ISub (pool k))+hcard (ISub (retired k))=markerCount:=by
 refine (ask (ctx31k k) _).use ?_
 rintro ⟨⟨_,n⟩,b⟩
 classical
 change Nat.card {i:Fin n // i.val+b<n}+Nat.card {i:Fin n // ¬i.val+b<n}=n
 rw [←Nat.card_sum,Nat.card_congr (Equiv.sumCompl _),Nat.card_fin]
def RetireOK (k:Hy ℕ):Prop:=(k:Hy ℝ)≤Q 451
variable {k:Hy ℕ}
private lemma room31:2*Q 451< m:=by
 have h:Bnd (Q 451) 2:=by simpa using smallNat (Q 451) 2
 exact ((h.times (selfB _)).drop (Q_pos 500) (Q_gap (by decide:451<500))).trans_le
  (le_self_pow₀ (qlow _) (by decide:1000≠0))
theorem RetireOK.room (hk:RetireOK k):k< markerCount:=by
 apply (hnatCast_lt (α:=ℝ)).mp
 rw [markerCount_cast]
 exact lt_of_le_of_lt hk ((by linarith [Q_pos 451]:Q 451≤2*Q 451).trans_lt room31)
set_option maxHeartbeats 780000 in
@[simp] theorem hval_wick (k:Hy ℕ):hval (wick k)=markerCount-1-k:=by
 obtain ⟨j,s,h⟩:=(wp31 k).ok
 have u:=Transfer.Prog.rep_read _ (wi31 k).ty (wf31 k) _ Marker
  (Transfer.Prog.fits _ _ _ _ _ _ ((wp31 k).sound h) ((wi31 k).val.get h)) s ((wp31 k).sound h)
 exact (rep_hval h.1.2 u).unique (ps (ps h.1.2 (po _)) h.2)
theorem RetireOK.wick_mem (hk:RetireOK k):wick k∈ pool k:=by
 rw [mem_pool,hval_wick]
 have h:=hk.room
 revert h
 refine (ask (ctx31k k) _).use ?_
 rintro ⟨⟨_,n⟩,b⟩
 exact (show ∀x y:ℕ,y<x→x-1-y+y<x by intros;omega) n b
theorem wick_retire {l:Hy ℕ} (h:k<l):wick k∉ pool l:=by
 rw [mem_pool,hval_wick]
 revert h
 refine (ask (ad (ctx31k k) l) _).use ?_
 rintro ⟨⟨⟨_,n⟩,b⟩,c⟩
 exact (show ∀x y z:ℕ,y<z→¬x-1-y+z<x by intros;omega) n b c
theorem RetireOK.pool_card_cast (hk:RetireOK k):
  (hcard (ISub (pool k)):Hy ℝ)=m-k:=by
 rw [pool_card,←markerCount_cast]
 have h:=hk.room
 revert h
 refine (ask (ctx31k k) _).use ?_
 rintro ⟨⟨_,n⟩,b⟩ h
 exact Nat.cast_sub (show b<n from h).le
theorem RetireOK.retired_card (hk:RetireOK k):
  hcard (ISub (retired k))=k:=by
 have h:=hk.room
 have e:=pool_retired_card k
 rw [pool_card] at e
 generalize hcard (ISub (retired k))=u at e ⊢
 revert h e
 refine (ask (ad (ctx31k k) u) _).use ?_
 rintro ⟨⟨⟨_,n⟩,b⟩,c⟩
 exact (show ∀x y z:ℕ,y<x→x-y+z=x→z=y by intros;omega) n b c
theorem RetireOK.plenty (hk:RetireOK k):
  m/2≤(hcard (ISub (pool k)):Hy ℝ):=by
 rw [hk.pool_card_cast]
 unfold RetireOK at hk
 linarith only [hk,room31]
end OAI.NumberTheory.RankCircuits.Igneous
end
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→m31,AlmostEq→e31,AlmostLE→l31
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix
open MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev ctxT:=ad start tileCount
private abbrev ctxP (p:IPred Tile):=ad ctxT p
def badRatio (good:IPred Tile):(fixed ℝ):=
 (hcard (ISub ((opack (fun b=>Lift.map Not (good b))):IPred Tile)):(fixed ℝ))/tileCount
lemma badRatio_nonneg (good:IPred Tile):0≤badRatio good:=by
 refine (ask (ctxP good) _).use ?_
 rintro ⟨⟨_,n⟩,p⟩
 change 0≤(Nat.card {i:Fin n // ¬p i}:ℝ)/n
 positivity
private lemma badRatio_pull (p:IPred Tile) (r:HPerm Tile):
  badRatio ((opack (fun b=>p (r b))))=badRatio p:=by
 refine (ask (ad (ctxP p) r) _).use ?_
 rintro ⟨⟨⟨_,n⟩,p⟩,r⟩
 change (Nat.card {i:Fin n // ¬p (r i)}:ℝ)/n=(Nat.card {i:Fin n // ¬p i}:ℝ)/n
 congr 2
 exact Nat.card_congr (r.subtypeEquiv (fun _=>Iff.rfl))
private lemma badRatio_and (p q:IPred Tile):
   badRatio ((opack (fun b=>Lift.map₂ And (p b) (q b))))≤badRatio p+badRatio q:=by
 refine (ask (ad (ctxP p) q) _).use ?_
 rintro ⟨⟨⟨_,n⟩,p⟩,q⟩
 change (Nat.card {i:Fin n // ¬(p i∧q i)}:ℝ)/n≤
   (Nat.card {i:Fin n // ¬p i}:ℝ)/n+(Nat.card {i:Fin n // ¬q i}:ℝ)/n
 rw [←add_div]
 refine div_le_div_of_nonneg_right ?_ (by positivity)
 norm_cast
 rw [←Nat.card_sum]
 refine Nat.card_le_card_of_surjective
   (Sum.elim (fun x=>⟨x,fun h=>x.prop h.1⟩) (fun y=>⟨y,fun h=>y.prop h.2⟩)) ?_
 rintro ⟨b,h⟩
 by_cases hp:p b
 · exact ⟨.inr ⟨b,fun hq=>h ⟨hp,hq⟩⟩,rfl⟩
 · exact ⟨.inl ⟨b,hp⟩,rfl⟩
lemma badRatio_bound (p:IPred Tile) {f:(fixed ℝ)}
  (h:(1-f)*tileCount≤(hcard (ISub p):(fixed ℝ))):badRatio p≤ f:=by
 have pos:=tileCount_pos
 revert h pos
 refine (ask (ad (ctxP p) f) _).use ?_
 rintro ⟨⟨⟨_,n⟩,p⟩,f⟩
 change (1-f)*n≤(Nat.card (Subtype p):ℝ)→0<n→(Nat.card {i:Fin n // ¬p i}:ℝ)/n≤ f
 intro h pos
 rw [div_le_iff₀ (by positivity)]
 rw [sub_mul,one_mul] at h
 rw [←add_le_add_iff_right (Nat.card (Subtype p):ℝ),←Nat.cast_add,
  ←Nat.card_sum]
 classical
 rw [Nat.card_congr (Equiv.sumComm ..),Nat.card_congr (Equiv.sumCompl _),Nat.card_fin]
 linarith
def MostTiles (P:Tile→Prop):Prop:=
 ∃good:IPred Tile,(m31 (expJ 10000) (badRatio good) 1)∧ ∀b,b∈ good→P b
section
variable {P Q:Tile→Prop}
lemma MostTiles.mono (h:MostTiles P) (m: ∀b,P b→Q b):MostTiles Q:=
 let ⟨g,r,a⟩:=h
 ⟨g,r,fun b t=>m b (a b t)⟩
lemma MostTiles.all (h: ∀b,P b):MostTiles P:=by
 let p:IPred Tile:=(iconst Tile (std True))
 refine ⟨p,?_,fun b _=>h b⟩
 have:badRatio p=0:=by
  refine (ask ctxT _).use ?_
  rintro ⟨_,n⟩
  change (Nat.card {i:Fin n // ¬True}:ℝ)/n=0
  simp
 rw [this]
 exact fun g=>one_ne_zero (Grow.eq_zero g)
lemma MostTiles.pull (h:MostTiles P) (r:HPerm Tile):
  MostTiles (fun b=>P (r b)):=by
 obtain ⟨p,t,a⟩:=h
 refine ⟨(opack (fun b=>p (r b))),by rw [badRatio_pull];exact t,fun b hb=>a _ ?_⟩
 revert hb
 refine (ask (ad (ad (ctxP p) r) b) _).use ?_
 rintro ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
 exact id
lemma MostTiles.and (h:MostTiles P) (k:MostTiles Q):
  MostTiles (fun b=>P b∧Q b):=by
 obtain ⟨p,t,a⟩:=h
 obtain ⟨q,u,c⟩:=k
 let g:IPred Tile:=(opack (fun b=>Lift.map₂ And (p b) (q b)))
 have r:badRatio g≤badRatio p+badRatio q:=badRatio_and ..
 refine ⟨g,Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (badRatio_nonneg g)).le.trans (r.trans (le_abs_self _)))) (Much.add t u),?_⟩
 intro b hb
 have:b∈ p∧b∈q:=by
  revert hb
  refine (ask (ad (ad (ctxP p) q) b) _).use ?_
  rintro ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
  exact id
 exact ⟨a b this.1,c b this.2⟩
end
def physical (s:Move) (b:Tile):HGL Col ℝ:=
 plumb (moveTile s b)*hzg (moveMat s b)*(plumb b)⁻¹
@[simp] lemma physical_one (b:Tile):physical 1 b=1:=by
 have h:hzg (1:HGL Col ℤ)=1:=by
  have e:=hzg_mul (1:HGL Col ℤ) 1
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)
 simp [physical,h]
lemma physical_mul (s t:Move) (b:Tile):
  physical (s*t) b=physical s (moveTile t b)*physical t b:=by
 unfold physical
 rw [moveTile_mul,moveMat_mul,hzg_mul,HPerm.mul_apply]
 simp only [mul_assoc,inv_mul_cancel_left]
lemma physical_inv (s:Move) (b:Tile):
  physical s⁻¹ b=(physical s ((moveTile s)⁻¹ b))⁻¹:=by
 apply eq_inv_of_mul_eq_one_right
 rw [←moveTile_inv,←physical_mul,mul_inv_cancel,physical_one]
structure Realizes (s:Move) (g:HGL Col ℝ):Prop where
 mild:Mild gS g
 tiles: ∀b,Mild gS (physical s b)
 near:MostTiles fun b=>HardNear gS (physical s b) g
namespace Realizes
private lemma card31:gS.Mod (hcard Col):=
 Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_col.1 card_col.2.le
lemma one:Realizes 1 1 where
 mild:=mild_one card31
 tiles b:=by rw [physical_one];exact mild_one card31
 near:=MostTiles.all fun b=>by rw [physical_one];exact HardNear.refl _
variable {s t:Move} {g k:HGL Col ℝ}
lemma mul (h:Realizes s g) (h':Realizes t k):
  Realizes (s*t) (g*k) where
 mild:=h.mild.mul h'.mild
 tiles b:=by rw [physical_mul];exact (h.tiles _).mul (h'.tiles _)
 near:=((h.near.pull (moveTile t)).and h'.near).mono fun b hb=>by
  rw [physical_mul]
  exact hb.1.mul hb.2 (h'.tiles b) h.mild
lemma inv (h:Realizes s g):Realizes s⁻¹ g⁻¹ where
 mild:=h.mild.inv
 tiles b:=by rw [physical_inv];exact (h.tiles _).inv
 near:=(h.near.pull (moveTile s)⁻¹).mono fun b hb=>by
  rw [physical_inv];exact hb.inv (h.tiles _) h.mild
private lemma eu31:BelowHorizon (expU 1024):=(uJ 1024 1000000).gap horizon_beyond
lemma mat_mod (h:Realizes s g) (b:Tile):
  (Scale.of (expU 1024) eu31).Mod (hfrob (hm (hzg (moveMat s b)))):=by
 have:hzg (moveMat s b)=
   (plumb (moveTile s b))⁻¹*physical s b*plumb b:=by simp [physical,mul_assoc]
 rw [this]
 have u:gS≤ Scale.of (expU 1024) eu31:=
  Scale.le_def.mpr (Bnd.base (Bnd.base (QS_cmp 1000000).1 (qU 1000000 1024)) (Scale.v_of _ eu31).2)
 have a:=((plumb_inv_mod (moveTile s b)).mul (h.tiles b).1).smaller24 (hfrob_nonneg _) (hfrob_mulgl ..)
 exact ((a.mono u).mul (plumb_mod b)).smaller24 (hfrob_nonneg _) (hfrob_mulgl ..)
end Realizes
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
  Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
  Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private abbrev rk25:=ad start rack
private lemma bi25:Val rk25 Bit (fun t=>t.2.Bit):=(im rk25 Bit).val
private lemma bf25:Val rk25 (idxFin (I:=Bit)) (a:=fun t=>Fintype t.2.Bit) (fun _=>inferInstance):=fi25 bi25 _
private lemma bd25:Val rk25 (idxDec (I:=Bit)) (a:=fun t=>DecidableEq t.2.Bit) (fun _=>inferInstance):=de25 bi25 _
private lemma mi25:Val rk25 Marker (fun t=>t.2.Marker):=(im rk25 Marker).val
private lemma mf25:Val rk25 (idxFin (I:=Marker)) (a:=fun t=>Fintype t.2.Marker) (fun _=>inferInstance):=fi25 mi25 _
private lemma md25:Val rk25 (idxDec (I:=Marker)) (a:=fun t=>DecidableEq t.2.Marker) (fun _=>inferInstance):=de25 mi25 _
private lemma ci25:Val rk25 Col (fun t=>t.2.Col):=(im rk25 Col).val
private lemma cf25:Val rk25 (idxFin (I:=Col)) (a:=fun t=>Fintype t.2.Col) (fun _=>inferInstance):=fi25 ci25 _
private lemma cd25:Val rk25 (idxDec (I:=Col)) (a:=fun t=>DecidableEq t.2.Col) (fun _=>inferInstance):=de25 ci25 _
private lemma mv31:Val rk25 Move (fun t=>t.2.Move):=(im rk25 Move).val
private lemma tl31:Val rk25 Tile (fun t=>t.2.Tile):=(im rk25 Tile).val
private abbrev ask31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
   | apply pushV | apply emptyV
   | apply here | apply here1 | apply here2
   | (solve | repeat' first | apply hereD | exact here | exact tl31 | exact mv31 | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
   | apply constV | apply dataD | rfl):=d
private lemma cast31 {I K:Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
 (x:Payload I K):Frames.zg x.mat=panels (Frames.zg x.bend) (Frames.zm x.delta) 1:=by
  apply Units.ext
  rw [panels_val,Frames.val_zg,Frames.val_zg,Payload.mat_val]
  apply Matrix.ext;rintro (i|i) (j|j)<;> simp [Matrix.one_apply]
set_option maxHeartbeats 1550000 in
lemma moveMat_cast (s:Move) (b:Tile):
  hzg (moveMat s b)=blockGL (hzg (moveBend s b)) (hzm (moveDelta s b)) 1:=by
 refine (ask31 (ad (ad rk25 s ⟨_,mv31⟩) b ⟨_,prev tl31⟩) _).use ?_
 rintro ⟨⟨⟨_,r⟩,s⟩,b⟩
 exact cast31 (s.paint b)
def bent (s:Move) (b:Tile):HGL Marker ℝ:=
 frame (moveTile s b)*hzg (moveBend s b)*(frame b)⁻¹
def bleed (s:Move) (b:Tile):HMatrix Marker Bit ℝ:=
 hm (frame (moveTile s b))*hzm (moveDelta s b)*hm bitPlumb⁻¹
private lemma mz31 (a:HMatrix Marker Marker ℝ):a*(0:HMatrix Marker Bit ℝ)=0:=by
 refine (ask31 (ad rk25 a (HMatrix.matImage ℝ mi25 mi25)) _).use ?_
 rintro ⟨_,a⟩;exact Matrix.mul_zero _
private lemma zm31 (a:HMatrix Bit Bit ℝ):(0:HMatrix Marker Bit ℝ)*a=0:=by
 refine (ask31 (ad rk25 a (HMatrix.matImage ℝ bi25 bi25)) _).use ?_
 rintro ⟨_,a⟩;exact Matrix.zero_mul _
set_option maxHeartbeats 1550000 in
lemma physical_blocks (s:Move) (b:Tile):
  physical s b=blockGL (bent s b) (bleed s b) 1:=by
 rw [physical,moveMat_cast]
 unfold plumb bent bleed
 rw [blockGL_inv_zero,blockGL_mul,blockGL_mul,mul_one,mul_inv_cancel]
 congr 1
 rw [zm31,add_zero,mz31,zero_add]
end OAI.NumberTheory.RankCircuits.Igneous
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Real (exp)
open Matrix
variable {n:Type*} [Fintype n] [DecidableEq n]
structure Berth (n m:Type*) where
 emb:n ↪ m
 bank:Finset m
 nonempty:bank.Nonempty
 separate: ∀i,emb i∉bank
namespace Berth
variable {m:Type*} [Fintype m] [DecidableEq m]
variable (p:Berth n m)
section
omit [DecidableEq n] [Fintype m]
def slots:Finset m:=Finset.univ.map p.emb
omit [DecidableEq m] in
@[simp] lemma mem_slots (j:m):j∈ p.slots↔ ∃i,p.emb i=j:=by simp [slots]
omit [DecidableEq m] in
lemma disjoint:Disjoint p.slots p.bank:=by
 simp [Finset.disjoint_left,p.separate]
def support:=p.slots∪p.bank
lemma mem_support {j:m}:j∈ p.support↔(∃i,p.emb i=j)∨j∈ p.bank:=by
 simp [support]
lemma card_support:p.support.card=Fintype.card n+p.bank.card:=by
 rw [support,Finset.card_union_of_disjoint p.disjoint]
 simp [slots]
abbrev Rest:={j // j∉ p.slots}
def split:n⊕p.Rest≃ m:=
 Equiv.ofBijective (Sum.elim p.emb Subtype.val) (by
  constructor
  · rintro (i|⟨j,h⟩) (i'|⟨k,l⟩)<;> simp
    · exact fun e=>l ((p.mem_slots _).mpr ⟨i,e⟩)
    · exact fun e=>h ((p.mem_slots _).mpr ⟨i',e.symm⟩)
  · intro j
    by_cases h:j∈ p.slots
    · obtain ⟨i,rfl⟩:=(p.mem_slots j).mp h
      exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨j,h⟩,rfl⟩)
lemma split_symm_emb (i:n):p.split.symm (p.emb i)= .inl i:=
 p.split.symm_apply_apply (.inl i)
lemma split_symm_rest (j:p.Rest):p.split.symm j= .inr j:=
 p.split.symm_apply_apply (.inr j)
end
section
omit [DecidableEq n] [Fintype m]
def fund (t:ℝ) (j:p.Rest):ℝ:=if j.val∈ p.bank then t else 0
def fill (x:n→ℝ) (t:ℝ):m→ℝ:=
 (Sum.elim x (p.fund t))∘p.split.symm
@[simp] lemma fill_emb (x:n→ℝ) (t:ℝ) (i:n):
 p.fill x t (p.emb i)=x i:=by simp [fill,p.split_symm_emb]
lemma fill_rest (x:n→ℝ) (t:ℝ) {j:m} (hj:j∉ p.slots):
  p.fill x t j=if j∈ p.bank then t else 0:=by
 rw [fill,Function.comp_apply,p.split_symm_rest ⟨j,hj⟩];rfl
lemma fill_out (x:n→ℝ) (t:ℝ) {j:m} (hj:j∉ p.support):
  p.fill x t j=0:=by
 rw [support,Finset.mem_union,not_or] at hj
 rw [p.fill_rest x t hj.1,ite_eq_right hj.2]
lemma fund_add (s t:ℝ):p.fund (s+t)=p.fund s+p.fund t:=by
 ext;simp only [fund,Pi.add_apply];split<;> simp
lemma fund_smul (s t:ℝ):p.fund (s*t)=s•p.fund t:=by ext;simp [fund]
@[simp] lemma fund_zero:p.fund 0=0:=by ext;simp [fund]
lemma fill_add (x y:n→ℝ) (s t:ℝ):p.fill (x+y) (s+t)=p.fill x s+p.fill y t:=by
 ext;simp only [fill,Function.comp_apply,fund_add,Pi.add_apply];cases p.split.symm _<;>rfl
lemma fill_smul (x:n→ℝ) (s t:ℝ):p.fill (s•x) (s*t)=s•p.fill x t:=by
 ext;simp only [fill,Function.comp_apply,fund_smul,Pi.smul_apply];cases p.split.symm _<;>rfl
@[simp] lemma fill_zero:p.fill 0 0=0:=by simpa using p.fill_smul 0 0 0
end
section
omit [DecidableEq n]
lemma sum_fund (t:ℝ) (f:ℝ→ℝ) (h:f 0=0):
   ∑j,f (p.fund t j)=p.bank.card*f t:=by
 rw [←nsmul_eq_mul,←Finset.sum_const]
 simp only [fund,apply_ite f,h,←Finset.sum_filter]
 apply Finset.sum_bij (fun j _=>j.val)
 · simp
 · exact fun _ _ _ _=>Subtype.ext
 · intro j hj
   exact ⟨⟨j,fun w=>Finset.disjoint_left.mp p.disjoint w hj⟩,by simp [hj],rfl⟩
 · simp
lemma sum_fill (x:n→ℝ) (t:ℝ) (f:ℝ→ℝ) (h:f 0=0):
  ∑j,f (p.fill x t j)= ∑i,f (x i)+p.bank.card*f t:=by
 rw [←p.split.sum_comp,Fintype.sum_sum_type]
 simp [fill,p.sum_fund t f h]
end
section
omit [Fintype m] [DecidableEq n]
def balance (x:n→ℝ):m→ℝ:=p.fill x (-(∑i,x i)/p.bank.card)
@[simp] lemma balance_emb (x:n→ℝ) (i:n):p.balance x (p.emb i)=x i:=
 fill_emb ..
lemma balance_add (x y:n→ℝ):p.balance (x+y)=p.balance x+p.balance y:=by
 simp only [balance,Pi.add_apply,Finset.sum_add_distrib,neg_add,add_div,fill_add]
lemma balance_smul (s:ℝ) (x:n→ℝ):p.balance (s•x)=s•p.balance x:=by
 simp only [balance,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,←mul_neg,
  mul_div_assoc,fill_smul]
omit [Fintype n] [DecidableEq m] in
lemma bank_pos:(0:ℝ)<p.bank.card:=by exact_mod_cast p.nonempty.card_pos
end
section
omit [DecidableEq n]
lemma sum_balance (x:n→ℝ):∑ j,p.balance x j=0:=by
 rw [balance,p.sum_fill x _ (fun z=>z) rfl,mul_div_cancel₀ _ p.bank_pos.ne']
 simp
lemma sq_balance (x:n→ℝ):
  ∑j,p.balance x j^2= ∑i,x i^2+(∑i,x i)^2/p.bank.card:=by
 rw [balance,p.sum_fill x _ (· ^2) (by norm_num)]
 have:=p.bank_pos
 field_simp
lemma abs_balance (x:n→ℝ):
  ∑j,|p.balance x j| = ∑i,|x i| + |∑i,x i|:=by
 rw [balance,p.sum_fill x _ abs abs_zero,abs_div,abs_neg,abs_of_pos p.bank_pos,
  mul_div_cancel₀ _ p.bank_pos.ne']
end
open SPD
def glFill (g:GL n ℝ) (t:ℝ):GL m ℝ:=
 glReindex p.split (glBlock g (diagE (p.fund t)).gl)
lemma glFill_val (g:GL n ℝ) (t:ℝ):
 (p.glFill g t).val=
  (fromBlocks g.val 0 0 (diagE (p.fund t)).mat).submatrix p.split.symm p.split.symm:=rfl
lemma glFill_mul (g h:GL n ℝ) (s t:ℝ):
  p.glFill (g*h) (s+t)=p.glFill g s*p.glFill h t:=by
 simp only [glFill,fund_add,gl_diagE_add,←map_mul]
 congr 1;apply Units.ext
 simp [val_glBlock,fromBlocks_multiply]
@[simp] lemma glFill_one:p.glFill 1 0=1:=by simpa using p.glFill_mul 1 1 0 0
lemma star_glFill (g:GL n ℝ) (t:ℝ):
  star (p.glFill g t)=p.glFill (star g) t:=by
 apply Units.ext
 rw [SPD.val_star,glFill_val,glFill_val,SPD.val_star]
 simp [fromBlocks_transpose,SPD.transpose]
lemma det_glFill (g:GL n ℝ) (t:ℝ):
  (p.glFill g t).val.det=g.val.det*exp (p.bank.card*t):=by
 rw [glFill_val,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,mat_diagE,det_diagonal,
  ←Real.exp_sum,p.sum_fund t (fun x=>x) rfl]
lemma glFill_diagE (x:n→ℝ) (t:ℝ):
  p.glFill (diagE x).gl t=(diagE (p.fill x t)).gl:=by
 rw [glFill,←gl_block,←gl_relabel,block_diagE,relabel_diagE]
 rfl
variable (g:GL n ℝ) (t:ℝ)
lemma glFill_emb (i j:n):
  (p.glFill g t).val (p.emb i) (p.emb j)=g.val i j:=by
 simp [glFill_val,split_symm_emb]
lemma glFill_emb_out (i:n) {j:m} (hj:j∉ p.slots):
  (p.glFill g t).val (p.emb i) j=0:=by
 rw [glFill_val,submatrix_apply,split_symm_emb,p.split_symm_rest ⟨j,hj⟩];rfl
lemma glFill_out {i:m} (hi:i∉ p.slots) (j:m):
   (p.glFill g t).val i j=if i=j then exp (if i∈ p.bank then t else 0) else 0:=by
 rw [glFill_val,submatrix_apply,p.split_symm_rest ⟨i,hi⟩]
 by_cases w:j∈ p.slots
 · obtain ⟨k,rfl⟩:=(p.mem_slots _).mp w
   have d:i≠p.emb k:=by rintro rfl;contradiction
   rw [split_symm_emb,ite_eq_right d];rfl
 · rw [p.split_symm_rest ⟨j,w⟩]
   simp [mat_diagE,diagonal_apply,fund]
lemma glFill_mulVec_emb (x:m→ℝ) (i:n):
   ((p.glFill g t).val*ᵥ x) (p.emb i)=(g.val*ᵥ (x∘p.emb)) i:=by
 simp only [mulVec,dotProduct]
 rw [←Finset.sum_subset (Finset.subset_univ p.slots)]
 · simp [slots,glFill_emb]
 · intro j _ hj
   rw [glFill_emb_out _ _ _ _ hj,zero_mul]
lemma glFill_mulVec_rest (x:m→ℝ) {i:m} (hi:i∉ p.slots):
  ((p.glFill g t).val*ᵥ x) i=exp (if i∈ p.bank then t else 0)*x i:=by
 simp [mulVec,dotProduct,glFill_out p g t hi]
lemma glFill_mulVec_fill (x:n→ℝ) (s:ℝ):
   (p.glFill g t).val*ᵥ p.fill x s=p.fill (g.val*ᵥ x) (exp t*s):=by
 ext i
 by_cases h:i∈ p.slots
 · obtain ⟨j,rfl⟩:=(p.mem_slots _).mp h
   simp [glFill_mulVec_emb,Function.comp_def]
 · rw [p.glFill_mulVec_rest g t _ h,fill_rest _ _ _ h,fill_rest _ _ _ h]
   split<;> simp
def fee (g:GL n ℝ):ℝ:=-Real.log g.val.det/p.bank.card
def lift:GL n ℝ →*GL m ℝ where
 toFun g:=p.glFill g (p.fee g)
 map_one':=by simp [fee]
 map_mul' g h:=by
  rw [←glFill_mul,fee,Units.val_mul,det_mul,Real.log_mul
   (GeneralLinearGroup.det_ne_zero g) (GeneralLinearGroup.det_ne_zero h),neg_add,add_div]
  rfl
lemma lift_eq:p.lift g=p.glFill g (p.fee g):=rfl
lemma abs_det_lift: |(p.lift g).val.det| =1:=by
 have h:=abs_pos.mpr (GeneralLinearGroup.det_ne_zero g)
 rw [lift_eq,det_glFill,abs_mul,abs_of_pos (Real.exp_pos _),fee,
  mul_div_cancel₀ _ p.bank_pos.ne',Real.exp_neg,←Real.log_abs,Real.exp_log h,mul_inv_cancel₀ h.ne']
lemma star_lift:star (p.lift g)=p.lift (star g):=by
 rw [lift_eq,lift_eq,star_glFill,fee,fee,SPD.val_star,det_transpose]
lemma lift_diagE (x:n→ℝ):p.lift (diagE x).gl=(diagE (p.balance x)).gl:=by
 rw [lift_eq,fee,val_gl,mat_diagE,det_diagonal,←Real.exp_sum,Real.log_exp,glFill_diagE]
 rfl
lemma lift_mulVec (x:n→ℝ):
  (p.lift g).val*ᵥ p.fill x 0=p.fill (g.val*ᵥ x) 0:=by
 rw [lift_eq,glFill_mulVec_fill,mul_zero]
lemma lift_entries {R:ℝ} (h: ∀i j,|g.val i j| ≤R) (hr:1≤R)
   (hf:exp (p.fee g)≤R) (i j:m):|(p.lift g).val i j| ≤R:=by
 rw [lift_eq]
 have zr: |(0:ℝ)| ≤R:=by simpa using (show (0:ℝ)≤R by linarith)
 by_cases hi:i∈ p.slots
 · obtain ⟨k,rfl⟩:=(p.mem_slots _).mp hi
   by_cases hj:j∈ p.slots
   · obtain ⟨l,rfl⟩:=(p.mem_slots _).mp hj
     rw [glFill_emb];apply h
   · rw [p.glFill_emb_out _ _ _ hj];exact zr
 · rw [p.glFill_out _ _ hi]
   split
   · rw [abs_of_pos (Real.exp_pos _)]
     split;exact hf;simpa
   · exact zr
end OAI.NumberTheory.RankCircuits.Berth
end
end
end
section
namespace OAI.NumberTheory.RankCircuits.WPrism
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
abbrev pi:P.T:=p.val
lemma q_ne:P.q≠0:=(lt_trans zero_lt_one P.q_gt).ne'
lemma baseBi:Bi (p.val:P.R) P.u:=
 bi_prime P.p_prime (.of_ne_zero P.p_prime.ne_zero) (.of_ne_zero P.u_prime.ne_zero)
  P.p_ndvd
lemma baseMult:mult (p.val:P.R) P.u=P.q:=by
 rw [mult,rix_top,box,←P.maximal]
 rfl
lemma ofL_regular {x:P.R} (h:IsRegular x):IsRegular (Over.ofL K x):=by
 rw [Commute.isRegular_iff (Commute.all _)]
 intro a b e
 dsimp only at e
 refine Over.ext (RingOfIntegers.basis K) fun i=>h.left ?_
 dsimp only
 rw [←Over.coord_ofL_mul,←Over.coord_ofL_mul,e]
lemma ofL_bi {x y:P.R} (h:Bi x y):Bi (Over.ofL K x) (Over.ofL K y):=by
 refine ⟨P.ofL_regular h.left,P.ofL_regular h.right,?_⟩
 intro z
 simp only [Over.ofL_dvd (RingOfIntegers.basis K),Over.coord_ofL_mul]
 exact fun H i=>h.cancel (H i)
lemma axes:Bi P.pi P.U:=by
 simpa only [map_natCast] using P.ofL_bi P.baseBi
lemma beta_pi (i):Bi (P.β i) P.pi:=
 bi_prime (P.beta_prime i) (P.beta_reg i) P.axes.left (P.p_not i)
lemma beta_U (i):Bi (P.β i) P.U:=
 bi_prime (P.beta_prime i) (P.beta_reg i) P.axes.right (P.U_not i)
lemma beta_beta {i k} (ne:i≠k):Bi (P.β i) (P.β k):=
 bi_prime (P.beta_prime i) (P.beta_reg i) (P.beta_reg k) (P.beta_ndvd ne)
abbrev X (j:Shift J):=Over.ofL K (P.Xi j)
lemma X_prod (j:Shift J):P.X j= ∏σ,P.β (j,σ):=(P.prod_beta j).symm
lemma X_eq (j:Shift J):∃ a b:P.T,IsUnit a∧IsUnit b∧
  P.X j=P.pi*a-P.U^(P.e j)*b:=by
 obtain ⟨a,b,ua,ub,h⟩:=P.Xi_eq j
 exact ⟨_,_,ua.map (Over.ofL K),ub.map (Over.ofL K),by
  rw [X,h,map_sub,map_mul,map_mul,map_pow,map_natCast]⟩
lemma beta_dvd_X (i):P.β i∣P.X i.1:=by
 rw [P.X_prod]
 exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)
lemma box_switch {j x} (h:x∣P.X j):
  box x P.pi=box x (P.U^(P.e j)):=by
 obtain ⟨a,b,ua,ub,e⟩:=P.X_eq j
 exact box_eq ua ub (e ▸ h)
lemma box_beta {i k} (ne:i≠k):
  box (P.β i) (P.β k)=box (P.β i) (P.U^(P.c i k)):=by
 obtain ⟨a,ua,h⟩:=P.c_eq ne
 exact box_eq isUnit_one (ua.map (Over.ofL K)) (by rwa [mul_one])
lemma mult_beta_U (i):mult (P.β i) P.U=P.q:=by
 rw [mult,rix_top]
 exact P.beta_card i
lemma mult_beta_pi (i):mult (P.β i) P.pi=P.q^(P.e i.1):=by
 rw [mult,P.box_switch (P.beta_dvd_X i),←mult,(P.beta_U i).mult_pow,P.mult_beta_U]
lemma mult_beta_beta {i k} (ne:i≠k):
  mult (P.β i) (P.β k)=P.q^(P.c i k):=by
 rw [mult,P.box_beta ne,←mult,(P.beta_U i).mult_pow,P.mult_beta_U]
lemma X_reg (j):IsRegular (P.X j):=by
 rw [P.X_prod];exact IsRegular.prod (fun _ _=>P.beta_reg _)
lemma X_pi (j):Bi (P.X j) P.pi:=by
 rw [P.X_prod];exact (bi_prod P.axes.left (fun _ _=>(P.beta_pi _).symm)).symm
lemma X_U (j):Bi (P.X j) P.U:=by
 rw [P.X_prod];exact (bi_prod P.axes.right (fun _ _=>(P.beta_U _).symm)).symm
lemma beta_X {i j} (ne:i.1≠j):Bi (P.β i) (P.X j):=by
 rw [P.X_prod]
 exact bi_prod (P.beta_reg _) (fun _ _=>P.beta_beta (fun h=>ne (congrArg Prod.fst h)))
lemma X_X {j k} (ne:j≠k):Bi (P.X j) (P.X k):=by
 rw [P.X_prod];exact (bi_prod (P.X_reg k) (fun _ _=>(P.beta_X ne).symm)).symm
variable [IsGalois ℚ K]
lemma mult_X_U (j):mult (P.X j) P.U=P.q^Module.finrank ℚ K:=by
 rw [mult_comm,P.X_prod,mult_prod (fun _ _=>(P.beta_U _).symm)]
 simp_rw [mult_comm P.U,P.mult_beta_U]
 rw [Finset.prod_const,Finset.card_univ,←Nat.card_eq_fintype_card,
  IsGalois.card_aut_eq_finrank]
lemma mult_X_pi (j):mult (P.X j) P.pi=P.q^(Module.finrank ℚ K*P.e j):=by
 rw [mult,P.box_switch (dvd_refl (P.X j)),←mult,(P.X_U j).mult_pow,P.mult_X_U,pow_mul]
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
structure Pane (P:WPrism v J) where
 k:ℕ
 d:ℕ
namespace Pane
variable {P} {ι:Type} (D:P.Pane)
abbrev Subspace (P:WPrism v J) (ι:Type):=Submodule P.R (ι→P.R)
variable {X Y:Subspace P ι}
def ideal (D:P.Pane):Ideal P.R:=box ((p.val:P.R)^D.k) (P.u^D.d)
lemma p_mem:(p.val:P.R)^D.k∈D.ideal:=box_left _ _
lemma u_mem:P.u^D.d∈D.ideal:=box_right _ _
def floor (ι:Type):Subspace P ι:=lanes ι D.ideal
lemma into_floor {c:P.R} (h:c∈D.ideal) (x:ι→P.R):c•x∈D.floor ι:=
 mem_lanes.mpr fun _=>D.ideal.mul_mem_right _ h
lemma rix_floor (ι:Type) [Finite ι]:
  rix (D.floor ι) ⊤ =P.q^(D.k*D.d*Nat.card ι):=by
 have e:lanes ι (⊤ :Ideal P.R)= ⊤ :=Submodule.pi_top _
 rw [floor,←e,rix_lanes,ideal,←mult,P.baseBi.mult_powers,P.baseMult,
  ←pow_mul]
lemma finite [Finite ι] (h:D.floor ι≤X) (Y:Subspace P ι):rix X Y≠0:=
 rix_ne_zero (by rw [D.rix_floor];exact pow_ne_zero _ P.q_ne) h le_top
section
variable {M:Type} [AddCommGroup M] [Module P.R M] {A:Submodule P.R M} {x:M}
structure Step (A:Submodule P.R M) (x:M):Prop where
 new:x∉A
 p:(p.val:P.R)•x∈A
 u:P.u•x∈A
def annex (A:Submodule P.R M) (x:M):=A⊔P.R ∙ x
lemma annex_le {B:Submodule P.R M}:annex A x≤B↔A≤B∧x∈B:=
 sup_le_iff.trans (and_congr_right' (Submodule.span_singleton_le_iff_mem ..))
lemma Step.rix_annex (h:Step A x):rix A (annex A x)=P.q:=by
 have e:IsLocalRing.maximalIdeal P.R=A.comap (LinearMap.toSpanSingleton _ _ x):=by
  apply Ideal.IsMaximal.eq_of_le (by infer_instance)
  · rw [Ideal.ne_top_iff_one]
    change (1:P.R)•x∉A
    simpa using h.new
  · rw [P.maximal]
    exact box_le h.p h.u
 rw [annex,rix_sup,←LinearMap.range_toSpanSingleton,LinearMap.range_eq_map,
  ←rix_comap,←e,rix_top]
 rfl
lemma Step.len_annex (h:Step A x):P.len A (annex A x)=P.μ:=by
 simpa using P.len_pow (n:=1) (by rw [h.rix_annex,pow_one])
lemma rix_annex_le (hp:(p.val:P.R)•x∈A) (hu:P.u•x∈A):
   rix A (annex A x)≠0∧rix A (annex A x)≤P.q:=by
 by_cases hx:x∈A
 · rw [rix_of_le (annex_le.mpr ⟨le_rfl,hx⟩)]
   exact ⟨one_ne_zero,P.q_gt.le⟩
 · rw [(Step.mk hx hp hu).rix_annex]
   exact ⟨P.q_ne,le_rfl⟩
private lemma last {r:P.R} (hx:x∉A) {k:ℕ} (h:r^k•x∈A):
  ∃i:ℕ,r^i•x∉A∧r•(r^i•x)∈A:=by
 induction k with
 | zero=>simp [hx] at h
 | succ=>rw [pow_succ',mul_smul] at h;grind
end
lemma exists_step (h:D.floor ι≤X) (hne:¬Y≤X):
  ∃x∈Y,Step X x:=by
 obtain ⟨x,y,n⟩:=Set.not_subset.mp hne
 obtain ⟨i,q,r⟩:=last n (h (D.into_floor D.p_mem _))
 obtain ⟨j,t,u⟩:=last q (h (D.into_floor D.u_mem _))
 exact ⟨_,Y.smul_mem _ (Y.smul_mem _ y),t,
  by rw [smul_comm];exact X.smul_mem _ r,u⟩
lemma induct [Finite ι] (R:Subspace P ι→Subspace P ι→Prop)
  (base:∀ X,D.floor ι≤X→R X X)
  (via:∀ X x Y,D.floor ι≤X→Step X x→annex X x≤Y→
    R (annex X x) Y→R X Y)
  (h:D.floor ι≤X) (k:X≤Y):R X Y:=by
 induction e:rix X Y using Nat.strong_induction_on generalizing X with
 | _ n ih=>
  by_cases f:Y≤X
  · rw [←k.antisymm f];exact base _ h
  obtain ⟨x,y,s⟩:=D.exists_step h f
  have a:X≤annex X x:=le_sup_left
  have b:=annex_le.mpr ⟨k,y⟩
  apply via X x Y h s b (ih _ ?_ (h.trans a) b rfl)
  rw [←e,←rix_mul a b,s.rix_annex]
  exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (D.finite (h.trans a) Y)) P.q_gt
end Pane
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def pivot:=P.pi*P.U
structure FractionRing where
 Obj:Type
 [ring:CommRing Obj]
 [algebra:Algebra P.T Obj]
 [away:IsLocalization.Away P.pivot Obj]
instance cabLaunchInst0462x1:(fun {t:Sort _} (_:t)=>t) (@FractionRing.ring):= @FractionRing.ring
instance cabLaunchInst0462x2:(fun {t:Sort _} (_:t)=>t) (@FractionRing.algebra):= @FractionRing.algebra
instance cabLaunchInst0462x3:(fun {t:Sort _} (_:t)=>t) (@FractionRing.away):= @FractionRing.away
def localization:FractionRing P where
 Obj:=Localization.Away P.pivot
abbrev F:=P.localization.Obj
abbrev ι:=algebraMap P.T P.F
lemma pivot_reg:IsRegular P.pivot:=P.axes.left.mul P.axes.right
lemma inject:Function.Injective P.ι:=
 IsLocalization.injective P.F <| Submonoid.powers_le.mpr P.pivot_reg.mem_nonZeroDivisors
lemma pivot_unit:IsUnit (P.ι P.pivot):=
 IsLocalization.Away.algebraMap_isUnit _
lemma pi_unit:IsUnit (P.ι P.pi):=
 isUnit_of_dvd_unit (map_dvd P.ι (dvd_mul_right _ P.U)) P.pivot_unit
lemma U_unit:IsUnit (P.ι P.U):=
 isUnit_of_dvd_unit (map_dvd P.ι (dvd_mul_left _ P.pi)) P.pivot_unit
lemma nat_unit_F (n:ℕ) (hne:n≠0):IsUnit (n:P.F):=by
 induction n using Nat.recOnPrimeCoprime with
 | zero=>contradiction
 | prime_pow q m hq=>
  rw [Nat.cast_pow]
  apply IsUnit.pow
  obtain rfl|h:=eq_or_ne p.val q
  · simpa [pi] using P.pi_unit
  · have h':=(Nat.prime_dvd_prime_iff_eq p.property hq).not.mpr h
    simpa using ((P.nat_unit q h').map (Over.ofL K)).map P.ι
 | coprime a b ha hb _ i j=>
  rw [Nat.cast_mul]
  exact (i (by omega)).mul (j (by omega))
lemma int_unit_F (n:ℤ) (hne:n≠0):IsUnit (n:P.F):=by
 cases n with
 | ofNat n=>exact P.nat_unit_F n (fun e=>hne (e ▸ rfl))
 | negSucc n=>
  simpa using (P.nat_unit_F (n+1) (by omega)).neg
private lemma ints (y:Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)):
  IsUnit ((P.ι.comp (Over.ofR _)) y):=by
 obtain ⟨_,d,hd,rfl⟩:=y
 simpa using P.int_unit_F d (nonZeroDivisors.ne_zero hd)
def κ:K →+* P.F:=
 IsLocalization.lift P.ints
lemma κ_of (x:𝓞 K):P.κ x=P.ι (Over.ofR _ x):=
 IsLocalization.lift_eq P.ints x
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma X_in (j):P.X j∈box P.pi (P.U^(P.e j)):=by
 obtain ⟨a,b,_,_,e⟩:=P.X_eq j
 exact mem_box.mpr ⟨a,-b,by rw [e];ring⟩
lemma pi_in (j):P.pi∈box (P.X j) (P.U^(P.e j)):=by
 rw [←P.box_switch (dvd_refl (P.X j))]
 exact box_right _ _
lemma U_in (j):P.U^(P.e j)∈box (P.X j) P.pi:=by
 rw [P.box_switch (dvd_refl (P.X j))]
 exact box_right _ _
variable {j k:Shift J}
lemma e_scale (i:ℕ) (e:k.val=j.val+i):
   P.e j=P.e k*p.val^i:=by
 have hp:(p.val:ℝ)≠0:=by exact_mod_cast p.property.ne_zero
 apply_fun (fun n:ℕ=>(n:ℝ))
 · push_cast
   apply mul_right_cancel₀ P.μ_pos.ne'
   rw [P.e_mul,mul_right_comm (P.e k:ℝ),P.e_mul,
    show-j.val=-k.val+i by omega,zpow_add₀ hp,zpow_natCast]
   ring
 · exact_mod_cast Nat.cast_injective
lemma e_anti:Antitone P.e:=by
 intro j k h
 change j.val≤k.val at h
 rw [P.e_scale (j:=j) (k.val-j.val).toNat (show k.val=_ from by omega)]
 exact Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _)
lemma mult_beta_X {i} (h:i.1≠k):
  mult (P.β i) (P.X k)=P.q^(P.e (max i.1 k)):=by
 have ne (σ):i≠(k,σ):=fun e=>h (congrArg Prod.fst e)
 rw [P.X_prod,mult_prod (fun σ _=>P.beta_beta (ne σ)),
   ←P.c_sum_ne i.1 i.2 k h,←Finset.prod_pow_eq_pow_sum]
 exact Finset.prod_congr rfl (fun σ _=>P.mult_beta_beta (ne σ))
variable [IsGalois ℚ K]
lemma mult_X_X (h:j<k):
  mult (P.X j) (P.X k)=P.q^(Module.finrank ℚ K*P.e k):=by
 rw [P.X_prod,mult_comm,mult_prod (fun _ _=>(P.beta_X h.ne).symm)]
 calc
  _= ∏_:Gal(K/ℚ),P.q^(P.e k):=Finset.prod_congr rfl (fun σ _=>by
   rw [mult_comm,P.mult_beta_X h.ne]
   simp [max_eq_right h.le])
  _=_:=by rw [Finset.prod_const,Finset.card_univ,←Nat.card_eq_fintype_card,
   IsGalois.card_aut_eq_finrank,←pow_mul,mul_comm]
lemma box_ext {R:Type} [CommRing R] {x y z:R} (h:y∈box x z)
  (e:mult x y= mult x z) (ne:mult x z≠0):box x y=box x z:=by
 have le:=box_le (box_left x z) h
 exact le_antisymm le (rix_one.mp (mul_right_cancel₀ ne (by
  rw [one_mul];exact (rix_mul le le_top).trans e)))
lemma box_lo (h:j<k):
   box (P.X j) (P.X k)=box (P.X j) (P.U^(P.e k)):=by
 apply box_ext
 · exact box_le (box_mono dvd_rfl (pow_dvd_pow P.U (P.e_anti h.le)) (P.pi_in j))
    (box_right _ _) (P.X_in k)
 · rw [P.mult_X_X h,(P.X_U j).mult_pow,P.mult_X_U,pow_mul]
 · rw [(P.X_U j).mult_pow,P.mult_X_U]
   exact pow_ne_zero _ (pow_ne_zero _ P.q_ne)
lemma box_hi (h:j<k) (N:ℕ) (hn:P.e k*N≤P.e j):
   box (P.X k^N) (P.X j)=box (P.X k^N) P.pi:=by
 have v:=box_pow (P.U_in k) (show N+1≤N+1 from le_rfl)
 rw [←pow_mul,pow_one] at v
 apply box_ext
 · exact box_le (box_right _ _) (Ideal.mem_of_dvd _ (pow_dvd_pow P.U hn) v) (P.X_in j)
 · rw [mult_comm,(P.X_X h.ne).mult_pow,P.mult_X_X h,mult_comm,
    (P.X_pi k).symm.mult_pow,mult_comm,P.mult_X_pi]
 · rw [mult_comm,(P.X_pi k).symm.mult_pow,mult_comm,P.mult_X_pi]
   exact pow_ne_zero _ (pow_ne_zero _ P.q_ne)
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Pane
variable {P} (D:P.Pane) {ι:Type}
lemma socle (Y:Submodule P.R P.R)
   (hp:∀ y∈Y,(p.val:P.R)*y∈D.ideal)
   (hu:∀ y∈Y,P.u*y∈D.ideal):rix D.ideal Y≤P.q:=by
 let p':=(p.val:P.R)
 let t:=p'^(D.k-1)*P.u^(D.d-1)
 have pt:p'*t∈D.ideal:=
   box_of_dvd _ (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (show D.k≤D.k-1+1 by omega)) _ |>.trans (by
     rw [pow_succ',mul_assoc]))
 have ut:P.u*t∈D.ideal:=by
   rw [show P.u*t= p'^(D.k-1)*P.u^(D.d-1+1) by dsimp [t];ring]
   exact box_of_dvd_right _ (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
 obtain ⟨ne,le⟩:=rix_annex_le pt ut
 refine (rix_le ne le_rfl ?_).trans le
 intro y hy
 by_cases k:D.k=0
 · exact Submodule.mem_sup_left (box_of_dvd _ (by simp [k]))
 by_cases d:D.d=0
 · exact Submodule.mem_sup_left (box_of_dvd_right _ (by simp [d]))
 let a:=p'^(D.k-1)
 let b:=P.u^(D.d-1)
 have I:D.ideal=box (a*p') (P.u*b):=by
   dsimp [a,b];rw [←pow_succ,←pow_succ',Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega)]
   rfl
 have eq:P.u*b=P.u^D.d:=by dsimp [b];rw [←pow_succ',Nat.sub_add_cancel (by omega)]
 rw [eq] at I
 obtain ⟨l,m,e⟩:=mem_box.mp ((P.baseBi.pow D.d).symm.box_cancel (a:=a) |>.mp
   (show p'*y∈_ from by rw [box_comm,mul_comm p' a,←I];exact hp y hy))
 have L:P.u^D.d*l∈D.ideal:=box_of_dvd_right _ (dvd_mul_right ..)
 have M:a*(P.u*m)∈D.ideal:=by
   have h:=sub_mem (hu y hy) (D.ideal.mul_mem_left P.u L)
   rwa [e,mul_add,add_sub_cancel_left,mul_left_comm] at h
 rw [I,box_comm,(P.baseBi.powers (D.k-1) D.d).symm.box_cancel,box_comm,←eq,
   P.baseBi.box_cancel] at M
 obtain ⟨r,s,rfl⟩:=mem_box.mp M
 rw [e,mul_add,←mul_assoc a,←mul_assoc a]
 refine add_mem (Submodule.mem_sup_left L)
   (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
 · rw [I];exact box_of_dvd _ (dvd_mul_right ..)
 · rw [mul_comm]
   exact Submodule.mem_span_singleton.mpr ⟨s,rfl⟩
variable [Fintype ι] {X Y:Subspace P ι}
def dual (X:Subspace P ι):Subspace P ι:={
 carrier:={r | ∀x∈X,r ⬝ᵥ x∈D.ideal}
 zero_mem' _ _:=by rw [zero_dotProduct];exact zero_mem _
,add_mem' h k _ m:=by rw [add_dotProduct];exact add_mem (h _ m) (k _ m)
 smul_mem' s _ h _ m:=by rw [smul_dotProduct];exact D.ideal.smul_mem _ (h _ m) }
lemma in_dual {r}:r∈D.dual X↔∀x∈X,r ⬝ᵥ x∈D.ideal:=Iff.rfl
lemma dual_anti (h:X≤Y):D.dual Y≤D.dual X:=
 fun _ k _ m=>k _ (h m)
lemma dual_flip:X≤D.dual Y↔Y≤D.dual X:=
 ⟨fun h _ y _ x=>by rw [dotProduct_comm];exact h x _ y,
  fun h _ y _ x=>by rw [dotProduct_comm];exact h x _ y⟩
lemma floor_dual (X:Subspace P ι):D.floor ι≤D.dual X:=
 fun _ h _ _=>sum_mem fun _ _=>D.ideal.mul_mem_right _ (mem_lanes.mp h _)
lemma dual_floor:D.dual (D.floor ι)= ⊤ :=
 top_unique (D.dual_flip.mpr (D.floor_dual _))
lemma dual_top:D.dual (⊤ :Subspace P ι)=D.floor ι:=by
 classical
 refine le_antisymm (fun r h=>mem_lanes.mpr fun i=> ?_) (D.floor_dual _)
 simpa using h (Pi.single i 1) Submodule.mem_top
lemma dual_step {x} (h:Step X x):rix (D.dual (annex X x)) (D.dual X)≤P.q:=by
 let f:(ι→P.R)→ₗ[P.R] P.R:=dotProductBilin P.R P.R x
 have e (s:ι→P.R):f s= s ⬝ᵥ x:=dotProduct_comm ..
 have kill (c:P.R) (k:c•x∈X):∀ y∈(D.dual X).map f,c*y∈D.ideal:=by
   rintro _ ⟨s,hs,rfl⟩
   rw [e,←smul_eq_mul,←dotProduct_smul]
   exact hs _ k
 suffices rix (D.dual (annex X x)) (D.dual X)=rix D.ideal ((D.dual X).map f) from
   this.le.trans (D.socle _ (kill _ h.p) (kill _ h.u))
 rw [←rix_comap]
 apply rix_congr
 intro s hs
 rw [Submodule.mem_comap,e]
 constructor
 · exact fun k=>k _ (annex_le.mp le_rfl).2
 · intro k y hy
   rcases Submodule.mem_sup.mp hy with ⟨a,ha,b,hb,rfl⟩
   rcases Submodule.mem_span_singleton.mp hb with ⟨c,rfl⟩
   rw [dotProduct_add,dotProduct_smul]
   exact add_mem (hs _ ha) (D.ideal.smul_mem _ k)
lemma dual_le (h:D.floor ι≤X) (k:X≤Y):
  rix (D.dual Y) (D.dual X)≤rix X Y:=by
 refine D.induct (fun A B=>rix (D.dual B) (D.dual A)≤rix A B)
  (fun _ _=>by simp [rix_of_le]) ?_ h k
 intro A x B h s b ih
 have a:A≤annex A x:=le_sup_left
 rw [←rix_mul a b,s.rix_annex,mul_comm,
  ←rix_mul (D.dual_anti b) (D.dual_anti a)]
 exact Nat.mul_le_mul ih (D.dual_step s)
private lemma equal_piece {a b x y n:ℕ} (h:x≤a) (k:y≤b)
  (ne:y≠0) (e:a*b=n) (f:y*x=n):x=a:=by
 by_contra z
 have:x*y<a*b:=(Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h z)
  (Nat.pos_of_ne_zero ne)).trans_le (Nat.mul_le_mul_left _ k)
 rw [e,mul_comm,f] at this
 exact lt_irrefl _ this
lemma rix_dual_top (h:D.floor ι≤X):rix (D.dual X) ⊤ =rix (D.floor ι) X:=by
 have a:=D.dual_le le_rfl h
 have b:=D.dual_le h le_top
 rw [D.dual_floor] at a
 rw [D.dual_top] at b
 exact equal_piece a b (D.finite le_rfl _) (rix_mul h le_top)
  (rix_mul (D.floor_dual X) le_top)
lemma rix_dual (h:D.floor ι≤X) (k:X≤Y):
  rix (D.dual Y) (D.dual X)=rix X Y:=by
 apply mul_right_cancel₀ (D.finite (D.floor_dual X) ⊤)
 rw [rix_mul (D.dual_anti k) le_top,D.rix_dual_top (h.trans k),D.rix_dual_top h,
  mul_comm,rix_mul h k]
lemma dual_dual (h:D.floor ι≤X):D.dual (D.dual X)=X:=by
 have a:X≤D.dual (D.dual X):=D.dual_flip.mpr le_rfl
 refine le_antisymm (rix_one.mp (mul_right_cancel₀ (D.finite (h.trans a) ⊤) ?_)) a
 rw [one_mul,rix_mul a le_top,D.rix_dual_top (D.floor_dual _),←D.rix_dual h le_top,
  D.dual_top]
lemma len_dual (h:D.floor ι≤X) (k:X≤Y):
 P.len (D.dual Y) (D.dual X)=P.len X Y:=by rw [len,len,D.rix_dual h k]
end Pane
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def atX (x:P.T):P.F →+* P.F ⧸ Ideal.span {P.ι x}:=
 Ideal.Quotient.mk _
variable {x y:P.T} {a b:P.F}
lemma atX_zero:P.atX x a=0↔P.ι x∣a:=by
 rw [atX,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
lemma atX_self (x:P.T):P.atX x (P.ι x)=0:=P.atX_zero.mpr dvd_rfl
lemma atX_eq:P.atX x a=P.atX x b↔P.ι x∣a-b:=by
 rw [←sub_eq_zero,←map_sub,atX_zero]
lemma atX_mono (d:x∣y) (h:P.atX y a=P.atX y b):
  P.atX x a=P.atX x b:=
 P.atX_eq.mpr ((map_dvd P.ι d).trans (P.atX_eq.mp h))
lemma atX_mono_zero (d:x∣y) (h:P.atX y a=0):
  P.atX x a=0:=
 P.atX_zero.mpr ((map_dvd P.ι d).trans (P.atX_zero.mp h))
lemma atX_one (a:P.F):P.atX 1 a=0:=by simp [atX_zero]
def Clean (x:P.T):=Bi P.pivot x
lemma clean_one:P.Clean 1:=bi_one P.pivot_reg
lemma Clean.mul {P:WPrism v J} {x y:P.T} (h:P.Clean x) (k:P.Clean y):
 P.Clean (x*y):=Bi.mul h k
lemma Clean.pow {P:WPrism v J} {x:P.T} (h:P.Clean x) (n:ℕ):
 P.Clean (x^n):=Bi.pow h n
lemma clean_prod {A:Type} {s:Finset A} {f:A→P.T} (h:∀ i∈ s,P.Clean (f i)):
 P.Clean (∏i∈ s,f i):=bi_prod P.pivot_reg h
lemma clean_beta (i):P.Clean (P.β i):=
 ((P.beta_pi i).mul (P.beta_U i)).symm
lemma clean_X (j):P.Clean (P.X j):=
 ((P.X_pi j).mul (P.X_U j)).symm
lemma atX_ι_zero (h:P.Clean x):P.atX x (P.ι y)=0↔x∣y:=by
 rw [atX_zero]
 refine ⟨?_,map_dvd P.ι⟩
 rintro ⟨z,e⟩
 obtain ⟨n,a,k⟩:=IsLocalization.Away.surj P.pivot z
 exact (Bi.pow (Bi.symm h) n).cancel ⟨a,P.inject (by
  rw [map_mul,map_pow,e,mul_comm,mul_assoc,k,map_mul])⟩
lemma atX_ι (h:P.Clean x) (z:P.T):
  P.atX x (P.ι y)=P.atX x (P.ι z)↔x∣y-z:=by
 rw [←P.atX_ι_zero h,map_sub,map_sub,sub_eq_zero]
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
structure Fork (x y:P.T):Prop where
 left:P.Clean x
 right:P.Clean y
 cop:IsCoprime (P.ι x) (P.ι y)
variable {P} {x y z:P.T} {a b:P.F}
namespace Fork
lemma symm (h:P.Fork x y):P.Fork y x:=
 ⟨h.right,h.left,h.cop.symm⟩
lemma clean (h:P.Fork x y):P.Clean (x*y):=h.left.mul h.right
lemma mul (h:P.Fork x y) (k:P.Fork x z):P.Fork x (y*z):=
 ⟨h.left,h.right.mul k.right,by rw [map_mul];exact h.cop.mul_right k.cop⟩
lemma powers (h:P.Fork x y) (m n:ℕ):P.Fork (x^m) (y^n):=
 ⟨h.left.pow _,h.right.pow _,by rw [map_pow,map_pow];exact h.cop.pow⟩
lemma combine (h:P.Fork x y) (ex:P.atX x a=P.atX x b) (ey:P.atX y a=P.atX y b):
  P.atX (x*y) a=P.atX (x*y) b:=by
 rw [P.atX_eq,map_mul]
 exact h.cop.mul_dvd (P.atX_eq.mp ex) (P.atX_eq.mp ey)
lemma combine_zero (h:P.Fork x y) (ex:P.atX x a=0) (ey:P.atX y a=0):
  P.atX (x*y) a=0:=by
 rw [P.atX_zero,map_mul]
 exact h.cop.mul_dvd (P.atX_zero.mp ex) (P.atX_zero.mp ey)
end Fork
variable (P) in
def focusOn (x y:P.T):P.F:=
 Classical.epsilon fun a=>P.atX x a=1∧P.atX y a=0
lemma Fork.focus (h:P.Fork x y):
  P.atX x (P.focusOn x y)=1∧P.atX y (P.focusOn x y)=0:=by
 unfold focusOn
 apply Classical.epsilon_spec (p:=fun a=>P.atX x a=1∧P.atX y a=0)
 obtain ⟨a,b,e⟩:=h.cop
 exact ⟨b*P.ι y,by simpa [P.atX_self] using congrArg (P.atX x) e,
  by rw [map_mul,P.atX_self,mul_zero]⟩
lemma Fork.glue (h:P.Fork x y) (a b:P.F):
   ∃c,P.atX x c=P.atX x a∧P.atX y c=P.atX y b:=
 ⟨P.focusOn x y*(a-b)+b,by simp [h.focus],by simp [h.focus]⟩
lemma fork_prod {I:Type} {s:Finset I} {f:I→P.T} (hx:P.Clean x)
   (h:∀ i∈ s,P.Fork x (f i)):P.Fork x (∏i∈ s,f i):=
 ⟨hx,P.clean_prod (fun i hi=>(h i hi).right),by
   rw [map_prod];exact IsCoprime.prod_right (fun i hi=>(h i hi).cop)⟩
variable (P)
lemma fork_beta {i k} (ne:i≠k):P.Fork (P.β i) (P.β k):=by
 refine ⟨P.clean_beta _,P.clean_beta _,?_⟩
 have h:P.U^(P.c i k)∈box (P.β i) (P.β k):=by
  rw [P.box_beta ne];exact box_right _ _
 obtain ⟨a,b,e⟩:=mem_box.mp h
 obtain ⟨z,hz⟩:=(P.U_unit.pow (P.c i k)).exists_right_inv
 rw [←map_pow,e,map_add,map_mul,map_mul] at hz
 exact ⟨z*P.ι a,z*P.ι b,hz ▸ (by ring)⟩
lemma fork_X {j k} (ne:j≠k):P.Fork (P.X j) (P.X k):=by
 rw [P.X_prod]
 refine (fork_prod (P.clean_X _) (fun σ _=> ?_)).symm
 rw [P.X_prod]
 exact (fork_prod (P.clean_beta _) (fun τ _=>
  P.fork_beta (fun h=>ne (congrArg Prod.fst h)))).symm
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
open scoped Pointwise
abbrev Lattice:=Submodule P.T P.F
variable {P} {L M:P.Lattice} {a z:P.F}
def scale (a:P.F) (L:P.Lattice):P.Lattice:=a•L
def move (u:P.Fˣ) (L:P.Lattice):P.Lattice:=u•L
lemma mem_scale:z∈(WPrism.scale a L)↔∃x∈L,a*x=z:=
 Submodule.mem_smul_pointwise_iff_exists ..
lemma in_scale (a:P.F) (h:z∈L):a*z∈(WPrism.scale a L):=
 mem_scale.mpr ⟨_,h,rfl⟩
lemma scale_le:(WPrism.scale a L)≤M↔∀x∈L,a*x∈M:=by
 refine ⟨fun h _ k=>h (in_scale a k),fun h x k=> ?_⟩
 obtain ⟨_,hz,rfl⟩:=mem_scale.mp k
 exact h _ hz
lemma mem_mul_ι (x:P.T) (h:z∈L):P.ι x*z∈L:=by
 rw [ι,←Algebra.smul_def]
 exact L.smul_mem _ h
lemma scale_ι (x:P.T) (L:P.Lattice):(WPrism.scale (P.ι x) L)≤L:=
 scale_le.mpr fun _=>mem_mul_ι x
lemma unit_scale (u:P.Fˣ) (L:P.Lattice):(WPrism.scale ((u:P.F)) L)=(WPrism.move u L):=rfl
lemma mem_shift {u:P.Fˣ}:z∈(WPrism.move u L)↔∃x∈L,(u:P.F)*x=z:=
 mem_scale
lemma in_shift (u:P.Fˣ) (h:z∈L):(u:P.F)*z∈(WPrism.move u L):=in_scale _ h
lemma shift_le {u:P.Fˣ}:(WPrism.move u L)≤M↔∀x∈L,(u:P.F)*x∈M:=scale_le
section
variable {X Y:P.Lattice}
lemma scale_mono (a:P.F) (h:X≤Y):(WPrism.scale a X)≤(WPrism.scale a Y):=
 Submodule.map_mono h
lemma shift_mono (u:P.Fˣ) (h:X≤Y):(WPrism.move u X)≤(WPrism.move u Y):=
 scale_mono _ h
lemma shift_mul (u v':P.Fˣ) (X:P.Lattice):
 (WPrism.move ((u*v')) X)=(WPrism.move u ((WPrism.move v' X))):=mul_smul u v' X
lemma shift_one (X:P.Lattice):(WPrism.move ((1:P.Fˣ)) X)=X:=one_smul P.Fˣ X
lemma shift_inv (u:P.Fˣ) (X:P.Lattice):(WPrism.move u⁻¹ ((WPrism.move u X)))=X:=
 inv_smul_smul u X
lemma scale_mul (a b:P.F) (X:P.Lattice):
 (WPrism.scale ((a*b)) X)=(WPrism.scale a ((WPrism.scale b X))):=mul_smul a b X
lemma shift_comm (u v':P.Fˣ) (X:P.Lattice):
 (WPrism.move u ((WPrism.move v' X)))=(WPrism.move v' ((WPrism.move u X))):=by rw [←shift_mul,mul_comm,shift_mul]
lemma scale_shift (a:P.F) (u:P.Fˣ) (X:P.Lattice):
  (WPrism.scale a ((WPrism.move u X)))=(WPrism.move u ((WPrism.scale a X))):=by
 change (WPrism.scale a ((WPrism.scale ((u:P.F)) X)))=(WPrism.scale ((u:P.F)) ((WPrism.scale a X)))
 rw [←scale_mul,mul_comm,scale_mul]
lemma shift_le_shift (u:P.Fˣ):(WPrism.move u X)≤(WPrism.move u Y)↔X≤Y:=
 ⟨fun h=>by simpa only [shift_inv] using shift_mono u⁻¹ h,shift_mono _⟩
lemma shift_inf (u:P.Fˣ) (X Y:P.Lattice):
  (WPrism.move u ((X⊓Y)))=(WPrism.move u X)⊓(WPrism.move u Y):=by
 let e:P.Lattice≃o P.Lattice:=
  ⟨MulAction.toPerm u,shift_le_shift _⟩
 exact e.map_inf X Y
lemma scale_sup (a:P.F) (X Y:P.Lattice):
  (WPrism.scale a ((X⊔Y)))=(WPrism.scale a X)⊔(WPrism.scale a Y):=
 Submodule.smul_sup' _ _ _
lemma scale_iSup {I:Type} (a:P.F) (X:I→P.Lattice):
  (WPrism.scale a ((⨆ i,X i)))= ⨆ i,(WPrism.scale a (X i)):=
 Submodule.smul_iSup' _ _
lemma shift_sup (u:P.Fˣ) (X Y:P.Lattice):
  (WPrism.move u ((X⊔Y)))=(WPrism.move u X)⊔(WPrism.move u Y):=
 scale_sup _ _ _
lemma cancel_shift (u:P.Fˣ):(u:P.F)*z∈(WPrism.move u X)↔z∈X:=by
 refine ⟨fun h=> ?_,in_shift _⟩
 obtain ⟨x,k,e⟩:=mem_shift.mp h
 exact u.isRegular.left e ▸ k
lemma scale_one (X:P.Lattice):(WPrism.scale ((1:P.F)) X)=X:=one_smul P.F X
lemma rix_shift (u:P.Fˣ) (X Y:P.Lattice):
  rix ((WPrism.move u X)) ((WPrism.move u Y))=rix X Y:=
 rix_map _ (MulAction.injective u) X Y
lemma Linked.shift (h:Linked X Y) (u:P.Fˣ):Linked ((WPrism.move u X)) ((WPrism.move u Y)):=by
 simpa only [Linked,rix_shift] using h
variable (P)
lemma len_shift (u:P.Fˣ) (X Y:P.Lattice):
 P.len ((WPrism.move u X)) ((WPrism.move u Y))=P.len X Y:=by simp [len,rix_shift]
lemma gap_shift (u:P.Fˣ) (X Y:P.Lattice):
 P.gap ((WPrism.move u X)) ((WPrism.move u Y))=P.gap X Y:=by simp [gap,len_shift]
end
def StepCost (u:P.Fˣ) (L:P.Lattice) (t:ℝ):Prop:=
 Linked ((WPrism.move u L)) L∧P.gap ((WPrism.move u L)) L= t
namespace StepCost
variable {u v':P.Fˣ} {t s:ℝ}
lemma of_link (h:StepCost u L t) (e:Linked L M):StepCost u M t:=by
 refine ⟨(e.symm.shift u).trans (h.1.trans e),?_⟩
 rw [←P.gap_add (e.symm.shift u) (h.1.trans e),←P.gap_add h.1 e,h.2,
  P.gap_shift,P.gap_symm M L]
 ring
lemma one (L:P.Lattice):StepCost 1 L 0:=by
 rw [StepCost,shift_one]
 exact ⟨.refl _,P.gap_self _⟩
lemma mul (h:StepCost u L t) (k:StepCost v' L s):StepCost (u*v') L (t+s):=by
 rw [StepCost,shift_mul,←P.gap_add (k.1.shift u) h.1,P.gap_shift,h.2,k.2,add_comm]
 exact ⟨(k.1.shift u).trans h.1,rfl⟩
lemma inv (h:StepCost u L t):StepCost u⁻¹ L (-t):=by
 rw [StepCost,P.gap_symm,←P.gap_shift u,←shift_mul,mul_inv_cancel,shift_one,h.2]
 exact ⟨by simpa only [shift_inv] using h.1.symm.shift u⁻¹,rfl⟩
lemma pow (h:StepCost u L t) (n:ℕ):StepCost (u^n) L (n*t):=by
 induction n with
 | zero=>simpa using one L
 | succ n ih=>
  rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul h
lemma zpow (h:StepCost u L t) (n:ℤ):StepCost (u^n) L (n*t):=by
 cases n with
 | ofNat n=>simpa using h.pow n
 | negSucc n=>
  change StepCost (u^(-((n+1:ℕ):ℤ))) L (((-((n+1:ℕ):ℤ):ℤ):ℝ)*t)
  rw [zpow_neg,zpow_natCast,Int.cast_neg,neg_mul,Int.cast_natCast]
  exact (h.pow (n+1)).inv
end StepCost
variable (P)
def pp:P.Fˣ:=P.pi_unit.unit
def uu:P.Fˣ:=P.U_unit.unit
lemma pp_val:(P.pp:P.F)=P.ι P.pi:=rfl
lemma uu_val:(P.uu:P.F)=P.ι P.U:=rfl
lemma pp_pow (n:ℕ):(↑(P.pp^n):P.F)=P.ι (P.pi^n):=(map_pow ..).symm
lemma uu_pow (n:ℕ):(↑(P.uu^n):P.F)=P.ι (P.U^n):=(map_pow ..).symm
lemma pp_le (L:P.Lattice) (n:ℕ):(WPrism.move ((P.pp^n)) L)≤L:=by
 rw [←unit_scale,P.pp_pow]
 exact scale_ι _ _
lemma uu_le (L:P.Lattice) (n:ℕ):(WPrism.move ((P.uu^n)) L)≤L:=by
 rw [←unit_scale,P.uu_pow]
 exact scale_ι _ _
end
end OAI.NumberTheory.RankCircuits.WPrism
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {P:Setup K S}
variable {α β A:Type} {p:Nat.Primes}
variable {ι:Type} [Fintype ι] {a:Chart S ι} {k:Sector ι}
variable {U V:Set (Space ι)}
lemma or_inside (c:IsCell U) (F:Finset (Face ι)) (b:ℝ)
  (ne:0∉ F) (ok:0∈U→b≠0)
  (P:Set (Space ι)→Prop)
  (split:∀ ⦃V x r⦄,V⊆U→IsCut V x r→
    P (V∩half x r)→P (V∩half (-x) (-r))→P V)
  (outer:∀ V,V⊆U→IsCell V→
    ∀f∈F,(∀q∈V,b< f (mom ι q))→P V)
  (inner:∀ V,V⊆U→IsCell V→
    (∀q∈V,∀f∈F,f (mom ι q)<b)→P V):
  P U:=by
 classical
 induction F using Finset.induction_on generalizing U with
 | empty=>exact inner U le_rfl c (by simp)
 | @insert f F n ih=>
  simp only [Finset.mem_insert,not_or] at ne
  have m:IsCut U (dual ι f) b:=⟨c,by simpa using (Ne.symm ne.1),ok⟩
  refine split le_rfl m ?_ ?_
  · refine ih m.left ne.2 (fun x=>ok x.1)
      (fun _ _ _ s=>split (s.trans Set.inter_subset_left))
      (fun _ s cv _ g=>outer _ (s.trans Set.inter_subset_left) cv _ (Finset.mem_insert_of_mem g))
      (fun _ s cv h=>inner _ (s.trans Set.inter_subset_left) cv (fun q mq g mg=> ?_))
    rcases Finset.mem_insert.mp mg with e|mg
    · rw [e,←dual_inner];exact (s mq).2
    exact h _ mq _ mg
  · exact outer _ Set.inter_subset_left m.flip.left f (by simp) fun q h=>by
      rw [←dual_inner]
      simpa only [mem_half,inner_neg_left,neg_lt_neg_iff] using h.2
lemma or_cone (c:IsCell U) (k:Sector ι) (away:0∉U)
  (P:Set (Space ι)→Prop)
  (split:∀ ⦃V x r⦄,V⊆U→IsCut V x r→
   P (V∩half x r)→P (V∩half (-x) (-r))→P V)
  (outer:∀ V,V⊆U→IsCell V→
   ∀f∈k.faces,(∀q∈V,0< f (mom ι q))→P V)
  (inner:∀ V,V⊆U→IsCell V→
   (∀q∈V,mom ι q∈ interior k.cone)→P V):P U:=
 or_inside c k.faces 0 k.zero_notMem_faces (fun h=>False.elim (away h)) P split outer
  (fun V s c h=>inner V s c fun q m=>Sector.interior_cone_faces.mpr (h q m))
variable (w:World S p α) (F:Frame S) {U:Set F.M} {x:F.M} {r:ℝ}
lemma proj_cut (h:IsCut U x r) (f:α→Ainf p):
  w.proj F (U∩half x r) f+w.proj F (U∩half (-x) (-r)) f=w.proj F U f:=
 w.M.wact.cut F h _
lemma oe_cut (h:IsCut U x r) (f:α→𝓞 K):
  w.M.oe F U (w.signal f)=w.M.oe F (U∩half x r) (w.signal f)+
   w.M.oe F (U∩half (-x) (-r)) (w.signal f):=by
 apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
 intro i
 rw [map_add,w.M.coord_oe,w.M.coord_oe,w.M.coord_oe,w.M.wact.cut F h]
lemma tag_cut (h:IsCut U x r) {f:α→𝓞 K} {v:FinEmb K p} {n}
  (l:w.Tag F (U∩half x r) v n f)
  (e:w.Tag F (U∩half (-x) (-r)) v n f):
  w.Tag F U v n f:=by
 rw [World.Tag,oe_cut w F h]
 exact Ideal.add_mem _ l e
lemma tag_slab (G:Frame S) {f:α→𝓞 K} {v:FinEmb K p} {n} {b:Band}
  (h:w.Tag F (F.slab b) v n f):
  w.Tag G (G.slab b) v n f:=by
 have e:w.M.oe G (G.slab b) (w.signal f)=w.M.oe F (F.slab b) (w.signal f):=by
  apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
  intro i
  rw [w.M.coord_oe,w.M.coord_oe,w.M.wact.cross_eq (G.slab_tandem F b)]
 rw [World.Tag,e]
 exact h
lemma slab_positive {b:Band} (s:U⊆ F.slab b):PosBand U:=
 ⟨b.a,b.b,b.pos,s⟩
lemma slab_away (b:Band):0∉ F.slab b:=fun h=>
 (not_lt_of_ge b.pos.le) (by simpa using h.1)
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open Wind Set Spectrum MeasureTheory Momentum
open scoped Classical ENNReal
namespace Earshot
variable {ι:Type} [Fintype ι] {S:Scene} (a:Chart S ι) (k:Sector ι) (b:Band)
def scope:Set (frame a).M:=(Frame.slab (frame a) b)∩mom ι ⁻¹' interior k.cone
lemma cell:IsCell (scope a k b):=by
 have finite (s:Finset (Face ι)):
   IsCell ((Frame.slab (frame a) b)∩{x | ∀f∈ s,f (mom ι x)<0}):=by
  induction s using Finset.induction_on with
  | empty=>simpa using (frame a).slab_cell b
  | insert f s _ ih=>
   have less:=ih.inter_half (dual ι f) 0 (fun h=>False.elim
    (not_lt_of_ge b.pos.le (by simpa using h.1.1)))
   convert less using 1
   ext
   simp only [mem_inter_iff,mem_ofPred,Finset.forall_mem_insert]
   erw [mem_half,dual_inner]
   tauto
 convert finite k.faces using 1
 ext x
 exact and_congr Iff.rfl (Sector.interior_cone_faces (K:=k) (p:=mom ι x))
lemma slice (j:Set (Slope ι)) (hj:MeasurableSet j):
  (frame a).mass ((Frame.slab (frame a) b)∩(slope∘mom ι) ⁻¹' j)=b.mu*(angular ι).real j:=by
 let f:=(Ioo b.a b.b).indicator (fun _=>(1:ℝ≥0∞))
 let γ:=(∫⁻ r,ENNReal.ofReal ((r^2)⁻¹)*f r).toReal
 have integral (s:Set (Slope ι)) (hs:MeasurableSet s):
   (frame a).mass ((Frame.slab (frame a) b)∩(slope∘mom ι) ⁻¹' s)= γ*(angular ι).real s:=by
  let Y:Set (Space ι):=(Frame.slab (frame a) b)∩(slope∘mom ι) ⁻¹' s
  change ((Λ (Space ι)) Y).toReal=_
  have m:MeasurableSet Y:=((frame a).slab_cell b).isOpen.measurableSet.inter
   (hs.preimage (measurable_slope.comp (mom ι).continuous.measurable))
  let g:=s.indicator (fun _=>(1:ℝ≥0∞))
  have e:(Λ (Space ι)) Y= ∫⁻ p,f (mom ι p none)*g (slope (mom ι p)) ∂(Λ (Space ι)):=by
   rw [show (Λ (Space ι)) Y= ∫⁻ p,Y.indicator (fun _=>1) p ∂(Λ (Space ι)) by rw [lintegral_indicator m,
    setLIntegral_const,one_mul]]
   refine lintegral_congr fun p=> ?_
   rw [show Y=(fun p:Space ι=>mom ι p none) ⁻¹' Ioo b.a b.b∩_ from rfl]
   simp only [f,g,indicator,mem_inter_iff,mem_preimage,Function.comp_apply]
   split_ifs<;> simp_all only [zero_mul,one_mul]<;> tauto
  rw [e,lambda_mul (f:=f) (g:=g) (Measurable.indicator measurable_const measurableSet_Ioo)
   (fun _ h=>indicator_of_notMem (fun u=>(b.pos.trans (Set.mem_Ioo.mp u).1).not_ge h) _)
   (Measurable.indicator measurable_const hs),ENNReal.toReal_mul]
  rw [show ∫⁻ p,g p ∂angular ι=angular ι s by unfold g;rw [lintegral_indicator hs,
   setLIntegral_const,one_mul]]
  rfl
 have:b.mu= γ:=by
  simpa [Frame.mass_slab] using integral _ MeasurableSet.univ
 rw [this]
 exact integral j hj
lemma mass:(frame a).mass (scope a k b)≤k.mass*b.mu:=by
 rw [mul_comm,Sector.mass,←slice a b k k.compact.measurableSet]
 apply measureReal_mono
 · intro x hx
   exact ⟨hx.1,(Sector.cone_iff (b.pos.trans hx.1.1)).mp (interior_subset hx.2)⟩
 · exact ((measure_mono inter_subset_left).trans_lt
    (by rw [Frame.measure_slab];exact ENNReal.ofReal_lt_top)).ne
end Earshot
end OAI.NumberTheory.EllipticRank.Casting
end
end
namespace OAI.NumberTheory.RankCircuits.WPrism
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def I (x:P.T):P.Lattice:=
 (Ideal.span ({P.ι x}:Set P.F)).restrictScalars P.T
def On (x:P.T) (L:P.Lattice):=P.I x≤L
variable {x y:P.T} {a b:P.F} {L M:P.Lattice}
lemma mem_I:a∈P.I x↔P.atX x a=0:=by
 rw [atX_zero];exact Ideal.mem_span_singleton
lemma I_mono (d:x∣y):P.I y≤P.I x:=
 fun _ h=>P.mem_I.mpr (P.atX_mono_zero d (P.mem_I.mp h))
lemma I_mul (a:P.F) (h:b∈P.I x):a*b∈P.I x:=by
 rw [mem_I,map_mul,P.mem_I.mp h,mul_zero]
lemma I_shift (u:P.Fˣ) (x:P.T):(WPrism.move u (P.I x))=P.I x:=by
 have le (t:P.Fˣ):(WPrism.move t (P.I x))≤P.I x:=shift_le.mpr (fun _ h=>P.I_mul _ h)
 exact le_antisymm (le _) <|
  (shift_le_shift u⁻¹).mp (by rw [shift_inv];exact le _)
lemma mem_pad:a∈L⊔P.I x↔∃b∈L,P.atX x a=P.atX x b:=by
 constructor
 · rintro h
   obtain ⟨b,hb,c,hc,rfl⟩:=Submodule.mem_sup.mp h
   exact ⟨b,hb,by rw [map_add,P.mem_I.mp hc,add_zero]⟩
 · rintro ⟨b,hb,e⟩
   have h:a-b∈P.I x:=by rw [mem_I,map_sub,e,sub_self]
   exact Submodule.mem_sup.mpr ⟨b,hb,a-b,h,add_sub_cancel ..⟩
namespace On
variable {P}
lemma mono (h:P.On x L) (l:L≤M):P.On x M:=le_trans h l
lemma enlarge (h:P.On x L) (d:x∣y):P.On y L:=
 (P.I_mono d).trans h
lemma inf (h:P.On x L) (k:P.On x M):P.On x (L⊓M):=le_inf h k
lemma shift (h:P.On x L) (u:P.Fˣ):P.On x ((WPrism.move u L)):=by
 unfold On
 rw [←P.I_shift u]
 exact shift_mono _ h
lemma of_zero (h:P.On x L) (e:P.atX x a=0):a∈L:=
 h (P.mem_I.mpr e)
lemma of_eq (h:P.On x L) (e:P.atX x a=P.atX x b) (k:b∈L):a∈L:=by
 have v:a∈L⊔P.I x:=P.mem_pad.mpr ⟨_,k,e⟩
 rwa [sup_eq_left.mpr h] at v
lemma scale_le (h:P.On x M) (e:P.atX x a=P.atX x b) (k:(WPrism.scale b L)≤M):(WPrism.scale a L)≤M:=
 WPrism.scale_le.mpr fun t ht=>
  h.of_eq (by rw [map_mul,map_mul,e]) (k (in_scale b ht))
end On
lemma On.scale_box {P:WPrism v J} {x:P.T} {L:P.Lattice}
   (h:P.On x L) {u:P.Fˣ} {a b:P.T} (e:a∈box x b) (bu:(u:P.F)=P.ι b):
   (WPrism.scale (P.ι a) L)≤(WPrism.move u L):=by
 obtain ⟨i,j,rfl⟩:=mem_box.mp e
 apply (h.shift u).scale_le (b:=(u:P.F)*P.ι j)
 · simp [bu,P.atX_self]
 · rw [scale_mul,unit_scale]
   exact shift_mono _ (scale_ι _ _)
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {w:World S p α} {l:WLabel S} {a h:ℝ} {f:α→Ainf p}
lemma hit_def:w.Hit l a h f↔
  ∀V:Set l.F.M,IsCell V→V⊆l.U→∀b,
   (∀q∈V,b≤a+q.fst*h)→W.Deep l.k b (w.proj l.F V f):=
 Iff.rfl
lemma proj_smul (w:World S p α) (E:Frame S) (V:Set E.M)
  (t:Ainf p) (f:α→Ainf p):
  w.proj E V (t•f)=W.scalar w.M.A t*w.proj E V f:=by
 rw [map_smul,Algebra.smul_def]
 rfl
lemma hit_smul (hf:w.Hit l a h f) (t:Ainf p):w.Hit l a h (t•f):=by
 rw [hit_def] at*
 intro V c s b d
 rw [proj_smul]
 exact (hf V c s b d).mul_left _
lemma hit_zero:w.Hit l a h 0:=by
 rw [hit_def]
 intro _ _ _ _ _
 rw [map_zero]
 exact W.deep_zero
lemma hit_empty (hz:l.k=0):w.Hit l a h f:=by
 rw [hit_def,hz]
 exact fun _ _ _ _ _=>W.deep_empty
lemma hit_p:w.Hit l a h ((p.val:Ainf p)•f)↔w.Hit {l with k:=l.k-1} a h f:=by
 rcases l with ⟨_,_,_,_,(_|_)⟩
 · exact iff_of_true (hit_empty rfl) (hit_empty rfl)
 · simp only [hit_def,proj_smul,map_natCast,W.deep_p_mul,Nat.add_sub_cancel]
lemma hit_p_pow (n:ℕ):
  w.Hit l a h ((p.val:Ainf p)^n•f)↔w.Hit {l with k:=l.k-n} a h f:=by
 induction n generalizing l with
 | zero=>simp
 | succ n ih=>rw [pow_succ',mul_smul,hit_p,ih];simp [Nat.sub_sub,add_comm]
lemma hit_teich {t:Ainf p} {g:ℝ} (ht:W.IsTeich t)
   (e: ‖W.ghost 0 t‖ =Real.exp (-g)):
   w.Hit l a h (t•f)↔w.Hit l (a-g) h f:=by
 simp only [hit_def,proj_smul,W.deep_scalar_mul ht e]
 constructor
 · intro d V c s b k
   simpa using d V c s (b+g) (fun q m=>by linarith [k q m])
 · intro d V c s b k
   exact d V c s _ (fun q m=>by linarith [k q m])
end
end OAI.NumberTheory.RankCircuits.WPrism
end
section
namespace OAI.NumberTheory.RankCircuits.Assembly.Param
theorem ext {x y:Param} (h:x.h=y.h) (v:x.v=y.v) (θ:x.θ=y.θ) (c:x.c=y.c):x=y:=by
 cases x;cases y;simp_all
theorem ext_iff {x y:Param}:x=y↔x.h=y.h∧x.v=y.v∧x.θ=y.θ∧x.c=y.c:=
 ⟨by rintro rfl;simp,fun ⟨h,v,t,c⟩=>ext h v t c⟩
end OAI.NumberTheory.RankCircuits.Assembly.Param
end
