import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D020
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D021
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D022
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I ze x (fun _=>()) w models_empty
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open Transfer.Prog
private abbrev gridAt (z:Frame):=Inv.Palette.g (Frame.toPalette z)
namespace Input
open Classical
variable (z:Input) {I:NSA.Obj.{0}}
private abbrev ea51 (a:z.shapes):=(zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a)
private abbrev eb51 (a b:z.shapes):=(zu (fun q=>Shape (gridAt q.1.2)) (z.ea51 a) b)
set_option maxHeartbeats 350000 in
theorem legal_eval:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @eval z I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R r a ha
 have M:=((z.legal_many.map h).reindex r).app ha
 apply plot_fun
 intro P s w hw
 apply plot_fun
 intro J t i hi
 let T:=fun j:J=>X (r (s (t j)))
 have L:Plot T:=((h.reindex r).reindex s).reindex t
 letI:∀ j,Testable (T j):=fun j=>@Scale.Small.testable z.G (T j) (a (s (t j)))
 have U:Plot (fun j:J=>(z.many (w (t j))).val):=((M.reindex s).app hw).reindex t
 have V:Plot (fun j:J=>(w (t j) (i j)).val):=(hw.reindex t).app hi
 have D:Plot (fun j:J=>z.skeleton (w (t j))):=plot_opack L (legal_auto z.shapes J)
  (plot_fun fun _ p _ k=>((hw.reindex t).reindex p).app k)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) U) V) L) D) hi)
set_option maxHeartbeats 350000 in
theorem legal_single:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @single z I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R r a ha
 have M:=((z.legal_many.map h).reindex r).app ha
 apply plot_fun
 intro P s w hw
 apply plot_fun
 intro J t i hi
 let T:=fun j:J=>X (r (s (t j)))
 have L:Plot T:=((h.reindex r).reindex s).reindex t
 letI:∀ j,Testable (T j):=fun j=>@Scale.Small.testable z.G (T j) (a (s (t j)))
 have U:Plot (fun j:J=>(z.many (w (t j))).val):=((M.reindex s).app hw).reindex t
 have V:Plot (fun j:J=>(w (t j) (i j)).val):=(hw.reindex t).app hi
 have D:Plot (fun j:J=>z.skeleton (w (t j))):=plot_opack L (legal_auto z.shapes J)
  (plot_fun fun _ p _ k=>((hw.reindex t).reindex p).app k)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) V) U) L) D) hi)
set_option maxHeartbeats 350000 in
theorem legal_tuple:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @tuple z I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R r a ha
 have M:=((z.legal_many.map h).reindex r).app ha
 apply plot_fun
 intro P s b hb
 apply plot_fun
 intro J t w hw
 apply plot_fun
 intro K u f hf
 let T:=fun j:K=>X (r (s (t (u j))))
 have L:Plot T:=(((h.reindex r).reindex s).reindex t).reindex u
 letI:∀ j,Testable (T j):=fun j=>@Scale.Small.testable z.G (T j) (a (s (t (u j))))
 have U:Plot (fun j:K=>(z.many (w (u j))).val):=
  ((((M.reindex s).reindex t).app hw).reindex u)
 have V:Plot (fun j:K=>(b (t (u j))).val):=(hb.reindex t).reindex u
 have D:Plot (fun j:K=>z.skeleton (w (u j))):=plot_opack L (legal_auto z.shapes K)
  (plot_fun fun _ p _ k=>((hw.reindex u).reindex p).app k)
 have N:Plot (fun j:K=>opack (fun i=>ibox (f j i))):=plot_opack L (legal_auto _ K)
  (plot_fun fun _ p _ k=>plot_ibox ((hf.reindex p).app k))
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) V) U) L) D) N)
set_option maxHeartbeats 350000 in
theorem legal_diag:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=>z.diag I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R r a ha
 have M:=((z.legal_many.map h).reindex r).app ha
 apply plot_fun
 intro P s b hb
 have L:=h.reindex r
 have A:Plot (fun j:P=>fun _:X (r (s j))=>b j):=plot_fun fun _ t _ _=>hb.reindex t
 have B:Plot (fun j:P=>(z.many (fun _:X (r (s j))=>b j)).val):=(M.reindex s).app A
 have C:Plot (fun j:P=>(b j).val):=hb
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) C) B) (L.reindex s))
set_option maxHeartbeats 350000 in
theorem legal_subtotal:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @subtotal z I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R r a ha
 have M:=((z.legal_many.map h).reindex r).app ha
 apply plot_fun
 intro P s b hb
 apply plot_fun
 intro J t i hi
 have L:=h.reindex r
 have A:Plot (fun j:P=>fun _:X (r (s j))=>b j):=plot_fun fun _ t _ _=>hb.reindex t
 have B:Plot (fun j:P=>(z.many (fun _:X (r (s j))=>b j)).val):=(M.reindex s).app A
 have C:Plot (fun j:P=>(b j).val):=hb
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) (B.reindex t)) (C.reindex t)) ((L.reindex s).reindex t)) hi)
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 2048 in
structure Thin {plain:Bool} (z:Plates plain):Prop where
 mod:z.G.Mod (hlog (hcard z.L))
 test:Testable z.L
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev Y (s:Slot) (m:Mode):=z.Y s t.p m
set_option synthInstance.maxSize 2048 in
abbrev vv (s:Slot) (m:Mode) (A:z.mat):(t.Y s m).End:=z.verY s t.p m m A
set_option synthInstance.maxSize 2048 in
abbrev lane (s:Slot) (m:Mode) (A:zMat z.L):(t.Y s m).End:=
 t.vv s m (z.front A)
set_option synthInstance.maxSize 2048 in
abbrev proj (s:Slot) (m:Mode) (c:Pas.Swatch z.L):=t.lane s m (zMask c)
open NSA.Transfer.Prog Matrix NSA.HMatrix
open NSA.Pin21
private theorem mask41 {I:Probe} {s:I→ NSA.Obj.{0}} {d:∀i,HIdx (s i)} {x:∀i,Pas.Swatch (s i)}
  (u:Plot s) (v:Plot d) (w:Plot x):Plot (fun i=>@zMask (s i) (d i) (x i)):=by
 let C (i:I):=ad (ad (ad (ad start (s i)) (x i)) (@idxFin (s i) (d i))) (@idxDec (s i) (d i))
 let F (t:(d:(c:(b:(_:Unit)× Type)× (b.2→ Bool))× Fintype c.1.2)× DecidableEq d.1.1.2):=
  Matrix t.1.1.1.2 t.1.1.1.2 ℤ
 let f:∀t,F t:=(fun η=> letI:=η.1.2; letI:=η.2; diagonal (fun s=> if η.1.1.2 s then 1 else 0))
 have m (i:I):NSA.Transfer.Prog.Fits _ F f (C i).e (zMat (s i)):=by
  obtain ⟨j,r,h⟩:=(C i).ok
  exact fits _ _ _ _ _ _ ((C i).sound h) ((im (C i) (zMat (s i))).val.get h)
 have g:Plot (fun i=>(C i).e):=by
  dsimp only [C,ad,extend,start]
  exact plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot u) w)
   ((legal_idxFin.map u).app v)) ((legal_idxDec.map u).app v)
 exact plot_read _ _ _ (h:=m) g
private lemma frontPlot41 {I:Probe} {A:I→zMat z.L} (w:Plot A):Plot (fun i=>z.front (A i)):=by
 have l:Plot (fun i=>z.squareInt (A i)):=by
  simp only [Params.squareInt,Image.pick,ad,extend,start]
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot (legal_auto z.L I)) w)
 unfold Params.front Params.fromInt
 exact plot_read _ _ _ (plot_push _ _ (legal_all _).plot l)
set_option synthInstance.maxSize 2048 in
lemma legal_y:Legal t.Y:=by
 refine legal_fun fun _ _ s=>plot_fun fun I r _ m=>?_
 exact ((z.legal_Y.map (s.reindex r)).app (legal_auto t.p I)).app m
set_option synthInstance.maxSize 2048 in
lemma legal_vv:Legal t.vv:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ m=>plot_fun fun I u _ A=>?_
 exact ((((z.legal_verY.map ((s.reindex r).reindex u)).app (legal_auto t.p I)).app
  (m.reindex u)).app (m.reindex u)).app A
set_option synthInstance.maxSize 2048 in
lemma legal_lane:Legal t.lane:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ m=>plot_fun fun I u _ A=>?_
 exact ((t.legal_vv.map ((s.reindex r).reindex u)).app (m.reindex u)).app (frontPlot41 A)
set_option synthInstance.maxSize 2048 in
lemma legal_proj:Legal t.proj:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ m=>plot_fun fun I u _ c=>?_
 exact ((t.legal_lane.map ((s.reindex r).reindex u)).app (m.reindex u)).app
  (mask41 (legal_auto z.L I) (legal_auto (inferInstance:HIdx z.L) I) c)
private lemma imul41 {T:Type} (R:Type) [Ring R] (P Q:Matrix T T ℤ) (a b:Fintype T):
  icast R (letI:=a; P*Q)=(letI:=b; icast R P*icast R Q):=by
 obtain rfl:a=b:=Subsingleton.elim ..
 letI:=a
 exact icast_mul R P Q
section
variable (z)
open Classical
set_option synthInstance.maxSize 2048 in
omit [HIdx z.L] in
lemma front_zero:z.front 0= 0:=by
 refine (ask (ad (ad start z.L) z.k) _).use ?_
 rintro ⟨⟨_,L⟩,K⟩
 change (0:Matrix L L ℤ).map (Int.castRingHom K.K)= (0:Matrix L L K.K)
 ext i j;change (Int.castRingHom K.K) 0=0;exact map_zero _
set_option synthInstance.maxSize 2048 in
omit [HIdx z.L] in
lemma front_add (A B:zMat z.L):z.front (A+B)= z.front A+ z.front B:=by
 refine (ask (ad (ad (ad (ad start z.L) z.k) A) B) _).use ?_
 rintro ⟨⟨⟨⟨_,L⟩,K⟩,A⟩,B⟩;ext;simp
open NSA.ShelfModel NSA.Transfer NF Filter
section
variable {j:Stage} {s:Sample→Type} {K:Sample→StationField}
 {f:∀l,Fintype (s l)} {d:∀l,DecidableEq (s l)}
 {A B:zMat z.L} {M N:∀l,Matrix (s l) (s l) ℤ}
private lemma rfront41 (a:Rep j z.L s) (k:Rep j z.k K) (h:Rep j A M):
  Rep j (z.front A) (fun l=>icast (K l).K (M l)):=by
 have g:Rep j (z.squareInt A) M:=by
  unfold Params.squareInt Image.pick
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model a) h)
 unfold Params.front Params.fromInt
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ a k) g)
private lemma rone41 (a:Rep j z.L s) (u:Rep j (idxFin (I:=z.L)) f)
  (v:Rep j (idxDec (I:=z.L)) d):
  Rep j (1:zMat z.L) (fun l=>letI:=d l;(1:Matrix (s l) (s l) ℤ)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model a) u) v)
private lemma rmul41 (a:Rep j z.L s) (u:Rep j (idxFin (I:=z.L)) f)
  (v:Rep j (idxDec (I:=z.L)) d) (h:Rep j A M) (l:Rep j B N):
  Rep j (A*B) (fun i=>letI:=f i; M i*N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (NSA.P743Read.model₂ a a) a) u) v) h) l)
private lemma ione41 {T:Type} (R:Type) [Ring R] (a b:DecidableEq T):
  icast R (letI:=a;(1:Matrix T T ℤ))=(letI:=b;(1:Matrix T T R)):=by
 obtain rfl:a=b:=Subsingleton.elim ..
 letI:=a
 exact icast_one R
private lemma one41 (a:Rep j z.L s) (k:Rep j z.k K) (u:Rep j (idxFin (I:=z.L)) f)
  (v:Rep j (idxDec (I:=z.L)) d):z.front 1=1:=by
 refine ((rfront41 z a k (rone41 z a u v)).eq_iff (rep_matrixOne k a)).mpr ?_
 exact Eventually.of_forall fun i=>ione41 (K i).K (d i) (Classical.typeDecidableEq (s i))
private lemma mul41 (a:Rep j z.L s) (k:Rep j z.k K) (u:Rep j (idxFin (I:=z.L)) f)
  (v:Rep j (idxDec (I:=z.L)) d) (h:Rep j A M) (l:Rep j B N):
  z.front (A*B)= z.front A* z.front B:=by
 have b:∀i,Finite (s i):=fun i=>by letI:=f i;infer_instance
 have r:=rep_mmul k a a a (rfront41 z a k h) (rfront41 z a k l) z.finite.out b
 refine ((rfront41 z a k (rmul41 z a u v h l)).eq_iff r).mpr ?_
 exact Eventually.of_forall fun i=>imul41 (K i).K (M i) (N i) (f i) (@Fintype.ofFinite _ (b i))
end
set_option synthInstance.maxSize 2048 in
lemma front_one:z.front 1= 1:=by
 let C:=ad (ad (ad (ad start z.L) z.k) (idxFin (I:=z.L))) (idxDec (I:=z.L))
 obtain ⟨j,s,g⟩:=C.ok
 exact one41 z g.1.1.1.2 g.1.1.2 g.1.2 g.2
set_option synthInstance.maxSize 2048 in
lemma front_mul (A B:zMat z.L):z.front (A*B)= z.front A* z.front B:=by
 let C:=ad (ad (ad (ad start z.L) z.k) (idxFin (I:=z.L))) (idxDec (I:=z.L))
 obtain ⟨j,s,g⟩:=(ad (ad C A) B).ok
 exact mul41 z g.1.1.1.1.1.2 g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2
end
variable [Pages z] {s:Slot} {m:Mode} (hs:z.Live s) (hm:z.Valid m)
set_option synthInstance.maxSize 2048 in
lemma flies (s:Slot) (m:Mode) (A:zMat z.L):
 z.FliesV s t.p m m (z.front A):=(z.ok_fromInt _).flies ..
include hs hm
set_option synthInstance.maxSize 2048 in
lemma lane_zero:t.lane s m 0= 0:=by
 rw [lane,vv,front_zero,z.verY_zero hs t.has hm hm]
set_option synthInstance.maxSize 2048 in
lemma lane_add (A B:zMat z.L):
  t.lane s m (A+B)= t.lane s m A+ t.lane s m B:=by
 rw [lane,front_add]
 exact z.verY_add hs t.has hm hm (t.flies ..) (t.flies ..)
set_option synthInstance.maxSize 2048 in
lemma lane_one:t.lane s m 1= 1:=by
 rw [lane,front_one]
 exact z.verY_one hs t.has hm
set_option synthInstance.maxSize 2048 in
lemma lane_mul (A B:zMat z.L):
  t.lane s m (A*B)= (t.lane s m A).comp (t.lane s m B):=by
 rw [lane,front_mul]
 exact z.verY_mul hs t.has hm hm hm (t.flies ..) (t.flies ..)
open Classical
omit hs hm in
set_option maxHeartbeats 900000 in
private lemma pm41 {I:Probe} {A B:I→zMat z.L} (a:Plot A) (b:Plot B):
  Plot (fun i=>A i*B i):=by
 change Plot (fun i=>HMatrix.mul (A i) (B i))
 simp only [HMatrix.mul,Image.pick,ad,extend,start]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot a) b)
set_option synthInstance.maxSize 2048 in
def board (hs:z.Live s) (hm:z.Valid m):Board z.L (t.Y s m) where
 seat:=t.lane s m
 mount A B:=⟨t.lane s m (if A* B= 1∧ B* A= 1 then A else 1),by
  split
  · rename_i h
    exact Hom.bijective_of_inverse (t.lane s m B)
     (fun x=> by rw [← Hom.comp_apply, ← t.lane_mul hs hm,h.2,t.lane_one hs hm]; simp)
     (fun x=> by rw [← Hom.comp_apply, ← t.lane_mul hs hm,h.1,t.lane_one hs hm]; simp)
  · rw [t.lane_one hs hm]
    exact (1:(t.Y s m).Aut).bijective⟩
 seat_legal:=(t.legal_lane.app (legal_all s)).app (legal_all m)
 mount_legal:=by
  refine legal_fun fun _ A a=>plot_fun fun I r B b=>?_
  have u:=a.reindex r
  have id:=legal_auto (1:zMat z.L) I
  have eq:=legal_internal_eq.map (legal_auto (zMat z.L) I)
  have c:=(legal_and.map ((eq.app (pm41 (z:=z) u b)).app id)).app ((eq.app (pm41 (z:=z) b u)).app id)
  exact ((t.legal_lane.app (legal_all s)).app (legal_all m)).map (plot_ite c u id)
set_option synthInstance.maxSize 2048 in
lemma covers:(t.board hs hm).Covers fun _=> True where
 cheap _:=trivial
 add _ _:=t.lane_add hs hm ..
 mul _ _:=t.lane_mul hs hm ..
 one:=t.lane_one hs hm
 mount _ _ h k:=by simp only [board,ite_eq_left (And.intro h k)]
set_option synthInstance.maxSize 2048 in
lemma proj_idem (c):(t.proj s m c).comp (t.proj s m c)= t.proj s m c:=
 (t.covers hs hm).mask_idem c
set_option synthInstance.maxSize 2048 in
lemma proj_rank (hz:Thin z) (c):
  (t.proj s m c).rank= (t.Y s m).dim* z.G.res (density c):=
 have:=hz.test
 (t.covers hs hm).rank_mask hz.mod c
set_option synthInstance.maxSize 2048 in
lemma proj_rank_comp (hz:Thin z) (f:(t.Y s m).End)
   (cross: ∀ A,(t.lane s m A).comp f= f.comp (t.lane s m A)) (c):
   ((t.proj s m c).comp f).rank= f.rank* z.G.res (density c):=by
 have:=hz.test
 have l:Legal (fun d=>((t.proj s m d).comp f).range):=by
   refine legal_fun fun I _ h=>?_
   have y:=legal_auto (t.Y s m) I
   have g:=((t.legal_proj.app (legal_all s)).app (legal_all m)).map h
   exact ((Hom.legal_range.map y).app y).app (((((Hom.legal_comp.map y).app y).app y).app g).app (legal_auto f I))
 rw [Hom.rank,(t.covers hs hm).pack_sub hz.mod
   (U:=fun d=> ((t.proj s m d).comp f).range) l _ c, ← density_rexpect_mul]
 · apply congrArg
   funext i
   rw [← Hom.rank]
   obtain e|e:c i= std true∨ c i= std false:=by
     refine (ask (ad (ad (ad start z.L) c) i) _).use ?_
     rintro ⟨⟨⟨_,L⟩,c⟩,i⟩
     exact (show ∀ x:Bool,x=true∨x=false from fun x=>by cases x<;> simp) (c i)
   · rw [ite_eq_left e,e,show t.proj s m _= Hom.id _ from (t.covers hs hm).mask_true,Hom.id_comp]
   · rw [e,ite_eq_right (by simp),
      show t.proj s m _= 0 from (t.covers hs hm).mask_false,show (0:(t.Y s m).End).comp f= 0 by apply Hom.ext;intro x;simp,end_rank_zero]
 · intro A c d _ fits
   have slide:(t.lane s m A).comp (t.proj s m c)= (t.proj s m d).comp (t.lane s m A):=
     (t.covers hs hm).slide_mask trivial fits
   change (t.lane s m A).image _≤ _
   rw [Hom.range, ← Hom.image_comp, ← Hom.comp_assoc,slide,Hom.comp_assoc,cross,
     ← Hom.comp_assoc,Hom.image_comp]
   exact Hom.image_le_range ..
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev can (s:Slot):=t.Y s .canon
set_option synthInstance.maxSize 2048 in
abbrev sep (s:Slot):=t.Y s .sep
set_option synthInstance.maxSize 2048 in
abbrev change (s:Slot):(OAI.NumberTheory.RankCircuits.HX.Hom (t.can s) (t.sep s)):=z.changeY s t.p .canon .sep
set_option synthInstance.maxSize 2048 in
abbrev steps:=z.gapBill t.s t.p .sep .canon
set_option synthInstance.maxSize 2048 in
abbrev clear:=z.vertical t.p (z.powMat t.p t.steps)
set_option synthInstance.maxSize 2048 in
abbrev R (s:Slot):(OAI.NumberTheory.RankCircuits.HX.Hom (t.sep s) (t.can s)):=z.fly s t.p .sep .canon t.clear
set_option synthInstance.maxSize 2048 in
abbrev walk (s:Slot):(t.can s).End:=z.powY s t.p .canon t.steps
set_option synthInstance.maxSize 2048 in
abbrev wall:=t.C.range
set_option synthInstance.maxSize 2048 in
abbrev late (s:Slot):=(t.sep s).rollIm (z.B/ 2)
set_option synthInstance.maxSize 2048 in
lemma legal_change:Legal t.change:=by
 refine legal_fun fun I _ a=>?_
 exact (((z.legal_changeY.map a).app (legal_auto t.p I)).app (legal_auto Mode.canon I)).app (legal_auto Mode.sep I)
set_option synthInstance.maxSize 2048 in
lemma legal_can:Legal t.can:=by
 refine legal_fun fun I _ a=>?_
 exact (t.legal_y.map a).app (legal_auto Mode.canon I)
set_option synthInstance.maxSize 2048 in
lemma legal_sep:Legal t.sep:=by
 refine legal_fun fun I _ a=>?_
 exact (t.legal_y.map a).app (legal_auto Mode.sep I)
set_option synthInstance.maxSize 2048 in
lemma legal_R:Legal t.R:=by
 refine legal_fun fun I _ a=>?_
 exact ((((z.legal_fly.map a).app (legal_auto t.p I)).app (legal_auto Mode.sep I)).app (legal_auto Mode.canon I)).app (legal_auto t.clear I)
set_option synthInstance.maxSize 2048 in
lemma legal_walk:Legal t.walk:=by
 refine legal_fun fun I _ a=>?_
 exact (((z.legal_powY.map a).app (legal_auto t.p I)).app (legal_auto Mode.canon I)).app (legal_auto t.steps I)
set_option synthInstance.maxSize 2048 in
lemma load_steps:z.d.Mod (z.load t.steps):=
 z.mod_gapBill t.live t.has z.valid_sep z.valid_canon
variable [Pages z]
set_option synthInstance.maxSize 2048 in
lemma flies_change (s):z.Sub s t.p .canon .sep:=
 z.sub_shape Mode.sep.shape_min (by simp) s t.p
section
variable {s:Slot} (h:s≤ t.s)
include h
set_option synthInstance.maxSize 2048 in
lemma flies_R:z.Flies s t.p .sep .canon t.clear:=
 z.flies_res t.live h (z.flies_gapBill ..)
set_option synthInstance.maxSize 2048 in
lemma R_change:(t.R s).comp (t.change s)= t.walk s:=
 z.fly_changeY (t.live.mono h) t.has z.valid_canon z.valid_sep z.valid_canon
  (t.flies_R h) (t.flies_change s)
set_option synthInstance.maxSize 2048 in
lemma change_v {M} (g:z.k.IntegralAt t.p M):
  (t.change s).comp (t.vv s .canon M)= (t.vv s .sep M).comp (t.change s):=
 (z.changeY_fly (t.live.mono h) t.has z.valid_canon z.valid_canon z.valid_sep
  (t.flies_change s) (z.fliesV g ..)).trans
  (z.fly_changeY (t.live.mono h) t.has z.valid_canon z.valid_sep z.valid_sep
   (z.fliesV g ..) (t.flies_change s)).symm
set_option synthInstance.maxSize 2048 in
lemma change_lane (A):
  (t.change s).comp (t.lane s .canon A)= (t.lane s .sep A).comp (t.change s):=
 t.change_v h ((z.ok_fromInt _).integralAt _)
set_option synthInstance.maxSize 2048 in
lemma R_v {M} (g:z.k.IntegralAt t.p M):
  (t.R s).comp (t.vv s .sep M)= (t.vv s .canon M).comp (t.R s):=by
 unfold R vv Plates.verY
 rw [← z.fly_mul (t.live.mono h) t.has z.valid_sep z.valid_sep z.valid_canon
   (t.flies_R h) (z.fliesV g ..),
  ← z.fly_mul (t.live.mono h) t.has z.valid_sep z.valid_canon z.valid_canon
   (z.fliesV g ..) (t.flies_R h),z.powComm]
set_option synthInstance.maxSize 2048 in
lemma R_lane (A):
  (t.R s).comp (t.lane s .sep A)= (t.lane s .canon A).comp (t.R s):=
 t.R_v h ((z.ok_fromInt _).integralAt _)
set_option synthInstance.maxSize 2048 in
lemma walk_lane (A):
  (t.walk s).comp (t.lane s .canon A)= (t.lane s .canon A).comp (t.walk s):=
 z.powY_fly (t.live.mono h) t.has z.valid_canon z.valid_canon (t.flies ..) _
set_option synthInstance.maxSize 2048 in
lemma late_range:t.late s≤ (t.change s).range:=
 le_trans (Obj.rollIm_anti _ (show z.B/10≤ z.B/2 by linarith only [z.B_pos]))
  (z.change_bar (t.live.mono h) t.has z.valid_canon z.valid_sep (t.flies_change s))
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma late_R:(t.can s).rollIm (z.B/2)≤ (t.R s).range:=by
 refine le_trans (b:=(t.walk s).range) ?_ ?_
 · have pos:=z.gaps.2.2.1
   have bm:z.G.Mod (z.bar/2):=(z.on_r.2.mono z.rG.le).of_between (by linarith only [pos]) (by linarith only [pos])
   have hb:z.B/2= z.G.res (z.bar/2):=by
    have e:=Scale.res_add bm bm
    rw [add_halves] at e
    unfold Params.B
    rw [e,add_self_div_two]
   rw [hb]
   have hs:=t.live.mono h
   have hp:=t.has
   apply z.le_powY_range hs hp z.valid_canon bm
   apply AlmostLE.of_le
   rw [Params.fare_eq]
   have small:z.d.Mod z.slotCap:=by
    have h1:z.u.mid (z.u.mid z.basic)< z.u.mid z.basic:=z.gaps_slotCap.2.2
    have h2:z.u.mid z.basic< z.d:=z.gaps_floorWide.2.2
    exact Scale.le_def.mp (h1.trans h2).le
   have inv:=small.of_between (inv_pos.mpr s.a_pos).le hs.2.1
   have st:=small.of_between s.t_pos.le hs.2.2
   have lg:=(z.log_mod t.p hp).mono z.gaps_d.1.le
   have fl:z.d.Mod Mode.canon.flag:=by
    unfold Mode.flag
    split
    · exact z.d.mod_zero
    · exact z.d.mod_one
   have k:=(t.load_steps.mul lg).add ((st.mul lg).mul fl)
   have w:=(k.add k).mul inv
   by_contra! lt
   apply z.gaps_d.2
   refine w.of_between pos.le ?_
   rw [←div_eq_mul_inv,le_div_iff₀ s.a_pos]
   linarith only [lt]
 · rw [← t.R_change h,Hom.range,Hom.image_comp]
   exact Hom.image_le_range ..
set_option synthInstance.maxSize 2048 in
lemma free_can:(t.can s).Free z.B (z.unit* z.G.res s.mu):=
 z.free_Y_mass (t.live.mono h) t.has z.valid_canon
set_option synthInstance.maxSize 2048 in
lemma free_sep:(t.sep s).Free z.B (z.unit* z.G.res s.mu):=
 z.free_Y_mass (t.live.mono h) t.has z.valid_sep
set_option synthInstance.maxSize 2048 in
lemma R_ker:(t.R s).ker≤ t.late s:=by
 have k:=Hom.ker_suffix (t.free_sep h) (t.free_can h) (t.late_R h)
 rwa [sub_half] at k
end
set_option synthInstance.maxSize 2048 in
lemma late_wall:t.late t.s≤ t.wall:=t.late_range le_rfl
set_option synthInstance.maxSize 2048 in
lemma v_wall {M} (g:z.k.IntegralAt t.p M) (h:(t.vert M).Bijective):
  (t.vert M).image t.wall= t.wall:=by
 refine Obj.Sub.eq_of_le_of_dim_ge ?_ (h.1.dim_image _).ge
 change (t.vv _ _ _).image ((t.change _).image ⊤)≤ _
 rw [← Hom.image_comp, ← t.change_v le_rfl g,Hom.image_comp]
 exact Hom.image_le_range ..
end Deck
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev cut:=z.notch t.s
set_option synthInstance.maxSize 2048 in
abbrev trim (i:(fixed ℕ)):=z.resY t.s (t.cut i) t.p .canon
set_option synthInstance.maxSize 2048 in
abbrev tail (i:(fixed ℕ)):=z.tailY t.s t.p .canon i
set_option synthInstance.maxSize 2048 in
abbrev endSep (i:(fixed ℕ)):=z.tailY t.s t.p .sep i
set_option synthInstance.maxSize 2048 in
abbrev tailMass (i:(fixed ℕ)):=
 z.unit* z.G.res t.s.mu- z.unit* z.G.res (t.cut i).mu
set_option synthInstance.maxSize 2048 in
lemma legal_cut:Legal t.cut:=by
 refine legal_fun fun I _ a=>?_
 exact (z.legal_notch.map (legal_auto t.s I)).app a
set_option synthInstance.maxSize 2048 in
lemma legal_trim:Legal t.trim:=by
 refine legal_fun fun I _ a=>?_
 exact (((z.legal_resY.map (legal_auto t.s I)).app (t.legal_cut.map a)).app (legal_auto t.p I)).app (legal_auto Mode.canon I)
set_option synthInstance.maxSize 2048 in
lemma cut_le (i):t.cut i≤ t.s:=z.notch_le ..
set_option synthInstance.maxSize 2048 in
lemma cut_live (i):z.Live (t.cut i):=t.live.mono (t.cut_le i)
variable [Pages z]
set_option synthInstance.maxSize 2048 in
lemma trim_surj (i):(t.trim i).Surjective:=
 z.resY_surj_canon t.live (t.cut_le i) t.has
set_option synthInstance.maxSize 2048 in
lemma free_tail (i):(t.tail i).Free z.B (t.tailMass i):=by
 have r:=Obj.Sub.Free.kernel (t.free_can le_rfl) (t.trim i)
  (k:=z.unit* z.G.res (t.cut i).mu)
 rw [Hom.image_top,(t.trim_surj i).range,top_inf_eq] at r
 exact r (t.free_can (t.cut_le i))
set_option synthInstance.maxSize 2048 in
lemma R_endSep (i):(t.R t.s).image (t.endSep i)≤ t.tail i:=
 z.fly_tailY t.live t.has z.valid_sep z.valid_canon (t.flies_R le_rfl) i
set_option synthInstance.maxSize 2048 in
lemma return_suffix {i} {U:t.Sep.Sub} (h:U≤ t.endSep i)
  (k:U.Free z.B (t.tailMass i)):
  (t.R t.s).preimage (t.tail i)≤ U⊔ t.late t.s:=by
 have r:=Hom.preimage_suffix (t.free_sep le_rfl) (t.free_can le_rfl)
  k (t.free_tail i) (t.late_R le_rfl)
  ((Hom.image_mono _ h).trans (t.R_endSep i))
 rwa [sub_half] at r
set_option synthInstance.maxSize 2048 in
lemma trim_lane (i A):
  (t.trim i).comp (t.lane t.s .canon A)=
   (t.lane (t.cut i) .canon A).comp (t.trim i):=
 z.resY_fly t.live (t.cut_le i) t.has z.valid_canon z.valid_canon (t.flies ..)
set_option synthInstance.maxSize 2048 in
lemma v_tail (i) {M} (g:z.k.IntegralAt t.p M) {x:t.Can.El ⊤} (hx:((t.tail i).contains x)):
  ((t.tail i).contains (t.vv t.s .canon M x)):=
 Hom.image_le_iff.mp
  (z.fly_tailY t.live t.has z.valid_canon z.valid_canon (z.fliesV g ..) i) hx
set_option synthInstance.maxSize 2048 in
lemma lane_tail (A) {i} {x:t.Can.El ⊤} (hx:((t.tail i).contains x)):
  ((t.tail i).contains (t.lane t.s .canon A x)):=
 t.v_tail i ((z.ok_fromInt _).integralAt _) hx
set_option synthInstance.maxSize 2048 in
lemma tail_anti {i j} (h:i≤ j):t.tail j≤ t.tail i:=
 z.tailY_anti t.live t.has z.valid_canon h
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 2048 in
structure Stencil where
 n:(fixed ℕ)
 bucket:Line (fixed ℕ)
 time:Line (fixed ℕ)
 bucket_mono:Monotone (fun i:(fixed ℕ)=> bucket i)
 time_mono:Monotone (fun i:(fixed ℕ)=> time i)
 bound (i:(fixed ℕ)):bucket i< n
namespace Stencil
variable (a:Stencil)
set_option synthInstance.maxSize 2048 in
abbrev I:=HFin a.n
set_option synthInstance.maxSize 2048 in
def atTime (i:a.I):(fixed ℕ):=a.time (hval i)
set_option synthInstance.maxSize 2048 in
lemma at_mono {i j:a.I} (h:hval i≤ hval j):a.atTime i≤ a.atTime j:=
 a.time_mono h
set_option synthInstance.maxSize 2048 in
def depth (i:(fixed ℕ)):(fixed ℕ):=a.time (a.bucket i)
set_option synthInstance.maxSize 2048 in
def switch (i:a.I):Button:=
 (Prog.read _ (fun ρ=> ℕ→ Bool) (fun ρ=> fun k=> Decidable.decide ((ρ.1.1.2 k)= (Fin.val ρ.2))) (Prog.push _ (fun ρ=> Fin ρ.2) _ (Prog.push _ (fun ρ=> ℕ) _ (Prog.push Unit (fun ρ=> ℕ→ ℕ) _ Prog.empty a.2) a.1) i) Square.Shield.Button (doneClose _ _ (fun j2=> dischargeFixed _ _ _ a.2 _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ))) (fun y3 h4=> dischargeFixed _ _ _ a.1 _ (rep_std _ ℕ) (fun y5 h6=> discharge _ _ _ i _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6)) (fun r7 y8 h9=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r7)) (Rep.reidx h6 r7)) h9) (rep_std _ (ℕ→ Bool)))))))))
end Stencil
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
variable (a:Stencil)
set_option synthInstance.maxSize 2048 in
abbrev tile (i:a.I):=select t.index (a.switch i)
set_option synthInstance.maxSize 2048 in
def band (j:z.L):(fixed ℕ):=a.bucket (t.index j)
open NSA.Pin35 in
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
lemma selected {i:a.I} {j}:
  t.tile a i j= std true↔ t.band a j= hval i:=by
 unfold tile band select Stencil.switch
 refine (ask (ad (ad (ad (ad (ad (ad start z.L) t.index) a.bucket) a.n) i) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,L⟩,idx⟩,b⟩,n⟩,i⟩,j⟩
 change decide (b (idx j)=i.val)=true↔ b (idx j)=i.val
 exact decide_eq_true_iff
set_option synthInstance.maxSize 2048 in
lemma depth {i:a.I} {j} (h:t.tile a i j= std true):
  a.depth (t.index j)= a.atTime i:=
 congrArg (fun k=> a.time k) ((t.selected a).mp h)
set_option synthInstance.maxSize 2048 in
abbrev P (s:Slot) (m:Mode) (i:a.I):=t.proj s m (t.tile a i)
set_option synthInstance.maxSize 2048 in
lemma legal_P:Legal (t.P a):=by
 have u:Legal a.switch:=by
  refine legal_fun fun _ _ d=>?_
  unfold Stencil.switch
  exact plot_read _ _ _ (plot_push _ _ (legal_all _).plot d)
 have v:Legal (t.tile a):=by
  refine legal_fun fun I _ d=>?_
  unfold tile select
  simp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start]
  exact plot_read _ _ _ (plot_push _ _ (legal_all _).plot (u.map d))
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ m=>plot_fun fun _ q _ i=>?_
 exact ((t.legal_proj.map ((s.reindex r).reindex q)).app (m.reindex q)).app (v.map i)
section
open NSA.Pin21
open Matrix NSA.HMatrix
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
variable {S:NSA.Obj.{0}} [HIdx S] {j:Stage} {L:Sample→Type} {fi:∀i,Fintype (L i)} {di:∀i,DecidableEq (L i)}
 {c d e:Pas.Swatch S} {C D E:∀i,L i→Bool} {A B:zMat S} {M N:∀i,Matrix (L i) (L i) ℤ}
private lemma readMask41 (a:Rep j S L) (u:Rep j (idxFin (I:=S)) fi)
  (v:Rep j (idxDec (I:=S)) di) (w:Rep j c C):
  Rep j (zMask c) (fun i=>letI:=di i;diagonal (fun k=>if C i k then (1:ℤ) else 0)):=by
 unfold zMask Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (NSA.P743Read.model a) w) u) v)
private lemma readMul41 (a:Rep j S L) (u:Rep j (idxFin (I:=S)) fi)
  (v:Rep j (idxDec (I:=S)) di) (h:Rep j A M) (g:Rep j B N):
  Rep j (A*B) (fun i=>letI:=fi i; M i*N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ a a) a) u) v) h) g)
private lemma readNull41 (a:Rep j S L):Rep j (0:zMat S) (fun i=>(0:Matrix (L i) (L i) ℤ)):=
 rep_read _ _ _ _ _ _ _ (NSA.P743Read.model₂ a a)
private lemma readPlus41 (a:Rep j S L) (h:Rep j A M) (g:Rep j B N):
  Rep j (A+B) (fun i=>M i+N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ a a) h) g)
private lemma readCell41 {i k:S} {I K:∀l,L l} (a:Rep j S L) (w:Rep j A M)
  (p:Rep j i I) (q:Rep j k K):Rep j (A i k) (fun l=>M l (I l) (K l)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ a a) w) p) q)
private lemma onMask41 {i:S} {I:∀l,L l} (a:Rep j S L) (w:Rep j c C) (p:Rep j i I):
  Tr j (c i=std true) (fun l=>C l (I l)=true):=
 (rep_ieval a (rep_std _ Bool) w p).eq_iff (rep_std _ true)
private lemma apartMask41 (a:Rep j S L) (b:Rep j c C) (g:Rep j d D)
  (h:∀i,c i=std true→d i=std true→False):
  ∀ᶠ l in NSA.base j,∀i,C l i=true→D l i≠true:=by
 refine (tr_all _ _ (fun i=>c i=std true→¬d i=std true)
  (fun l i=>C l i=true→D l i≠true) a ?_).mp h
 intro i r y p
 exact tr_arrow _ _ _ _ (onMask41 (a.reidx r) (b.reidx r) p)
  (tr_not _ _ (onMask41 (a.reidx r) (g.reidx r) p))
private lemma joinMask41 (a:Rep j S L) (b:Rep j c C) (g:Rep j d D) (k:Rep j e E)
  (h:∀i,c i=std true↔ d i=std true∨ e i=std true):
  ∀ᶠ l in NSA.base j,∀i,C l i=true↔ D l i=true∨ E l i=true:=by
 refine (tr_all _ _ (fun i=>c i=std true↔ d i=std true∨ e i=std true)
  (fun l i=>C l i=true↔ D l i=true∨ E l i=true) a ?_).mp h
 intro i r y p
 exact tr_iff _ _ _ _ (onMask41 (a.reidx r) (b.reidx r) p)
  (tr_or _ _ _ _ (onMask41 (a.reidx r) (g.reidx r) p) (onMask41 (a.reidx r) (k.reidx r) p))
private lemma cellsMask41 (a:Rep j S L) (w:Rep j A M) (b:Rep j c C) (g:Rep j d D)
  (h:∀i k,c i=std true→d k=std true→A i k=0):
  ∀ᶠ l in NSA.base j,∀i k,C l i=true→D l k=true→M l i k=0:=by
 refine (tr_all _ _ (fun i=>∀k,c i=std true→d k=std true→A i k=0)
  (fun l i=>∀k,C l i=true→D l k=true→M l i k=0) a ?_).mp h
 intro i r y p
 refine tr_all _ _ (fun k=>c i=std true→d k=std true→A i k=0)
  (fun l k=>C (r l) (y l)=true→D (r l) k=true→M (r l) (y l) k=0) (a.reidx r) ?_
 intro k t z q
 have a':=(a.reidx r).reidx t
 exact tr_arrow _ _ _ _ (onMask41 a' ((b.reidx r).reidx t) (p.reidx t))
  (tr_arrow _ _ _ _ (onMask41 a' ((g.reidx r).reidx t) q)
   ((readCell41 a' ((w.reidx r).reidx t) (p.reidx t) q).eq_iff (rep_std _ (0:ℤ))))
set_option maxHeartbeats 1000000 in
private lemma disRep41 (a:Rep j S L) (u:Rep j (idxFin (I:=S)) fi)
   (v:Rep j (idxDec (I:=S)) di) (b:Rep j c C) (g:Rep j d D)
   (h:∀i,c i=std true→d i=std true→False):zMask c*zMask d=0:=by
 refine ((readMul41 a u v (readMask41 a u v b) (readMask41 a u v g)).eq_iff (readNull41 a)).mpr ?_
 filter_upwards [apartMask41 a b g h] with l y
 letI:=fi l
 letI:=di l
 change diagonal (fun i=>if C l i then (1:ℤ) else 0)*diagonal (fun i=>if D l i then (1:ℤ) else 0)=0
 rw [diagonal_mul_diagonal]
 apply Matrix.ext;intro i k
 by_cases e:C l i=true
 · have r:D l i=false:=Bool.eq_false_iff.mpr (y i e)
   simp [diagonal_apply,e,r]
 · simp [diagonal_apply,e]
set_option maxHeartbeats 1000000 in
private lemma sumRep41 (a:Rep j S L) (u:Rep j (idxFin (I:=S)) fi)
   (v:Rep j (idxDec (I:=S)) di) (b:Rep j c C) (g:Rep j d D) (r:Rep j e E)
   (h:∀i,c i=std true↔ d i=std true∨ e i=std true)
   (k:∀i,d i=std true→e i=std true→False):zMask c=zMask d+zMask e:=by
 refine ((readMask41 a u v b).eq_iff (readPlus41 a (readMask41 a u v g) (readMask41 a u v r))).mpr ?_
 filter_upwards [joinMask41 a b g r h,apartMask41 a g r k] with l y n
 letI:=di l
 change diagonal (fun i=>if C l i then (1:ℤ) else 0)=diagonal (fun i=>if D l i then (1:ℤ) else 0)+diagonal (fun i=>if E l i then (1:ℤ) else 0)
 apply Matrix.ext;intro i j
 by_cases e:D l i=true
 · simp [diagonal_apply,y i,e,Bool.eq_false_iff.mpr (n i e)]
 · simp [diagonal_apply,y i,e]
set_option maxHeartbeats 1000000 in
private lemma suppressRep41 (a:Rep j S L) (u:Rep j (idxFin (I:=S)) fi)
   (v:Rep j (idxDec (I:=S)) di) (m:Rep j A M) (b:Rep j c C) (g:Rep j d D)
   (h:∀i k,c i=std true→d k=std true→A i k=0):zMask c*(A*zMask d)=0:=by
 refine ((readMul41 a u v (readMask41 a u v b) (readMul41 a u v m (readMask41 a u v g))).eq_iff (readNull41 a)).mpr ?_
 filter_upwards [cellsMask41 a m b g h] with l y
 letI:=fi l
 letI:=di l
 change diagonal (fun i=>if C l i then (1:ℤ) else 0)*(M l*diagonal (fun k=>if D l k then (1:ℤ) else 0))=0
 apply Matrix.ext;intro i k
 rw [diagonal_mul,mul_diagonal,Matrix.zero_apply]
 by_cases hi:C l i=true
 · by_cases hk:D l k=true
   · rw [if_pos hi,if_pos hk,y i k hi hk,zero_mul,mul_zero]
   · rw [if_neg hk,mul_zero,mul_zero]
 · rw [if_neg hi,zero_mul]
end
set_option maxHeartbeats 1300000 in
private lemma dis41 {S:NSA.Obj.{0}} [HIdx S] (c d:Pas.Swatch S)
  (h:∀i,c i=std true→d i=std true→False):zMask c*zMask d=0:=by
 obtain ⟨j,w,g⟩:=(Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad Pin21.start S) c) d) (idxFin (I:=S))) (idxDec (I:=S))).ok
 exact disRep41 g.1.1.1.1.2 g.1.2 g.2 g.1.1.1.2 g.1.1.2 h
set_option maxHeartbeats 1400000 in
private lemma sumMask41 {S:NSA.Obj.{0}} [HIdx S] (c d e:Pas.Swatch S)
  (h:∀i,c i=std true↔ d i=std true∨ e i=std true)
  (k:∀i,d i=std true→e i=std true→False):zMask c=zMask d+zMask e:=by
 obtain ⟨j,w,g⟩:=(Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad Pin21.start S) c) d) e) (idxFin (I:=S))) (idxDec (I:=S))).ok
 exact sumRep41 g.1.1.1.1.1.2 g.1.2 g.2 g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 h k
end
open NSA.Pin35
variable [Pages z] {s:Slot} {m:Mode} (hs:z.Live s) (hm:z.Valid m)
include hs hm
set_option synthInstance.maxSize 2048 in
lemma P_idem (i:a.I):(t.P a s m i).comp (t.P a s m i)= t.P a s m i:=
 t.proj_idem hs hm _
set_option synthInstance.maxSize 2048 in
lemma P_zero {i j:a.I} (h:hval i≠ hval j):
  (t.P a s m i).comp (t.P a s m j)= 0:=by
 unfold P proj
 rw [← t.lane_mul hs hm, ← t.lane_zero hs hm]
 congr 1
 exact dis41 _ _ (fun _ u v=>h (((t.selected a).mp u).symm.trans ((t.selected a).mp v)))
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
lemma mem_of_P [z.G.Small a.I] {V:(t.Y s m).Sub} {x:(t.Y s m).El ⊤}
   (h: ∀ i,((V).contains (t.P a s m i x))):((V).contains x):=by
 let U:=(OAI.NumberTheory.RankCircuits.HX.Obj.Sub.meet (fun i=> (t.P a s m i).preimage V))
 let c (k:(fixed ℕ)):Pas.Swatch z.L:=
   (Prog.read _ (fun ρ=> ρ.1.1.1.2→ Bool) (fun ρ=> fun j=> Decidable.decide ((ρ.1.1.2 (ρ.1.2 j))< ρ.2)) (Prog.push _ (fun ρ=> ℕ) _ (Prog.push _ (fun ρ=> ρ.1.2→ ℕ) _ (Prog.push _ (fun ρ=> ℕ→ ℕ) _ (Prog.push Unit (fun ρ=> Type) _ Prog.empty ((Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets z)))).12)) a.2) t.5) k) (Pas.Swatch (Square.Settings.L (Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets z)))))) (doneClose _ _ (fun j16=> dischargeFixed _ _ _ a.2 _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ))) (fun y17 h18=> dischargeFixed _ _ _ ((Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets z)))).12) _ (rep_std _ Type) (fun y19 h20=> discharge _ _ _ t.5 _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h20) (rep_std _ ℕ))) (fun r21 y22 h23=> dischargeFixed _ _ _ k _ (rep_std _ ℕ) (fun y24 h25=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h20 r21)) (Rep.reidx h18 r21)) h23) h25) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h20 r21)) (rep_std _ Bool)))))))))))
 have char (k:Hy ℕ) (j:z.L):c k j=std true↔ t.band a j<k:=by
   unfold c band
   refine (ask (ad (ad (ad (ad (ad start z.L) t.index) a.bucket) k) j) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,L⟩,f⟩,b⟩,k⟩,j⟩
   change decide (b (f j)<k)=true↔ b (f j)<k
   exact decide_eq_true_iff
 have lc:Legal c:=by
   refine legal_fun fun _ _ h=>?_
   unfold c
   exact plot_read _ _ _ (plot_push _ _ (legal_all _).plot h)
 let D k:=U⊓ (t.proj s m (c k)).preimage V
 have ld:Legal (fun k=>(D k).dim):=by
   refine legal_fun fun I _ d=>?_
   have Y:=legal_auto (t.Y s m) I
   have f:=((t.legal_proj.app (legal_all s)).app (legal_all m)).map (lc.map d)
   have g:=(((Hom.legal_preimage.map Y).app Y).app f).app (legal_auto V I)
   exact (Obj.Sub.legal_dim.map Y).app (((Obj.Sub.legal_inf.map Y).app (legal_auto U I)).app g)
 have first:D 0= U:=by
   have e:t.proj s m (c 0)= 0:=by
    rw [show c 0= iconst z.L (std false) by
      apply arr_ext;intro j
      rw [iconst_apply]
      have no:¬ c 0 j=std true:=by
       rw [char]
       refine (ask (ad start (t.band a j)) _).use ?_
       rintro ⟨_,k⟩;exact Nat.not_lt_zero k
      revert no
      refine (ask (ad start (c 0 j)) _).use ?_
      rintro ⟨_,b⟩;change (¬ b=true)→b=false; exact Bool.eq_false_iff.mpr]
    exact (t.covers hs hm).mask_false
   unfold D; rw [e]; apply Obj.Sub.ext;intro w;simp
 have last:D a.n= U⊓ V:=by
   have e:t.proj s m (c a.n)= 1:=by
    rw [show c a.n= iconst z.L (std true) by
      apply arr_ext;intro j
      rw [iconst_apply,char]
      exact a.bound _]
    exact (t.covers hs hm).mask_true
   unfold D; rw [e]; apply Obj.Sub.ext;intro w;simp
 have mono:(D 0).dim≤ (D a.n).dim:=by
   refine Legal.ascend (f:=fun k=> (D k).dim) ld
    (by simpa only [Stencil.I,hcard_hFin] using z.G.small_mod a.I) ?_
   intro k hk
   obtain ⟨i,rfl⟩: ∃ i:a.I,hval i= k:=by
    revert hk;refine (ask (ad (ad start a.n) k) _).use ?_
    rintro ⟨⟨_,n⟩,k⟩ h
    exact ⟨⟨k,h⟩,rfl⟩
   have e:t.proj s m (c (hval i+1))= t.proj s m (c (hval i))+ t.P a s m i:=by
    unfold P proj; rw [← t.lane_add hs hm]
    congr 1
    apply sumMask41
    · intro j
      rw [char,char,t.selected]
      refine (ask (ad (ad start (t.band a j)) (hval i)) _).use ?_
      rintro ⟨⟨_,b⟩,k⟩
      change b<k+1↔ b<k∨ b=k
      exact Nat.lt_succ_iff.trans le_iff_lt_or_eq
    · intro j
      rw [char,t.selected]
      exact fun l r=>l.ne r
   refine Obj.Sub.dim_mono ?_
   rw [Obj.Sub.le_iff]
   intro y
   simp only [D,Obj.Sub.mem_inf,Hom.mem_preimage,e,Hom.add_apply]
   exact fun ⟨g,w⟩=> ⟨g,V.add_mem w (Hom.mem_preimage.mp (Obj.Sub.meet_le _ i g))⟩
 rw [first,last] at mono
 have k:=Obj.Sub.eq_of_le_of_dim_ge inf_le_left mono
 have u:U≤ V:=by rw [← k]; exact inf_le_right
 apply u
 rw [Obj.Sub.mem_meet]
 · exact fun i=> Hom.mem_preimage.mpr (h i)
 · refine legal_fun fun I _ d=>?_
   have Y:=legal_auto (t.Y s m) I
   have w:=(((t.legal_P a).app (legal_all s)).app (legal_all m)).map d
   exact (((Hom.legal_preimage.map Y).app Y).app w).app (legal_auto V I)
set_option synthInstance.maxSize 2048 in
lemma map_mem_of_P [z.G.Small a.I] {X:z.H.Obj}
  {f:(OAI.NumberTheory.RankCircuits.HX.Hom (t.Y s m) X)} {V:X.Sub} {x:(t.Y s m).El ⊤}
  (h: ∀ i,((V).contains (f (t.P a s m i x)))):((V).contains (f x)):=
 Hom.mem_preimage.mp (t.mem_of_P a hs hm (fun i=> Hom.mem_preimage.mpr (h i)))
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas NSA.Pin35
set_option synthInstance.maxSize 2048 in
structure Profile (m:(fixed ℕ)) where
 target:Line (fixed ℕ)
 bound (i):target i≤ m
 slope (i j):target i≤ target j+ (i- j)
namespace Profile
variable {m:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
private lemma squeeze_std {L:Type} [Finite L] (m:ℕ) (index lo hi:L→ ℕ)
  (slope: ∀ i j,lo i≤ hi j+ (index i- index j))
  (bound: ∀ i,lo i≤ m):
  ∃ p:ℕ→ ℕ,(∀ k,p k≤ m)∧ (∀ i j,p i≤ p j+ (i-j))∧
   ∀ i,lo i≤ p (index i)∧ p (index i)≤ hi i:=by
 let:=Fintype.ofFinite L
 let p (k:ℕ):=Finset.univ.sup fun i=> lo i- (index i- k)
 have le (k:ℕ) (i):lo i- (index i- k)≤ p k:=
  Finset.le_sup (f:=fun i=> lo i- (index i- k)) (Finset.mem_univ _)
 refine ⟨p,fun k=> Finset.sup_le (fun i _=> by have:=bound i; omega),
  fun i j=> Finset.sup_le (fun l _=> by have:=le j l; omega),
  fun i=> ⟨by simpa using le (index i) i,
   Finset.sup_le (fun j _=> by have:=slope j i; omega)⟩⟩
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma squeeze {L:NSA.Obj.{0}} [HFinite L] (index lo hi:Line L)
  (slope: ∀ i j,lo i≤ hi j+ (index i- index j))
  (bound: ∀ i,lo i≤ m):
  ∃ p:Profile m, ∀ i,lo i≤ p.target (index i)∧ p.target (index i)≤ hi i:=by
 obtain ⟨p,b,s,h⟩: ∃ p:Line (fixed ℕ),(∀ k,p k≤ m)∧
   (∀ i j,p i≤ p j+ (i-j))∧ ∀ i,lo i≤ p (index i)∧ p (index i)≤ hi i:=by
  have fin:=(inferInstance:HFinite L).out
  revert slope bound fin
  refine (ask (ad (ad (ad (ad (ad start L) index) lo) hi) m) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,L⟩,i⟩,l⟩,h⟩,m⟩ slope bound f
  letI:Finite L:=f
  exact squeeze_std m i l h slope bound
 exact ⟨⟨p,b,s⟩,h⟩
variable (p:Profile m)
set_option synthInstance.maxSize 2048 in
lemma mono: ∀ i j,i≤ j→ p.target i≤ p.target j:=by
 have h:=p.slope
 revert h
 refine (ask (ad start p.target) _).use ?_
 rintro ⟨_,f⟩ h
 change ∀i j:ℕ,f i≤ f j+ (i-j) at h
 change ∀i j:ℕ,i≤j→ f i≤ f j
 intro i j g
 simpa only [Nat.sub_eq_zero_of_le g,Nat.add_zero] using h i j
set_option synthInstance.maxSize 2048 in
def lowTime (m n:(fixed ℕ)):Line (fixed ℕ):=
 (Prog.read _ (fun ρ=> ℕ→ ℕ) (fun ρ=> fun i=> (((i* (ρ.1.2+ 1))+ ρ.2)- 1)/ ρ.2) (Prog.push _ (fun ρ=> ℕ) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty m) n) (Square.Shield.Line (fixed ℕ)) (doneClose _ _ (fun j2=> dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y3 h4=> dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y5 h6=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) h6) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ)))))))))
set_option synthInstance.maxSize 2048 in
def highTime (m n:(fixed ℕ)):Line (fixed ℕ):=
 (Prog.read _ (fun ρ=> ℕ→ ℕ) (fun ρ=> fun i=> (((i+ 1)* (ρ.1.2+ 1))- 1)/ ρ.2) (Prog.push _ (fun ρ=> ℕ) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty m) n) (Square.Shield.Line (fixed ℕ)) (doneClose _ _ (fun j2=> dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y3 h4=> dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y5 h6=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) h6) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ)))))))))
variable {n:(fixed ℕ)} (hn:0< n)
set_option synthInstance.maxSize 2048 in
def bucket (n:(fixed ℕ)):Line (fixed ℕ):=
 (Prog.read _ (fun ρ=> ℕ→ ℕ) (fun ρ=> fun i=> ((ρ.1.1.2 i)* ρ.1.2)/ (ρ.2+ 1)) (Prog.push _ (fun ρ=> ℕ) _ (Prog.push _ (fun ρ=> ℕ) _ (Prog.push Unit (fun ρ=> ℕ→ ℕ) _ Prog.empty p.1) n) m) (Square.Shield.Line (fixed ℕ)) (doneClose _ _ (fun j3=> dischargeFixed _ _ _ p.1 _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ))) (fun y4 h5=> dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y6 h7=> dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y8 h9=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7) h9) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ))))))))))
set_option synthInstance.maxSize 2048 in
def low (hn:0< n):Stencil where
 n:=n
 bucket:=p.bucket n
 time:=lowTime m n
 bucket_mono:=by
  intro i j e
  have h:=p.mono _ _ e
  unfold bucket
  revert h
  refine (ask (ad (ad (ad (ad (ad start p.target) m) n) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,f⟩,m⟩,n⟩,i⟩,j⟩ k
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n k)
 time_mono:=by
   intro i j e
   unfold lowTime
   revert e;refine (ask (ad (ad (ad (ad start m) n) i) j) _).use ?_
   rintro ⟨⟨⟨⟨_,m⟩,n⟩,i⟩,j⟩ k
   change (i:ℕ)≤j at k
   exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right (m+1) k) n) 1)
 bound i:=by
  have h:=p.bound i
  unfold bucket
  revert hn h;refine (ask (ad (ad (ad (ad start p.target) m) n) i) _).use ?_
  rintro ⟨⟨⟨⟨_,f⟩,m⟩,n⟩,i⟩ hn h
  change f i*n/(m+1)<n
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m),Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h) hn
set_option synthInstance.maxSize 2048 in
def high (hn:0< n):Stencil:=
 { p.low hn with
   time:=highTime m n
   time_mono:=by
    intro i j e
    unfold highTime
    revert e;refine (ask (ad (ad (ad (ad start m) n) i) j) _).use ?_
    rintro ⟨⟨⟨⟨_,m⟩,n⟩,i⟩,j⟩ k
    change (i:ℕ)≤j at k
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right (m+1) (Nat.add_le_add_right k 1)) 1) }
set_option synthInstance.maxSize 2048 in
lemma below (i):(p.low hn).depth i≤ p.target i:=by
 change lowTime m n (p.bucket n i)≤ p.target i
 have aux (k m n:ℕ) (h:0< n):(k*n/(m+1)*(m+1)+ n-1)/n≤ k:=by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h,Nat.succ_mul]
  have:=Nat.div_mul_le_self (k*n) (m+1)
  omega
 unfold lowTime bucket
 revert hn;refine (ask (ad (ad (ad (ad start p.target) m) n) i) _).use ?_
 rintro ⟨⟨⟨⟨_,f⟩,m⟩,n⟩,i⟩ hn
 exact aux (f i) m n hn
set_option synthInstance.maxSize 2048 in
lemma above (i):p.target i≤ (p.high hn).depth i:=by
 change p.target i≤ highTime m n (p.bucket n i)
 have aux (k m n:ℕ) (h:0< n):k≤ ((k*n/(m+1)+1)*(m+1)-1)/n:=by
  rw [Nat.le_div_iff_mul_le h]
  have:=(Nat.div_lt_iff_lt_mul (show 0< m+1 by omega)).mp
   (Nat.lt_succ_self (k*n/(m+1)))
  rw [Nat.succ_eq_add_one] at this
  omega
 unfold highTime bucket
 revert hn;refine (ask (ad (ad (ad (ad start p.target) m) n) i) _).use ?_
 rintro ⟨⟨⟨⟨_,f⟩,m⟩,n⟩,i⟩ hn
 exact aux (f i) m n hn
set_option synthInstance.maxSize 2048 in
lemma cross (i j):
  (p.low hn).depth i≤ (p.high hn).depth j+ (i-j):=
 (p.below hn i).trans ((p.slope i j).trans
  (add_le_add_left (p.above hn j) _))
set_option synthInstance.maxSize 2048 in
lemma width (i:HFin n):
  ((p.high hn).atTime i:(fixed ℝ))≤ ((p.low hn).atTime i:(fixed ℝ))+ ((m:(fixed ℝ))+1)/ n:=by
 change (highTime m n (hval i):(fixed ℝ))≤ (lowTime m n (hval i):(fixed ℝ))+ _
 have aux (k m n:ℕ) (h:0<n):((((k+1)*(m+1)-1)/n:ℕ):ℝ)≤
   (((k*(m+1)+n-1)/n:ℕ):ℝ)+((m:ℝ)+1)/n:=by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,sub_le_iff_le_add']
  norm_cast
  have:=Nat.div_mul_le_self ((k+1)*(m+1)-1) n
  have:=(Nat.div_lt_iff_lt_mul h).mp
   (Nat.lt_succ_self ((k*(m+1)+ n-1)/n))
  rw [Nat.succ_mul] at this
  have:=Nat.succ_mul k (m+1)
  rw [Nat.succ_eq_add_one] at this
  omega
 unfold highTime lowTime
 revert hn;refine (ask (ad (ad (ad start m) n) i) _).use ?_
 rintro ⟨⟨⟨_,m⟩,n⟩,i⟩ hn
 exact aux i.val m n hn
end Profile
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev negative:(Arr z.L (fixed ℤ)):=(Prog.read _ (fun ρ=> ρ.1.2→ ℤ) (fun ρ=> fun i=> -(ρ.2 i)) (Prog.push _ (fun ρ=> ρ.2→ ℤ) _ (Prog.push Unit (fun ρ=> Type) _ Prog.empty ((Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets z)))).12)) t.22) (Arr (Square.Settings.L (Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets z))))) (fixed ℤ)) (doneClose _ _ (fun j4=> dischargeFixed _ _ _ ((Square.Params.toSettings (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets z)))).12) _ (rep_std _ Type) (fun y5 h6=> discharge _ _ _ t.22 _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6) (rep_std _ ℤ))) (fun r7 y8 h9=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) h9) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r7)) (rep_std _ ℤ)))))))))
set_option synthInstance.maxSize 2048 in
abbrev back:=z.spin t.f t.label t.negative
set_option synthInstance.maxSize 2048 in
abbrev gw (s):(t.sep s).End:=z.brY s t.p .sep .sep t.spin
set_option synthInstance.maxSize 2048 in
abbrev hw (s):(t.sep s).End:=z.brY s t.p .sep .sep t.back
set_option synthInstance.maxSize 2048 in
lemma legal_hw:Legal t.hw:=by
 refine legal_fun fun I _ a=>?_
 exact ((((z.legal_brY.map a).app (legal_auto t.p I)).app (legal_auto Mode.sep I)).app
  (legal_auto Mode.sep I)).app (legal_auto t.back I)
open Classical
variable [Pages z]
open NSA.ShelfModel NSA.Transfer NSA.Pin21 NF Filter FlightRep
open scoped Classical
section
variable {j:Stage} {K:Sample→StationField} {L J:Sample→Type} {P:Sample→Nat.Primes}
 {F:∀i,J i→((K i).K≃ₐ[ℚ] (K i).K)→(K i).K}
 {B:∀i,L i→J i} {E:∀i,L i→ℤ}
 (a:Rep j z.k K) (l:Rep j z.L L) (m:Rep j t.p P) (b:Rep j t.J J)
 (h:Rep j t.f F) (r:Rep j t.label B)
include a b h
private lemma rt41 {y:Arr z.k.Gal z.k.K} {Y:∀i,((K i).K≃ₐ[ℚ] (K i).K)→(K i).K}
  (u:Rep j y Y) (p:Rep j t.p P):
  Tr j (z.k.TensorUnit t.p y) (fun i=>Square.TensorUnit (P i) (Y i)):=by
 unfold NF.TensorUnit
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ a p) u)
include m in
private lemma tensor41:
  ∀ᶠ i in NSA.base j,∀u,Square.TensorUnit (P i) (F i u):=by
 refine (tr_all _ _ (fun u=>z.k.TensorUnit t.p (t.f u))
  (fun i u=>Square.TensorUnit (P i) (F i u)) b ?_).mp t.tensor
 intro u v f e
 have g:=a.reidx v
 exact rt41 t g (b.reidx v) (h.reidx v) (rep_ieval (b.reidx v)
  (rep_arr (rep_Gal g) (rep_K g)) (h.reidx v) e) (m.reidx v)
include l r
set_option maxHeartbeats 1000000 in
private lemma sp41 {k:Arr z.L (fixed ℤ)} (e:Rep j k E):
  Rep j (z.spin t.f t.label k)
   (fun i σ=>Matrix.diagonal (fun w=>F i (B i w) σ^ E i w)):=by
 unfold Params.spin
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ a l) b) h) r) e)
include m in
set_option maxHeartbeats 1100000 in
private lemma spinInt41 {k:Arr z.L (fixed ℤ)} (e:Rep j k E):
   ∀σ,z.k.IntegralAt t.p (z.spin t.f t.label k σ):=by
 have w:=sp41 t a l b h r e
 have tr:=tr_all _ _ (fun σ=>z.k.IntegralAt t.p (z.spin t.f t.label k σ))
   (fun i σ=>∀(v:FinEmb (K i).K (P i)) x y,
    ‖v ((Matrix.diagonal (fun w=>F i (B i w) σ^ E i w)) x y)‖≤1)
   (rep_Gal a) (fun _ v _ u=>ia (a.reidx v) (l.reidx v) (m.reidx v)
    (rep_ieval ((rep_Gal a).reidx v) ((rep_mat a l l).reidx v) (w.reidx v) u))
 apply tr.mpr
 filter_upwards [tensor41 t a m b h] with i g
 intro σ v x y
 rw [Matrix.diagonal_apply]
 split
 · rw [map_zpow₀,norm_zpow,(g _).2,one_zpow]
 · simp
include m in
set_option maxHeartbeats 1300000 in
private lemma spinPair41 (e:Rep j t.k E) (d:∀i,Finite (L i)):
   t.back*t.spin=1:=by
 have neg:Rep j t.negative (fun i u=> -E i u):=by
   unfold negative
   exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model l) e)
 have w:=mulB a l (sp41 t a l b h r neg) (sp41 t a l b h r e) z.finite.out d
 have id:=rep_iconst (rep_Gal a) (rep_mat a l l) (rep_matrixOne a l)
 apply (w.eq_iff id).mpr
 filter_upwards [tensor41 t a m b h] with i g
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 funext σ
 change Matrix.diagonal (fun w=>F i (B i w) σ^ (-E i w))*
    Matrix.diagonal (fun w=>F i (B i w) σ^ E i w)=1
 rw [Matrix.diagonal_mul_diagonal]
 apply Matrix.ext
 intro u v
 rw [Matrix.diagonal_apply,Matrix.one_apply]
 split
 · rw [zpow_neg]
   apply inv_mul_cancel₀
   refine zpow_ne_zero _ (fun e=>?_ )
   obtain ⟨w⟩:Nonempty (FinEmb (K i).K (P i)):=inferInstance
   have q:‖w (F i (B i u) σ)‖=1:=(g _).2 σ w
   rw [e,map_zero,norm_zero] at q
   exact zero_ne_one q
 · rfl
end
open NSA.HMatrix Matrix
section
variable {j:Stage} {K:Sample→StationField} {L J:Sample→Type} {P:Sample→Nat.Primes}
 {F:∀i,J i→((K i).K≃ₐ[ℚ] (K i).K)→(K i).K}
 {B:∀i,L i→J i} {E:∀i,L i→ℤ}
 {c:Pas.Swatch z.L} {C:∀i,L i→Bool}
 {fi:∀i,Fintype (L i)} {di:∀i,DecidableEq (L i)}
private lemma rm41 (l:Rep j z.L L) (u:Rep j (idxFin (I:=z.L)) fi)
  (v:Rep j (idxDec (I:=z.L)) di) (w:Rep j c C):
  Rep j (zMask c) (fun i=>letI:=di i;diagonal (fun k=>if C i k then (1:ℤ) else 0)):=by
 unfold zMask Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (NSA.P743Read.model l) w) u) v)
private lemma diag41 {T K:Type} [Field K] [Fintype T]
   (d₁ d:DecidableEq T) (x:T→K) (a:T→Bool):
   (letI:=d₁;diagonal x)* icast K (letI:=d; diagonal (fun i=>if a i then (1:ℤ) else 0))=
   icast K (letI:=d;diagonal (fun i=>if a i then (1:ℤ) else 0))*(letI:=d₁;diagonal x):=by
 have e:d=d₁:=Subsingleton.elim ..
 subst d
 apply Matrix.ext;intro i k
 simp only [diagonal_mul,mul_diagonal,icast_apply,diagonal_apply]
 split
 · subst k;exact mul_comm ..
 · simp
set_option maxHeartbeats 1400000 in
private lemma spinMask41 (a:Rep j z.k K) (l:Rep j z.L L) (b:Rep j t.J J)
  (h:Rep j t.f F) (r:Rep j t.label B) (e:Rep j t.k E)
  (u:Rep j (idxFin (I:=z.L)) fi) (v:Rep j (idxDec (I:=z.L)) di) (w:Rep j c C):
   t.back*z.vert (z.front (zMask c))=z.vert (z.front (zMask c))*t.back:=by
 have neg:Rep j t.negative (fun i u=> -E i u):=by
   unfold negative
   exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model l) e)
 have d:∀i,Finite (L i):=fun i=>by letI:=fi i;infer_instance
 have q:=sp41 t a l b h r neg
 have g:=rep_iconst (rep_Gal a) (rep_mat a l l) (rfront41 z l a (rm41 l u v w))
 apply ((mulB a l q g z.finite.out d).eq_iff (mulB a l g q z.finite.out d)).mpr
 apply Eventually.of_forall
 intro i
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 funext σ
 exact diag41 (Classical.typeDecidableEq _) (di i) (fun w=> F i (B i w) σ^ (-E i w)) (C i)
end
set_option maxHeartbeats 1600000 in
private lemma pack41 (k:Arr z.L (fixed ℤ)) (c:Pas.Swatch z.L) {Q:Prop}
  (finish:∀ {j:Stage} {K:Sample→StationField} {L J:Sample→Type} {P:Sample→Nat.Primes}
   {F:∀i,J i→((K i).K≃ₐ[ℚ] (K i).K)→(K i).K}
   {B:∀i,L i→J i} {E:∀i,L i→ℤ} {C:∀i,L i→Bool}
   {fi:∀i,Fintype (L i)} {di:∀i,DecidableEq (L i)},
   Rep j z.k K→Rep j z.L L→Rep j t.p P→Rep j t.J J→Rep j t.f F→Rep j t.label B→
   Rep j k E→Rep j (idxFin (I:=z.L)) fi→Rep j (idxDec (I:=z.L)) di→Rep j c C→Q):Q:=by
 obtain ⟨j,s,⟨⟨⟨⟨_,l⟩,a⟩,m⟩,b⟩⟩:=(ad (ad (ad (ad start z.L) z.k) t.p) t.J).ok
 obtain ⟨r,_,y⟩:=(rep_arr b (rep_arr (rep_Gal a) (rep_K a))).exists_rep t.f
 obtain ⟨q,_,w⟩:=(rep_arr (l.reidx r) (b.reidx r)).exists_rep t.label
 have l':=(l.reidx r).reidx q
 obtain ⟨p,_,e⟩:=(rep_arr l' (rep_std _ ℤ)).exists_rep k
 obtain ⟨o,_,d⟩:=(rep_arr (l'.reidx p) (rep_std _ Bool)).exists_rep c
 have l'':=(l'.reidx p).reidx o
 obtain ⟨i,_,u⟩:=(rep_FintObj l'').exists_rep (idxFin (I:=z.L))
 obtain ⟨h,_,v⟩:=(rep_DecEqObj (l''.reidx i)).exists_rep (idxDec (I:=z.L))
 let tail:=i.comp h
 let last:=o.comp tail
 let rest:=p.comp last
 let all:=q.comp rest
 let first:=r.comp all
 exact finish (a.reidx first) (l.reidx first) (m.reidx first) (b.reidx first)
  (y.reidx all) (w.reidx rest) (e.reidx last) (u.reidx h) v (d.reidx tail)
set_option synthInstance.maxSize 2048 in
lemma flies_spin (s k):
   z.FliesB s t.p .sep .sep (z.spin t.f t.label k):=by
 apply z.flies_sep _ le_rfl _ le_rfl
 · rw [z.okLocal_atPrime]
   exact pack41 t k (iconst z.L (std false)) (fun a l m b h r e _ _ _=>spinInt41 t a l m b h r e)
 · exact le_rfl
section
variable {s:Slot} (hs:z.Live s)
include hs
set_option synthInstance.maxSize 2048 in
lemma hw_gw:(t.hw s).comp (t.gw s)= Hom.id _:=by
 unfold hw gw Plates.brY spin back
 rw [← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies_spin ..),
  ← z.fly_one hs t.has z.valid_sep]
 congr 1
 rw [← z.atPrime_mul,←z.atPrime_one t.p]
 apply congrArg (z.atPrime t.p)
 refine pack41 t t.k (iconst z.L (std false)) ?_
 intro j K L J P F B E C fi di a l m b h r e u v w
 exact spinPair41 t a l m b h r e (fun i=>by letI:=fi i;infer_instance)
set_option synthInstance.maxSize 2048 in
lemma hw_bij:(t.hw s).Bijective:=
 Hom.Bijective.of_comp_outer (g:=t.gw s)
  (by rw [t.hw_gw hs]; exact (1:(t.sep s).Aut).bijective)
set_option synthInstance.maxSize 2048 in
lemma gw_bij:(t.gw s).Bijective:=
 Hom.Bijective.of_comp_inner (f:=t.hw s)
  (by rw [t.hw_gw hs]; exact (1:(t.sep s).Aut).bijective)
set_option synthInstance.maxSize 2048 in
lemma hw_proj (c):(t.hw s).comp (t.proj s .sep c)= (t.proj s .sep c).comp (t.hw s):=by
 unfold proj lane vv Plates.verY hw Plates.brY back
 rw [← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies ..),
  ← z.fly_mul hs t.has z.valid_sep z.valid_sep z.valid_sep (t.flies ..) (t.flies_spin ..)]
 congr 1
 change z.atPrime t.p t.back* z.atPrime t.p (z.vert (z.front (zMask c)))=
  z.atPrime t.p (z.vert (z.front (zMask c)))* z.atPrime t.p t.back
 rw [←z.atPrime_mul,←z.atPrime_mul]
 exact congrArg (z.atPrime t.p) (pack41 t t.k c (fun a l _ b h r e u v w=>spinMask41 t a l b h r e u v w))
end
set_option synthInstance.maxSize 2048 in
abbrev tilt (s):=(t.R s).comp ((t.hw s).comp (t.change s))
set_option synthInstance.maxSize 2048 in
omit [Pages z] in
lemma legal_tilt:Legal t.tilt:=by
 refine legal_fun fun I _ d=>?_
 have a:=t.legal_can.map d
 have b:=t.legal_sep.map d
 have v:=((((Hom.legal_comp.map a).app b).app b).app (t.legal_hw.map d)).app (t.legal_change.map d)
 exact ((((Hom.legal_comp.map a).app b).app a).app (t.legal_R.map d)).app v
set_option synthInstance.maxSize 2048 in
lemma trim_tilt (i):
  (t.trim i).comp (t.tilt t.s)= (t.tilt (t.cut i)).comp (t.trim i):=by
 have res:=t.cut_le i
 unfold trim tilt R hw Plates.brY change Plates.changeY back
 rw [← Hom.comp_assoc,z.resY_fly t.live res t.has z.valid_sep z.valid_canon (t.flies_R le_rfl),
  Hom.comp_assoc, ← Hom.comp_assoc (z.resY ..),
  z.resY_fly t.live res t.has z.valid_sep z.valid_sep (t.flies_spin ..),Hom.comp_assoc,
  z.resY_fly t.live res t.has z.valid_canon z.valid_sep (t.flies_change ..)]
 simp only [Hom.comp_assoc]
variable {s:Slot} (h:s≤ t.s)
include h
set_option synthInstance.maxSize 2048 in
lemma tilt_proj (c):
  (t.tilt s).comp (t.proj s .canon c)= (t.proj s .canon c).comp (t.tilt s):=by
 rw [tilt,Hom.comp_assoc,Hom.comp_assoc,t.change_lane h,
  ← Hom.comp_assoc (t.hw _),t.hw_proj (t.live.mono h),Hom.comp_assoc,
  ← Hom.comp_assoc,t.R_lane h,Hom.comp_assoc]
set_option synthInstance.maxSize 2048 in
lemma tilt_proj_rank (c):
  ((t.proj s .canon c).comp (t.walk s)).rank≤
   ((t.proj s .canon c).comp (t.tilt s)).rank:=by
 rw [← t.R_change h,tilt, ← Hom.comp_assoc, ← Hom.comp_assoc (t.proj ..) (t.R s),
   ← t.R_lane h]
 simp only [Hom.rank,Hom.range,Hom.image_comp]
 let M:=t.proj s .sep c
 let V:=M.image (t.change s).range
 let U:=M.image ((t.hw s).image (t.change s).range)
 have e:U.dim= V.dim:=by
  rw [← (t.hw_bij (t.live.mono h)).1.dim_image V]
  unfold U V M
  rw [← Hom.image_comp, ← Hom.image_comp,t.hw_proj (t.live.mono h)]
 have k:U⊓ (t.R s).ker≤ V⊓ (t.R s).ker:=by
  refine le_inf ?_ inf_le_right
  rw [Obj.Sub.le_iff]
  intro x hx
  obtain ⟨u,r⟩:=Obj.Sub.mem_inf.mp hx
  refine Hom.mem_image.mpr ⟨x,t.late_range h (t.R_ker h r),?_⟩
  obtain ⟨y,_,rfl⟩:=Hom.mem_image.mp u
  rw [← Hom.comp_apply,t.proj_idem (t.live.mono h) z.valid_sep]
 change ((t.R s).image V).dim≤ ((t.R s).image U).dim
 linarith only [e,Obj.Sub.dim_mono k,(t.R s).dim_inf_ker_add_image U,
  (t.R s).dim_inf_ker_add_image V]
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj} {f:X.End} {V:X.Sub}
set_option synthInstance.maxSize 2048 in
lemma invariant_set (h:f.Bijective) (r:f.image V≤ V):
  f.image V= V:=
 Obj.Sub.eq_of_le_of_dim_ge r (h.1.dim_image _).ge
set_option synthInstance.maxSize 2048 in
lemma mem_invariant (h:f.Bijective) (r:f.image V≤ V) {x:X.El ⊤}:
  ((V).contains (f x))↔ ((V).contains x):=by
 simpa only [invariant_set h r] using (h.1.apply_mem_image (x:=x) (U:=V))
end
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev W:=(t.w:(fixed ℤ))• (1:zMat z.L)
open NSA.Pin21 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Matrix NF Filter
section
variable {j:Stage} {L:Sample→Type} {K:Sample→StationField} {w:Sample→ℕ}
 {f:∀i,Fintype (L i)} {d:∀i,DecidableEq (L i)}
 (a:Rep j z.L L) (b:Rep j z.k K) (u:Rep j (idxFin (I:=z.L)) f)
 (v:Rep j (idxDec (I:=z.L)) d) (r:Rep j t.w w)
private lemma ponder41 {T R:Type} [Field R] (n:ℕ) (p q:DecidableEq T):
  icast R ((n:ℤ)• (letI:=p;(1:Matrix T T ℤ)))=(n:R)• (letI:=q;(1:Matrix T T R)):=by
 obtain rfl:p=q:=Subsingleton.elim ..
 letI:=p
 apply Matrix.ext;intro i j
 rw [icast_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply]
 split<;> simp
include a u v r
private lemma rw41:Rep j t.W (fun i=>(w i:ℤ)• (letI:=d i;(1:Matrix (L i) (L i) ℤ))):=by
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (NSA.P743Read.model₂ a a) (phnat (α:=ℤ) r)) (rone41 z a u v))
include b in
private lemma fw41:z.front t.W=z.natMat t.w:=by
 refine ((rfront41 z a b (rw41 t a u v r)).eq_iff
  (rep_matrixSMul b a a (rep_nn b r) (rep_matrixOne b a))).mpr ?_
 exact Eventually.of_forall fun i=>ponder41 (w i) (d i) (Classical.typeDecidableEq _)
private lemma comm41 {A:zMat z.L} {M:∀i,Matrix (L i) (L i) ℤ} (e:Rep j A M):
  t.W*A=A*t.W:=by
 have h:=rw41 t a u v r
 refine ((rmul41 z a u v h e).eq_iff (rmul41 z a u v e h)).mpr ?_
 apply Eventually.of_forall;intro i
 letI:=f i
 letI:=d i
 change ((w i:ℤ)• (1:Matrix (L i) (L i) ℤ))*M i=M i*((w i:ℤ)• (1:Matrix (L i) (L i) ℤ))
 rw [smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
end
set_option synthInstance.maxSize 2048 in
lemma front_W:z.front t.W= z.natMat t.w:=by
 let C:=ad (ad (ad (ad start z.L) z.k) (idxFin (I:=z.L))) (idxDec (I:=z.L))
 obtain ⟨j,s,g⟩:=(ad C t.w).ok
 exact fw41 t g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2
variable [Pages z] {s:Slot} {m:Mode} (hs:z.Live s) (hm:z.Valid m)
include hs hm
set_option synthInstance.maxSize 2048 in
lemma W_lane (A):
  (t.lane s m t.W).comp (t.lane s m A)= (t.lane s m A).comp (t.lane s m t.W):=by
 rw [← t.lane_mul hs hm, ← t.lane_mul hs hm]
 congr 1
 let C:=ad (ad (ad (ad start z.L) (idxFin (I:=z.L))) (idxDec (I:=z.L))) t.w
 obtain ⟨j,r,g⟩:=(ad C A).ok
 exact comm41 t g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2
set_option synthInstance.maxSize 2048 in
lemma W_bij:(t.lane s m t.W).Bijective:=by
 rw [lane,t.front_W]
 exact z.natY_bij_of_digit hs t.has hm t.positive (Scale.Tiny.mono t.charge z.sharp_ge)
set_option synthInstance.maxSize 2048 in
lemma FE:
  (t.lane s m t.F).comp (t.lane s m t.E)= t.lane s m t.W:=by
 rw [← t.lane_mul hs hm,t.undo]
set_option synthInstance.maxSize 2048 in
lemma F_bij:(t.lane s m t.F).Bijective:=
 Hom.Bijective.of_comp_outer (g:=t.lane s m t.E)
  (by rw [t.FE hs hm]; exact t.W_bij hs hm)
set_option synthInstance.maxSize 2048 in
lemma E_bij:(t.lane s m t.E).Bijective:=
 Hom.Bijective.of_comp_inner (f:=t.lane s m t.F)
  (by rw [t.FE hs hm]; exact t.W_bij hs hm)
set_option synthInstance.maxSize 2048 in
lemma NB:
  (t.lane s m t.N).comp (t.lane s m t.B)= t.lane s m t.W:=by
 rw [← t.lane_mul hs hm,t.inverse]
set_option synthInstance.maxSize 2048 in
lemma N_bij:(t.lane s m t.N).Bijective:=
 Hom.Bijective.of_comp_outer (g:=t.lane s m t.B)
  (by rw [t.NB hs hm]; exact t.W_bij hs hm)
set_option synthInstance.maxSize 2048 in
lemma B_bij:(t.lane s m t.B).Bijective:=
 Hom.Bijective.of_comp_inner (f:=t.lane s m t.N)
  (by rw [t.NB hs hm]; exact t.W_bij hs hm)
set_option synthInstance.maxSize 2048 in
lemma EU:
  (t.lane s m t.E).comp (t.lane s m t.U)= t.lane s m t.N:=by
 rw [← t.lane_mul hs hm,t.factor]
set_option synthInstance.maxSize 2048 in
lemma U_bij:(t.lane s m t.U).Bijective:=
 Hom.Bijective.of_comp_inner (f:=t.lane s m t.E)
  (by rw [t.EU hs hm]; exact t.N_bij hs hm)
set_option synthInstance.maxSize 2048 in
lemma BN:
  (t.lane s m t.B).comp (t.lane s m t.N)= t.lane s m t.W:=by
 apply Hom.ext;intro x
 apply (t.N_bij hs hm).1
 rw [← Hom.comp_apply, ← Hom.comp_apply (t.lane s m t.N) (t.lane s m t.W),
  ← Hom.comp_assoc,t.NB hs hm,t.W_lane hs hm]
variable (a:Stencil)
omit hs hm [Pages z] in
set_option maxHeartbeats 1600000 in
private lemma suppress41 {S:NSA.Obj.{0}} [HIdx S] (A:zMat S) (c d:Pas.Swatch S)
  (h:∀i j,c i=std true→d j=std true→A i j=0):zMask c*(A*zMask d)=0:=by
 obtain ⟨j,w,g⟩:=(ad (ad (ad (ad (ad (ad start S) A) c) d) (idxFin (I:=S))) (idxDec (I:=S))).ok
 exact suppressRep41 g.1.1.1.1.1.2 g.1.2 g.2 g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 h
omit hs hm [Pages z] in
set_option maxHeartbeats 1900000 in
private lemma order41 {S:NSA.Obj.{0}} (b:Line S) (A:zMat S) (k l:S):
  (Pin21.pred (ad (ad (ad start S) b) A)
   (by rintro ⟨⟨⟨_,L⟩,u⟩,x⟩;exact ∀ i j,x i j≠ 0→ u i≤ u j)→
   A k l≠ 0→ b k≤ b l)∧
  (Pin21.pred (ad (ad (ad start S) b) A)
   (by rintro ⟨⟨⟨_,L⟩,u⟩,x⟩;exact ∀ i j,x i j≠ 0→ u j≤ u i)→
   A k l≠ 0→ b l≤ b k):=by
 refine (askM (ad (ad (ad (ad (ad start S) b) A) k) l) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,L⟩,b⟩,A⟩,k⟩,l⟩
 exact ⟨fun h d=>h k l d,fun h d=>h k l d⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1900000 in
lemma U_zero {i j:a.I} (h:hval j< hval i):
  (t.P a s m i).comp ((t.lane s m t.U).comp (t.P a s m j))= 0:=by
 unfold P proj
 rw [← t.lane_mul hs hm, ← t.lane_mul hs hm, ← t.lane_zero hs hm]
 congr 1
 refine suppress41 _ _ _ ?_
 intro k l p q
 by_contra r
 have e:=(order41 t.index t.U k l).1 t.upper r
 have m:=a.bucket_mono e
 change t.band a k≤ t.band a l at m
 rw [(t.selected a).mp p,(t.selected a).mp q] at m
 exact (not_le.mpr h) m
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1900000 in
lemma N_zero {i j:a.I} (h:hval i< hval j):
  (t.P a s m i).comp ((t.lane s m t.N).comp (t.P a s m j))= 0:=by
 unfold P proj
 rw [← t.lane_mul hs hm, ← t.lane_mul hs hm, ← t.lane_zero hs hm]
 congr 1
 refine suppress41 _ _ _ ?_
 intro k l p q
 by_contra r
 have e:=(order41 t.index t.N k l).2 t.lower r
 have m:=a.bucket_mono e
 change t.band a l≤ t.band a k at m
 rw [(t.selected a).mp p,(t.selected a).mp q] at m
 exact (not_le.mpr h) m
variable [z.G.Small a.I]
set_option synthInstance.maxSize 2048 in
lemma N_past (k:(fixed ℕ)):
   (t.lane s m t.N).image (past (t.P a s m) k)≤ past (t.P a s m) k:=by
 rw [Hom.image_le_iff]
 intro x hx
 rw [mem_past (legal_fun fun I _ _=>legal_auto (t.Y s m) I) (((t.legal_P a).app (legal_all s)).app (legal_all m))] at hx ⊢
 intro i hi
 rw [← Hom.comp_apply, ← Obj.Sub.mem_bot]
 apply t.map_mem_of_P a hs hm
 intro j
 rw [Obj.Sub.mem_bot]
 rcases lt_or_ge (hval i) (hval j) with h | h
 · rw [← Hom.comp_apply,Hom.comp_assoc,t.N_zero hs hm a h]; simp
 · rw [hx j (h.trans_lt hi),Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
lemma W_past (k:(fixed ℕ)):
  (t.lane s m t.W).image (past (t.P a s m) k)≤ past (t.P a s m) k:=by
 rw [Hom.image_le_iff]
 intro x hx
 rw [mem_past (legal_fun fun I _ _=>legal_auto (t.Y s m) I) (((t.legal_P a).app (legal_all s)).app (legal_all m))] at hx ⊢
 intro i hi
 rw [← Hom.comp_apply, ← t.W_lane hs hm,Hom.comp_apply,hx i hi,Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
lemma B_past (k:(fixed ℕ)) (x:(t.Y s m).El ⊤):
  (∀ i,hval i< k→ t.P a s m i (t.lane s m t.B x)= 0)↔
  ∀ i,hval i< k→ t.P a s m i x= 0:=by
 rw [← mem_past (legal_fun fun I _ _=>legal_auto (t.Y s m) I) (((t.legal_P a).app (legal_all s)).app (legal_all m)), ← mem_past (legal_fun fun I _ _=>legal_auto (t.Y s m) I) (((t.legal_P a).app (legal_all s)).app (legal_all m)),
  ← mem_invariant (t.N_bij hs hm) (t.N_past hs hm a k),
  ← Hom.comp_apply,t.NB hs hm]
 exact mem_invariant (t.W_bij hs hm) (t.W_past hs hm a k)
set_option synthInstance.maxSize 2048 in
lemma B_diag (i:a.I) {x:(t.Y s m).El ⊤}
   (h: ∀ j,hval j< hval i→ t.P a s m j x= 0):
   t.P a s m i (t.lane s m t.B x)= 0↔ t.P a s m i x= 0:=by
 have g:=(t.B_past hs hm a (hval i) x).mpr h
 have idx (j:a.I):hval j< hval i+ 1↔ hval j< hval i∨ j= i:=by
   refine (ask (ad (ad (ad start a.n) i) j) _).use ?_
   rintro ⟨⟨⟨_,n⟩,i⟩,j⟩
   change Fin n at i j
   change j.val< i.val+ 1↔ j.val< i.val∨ j=i
   omega
 have test:=t.B_past hs hm a (hval i+1) x
 have li:=(idx i).mpr (Or.inr rfl)
 constructor
 · intro w
   apply test.mp _ i li
   intro j e
   rcases (idx j).mp e with e|rfl
   · exact g _ e
   · exact w
 · intro w
   apply test.mpr _ i li
   intro j e
   rcases (idx j).mp e with e|rfl
   · exact h _ e
   · exact w
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev out (a:Stencil) (i:a.I):=t.cut (a.atTime i)
set_option synthInstance.maxSize 2048 in
abbrev spot (a:Stencil) (i:a.I):=t.can (t.out a i)
set_option synthInstance.maxSize 2048 in
abbrev twist:=t.lane t.s .sep t.B
set_option synthInstance.maxSize 2048 in
abbrev pull:=t.twist.comp (t.hw t.s)
set_option synthInstance.maxSize 2048 in
abbrev push:=(t.gw t.s).comp t.encode
variable (a:Stencil)
set_option synthInstance.maxSize 2048 in
abbrev row (f:t.Can.End) (i:a.I):(OAI.NumberTheory.RankCircuits.HX.Hom t.Can (t.spot a i)):=
 (t.trim (a.atTime i)).comp ((t.P a t.s .canon i).comp f)
set_option synthInstance.maxSize 2048 in
lemma legal_out:Legal (t.out a):=by
 refine legal_fun fun I _ i=>?_
 exact t.legal_cut.map ((legal_ieval_const a.time).map (P743Read.indexLeg.map i))
set_option synthInstance.maxSize 2048 in
lemma legal_spot:Legal (t.spot a):=by
 exact legal_fun fun _ _ i=>t.legal_can.map ((t.legal_out a).map i)
set_option synthInstance.maxSize 2048 in
lemma legal_row:Legal (t.row a):=by
 refine legal_fun fun _ _ f=>plot_fun fun I r _ i=>?_
 have y:=legal_auto t.Can I
 have x:=(t.legal_spot a).map i
 have q:=(((t.legal_P a).app (legal_all t.s)).app (legal_all Mode.canon)).map i
 have w:=((((Hom.legal_comp.map y).app y).app y).app q).app (f.reindex r)
 have l:=t.legal_trim.map ((legal_ieval_const a.time).map (P743Read.indexLeg.map i))
 exact ((((Hom.legal_comp.map y).app y).app x).app l).app w
variable [z.G.Small a.I]
set_option synthInstance.maxSize 2048 in
def K:t.Can.Sub:=(Hom.pi (t.row a 1)).ker
set_option synthInstance.maxSize 2048 in
def Q:t.Sep.Sub:=(t.R t.s).preimage (t.K a)
set_option synthInstance.maxSize 2048 in
def scan (f:t.Can.End):z.G.R:=f.range.leak (t.K a)
set_option synthInstance.maxSize 2048 in
abbrev vol:=t.scan a 1
set_option synthInstance.maxSize 2048 in
abbrev cost:=t.scan a (t.walk t.s)
set_option synthInstance.maxSize 2048 in
abbrev gated (s):=(t.lane s .canon t.B).comp (t.tilt s)
set_option synthInstance.maxSize 2048 in
abbrev fee:=t.scan a (t.gated t.s)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma mem_K {x:t.Can.El ⊤}:
  ((t.K a).contains x)↔ ∀ i,((t.tail (a.atTime i)).contains (t.P a t.s .canon i x)):=by
 rw [K,mem_pi_ker (t.legal_spot a) ((t.legal_row a).app (legal_all 1))]
 simp [row,tail,Plates.tailY,trim,cut]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma scan_rank (f):t.scan a f= (Hom.pi (t.row a f)).rank:=by
 have ker:(Hom.pi (t.row a f)).ker= f.preimage (t.K a):=by
  apply Obj.Sub.ext;intro x
  rw [mem_pi_ker (t.legal_spot a) ((t.legal_row a).app (legal_all f)),Hom.mem_preimage,t.mem_K]
  simp [row,tail,Plates.tailY,trim,cut]
 rw [scan,Hom.range,Hom.leak_image, ← ker,Obj.Sub.top_leak]
 exact sub_eq_of_eq_add' (ker_rank _).symm
set_option synthInstance.maxSize 2048 in
lemma dim_K:(t.K a).dim+ t.vol a= t.Can.dim:=by
 rw [vol,t.scan_rank]
 exact ker_rank _
variable [Pages z]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma mem_Q {x:t.Sep.El ⊤}:
  ((t.Q a).contains x)↔ ∀ i,
   ((t.tail (a.atTime i)).contains (t.R t.s (t.P a t.s .sep i x))):=by
 rw [Q,Hom.mem_preimage,t.mem_K]
 refine forall_congr' fun i=> ?_
 rw [← Hom.comp_apply, ← t.R_lane le_rfl,Hom.comp_apply]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma K_mono {b:Stencil} [z.G.Small b.I] (h: ∀ k,a.depth k≤ b.depth k):
   t.K b≤ t.K a:=by
 rw [Obj.Sub.le_iff]
 intro x hx
 rw [t.mem_K] at hx ⊢
 intro i
 apply t.map_mem_of_P b t.live z.valid_canon
 intro j
 rcases le_or_gt (a.atTime i) (b.atTime j) with le | gt
 · exact t.tail_anti le (t.lane_tail _ (hx j))
 suffices (t.P a t.s .canon i).comp (t.P b t.s .canon j)= 0 by
   rw [← Hom.comp_apply,this]; simp
 have disj (k):t.tile a i k= std true→ t.tile b j k≠ std true:=by
   intro r l
   rw [← t.depth a r, ← t.depth b l] at gt
   exact gt.not_ge (h _)
 unfold P proj
 rw [← t.lane_mul t.live z.valid_canon, ← t.lane_zero t.live z.valid_canon]
 congr 1
 exact dis41 _ _ disj
set_option synthInstance.maxSize 2048 in
lemma Q_mono {b:Stencil} [z.G.Small b.I] (h: ∀ k,a.depth k≤ b.depth k):
  t.Q b≤ t.Q a:=
 Hom.preimage_mono _ (t.K_mono a h)
set_option synthInstance.maxSize 2048 in
lemma scan_mono {b:Stencil} [z.G.Small b.I] (h: ∀ k,a.depth k≤ b.depth k)
  (f):t.scan a f≤ t.scan b f:=
 Obj.Sub.leak_anti_right _ (t.K_mono a h)
set_option synthInstance.maxSize 2048 in
lemma dim_gap {b:Stencil} [z.G.Small b.I] (h: ∀ k,a.depth k≤ b.depth k):
  (t.Q a).dim- (t.Q b).dim≤ t.vol b- t.vol a:=by
 have d:(t.Q a).leak (t.Q b)≤ (t.K a).leak (t.K b):=
  Hom.leak_preimage_le ..
 rw [Obj.Sub.leak,Obj.Sub.leak,inf_eq_right.mpr (t.Q_mono a h),
  inf_eq_right.mpr (t.K_mono a h)] at d
 linarith only [d,t.dim_K a,t.dim_K b]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma vert_Q {M} (g:z.k.IntegralAt t.p M) (h:(t.vert M).Bijective)
  (cross: ∀ i,(t.P a t.s .canon i).comp (t.vv t.s .canon M)=
   (t.vv t.s .canon M).comp (t.P a t.s .canon i)):
  (t.vert M).image (t.Q a)= t.Q a:=by
 refine invariant_set h ?_
 rw [Hom.image_le_iff]
 intro x
 rw [Q,Hom.mem_preimage,Hom.mem_preimage,t.mem_K,t.mem_K,
  ← Hom.comp_apply (t.R t.s),t.R_v le_rfl g,Hom.comp_apply]
 intro hx i
 rw [← Hom.comp_apply,cross,Hom.comp_apply]
 exact t.v_tail _ g (hx i)
set_option synthInstance.maxSize 2048 in
lemma W_Q:(t.lane t.s .sep t.W).image (t.Q a)= t.Q a:=
 t.vert_Q a ((z.ok_fromInt _).integralAt _) (t.W_bij t.live z.valid_sep)
  (fun _=> (t.W_lane t.live z.valid_canon _).symm)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma U_Q:(t.lane t.s .sep t.U).image (t.Q a)= t.Q a:=by
 refine invariant_set (t.U_bij t.live z.valid_sep) ?_
 rw [Hom.image_le_iff]
 intro x
 rw [Q,Hom.mem_preimage,Hom.mem_preimage,t.mem_K,t.mem_K,
   ← Hom.comp_apply (t.R t.s),t.R_lane le_rfl,Hom.comp_apply]
 intro hx i
 rw [← Hom.comp_apply]
 apply t.map_mem_of_P a t.live z.valid_canon
 intro j
 rcases lt_or_ge (hval j) (hval i) with d | d
 · rw [← Hom.comp_apply,Hom.comp_assoc,t.U_zero t.live z.valid_canon a d]
   simp
 · rw [Hom.comp_apply]
   exact t.lane_tail _ (t.lane_tail _ (t.tail_anti (a.at_mono d) (hx j)))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma pull_push:t.pull.image (t.push.image (t.Q a))= t.Q a:=by
 nth_rw 1 [← t.U_Q a]
 change ((t.lane _ _ _).comp _).image (((t.gw _).comp (t.lane _ _ _)).image _)= _
 rw [Hom.image_comp (t.gw _), ← Hom.image_comp (t.lane ..),t.EU t.live z.valid_sep,
  ← Hom.image_comp _ (t.gw _),Hom.comp_assoc,t.hw_gw t.live,Hom.comp_id,
  ← Hom.image_comp,t.BN t.live z.valid_sep,t.W_Q a]
set_option synthInstance.maxSize 2048 in
lemma cost_eq:t.cost a= t.wall.leak (t.Q a):=by
 rw [cost,scan, ← t.R_change le_rfl,Hom.range,Hom.image_comp,Hom.leak_image]
 rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma fee_eq:t.fee a= (t.pull.image t.wall).leak (t.Q a):=by
 have e:t.gated t.s= (t.R t.s).comp (t.pull.comp (t.change t.s)):=by
  rw [gated,tilt, ← Hom.comp_assoc, ← t.R_lane le_rfl,Hom.comp_assoc,pull,Hom.comp_assoc]
 rw [fee,scan,e,Hom.range,Hom.image_comp,Hom.image_comp,Hom.leak_image]
 rfl
set_option synthInstance.maxSize 2048 in
lemma plain_loss:
  (t.Q a).leak t.wall= t.cost a+ (t.Q a).dim- t.wall.dim:=by
 rw [t.cost_eq,Obj.Sub.leak,Obj.Sub.leak,inf_comm]
 ring
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma gated_loss:
  (t.push.image (t.Q a)).leak t.wall= t.fee a+ (t.Q a).dim- t.wall.dim:=by
 have h:t.pull.Injective:=
  (t.B_bij t.live z.valid_sep).1.comp (t.hw_bij t.live).1
 rw [t.fee_eq, ← h.leak_image,t.pull_push,Obj.Sub.leak,Obj.Sub.leak,inf_comm,
  h.dim_image]
 ring
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma cop_beta {i k} (ne:i≠ k) (h:P.c i k= 0):
  IsCoprime (P.β i) (P.β k):=by
 have m:(1:P.T)∈ box (P.β i) (P.β k):=by
  rw [P.box_beta ne,h,pow_zero]
  exact box_right _ _
 exact Ideal.mem_span_pair.mp m
lemma cop_beta_unit {i x} (h: ‖P.eval i x‖ = 1):
  IsCoprime (P.β i) x:=by
 obtain ⟨y,z,e⟩:=P.beta_unit _ _ h
 exact ⟨-z,y,by linear_combination e⟩
abbrev IntegralNode (v:FinEmb K p) (i:Node K J) (x:K):=
 ‖v (i.2 x)‖ ≤ 1
lemma node_den [PrismAPI] {i:Node K J} {x:K} (h:IntegralNode v i x):
  ∃ a b:P.T,IsCoprime (P.β i) a∧ P.ι a* P.κ x= P.ι b:=by
 obtain ⟨a,b,h,e⟩:=PrismAPI.local_frac (PrismRaw.changeColor v i.2) _ h
 exact ⟨Over.ofR _ a,Over.ofR _ b,
  P.cop_beta_unit (by rw [PrismRaw.eval_ofR]; exact h),
  by rw [← P.κ_of, ← map_mul,e,P.κ_of]⟩
variable {D:Type}
lemma interpolate [PrismAPI] {s:Finset D} {g:D→ Node K J} {y:D→ K}
  (hg:Set.InjOn g ↑s)
  (hy: ∀ i∈ s,IntegralNode v (g i) (y i))
  (co: ∀ i∈ s, ∀ k∈ s,0< P.c (g i) (g k)→ y i= y k)
  (m:D→ ℕ):
  ∃ r:P.T, ∀ i∈ s,
    P.atX (P.β (g i)^ m i) (P.ι r)= P.atX (P.β (g i)^ m i) (P.κ (y i)):=by
 classical
 induction s using Finset.induction_on with
 | empty=> exact ⟨0,by simp⟩
 | insert i s _ ih=>
  have hi:=Finset.mem_insert_self i s
  have mono:=Finset.subset_insert i s
  obtain ⟨r,hr⟩:=ih (hg.mono mono) (fun k h=> hy k (mono h))
    (fun j hj k hk=> co j (mono hj) k (mono hk))
  obtain ⟨a,b,cop,ab⟩:=P.node_den (hy i hi)
  let f k:=P.β (g k)^m k
  let d:= ∏ k∈ s with y i≠ y k,f k
  have c:IsCoprime (f i) (d*a):=by
    refine (IsCoprime.prod_right ?_).mul_right cop.pow_left
    intro k hk
    obtain ⟨hk,ne⟩:=Finset.mem_filter.mp hk
    exact (P.cop_beta (fun e=> ne (congrArg y (hg hi (mono hk) e)))
      (Nat.eq_zero_of_not_pos (fun p=> ne (co i hi k (mono hk) p)))).pow
  obtain ⟨u,w,e⟩:=c
  refine ⟨r+ w*d*(b- a*r),fun k hk=> ?_⟩
  change P.atX (f k) _= _
  rw [map_add,map_add,map_mul,map_mul,map_sub,map_sub,← ab]
  simp only [map_mul]
  rcases Finset.mem_insert.mp hk with rfl|hk
  · replace e:=congrArg (fun t=> P.atX (f k) (P.ι t)) e
    simp [P.atX_self] at e
    linear_combination
      (P.atX (f k) (P.κ (y k))- P.atX (f k) (P.ι r))* e
  · rw [hr k hk]
    by_cases eq:y i= y k
    · rw [eq,sub_self,mul_zero,add_zero]
    · have dv:f k∣ d:=Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hk,eq⟩)
      rw [P.atX_zero.mpr (map_dvd _ dv),mul_zero,zero_mul,add_zero]
end OAI.NumberTheory.RankCircuits.WPrism
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
section
variable (z:Station) (s:Slot) (p:HPrime) (i:(fixed ℕ))
set_option synthInstance.maxSize 2048 in
def engrave (X:(z.X s).Flag):(z.vault s p i).Flag:=
 (z.vl_surjective s p i).push (z.dyHome s p .canon X)
set_option synthInstance.maxSize 2048 in
lemma legal_engrave:Legal z.engrave:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ d=>
  plot_fun fun J v _ t=>?_
 have s:=((a.reindex r).reindex u).reindex v
 have p:=(b.reindex u).reindex v
 have i:=d.reindex v
 have y:=((z.legal_Y.map s).app p).app (legal_all Mode.canon).plot
 have w:=((z.legal_vault.map s).app p).app i
 have l:=((z.legal_vl.map s).app p).app i
 have f:=(((z.legal_dyHome.map s).app p).app (legal_all Mode.canon).plot).app t
 exact ((((Hom.Surjective.legal_push.map y).app w).app l).app (plot_proof _)).app f
variable {p}
set_option synthInstance.maxSize 2048 in
def etching (hp:z.Has p):CutMap (z.X s) (z.vault s p i):=
 ⟨z.etch s p i,z.etch_mono s i hp,z.etch_bot s i hp,z.etch_top s i hp,((z.legal_etch.app (legal_all s)).app (legal_all p)).app (legal_all i)⟩
set_option synthInstance.maxSize 2048 in
lemma legal_etching:Legal (@etching z):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ d=>
  plot_fun fun J v _ t=>?_
 exact ((z.legal_etch.map (((a.reindex r).reindex u).reindex v)).app
  ((b.reindex u).reindex v)).app (d.reindex v)
set_option synthInstance.maxSize 2048 in
lemma cut_engrave (hp:z.Has p) (X:(z.X s).Flag) (t):
  (z.engrave s p i X).cut t= z.etch s p i (X.cut t):=by
 rw [engrave,Hom.Surjective.cut_push,z.cut_dyHome _ hp,etch]
set_option synthInstance.maxSize 2048 in
lemma engrave_eq (hp:z.Has p):z.engrave s p i= (z.etching s i hp).map:=by
 funext X; apply HX.Obj.Flag.ext; intro t; exact z.cut_engrave s i hp _ t
set_option synthInstance.maxSize 2048 in
lemma engrave_fits (hp:z.Has p) {X:(z.X s).Flag} {g} (hx:X.Fits g):
  (z.engrave s p i X).Fits g:=by
 rw [z.engrave_eq s i hp]
 exact hx.map _
end
section
variable {z:Station} {s:Slot}
set_option synthInstance.maxSize 2048 in
structure SheetStable (g:Scale) (X:(z.X s).Flag):Prop where
 fits:X.Fits g
 stable (t:(fixed ℝ)):z.Stable s g (X.cut t)
end
set_option synthInstance.maxSize 2048 in
def Vaulted (z:Station) (g:Scale) (s:Slot) (p:HPrime) (i:(fixed ℕ)):=
 z.Room g s p i∧ s.Good g∧ OAI.NumberTheory.RankCircuits.Growth.Grow (g.v) (1) (z.fare p i)
set_option synthInstance.maxSize 2048 in
private lemma bandBound52 (g:Scale) (s:Slot):g.Mod (s.b/s.a):=
 B35.down (B35.twoMod g) (div_pos s.b_pos s.a_pos).le s.de37
def band (z:Station) (s:Slot):z.G.R:=
 z.G.res' (s.b/ s.a) (bandBound52 _ _)
section
set_option synthInstance.maxSize 2048 in
lemma legal_band (z:Station):Legal z.band:=by
 refine Scale.legal_res_of_mod (f:=fun s:Slot=>s.b/s.a) ?_ (bandBound52 _)
 refine legal_fun fun _ _ h=>?_
 have v:=Lift.plot_map Stamp.toBand h
 exact PV.div (Lift.plot_map Band.b v) (Lift.plot_map Band.a v)
set_option synthInstance.maxSize 2048 in
lemma band_one (z:Station) (s:Slot):1≤ z.band s:=by
 have a:1≤ s.b/ s.a:=(le_div_iff₀ s.a_pos).mpr (by rw [one_mul]; exact s.lt.le)
 unfold band Scale.res'
 simpa only [Scale.res_one] using (Scale.res_le_iff z.G.mod_one (bandBound52 z.G s)).mpr (AlmostLE.of_le a)
end
namespace Vaulted
variable {z:Station} {g:Scale} {s:Slot} {p:HPrime} {i j:(fixed ℕ)}
 (h:z.Vaulted g s p i)
include h
section
set_option synthInstance.maxSize 2048 in
lemma room:z.Room g s p i:=h.1
set_option synthInstance.maxSize 2048 in
lemma good:s.Good g:=h.2.1
set_option synthInstance.maxSize 2048 in
lemma hp:z.Has p:=h.room.hp
set_option synthInstance.maxSize 2048 in
private lemma large52 {x:Hy ℝ} (m:g.Mod x) (l:Grow g.v 1 x):
  Grow (z.G.res g.v) 1 (z.G.res x):=by
 have gg:=h.room.gd.trans z.dg35
 apply (C38.changeG gg).mpr
 rw [Scale.R.val_one]
 by_contra k
 have t:g.Tiny (z.G.res x).val:=k
 have w:=Scale.Tiny.mono (Scale.res_approx (m.mono gg)) gg
 have e:g.Tiny x:=by simpa only [sub_add_cancel] using w.add t
 exact e l
set_option synthInstance.maxSize 2048 in
lemma fare_mod:OAI.NumberTheory.RankCircuits.Growth.Grow ((z.G.res g.v)) ((z.G.res (z.fare p (i:(fixed ℕ))))) (1):=h.room.fare_mod
set_option synthInstance.maxSize 2048 in
lemma fare_large:OAI.NumberTheory.RankCircuits.Growth.Grow ((z.G.res g.v)) (1) ((z.G.res (z.fare p (i:(fixed ℕ))))):=h.large52 h.room.mf h.2.2
lemma fare_pos:0< (z.G.res (z.fare p (i:(fixed ℕ)))):=by
 exact lt_of_le_of_ne h.room.fare_nonneg
  (Ne.symm (Grow.nonzero h.fare_large one_ne_zero))
end
set_option synthInstance.maxSize 2048 in
private lemma dim_est:
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq ((z.G.res g.v)) (((z.vault s p i)).dim) ((z.G.res (z.fare p (i:(fixed ℕ))))* z.G.res s.nu)∧
  OAI.NumberTheory.RankCircuits.Growth.Grow ((z.G.res g.v)) (((z.vault s p i)).dim) (1)∧ OAI.NumberTheory.RankCircuits.Growth.Grow ((z.G.res g.v)) (1) (((z.vault s p i)).dim):=by
 have k:=h.room.dim_vault
 refine ⟨k,?_⟩
 have gg:=h.room.gd.trans z.dg35
 have m:=Slot.nu35 h.good.1
 have a:Grow (z.G.res g.v) (z.G.res s.nu) 1:=(C38.changeG gg).mpr (B35.resMod gg m)
 have q:Grow g.v 1 s.nu:=by
  have w:=Grow.mul (show Grow g.v s.nu⁻¹ 1 from Slot.miNu37 h.good) (Grow.refl s.nu)
  rwa [inv_mul_cancel₀ s.nu_pos.ne',one_mul] at w
 have l:=Grow.mul h.fare_large (h.large52 m q)
 have b:=Grow.mul h.fare_mod a
 rw [one_mul] at l b
 refine ⟨AlmostEq.bounded k b,?_⟩
 by_contra t
 have y:Much (z.G.res g.v) (z.vault s p i).dim 1:=t
 have w:=Much.add (AlmostEq.symm k) y
 rw [sub_add_cancel] at w
 exact w l
set_option synthInstance.maxSize 2048 in
lemma volume_eq:((z.vault s p i)).volumeUnit= ((z.vault s p i)).dim:=by
 apply volumeUnit_eq
 have r:=h.room.gd.trans_lt h.room.live.warm.2
 apply C38.unit r (z.vault s p i).dim_nonneg
 have l:=(C38.changeG r.le).mp h.dim_est.2.2
 rw [Scale.R.val_one] at l
 exact fun m=>m l
set_option synthInstance.maxSize 2048 in
lemma volume:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq ((z.G.res g.v)) (((z.vault s p i)).volumeUnit) ((z.G.res (z.fare p (i:(fixed ℕ))))* z.G.res s.nu):=by rw [h.volume_eq]; exact h.dim_est.1
set_option synthInstance.maxSize 2048 in
lemma volume_mod:OAI.NumberTheory.RankCircuits.Growth.Grow ((z.G.res g.v)) (((z.vault s p i)).volumeUnit) (1):=by rw [h.volume_eq]; exact h.dim_est.2.1
set_option synthInstance.maxSize 2048 in
lemma volume_large:OAI.NumberTheory.RankCircuits.Growth.Grow ((z.G.res g.v)) (1) (((z.vault s p i)).volumeUnit):=by rw [h.volume_eq]; exact h.dim_est.2.2
variable {X Y:(z.X s).Flag}
set_option synthInstance.maxSize 2048 in
lemma toward (hx:SheetStable g X) (hy:SheetStable g Y)
  (k:z.Vaulted g s p j) (ij:i≤ j):
  Spill g 1 ((z.engrave s p) i X) ((z.engrave s p) i Y) ((z.engrave s p) j X) ((z.engrave s p) j Y):=by
 refine ⟨h.room.gd.trans z.dg35,zero_le_one,z.engrave_fits s i h.hp hx.fits,
  z.engrave_fits s i h.hp hy.fits,fun t u _=> ?_⟩
 simp only [z.cut_engrave s _ h.hp]
 refine Spill.normalize _ _ _ _ k.fare_pos
  (by simpa only [one_mul] using Grow.mul k.fare_large h.volume_large) ?_
  (k.room.leak_ratio ij (hx.stable _) (hy.stable _))
 rw [one_mul]
 have a:=AlmostEq.mul_left k.volume h.fare_mod
 rw [mul_left_comm] at a
 exact AlmostEq.le (AlmostEq.trans a (AlmostEq.mul_left (AlmostEq.symm h.volume) k.fare_mod))
end Vaulted
variable {z:Station} {s:Slot}
set_option synthInstance.maxSize 2048 in
lemma volume_X (s:Slot) (good:s.Good z.u):
  (z.X s).volumeUnit= z.G.res s.mu:=by
 rw [(z.weftOK good).unit_X,z.dim_X (z.live good.1)]
section
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
lemma band_both (z:Station) (hs:z.Live s):
   z.G.res s.a⁻¹* z.G.res s.mu≤ z.band s* z.G.res s.nu∧
   z.G.res s.nu≤ z.band s* (z.G.res s.b⁻¹* z.G.res s.mu):=by
 obtain ⟨mx,ma,mb,m,n⟩:
    z.G.Mod (s.b/ s.a)∧ z.G.Mod s.a⁻¹∧ z.G.Mod s.b⁻¹∧
    z.G.Mod s.mu∧ z.G.Mod s.nu:=by
   have h:=Slot.later35 hs.mod z.dg35
   exact ⟨bandBound52 _ _,h.2.1,B35.down h.2.1 (inv_pos.mpr s.b_pos).le
    (inv_anti₀ s.a_pos s.lt.le),Slot.mu35 h,Slot.nu35 h⟩
 have e:z.band s* z.G.res s.b⁻¹= z.G.res s.a⁻¹:=by
   unfold band Scale.res'
   rw [← Scale.res_mul mx mb]
   congr 1
   field_simp [s.a_pos.ne',s.b_pos.ne']
 have bn:=zero_le_one.trans (z.band_one s)
 constructor
 · rw [← e,mul_assoc]
   refine mul_le_mul_of_nonneg_left ?_ bn
   rw [← Scale.res_mul mb m,Scale.res_le_iff (mb.mul m) n,← div_eq_inv_mul]
   exact AlmostLE.of_le s.nu_bounds.1
 · rw [← mul_assoc,e,← Scale.res_mul ma m,Scale.res_le_iff n (ma.mul m),← div_eq_inv_mul]
   exact AlmostLE.of_le s.nu_bounds.2
end
set_option synthInstance.maxSize 2048 in
lemma Vaulted.contract {g p i} (h:z.Vaulted g s p i)
  {X Y:(z.X s).Flag} (hx:SheetStable g X) (hy:SheetStable g Y):
  Spill g (z.band s) (z.engrave s p i X) (z.engrave s p i Y) X Y:=by
 have bn:=zero_le_one.trans (z.band_one s)
 refine ⟨h.room.gd.trans z.dg35,bn,z.engrave_fits s i h.hp hx.fits,z.engrave_fits s i h.hp hy.fits,
  fun t u _=> ?_⟩
 rw [z.cut_engrave s i h.hp,z.cut_engrave s i h.hp]
 have l:=h.room.leak_contract (hx.stable t) (hy.stable u)
 rw [← one_mul ((z.etch s p i (X.cut t)).leak _)] at l
 refine Spill.normalize _ _ _ _ zero_lt_one (by simpa using h.volume_large) ?_ l
 rw [one_mul,volume_X _ (Slot.good37 h.good h.room.gu),mul_assoc]
 refine AlmostLE.trans (AlmostLE.of_le (mul_le_mul_of_nonneg_left (z.band_both h.room.live).1
  h.fare_pos.le)) ?_
 rw [mul_left_comm]
 have gg:=h.room.gd.trans z.dg35
 exact AlmostLE.mul_left_nonneg (AlmostEq.le (AlmostEq.symm h.volume)) bn
  ((C38.changeG gg).mpr (B35.resMod gg (bandBound52 _ _)))
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pLe3
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
namespace Mesh
variable (P:Mesh) {G:Scale}
private lemma twoBase (g:Scale):Grow g.v 2 1:=Grow.base_of_le (by
 rw [abs_of_pos g.v_pos,abs_of_pos zero_lt_two]; exact g.two_le)
private lemma shrink {a b:fixed ℝ} (h:AlmostEq G.v a b):AlmostEq 2 a b:=
 fun w=>h (w.change (twoBase G))
instance:G.ModMass P.measure:=⟨P.finite.change (twoBase G)⟩
lemma weigh_r [G.Small P.I] (f:P.I→ G.R) (hf:Legal f):
  reval P.measure f= Scale.sum (fun i=> G.res P.ℓ* f i):=by
 have hl:G.Mod P.ℓ:=(Much.grow P.short.2).change (twoBase G)
 obtain ⟨g,hg,rfl⟩:=hf.liftRes
 simp_rw [← Scale.res_mul hl (hg _)]
 have e:=legal_ieval_const g
 have w:Legal (fun i=> P.ℓ*g i):=legal_fun fun D _ k=>
  Lift.plot_map₂ (· * ·) (legal_all P.ℓ D) (e.map k)
 rw [reval_res _ e hg,Scale.sum_res w (fun i=> hl.mul (hg i)),P.weigh _ e]
lemma span_le_r (F:P.I→ ℝ) (hb:HSpan.Bdd F) (f:P.I→ G.R) (hf:Legal f)
  (h: ∀ i,(pLe3 2 (G.ofReal (F i)) (f i))):
  (pLe3 2 (G.ofReal (P.span.eval F)) (reval P.measure f)):=by
 obtain ⟨g,hg⟩:=hf.approxRes
 have k i:pLe3 2 (std (F i)) (g i):=by
  have u:=HasSt.val.mpr (HasSt.ofReal G (F i))
  have v:AlmostLE 2 (G.ofReal (F i)).val (f i).val:=h i
  exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm u))
   (AlmostLE.trans v (AlmostEq.le (AlmostEq.symm (shrink (hg i)))))
 have u:=HasSt.val.mpr (HasSt.ofReal G (P.span.eval F))
 have b:=P.extends_span _ hb _ (legal_ieval_const g) k
 have r:=shrink (reval_approx P.measure (f:=f) (legal_ieval_const g) hg)
 change AlmostLE 2 (G.ofReal (P.span.eval F)).val (reval P.measure f).val
 exact AlmostLE.trans (AlmostEq.le u) (AlmostLE.trans b (AlmostEq.le r))
lemma riemann_r (f:ℝ→ ℝ) (hf:Continuous f) (g:P.I→ G.R) (hg:Legal g)
  (h: ∀ i,HasSt (g i) (f (P.place i))):
  HasSt (reval P.measure g) (∫ t in 0..P.d,f t):=by
 obtain ⟨u,hu⟩:=hg.approxRes
 have k i:HasSt (u i) (f (P.place i)):=(HasSt.val.mpr (h i)).of_approx (shrink (hu i))
 exact HasSt.val.mp ((P.riemann _ hf _ (legal_ieval_const u) k).of_approx
  (AlmostEq.symm (shrink (reval_approx P.measure (f:=g) (legal_ieval_const u) hu))))
end Mesh
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
variable {G:Scale} {J:Obj} [Testable J] {f g:J→ G.R}
lemma expect_le (P:HDist J) (hf:Legal f) (hg:Legal g)
  (h: ∀ j,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (f j) (g j)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (rexpect P f) (rexpect P g):=by
 have:=HDist.nonempty P
 have L:=legal_bin Scale.legal_sub hf hg
 obtain ⟨i,hb⟩:=L.exists_max
 have l:=reval_mono (HDist.measure P) L (legalK (f i-g i)) hb
 rw [reval_sub _ hf hg] at l
 change rexpect P f-rexpect P g≤ rexpect P (fun _=>f i-g i) at l
 rw [rexpect_const] at l
 exact almost_shift (AlmostLE.of_le l) (h i) (by ring)
structure Dither (G:Scale) (J:Obj) where
 P:HDist J
 sign:J→ G.R
 u:J→ G.R
 signs (j:J):sign j= 1∨ sign j= -1
 bounds (j:J): |u j| ≤ 1
 sign_legal:Legal sign
 u_legal:Legal u
 mean:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (rexpect P (fun j=> sign j* u j)) (1)
 variance:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (rexpect P (fun j=> (u j)^2- 1/3)) (1)
namespace Dither
variable (U:Dither G J)
omit [Testable J] in
lemma sample (j:J):
  ∃ i u:ℝ,(i= 1∨ i= -1)∧ |u| ≤ 1∧ U.sign j= G.ofReal i∧ HasSt (U.u j) u:=by
 obtain ⟨i,h,hi⟩: ∃ i:ℝ,(i= 1∨ i= -1)∧ U.sign j= G.ofReal i:=by
  rcases U.signs j with h|h
  · exact ⟨1,.inl rfl,by rw [h,St.cast_one]⟩
  · exact ⟨-1,.inr rfl,by rw [h,St.cast_neg,St.cast_one]⟩
 have s:=has_sts (show OAI.NumberTheory.RankCircuits.Growth.Grow (2) (U.u j) (1) from OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (by rw [abs_one];exact U.bounds j))
 exact ⟨i,sts (U.u j),h,(s.abs.le .one).mpr (AlmostLE.of_le (U.bounds j)),hi,s⟩
open St
lemma lower (hf:Legal f) (x:ℝ) (price:ℝ→ ℝ→ ℝ)
   (hprice: ∃ a b, ∀ i u:ℝ,(i= 1∨ i= -1)→
    price i u= x+ i*u*a+ (u^2-1/3)*b)
   (h: ∀ j i u,(i= 1∨ i= -1)→ |u| ≤ 1→ U.sign j= G.ofReal i→
    HasSt (U.u j) u→ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal (price i u)) (f j)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal x) (rexpect U.P f):=by
 obtain ⟨a,b,hp⟩:=hprice
 let F j:=G.ofReal x+ G.ofReal a*(U.sign j*U.u j)+ G.ofReal b*((U.u j)^2-1/3)
 have L:=legal_bin Scale.legal_mul U.sign_legal U.u_legal
 have Q:Legal (fun j=>(U.u j)^2):=legal_fun fun _ _ h=>
   (Scale.legal_pow 2).map (U.u_legal.map h)
 have M:=legal_bin Scale.legal_sub Q (legalK (1/3:G.R))
 have X:=legalK (X:=J) (G.ofReal x)
 have A:=legal_bin Scale.legal_mul (legalK (G.ofReal a)) L
 have B:=legal_bin Scale.legal_mul (legalK (G.ofReal b)) M
 have Y:=legal_bin Scale.legal_add X A
 refine AlmostLE.trans ?_ (expect_le U.P (f:=F) (legal_bin Scale.legal_add Y B) hf ?_)
 · unfold rexpect F
   rw [reval_add _ Y B,reval_add _ X A,reval_mul _ _ L,reval_mul _ _ M,
    reval_const,HDist.mass_eq,Scale.res_one,one_mul]
   have tiny (r:G.R) (hr:Much 2 r 1):HasSt r 0:=by
    unfold HasSt OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq
    rw [EmbedStd.zero,sub_zero]
    exact hr
   have t:=HasSt.ofReal G
   apply ((t x).le (((t x).add ((t a).mul (tiny _ U.mean))).add
    ((t b).mul (tiny _ U.variance)))).mp
   simp
 · intro j
   obtain ⟨i,u,hi,hu,si,su⟩:=U.sample j
   refine AlmostLE.trans ?_ (h j i u hi hu si su)
   unfold F
   rw [si]
   have t:=HasSt.ofReal G
   apply ((((t x).add ((t a).mul ((t i).mul su))).add
    ((t b).mul ((su.pow 2).sub (HasSt.one.div (HasSt.ofNat 3) (by norm_num))))).le
     (t (price i u))).mp
   rw [hp i u hi,mul_comm a,mul_comm b]
end Dither
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Selected stock predicates from OAI.NumberTheory.RankCircuits.Torque.Ink.Stock
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
def Ready (s:Slot):=
 s.Good (QS 200000)∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (s.ell) (1)∧ Grow (2) ((s.self/ s.mu)^10) (packetLog)
def flood (z:Archive) (s:Slot):=
 z.main.G.res (s.mu* hsqrt packetLog)
variable [PlaceAPI]
def Test (z:Archive) (s:Slot) (short:Bool)
  (f:(HX.Hom (z.main.X s) (z.main.X s))):=
 f= Hom.id _∨ ∃ (p:HPrime) (i:(NSA.fixed ℕ)),pin.Mod (z.main.fare p i)∧
  (short= true→ z.main.fare p i≤ s.mu)∧
  f= z.main.ver s (z.main.powMat p i)
def Travels (z:Archive) (s:Slot) (short:Bool) (X Y:(z.main.X s).Flag):=
 ∀ f,Test z s short f→ pin.Tiny (X.leak f Y)
structure Still (z:Archive) (s:Slot) (X:(z.main.X s).Flag):Prop where
 fits:X.Fits pin
 travels:Travels z s false X X
set_option synthInstance.maxSize 2048 in
structure Back (z:Archive) (s:Slot) (X lo hi:(z.main.X s).Flag):Prop extends Still z s X where
 lower:Travels z s true lo hi
 upper:Travels z s true hi X
 close:gS.Tiny (lo.d₁ X)
 calm:(z.fixture.bank s).Calm (flood z s) hi
variable {X Y:(z.main.X s).Flag} {b:Bool}
omit [PlaceAPI] in
lemma Test.full {f} (h:Test z s b f):Test z s false f:=by
 rcases h with h | ⟨p,i,m,_,e⟩
 · exact .inl h
 · exact .inr ⟨p,i,m,by simp,e⟩
omit [PlaceAPI] in
lemma Travels.short (t:Travels z s false X Y):Travels z s b X Y:=
 fun _ h=>t _ h.full
end Ink
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open Filter MeasureTheory Topology
variable {μ ν:Measure ℝ}
private def cut (d x:ℝ):ℝ:=
 (hinge x- hinge (x-d)- hinge (x-d)+ hinge (x-2*d))/ (2*d^2)
private lemma cut_bound {d:ℝ} (p:0< d) (x:ℝ): |cut d x| ≤ 1:=by
 unfold cut
 have s:0< 2*d^2:=by positivity
 rw [abs_div,abs_of_pos s,div_le_one s,abs_le]
 have m:=hinge_taylor (x-d) d
 have n:=hinge_taylor (x-d) (-d)
 rw [sub_add_cancel,abs_le] at m
 rw [show x-d+ -d= x-2*d by ring,abs_le] at n
 exact ⟨by linear_combination m.1+n.1,by linear_combination m.2+n.2⟩
private def d (n:ℕ):ℝ:=1/ (n+1)
private lemma dpos (n:ℕ):0< d n:=by unfold d; positivity
private lemma cut_lim (x a:ℝ):
   Tendsto (fun n=> cut (d n) (x+ -a)) atTop
    (𝓝 ((Set.Ioi a).indicator (fun _=> 1) x)):=by
 refine tendsto_const_nhds.congr' ?_
 rcases lt_or_ge a x with h|h
 · have t:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
   filter_upwards [t.eventually (gt_mem_nhds (half_pos (sub_pos.mpr h)))] with n hn
   have p:=dpos n
   change d n< (x-a)/2 at hn
   have g:0≤ x+ -a:=by linarith
   have j:0≤ x+ -a- d n:=by linarith
   have k:0≤ x+ -a- 2*d n:=by linarith
   unfold cut hinge
   rw [Set.indicator_of_mem (show x∈ Set.Ioi a from h),
    max_eq_left g,max_eq_left j,max_eq_left k]
   field_simp
   ring
 · refine .of_forall (fun n=> ?_)
   have p:=dpos n
   have g:x+ -a≤ 0:=by linarith
   have j:x+ -a- d n≤ 0:=by linarith
   have k:x+ -a- 2*d n≤ 0:=by linarith
   unfold cut hinge
   dsimp only
   rw [Set.indicator_of_notMem (show x∉ Set.Ioi a from not_lt.mpr h),
    max_eq_right g,max_eq_right j,max_eq_right k]
   simp
def TailTest (μ:Measure ℝ) (q:ℝ→ ℝ):Prop:=
 ∀ c:ℝ,HasMean μ (fun x=> hinge (x+c)) (q c)
private def diff (q:ℝ→ ℝ) (c s:ℝ):=
 (2*s^2)⁻¹* (q c- q (c-s)- q (c-s)+ q (c-2*s))
variable {q:ℝ→ ℝ}
private lemma test_lim [IsProbabilityMeasure μ] (h:TailTest μ q) (a:ℝ):
  Tendsto (fun n=> diff q (-a) (d n)) atTop (𝓝 (μ.real (Set.Ioi a))):=by
 have m (c s:ℝ):HasMean μ (fun x=> cut s (x+c)) (diff q c s):=by
  have e:=(h (c-s))
  simpa only [cut,diff,add_sub_assoc,div_eq_inv_mul] using
   ((((h c).sub e).sub e).add (h (c-2*s))).scale ((2*s^2)⁻¹)
 have t:=tendsto_integral_of_dominated_convergence (fun _=> 1)
  (fun n=> (m (-a) (d n)).1.aestronglyMeasurable)
  (integrable_const _)
  (fun n=> .of_forall (fun x=> by rw [Real.norm_eq_abs]; exact cut_bound (dpos n) _))
  (.of_forall (fun x=> cut_lim x a))
 rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one] at t
 exact t.congr (fun n=> (m (-a) (d n)).val)
theorem TailTest.unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (h:TailTest μ q) (k:TailTest ν q):μ= ν:=by
 refine Measure.ext_of_Iic _ _ (fun a=> ?_)
 have r:=tendsto_nhds_unique (test_lim h a) (test_lim k a)
 have e:μ (Set.Ioi a)= ν (Set.Ioi a):=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp r
 rw [← Set.compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi,
  prob_compl_eq_one_sub measurableSet_Ioi,e]
section
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
 {m:Measure X} {φ:X→ Y} {g:Y→ ℝ} {a:ℝ}
lemma hasMean_map (p:Measurable φ) (k:Measurable g):
  HasMean (m.map φ) g a↔ HasMean m (fun x=> g (φ x)) a:=by
 have eqn:=integral_map (μ:=m) p.aemeasurable k.aestronglyMeasurable
 have i:=integrable_map_measure (μ:=m) k.aestronglyMeasurable p.aemeasurable
 exact ⟨fun h=> ⟨i.mp h.1,eqn.symm.trans h.2⟩,fun h=> ⟨i.mpr h.1,eqn.trans h.2⟩⟩
end
def tailCurve {P:Type*} [Lattice P] [Zero P] [Kit P] (x y:P) (c:ℝ):ℝ:=
 D (shift x c⊔ y) y
namespace Plane
variable {P:Type*} [Lattice P] [Zero P] [Kit P] (A:Plane P)
 {f g:Label}
lemma tail_difference (h:PL f) (k:PL g):
  TailTest (A.law.map (fun z=> f z- g z))
   (tailCurve (A.render f) (A.render g)):=by
 intro c
 rw [hasMean_map (h.sub k).cont.measurable (by unfold hinge; fun_prop)]
 have m:=A.mean_hinge (h.add (PL.const c)) k
 rw [A.render_shift h] at m
 simpa only [sub_add_eq_add_sub,tailCurve] using m
lemma tail_label (h:PL f):
  TailTest (A.law.map f) (tailCurve (A.render f) 0):=by
 simpa using A.tail_difference h (PL.const 0)
theorem marginal [IsProbabilityMeasure μ] (h:PL f)
  (k:TailTest μ (tailCurve (A.render f) 0)):
  A.law.map f= μ:=by
 have:IsProbabilityMeasure (A.law.map f):=
  (Measure.isProbabilityMeasure_map_iff h.cont.measurable.aemeasurable).2 inferInstance
 exact (A.tail_label h).unique k
end Plane
end OAI.NumberTheory.RankCircuits.Velo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
variable {P:Type*} [Lattice P] [Zero P] [Kit P] {Q:Type*} [Lattice Q] [Zero Q] [Kit Q]
lemma eq_of_trace {x y:P} (h:x≤ y) (k:tr x= tr y):x= y:=
 by_contra fun n=> (tr_strict (lt_of_le_of_ne h n)).ne k
lemma tr_sort (x y:P):tr (x⊓ y)+ tr (x⊔ y)= tr x+ tr y:=by
 let d:=tr x+ tr y- (tr (x⊓ y)+ tr (x⊔ y))
 let k:=D 0 x+ D 0 y- (D 0 (x⊓ y)+ D 0 (x⊔ y))
 have b (t:ℝ):t*d≤ k:=by
  have m:=sorting (shift 0 (t/2)) (shift 0 (t/2)) x y
  rw [inf_idem,sup_idem,D_shift,D_shift,D_shift,D_shift] at m
  unfold d k
  linear_combination m
 symm
 apply sub_eq_zero.mp
 change d= 0
 by_contra n
 have m:=b ((k+1)/d)
 rw [div_mul_cancel₀ _ n] at m
 linarith
structure Chart (R:Label→ P):Prop where
 zero:R (fun _=> 0)= 0
 shifted {f}:PL f→ ∀ c:ℝ,R (fun z=> f z+ c)= shift (R f) c
 sup {f g}:PL f→ PL g→ R (fun z=> max (f z) (g z))= R f⊔ R g
 inf {f g}:PL f→ PL g→ R (fun z=> min (f z) (g z))= R f⊓ R g
lemma Plane.chart (A:Plane P):Chart A.render:=
 ⟨A.render_zero,A.render_shift,A.render_sup,A.render_inf⟩
namespace Chart
variable {R:Label→ P} {S:Label→ Q} {f g:Label}
lemma of_sort (zero:R (fun _=> 0)= 0)
  (unit: ∀ {f},PL f→ ∀ c,R (fun z=> f z+ c)= shift (R f) c)
  (lin:LL (fun f=> tr (R f)))
  (mono: ∀ {f g},PL f→ PL g→ f≤ g→ R f≤ R g)
  (half: ∀ {f g},PL f→ PL g→
    R (fun z=> max (f z) (g z))= R f⊔ R g∨
    R (fun z=> min (f z) (g z))= R f⊓ R g):
  Chart R where
 zero:=zero
 shifted:=unit
 sup p q:=by
  rcases half p q with e|e
  · exact e
  · symm
    apply eq_of_trace (sup_le (mono p (p.sup q) (fun _=> le_max_left ..))
     (mono q (p.sup q) (fun _=> le_max_right ..)))
    have m:=(lin.sort p q).trans (tr_sort ..).symm
    rw [e] at m
    exact (add_left_cancel m).symm
 inf p q:=by
  rcases half p q with e|e
  · apply eq_of_trace (le_inf (mono (p.inf q) p (fun _=> min_le_left ..))
     (mono (p.inf q) q (fun _=> min_le_right ..)))
    have m:=(lin.sort p q).trans (tr_sort ..).symm
    rw [e] at m
    exact add_right_cancel m
  · exact e
end Chart
lemma hinge_compare (x y:P) (u v:Q)
  (e: ∀ c,tr (shift x c⊔ y)- tr y= tr (shift u c⊔ v)- tr v):
  D (x⊔ y) y= D (u⊔ v) v:=by
 let f c:=D (shift x c⊔ y) y- D (shift u c⊔ v) v
 have k (s t:ℝ):f t- f s= 0:=by
  refine quadratic_zero (fun a b=> f b- f a) (by intros; ring) (C:=2) (fun a b=> ?_) s t
  have A:=D_taylor (shift x a) y (b-a)
  have B:=D_taylor (shift u a) v (b-a)
  rw [e] at A
  rw [shift_add,add_sub_cancel] at A B
  rcases abs_le.mp A with ⟨A1,A2⟩
  rcases abs_le.mp B with ⟨B1,B2⟩
  unfold f
  exact abs_le.mpr ⟨by linear_combination A1+B2,by linear_combination A2+B1⟩
 have z:f 0= 0:=by
  have t:=(Plane.tail_limit x y).sub (Plane.tail_limit u v)
  rw [sub_self] at t
  exact tendsto_nhds_unique
   (tendsto_const_nhds.congr fun n:ℕ=> (sub_eq_zero.mp (k 0 (-n))).symm) t
 simpa [f,sub_eq_zero] using z
structure Twin (R:Label→ P) (S:Label→ Q):Prop where
 left:Chart R
 right:Chart S
 mass {f}:PL f→ tr (R f)= tr (S f)
variable {R:Label→ P} {S:Label→ Q} {f g:Label}
lemma Twin.iso (h:Twin R S) (p:PL f) (q:PL g):
  D (R f) (R g)= D (S f) (S g):=by
 have k {f g} (a:PL f) (b:PL g):
   D (R f⊔ R g) (R g)= D (S f⊔ S g) (S g):=by
  refine hinge_compare _ _ _ _ (fun c=> ?_)
  rw [← h.left.shifted a, ← h.right.shifted a,
   ← h.left.sup (a.add (PL.const _)) b, ← h.right.sup (a.add (PL.const _)) b,
   h.mass ((a.add (PL.const _)).sup b),h.mass b]
 rw [← D_top (R f), ← D_top (S f),k p q,
  D_sym (R f),sup_comm (R f),k q p,sup_comm (S g),D_sym _ (S f)]
def aim (R:Label→ P) (v:Phase):P:=R (fun z=> v.1*z.1+ v.2*z.2)
lemma Chart.aim_zero (h:Chart R):aim R 0= 0:=by simp [aim,h.zero]
lemma Chart.unique {S:Label→ P} (h:Chart R) (k:Chart S) (e: ∀ v,aim R v= aim S v)
  (p:PL f):R f= S f:=by
 induction p with
 | aff a b c=>
  rw [h.shifted (PL.dir ..),k.shifted (PL.dir ..)]
  exact congrArg (shift · c) (e (a,b))
 | sup p q i j=> rw [h.sup p q,k.sup p q,i,j]
 | inf p q i j=> rw [h.inf p q,k.inf p q,i,j]
@[simp] lemma Plane.aim_eq (A:Plane P) (v:Phase):aim A.render v= A.base v:=
 A.render_dir ..
lemma Chart.render (h:Chart R) {A:Plane P} (e: ∀ v,aim R v= A.base v) (p:PL f):
  R f= A.render f:=
 h.unique A.chart (fun v=> by rw [e,A.aim_eq]) p
variable {A:Plane Q}
def Twin.plane (h:Twin R A.render):Plane P where
 base:=aim R
 flat:=by
  have d (x y:Phase):D (aim R x) (aim R y)= D (A.base x) (A.base y):=by
   rw [← A.aim_eq,← A.aim_eq]
   exact h.iso (PL.dir ..) (PL.dir ..)
  refine ⟨⟨h.left.aim_zero,fun x y c=> by rw [d,d,A.flat.move]⟩,?_⟩
  intro x t
  rw [← h.left.aim_zero,d,d,A.flat.base,A.flat.speed]
lemma Twin.render (h:Twin R A.render) (p:PL f):h.plane.render f= R f:=
 (h.left.render (fun _=> rfl) p).symm
lemma Chart.same (h:Chart R) {S:Label→ P}
  (mono: ∀ {f g},PL f→ PL g→ f≤ g→ S f≤ S g)
  (m: ∀ {f},PL f→ tr (S f)= tr (R f))
  (e: ∀ a b c,S (fun z=> a*z.1+b*z.2+c)= R (fun z=> a*z.1+b*z.2+c))
  (p:PL f):S f= R f:=by
 induction p with
 | aff a b c=> exact e a b c
 | sup p q i j=>
  symm
  refine eq_of_trace ?_ (m (p.sup q)).symm
  rw [h.sup p q, ← i, ← j]
  exact sup_le (mono p (p.sup q) (fun _=> le_max_left ..))
   (mono q (p.sup q) (fun _=> le_max_right ..))
 | inf p q i j=>
  refine eq_of_trace ?_ (m (p.inf q))
  rw [h.inf p q, ← i, ← j]
  exact le_inf (mono (p.inf q) p (fun _=> min_le_left ..))
   (mono (p.inf q) q (fun _=> min_le_right ..))
end OAI.NumberTheory.RankCircuits.Velo
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmc
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC}
structure Car (X:C.Obj) where
 focus:Focus X.unitView
 plane:Plane focus.Tang
namespace Car
variable {X:C.Obj} (c:Car X)
abbrev law:Measure Phase:=c.plane.law
structure Seen (f:Label) (A:X.Flag):Prop where
 pl:PL f
 seen:(c.plane.render f).Seen A.unitPt
include c in
lemma volume:X.volumeUnit=X.dim:=by
 have h:=c.focus.mass
 rw [X.mass_unitView] at h
 exact ((div_eq_one_iff_eq X.volumeUnit_pos.ne').mp h).symm
lemma flag_of_tang {F:Focus X.unitView} (x:F.Tang): ∃ A:X.Flag,x.Seen A.unitPt:=by
 obtain ⟨P,h⟩:=x.exists_seen
 obtain ⟨A,_,rfl⟩:=X.unitView.exists_project P
 exact ⟨A,h⟩
variable {A B:X.Flag} {f g:Label}
lemma exists_seen (h:PL f): ∃ A,c.Seen f A:=by
 obtain ⟨A,k⟩:=flag_of_tang (c.plane.render f)
 exact ⟨A,h,k⟩
namespace Seen
variable {c} (h:c.Seen f A) (k:c.Seen g B)
include h k
lemma sup:c.Seen (fun z=>max (f z) (g z)) (A⊔ B):=by
 refine ⟨h.pl.sup k.pl,?_⟩
 rw [A.unitPt_sup,c.plane.render_sup h.pl k.pl]
 exact h.seen.sup k.seen
lemma inf:c.Seen (fun z=>min (f z) (g z)) (A⊓ B):=by
 refine ⟨h.pl.inf k.pl,?_⟩
 rw [A.unitPt_inf,c.plane.render_inf h.pl k.pl]
 exact h.seen.inf k.seen
lemma seg {t:ℝ} (t':UnitSeg t):
  c.Seen (fun z=>(1-t)*f z+t*g z) (A.seg B (std t)):=by
 refine ⟨(h.pl.scale _).add (k.pl.scale _),?_⟩
 rw [A.unitPt_seg B (G.mod_std t),G.res_std,c.plane.render_seg h.pl k.pl t']
 exact h.seen.seg k.seen t
lemma ui:A.unitPt.UI B.unitPt:=h.seen.ui₂ k.seen
lemma bdd:(Grow 2 (A.nd B) 1):=h.seen.bdd k.seen
lemma nd_sq:HasSt (A.nd B^2) (∫ z,(f z-g z)^2 ∂c.law):=by
 convert h.seen.D k.seen using 1
 exact (c.plane.distance h.pl k.pl).val
lemma ntr:HasSt (A.ntr-B.ntr) (∫ z,f z-g z ∂c.law):=by
 convert h.seen.tr.sub k.seen.tr using 1
 · exact (sub_sub_sub_cancel_right _ _ _).symm
 · exact ((c.plane.mean h.pl).sub (c.plane.mean k.pl)).val
omit k
lemma shift (t:ℝ):c.Seen (fun z=>f z+t) (A.shift (std t) (G.mod_std t)):=by
 refine ⟨h.pl.add (PL.const _),?_⟩
 rw [A.unitPt_shift,G.res_std,c.plane.render_shift h.pl]
 exact h.seen.shift t
lemma of_tiny (e:(pmc 2 (B.nd A) 1)):c.Seen f B:=⟨h.pl,h.seen.of_tiny e⟩
lemma tiny (b:c.Seen f B):(pmc 2 (A.nd B) 1):=h.seen.tiny b.seen
lemma of_ae (hg:PL g) (e:f=ᵐ[c.law] g):c.Seen g A:=by
 refine ⟨hg,?_⟩
 have s:c.plane.render f=c.plane.render g:=by
  rw [← Kit.D_zero,← (c.plane.distance h.pl hg).val]
  apply integral_eq_zero_of_ae
  filter_upwards [e] with z hz
  simp [hz]
 exact s ▸ h.seen
include k
lemma le (le:f≤g):(pmc 2 (A.nowe B 0) 1):=
 (h.seen.le_owe k.seen).mp (c.plane.mono h.pl k.pl le)
lemma ntail (t:ℝ):
  HasSt (A.ntail B (G.ofReal t)^2)
   (∫ z,(max (f z+t-g z) 0)^2 ∂c.law):=by
 have j:=((h.shift t).sup k).nd_sq k
 simp only [← max_sub_sub_right,sub_self] at j
 rw [HX.Obj.Flag.nd,HX.Obj.Flag.unitPt_sup,HX.Obj.Flag.unitPt_shift,G.res_std] at j
 exact j
end Seen
end Car
def lin (v:Phase):Label:=fun z=>v.1*z.1+v.2*z.2
lemma pl_lin (v:Phase):PL (lin v):=(PL.first.scale _).add (PL.second.scale _)
lemma render_lin {P:Type*} [Lattice P] [Zero P] [Kit P] (S:Plane P) (v:Phase):
  S.render (lin v)=S.base v:=by
 simpa only [add_zero,shift_zero] using! S.render_aff v.1 v.2 0
namespace Car
variable {X:C.Obj} (c:Car X)
lemma seen_lin (v:Phase) (A:X.Flag):
  c.Seen (lin v) A↔(c.plane.base v).Seen A.unitPt:=by
 rw [← render_lin]
 exact ⟨Seen.seen,fun h=>⟨pl_lin _,h⟩⟩
lemma seen_zero (A:X.Flag):
  c.Seen 0 A↔(0:c.focus.Tang).Seen A.unitPt:=by
 rw [← c.plane.render_zero]
 exact ⟨Seen.seen,fun h=>⟨PL.const _,h⟩⟩
end Car
end OAI.NumberTheory.RankCircuits.Por
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Square.Slot
open NSA Growth Assembly NSA.ShelfModel NSA.Lift NSA.Pin35
variable (s:Slot)
set_option synthInstance.maxSize 2048 in
lemma cover:fence (hlog s.a) s.ell= s.I:=by
 apply HB.ext
 · rw [fence.a s.ell_pos]
   obtain ⟨j,r,h⟩:=exists_rep_hy s.I
   exact ((rep_map Real.exp (rep_map Real.log (rep_map Band.a h))).eq_iff
    (rep_map Band.a h)).mpr (.of_forall fun i=> Real.exp_log (r i).pos)
 · rw [fence.b s.ell_pos]
   obtain ⟨j,r,h⟩:=exists_rep_hy s.I
   apply ((rep_map Real.exp (pa (rep_map Real.log (rep_map Band.a h))
    (rep_map Band.ell h))).eq_iff (rep_map Band.b h)).mpr
   apply Filter.Eventually.of_forall
   intro i
   change Real.exp (Real.log (r i).a+ (r i).ell)= (r i).b
   rw [Band.ell_eq,add_sub_cancel,Real.exp_log (r i).pos']
open scoped Classical in
set_option synthInstance.maxSize 2048 in
def scopeBand (J:HB):Slot:=
 if h:J.b≤ 2*J.a then mk J s.t s.t_pos h else s
set_option synthInstance.maxSize 2048 in
lemma scope_t (J):(s.scopeBand J).t= s.t:=by
 unfold scopeBand
 split
 · simp
 · rfl
set_option synthInstance.maxSize 2048 in
lemma scope_I {J} (h:J⊆ s.I):(s.scopeBand J).I= J:=by
 have w:J.b≤ 2*J.a:=(HB.subset.mp h).2.trans (s.b_le.trans
  (mul_le_mul_of_nonneg_left (HB.subset.mp h).1 (by norm_num)))
 rw [scopeBand,dite_eq_left w,I_mk]
set_option synthInstance.maxSize 2048 in
lemma scope_le {J} (h:J⊆ s.I):s.scopeBand J≤ s:=by
 rw [le_def,s.scope_I h,s.scope_t]
 exact ⟨h,le_rfl⟩
variable {n:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
def threadWidth (n:(fixed ℕ)):=s.ell/ (n:(fixed ℝ))
set_option synthInstance.maxSize 2048 in
def rim (i:HFin n):=hlog s.a+ (hval i:(fixed ℝ))*s.threadWidth n
set_option synthInstance.maxSize 2048 in
def sector (i:HFin n):=s.scopeBand (fence (s.rim i) (s.threadWidth n))
set_option synthInstance.maxSize 2048 in
def spool (n:(fixed ℕ)) (k:(fixed ℝ)):=
 s.scopeBand (fence (hlog s.a) (k*s.threadWidth n))
set_option synthInstance.maxSize 2048 in
lemma val_bounds (i:HFin n):0≤ (hval i:(fixed ℝ))∧ (hval i:(fixed ℝ))+1≤ n:=by
 refine (ask (ad (ad start n) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩
 exact ⟨Nat.cast_nonneg _,by exact_mod_cast i.isLt⟩
set_option synthInstance.maxSize 2048 in
lemma thread_pos (p:0< (n:(fixed ℝ))):0< s.threadWidth n:=
 div_pos s.ell_pos p
set_option synthInstance.maxSize 2048 in
lemma sector_pos (i:HFin n):0< s.threadWidth n:=
 s.thread_pos (by nlinarith [val_bounds i])
set_option synthInstance.maxSize 2048 in
lemma sector_sub (i:HFin n):
  fence (s.rim i) (s.threadWidth n)⊆ s.I:=by
 rw [← s.cover]
 apply fence.subset (s.sector_pos i) (by unfold rim; nlinarith [s.sector_pos i,val_bounds i])
 have:((hval i:(fixed ℝ))+1)*s.threadWidth n≤ s.ell:=by
  apply (mul_le_mul_of_nonneg_right (val_bounds i).2 (s.sector_pos i).le).trans
  exact le_of_eq (mul_div_cancel₀ _ (by nlinarith [val_bounds i]))
 rwa [rim,add_assoc,← add_one_mul,add_le_add_iff_left]
set_option synthInstance.maxSize 2048 in
lemma sector_I (i:HFin n):
 (s.sector i).I= fence (s.rim i) (s.threadWidth n):=s.scope_I (s.sector_sub i)
set_option synthInstance.maxSize 2048 in
lemma sector_t (i:HFin n):(s.sector i).t= s.t:=s.scope_t _
set_option synthInstance.maxSize 2048 in
lemma sector_ell (i:HFin n):(s.sector i).ell= s.ell/ (n:(fixed ℝ)):=by
 rw [ell,s.sector_I,fence.ell (s.sector_pos i)]
 rfl
set_option synthInstance.maxSize 2048 in
lemma sector_le (i:HFin n):s.sector i≤ s:=s.scope_le (s.sector_sub i)
set_option synthInstance.maxSize 2048 in
lemma sector_mu (i:HFin n):(s.sector i).mu= s.mu/ (n:(fixed ℝ)):=by
 rw [mu,sector_t,sector_ell,mu,mul_div_assoc]
set_option synthInstance.maxSize 2048 in
lemma sector_posn (i:HFin n):
  s.a≤ (s.sector i).a∧ (s.sector i).b≤ s.b:=
 HB.subset.mp ((Slot.le_def ..).mp (s.sector_le i)).1
variable {g:Scale}
private lemma submod52 {y:Slot} (h:s.a≤ y.a∧ y.b≤ s.b) (v:s.Good g):
  g.Mod y.a∧ g.Mod y.a⁻¹:=by
 refine ⟨?_,B35.down v.1.2.1 (inv_nonneg.mpr y.a_pos.le) (by simpa only [one_div] using one_div_le_one_div_of_le s.a_pos h.1)⟩
 have m:=v.1.1.add v.1.1
 rw [← two_mul] at m
 exact B35.down m y.a_pos.le (y.lt.le.trans (h.2.trans s.b_le))
set_option synthInstance.maxSize 2048 in
lemma sector_good (hs:s.Good g) (h:g.Mod n) (i:HFin n):
  (s.sector i).Good g:=by
 rw [Good,Mod,sector_ell,sector_t]
 have m:=s.submod52 (s.sector_posn i) hs
 exact ⟨⟨m.1,m.2,hs.1.2.2⟩,hs.2.1,by rw [inv_div,div_eq_mul_inv]; exact h.mul hs.2.2⟩
set_option synthInstance.maxSize 2048 in
lemma spool_t (k:(fixed ℝ)):(s.spool n k).t= s.t:=s.scope_t _
variable {k:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
lemma spool_sub (a:1≤ k) (b:k≤ (n:(fixed ℝ))):
  fence (hlog s.a) (k*s.threadWidth n)⊆ s.I:=by
 rw [← s.cover]
 have p:=s.thread_pos (n:=n) (zero_lt_one.trans_le (a.trans b))
 apply fence.subset (mul_pos (zero_lt_one.trans_le a) p) le_rfl
 rw [add_le_add_iff_left]
 apply (mul_le_mul_of_nonneg_right b p.le).trans
 exact le_of_eq (mul_div_cancel₀ _ (zero_lt_one.trans_le (a.trans b)).ne')
set_option synthInstance.maxSize 2048 in
lemma spool_I (a:1≤ k) (b:k≤ (n:(fixed ℝ))):
  (s.spool n k).I= fence (hlog s.a) (k*s.threadWidth n):=
 s.scope_I (s.spool_sub a b)
set_option synthInstance.maxSize 2048 in
lemma spool_le (a:1≤ k) (b:k≤ (n:(fixed ℝ))):s.spool n k≤ s:=
 s.scope_le (s.spool_sub a b)
set_option synthInstance.maxSize 2048 in
lemma spool_ell (a:1≤ k) (b:k≤ (n:(fixed ℝ))):(s.spool n k).ell= k*s.threadWidth n:=by
 rw [ell,s.spool_I a b]
 exact fence.ell (mul_pos (zero_lt_one.trans_le a) (s.thread_pos (n:=n) (zero_lt_one.trans_le (a.trans b))))
set_option synthInstance.maxSize 2048 in
lemma spool_good (hs:s.Good g) (h:g.Mod n) (a:1≤ k) (b:k≤ (n:(fixed ℝ))):
  (s.spool n k).Good g:=by
 rw [Good,Mod,s.spool_ell a b,spool_t,threadWidth]
 have m:=s.submod52 (y:=s.spool n k) (HB.subset.mp ((le_def ..).mp (s.spool_le a b)).1) hs
 refine ⟨⟨m.1,m.2,hs.1.2.2⟩,hs.2.1,?_⟩
 rw [mul_inv,inv_div,div_eq_mul_inv]
 exact (B35.down g.mod_one (inv_nonneg.mpr (zero_le_one.trans a)) (inv_le_one_of_one_le₀ a)).mul
  (h.mul hs.2.2)
set_option synthInstance.maxSize 2048 in
lemma spool_mu (a:1≤ k) (b:k≤ (n:(fixed ℝ))):
  (s.spool n k).mu= s.mu/ (n:(fixed ℝ))*k:=by
 rw [mu,mu,s.spool_ell a b,spool_t,threadWidth]; ring
set_option synthInstance.maxSize 2048 in
lemma spool_full (h:1≤ (n:(fixed ℝ))):s.spool n n= s:=by
 apply ext _ (s.spool_t _)
 rw [s.spool_I h le_rfl,threadWidth,mul_div_cancel₀ _ (zero_lt_one.trans_le h).ne',s.cover]
set_option synthInstance.maxSize 2048 in
lemma spool_start (i:HFin n) (h:(hval i:(fixed ℝ))= 0):
  s.spool n 1= s.sector i:=by
 simp only [spool,sector,rim,h,zero_mul,add_zero,one_mul]
set_option synthInstance.maxSize 2048 in
lemma spool_halves (i:HFin n) (h:1≤ (hval i:(fixed ℝ))):
  (s.spool n ((hval i:(fixed ℝ))+1)).Halves (hexp (s.rim i)) (s.spool n (hval i)) (s.sector i):=by
 have v:=val_bounds i
 have si:=s.spool_I h ((le_add_of_nonneg_right zero_le_one).trans v.2)
 have sj:=s.spool_I (h.trans (le_add_of_nonneg_right zero_le_one)) v.2
 have p:=s.sector_pos i
 have pi' :=mul_pos (zero_lt_one.trans_le h) p
 have pj:=mul_pos (add_pos_of_nonneg_of_pos v.1 zero_lt_one) p
 constructor<;>
  simp only [a,b,si,sj,s.sector_I,fence.a pi',fence.a pj,fence.a p,
   fence.b pi',fence.b pj,fence.b p,rim,spool_t,sector_t]
 rw [add_one_mul,add_assoc]
end OAI.NumberTheory.RankCircuits.Square.Slot
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Por Arena Window
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
set_option synthInstance.maxSize 2048 in
lemma nd_translate (X:V.Flag) {a b:(fixed ℝ)} (ma:G.Mod a) (mb:G.Mod b):
  (X.shift a ma).nd (X.shift b mb)≤ |G.res a- G.res b| :=by
 rw [Flag.nd,Flag.unitPt_shift,Flag.unitPt_shift,
  show G.res a= (G.res a- G.res b)+ G.res b by ring,
  ← Pt.shift_shift,Pt.d_shift_shift,add_sub_cancel_right]
 apply (sq_le_sq₀ (Pt.d_nonneg ..) (abs_nonneg _)).mp
 rw [Pt.d_shift_sq,Pt.d_self,sub_self,sq_abs]
 simpa using mul_le_of_le_one_right (sq_nonneg (G.res a- G.res b)) V.mass_unitView_le
variable {c:Car V}
set_option synthInstance.maxSize 2048 in
lemma seenConst (y:c.Seen 0 Y)
  {a:(fixed ℝ)} {b:ℝ} (h:HasSt a b) (m:G.Mod a):
  c.Seen (fun _=> b) (Y.shift a m):=by
 have p:=y.shift b
 simp only [Pi.zero_apply,zero_add] at p
 apply p.of_tiny
 let l:G.Mod (std b):=G.mod_std b
 have e:AlmostEq 2 a (G.res a).val:=fun q=>Scale.res_approx m q.weaken
 have v:HasSt (G.res a) b:=HasSt.val.mp (h.of_approx (AlmostEq.symm e))
 have q:AlmostEq 2 (G.res a) (G.res (std b)):=by rw [G.res_std]; exact v
 apply Grow.trans_much _ q
 apply Grow.of_abs_le
 rw [abs_of_nonneg ((Y.shift a m).nd_nonneg (Y.shift _ l))]
 exact nd_translate Y m l
set_option synthInstance.maxSize 2048 in
lemma signed_clip (s b v:ℝ):
   clip (|s| * b) (s*v)= s* clip b v:=by
 rcases le_total 0 s with p|p
 · rw [abs_of_nonneg p,clip_scale p]
 rw [abs_of_nonpos p,show s*v= -(-s*v) by ring,clip_neg,
    clip_scale (neg_nonneg.mpr p),neg_mul,neg_neg]
set_option synthInstance.maxSize 2048 in
lemma seenClip (y:c.Seen 0 Y)
  {s k b:ℝ} {a:(fixed ℝ)}
  (x:c.Seen (fun z=> (s*k)*z.1) X)
  (p:0≤ b) (h:HasSt a (|s| * b))
  (m:G.Mod a:=by exact (HasSt.bdd (by assumption)).weaken):
  c.Seen (fun z=> s* clip b (k*z.1)) ((X⊔ Y.shift (-a) m.neg)⊓ Y.shift a m):=by
 convert (x.sup (seenConst y h.neg m.neg)).inf (seenConst y h m) using 1
 funext z
 rw [← signed_clip,clip_eq_min_max (mul_nonneg (abs_nonneg _) p),
  ← mul_assoc,min_comm,max_comm]
end OAI.NumberTheory.RankCircuits.Collision
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Chip
open Set
open scoped RealInnerProductSpace
variable {X Y:Type}
structure Split (X:Type) where
 B:Book X
 lo:Pair X
 strict:lo.score<B.row.score
theorem Split.ext {X:Type} {x y:Split X}
  (h0:x.B=y.B) (h1:x.lo=y.lo):x=y:=by
 cases x
 cases y
 simp_all
def Split.map (f:X→Y) (s:Split X):Split Y:=
 ⟨s.B.map f,s.lo.map f,s.strict⟩
variable {S:Scene} {K R α β L:Type} [Field K] [Field L]
abbrev Signal (R L α:Type) [Field L]:=MvPolynomial R (α→L)
def ofFun (f:α→L):Signal R L α:=
 MvPolynomial.C f
def variableAt (r:R):Signal R L α:=
 MvPolynomial.X r
def vars (z:Signal R L α):Set R:=
 z.vars
inductive Extra (S:Scene) (R L α:Type) [Field L] where
| tap (z:Signal R L α) (p:ℕ→Pair S.Site)
| split (r:R) (z:Signal R L α) (s:ℕ→Split S.Site)
def Extra.vars:Extra S R L α→Set R
| .tap z _=> Chip.vars z
| .split r z _=> insert r (Chip.vars z)
def signalPull (f:β→α):Signal R L α →+* Signal R L β:=
 MvPolynomial.map (RingHom.pi (fun b=> Pi.evalRingHom _ (f b)))
def Extra.pull (f:β→α):Extra S R L α→Extra S R L β
| .tap z p=> .tap (signalPull f z) p
| .split r z s=> .split r (signalPull f z) s
abbrev Extras (S:Scene) (R L α:Type) [Field L]:=Multiset (Extra S R L α)
def used (t:Extras S R L α):Set R:= ⋃ e∈t,e.vars
def Extra.Has (n:ℕ) (z:Signal R L α) (p:Pair S.Site):
 Extra S R L α→Prop
| .tap w q=> z=w∧p.Fits (q n)
| .split r w s=>
 (z=variableAt r∧ ∃ q∈(s n).B.pairs,p.Fits q)∨
 (z=w- variableAt r∧p.Fits (s n).lo)
def Has (t:Extras S R L α) (n:ℕ) (z:Signal R L α) (p:Pair S.Site):Prop:=
 ∃ e∈t,e.Has n z p
def HasBook (t:Extras S R L α) (n:ℕ) (z:Signal R L α) (A:Book S.Site):Prop:=
 ∀ p∈A.pairs,Has t n z p
inductive Mix (u:ℝ):Extras S R L α→Extras S R L α→Extras S R L α→Prop where
 | refl (x):Mix u x x x
 | add {x y z x' y' z'}:Mix u x y z→Mix u x' y' z'→
  Mix u (x+x') (y+y') (z+z')
 | tap {z x y a b}:
  Mix u {.tap z (fun _=> ⟨S.core x,a⟩)}
   {.tap z (fun _=> ⟨S.core y,b⟩)}
   {.tap z (fun _=> ⟨S.core ((1-u)*x+u*y),(1-u)*a+u*b⟩)}
section Sensor
variable {m:Sensor K α}
def minus (S:Scene) (m:Sensor K α):Pair S.Site:=
 ⟨S.core m.minus,m.band.b*m.size⟩
def plus (S:Scene) (m:Sensor K α):Pair S.Site:=
 ⟨S.core m.plus,-(m.band.a*m.size)⟩
def sensorSplit (S:Scene) (hm:0< m.size):Split S.Site where
 B:= .single (minus S m)
 lo:=plus S m
 strict:=lt_trans (neg_lt_zero.mpr (mul_pos m.band.pos hm)) (mul_pos m.band.pos' hm)
def reading (v:K →+* L) (m:Sensor K α):Signal R L α:=
 ofFun fun a=> v (m.read a)
end Sensor
end OAI.NumberTheory.RankCircuits.Chip
end
end
end
