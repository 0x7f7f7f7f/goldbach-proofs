import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F008
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→Gm,AlmostLE→Gl,AlmostEq→Geq9
namespace EllipticRank.Casting
open Gate Gems FQ
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorale
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma tyT.{u,v}{J:J9}{Γ:Type u}{A:Γ→Type v}{e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→Γ}{T:Sample→Type v}
  (t:Models J e s)(eq:(fun i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
private lemma wrT(W:Wire):W.G=mapH W (fun w=>w.G):=rfl
private lemma shT(z:Run):z.feed.shapes=mapH z.p (fun P=>P.Shape):=by
 obtain⟨j,a,hp⟩:=er9 z.p
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHR hp (fun P=>P.frame)
 have he:Rep j z.feed.shapes (fun i=>(a i).Shape):=by
   apply tyT
   · solve_by_elim only [models_push,models_empty,hf]
   · rfl
 exact pi9 (he.trans (mHR hp (fun P=>P.Shape)).symm)
set_option maxHeartbeats 1300000 in
lemma poT123{z:Run}{j:J9}{a:Sample→Production}
   {R:z.feed.sig.Wire}{u:∀i,(a i).Shape}(hp:Rep j z.p a)(hr:Rep j R.val u):
   Rep j (z.Pool R) (fun i=>(a i).Ore (u i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHR hp (fun P=>P.frame)
 apply tyT
 · solve_by_elim (maxDepth:=15) only [models_push,models_empty,hf,hr]
 · rfl
private abbrev seatT(z:Run):=pairH z.p (fun P=>P.Shape) z.String.val (shT z)
abbrev pnT(z:Run):=pairH (seatT z) (fun q=>q.1.Panel q.2)
 (I:=mapH (seatT z) (fun q=>q.1.Panel q.2)) z.panel rfl
private lemma paT123(z:Run):mapH (pnT z) (fun q=>q.1.1)=z.p:=by
 refine (mHp (seatT z) (fun q=>q.1.Panel q.2)
  (I:=mapH (seatT z) (fun q=>q.1.Panel q.2)) z.panel rfl (fun q=>q.1)).trans ?_
 exact (mHp z.p (fun P=>P.Shape) z.String.val (shT z) id).trans (q11 z.p)
set_option maxHeartbeats 1350000 in
private lemma sockTail(z:Run):z.Pool z.Sock=mapH (pnT z) (fun q=>q.1.1.Ore q.2.Sock):=by
 obtain⟨j,a,ha⟩:=er9 (pnT z)
 have hp:Rep j z.p (fun i=>(a i).1.1):=(paT123 z) ▸ mHR ha (fun q=>q.1.1)
 have he:z.feed.shapes=mapH (pnT z) (fun q=>q.1.1.Shape):=by
  rw[shT,←q9 (pnT z) (fun q=>q.1.1) (fun P:Production=>P.Shape),paT123]
 have hr:Rep j z.Sock.val (fun i=>(a i).2.Sock):= rHR (s:=pnT z) (fun q=>q.1.1.Shape) (fun q=>q.2.Sock) he ha
 exact pi9 ((poT123 (R:=z.Sock) hp hr).trans (mHR ha (fun q=>q.1.1.Ore q.2.Sock)).symm)
set_option maxHeartbeats 1250000 in
private lemma lotLegal(z:Run):Legal z.lot:=by
 refine legal_fun fun J k h=> ?_
 let u:=pnT z
 have ei:z.Tickets=mapH u (fun q=>q.1.1.U):=by
  rw[←q9 u (fun q=>q.1.1) (fun P:Production=>P.U),paT123]
  rfl
 let v:=fun i=>pairH u (fun q=>q.1.1.U) (k i) ei
 have hv:Plot v:=w27 (s:=fun _=>u) (F:=fun q=>q.1.1.U)
  (e:=fun _=>ei) (legal_auto u J) h
 have ew:∀i,z.Pool z.Sock=mapH (v i) (fun q=>q.1.1.1.Ore q.1.2.Sock):=by
  intro i
  exact (sockTail z).trans (mHp u (fun q=>q.1.1.U) (k i) ei (fun q=>q.1.1.Ore q.2.Sock)).symm
 exact w14 (s:=v) (F:=fun q=>q.1.1.1.Ore q.1.2.Sock) (f:=fun q=>q.1.2.lot q.2) (e:=ew) hv
private lemma viT123{z:Run}{j:J9}{a:Sample→Production}
   {R S:z.feed.sig.Wire}{u v:∀i,(a i).Shape}(hp:Rep j z.p a)
   (hr:Rep j R.val u)(hs:Rep j S.val v):
   Rep j (z.feed.Map R S) (fun i=>(u i).Hom (v i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHR hp (fun P=>P.frame)
 apply tyT
 · exact pu9 (pu9
     (pu9 models_empty hf) hr) hs
 · rfl
universe uT vT
private lemma bkT123{A:Type uT}(s:Hy A)(F:A→Type vT)
  {I:NSA.Obj.{vT}}(x:I)(e:I=mapH s F):
  mapH (pairH s F x e) Sigma.fst=s:=
 (w86 s F x e).choose_spec.1
namespace Run.Bench
variable {z:Run}(b:z.Bench)
private lemma snT123{A:Type uT}{s:Hy A}(F:A→Type vT){I:NSA.Obj.{vT}}{x:I}
  (e:I=mapH s F){j:J9}{a:Sample→Sigma F}
  (h:Rep j (pairH s F x e) a):Rep j x (fun i=>(a i).2):=by
 obtain⟨_,k,c,hc,hx⟩:=(w86 s F x e).choose_spec
 refine hx.trans ?_
 change GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g k c)= GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g j a)
 rw[←rep_hy.mp hc,←rep_hy.mp h]
 rfl
private abbrev getR123:=pairH z.p (fun P=>P.Shape) b.R.val (shT z)
private lemma poolR123:z.Pool b.R=mapH b.getR123 (fun q=>q.1.Ore q.2):=by
 obtain⟨j,a,h⟩:=er9 b.getR123
 have hp:Rep j z.p (fun i=>(a i).1):= (bkT123 z.p (fun P=>P.Shape) b.R.val (shT z)) ▸ mHR h Sigma.fst
 have hr:Rep j b.R.val (fun i=>(a i).2):= snT123 (s:=z.p) (x:=b.R.val) (fun P:Production=>P.Shape) (shT z) h
 exact pi9 ((poT123 (R:=b.R) hp hr).trans (mHR h (fun q=>q.1.Ore q.2)).symm)
private abbrev getX123:=pairH b.getR123 (fun q=>q.1.Ore q.2) b.x b.poolR123
private lemma pnS(z:Run):z.feed.shapes= mapH (pnT z) (fun q=>q.1.1.Shape):=by
 rw[shT,←q9 (pnT z) (fun q=>q.1.1) (fun P:Production=>P.Shape),paT123]
private abbrev panR123:=pairH (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z)
private lemma repR123{j:J9}{a:Sample→(Σ t:(Σ q:(Σ P:Production,P.Shape),q.1.Panel q.2),t.1.1.Shape)}(h:Rep j b.panR123 a):Rep j b.getR123 (fun i=>(⟨(a i).1.1.1,(a i).2⟩:Σ P:Production,P.Shape)):=by
 have hp:Rep j (pnT z) (fun i=>(a i).1):= (bkT123 (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z)) ▸ mHR h Sigma.fst
 have ha:Rep j z.p (fun i=>(a i).1.1.1):=(paT123 z) ▸ mHR hp (fun x=>x.1.1)
 exact pHR (fun P:Production=>P.Shape) (shT z) ha
  (snT123 (s:=pnT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pnS z) h)
private lemma poolX123:z.Pool b.R=mapH b.panR123 (fun q=>q.1.1.1.Ore q.2):=by
 obtain⟨j,a,h⟩:=er9 b.panR123
 exact b.poolR123.trans (pi9 ((mHR (b.repR123 h) (fun q=>q.1.Ore q.2)).trans
  (mHR h (fun q=>q.1.1.1.Ore q.2)).symm))
private abbrev panX123:=pairH b.panR123 (fun q=>q.1.1.1.Ore q.2) b.x b.poolX123
private lemma viaX123:z.feed.Map b.R z.String= mapH b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2):=by
 obtain⟨j,a,h⟩:=er9 b.panR123
 have hp:Rep j (pnT z) (fun i=>(a i).1):= (bkT123 (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z)) ▸ mHR h Sigma.fst
 have ha:Rep j z.p (fun i=>(a i).1.1.1):=(paT123 z) ▸ mHR hp (fun x=>x.1.1)
 have hs:Rep j (seatT z) (fun i=>(a i).1.1):= (bkT123 (seatT z) (fun q=>q.1.Panel q.2)
   (I:=mapH (seatT z) (fun q=>q.1.Panel q.2)) z.panel rfl) ▸ mHR hp Sigma.fst
 have hu:=snT123 (s:=z.p) (x:=b.R.val) (fun P:Production=>P.Shape) (shT z) (b.repR123 h)
 have hv:=snT123 (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (shT z) hs
 refine (pi9 ((viT123 (R:=b.R) (S:=z.String) ha hu hv).trans
  (mHR h (fun q=>q.2.Hom q.1.1.2)).symm)).trans ?_
 exact (mHp b.panR123 (fun q=>q.1.1.1.Ore q.2) b.x b.poolX123 (fun q=>q.2.Hom q.1.1.2)).symm
end Run.Bench
namespace Run
variable (z:Run)
namespace Bench
open Filter
variable {z}(b:z.Bench)
variable {I:NSA.Obj.{0}} [z.G.Small I]
local instance:(⊤ :Obs z.G).q.Small I:=inferInstanceAs (z.G.Small I)
local instance:z.feed.knobs.Ar I:=⟨inferInstance⟩
set_option maxHeartbeats 500000 in
private lemma q0{G:Scale}{K:HX.Sig G}{J:NSA.Obj.{0}} [G.Small J]
  {R T:K.Wire}(f:K.Arr R (Knobs.pi (fun _:J=>T))):
  Legal (fun i=>(Knobs.eval (fun _:J=>T) i).comp f):=by
 have he:Legal (fun i=>Knobs.eval (fun _:J=>T) i):= legal_fun fun W _ hj=>
   Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval (K:=K.toKnobs) W)
    (legal_auto J W)) (plot_proof fun _=>K.arity))
     (plot_fun fun V _ _ _=>legal_auto T V)) hj
 exact legal_fun fun W _ hj=>
  Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp (K:=K.toKnobs) W)
   (legal_auto R W)) (legal_auto (Knobs.pi (fun _:J=>T)) W)) (legal_auto T W))
    (he.map hj)) (legal_auto f W)
set_option maxHeartbeats 500000 in
private lemma q1{k:I→z.Ticket}(lk:Legal k)
  {a:I→z.C.Pin ⊤ z.Sock}(la:Legal a)(h:∀i,((z.cable (k i)).contains (a i)))
  (hw:Legal (fun _:I=>z.Sock))(hl:Legal (fun i=>z.lot (k i))):
  ((z.rc (z.gather (W:=fun _=>z.Sock) (fun i=>z.lot (k i)) hw hl)).contains (Pin.pi a)):=by
 letI:Testable I:=Scale.Small.testable z.G I
 letI:=z.feed.sig.coherent
 have hc:Legal (fun i=>z.cable (k i)):=legal_fun fun _ _ h=>z.legal_cable.map (lk.map h)
 have feed:=fun i=>z.feed_lot (k i)
 rw[z.rc_gather (W:=fun _=>z.Sock) feed hw hl]
 change ((Zone.pi (fun i=>z.cable (k i))).contains (_))
 rw[Zone.mem_pi hw hc]
 intro i
 rw[Pin.eval_pi (C:=z.C) (s:= ⊤) (W:=fun _:I=>z.Sock) (p:=a) i hw la]
 exact h i
set_option maxHeartbeats 1500000 in
lemma tickets{k:I→z.Ticket}(lk:Legal k)
  {a:I→z.C.Pin ⊤ z.Sock}(la:Legal a)(h:∀i,((z.cable (k i)).contains (a i))):
 ∀ᶠ b:z.Bench in atTop,∃g:I→z.Via b.R z.Sock,Legal g∧
  ∀i,z.Projects b.x (z.lot (k i)) (g i)∧z.C.act (g i) b.a=a i:=by
 letI:Testable I:=Scale.Small.testable z.G I
 letI:=z.feed.sig.coherent
 have hw:Legal (fun _:I=>z.Sock):=legal_fun fun J _ _=>legal_auto z.Sock J
 have hl:Legal (fun i=>z.lot (k i)):=legal_fun fun _ _ h=>(lotLegal z).map (lk.map h)
 have feed:=fun i=>z.feed_lot (k i)
 have m:=q1 lk la h hw hl
 filter_upwards [eventually_ge_atTop
  (⟨_,_,z.feed_gather (W:=fun _=>z.Sock) feed hw hl,_,m⟩:z.Bench)]
  with b acq
 obtain⟨f,pr,e⟩:=acq
 change z.C.act f b.a=Pin.pi a at e
 refine⟨fun i=>(Knobs.eval (K:=z.feed.knobs) (fun _=>z.Sock) i).comp f,
  q0 (K:=z.feed.sig) (J:=I) (T:=z.Sock) f,fun i=>⟨pr.trans (z.projects_eval (W:=fun _=>z.Sock) (fun i=>z.lot (k i)) i hw hl),?_⟩⟩
 rw[HX.act_comp,e,Pin.act_eval,Pin.eval_pi (C:=z.C) (s:= ⊤) (W:=fun _:I=>z.Sock) (p:=a) i hw la]
set_option maxHeartbeats 1200000 in
lemma pairs{k:I→z.Ticket}(lk:Legal k)
  (a c:z.C.Pin ⊤ z.String)
  (h:∀i,(((z.cable (k i)).image z.both).contains (a.pair c))):
 ∀ᶠ b:z.Bench in atTop,∃g:I→z.Via b.R z.Sock,Legal g∧
  ∀i,z.Projects b.x (z.lot (k i)) (g i)∧
    z.C.act (z.pull.comp (g i)) b.a=a∧z.C.act (z.push.comp (g i)) b.a=c:=by
 letI:Testable I:=Scale.Small.testable z.G I
 letI:=z.feed.sig.coherent
 have hc:Legal (fun i=>z.cable (k i)):=legal_fun fun _ _ u=>z.legal_cable.map (lk.map u)
 obtain⟨m,lm,t⟩:=Zone.lift_image (fun i=>z.cable (k i)) (fun _=>z.both) (fun _=>a.pair c) h
  (legal_fun fun J _ _=>legal_auto z.Sock J)
  (legal_fun fun J _ _=>legal_auto (Knobs.prod z.String z.String) J) hc
  (legal_fun fun J _ _=>legal_auto z.both J)
  (legal_fun fun J _ _=>legal_auto (a.pair c) J)
 filter_upwards [tickets lk lm (fun i=>(t i).1)] with b q
 obtain⟨g,l,r⟩:=q
 refine⟨g,l,fun i=>⟨(r i).1,?_⟩⟩
 rw[HX.act_comp,HX.act_comp,(r i).2]
 simpa [both] using (t i).2
lemma off_all{R:z.feed.sig.Wire}(g:I→z.Via b.R R)
  (lg:Legal g)(h:∀i,b.ZeroCue (g i)):
 ∀ᶠ d in b.rows,∀i,b.Off d (g i):=by
 have:=z.feed.sig.coherent
 have p:b.ZeroCue (Knobs.tuple g):=by
  have hw:Legal (fun _:I=>R):=legal_fun fun J _ _=>legal_auto R J
  refine Pin.pi_ext ?_ hw
  intro i
  rw[Pin.eval_act_tuple hw lg,Pin.eval_zero]
  exact h i
 filter_upwards [b.off p] with d e i
 rw[←Knobs.Coherent.eval_tuple (by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) lg]
 exact b.off_comp _ _ _ e
end Bench
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Dyestuff
section
namespace Run
variable (z:Run)
namespace Bench
open Filter
variable {z}(b:z.Bench)
local instance:HFinite z.high.L:=z.toPlayhouse.fin
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 1200000 in
private lemma colTail(z:Playhouse):z.Col=mapH z.p (fun P=>P.Col):=by
 obtain⟨j,a,ha⟩:=er9 z.p
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):= mHR ha (fun P:Production=>P.toScenery)
 have hk:Rep j z.high.k (fun i=>(a i).toStationField):=by
   change Rep j (snapshot (sceneOf z.p)).k _
   have t:=Lift.rep_map Scenery.toStationField hs
   rw[Lift.map_eq] at t
   exact t
 have hl:Rep j z.high.L (fun i=>(a i).L):=by
   change Rep j (snapshot (sceneOf z.p)).L _
   exact rep_readType _ _ _ _ (models_push PUnit.{1} (fun _=>Scenery) _ _ _ _ _ models_empty hs)
 have hc:Rep j z.high.branch (fun i=>(a i).Col):=by
   apply tyT
   · solve_by_elim (maxDepth:=20) only [models_push,models_empty,hk,hl,rep_readType]
   · rfl
 exact pi9 (hc.trans (mHR ha (fun P=>P.Col)).symm)
private lemma colX:z.Col=mapH b.panX123 (fun q=>q.1.1.1.1.Col):=by
 refine (colTail z.toPlayhouse).trans ?_
 symm
 refine (mHp b.panR123 (fun q=>q.1.1.1.Ore q.2) b.x b.poolX123 (fun q=>q.1.1.1.Col)).trans ?_
 refine (mHp (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z) (fun q=>q.1.1.Col)).trans ?_
 rw[←q9 (pnT z) (fun q=>q.1.1) (fun P:Production=>P.Col),paT123]
def Swab:Wire:= mapH b.panX123 (fun q=>StdWire.mk (q.1.1.2.Swab q.2))
private lemma swX:b.Swab.G=mapH b.panX123 (fun q=>q.1.1.2.Swab q.2):= (wrT b.Swab).trans (q9 b.panX123 (fun q=>StdWire.mk (q.1.1.2.Swab q.2)) StdWire.G)
def dye(f:z.Via b.R z.String):b.Swab:= readH (pairH b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX123)
  (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
  (b.swX.trans (mHp b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX123
   (fun q=>q.1.1.2.Swab q.2)).symm)
private abbrev panA(A:z.Col):= pairH b.panX123 (fun q=>q.1.1.1.1.Col) A b.colX
private lemma swabA(A:z.Col):b.Swab.G=mapH (b.panA A) (fun q=>q.1.1.1.2.Swab q.1.2):= b.swX.trans (mHp b.panX123 (fun q=>q.1.1.1.1.Col) A b.colX (fun q=>q.1.1.2.Swab q.2)).symm
def belt(A:z.Col)(c:b.Swab):b.Swab:= readH (pairH (b.panA A) (fun q=>q.1.1.1.2.Swab q.1.2) c (b.swabA A))
  (fun q=>q.1.1.1.1.2.Swab q.1.1.2) (fun q=>q.1.1.1.1.2.belt q.1.2 q.2)
  ((b.swabA A).trans (mHp (b.panA A) (fun q=>q.1.1.1.2.Swab q.1.2) c
   (b.swabA A) (fun q=>q.1.1.1.2.Swab q.1.2)).symm)
private abbrev dyT:=(Σ q:(Σ t:(Σ r:(Σ a:(Σ P:Production,P.Shape),a.1.Panel a.2),r.1.1.Shape),t.1.1.1.Ore t.2),q.1.1.1.1.Col)
private abbrev inT(q:dyT):StdWire:=StdWire.mk (q.1.1.1.2.Swab q.1.2)
private lemma inR{A:z.Col}{j:J9}{a:Sample→dyT}
  (h:Rep j (b.panA A) a):Rep j b.Swab (fun i=>inT (a i)):=by
 have e:mapH (b.panA A) inT=b.Swab:= mHp b.panX123 (fun q=>q.1.1.1.1.Col) A b.colX (fun q=>StdWire.mk (q.1.1.2.Swab q.2))
 exact e ▸ mHR h inT
private lemma blR{A:z.Col}{j:J9}{a:Sample→dyT}
  {c:b.Swab}{u:∀i,(inT (a i)).G}
  (h:Rep j (b.panA A) a)(m:Rep j c u):
  Rep j (b.belt A c) (fun i=>(a i).1.1.1.2.belt (a i).2 (u i)):=by
 exact rHR (s:=pairH (b.panA A) (fun q=>q.1.1.1.2.Swab q.1.2) c (b.swabA A))
  (fun q=>q.1.1.1.1.2.Swab q.1.1.2) (fun q=>q.1.1.1.1.2.belt q.1.2 q.2)
  ((b.swabA A).trans (mHp (b.panA A) (fun q=>q.1.1.1.2.Swab q.1.2) c
   (b.swabA A) (fun q=>q.1.1.1.2.Swab q.1.2)).symm)
  (pHR (s:=b.panA A) (fun q=>q.1.1.1.2.Swab q.1.2) (b.swabA A) h m)
set_option maxHeartbeats 700000 in
lemma belt_linear(A c p):b.belt A (c+p)=b.belt A c+b.belt A p:=by
 obtain⟨j,a,h⟩:=er9 (b.panA A)
 obtain⟨l,x,hx⟩:=(Wire.rep_G (b.inR h)).exists_rep c
 obtain⟨k,y,hy⟩:=(Wire.rep_G (b.inR (h.reidx l))).exists_rep p
 have m:=(h.reidx l).reidx k
 have n:=b.inR m
 apply((b.blR m (Wire.rep_wadd n (hx.reidx k) hy)).eq_iff
  (Wire.rep_wadd n (b.blR m (hx.reidx k)) (b.blR m hy))).mpr
 apply Eventually.of_forall
 intro i
 funext t u
 exact ((a (l (k i))).1.1.1.1.1.play (a (l (k i))).2).map_add (x (k i) t u) (y i t u)
set_option maxHeartbeats 700000 in
lemma belt_empty(A):b.belt A 0=0:=by
 obtain⟨j,a,h⟩:=er9 (b.panA A)
 have n:=Wire.rep_wzero (b.inR h)
 apply((b.blR h n).eq_iff n).mpr
 apply Eventually.of_forall
 intro i
 funext t u
 exact ((a i).1.1.1.1.1.play (a i).2).map_zero
def playOn(A:z.Col):b.Swab→+ b.Swab where
 toFun:=b.belt A
 map_zero' :=b.belt_empty A
 map_add' :=b.belt_linear A
private abbrev plT123:=(Σ t:(Σ r:(Σ a:(Σ P:Production,P.Shape),a.1.Panel a.2),r.1.1.Shape),t.1.1.1.Ore t.2)
private abbrev poW(q:plT123):StdWire:=StdWire.mk (q.1.1.2.Swab q.2)
private lemma swR{j:J9}{a:Sample→plT123}(h:Rep j b.panX123 a):Rep j b.Swab (fun i=>poW (a i)):=mHR h poW
lemma flT(z:Playhouse){j:J9}{a:Sample→Production}
  (ha:Rep j z.p a):
  Rep j z.high.k (fun i=>(a i).toStationField)∧Rep j z.high.L (fun i=>(a i).L):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):= mHR ha (fun P:Production=>P.toScenery)
 have hk:Rep j z.high.k (fun i=>(a i).toStationField):=by
  change Rep j (snapshot (sceneOf z.p)).k _
  have t:=Lift.rep_map Scenery.toStationField hs
  rw[Lift.map_eq] at t
  exact t
 have hl:Rep j z.high.L (fun i=>(a i).L):=by
  change Rep j (snapshot (sceneOf z.p)).L _
  exact rep_readType _ _ _ _ (models_push PUnit.{1} (fun _=>Scenery) _ _ _ _ _ models_empty hs)
 exact⟨hk,hl⟩
private lemma prR{j:J9}{a:Sample→plT123}(h:Rep j b.panX123 a):Rep j z.p (fun i=>(a i).1.1.1.1):=by
 have e:mapH b.panX123 (fun q=>q.1.1.1.1)=z.p:= (mHp b.panR123 (fun q=>q.1.1.1.Ore q.2) b.x b.poolX123 (fun q=>q.1.1.1)).trans
   ((mHp (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z) (fun q=>q.1.1)).trans (paT123 z))
 exact e ▸ mHR h (fun q=>q.1.1.1.1)
private lemma pgR{j:J9}{a:Sample→plT123}(h:Rep j b.panX123 a):Rep j z.Col (fun i=>(a i).1.1.1.1.Col):=
 b.colX.symm ▸ mHR h (fun q=>q.1.1.1.1.Col)
private lemma dyR{j:J9}{a:Sample→plT123}{A:z.Col}
  {x:∀i,(a i).1.1.1.1.Col}(h:Rep j b.panX123 a)(hx:Rep j A x):
  Rep j (b.panA A) (fun i=>(⟨a i,x i⟩:dyT)):=
 pHR (s:=b.panX123) (fun q=>q.1.1.1.1.Col) b.colX h hx
private lemma unitRep{j:J9}{a:Sample→plT123}(h:Rep j b.panX123 a):Rep j (1:z.Col) (fun i=>(letI:=Classical.typeDecidableEq (a i).1.1.1.1.L; (1:(a i).1.1.1.1.Col))):=by
 obtain⟨hk,hl⟩:=flT z.toPlayhouse (b.prR h)
 exact rep_iconst (NF.rep_Gal hk) (NF.rep_mat hk hl hl) (NF.rep_matrixOne hk hl)
private lemma sumRep{j:J9}{a:Sample→plT123}{A B:z.Col}
   {x y:∀i,(a i).1.1.1.1.Col}(h:Rep j b.panX123 a)(hx:Rep j A x)(hy:Rep j B y):
   Rep j (A+B) (fun i=>x i+y i):=by
 obtain⟨hk,hl⟩:=flT z.toPlayhouse (b.prR h)
 apply rdT
 · exact pu9 (pu9 (pu9
     (pu9 (pu9 models_empty hk) (NF.rep_Gal hk)) hl) hx) hy
 · rfl
set_option maxHeartbeats 750000 in
lemma belt_one(c:b.Swab):b.belt 1 c=c:=by
 obtain⟨j,a,h⟩:=er9 b.panX123
 obtain⟨l,x,hx⟩:=(Wire.rep_G (b.swR h)).exists_rep c
 have k:=h.reidx l
 apply((b.blR (b.dyR k (b.unitRep k)) hx).eq_iff hx).mpr
 apply Eventually.of_forall
 intro i
 funext t u
 letI:=Classical.typeDecidableEq (a (l i)).1.1.1.1.L
 exact (a (l i)).1.1.1.1.play_one (x i t u)
set_option maxHeartbeats 800000 in
lemma belt_add(A B) (c):b.belt (A+B) c=b.belt A c+b.belt B c:=by
 obtain⟨j,a,h⟩:=er9 b.panX123
 obtain⟨l,x,hx⟩:=(b.pgR h).exists_rep A
 obtain⟨m,y,hy⟩:=(b.pgR (h.reidx l)).exists_rep B
 obtain⟨u,w,hw⟩:=(Wire.rep_G (b.swR ((h.reidx l).reidx m))).exists_rep c
 have k:=((h.reidx l).reidx m).reidx u
 have q:=(hx.reidx m).reidx u
 have r:=hy.reidx u
 apply((b.blR (b.dyR k (b.sumRep k q r)) hw).eq_iff
  (Wire.rep_wadd (b.swR k) (b.blR (b.dyR k q) hw) (b.blR (b.dyR k r) hw))).mpr
 apply Eventually.of_forall
 intro i
 funext t v
 exact (a (l (m (u i)))).1.1.1.1.play_add (x (m (u i))) (y (u i)) (w i t v)
set_option maxHeartbeats 800000 in
private lemma timesRep{j:J9}{a:Sample→plT123}{A B:z.Col}
   {x y:∀i,(a i).1.1.1.1.Col}(h:Rep j b.panX123 a)(hx:Rep j A x)(hy:Rep j B y):
   Rep j (A*B) (fun i=>x i*y i):=by
 obtain⟨hk,hl⟩:=flT z.toPlayhouse (b.prR h)
 apply rdT
 · refine models_assumeProof _ _ _ _ _ _ ?_
     (pu9 (pu9 (pu9
     (pu9 (pu9 models_empty hk) (NF.rep_Gal hk)) hl) hx) hy)
   exact fun i=>(inferInstance:Finite (a i).1.1.1.1.L)
 · congr 1
set_option maxHeartbeats 800000 in
lemma belt_mul(A B) (c):b.belt (A*B) c=b.belt A (b.belt B c):=by
 obtain⟨j,a,h⟩:=er9 b.panX123
 obtain⟨l,x,hx⟩:=(b.pgR h).exists_rep A
 obtain⟨m,y,hy⟩:=(b.pgR (h.reidx l)).exists_rep B
 obtain⟨u,w,hw⟩:=(Wire.rep_G (b.swR ((h.reidx l).reidx m))).exists_rep c
 have k:=((h.reidx l).reidx m).reidx u
 have q:=(hx.reidx m).reidx u
 have r:=hy.reidx u
 have left:=b.blR (b.dyR k (b.timesRep k q r)) hw
 have inner:=b.blR (b.dyR k r) hw
 have right:=b.blR (b.dyR k q) inner
 apply(left.eq_iff right).mpr
 apply Eventually.of_forall
 intro i
 funext t v
 exact (a (l (m (u i)))).1.1.1.1.play_mul (x (m (u i))) (y (u i)) (w i t v)
variable [PrismAPI]
section
def Solvent(W:Wire):NSA.Obj:=(tyH (W) (fun W=>AddSubgroup W))
variable {W:Wire}(S:Solvent W)
def rinse(c:W):=(Truth (mapH (pairH (pairH (W) (fun W=>AddSubgroup W) (S) (by first | rfl | simp only[q9,q10,q11])) (fun ρ=>ρ.1.G) (c) ((wrT W).trans (mHp W (fun w=>AddSubgroup w.G) S rfl (fun w=>w.G)).symm)) (fun ρ=>ρ.2∈ρ.1.2)))
omit [PrismAPI] in
private lemma rnT{j:J9}{a:Sample→StdWire}
  {r:∀i,AddSubgroup (a i).G}{x:∀i,(a i).G}{c:W}
  (h:Rep j W a)(k:Rep j S r)(m:Rep j c x):
  Tr j (rinse S c) (fun i=>x i∈r i):=by
 let v:=pairH W (fun w=>AddSubgroup w.G) S rfl
 have hv:=pHR (s:=W) (fun w=>AddSubgroup w.G) (I:=Solvent W) rfl h k
 have he:W.G=mapH v (fun q=>q.1.G):= (wrT W).trans (mHp W (fun w=>AddSubgroup w.G) S rfl (fun w=>w.G)).symm
 have hx:=pHR (s:=v) (fun q=>q.1.G) he hv m
 exact rep_truth (mHR hx (fun q=>q.2∈q.1.2))
omit [PrismAPI] in
lemma rinse_empty:rinse S 0:=by
 obtain⟨j,a,h⟩:=er9 W
 obtain⟨u,r,k⟩:=(mHR h (fun w=>AddSubgroup w.G)).exists_rep S
 exact (rnT S (h.reidx u) k (Wire.rep_wzero (h.reidx u))).mpr
  (Eventually.of_forall fun i=>(r i).zero_mem)
omit [PrismAPI] in
lemma rinse_add(c p):rinse S c→ rinse S p→ rinse S (c+p):=by
 obtain⟨j,a,h⟩:=er9 W
 obtain⟨u,r,k⟩:=(mHR h (fun w=>AddSubgroup w.G)).exists_rep S
 obtain⟨v,x,hx⟩:=(Wire.rep_G (h.reidx u)).exists_rep c
 obtain⟨l,y,hy⟩:=(Wire.rep_G ((h.reidx u).reidx v)).exists_rep p
 have m:=((h.reidx u).reidx v).reidx l
 have n:=(k.reidx v).reidx l
 intro hc hp
 apply(rnT S m n (Wire.rep_wadd m (hx.reidx l) hy)).mpr
 filter_upwards [(rnT S m n (hx.reidx l)).mp hc,(rnT S m n hy).mp hp] with i a b
 exact (r (v (l i))).add_mem a b
omit [PrismAPI] in
lemma rinse_neg(c):rinse S c→ rinse S (-c):=by
 obtain⟨j,a,h⟩:=er9 W
 obtain⟨u,r,k⟩:=(mHR h (fun w=>AddSubgroup w.G)).exists_rep S
 obtain⟨v,x,hx⟩:=(Wire.rep_G (h.reidx u)).exists_rep c
 have m:=(h.reidx u).reidx v
 intro hc
 exact (rnT S m (k.reidx v) (Wire.rep_wneg m hx)).mpr
  (((rnT S m (k.reidx v) hx).mp hc).mono fun i hi=>(r (v i)).neg_mem hi)
end
omit [PrismAPI] in
set_option maxHeartbeats 900000 in
private lemma rowX123:b.Desks=mapH b.panX123 (fun q=>q.1.1.1.1.Row q.2):=by
 obtain⟨j,a,h⟩:=er9 b.panR123
 have k:=b.repR123 h
 obtain⟨u,x,hx⟩:=((poolX123 b).symm ▸ mHR h (fun q=>q.1.1.1.Ore q.2):
  Rep j (z.Pool b.R) (fun i=>(a i).1.1.1.Ore (a i).2)).exists_rep b.x
 have m:=pHR (s:=b.getR123) (fun q=>q.1.Ore q.2) b.poolR123 (k.reidx u) hx
 have n:=pHR (s:=b.panR123) (fun q=>q.1.1.1.Ore q.2) b.poolX123 (h.reidx u) hx
 exact pi9 ((mHR m (fun q=>q.1.1.Row q.2)).trans
  (mHR n (fun q=>q.1.1.1.1.Row q.2)).symm)
private abbrev panD123(d:b.Desks):= pairH b.panX123 (fun q=>q.1.1.1.1.Row q.2) d b.rowX123
def rinseSet(d:b.Desks)(s:Slot):Solvent b.Swab:=
 readH (zipH (b.panD123 d) s)
  (fun q=>AddSubgroup (q.1.1.1.1.2.Swab q.1.1.2)) (fun q=>q.1.1.1.1.2.wash q.1.2 q.2)
  ((q9 b.panX123 (fun q=>StdWire.mk (q.1.1.2.Swab q.2)) (fun W=>AddSubgroup W.G)).trans
   (((mFt (b.panD123 d) s (fun q=>AddSubgroup (q.1.1.1.2.Swab q.1.2))).trans
    (mHp b.panX123 (fun q=>q.1.1.1.1.Row q.2) d b.rowX123
     (fun q=>AddSubgroup (q.1.1.2.Swab q.2)))).symm))
def wash(d:b.Desks)(s:Slot)(c:b.Swab):= rinse (b.rinseSet d s) c
lemma wash_empty(d s):b.wash d s 0:=rinse_empty _
lemma wash_add(d s c p):b.wash d s c→b.wash d s p→b.wash d s (c+p):=rinse_add _ _ _
lemma wash_neg(d s c):b.wash d s c→b.wash d s (-c):=rinse_neg _ _
def soaked(s:Slot):AddSubgroup b.Swab:= {
 carrier:= {c |∀ᶠ d in b.rows,b.wash d s c}
 zero_mem':=by
   simp only[Set.mem_ofPred_eq]; exact Eventually.of_forall fun d=>b.wash_empty d s
,add_mem':=by
  simp only[Set.mem_ofPred_eq]
  exact fun h k=>Eventually.mp (Eventually.and h k) (Eventually.of_forall fun _ h=>b.wash_add _ _ _ _ h.1 h.2)
 neg_mem':=by
  simp only[Set.mem_ofPred_eq]
  exact fun h=>Eventually.mp h (Eventually.of_forall fun _=>b.wash_neg _ _ _) }
lemma soaked_iff{c s}:c∈b.soaked s↔∀ᶠ d in b.rows,b.wash d s c:= .rfl
omit [PrismAPI] in
private lemma deskRep{j:J9}{a:Sample→plT123}(h:Rep j b.panX123 a):Rep j b.Desks (fun i=>(a i).1.1.1.1.Row (a i).2):=
 b.rowX123.symm ▸ mHR h (fun q=>q.1.1.1.1.Row q.2)
set_option maxHeartbeats 1000000 in
private lemma whR{j:J9}{a:Sample→plT123}
  {d:b.Desks}{u:∀i,(a i).1.1.1.1.Row (a i).2}{s:Slot}{t:Sample→Stamp}
  {c:b.Swab}{w:∀i,(poW (a i)).G}(h:Rep j b.panX123 a)
  (hd:Rep j d u)(hs:Rep j s t)(hc:Rep j c w):
  Tr j (b.wash d s c) (fun i=>w i∈(a i).1.1.2.wash (u i) (t i)):=by
 have hd' :=pHR (s:=b.panX123) (fun q=>q.1.1.1.1.Row q.2) b.rowX123 h hd
 have hm:=Lift.rep_map₂ Prod.mk hd' hs
 have hr:Rep j (b.rinseSet d s) (fun i=>(a i).1.1.2.wash (u i) (t i)):= rHR (s:=zipH (b.panD123 d) s)
   (fun q=>AddSubgroup (q.1.1.1.1.2.Swab q.1.1.2)) (fun q=>q.1.1.1.1.2.wash q.1.2 q.2)
   ((q9 b.panX123 (fun q=>StdWire.mk (q.1.1.2.Swab q.2)) (fun W=>AddSubgroup W.G)).trans
    (((mFt (b.panD123 d) s (fun q=>AddSubgroup (q.1.1.1.2.Swab q.1.2))).trans
     (mHp b.panX123 (fun q=>q.1.1.1.1.Row q.2) d b.rowX123
      (fun q=>AddSubgroup (q.1.1.2.Swab q.2)))).symm)) hm
 exact rnT (b.rinseSet d s) (b.swR h) hr hc
lemma soaked_mono{s t:Slot}(le:t≤ s):b.soaked s≤b.soaked t:=by
 intro c; rw[soaked_iff,soaked_iff]
 intro h
 filter_upwards [h] with d hd
 obtain⟨j,a,hp⟩:=er9 b.panX123
 obtain⟨l,u,hu⟩:=(b.deskRep hp).exists_rep d
 obtain⟨m,w,hw⟩:=(Wire.rep_G (b.swR (hp.reidx l))).exists_rep c
 obtain⟨n,x,hx⟩:=(rep_std m.stage Stamp).exists_rep s
 obtain⟨k,y,hy⟩:=(rep_std n.stage Stamp).exists_rep t
 have v:=(((hp.reidx l).reidx m).reidx n).reidx k
 have r:=((hu.reidx m).reidx n).reidx k
 have q:=(hw.reidx n).reidx k
 have e:=rep_truth (Lift.rep_map₂ (fun a b:Stamp=>a≤b) hy (hx.reidx k))
 apply(b.whR v r hy q).mpr
 filter_upwards [e.mp le,(b.whR v r (hx.reidx k) q).mp hd] with i f g
 exact (a (l (m (n (k i))))).1.1.2.wash_mono _ f g
abbrev Dye(s:Slot):=b.Swab ⧸ b.soaked s
abbrev paint(s:Slot):=QuotientAddGroup.mk' (b.soaked s)
lemma paint_eq{s c p}:b.paint s c=b.paint s p↔c-p∈b.soaked s:=by
 rw[←sub_eq_zero,←map_sub]
 exact QuotientAddGroup.eq_zero_iff _
def tint(s:Slot)(A:z.Col):b.Dye s→+ b.Dye s:= QuotientAddGroup.map _ _ (b.playOn A) (by
  rintro c (h:∀ᶠ d in b.rows,b.wash d s c)
  show∀ᶠ d in b.rows,b.wash d s (b.belt A c)
  filter_upwards [h] with d f
  obtain⟨j,a,t,hp,ht⟩:=pair_rep_hy b.panX123 s
  obtain⟨l,u,hu⟩:=(b.deskRep hp).exists_rep d
  obtain⟨m,w,hw⟩:=(Wire.rep_G (b.swR (hp.reidx l))).exists_rep c
  obtain⟨k,y,hy⟩:=(b.pgR ((hp.reidx l).reidx m)).exists_rep A
  have v:=((hp.reidx l).reidx m).reidx k
  have r:=(hu.reidx m).reidx k
  have q:=((ht.reidx l).reidx m).reidx k
  have zc:=b.blR (b.dyR v hy) (hw.reidx k)
  apply(b.whR v r q zc).mpr
  exact ((b.whR v r q (hw.reidx k)).mp f).mono fun i e=>
   (a (l (m (k i)))).1.1.2.belt_clean e _)
lemma tint_paint(s:Slot) (A c):b.tint s A (b.paint s c)=b.paint s (b.belt A c):=rfl
lemma dye_soaked(s) {f}(h:b.ZeroCue f):b.dye f∈b.soaked s:=by
 rw[soaked_iff]
 filter_upwards [b.off h] with d p
 obtain⟨j,a,t,ha,ht⟩:=pair_rep_hy b.panX123 s
 obtain⟨l,u,hd⟩:=(b.deskRep ha).exists_rep d
 have fr:Rep l.stage (z.feed.Map b.R z.String) (fun i=>(a (l i)).1.2.Hom (a (l i)).1.1.1.2):= b.viaX123.symm ▸ mHR (ha.reidx l) (fun q=>q.1.2.Hom q.1.1.1.2)
 obtain⟨m,w,hf⟩:=fr.exists_rep f
 have k:=(ha.reidx l).reidx m
 have yy:=pHR (s:=b.panX123) (fun q=>q.1.2.Hom q.1.1.1.2) b.viaX123 k hf
 have hc:Rep m.stage (b.dye f) (fun i=>(a (l (m i))).1.1.2.dye (a (l (m i))).2 (w i)):= rHR (s:=pairH b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX123)
   (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
   (b.swX.trans (mHp b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX123
    (fun q=>q.1.1.2.Swab q.2)).symm) yy
 apply(b.whR k (hd.reidx m) ((ht.reidx l).reidx m) hc).mpr
 have hr:Rep m.stage b.panR123 (fun i=>(a (l (m i))).1):= (bkT123 b.panR123 (fun q=>q.1.1.1.Ore q.2) b.x b.poolX123) ▸ mHR k Sigma.fst
 have hx:=snT123 (s:=b.panR123) (x:=b.x) (fun q=>q.1.1.1.Ore q.2) b.poolX123 k
 have hx' :=pHR (s:=b.getR123) (fun q=>q.1.Ore q.2) b.poolR123 (b.repR123 hr) hx
 have d' :=pHR (s:=b.getX123) (fun q=>q.1.1.Row q.2) (I:=b.Desks) rfl hx' (hd.reidx m)
 have hp:Rep m.stage (pnT z) (fun i=>(a (l (m i))).1.1):= (bkT123 (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z)) ▸ mHR hr Sigma.fst
 have hs:Rep m.stage (seatT z) (fun i=>(a (l (m i))).1.1.1):= (bkT123 (seatT z) (fun q=>q.1.Panel q.2)
   (I:=mapH (seatT z) (fun q=>q.1.Panel q.2)) z.panel rfl) ▸ mHR hp Sigma.fst
 have hv:=snT123 (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (shT z) hs
 have he:=pi9 ((mHR hs (fun q=>q.1.Shape)).trans
  (mHR d' (fun q=>q.1.1.1.Shape)).symm)
 have es:=(shT z).trans (((mHp z.p (fun P=>P.Shape) z.String.val (shT z)
  (fun P=>P.Shape)).symm).trans he)
 have ss:=pHR (fun q=>q.1.1.1.Shape) es d' hv
 have ef:=pi9 ((fr.reidx m).trans (mHR ss (fun q=>q.1.1.1.2.Hom q.2)).symm)
 have ff:=pHR (fun q=>q.1.1.1.2.Hom q.2) ef ss hf
 have off:=rep_truth (mHR ff (fun q=>q.1.1.2.Vanish (q.1.1.1.1.1.hear q.1.1.1.2 q.2)))
 exact (off.mp p).mono fun i hi=>(a (l (m i))).1.1.2.dye_clean hi _
lemma paint_zero{s c}:b.paint s c=0↔c∈b.soaked s:= QuotientAddGroup.eq_zero_iff _
lemma tint_one(s) (x):b.tint s 1 x=x:=by
 obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (b.soaked s) x
 change b.tint s 1 (b.paint s c)=_
 rw[tint_paint,belt_one]
lemma tint_add(s) (A B) (x):b.tint s (A+B) x=b.tint s A x+b.tint s B x:=by
 obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (b.soaked s) x
 change b.tint s (A+B) (b.paint s c)=_
 rw[tint_paint,belt_add,map_add]
 rfl
lemma tint_mul(s) (A B) (x):b.tint s (A*B) x=b.tint s A (b.tint s B x):=by
 obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (b.soaked s) x
 change b.tint s (A*B) (b.paint s c)=_
 rw[tint_paint,belt_mul]
 rfl
end Bench
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Wheelhouse
section
open NSA.ShelfModel
open NSA.Transfer NSA.Transfer.Prog
private lemma cmP{z:Run}{j:J9}{a:Sample→Production}
   {R S T:z.feed.sig.Wire}{u v w:∀i,(a i).Shape}{f:z.Via R S}{g:z.Via S T}
   {x:∀i,(u i).Hom (v i)}{y:∀i,(v i).Hom (w i)}
   (hp:Rep j z.p a)(hr:Rep j R.val u)(hs:Rep j S.val v)(ht:Rep j T.val w)
   (hf:Rep j f x)(hg:Rep j g y):
   Rep j (g.comp f) (fun i=>(y i).comp (x i)):=by
 have he:Rep j z.feed.f (fun i=>(a i).frame):=mHR hp (fun P=>P.frame)
 apply rdT
 · exact pu9 (pu9 (pu9
     (pu9 (pu9 (pu9
       models_empty he) hr) hs) ht) hg) hf
 · rfl
set_option maxHeartbeats 1350000 in
private lemma q7{z:Run}{A B C D:z.feed.sig.Wire}
  (f:z.Via A B)(g:z.Via B C)(h:z.Via C D):
  h.comp (g.comp f)=(h.comp g).comp f:=by
 obtain⟨j,a,t⟩:=er9 z.p
 have v:Rep j z.feed.shapes (fun i=>(a i).Shape):= (shT z).symm ▸ mHR t (fun P=>P.Shape)
 obtain⟨r,_,b⟩:=v.exists_rep A.val
 obtain⟨s,_,c⟩:=(v.reidx r).exists_rep B.val
 obtain⟨u,_,d⟩:=((v.reidx r).reidx s).exists_rep C.val
 obtain⟨l,_,e⟩:=(((v.reidx r).reidx s).reidx u).exists_rep D.val
 have k:=(((t.reidx r).reidx s).reidx u).reidx l
 have p:=((b.reidx s).reidx u).reidx l
 have q:=(c.reidx u).reidx l
 have m:=d.reidx l
 obtain⟨i,_,x⟩:=(viT123 (R:=A) (S:=B) k p q).exists_rep f
 obtain⟨o,_,y⟩:=((viT123 (R:=B) (S:=C) k q m).reidx i).exists_rep g
 obtain⟨n,_,w⟩:=(((viT123 (R:=C) (S:=D) k m e).reidx i).reidx o).exists_rep h
 have k' :=((k.reidx i).reidx o).reidx n
 have p' :=((p.reidx i).reidx o).reidx n
 have q' :=((q.reidx i).reidx o).reidx n
 have m' :=((m.reidx i).reidx o).reidx n
 have e' :=((e.reidx i).reidx o).reidx n
 have x' :=(x.reidx o).reidx n
 have y' :=y.reidx n
 have t' :=cmP k' p' q' e' x' (cmP k' q' m' e' y' w)
 exact (cmP k' p' m' e' (cmP k' p' q' m' x' y') w).unique t'
namespace Playhouse
lemma cart_earn(z:Playhouse) (c a):(z.cart c a).earn=hcard Quota*c.x+c.y-c.s.mu:=by
 have e:(hcard z.Pod:fixed Real)=(hcard Quota:fixed Real):=by
   rw[z.pods,Quota,hcard_hFin,EjN_cast]
 rw[Advert.earn,←e,cart_y,cart_s]
 congr 2
 let f:=z.cart c a
 have h:f.x=iconst z.Pod c.x:=arr_ext fun i=>(z.cart_x c a i).trans (iconst_apply ..).symm
 let d:=pairH z.p (fun P=>Flyer P.toScenery) f rfl
 obtain⟨j,t,b,ht,hb⟩:=pair_rep_hy d c.x
 have hp:Rep j z.Pod (fun i=>(t i).1.Pad):= (show mapH d (fun q=>q.1.Pad)=z.Pod from mHp z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Pad)) ▸ mHR ht (fun q=>q.1.Pad)
 have hx:Rep j f.x (fun i=>(t i).2.x):= rHR (s:=d) (fun q=>q.1.Pad→ℝ) (fun q=>q.2.x)
     (pi9 ((rep_arr hp (rep_std j ℝ)).trans (mHR ht (fun q=>q.1.Pad→ℝ)).symm)) ht
 have hq:Rep j (hnatCast (hcard z.Pod)) (fun i=>(Nat.card (t i).1.Pad:ℝ)):= Lift.rep_map (fun n:ℕ=>(n:ℝ)) (rep_hcard hp)
 apply((mHR ht (fun q=> ∑ i,q.2.x i)).eq_iff (Lift.rep_map₂ (· * ·) hq hb)).mpr
 filter_upwards [(hx.eq_iff (rep_iconst hp (rep_std j ℝ) hb)).mp h] with i hi
 rw[hi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
end Playhouse
namespace Run
variable (z:Run)
abbrev row:z.Via z.Sock (Knobs.pi fun _:Quota=>z.String):= Knobs.tuple (fun i=>z.spool (z.stepIn (z.seat i)))
local instance:z.feed.knobs.Coherent:=
 FQ.Input.instCoherentKnobs z.feed
local instance:z.feed.knobs.Ar Quota:=⟨inferInstance⟩
local instance:(⊤ :Obs z.G).q.Small Quota:=inferInstanceAs (z.G.Small Quota)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma row_col(i:Quota):(Knobs.eval (fun _:Quota=>z.String) i).comp z.row=
   z.spool (z.stepIn (z.seat i)):=
 by
  have hstep:Legal z.toPlayhouse.stepIn:=by
   refine legal_fun fun J y hy=> ?_
   let v:=fun i=>pairH z.p (fun P=>P.Pad) (y i) rfl
   have hv:Plot v:=w27 (s:=fun _=>z.p) (F:=fun P=>P.Pad)
    (e:=fun _=>rfl) (legal_auto z.p J) hy
   have e:∀i,z.Path=mapH (v i) (fun q=>q.1.Path):= fun i=>(mHp z.p (fun P=>P.Pad) (y i) rfl (fun P=>P.Path)).symm
   exact w14 (s:=v) (F:=fun q=>q.1.Path) (f:=fun q=> .inl q.2) (e:=e) hv
  have hspool:Legal z.spool:=by
   let u:=pnT z
   have hi:z.Path=mapH u (fun q=>q.1.1.Path):=by
    rw[←q9 u (fun q=>q.1.1) (fun P:Production=>P.Path),paT123]
    rfl
   have ew:z.feed.Map z.Sock z.String=mapH u (fun q=>q.2.Sock.Hom q.1.2):=by
    obtain⟨j,a,ha⟩:=er9 u
    have hp:Rep j z.p (fun i=>(a i).1.1):=(paT123 z) ▸ mHR ha (fun q=>q.1.1)
    have hr:Rep j z.Sock.val (fun i=>(a i).2.Sock):= rHR (s:=pnT z) (fun q=>q.1.1.Shape) (fun q=>q.2.Sock) (Bench.pnS z) ha
    have hs:Rep j (seatT z) (fun i=>(a i).1):= (bkT123 (seatT z) (fun q=>q.1.Panel q.2)
      (I:=mapH (seatT z) (fun q=>q.1.Panel q.2)) z.panel rfl) ▸ mHR ha Sigma.fst
    have ht:=Bench.snT123 (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (shT z) hs
    exact pi9 ((viT123 (R:=z.Sock) (S:=z.String) hp hr ht).trans
     (mHR ha (fun q=>q.2.Sock.Hom q.1.2)).symm)
   refine legal_fun fun J y hy=> ?_
   let v:=fun i=>pairH u (fun q=>q.1.1.Path) (y i) hi
   have hv:Plot v:=w27 (s:=fun _=>u) (F:=fun q=>q.1.1.Path)
    (e:=fun _=>hi) (legal_auto u J) hy
   have e:∀i,z.feed.Map z.Sock z.String=mapH (v i) (fun q=>q.1.2.Sock.Hom q.1.1.2):= fun i=>ew.trans (mHp u (fun q=>q.1.1.Path) (y i) hi (fun q=>q.2.Sock.Hom q.1.2)).symm
   exact w14 (s:=v) (F:=fun q=>q.1.2.Sock.Hom q.1.1.2)
    (f:=fun q=>q.1.2.spool q.2) (e:=e) hv
  exact Knobs.Coherent.eval_tuple (W:=fun _:Quota=>z.String)
   (f:=fun j=>z.spool (z.stepIn (z.seat j))) (i:=i)
   (legal_fun fun J _ _=>legal_auto z.String J)
   (legal_fun fun J _ ht=>hspool.map (hstep.map ((legal_ieval_const z.seat).map ht)))
variable [PrismAPI] [z.toPlayhouse.OffBook] [z.Starry]
variable (sale:z.NilSale){c:Quote}{f:z.cfg.Cart}
include sale
omit [z.Starry] in
lemma cart_print(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):(z.cart c f).Print (z.cartKey c f):=
 (z.cart_keeps sale z.v hc hf).stamp
lemma tapped_cart(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):z.Tapped (z.cable (z.cartKey c f)) z.wheel:=by
 intro a
 rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
 · right
   refine⟨(Knobs.eval (fun _:Quota=>z.String) (z.ticketNo j)).comp (Knobs.fst ..),?_⟩
   refine ((z.row_col (z.ticketNo j)).trans (by rw[Playhouse.seat_ticket])).symm.trans ?_
   rw[←q7]
   exact congrArg (Knobs.Arr.comp (Knobs.eval (fun _:Quota=>z.String) (z.ticketNo j)))
     (Knobs.Coherent.fst_pair z.row z.push).symm
 by_cases h:j=0
 · subst j; right; exact⟨Knobs.snd ..,(Knobs.Coherent.snd_pair z.row z.push).symm⟩
 · left; exact z.spool_void (z.cart_fit hc hf) (z.cart_print sale hc hf) (Advert.width_empty _ h)
lemma cartzone_le(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):z.cartzone c f≤ (Zone.pi fun _:Quota=>z.axis c.x).prod (z.axis c.y):=by
 have u:=z.sheath (z.cart_fit hc hf) (z.cart_print sale hc hf)
 refine Zone.image_le_iff.mpr fun _ h=> ?_
 rw[wheel,HX.act_pair,Zone.mem_prod,Pin.fst_pair,Pin.snd_pair,Zone.mem_pi (U:=fun _:Quota=>z.axis c.x)
     (legal_fun fun J _ _=>legal_auto z.String J)
     (legal_fun fun J _ _=>legal_auto (z.axis c.x) J)]
 constructor
 · intro i
   have l:=u (z.stepIn (z.seat i))
   rw[Advert.width_in,Playhouse.cart_x] at l
   rw[Pin.eval,←HX.act_comp,z.row_col i]
   exact l (Zone.act_mem_image _ h)
 · have r:=u z.there
   rw[Advert.width_there,Playhouse.cart_y] at r
   exact r (Zone.act_mem_image _ h)
lemma cartzone_dim(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):z.base.unit*(z.G.res (hcard Quota)*z.G.res c.x+z.G.res c.y-z.G.res c.s.mu)≤
   (z.cartzone c f).dim:=by
 have q:=z.cart_keeps sale z.v hc hf
 rw[Playhouse.cart_earn] at q
 obtain⟨x,y⟩:=hc.wide rfl
 have n:z.G.Mod (hcard Quota):=Scale.Small.mod
 have a:=z.size_mod (z.width_size z.v x.1)
 have b:=z.size_mod (z.width_size z.v y.1)
 have m:=z.size_mod (z.width_size z.v hc.live.mu)
 rw[cartzone,(z.tapped_cart sale hc hf).dim,←Scale.res_mul n a,←Scale.res_add (n.mul a) b,
  ←Scale.res_sub ((n.mul a).add b) m]
 exact z.le_dim_cable q (((n.mul a).add b).sub m)
omit [z.Starry] in
lemma cartzone_price(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):z.base.height (z.cartzone c f)≤z.G.res (z.cfg.cashBound c)*z.base.unit:=by
 have m:z.G.Mod (z.cfg.cashBound c):=by
  have h:=(z.cart_fit hc hf).cash
  rw[Playhouse.cart_cash] at h
  apply h.mono
  change z.G.Mod StageSize.R.v
  rw[←z.facts.1]
  have q:=z.upper.1
  exact z.size_mod ⟨zero_le_one.trans q,by
   change z.bar≤z.bar^2
   rw[sq]
   exact le_mul_of_one_le_right (zero_le_one.trans q) q⟩
 rw[mul_comm]
 have:z.base.G.Light z.base.primes:=z.cfg.g_small
 exact (z.base.Q.ht_isWeight.image_le ..).trans (z.fee_cable (z.cart_keeps sale z.v hc hf) m)
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.ThroughSlot
section
namespace Production.Panel
variable {z:Production}{S:z.Shape}(p:z.Panel S)
variable {f g:Flyer z.toScenery}{k l:z.U}
open scoped Classical
local instance:Module z.frame.g.𝕜 (p.Sock.prod p.Sock).Sig:=(p.Sock.prod p.Sock).mod
lemma through [DeskTheory.Laws z.theater.P]
   (px:f.Print (z.item k).sku z.tix)(py:g.Print (z.item l).sku z.tix)
   (pr:z.Curtained){m:ℕ}(pos:0< m){a:z.Path}{x y:ℝ}
   (xw:f.span a=x)(yw:g.span a=y)
   (xe:∀i,i≠a→f.span i=0)(ye:∀i,i≠a→ g.span i=0)
   (xt:x≤z.dial.width)(sq:10≤z.n*z.fold)
   (head:x≤Real.log m/z.n)(tail:y+Real.log m/z.n≤z.dial.width+1/z.n):
   z.heardEnt (p.duo k l) (p.zip a a (m•1))=z.heardEnt (p.duo k l) LinearMap.id:=by
 unfold Production.heardEnt
 apply congrArg (· / z.entryUnit)
 refine Eq.trans (Flow.Ctx.ent_inj _ ?_) (Flow.Ctx.ent_inj _ ?_).symm
 · have n:=z.stage.n_pos
   change 0< (z.n:ℝ) at n
   rw[le_div_iff₀' n] at head
   rw[Gate.Dial.width,←add_div,le_div_iff₀' n,mul_add,mul_div_cancel₀ _ n.ne'] at tail
   rw[Gate.Dial.width,le_div_iff₀' n] at xt
   apply p.hear_recover px py pr _ _ pos (fun i h=>⟨xe i h,ye i h⟩)
   · rw[xw]
     linarith only [head,sq]
   rw[xw,yw,←le_sub_iff_add_le]
   exact max_le (by linarith only [xt,sq]) (by linarith only [tail,sq])
 · exact z.call_injective _
end Production.Panel
namespace Run
variable (z:Run)
lemma empty_cube_width(x) (a)(ne:a≠z.here):(z.cube x).width a=0:=by
 rcases z.paths a with ⟨j,rfl⟩|⟨j,rfl⟩
 · rw[Advert.width_in,Playhouse.cube,Playhouse.card_x']
   exact fun e=>ne (congrArg z.stepIn e)
 · by_cases e:j=0
   · subst j
     rw[Advert.width_there,Playhouse.cube,Playhouse.card_y]
   · exact Advert.width_empty _ e
namespace Bench
variable {z:Run}
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
lemma atR.{u,v}{A:Type u}{s:Hy A}(F:A→Type v)
  {I:NSA.Obj.{v}}{x:I}{j:J9}{a:Sample→A}{b:∀i,F (a i)}
  (h:Rep j s a)(k:Rep j x b):
  Rep j (pairH s F x (pi9 (k.type.trans (mHR h F).symm)))
   (fun i=>(⟨a i,b i⟩:Sigma F)):=
 pHR _ _ h k
abbrev BoR:=Σ w:(Σ P:Production,P.Shape),w.1.Panel w.2
lemma rdB.{u,v}{A:Type u}{s:Hy A}{j:J9}
  {a:Sample→A}(h:Rep j s a)(F:A→Type v)(f:∀a,F a)
  {I:NSA.Obj.{v}}(k:Rep j I (fun i=>F (a i))):
  Rep j (readH s F f (pi9 (k.trans (mHR h F).symm))) (fun i=>f (a i)):=
 rHR F f _ h
section
variable {j:J9}{w:Sample→BoR}
 (hw:Rep j (pnT z) w)
include hw
lemma boR:Rep j z.p (fun i=>(w i).1.1)∧Rep j z.String.val (fun i=>(w i).1.2)∧
  Rep j z.Sock.val (fun i=>(w i).2.Sock):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT123 z) ▸ mHR hw (fun t=>t.1.1)
 have a:Rep j (seatT z) (fun i=>(w i).1):= (bkT123 (seatT z) (fun t=>t.1.Panel t.2)
   (I:=mapH (seatT z) (fun t=>t.1.Panel t.2)) z.panel rfl) ▸ mHR hw Sigma.fst
 have h:=Bench.snT123 (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (shT z) a
 have hS:Rep j z.feed.shapes (fun i=>(w i).1.1.Shape):= (shT z) ▸ mHR hp (fun P:Production=>P.Shape)
 exact⟨hp,h,rdB hw (fun t=>t.1.1.Shape) (fun t=>t.2.Sock) hS⟩
end
end Bench
open NSA.Transfer.Prog NSA.Transfer NSA.ShelfModel Filter
open Bench
open scoped Classical
private lemma w16{j:J9}{a:Sample→Production}(h:Rep j z.p a):Rep j z.here (fun i=>(.inl 0:(a i).Path)):=by
 have t:=mHR h (fun P=>P.Pad)
 have r:Rep j (0:z.Pod) (fun i=>(0:(a i).Pad)):=rdB h (fun P=>P.Pad) (fun _=>0) t
 exact rdB (atR (fun P=>P.Pad) h r) (fun t=>t.1.Path) (fun t=>.inl t.2)
  (mHR h (fun P=>P.Path))
section
variable {j:J9}{a:Sample→Production}(h:Rep j z.p a)
 {f:Advert z.toPlayhouse}{F:∀i,Flyer (a i).toScenery}(hf:Rep j f F)
include h hf
set_option maxHeartbeats 170000 in
private lemma w17{b:z.Path}{B:∀i,(a i).Path}(hb:Rep j b B):Rep j (f.width b) (fun i=>(F i).span (B i)):=by
 have u:=atR (fun t=>Flyer t.toScenery) h hf
 have v:=atR (fun t=>t.1.Path) u hb
 exact mHR v (fun t=>t.1.2.span t.2)
end
section
variable {j:J9}{a:Sample→Production}(h:Rep j z.p a)
 {f:Advert z.toPlayhouse}{F:∀i,Flyer (a i).toScenery}(hf:Rep j f F)
include h hf
set_option maxHeartbeats 170000 in
private lemma w22:Tr j (∀i,i≠z.here→f.width i=0)
  (fun i=>∀l,l≠.inl 0→(F i).span l=0):=by
 have b:=z.w16 h
 refine tr_all z.Path (fun i=>(a i).Path) (fun i=>i≠z.here→f.width i=0)
  (fun i l=>l≠.inl 0→(F i).span l=0) b.type ?_
 intro i l y r
 have v':=z.w17 (h.reidx l) (hf.reidx l) r
 exact tr_arrow _ _ _ _ (tr_not _ _ (r.eq_iff (b.reidx l))) (v'.eq_iff (pz _))
set_option maxHeartbeats 240000 in
private lemma fly120
  {k:z.Ticket}{K:∀i,(a i).U}(hk:Rep j k K){x:fixed ℝ}
  (p:f.Print k)(u:f.width z.here=x)(e:∀i,i≠z.here→f.width i=0):
  Rep j x (fun i=>(F i).span (.inl 0))∧
 ∀ᶠ i in NSA.base j,(F i).Print ((a i).item (K i)).sku (a i).tix∧∀b,b≠.inl 0→(F i).span b=0:=by
 have g:=atR (fun t=>Flyer t.toScenery) h hf
 have b:=z.w16 h
 have L:=z.w17 h hf b
 have T:=atR (fun t=>t.1.U) g hk
 have U:=rep_truth (mHR T (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))
 exact⟨u ▸ L,(U.mp p).and ((z.w22 h hf).mp e)⟩
end
local instance {P:Production} {S:P.Shape} (p:P.Panel S):
 Module P.frame.g.𝕜 (p.Sock.prod p.Sock).Sig:=(p.Sock.prod p.Sock).mod
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1350000 in
private lemma q4{j:J9}{a:Sample→BoR}(h:Rep j (pnT z) a)
   {k l:z.Ticket}{K L:∀i,(a i).1.1.U}(hk:Rep j k K)(hl:Rep j l L)
   {m:fixed ℕ}{M:Sample→ℕ}(hm:Rep j m M):
   Tr j (z.heard (z.duet k l) (z.smash z.here (m•1))=
     z.heard (z.duet k l) (Knobs.id (K:=z.feed.knobs) _))
     (fun i=>(a i).1.1.heardEnt ((a i).2.duo (K i) (L i)) ((a i).2.zip (.inl 0) (.inl 0) (M i•1))=
       (a i).1.1.heardEnt ((a i).2.duo (K i) (L i)) LinearMap.id):=by
 obtain⟨p,s,r⟩:=boR h
 have f:Rep j z.feed.f (fun i=>(a i).1.1.frame):=mHR p (fun t=>t.frame)
 have d:Rep j z.Double.val (fun i=>(a i).2.Twin):=by
   apply rdT
   · exact pu9 (pu9 (pu9 models_empty f) r) r
   · rfl
 have v:Rep j (z.duet k l) (fun i=>(a i).2.duo (K i) (L i)):=by
   have u:=poT123 p r
   have x:=rdB (atR (fun t=>t.1.1.U) h hk) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) u
   have y:=rdB (atR (fun t=>t.1.1.U) h hl) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) u
   apply rdT
   · exact pu9 (pu9 (pu9
       (pu9 (pu9 models_empty f) r) r) x) y
   · rfl
 have e:Rep j (Knobs.id (K:=z.feed.knobs) z.Double) (fun i=>(LinearMap.id:(a i).2.Twin.Hom (a i).2.Twin)):=by
   apply rdT
   · exact pu9 (pu9 models_empty f) d
   · rfl
 obtain⟨b,t⟩:=flT z.toPlayhouse p
 have c:=rep_prod t (NF.rep_arch b)
 have o:Rep j (1:z.cfg.intGrid) (fun i=>(1:(a i).1.1.Beam)):=by
   apply rdT
   · exact pu9 models_empty c
   · congr 1
     funext i
     dsimp only
     congr 3 <;> exact Subsingleton.elim _ _
 have n:Rep j (m•(1:z.cfg.intGrid)) (fun i=>M i•(1:(a i).1.1.Beam)):=by
   apply rdT
   · exact pu9 (pu9 (pu9 models_empty c) hm) o
   · rfl
 have w:=rdB (atR (fun t=>t.1.1.1.Path) (atR (fun t=>t.1.1.Beam) h n) (z.w16 p))
   (fun t=>t.1.1.2.Twin.Hom t.1.1.1.2) (fun t=>t.1.1.2.zip (.inl 0) t.2 t.1.2) (viT123 p d s)
 have A:=atR (fun t=>t.1.Ore t.2) (atR (fun t=>t.Shape) p d) v
 exact (mHR (atR (fun t=>t.1.1.2.Hom t.2) (atR (fun t=>t.1.1.Shape) A s) w)
   (fun t=>t.1.1.1.1.heardEnt t.1.1.2 t.2)).eq_iff
   (mHR (atR (fun t=>t.1.1.2.Hom t.2) (atR (fun t=>t.1.1.Shape) A d) e)
   (fun t=>t.1.1.1.1.heardEnt t.1.1.2 t.2))
variable [z.toPlayhouse.OffBook]
lemma masterFits:2*z.master≤z.widthTape:= by
  apply le_trans _ z.tape.1
  rw[le_div_iff₀ zero_lt_two]
  by_contra! h
  have d:StageSize.R.Mod 2:=by
   rw[←one_add_one_eq_two]
   exact (Scale.mod_one _).add (Scale.mod_one _)
  apply Q_gap (by decide:300000000<500000000)
  apply Grow.change _ (QS_cmp _).1
  refine Grow.trans (Grow.of_abs_le ?_) ((d.mul (z.upper.2.1.pow 2)).mul d)
  rw[abs_of_pos (Q_pos _)]
  exact h.le.trans (le_abs_self _)
lemma foldBound123:10≤z.n*z.fold:=by
 rw[z.facts.2.1,z.weather.2.2.1,z.weather.1,inv_pow,←div_eq_mul_inv]
 have e:=Ej_two_le 75
 have p:=zero_lt_two.trans_le e
 apply(le_div_iff₀ (pow_pos p 10)).mpr
 apply le_trans _ (Q_strictMono.monotone (by decide:510000001≤1000000000))
 have h:10≤Ej 75^4:= le_trans (by norm_num:(10:fixed Real)≤2^4) (pow_le_pow_left₀ zero_le_two e 4)
 apply le_trans (mul_le_mul_of_nonneg_right h (pow_pos p 10).le)
 rw[←pow_add]
 by_contra! t
 apply(Ej_trigger 75).2.2
 refine⟨14,?_⟩
 rw[abs_one,mul_one,abs_of_pos (Q_pos _),abs_of_pos p,max_eq_right e]
 exact t.le
variable [PrismAPI]
abbrev clips(x y:(fixed Real)):z.Pool z.Double:= z.duet (z.cubeKey x) (z.cubeKey y)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 1150000 in
lemma head_clear{x y}(hx:z.Size x)(hy:z.Size y){m:(fixed Nat)}(p:0< m)
  (head:x≤z.cfg.logSize m)
  (tail:y+z.cfg.logSize m≤z.widthTape+1/z.n):
  z.heard (z.clips x y) (z.smash z.here (m•1))=
   z.heard (z.clips x y) (Knobs.id (K:=z.feed.knobs) _):=by
 have s:=z.score
 have px:=z.cube_print hx
 have py:=z.cube_print hy
 have pr:=z.curtain
 have xw:=z.cube_width x
 have yw:=z.cube_width y
 have xe:=z.empty_cube_width x
 have ye:=z.empty_cube_width y
 have xt:=hx.2.trans ((le_mul_of_one_le_left (sq_nonneg z.bar) one_le_two).trans z.masterFits)
 have sq:=z.foldBound123
 obtain⟨j,w,h⟩:=er9 (pnT z)
 have a:=(boR h).1
 have u:=mHR a (fun t=>t.U)
 have f:=mHR a (fun t=>Flyer t.toScenery)
 obtain⟨l,_,b⟩:=u.exists_rep (z.cubeKey x)
 obtain⟨i,_,c⟩:=(u.reidx l).exists_rep (z.cubeKey y)
 obtain⟨o,_,d⟩:=((f.reidx l).reidx i).exists_rep (z.cube x)
 obtain⟨q,_,e⟩:=(((f.reidx l).reidx i).reidx o).exists_rep (z.cube y)
 obtain⟨r,M,g⟩:=(rep_std q.stage ℕ).exists_rep m
 have H:=((((h.reidx l).reidx i).reidx o).reidx q).reidx r
 have P:=(boR H).1
 have K:=(((b.reidx i).reidx o).reidx q).reidx r
 have L:=((c.reidx o).reidx q).reidx r
 obtain⟨X,A⟩:=z.fly120 P ((d.reidx q).reidx r) K px xw xe
 obtain⟨Y,B⟩:=z.fly120 P (e.reidx r) L py yw ye
 have D:=(rep_truth (mHR P (fun t=>t.Curtained))).mp pr
 have S:=(rep_truth (mHR P (fun t=>Score t.theater.P t.K0))).mp s
 have N:Rep r.stage z.cfg.n (fun t=>(w (l (i (o (q (r t)))))).1.1.n):=by
  have hs:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHR P (fun t=>t.toScenery))
  rw[Lift.map_eq] at hs
  exact hs
 have n:=phnat (α:=ℝ) N
 have logm:=pd (Lift.rep_map Real.log (phnat g)) n
 have bar:=mHR P (fun t=>t.dial.width)
 apply(z.q4 H K L g).mpr
 filter_upwards [S,A,B,D,(plt (pz _) g).mp p,(ple X bar).mp xt,
  (ple (rep_std _ (10:ℝ)) (pm n (mHR P (fun t=>t.fold)))).mp sq,
  (ple X logm).mp head,(ple (pa Y logm) (pa bar (pd (po _) n))).mp tail] with t a u v b c d e f g
 have:=a.laws
 exact (w (l (i (o (q (r t)))))).2.through u.1 v.1 b c rfl rfl u.2 v.2 d e f g
lemma pair_through{x y}(hx:z.Size x)(hy:z.Size y){m:(fixed Nat)}(p:0< m)
  (head:x≤z.cfg.logSize m)
  (tail:y+z.cfg.logSize m≤z.widthTape+1/z.n):
  z.base.unit*z.G.res x+z.base.unit*z.G.res y≤
   (z.axis x⊔(z.axis y).image (z.motor.slide m)).dim:=by
 have h:=z.feed_duet (z.cubeKey x) (z.cubeKey y)
 have d:=z.size_image h (z.smash z.here (m•1))
 have e:=z.size_image h (Knobs.id (K:=z.feed.knobs) _)
 rw[z.head_clear hx hy p head tail] at d
 have eq:=AlmostEq.trans d (AlmostEq.symm e)
 rw[z.smash_rc,Zone.image_id,duet,z.rc_combine (z.feed_lot _) (z.feed_lot _),Zone.dim_prod] at eq
 apply(add_le_add (z.le_dim_cube hx) (z.le_dim_cube hy)).trans
 exact (Scale.R.eq_iff.mpr eq).ge
end Run
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open Gate Gems FQ
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Amplifier
section
namespace Run
variable (z:Run)
def loud:=z.master*z.n
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma nn120 [z.toPlayhouse.OffBook]:1≤(z.n:fixed ℝ):=by
 rw[z.facts.2.1]
 simpa only [abs_one,abs_of_pos (Q_pos _)] using (Q_large 1000000000).2.abs_lt.le
lemma nl120 [z.toPlayhouse.OffBook]:1≤z.loud:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ z.upper.1) z.nn120
set_option maxHeartbeats 830000 in
open Real in
lemma loud_fits [z.toPlayhouse.OffBook] {w:(fixed Real)}(small:w≤6*z.loud):(Truth (mapH (zipH (z.p) (w)) (fun ρ=>2*exp ρ.2< (2:ℝ)^ρ.1.dial.k))):=by
 have bn:=z.nn120
 have a:6*z.master+2≤z.widthTape:=by
  apply le_trans _ z.tape.1
  rw[le_div_iff₀ zero_lt_two]
  by_contra! e
  have t:StageSize.R.Mod 2:=StageSize.R.mod_std 2
  apply Q_gap (by decide:300000000<500000000)
  apply Grow.change _ (QS_cmp _).1
  refine Grow.trans (Grow.of_abs_le ?_) ((((StageSize.R.mod_std 6).mul (z.upper.2.1.pow 2)).add t).mul t)
  rw[abs_of_pos (Q_pos _)]
  exact e.le.trans (le_abs_self _)
 have l:w+2≤z.widthTape*z.n:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right a (zero_le_one.trans bn))
  rw[add_mul,mul_assoc]
  exact add_le_add small (le_mul_of_one_le_right zero_le_two bn)
 obtain⟨j,P,W,hp,hw⟩:=pair_rep_hy z.p w
 have hn:Rep j z.n (fun i=>(P i).n):=by
  change Rep j (snapshot (sceneOf z.p)).n _
  have k:=Lift.rep_map (fun r:Scenery=>r.dial.n)
   (mHR hp (fun u:Production=>u.toScenery))
  rw[Lift.map_eq] at k
  exact k
 have k:=(ple (pa hw (rep_std j (2:ℝ))) (pm (mHR hp (fun u=>u.dial.width))
  (Lift.rep_map (fun n:ℕ=>(n:ℝ)) hn))).mp l
 apply(rep_truth (mHR (Lift.rep_map₂ Prod.mk hp hw)
  (fun r=>2*exp r.2< (2:ℝ)^r.1.dial.k))).mpr
 filter_upwards [k] with i hi
 have n:0< ((P i).n:ℝ):=(P i).stage.n_pos
 rw[Gate.Dial.width,div_mul_cancel₀ _ n.ne'] at hi
 rw[←log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_exp]
 linarith only [hi,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
namespace Bench
variable {z}(b:z.Bench)
def Tight(w:(fixed Real))(f:z.Via b.R z.String):= Truth (mapH (pairH (zipH b.panX123 w) (fun r=>r.1.1.2.Hom r.1.1.1.1.2) f
  (b.viaX123.trans (mFt b.panX123 w (fun t=>t.1.2.Hom t.1.1.1.2)).symm))
  (fun t=>t.1.1.1.1.2.Tight t.1.1.2 t.1.2 t.2))
private lemma tgR{j:J9}{a:Sample→plT123}{w:fixed ℝ}
  {t:Sample→ℝ}{f:z.Via b.R z.String}{g:∀i,(a i).1.2.Hom (a i).1.1.1.2}
  (h:Rep j b.panX123 a)(ht:Rep j w t)(hg:Rep j f g):
  Tr j (b.Tight w f) (fun i=>(a i).1.1.2.Tight (a i).2 (t i) (g i)):=by
 have k:=pHR (s:=zipH b.panX123 w) (x:=f) (fun r=>r.1.1.2.Hom r.1.1.1.1.2)
  (b.viaX123.trans (mFt b.panX123 w (fun t=>t.1.2.Hom t.1.1.1.2)).symm)
  (Lift.rep_map₂ Prod.mk h ht) hg
 exact rep_truth (mHR k (fun t=>t.1.1.1.1.2.Tight t.1.1.2 t.1.2 t.2))
lemma tight_mono{w u f}(l:w≤u)(h:b.Tight w f):b.Tight u f:=by
 obtain⟨j,x,t,hx,ht⟩:=pair_rep_hy b.panX123 w
 obtain⟨a,y,ha⟩:=(rep_std j ℝ).exists_rep u
 have v:=hx.reidx a
 have d:Rep a.stage (z.feed.Map b.R z.String) (fun i=>(x (a i)).1.2.Hom (x (a i)).1.1.1.2):= b.viaX123.symm ▸ mHR v (fun t=>t.1.2.Hom t.1.1.1.2)
 obtain⟨k,g,hg⟩:=d.exists_rep f
 have p:=v.reidx k
 have q:=(ht.reidx a).reidx k
 have r:=ha.reidx k
 apply(b.tgR p r hg).mpr
 filter_upwards [(ple q r).mp l,(b.tgR p q hg).mp h] with i e u
 exact u.mono e
abbrev Short:=b.Tight z.loud
abbrev Mild:=b.Tight (5*z.loud)
lemma mild{f}(h:b.Short f):b.Mild f:= b.tight_mono (le_mul_of_one_le_left (mul_nonneg (sq_nonneg z.bar) (trop_hnatCast _)) (by norm_num)) h
variable [z.toPlayhouse.OffBook]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 1900000 in
private lemma q2{k g f}(pr:z.Projects b.x (z.lot k) g)(p:Advert.Print f k)
  {a:z.Path}{j:J9}{w:Sample→plT123}(M:Rep j b.panX123 w)
  (H:Rep j (pnT z) (fun i=>(w i).1.1))(U:Rep j b.R.val (fun i=>(w i).1.2))
  (Y:Rep j b.x (fun i=>(w i).2))
  {G:∀i,(w i).1.2.Hom (w i).1.1.2.Sock}(V:Rep j g G)
  {K:∀i,(w i).1.1.1.1.U}(J:Rep j k K)
  {F:∀i,Flyer (w i).1.1.1.1.toScenery}(hf:Rep j f F)
  {A:∀i,(w i).1.1.1.1.Path}(ha:Rep j a A):
  b.Tight ((z.n:fixed ℝ)*(f.width a-z.fold)) ((z.spool a).comp g):=by
 obtain⟨P,S,R⟩:=boR H
 have E:=atR (fun t=>Flyer t.toScenery) P hf
 have Z:=atR (fun t=>t.1.U) E J
 have C:=rep_truth (mHR P (fun t=>t.Curtained))
 have O:=rdB (atR (fun t=>t.1.1.U) H J) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) (poT123 P R)
 have fr:Rep j z.feed.f (fun i=>(w i).1.1.1.1.frame):=mHR P Production.frame
 have B:Tr j (z.Projects b.x (z.lot k) g) (fun i=>FQ.Projects (w i).2 ((w i).1.1.2.lot (K i)) (G i)):=
  tr_readProp _ _ _ _ (pu9 (pu9 (pu9 (pu9 (pu9 (pu9 models_empty fr) U) R) Y) O) V)
 have W:=mHR (atR (fun t=>t.1.Path) E ha) (fun t=>t.1.2.span t.2)
 have n:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHR P (fun t=>t.toScenery))
 rw[Lift.map_eq] at n
 have u:=pm (Lift.rep_map (fun t:ℕ=>(t:ℝ)) n) (ps W (mHR P (fun t=>t.fold)))
 have r:=rdB (atR (fun t=>t.1.1.Path) H ha) (fun t=>t.1.2.Sock.Hom t.1.1.2) (fun t=>t.1.2.spool t.2) (viT123 P R S)
 apply(b.tgR M u (cmP P U R S V r)).mpr
 filter_upwards [B.mp pr,(rep_truth (mHR Z (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))).mp p,C.mp z.curtain] with i m e c
 exact ((w i).1.1.2.released_blend m e c (A i)).range
set_option maxRecDepth 48000 in
set_option maxHeartbeats 1600000 in
lemma short_spool{k g f}(pr:z.Projects b.x (z.lot k) g)
  (p:Advert.Print f k)
  {a}(h:z.Size (f.width a)):
  b.Short ((z.spool a).comp g):=by
 have le:(z.n:(fixed Real))*(f.width a-z.fold)≤z.loud:=by
  rw[mul_comm]
  exact mul_le_mul_of_nonneg_right
   ((sub_le_self _ (by rw[z.weather.2.2.1]; exact pow_nonneg (inv_nonneg.mpr ((zero_le_two.trans (Ej_two_le 75)).trans_eq z.weather.1.symm)) _)).trans h.2)
   (trop_hnatCast _)
 apply b.tight_mono le
 obtain⟨j,w,T⟩:=er9 b.panX123
 have t:Rep j b.panR123 (fun i=>(w i).1):=(bkT123 b.panR123 _ b.x b.poolX123) ▸ mHR T Sigma.fst
 have hw:Rep j (pnT z) (fun i=>(w i).1.1):=(bkT123 (pnT z) _ b.R.val (pnS z)) ▸ mHR t Sigma.fst
 have hu:=snT123 (s:=pnT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pnS z) t
 have hy:=snT123 (s:=b.panR123) (x:=b.x) (fun q=>q.1.1.1.Ore q.2) b.poolX123 T
 have B:=boR hw
 obtain⟨e,G,hg⟩:=(viT123 (R:=b.R) (S:=z.Sock) B.1 hu B.2.2).exists_rep g
 have u:=B.1.reidx e
 obtain⟨n,K,hk⟩:=(mHR u (fun t=>t.U)).exists_rep k
 obtain⟨o,F,hf⟩:=(mHR (u.reidx n) (fun t=>Flyer t.toScenery)).exists_rep f
 obtain⟨r,I,hi⟩:=(mHR ((u.reidx n).reidx o) (fun t=>t.Path)).exists_rep a
 exact b.q2 pr p ((((T.reidx e).reidx n).reidx o).reidx r)
  ((((hw.reidx e).reidx n).reidx o).reidx r) ((((hu.reidx e).reidx n).reidx o).reidx r)
  ((((hy.reidx e).reidx n).reidx o).reidx r) (((hg.reidx n).reidx o).reidx r)
  ((hk.reidx o).reidx r) (hf.reidx r) hi
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private lemma rwD{j:J9}{a:Sample→plT123}
  {f:z.Via b.R z.String}{w:∀i,(a i).1.2.Hom (a i).1.1.1.2}
  (k:Rep j b.panX123 a)(hf:Rep j f w):
  Rep j (b.dye f) (fun i=>(a i).1.1.2.dye (a i).2 (w i)):=by
 have yy:=pHR (s:=b.panX123) (fun q=>q.1.2.Hom q.1.1.1.2) b.viaX123 k hf
 exact rHR (s:=pairH b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX123)
  (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
  (b.swX.trans (mHp b.panX123 (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX123
   (fun q=>q.1.1.2.Swab q.2)).symm) yy
private lemma viS{j:J9}{a:Sample→plT123}{f g:z.Via b.R z.String}
   {F G:∀i,(a i).1.2.Hom (a i).1.1.1.2}(p:Rep j b.panX123 a)(h:Rep j f F)(k:Rep j g G):
   Rep j (f-g) (fun i=>F i-G i):=by
 have r:Rep j b.panR123 (fun i=>(a i).1):= (bkT123 b.panR123 (fun q=>q.1.1.1.Ore q.2) b.x b.poolX123) ▸ mHR p Sigma.fst
 have hr:=snT123 (s:=pnT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pnS z) r
 have v:Rep j (pnT z) (fun i=>(a i).1.1):= (bkT123 (pnT z) (fun q=>q.1.1.Shape) b.R.val (pnS z)) ▸ mHR r Sigma.fst
 have e:Rep j (seatT z) (fun i=>(a i).1.1.1):= (bkT123 (seatT z) (fun t=>t.1.Panel t.2)
     (I:=mapH (seatT z) (fun t=>t.1.Panel t.2)) z.panel rfl) ▸ mHR v Sigma.fst
 have hs:=snT123 (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (shT z) e
 have he:Rep j z.feed.f (fun i=>(a i).1.1.1.1.frame):=mHR (b.prR p) (fun P=>P.frame)
 apply rdT
 · exact pu9 (pu9 (pu9
     (pu9 (pu9 models_empty he) hr) hs) h) k
 · rfl
set_option maxHeartbeats 1550000 in
lemma tight_diff{w f g}(low:w≤5*z.loud)(h:b.Tight w f)(k:b.Tight w g):b.Tight (w+1) (f-g)∧b.dye (f-g)=b.dye f-b.dye g:=by
 have e:=z.nl120
 have t:=z.loud_fits (w:=w+1) (by linarith)
 obtain⟨j,a,u,p,r⟩:=pair_rep_hy b.panX123 w
 have d:Rep j (z.feed.Map b.R z.String) (fun i=>(a i).1.2.Hom (a i).1.1.1.2):= b.viaX123.symm ▸ mHR p (fun q=>q.1.2.Hom q.1.1.1.2)
 obtain⟨m,F,hf⟩:=d.exists_rep f
 obtain⟨l,G,hg⟩:=(d.reidx m).exists_rep g
 have x:=(p.reidx m).reidx l
 have y:=(r.reidx m).reidx l
 have zf:=hf.reidx l
 have ds:=b.viS x zf hg
 have yh:=pa y (po l.stage)
 have room:=(rep_truth (mHR (Lift.rep_map₂ Prod.mk (b.prR x) yh)
   (fun q=>2*Real.exp q.2< (2:ℝ)^q.1.dial.k))).mp t
 apply And.intro
 · apply(b.tgR x yh ds).mpr
   filter_upwards [(b.tgR x y zf).mp h,(b.tgR x y hg).mp k,room] with i hf hg he
   exact ((a (m (l i))).1.1.2.dye_sub hf hg he).1
 · apply((b.rwD x ds).eq_iff (Wire.rep_wsub (b.swR x) (b.rwD x zf) (b.rwD x hg))).mpr
   filter_upwards [(b.tgR x y zf).mp h,(b.tgR x y hg).mp k,room] with i hf hg he
   exact ((a (m (l i))).1.1.2.dye_sub hf hg he).2
variable [PrismAPI]
lemma paint_match(s) {f g}(h:b.Mild f)(k:b.Mild g)
  (e:z.C.act f b.a=z.C.act g b.a):
  b.paint s (b.dye f)=b.paint s (b.dye g):=by
 rw[paint_eq,←(b.tight_diff le_rfl h k).2]
 exact b.dye_soaked s (by simp[ZeroCue,e])
omit [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma rb120.{u,v}{J:J9}{Γ:Type u}{A:Γ→Type v}{f:∀t,A t}
  {e:Prog.Env Γ}{I:NSA.Obj.{v}}{s:Sample→Γ}{T:Sample→Type v}{y:∀i,T i}
  (t:Models J e s)(ti:Rep J I (fun i=>A (s i)))
  (eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (Prog.read Γ A f e I (Prog.fits _ _ _ _ _ _ t ti)) y:=
 (rep_read _ _ _ _ _ _ _ t).trans eq
omit [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma kit120{j:J9}{x:Sample→Production}(h:Rep j z.p x):Rep j z.cfg.kit (fun i=>(x i).kit):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(x i).toScenery):=mHR h (fun t=>t.toScenery)
 change Rep j (snapshot (sceneOf z.p)).kit _
 apply rb120
 · exact pu9 models_empty hs
 · exact NF.rep_kits (flT z.toPlayhouse h).1
 · rfl
omit [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma tab120{j:J9}{x:Sample→Production}(h:Rep j z.p x)
   {A:z.cfg.mat}{M:∀i,Matrix (x i).L (x i).L (x i).K}(ha:Rep j A M):
   Rep j (z.cfg.table A) (fun i=>(x i).kit.table (M i))∧
   Rep j (NF.ht A+2*z.cfg.overhead) (fun i=>rowHt (M i)+2*(x i).kit.surcharge):=by
 obtain⟨k,l⟩:=flT z.toPlayhouse h
 have d:=kit120 (z:=z) h
 constructor
 · apply rdT
   · refine models_assumeProof _ _ _ _ z.cfg.finite.out _ ?_ (pu9 (pu9
       (pu9 (pu9 models_empty k) l) d) ha)
     intro i
     exact inferInstanceAs (Finite (x i).L)
   · rfl
 · have o:Rep j z.cfg.overhead (fun i=>(x i).kit.surcharge):=by
     apply rb120
     · exact pu9 (pu9 models_empty k) d
     · exact rep_std _ ℝ
     · rfl
   exact pa (NF.rep_ht k l l ha) (pm (rep_std j (2:ℝ)) o)
omit [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma q8{I:NSA.Obj.{0}}{f g:I}{j:J9}{a:Sample→Type}{F:∀i,a i}
 (k:Rep j f F)(e:g=f):Rep j g F:=e.symm ▸ k
omit [PrismAPI] in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 34000 in
lemma dye_track{u v A f}(ok:z.cfg.Pass u v A)(h:b.Short f):b.Mild ((z.base.track A).comp f)∧
   b.dye ((z.base.track A).comp f)=b.belt (z.cfg.vert A) (b.dye f):=by
 have lo:z.loud+(NF.ht A+2*z.cfg.overhead)≤5*z.loud:=by
   have d:=ok.covers
   have y:z.cfg.d.Mod (z.cfg.ht A):=by
     have c:=Much.abs_lt d
     rw[abs_one] at c
     have w:=(le_max_left (u+z.cfg.ht A-v) 0).trans (le_abs_self _)
     exact (ok.right.2.add z.cfg.d.mod_one).of_between (z.cfg.ht_nonneg A)
       (by linarith only [w.trans_lt c,ok.left.1])
   have hb {x:fixed ℝ} (hx:z.cfg.d.Mod x):x≤z.bar:=by
     have c:=Much.abs_lt (Grow.trans_much hx z.cfg.gaps_d.2)
     rw[abs_of_pos z.cfg.gaps.2.2.1] at c
     exact (le_abs_self _).trans c.le
   have s:=le_self_pow₀ z.upper.1 (by decide:2≠0)
   have n:=z.nn120
   have f:NF.ht A≤z.loud:=(div_le_iff₀ (zero_lt_one.trans_le n)).mp ((hb y).trans s)
   have g:z.cfg.overhead≤z.loud:=(hb (z.cfg.overhead_mod.2.mono z.cfg.gaps_d.1.le)).trans
     (s.trans (le_mul_of_one_le_right (sq_nonneg _) n))
   linarith only [g,f,z.cfg.overhead_mod.1]
 have t:=z.loud_fits (lo.trans (mul_le_mul_of_nonneg_right (by norm_num)
   (mul_nonneg (sq_nonneg _) (trop_hnatCast _))))
 rw[←z.motor.strut_table ok.ok]
 refine And.imp (b.tight_mono lo) id ?_
 obtain⟨j,w,T⟩:=er9 b.panX123
 have r:Rep j b.panR123 (fun i=>(w i).1):=(bkT123 b.panR123 _ b.x b.poolX123) ▸ mHR T Sigma.fst
 have hw:Rep j (pnT z) (fun i=>(w i).1.1):=(bkT123 (pnT z) _ b.R.val (pnS z)) ▸ mHR r Sigma.fst
 have hu:=snT123 (s:=pnT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pnS z) r
 obtain⟨p,s,_⟩:=boR hw
 obtain⟨k,l⟩:=flT z.toPlayhouse p
 obtain⟨m,M,hm⟩:=(NF.rep_mat k l l).exists_rep A
 obtain⟨o,F,hf⟩:=((viT123 (R:=b.R) (S:=z.String) p hu s).reidx m).exists_rep f
 obtain⟨q,U,hU⟩:=(rep_std o.stage ℝ).exists_rep z.loud
 have P:=((p.reidx m).reidx o).reidx q
 have S:=((s.reidx m).reidx o).reidx q
 have H:=((hw.reidx m).reidx o).reidx q
 have X:=((T.reidx m).reidx o).reidx q
 have K:=(hm.reidx o).reidx q
 have D:=hf.reidx q
 have ro:=((hu.reidx m).reidx o).reidx q
 obtain⟨a,y⟩:=flT z.toPlayhouse P
 have G:=(NF.rep_OK a y y K).mp ok.ok
 obtain⟨B,W⟩:=tab120 (z:=z) P K
 have Z:=rdB (atR (fun t=>t.1.1.Beam) H B)
   (fun t=>t.1.1.2.Hom t.1.1.2) (fun t=>t.1.2.strut t.2) (viT123 P S S)
 have E:=cmP P ro S S D (q8 Z (z.panel_strut (z.cfg.table A)))
 have V:=rep_iconst (NF.rep_Gal a) (NF.rep_mat a y y) K
 have R:=pa hU W
 have C:=(b.tgR X hU D).mp h
 have Y:=(rep_truth (mHR (Lift.rep_map₂ Prod.mk P R)
   (fun q=>2*Real.exp q.2<(2:ℝ)^q.1.dial.k))).mp t
 constructor
 · apply(b.tgR X R E).mpr
   filter_upwards [C,G,Y] with i u v w'
   exact ((w (m (o (q i)))).1.1.2.dye_track u v w').1
 · apply((b.rwD X E).eq_iff (b.blR (b.dyR X V) (b.rwD X D))).mpr
   filter_upwards [C,G,Y] with i u v w'
   exact ((w (m (o (q i)))).1.1.2.dye_track u v w').2
end Bench
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky
section
namespace Run
variable (z:Run)
variable [PrismAPI] [z.toPlayhouse.OffBook]
open NSA.ShelfModel Filter NSA.Transfer Bench
lemma axis_dim{x}(h:z.Size x):(z.axis x).dim=z.base.unit*z.G.res x:=by
 have e:z.cfg.logSize 1=0:=by
  change hlog (hnatCast 1)/(z.cfg.n:fixed ℝ)=0
  rw[hnatCast_one,show hlog 1=0 from ((Lift.rep_map Real.log (po .first)).eq_iff (pz .first)).mpr
   (Eventually.of_forall fun _=>Real.log_one),zero_div]
 have h' :=z.pair_through z.size_zero h (m:=1) (by (try simp only[std_inj,std_lt,std_le]); norm_num) e.ge (by
  rw[e,add_zero]
  exact le_add_of_le_of_nonneg (h.2.trans ((le_mul_of_one_le_left (sq_nonneg z.bar) one_le_two).trans z.masterFits))
   (div_nonneg zero_le_one (trop_hnatCast _)))
 rw[z.dim_zero,Scale.res_zero,mul_zero,zero_add,bot_sup_eq] at h'
 exact le_antisymm (z.dim_ceiling h) (h'.trans (Zone.dim_image_le ..))
lemma into_axis{y}(hy:z.Size y)
  {g:Advert z.toPlayhouse} {k}(t:g.Print k) {a M u}(b:z.Scored M u)
  (c:(Gl z.G.v (g.width a+u/z.n) y)):
  ((z.cable k).image (z.spool a)).image (z.motor.strut M)≤z.axis y:=by
 rw[←sup_eq_left]
 refine (Zone.eq_of_le_of_dim_ge le_sup_left ?_).symm
 rw[z.axis_dim hy]
 exact z.crash_limit hy t b c
lemma axis_strut{x y}(hx:z.Size x)(hy:z.Size y)
  {M u}(b:z.Scored M u)(c:(Gl z.G.v (x+u/z.n) y)):
  (z.axis x).image (z.motor.strut M)≤z.axis y:=
 z.into_axis hy (z.cube_print hx) b (by rw[cube_width]; exact c)
lemma axis_widen{x y}(hx:z.Size x)(hy:z.Size y)
  (c:(Gl z.G.v x y)):z.axis x≤z.axis y:=by
 have h:=z.axis_strut hx hy z.scored_one (by rw[zero_div,add_zero]; exact c)
 rwa [z.motor.strut_one,Zone.image_id] at h
lemma star_on:z.Starry:=by
 refine⟨fun h=>z.axis_dim h,fun hx hy e=>z.axis_widen hx hy e,?_⟩
 intro k f fit t a
 have h:=z.into_axis (y:=f.width a) (g:=f) (k:=k) (fit.nominal a) t (a:=a) z.scored_one
  (by rw[zero_div,add_zero]; exact AlmostLE.refl _)
 rwa [z.motor.strut_one,Zone.image_id] at h
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma strip_fits{x}(h:0≤x∧x≤z.cfg.bar):z.Size x:=by
 change 0≤x∧x≤z.bar at h
 have l:1≤z.bar:=by
  simpa only [abs_one,abs_of_pos z.cfg.gaps.2.2.1] using z.cfg.on_u.2.abs_lt.le
 exact⟨h.1,h.2.trans (le_self_pow₀ l (by decide))⟩
lemma scope_sheet:ScopeLaw (t:=z.sheets) z.motor where
 image_strut b hx hy c:=by
  rw[z.axis_width hx,z.axis_width hy]
  exact z.axis_strut (z.strip_fits hx.strip) (z.strip_fits hy.strip)
   (z.score_guard b) c
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
lemma axis_track{x y}(hx:z.Size x)(hy:z.Size y)
  {A}(ok:z.cfg.OK A)(c:(Gl z.cfg.sharp.v (x+z.cfg.ht A) y)):
  (z.axis x).image (z.base.track A)≤z.axis y:=by
 rw[←z.motor.strut_table ok]
 have b:z.Scored (z.cfg.table A) (NF.ht A+2*z.cfg.overhead):=by
  obtain⟨j,w,h⟩:=er9 (pnT z)
  obtain⟨p,s,_⟩:=boR h
  obtain⟨k,l⟩:=flT z.toPlayhouse p
  obtain⟨m,M,a⟩:=(NF.rep_mat k l l).exists_rep A
  obtain⟨t,b⟩:=tab120 (z:=z) (p.reidx m) a
  apply(rep_truth (mHR (Lift.rep_map₂ Prod.mk (atR (fun q=>q.1.1.Beam) (h.reidx m) t) b)
   (fun q=>q.1.1.2.Budgeted q.1.2 q.2))).mpr
  exact ((NF.rep_OK (k.reidx m) (l.reidx m) (l.reidx m) a).mp ok).mono fun i g=>(w (m i)).2.budgeted_track g
 apply z.axis_strut hx hy b
 rw[add_div]
 change (Gl z.cfg.sharp.v (x+(z.cfg.ht A+2*z.cfg.overhead/z.cfg.n)) y)
 have t:z.cfg.sharp.Tiny (hnatCast z.cfg.n)⁻¹:=by
  intro g
  apply z.cfg.on_n.2
  have a:=z.cfg.bounds.1.abs_lt
  rw[abs_one,abs_of_nonneg (trop_hnatCast _)] at a
  have b:=Grow.mul g (Grow.refl (z.cfg.n:fixed ℝ))
  rw[one_mul,inv_mul_cancel₀ z.cfg.on_n.1.ne'] at b
  exact b.trans (Grow.of_abs_le (by rw[abs_one,abs_of_nonneg (pow_nonneg (trop_hnatCast _) _)];exact one_le_pow₀ a.le))
 apply AlmostLE.trans _ c
 apply AlmostEq.le
 change z.cfg.sharp.Tiny (x+(z.cfg.ht A+2*z.cfg.overhead/z.cfg.n)-(x+z.cfg.ht A))
 rw[←add_assoc,add_sub_cancel_left,div_eq_inv_mul]
 exact t.mul_mod ((z.cfg.sharp.mod_std 2).mul (z.cfg.overhead_mod.2.mono ((z.cfg.ur.trans z.cfg.rG).le.trans z.cfg.sharp_ge)))
lemma axis_pair{x y}(hx:z.Size x)(hy:z.Size y){m:(fixed Nat)}
  (p:0< m)(e:(Geq9 z.G.v (z.cfg.logSize m) x)):
  (z.axis x).dim+(z.axis y).dim≤
   (z.axis x⊔(z.axis y).image (z.base.track (z.cfg.natMat m))).dim:=by
 let w:=min x (z.cfg.logSize m)
 have he:(Geq9 z.G.v w x):=by
  change AlmostEq z.G.v (min x (z.cfg.logSize m)) x
  simpa only [min_self] using AlmostEq.min (AlmostEq.refl x) e
 have hw:z.Size w:=by
  have l:=(z.cfg.ht_nonneg _).trans (z.cfg.ht_natMat m)
  exact⟨le_min hx.1 l,(min_le_left ..).trans hx.2⟩
 have ex:z.axis w=z.axis x:= le_antisymm (z.axis_widen hw hx (AlmostEq.le he)) (z.axis_widen hx hw (AlmostEq.le (AlmostEq.symm he)))
 rw[←ex,z.axis_dim hw,z.axis_dim hy,←z.motor.slide_track]
 exact z.pair_through hw hy p (min_le_right ..) (by
  have g:=Much.abs_lt (show Much z.G.v (z.cfg.logSize m-x) 1 from e)
  rw[abs_one] at g
  have j:3*z.master≤z.widthTape:=by
   apply le_trans _ z.tape.1
   rw[le_div_iff₀ zero_lt_two]
   by_contra! h
   apply Q_gap (by decide:300000000<500000000)
   apply Grow.change _ (QS_cmp _).1
   have d:StageSize.R.Mod 3:=StageSize.R.mod_std 3
   refine Grow.trans (Grow.of_abs_le ?_) ((d.mul (z.upper.2.1.pow 2)).mul (StageSize.R.mod_std 2))
   rw[abs_of_pos (Q_pos _)]
   exact h.le.trans (le_abs_self _)
  have r:1≤z.master:=one_le_pow₀ z.upper.1
  exact le_add_of_le_of_nonneg (by linarith only [j,r,hx.2,hy.2,(le_abs_self _).trans_lt g])
   (div_nonneg zero_le_one (trop_hnatCast _)))
end Run
end
end EllipticRank.Casting
end OAI.NumberTheory
end
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→Gm,AlmostLE→Gl,AlmostEq→Geq9
namespace EllipticRank.Casting
open Gate Gems FQ
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Echo
section
namespace Run
variable (z:Run)
abbrev Note:=z.C.Pin ⊤ z.String
namespace Bench
variable {z}(b:z.Bench)
open scoped Classical in
def read(a:z.Note):z.Via b.R z.String:= if h: ∃f,b.Mild f∧z.C.act f b.a=a then h.choose else 0
lemma read_spec{f}(h:b.Mild f):b.Mild (b.read (z.C.act f b.a))∧z.C.act (b.read (z.C.act f b.a)) b.a=z.C.act f b.a:=
 by
  have ex: ∃g,b.Mild g∧z.C.act g b.a=z.C.act f b.a:=⟨f,h,rfl⟩
  rw[read,dite_eq_left ex]
  exact ex.choose_spec
variable [PrismAPI]
def echo(s:Slot)(a:z.Note):b.Dye s:= b.paint s (b.dye (b.read a))
@[simp]
lemma echo_zero(s):b.echo s 0=0:=by
 rw[echo,paint_zero]
 apply b.dye_soaked
 unfold read; split
 · next h=>exact h.choose_spec.2
 · exact HX.act_zero_map _
lemma echo_mono{s t:Slot}(le:t≤ s) {a a'}
  (h:b.echo s a=b.echo s a'):b.echo t a=b.echo t a' :=
 b.paint_eq.mpr (b.soaked_mono le (b.paint_eq.mp h))
lemma echo_tint_mono{s t:Slot}(le:t≤ s) {a a' A}
  (h:b.echo s a' = b.tint s A (b.echo s a)):
  b.echo t a' = b.tint t A (b.echo t a):=by
 simp only[echo,tint_paint,paint_eq] at h ⊢
 exact b.soaked_mono le h
variable [z.toPlayhouse.OffBook]
lemma echo_spec(s) {f}(h:b.Mild f):b.echo s (z.C.act f b.a)=b.paint s (b.dye f):=
 b.paint_match _ (b.read_spec h).1 h (b.read_spec h).2
lemma echo_diff(s) {f g}(h:b.Short f)(k:b.Short g):b.echo s (z.C.act f b.a-z.C.act g b.a)=
   b.echo s (z.C.act f b.a)-b.echo s (z.C.act g b.a):=by
 obtain⟨d,e⟩:=b.tight_diff (by linarith only [z.nl120]) h k
 rw[←HX.act_sub_map,b.echo_spec _ (b.mild h),b.echo_spec _ (b.mild k),b.echo_spec _ (b.tight_mono (by linarith only [z.nl120]) d),e,map_sub]
lemma echo_track(s) {x y A f}(ok:z.cfg.Pass x y A)(h:b.Short f):b.echo s (z.C.act (z.base.track A) (z.C.act f b.a))=
   b.tint s (z.cfg.vert A) (b.echo s (z.C.act f b.a)):=by
 obtain⟨d,e⟩:=b.dye_track ok h
 rw[←HX.act_comp,b.echo_spec _ (b.mild h),b.echo_spec _ d,e,tint_paint]
end Bench
variable [PrismAPI] [z.toPlayhouse.OffBook]
open Filter
lemma axis_read{x}{a:z.Note}(ha:((z.axis x).contains (a))):
 ∀ᶠ b:z.Bench in atTop,∃g,z.Projects b.x (z.lot (z.cubeKey x)) g∧
   z.C.act (z.pull.comp g) b.a=a:=by
 obtain⟨m,h,rfl⟩:=Zone.mem_image.mp ha
 filter_upwards [Bench.lot h] with b q
 obtain⟨g,pr,e⟩:=q
 exact⟨g,pr,by rw[HX.act_comp,e]⟩
variable {z} in
lemma Bench.short_cube(b:z.Bench) {x g}(hx:z.Size x)
  (pr:z.Projects b.x (z.lot (z.cubeKey x)) g):b.Short (z.pull.comp g):=
 b.short_spool pr (z.cube_print hx) (by rw[z.cube_width]; exact hx)
lemma axis_diff(s) {x}{a a' :z.Note}(hx:z.Size x)(ha:((z.axis x).contains (a)))
  (ha' :((z.axis x).contains (a'))):
 ∀ᶠ b:z.Bench in atTop,b.echo s (a-a')=b.echo s a-b.echo s a':=by
 filter_upwards [z.axis_read ha,z.axis_read ha'] with b f g
 obtain⟨_,f,rfl⟩:=f; obtain⟨_,g,rfl⟩:=g
 exact b.echo_diff _ (b.short_cube hx f) (b.short_cube hx g)
lemma axis_plus(s) {x}{a a' :z.Note}(hx:z.Size x)(ha:((z.axis x).contains (a)))
  (ha' :((z.axis x).contains (a'))):
 ∀ᶠ b:z.Bench in atTop,b.echo s (a+a')=b.echo s a+b.echo s a':=by
 filter_upwards [z.axis_diff s hx (Zone.add_mem _ ha ha') ha'] with b e
 rw[add_sub_cancel_right] at e
 exact (eq_sub_iff_add_eq.mp e).symm
lemma echo_track(s) {x y A}{a:z.Note}(ok:z.cfg.Pass x y A)
  (ha:((z.axis x).contains (a))):
 ∀ᶠ b:z.Bench in atTop,b.echo s (z.C.act (z.base.track A) a)=
   b.tint s (z.cfg.vert A) (b.echo s a):=by
 filter_upwards [z.axis_read ha] with b f
 obtain⟨_,f,rfl⟩:=f
 exact b.echo_track _ ok (b.short_cube (z.width_size z.v ok.left) f)
end Run
end
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter Run.Bench
-- OAI.NumberTheory.EllipticRank.Ambient.Foyer.Autograph
section
variable [PrismAPI]
namespace Playhouse
variable (z:Playhouse) [z.OffBook]
abbrev crank:= (z.gala .high .solo).wheel.comp (z.resonate .high)
structure Poster (t:Souvenirs z):Prop where
 cube (x):t.cube x=z.cubeKey x
 card (s:Slot) (x A):t.card s x A=z.cardKey s x s.mu A
 cart (c f):t.cart c f=z.cartKey c f
 out:t.out=z.crank
open scoped Classical
private abbrev Op120:={P:Production//Nonempty P.U}
private lemma obj120:mapH z.p (fun P=>Nonempty P.U)=std True:=(std_truth _).symm.trans (congrArg std (eq_true z.opened))
private abbrev pp120:Hy Op120:=cutH z.p (fun P=>Nonempty P.U) z.obj120
private def ask120(p:Op120)(f:Flyer p.1.toScenery)(x y:ℝ):p.1.U:=letI:=p.2;p.1.index f x y
section
variable {z:Playhouse} [z.OffBook] {j:J9} {a:Sample→Op120} (h:Rep j z.pp120 a)
include h
private lemma p120:Rep j z.p (fun i=>(a i).1):=
 (cutH_exists _ _ z.obj120).choose_spec ▸ mHR h Subtype.val
private lemma col120:Rep j z.Col (fun i=>(a i).1.Col):=by
 obtain ⟨k,l⟩:=flT z (p120 h)
 change Rep j z.high.branch _
 apply tyT
 · solve_by_elim (maxDepth:=20) only [models_push,models_empty,k,l,rep_readType]
 · rfl
set_option maxHeartbeats 500000 in
private lemma card120 {s:Slot}{x y:fixed ℝ}{c:z.Col}
    {S:Sample→Stamp}{X Y:Sample→ℝ}{C:∀i,(a i).1.Col}
    (b:Rep j s S)(p:Rep j x X)(q:Rep j y Y)(r:Rep j c C):
    Rep j (z.card s x y c) (fun i=>Flyer.single (a i).1.toScenery (S i) (X i) (Y i) (C i)):=by
 have t:=Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (p120 h) b) p) q
 exact rdB (atR (fun u=>u.1.1.1.Col) t r) (fun u=>Flyer u.1.1.1.1.toScenery)
  (fun u=>Flyer.single u.1.1.1.1.toScenery u.1.1.1.2 u.1.1.2 u.1.2 u.2)
  (mHR (p120 h) (fun P=>Flyer P.toScenery))
set_option maxHeartbeats 640000 in
private lemma look120 {f:Advert z}{x y:fixed ℝ}{F:∀i,Flyer (a i).1.toScenery}
    {X Y:Sample→ℝ}(r:Rep j f F)(p:Rep j x X)(q:Rep j y Y):
    Rep j (f.look x y) (fun i=>ask120 (a i) (F i) (X i) (Y i)):=by
 have t:=atR (fun P=>Flyer P.1.toScenery) h r
 exact rdB (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk t p) q) (fun u=>u.1.1.1.1.U)
    (fun u=>ask120 u.1.1.1 u.1.1.2 u.1.2 u.2) (mHR (p120 h) (fun P=>P.U))
end
set_option maxHeartbeats 760000 in
private lemma cu120:∃g:NSA.Arr (fixed ℝ) ((z.showing .high).U),∀x,g x=z.cubeKey x:=by
 obtain ⟨j,a,h⟩:=er9 z.pp120
 obtain ⟨l,s,b⟩:=(rep_std j Stamp).exists_rep (default:Slot)
 obtain ⟨q,c,d⟩:=((col120 h).reidx l).exists_rep (0:z.Col)
 have r:=(h.reidx l).reidx q
 have V:=mHR (p120 r) (fun t=>t.U)
 obtain ⟨g,G⟩:=(rep_arr (rep_std _ ℝ) V).exists_represented
   (fun i x=>ask120 (a (l (q i))) (Flyer.single (a (l (q i))).1.toScenery (s (q i)) x 0 (c i)) x 0)
 refine ⟨g,fun x=>?_⟩
 obtain ⟨m,t,f⟩:=(rep_std q.stage ℝ).exists_rep x
 exact (rep_ieval (rep_std _ ℝ) (V.reidx m) (G.reidx m) f).unique
   (look120 (r.reidx m) (card120 (r.reidx m) ((b.reidx q).reidx m) f (pz _) (d.reidx m)) f (pz _))
private def mu120(s:Stamp):=s.t*s.ell
private def nu120(s:Stamp):=s.t*(s.a⁻¹-s.b⁻¹)
private def self120(s:Stamp):=s.t*nu120 s*Real.log (2/s.ell)
private lemma sl120 {j:J9}{s:Slot}{S:Sample→Stamp}(h:Rep j s S):
    Rep j s.mu (fun i=>mu120 (S i)) ∧ Rep j s.nu (fun i=>nu120 (S i)) ∧
    Rep j s.self (fun i=>self120 (S i)):=by
 have t:=Lift.rep_map Stamp.t h
 have b:=Lift.rep_map Stamp.toBand h
 have e:=Lift.rep_map Band.ell b
 have n:=pm t (ps (pii (Lift.rep_map Band.a b)) (pii (Lift.rep_map Band.b b)))
 exact ⟨pm t e,n,pm (pm t n) (Lift.rep_map Real.log (pd (rep_std _ (2:ℝ)) e))⟩
private def fare120(P:Production)(f:Flyer P.toScenery)(t c d:ℝ):=
 t*nu120 f.s+c*self120 f.s+f.s.t*nu120 f.s*(Sharp.discFactor (f.s.m P.n)*d)
private lemma fr120 {j:J9}{a:Sample→Production}(h:Rep j z.p a)
    {f:Advert z}{F:∀i,Flyer (a i).toScenery}(u:Rep j f F)
    {T C D:Sample→ℝ}(t:Rep j z.tab T)(c:Rep j z.coeff C)(d:Rep j (z.k.rd/2) D):
    Rep j (f.fare z.tab) (fun i=>fare120 (a i) (F i) (T i) (C i) (D i)):=by
 have r:=atR (fun P=>Flyer P.toScenery) h u
 have s:=mHR r (fun x=>x.2.s)
 obtain ⟨_,n,v⟩:=sl120 s
 have b:=mHR r (fun x=>Sharp.discFactor (x.2.s.m x.1.n))
 exact pa (pa (pm t n) (pm c v)) (pm (pm (Lift.rep_map Stamp.t s) n) (pm b d))
private def cd120(p:Op120)(t c d:ℝ)(s:Stamp)(x:ℝ)(a:p.1.Col):p.1.U:=
 let f:=Flyer.single p.1.toScenery s x (mu120 s) a
 ask120 p f (x+mu120 s-mu120 s) (fare120 p.1 f t c d)
set_option maxHeartbeats 1200000 in
private lemma ca120:∃g:NSA.Arr (fixed Stamp) (NSA.Arr (fixed ℝ) (NSA.Arr z.Col (z.showing .high).U)),
    ∀(s:Slot) x A,g s x A=z.cardKey s x s.mu A:=by
 obtain ⟨j,a,T,h,t⟩:=pair_rep_hy z.pp120 z.tab
 obtain ⟨l,C,c⟩:=(rep_std j ℝ).exists_rep z.coeff
 obtain ⟨q,D,d⟩:=(rep_std l.stage ℝ).exists_rep (z.k.rd/2)
 have r:=(h.reidx l).reidx q
 have V:=rep_arr (col120 r) (mHR (p120 r) (fun t=>t.U))
 have W:=rep_arr (rep_std _ ℝ) V
 obtain ⟨g,G⟩:=(rep_arr (rep_std _ Stamp) W).exists_represented
   (fun i=>cd120 (a (l (q i))) (T (l (q i))) (C (q i)) (D i))
 refine ⟨g,fun s x A=>?_⟩
 obtain ⟨o,S,y⟩:=(rep_std q.stage Stamp).exists_rep s
 obtain ⟨i,X,w⟩:=(rep_std o.stage ℝ).exists_rep x
 obtain ⟨m,L,k⟩:=(((col120 r).reidx o).reidx i).exists_rep A
 have a1:=rep_ieval (rep_std _ Stamp) (W.reidx o) (G.reidx o) y
 have a2:=rep_ieval (rep_std _ ℝ) ((V.reidx o).reidx i) (a1.reidx i) w
 have a3:=rep_ieval (k.type) (mHR (p120 (((r.reidx o).reidx i).reidx m)) (fun t=>t.U)) (a2.reidx m) k
 have H:=((r.reidx o).reidx i).reidx m
 have ss:=(y.reidx i).reidx m
 have u:=(sl120 ss).1
 have F:=card120 H ss (w.reidx m) u k
 have N:=z.fr120 (p120 H) F (((((t.reidx l).reidx q).reidx o).reidx i).reidx m)
    ((((c.reidx q).reidx o).reidx i).reidx m) (((d.reidx o).reidx i).reidx m)
 exact a3.unique (look120 H F (ps (pa (w.reidx m) u) u) N)
private def ff120(p:Op120){n:ℕ}(t:p.1.Pad→Fin n)(r:QuoteData)(f:Fin n→p.1.Col):Flyer p.1.toScenery:=
 ⟨fun _=>r.x,r.y,r.s,fun j=>f (t j)⟩
private def ct120(p:Op120)(c:ℝ){n:ℕ}(t:p.1.Pad→Fin n)(r:QuoteData)(f:Fin n→p.1.Col):p.1.U:=
 let x:=ff120 p t r f
 ask120 p x ((∑ j,x.x j)+x.y-mu120 x.s) (x.y*nu120 x.s+c*self120 x.s)
set_option maxHeartbeats 1200000 in
private lemma cart120 {j:J9}{a:Sample→Op120}{n:Sample→ℕ}{T:∀i,(a i).1.Pad→Fin (n i)}
    {r:Quote}{f:z.high.Cart}{R:Sample→QuoteData}{F:∀i,Fin (n i)→(a i).1.Col}
    (p:Rep j z.pp120 a)(b:Rep j (EjN 14) n)(t:Rep j z.ticketNo T)(u:Rep j r R)(h:Rep j f F):
    Rep j (z.cart r f) (fun i=>ff120 (a i) (T i) (R i) (F i)):=by
 have l:Rep j z.Pod (fun i=>(a i).1.Pad):=mHR (p120 p) (fun P=>P.Pad)
 have X:=rep_iconst l (rep_std j ℝ) (Lift.rep_map QuoteData.x u)
 have A:=rep_icomp l (rep_hfin b) (col120 p) h t
 have L:=atR (fun q=>q.Pad→ℝ) (p120 p) X
 have Y:=Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk L (Lift.rep_map QuoteData.y u)) (Lift.rep_map QuoteData.s u)
 exact rdB (atR (fun q=>q.1.1.1.toScenery.Cols) Y A) (fun q=>Flyer q.1.1.1.1.toScenery)
   (fun q=>⟨q.1.1.1.2,q.1.1.2,q.1.2,q.2⟩)
   (mHR (p120 p) (fun P=>Flyer P.toScenery))
set_option maxHeartbeats 1250000 in
private lemma all120:∃g:NSA.Arr Quotes (NSA.Arr z.high.Cart (z.showing .high).U),∀c f,g c f=z.cartKey c f:=by
 obtain ⟨j,a,n,h,b⟩:=pair_rep_hy z.pp120 (EjN 14)
 have P:=p120 h
 have Q:=rep_hfin b
 obtain ⟨l,T,t⟩:=(rep_arr (mHR P (fun p=>p.Pad)) Q).exists_rep z.ticketNo
 obtain ⟨q,C,c⟩:=(rep_std l.stage ℝ).exists_rep z.coeff
 have H:=(h.reidx l).reidx q
 have Y:Rep q.stage z.high.Cart (fun i=>Fin (n (l (q i)))→(a (l (q i))).1.Col):=
    rep_arr ((Q.reidx l).reidx q) (col120 H)
 have U:=mHR (p120 H) (fun p=>p.U)
 have W:=rep_arr Y U
 obtain ⟨g,G⟩:=(rep_arr (rep_std _ QuoteData) W).exists_represented
   (fun i=>ct120 (a (l (q i))) (C i) (T (q i)))
 refine ⟨g,fun r f=>?_⟩
 obtain ⟨o,R,u⟩:=(rep_std q.stage QuoteData).exists_rep r
 obtain ⟨m,F,e⟩:=(Y.reidx o).exists_rep f
 have J:=(H.reidx o).reidx m
 have x:=rep_ieval (rep_std _ QuoteData) (W.reidx o) (G.reidx o) u
 have y:=rep_ieval ((Y.reidx o).reidx m) ((U.reidx o).reidx m) (x.reidx m) e
 have B:=z.cart120 J ((((b.reidx l).reidx q).reidx o).reidx m) (((t.reidx q).reidx o).reidx m) (u.reidx m) e
 have A:=atR (fun P=>Flyer P.toScenery) (p120 J) B
 have v:=mHR A (fun t=>t.2.y)
 obtain ⟨p,n,s⟩:=sl120 (mHR A (fun t=>t.2.s))
 unfold cartKey
 rw [←cart_cash]
 exact y.unique (look120 J B (ps (pa (mHR A (fun t=>∑ j,t.2.x j)) v) p)
    (pa (pm v n) (pm ((c.reidx o).reidx m) s)))
lemma poster:∃t,z.Poster t:=by
 obtain ⟨g,x⟩:=z.cu120
 obtain ⟨h,y⟩:=z.ca120
 obtain ⟨k,w⟩:=z.all120
 exact ⟨⟨g,k,z.crank,h⟩,x,y,w,rfl⟩
variable [Spectrum.WAPI]
lemma imprint(v:View) {s x A}
  (hs:z.Spot s)(hx:z.Size x)(ha:z.Handy A)
  {graph:∀r,(z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))}
  (h:∀r,graph r=(z.gala v r).pairzone s x s.mu A):
  Showpiece.Imprint z v (z.cardKey s x s.mu A) graph where
 sharp:=z.card_sharp v hs hx ha
 solo:=(h _).trans (z.solo_pins v _)
 ear j:=by
  rw[h .big,(h .solo).trans (z.solo_pins v _)]
  exact (z.big_pins v (z.cardKey s x s.mu A) j).le
end Playhouse
namespace CurtainCall
variable [Spectrum.WAPI] {z:Playhouse} [z.OffBook] (d:CurtainCall z)
lemma autograph{t}(p:z.Poster t):d.piece.Signed t where
 sharp v {_} hx:=by rw[p.cube]; exact z.cube_sharp v (z.width_size v hx)
 solo v {_} hx:=by rw[p.cube]; exact d.solo v hx
 chorus:=d.chorus
 ev v {_ _} hs hx:=by
  rw[p.card]
  refine z.imprint v (hs.elim (z.live_spot v) (z.extra_spot v)) (z.width_size v hx) z.handy_one ?_
  exact fun r=>(d.date v r).colored.ev_card hs hx
 br v {_ _} hs ha:=by
  rw[p.card]
  have hs' :=z.live_spot v hs
  refine z.imprint v hs' (z.size_mu hs') (z.cheap_handy v ha) ?_
  exact fun r=>(d.date v r).colored.br_card hs ha
 mask hc hf:=by
  rw[p.cart,p.out,Playhouse.crank,Zone.image_comp]
  erw [Playhouse.resonate_trace]
  exact (d.date .high .solo).colored.cart hc hf
lemma signed: ∃t,d.piece.Signed t:=let ⟨t,p⟩:=z.poster; ⟨t,d.autograph p⟩
end CurtainCall
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.LastSeat
section
namespace Run
variable (z:Run)
open StageSize (rolls)
lemma rolls_size:z.G.Mod rolls∧((Gm z.cfg.d.v 1 ((rolls:(fixed Real))))):=by
 change z.v.level.Mod _∧_
 have e:z.cfg.bar=StageSize.R.v:=z.facts.1
 have g:Q 500000000≤Ej 17:= (Q_strictMono.monotone (show 500000000≤510000000 by decide)).trans
  ((Ej_trigger 17).2.1.symm.le.trans (Ej_trigger 17).1)
 have u:=Grow.base_of_le (show |Q 500000000|≤|Ej 17| by rwa[abs_of_pos (Q_pos _),abs_of_pos (by linarith [Ej_two_le 17]:0<Ej 17)])
 have b:(EjS 17).Mod (Q 500000000):=Grow.change u (EjS_cmp 17).2
 refine ⟨b.mono z.v.range.1,z.cfg.gaps_d.2.trans_grow (.of_abs_le ?_)⟩
 rw[e]
 exact ((QS_cmp 300000000).1.trans_much (Q_gap (show 300000000<500000000 by decide))).abs_lt.le
variable [z.toPlayhouse.OffBook]
lemma wire_cap(X:z.C.Zone z.String):X.dim≤z.G.res rolls*z.base.unit:=by
 rw[z.unit,←Scale.res_mul z.rolls_size.1 z.strings_spec.2.2]
 refine (z.press.vol_bound X).trans ?_
 rw[z.gaugeVol]
 change z.G.res (z.strings*z.widthTape)≤_

 have w:0≤z.widthTape:=(div_nonneg (Q_pos 500000000).le (by norm_num)).trans z.tape.1
 have m:z.G.Mod z.widthTape:=Grow.trans (Grow.of_abs_le (by rw[abs_of_nonneg w,abs_of_pos (show 0<(rolls:fixed ℝ) from Q_pos _)];exact z.tape.2)) z.rolls_size.1
 exact (Scale.res_le_iff (z.strings_spec.2.2.mul m) (z.rolls_size.1.mul z.strings_spec.2.2)).mpr
   (.of_le (by rw[mul_comm];exact mul_le_mul_of_nonneg_right z.tape.2 (zero_le_one.trans z.strings_spec.1)))
lemma roll_pattern:(mapH (z.p) (fun P=>P.dial.k))=logUnit z.cfg.n*rolls:=by
 have n:z.cfg.n=Pitch.n:=z.size.n
 rw[n]
 obtain ⟨j,w,h⟩:=er9 z.p
 exact ((mHR h (fun P=>P.dial.k)).unique (Lift.rep_map Gate.Dial.k (mHR h (fun P=>P.dial)))).trans z.pitch.k
open scoped Classical
private lemma pmul120(x y:fixed ℕ):((2:fixed ℕ)^x)^y=2^(x*y):=by
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 have u:=ppow (ppow (rep_std j (2:ℕ)) h) k
 have v:=ppow (rep_std j (2:ℕ)) (pm h k)
 simp only [pow_mul] at v
 exact u.unique v
private lemma slide120{I:NSA.Obj.{0}}{f g:I}{j:J9}{a:Sample→Type}{F:∀i,a i}
 (k:Rep j f F)(e:g=f):Rep j g F:=e.symm ▸ k
set_option maxHeartbeats 960000 in
lemma roll_end:z.motor.slide (Square.base z.cfg.n^rolls)=0:=by
 rw[Square.base,pmul120,←z.roll_pattern,GridMotor.slide]
 obtain ⟨j,a,h⟩:=er9 (pnT z)
 obtain ⟨p,s,_⟩:=boR h
 have f:Rep j z.feed.f (fun i=>(a i).1.1.frame):=mHR p (fun t=>t.frame)
 obtain ⟨b,t⟩:=flT z.toPlayhouse p
 have c:=rep_prod t (NF.rep_arch b)
 have o:Rep j (1:z.cfg.intGrid) (fun i=>(1:(a i).1.1.Beam)):=by
  apply rdT
  · exact pu9 models_empty c
  · congr 1
    funext i
    dsimp only
    congr 3 <;> exact Subsingleton.elim _ _
 have d:=ppow (rep_std j (2:ℕ)) (mHR p (fun P=>P.dial.k))
 have n:Rep j ((2:fixed ℕ)^mapH z.p (fun P=>P.dial.k)•(1:z.cfg.intGrid))
   (fun i=>(2^(a i).1.1.dial.k:ℕ)•(1:(a i).1.1.Beam)):=by
  apply rdT
  · exact pu9 (pu9 (pu9 models_empty c) d) o
  · rfl
 have V:Rep j (z.feed.Map z.String z.String) (fun i=>(a i).1.2.Hom (a i).1.2):=by
  apply tyT
  · exact pu9 (pu9 (pu9 models_empty f) s) s
  · rfl
 have N:=rdB (atR (fun u=>u.1.1.Beam) h n) (fun u=>u.1.1.2.Hom u.1.1.2)
  (fun u=>u.1.2.strut u.2) V
 have Z:Rep j (0:z.Via z.String z.String) (fun i=>(0:(a i).1.2.Hom (a i).1.2)):=by
  apply rdT
  · exact pu9 (pu9 (pu9 models_empty f) s) s
  · rfl
 simp only [Production.Panel.strut_nil] at N
 exact (slide120 N (z.panel_strut _)).unique Z

private lemma tail120(n b r:ℕ)(p:0<n)(q:1≤r)(h:(n:ℝ)-1≤b*Real.log 2):
  1+Real.log (((2^b:ℕ)^(r-1):ℕ):ℝ)/n≤(↑(b*r:ℕ):ℝ)*Real.log 2/n+1/n:=by
 have y:0<(n:ℝ):=by exact_mod_cast p
 rw[←add_div,le_div_iff₀ y,add_mul,one_mul,div_mul_cancel₀ _ y.ne',Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,Nat.cast_sub q]
 push_cast
 linarith only [h]
set_option maxHeartbeats 940000 in
lemma roll_tail:1+z.cfg.logSize (Square.base z.cfg.n^(rolls-1))≤z.widthTape+1/z.n:=by
 have e:z.widthTape=Pitch.W:=by
  obtain ⟨j,w,h⟩:=er9 z.p
  exact ((mHR h (fun P=>P.dial.width)).unique (Lift.rep_map Gate.Dial.width (mHR h (fun P=>P.dial)))).trans z.pitch.width
 rw[e]
 change 1+hlog ((Square.base z.cfg.n^(rolls-1):fixed ℕ):fixed ℝ)/z.cfg.n≤Pitch.W+1/(z.cfg.n:fixed ℝ)
 rw[show z.cfg.n=Pitch.n from z.size.n]
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy Pitch.n (logUnit Pitch.n)
 obtain ⟨l,R,r⟩:=(rep_std j ℕ).exists_rep rolls
 have x:=h.reidx l
 have y:=k.reidx l
 have u:=phnat (α:=ℝ) x
 have t:=Lift.rep_map Real.log (rep_std l.stage (2:ℝ))
 have d:=ppow (ppow (rep_std l.stage (2:ℕ)) y) (ps r (po _))
 have m:=pd (Lift.rep_map Real.log (phnat d)) u
 have v:=pd (pm (phnat (pm y r)) t) u
 have o:1≤rolls:=by
  have L:1≤(rolls:fixed ℝ):=Pitch.width.1.trans Pitch.offset.2
  exact (hnatCast_le (α:=ℝ)).mp (by simpa only [hnatCast_one] using L)
 apply (ple (pa (po _) m) (pa v (pd (po _) u))).mpr
 filter_upwards [(plt (pz _) x).mp (QN_pos _),(ple (po _) r).mp o,
    (ple (ps u (po _)) (pm (phnat y) t)).mp (Pitch.log_unit Pitch.n).1] with i p q g
 exact tail120 _ _ _ p q g

variable [PrismAPI]
lemma last_slot:(z.axis 1).ker (z.motor.slide (Square.base z.cfg.n^(rolls-1)))= ⊥:=by
 have h1:z.Size 1:=⟨zero_le_one,le_trans (by norm_num: (1:fixed ℝ)≤2) z.master_min⟩
 have p:0<Square.base z.cfg.n^(rolls-1):=by
  obtain ⟨j,a,b,h,k⟩:=pair_rep_hy (Square.base z.cfg.n) (rolls-1)
  exact (plt (pz _) (ppow h k)).mpr (((plt (pz _) h).mp z.cfg.base_pos).mono fun _ e=>pow_pos e _)
 have h:=z.pair_through z.size_zero h1 p
   ((z.cfg.ht_nonneg _).trans (z.cfg.ht_natMat _)) z.roll_tail
 rw[z.dim_zero,bot_sup_eq,Scale.res_zero,mul_zero,zero_add,←z.axis_dim h1] at h
 rw[←Zone.dim_eq_zero]
 refine le_antisymm ?_ (Zone.dim_nonneg _)
 linarith only [h,(z.axis 1).dim_ker_add_image (z.motor.slide (Square.base z.cfg.n^(rolls-1)))]
lemma seat_covers:Canopy z.scope_sheet.action rolls where
 large:=z.rolls_size.2
 mod:=z.rolls_size.1
 zero:=z.roll_end
 last:=by rw[z.axis_width (show z.cfg.Width 1 from ⟨zero_le_one,z.cfg.d.mod_one⟩)];exact z.last_slot
 cap:=z.wire_cap
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.Sections
section
namespace Run
variable (z:Run)
variable [PrismAPI] [z.toPlayhouse.OffBook]
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma widthClamp(x:(fixed Real)):0≤ min z.bar (max 0 x)∧min z.bar (max 0 x)≤z.cfg.bar:=by
 change 0≤ min z.cfg.bar (max 0 x)∧min z.cfg.bar (max 0 x)≤z.cfg.bar
 exact⟨le_min z.cfg.gaps.2.2.1.le (le_max_left ..),min_le_left ..⟩
lemma hem_bound:Hem.Bound z.sheets where
 unit_nonneg:=z.unit_pos.le
 bound x:=by
  change (z.axis _).dim≤z.base.unit*z.G.res z.cfg.bar
  rw[z.axis_dim (z.strip_fits (z.widthClamp x))]
  exact mul_le_mul_of_nonneg_left (by
   change z.cfg.G.res (min z.cfg.bar (max 0 x))≤z.cfg.G.res z.cfg.bar
   have hm:z.cfg.G.Mod z.cfg.bar:=z.cfg.gaps.2.2.2.1.mono (z.cfg.gaps.2.2.2.2.1.trans z.cfg.gaps.2.2.2.2.2).le
   have lo:0≤ min z.cfg.bar (max 0 x):=(z.widthClamp x).1
   exact (Scale.res_le_iff (hm.of_between lo (min_le_left ..)) hm).mpr
    (AlmostLE.of_le (min_le_left ..))) z.unit_pos.le
 dim h:=by rw[z.axis_strip h]; exact z.axis_dim (z.strip_fits h)
 height x:=z.free_axis (z.strip_fits (z.widthClamp x))
 track hx hy ok c:=by
  rw[z.axis_strip hx,z.axis_strip hy]
  exact z.axis_track (z.strip_fits hx) (z.strip_fits hy) ok c
 split hx hy p e:=by
  rw[z.axis_strip hx,z.axis_strip hy]
  exact z.axis_pair (z.strip_fits hx) (z.strip_fits hy) p e
theorem span:z.Span:=by
 let:=z.hem_bound
 exact⟨z.star_on,⟨z.scope_sheet,z.seat_covers⟩,Hem.stub _,Hem.page z.sheets⟩
end Run
end
end EllipticRank.Casting
end OAI.NumberTheory
end
end
open OAI.NumberTheory.RankCircuits.NSA
open WdB121
namespace OAI.NumberTheory
open RankCircuits
noncomputable section
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma wiT (W:Wire):W.G=mapH W (fun w=>w.G):=rfl
lemma suT (z:Run):z.feed.shapes=mapH z.p (fun P=>P.Shape):=by
 obtain ⟨j,a,hp⟩:=exists_rep_hy z.p
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHr hp (fun P=>P.frame)
 have he:Rep j z.feed.shapes (fun i=>(a i).Shape):=by
   apply tTL
   · solve_by_elim only [models_push,models_empty,hf]
   · rfl
 exact payload_inj (he.trans (mHr hp (fun P=>P.Shape)).symm)
set_option maxHeartbeats 1300000 in
lemma poT {z:Run}{j:StJ121}{a:Sample→Production}
   {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}(hp:Rep j z.p a)(hr:Rep j R.val u):
   Rep j (z.Pool R) (fun i=>(a i).Ore (u i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHr hp (fun P=>P.frame)
 apply tTL
 · solve_by_elim (maxDepth:=15) only [models_push,models_empty,hf,hr]
 · rfl
noncomputable abbrev seatT121 (z:Run):=pairH z.p (fun P=>P.Shape) z.String.val (suT z)
noncomputable abbrev ptT (z:Run):=pairH (seatT121 z) (fun q=>q.1.Panel q.2)
 (I:=mapH (seatT121 z) (fun q=>q.1.Panel q.2)) z.panel rfl
lemma paT (z:Run):mapH (ptT z) (fun q=>q.1.1)=z.p:=by
 refine (mHp (seatT121 z) (fun q=>q.1.Panel q.2)
  (I:=mapH (seatT121 z) (fun q=>q.1.Panel q.2)) z.panel rfl (fun q=>q.1)).trans ?_
 exact (mHp z.p (fun P=>P.Shape) z.String.val (suT z) id).trans (mapH_id z.p)
lemma viT {z:Run}{j:StJ121}{a:Sample→Production}
   {R S:z.feed.sig.Wire}{u v:∀ i,(a i).Shape}(hp:Rep j z.p a)
   (hr:Rep j R.val u)(hs:Rep j S.val v):
   Rep j (z.feed.Map R S) (fun i=>(u i).Hom (v i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHr hp (fun P=>P.frame)
 apply tTL
 · exact pM121 (models_push _ _ _ _ _ _ _
     (pM121 models_empty hf) hr) hs
 · rfl
universe uT vT
lemma bkT {A:Type uT}(s:Hy A)(F:A→Type vT)
  {I:NSA.Obj.{vT}}(x:I)(e:I=mapH s F):
  mapH (pairH s F x e) Sigma.fst=s:=
 (pHx s F x e).choose_spec.1
namespace Run.Bench
variable {z:Run}(b:z.Bench)
lemma snT {A:Type uT}{s:Hy A}(F:A→Type vT){I:NSA.Obj.{vT}}{x:I}
  (e:I=mapH s F){j:StJ121}{a:Sample→Sigma F}
  (h:Rep j (pairH s F x e) a):Rep j x (fun i=>(a i).2):=by
 obtain ⟨_,k,c,hc,hx⟩:=(pHx s F x e).choose_spec
 refine hx.trans ?_
 change GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g k c)=
  GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g j a)
 rw [← rep_hy.mp hc,← rep_hy.mp h]
 rfl
noncomputable abbrev getR:=pairH z.p (fun P=>P.Shape) b.R.val (suT z)
lemma poolR:z.Pool b.R=mapH b.getR (fun q=>q.1.Ore q.2):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy b.getR
 have hp:Rep j z.p (fun i=>(a i).1):=
  (bkT z.p (fun P=>P.Shape) b.R.val (suT z)) ▸ mHr h Sigma.fst
 have hr:Rep j b.R.val (fun i=>(a i).2):=
  snT (s:=z.p) (x:=b.R.val) (fun P:Production=>P.Shape) (suT z) h
 exact payload_inj ((poT (R:=b.R) hp hr).trans (mHr h (fun q=>q.1.Ore q.2)).symm)
noncomputable abbrev getX:=pairH b.getR (fun q=>q.1.Ore q.2) b.x b.poolR
lemma pShape (z:Run):z.feed.shapes=
  mapH (ptT z) (fun q=>q.1.1.Shape):=by
 rw [suT,← mHc (ptT z) (fun q=>q.1.1) (fun P:Production=>P.Shape),paT]
noncomputable abbrev panR:=pairH (ptT z) (fun q=>q.1.1.Shape) b.R.val (pShape z)
lemma repR {j:StJ121}{a:Sample→(Σ t:(Σ q:(Σ P:Production,P.Shape),q.1.Panel q.2),t.1.1.Shape)}(h:Rep j b.panR a):
  Rep j b.getR (fun i=>(⟨(a i).1.1.1,(a i).2⟩:Σ P:Production,P.Shape)):=by
 have hp:Rep j (ptT z) (fun i=>(a i).1):=
  (bkT (ptT z) (fun q=>q.1.1.Shape) b.R.val (pShape z)) ▸ mHr h Sigma.fst
 have ha:Rep j z.p (fun i=>(a i).1.1.1):=(paT z) ▸ mHr hp (fun x=>x.1.1)
 exact pHr (fun P:Production=>P.Shape) (suT z) ha
  (snT (s:=ptT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pShape z) h)
lemma poolX:z.Pool b.R=mapH b.panR (fun q=>q.1.1.1.Ore q.2):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy b.panR
 exact b.poolR.trans (payload_inj ((mHr (b.repR h) (fun q=>q.1.Ore q.2)).trans
  (mHr h (fun q=>q.1.1.1.Ore q.2)).symm))
noncomputable abbrev panX:=pairH b.panR (fun q=>q.1.1.1.Ore q.2) b.x b.poolX
lemma viaX:z.feed.Map b.R z.String=
  mapH b.panX (fun q=>q.1.2.Hom q.1.1.1.2):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy b.panR
 have hp:Rep j (ptT z) (fun i=>(a i).1):=
  (bkT (ptT z) (fun q=>q.1.1.Shape) b.R.val (pShape z)) ▸ mHr h Sigma.fst
 have ha:Rep j z.p (fun i=>(a i).1.1.1):=(paT z) ▸ mHr hp (fun x=>x.1.1)
 have hs:Rep j (seatT121 z) (fun i=>(a i).1.1):=
  (bkT (seatT121 z) (fun q=>q.1.Panel q.2)
   (I:=mapH (seatT121 z) (fun q=>q.1.Panel q.2)) z.panel rfl) ▸ mHr hp Sigma.fst
 have hu:=snT (s:=z.p) (x:=b.R.val) (fun P:Production=>P.Shape) (suT z) (b.repR h)
 have hv:=snT (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (suT z) hs
 refine (payload_inj ((viT (R:=b.R) (S:=z.String) ha hu hv).trans
  (mHr h (fun q=>q.2.Hom q.1.1.2)).symm)).trans ?_
 exact (mHp b.panR (fun q=>q.1.1.1.Ore q.2) b.x b.poolX (fun q=>q.2.Hom q.1.1.2)).symm
end Run.Bench
namespace Run
variable (z:Run)
open Filter
variable [PrismAPI] [z.toPlayhouse.OffBook]
namespace Bench
variable {z}(b:z.Bench)
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma swabX:b.Swab.G=mapH b.panX (fun q=>q.1.1.2.Swab q.2):=
 (wiT b.Swab).trans (mHc b.panX (fun q=>StdWire.mk (q.1.1.2.Swab q.2)) StdWire.G)
abbrev plT:=(Σ t:(Σ r:(Σ a:(Σ P:Production,P.Shape),
 a.1.Panel a.2),r.1.1.Shape),t.1.1.1.Ore t.2)
abbrev potT (q:plT):StdWire:=StdWire.mk (q.1.1.2.Swab q.2)
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma swabRep {j:StJ121}{a:Sample→plT}(h:Rep j b.panX a):
 Rep j b.Swab (fun i=>potT (a i)):=mHr h potT
section
variable {W:Wire}(S:Solvent W)
omit [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma rinseTail {j:StJ121}{a:Sample→StdWire}
  {r:∀ i,AddSubgroup (a i).G}{x:∀ i,(a i).G}{c:W}
  (h:Rep j W a)(k:Rep j S r)(m:Rep j c x):
  Tr j (rinse S c) (fun i=>x i∈r i):=by
 let v:=pairH W (fun w=>AddSubgroup w.G) (I:=Solvent W) S rfl
 have hv:=pHr (s:=W) (fun w=>AddSubgroup w.G) (I:=Solvent W) rfl h k
 have he:W.G=mapH v (fun q=>q.1.G):=
  (wiT W).trans (mHp W (fun w=>AddSubgroup w.G) S rfl (fun w=>w.G)).symm
 have hx:=pHr (s:=v) (fun q=>q.1.G) he hv m
 have tr:=rep_truth (mHr hx (fun q=>q.2∈q.1.2))
 exact tr
end
omit [PrismAPI] [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 900000 in
lemma rowX:b.Desks=mapH b.panX (fun q=>q.1.1.1.1.Row q.2):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy b.panR
 have k:=b.repR h
 obtain ⟨u,x,hx⟩:=((poolX b).symm ▸ mHr h (fun q=>q.1.1.1.Ore q.2):
  Rep j (z.Pool b.R) (fun i=>(a i).1.1.1.Ore (a i).2)).exists_rep b.x
 have m:=pHr (s:=b.getR) (fun q=>q.1.Ore q.2) b.poolR (k.reidx u) hx
 have n:=pHr (s:=b.panR) (fun q=>q.1.1.1.Ore q.2) b.poolX (h.reidx u) hx
 exact payload_inj ((mHr m (fun q=>q.1.1.Row q.2)).trans
  (mHr n (fun q=>q.1.1.1.1.Row q.2)).symm)
private noncomputable abbrev panD (d:b.Desks):=
 pairH b.panX (fun q=>q.1.1.1.1.Row q.2) d b.rowX
omit [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 1000000 in
lemma waR {j:StJ121}{a:Sample→plT}
  {d:b.Desks}{u:∀ i,(a i).1.1.1.1.Row (a i).2}{s:Slot}{t:Sample→Stamp}
  {c:b.Swab}{w:∀ i,(potT (a i)).G}(h:Rep j b.panX a)
  (hd:Rep j d u)(hs:Rep j s t)(hc:Rep j c w):
  Tr j (b.wash d s c) (fun i=>w i∈(a i).1.1.2.wash (u i) (t i)):=by
 have hd' :=pHr (s:=b.panX) (fun q=>q.1.1.1.1.Row q.2) b.rowX h hd
 have hm:=Lift.rep_map₂ Prod.mk hd' hs
 have hr:Rep j (b.rinseSet d s) (fun i=>(a i).1.1.2.wash (u i) (t i)):=
  rBy hm (fun q=>AddSubgroup (q.1.1.1.1.2.Swab q.1.1.2)) (fun q=>q.1.1.1.1.2.wash q.1.2 q.2)
   (mHr (b.swabRep h) (fun t=>AddSubgroup t.G))
 exact rinseTail (b.rinseSet d s) (b.swabRep h) hr hc
end Bench
end Run
namespace Run
open Filter
open scoped Classical
variable (z:Run)
lemma cmpM {z:Run}{j:StJ121}{a:Sample→Production}
   {R S T:z.feed.sig.Wire}{u v w:∀ i,(a i).Shape}{f:z.Via R S}{g:z.Via S T}
   {x:∀ i,(u i).Hom (v i)}{y:∀ i,(v i).Hom (w i)}
   (hp:Rep j z.p a)(hr:Rep j R.val u)(hs:Rep j S.val v)(ht:Rep j T.val w)
   (hf:Rep j f x)(hg:Rep j g y):
   Rep j (g.comp f) (fun i=>(y i).comp (x i)):=by
 have he:Rep j z.feed.f (fun i=>(a i).frame):=mHr hp (fun P=>P.frame)
 apply dT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 (pM121 (models_push _ _ _ _ _ _ _
       models_empty he) hr) hs) ht) hg) hf
 · rfl
section
variable {z}{j:StJ121}{w:Sample→Bench.BoR}
 (hw:Rep j (ptT z) w)
include hw
lemma both122:
  Rep j z.pull (fun i=>(w i).2.spool (.inl 0))∧
  Rep j z.push (fun i=>(w i).2.spool (.inr 0)):=by
 obtain ⟨hp,hs,hb⟩:=Bench.boR hw
 have hv:=viT (R:=z.Sock) (S:=z.String) hp hb hs
 have h0:Rep j (0:z.Pod) (fun i=>(0:(w i).1.1.Pad)):=
  rHr (s:=z.p) (fun P:Production=>P.Pad) (fun P=>0) rfl hp
 have h1:=aR (fun P:Production=>P.Pad) hp h0
 have h2:Rep j z.Path (fun i=>(w i).1.1.Path):=mHr hp (fun P:Production=>P.Path)
 have a:Rep j z.here (fun i=>(Sum.inl 0:(w i).1.1.Path)):=
  rBy h1 (fun d=>d.1.Path) (fun d=> .inl d.2) h2
 have b:Rep j z.there (fun i=>(Sum.inr 0:(w i).1.1.Path)):=
  rBy h1 (fun d=>d.1.Path) (fun d=> .inr d.2) h2
 have left:=aR (fun t=>t.1.1.Path) hw a
 have right:=aR (fun t=>t.1.1.Path) hw b
 exact ⟨rBy left (fun d=>d.1.2.Sock.Hom d.1.1.2) (fun d=>d.1.2.spool d.2) hv,
  rBy right (fun d=>d.1.2.Sock.Hom d.1.1.2) (fun d=>d.1.2.spool d.2) hv⟩
end
private lemma here120{j:StJ121}{a:Sample→Production}(h:Rep j z.p a):Rep j z.here (fun i=>(.inl 0:(a i).Path)):=by
 have t:=mHr h (fun P=>P.Pad)
 have r:Rep j (0:z.Pod) (fun i=>(0:(a i).Pad)):=rBy h (fun P=>P.Pad) (fun _=>0) t
 exact rBy (aR (fun P=>P.Pad) h r) (fun t=>t.1.Path) (fun t=>.inl t.2)
  (mHr h (fun P=>P.Path))
section
variable {j:StJ121}{a:Sample→Production}(h:Rep j z.p a)
 {f:Advert z.toPlayhouse}{F:∀i,Flyer (a i).toScenery}(hf:Rep j f F)
include h hf
set_option maxHeartbeats 170000 in
private lemma span120X{b:z.Path}{B:∀i,(a i).Path}(hb:Rep j b B):Rep j (f.width b) (fun i=>(F i).span (B i)):=by
 have u:=aR (fun t=>Flyer t.toScenery) h hf
 have v:=aR (fun t=>t.1.Path) u hb
 exact mHr v (fun t=>t.1.2.span t.2)
set_option maxHeartbeats 170000 in
private lemma empty120:Tr j (∀i,i≠z.here→f.width i=0)
  (fun i=>∀l,l≠.inl 0→(F i).span l=0):=by
 have b:=z.here120 h
 refine tr_all z.Path (fun i=>(a i).Path) (fun i=>i≠z.here→f.width i=0)
  (fun i l=>l≠.inl 0→(F i).span l=0) b.type ?_
 intro i l y r
 have v':=z.span120X (h.reidx l) (hf.reidx l) r
 exact tr_arrow _ _ _ _ (tr_not _ _ (r.eq_iff (b.reidx l))) (v'.eq_iff (pz _))
set_option maxHeartbeats 240000 in
lemma fly120X
  {k:z.Ticket}{K:∀i,(a i).U}(hk:Rep j k K){x:fixed ℝ}
  (p:f.Print k)(u:f.width z.here=x)(e:∀i,i≠z.here→f.width i=0):
  Rep j x (fun i=>(F i).span (.inl 0))∧
 ∀ᶠ i in NSA.base j,(F i).Print ((a i).item (K i)).sku (a i).tix∧∀b,b≠.inl 0→(F i).span b=0:=by
 have g:=aR (fun t=>Flyer t.toScenery) h hf
 have b:=z.here120 h
 have L:=z.span120X h hf b
 have T:=aR (fun t=>t.1.U) g hk
 have U:=rep_truth (mHr T (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))
 exact⟨u ▸ L,(U.mp p).and ((z.empty120 h hf).mp e)⟩
end
end Run
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Mortal
section
namespace Run
variable (z:Run)
open Filter
variable [PrismAPI] [Spectrum.WAPI] [z.toPlayhouse.OffBook]
variable {I:NSA.Obj.{0}} [z.G.Small I] [HFinite I] {s:I→Slot}
namespace Bench
variable {z}(b:z.Bench)
omit [Spectrum.WAPI] in
private lemma fan120 {j:StJ121}{w:Sample→plT}(h:Rep j b.panX w):
  Rep j (ptT z) (fun i=>(w i).1.1)∧Rep j b.R.val (fun i=>(w i).1.2)∧
  Rep j b.x (fun i=>(w i).2):=by
 have a:Rep j b.panR (fun i=>(w i).1):=
   (bkT b.panR (fun q=>q.1.1.1.Ore q.2) b.x b.poolX) ▸ mHr h Sigma.fst
 exact ⟨(bkT (ptT z) (fun q=>q.1.1.Shape) b.R.val (pShape z)) ▸ mHr a Sigma.fst,
   snT (s:=ptT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pShape z) a,
   snT (s:=b.panR) (x:=b.x) (fun q=>q.1.1.1.Ore q.2) b.poolX h⟩
private lemma test120 {j:StJ121}{w:Sample→plT}{u:fixed ℝ}{a:Sample→ℝ}{f:z.Via b.R z.String}
   {g:∀i,(w i).1.2.Hom (w i).1.1.1.2}(k:Rep j b.panX w)(v:Rep j u a)(l:Rep j f g):
   Tr j (b.Tight (z.n*(u-z.fold)) f) (fun i=>(w i).1.1.2.Tight (w i).2
    ((w i).1.1.1.1.n*(a i-(w i).1.1.1.1.fold)) (g i)):=by
 have p:=(boR (b.fan120 k).1).1
 have n:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHr p (fun t=>t.toScenery))
 rw[Lift.map_eq] at n
 have m:=pm (phnat (α:=ℝ) n) (ps v (mHr p (fun t=>t.fold)))
 have r:=aR (fun t=>t.1.1.2.Hom t.1.1.1.1.2) (Lift.rep_map₂ Prod.mk k m) l
 exact rep_truth (mHr r (fun t=>t.1.1.1.1.2.Tight t.1.1.2 t.1.2 t.2))
private lemma sep120{j:StJ121}{T:Sample→Type}{s:NSA.Arr I (fixed Stamp)}
   {S:∀i,T i→Stamp}(k:Rep j I T)(y:Rep j s S):
   Tr j (∀i m,i≠m→(Slot.Apart (s i) (s m)))
    (fun i=>Pairwise fun u v=>(S i u).b≤(S i v).a∨(S i v).b≤(S i u).a):=by
 apply tr_all _ _ _ _ k
 intro x r X h
 apply tr_all _ _ _ _ (k.reidx r)
 intro l q L u
 have t:=(k.reidx r).reidx q
 have w:=(y.reidx r).reidx q
 have a:=Lift.rep_map Stamp.toBand (rep_ieval t (rep_std _ Stamp) w (h.reidx q))
 have b:=Lift.rep_map Stamp.toBand (rep_ieval t (rep_std _ Stamp) w u)
 exact tr_arrow _ _ _ _ (tr_not _ _ ((h.reidx q).eq_iff u)) (tr_or _ _ _ _
  (ple (Lift.rep_map Band.b a) (Lift.rep_map Band.a b))
  (ple (Lift.rep_map Band.b b) (Lift.rep_map Band.a a)))
private lemma sum120{j:StJ121}{T:Sample→Type}{s:NSA.Arr I (fixed Stamp)}
   {S:∀i,T i→Stamp}(k:Rep j I T)(y:Rep j s S)(f:∀i,Finite (T i)):
   Rep j (hsum (fun i=>Slot.mu (s i)))
    (fun i=>letI:=f i;letI:=Fintype.ofFinite (T i);∑a,(S i a).t*(S i a).ell):=by
 have a:=rep_heval k (HMeasure.rep_count k (HFinset.rep_allS k (inferInstance:HFinite I).out f))
    (fun i=>Slot.mu (s i)) (fun i a=>(S i a).t*(S i a).ell) (by
     intro a r X h
     have b:=rep_ieval (k.reidx r) (rep_std _ Stamp) (y.reidx r) h
     exact pm (Lift.rep_map Stamp.t b) (Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand b)))
 simpa only [FMeasure.eval_count] using! a
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 24000 in
lemma washed{u d f}(ls:Legal s)
  (spot:∀i,z.Spot (s i))
  (sep:∀i j,i≠j→(s i).Apart (s j))
  (reach:u≤hsum (fun i=>(s i).mu))
  (h:b.Tight (z.n*(u-z.fold)) f)
  (w:∀i,b.wash d (s i) (b.dye f)):
  b.listen d f≤z.strings*(1/z.n):=by
 have c:=z.curtain
 have t:=z.score
 have th i:=(spot i).1.trans z.master_mem
 have sm:(hcard I:(fixed Real))≤z.fader:=by
  have v:z.v.level.Mod (hcard I):=Scale.Small.mod (G:=z.G)
  rw[z.weather.1]
  exact (K36.cap (Grow.change (v.mono z.v.range.2) (EjS_cmp _).1) (Ej_gap (by decide:50<75))
    (zero_lt_two.trans_le (Ej_two_le _))).le
 letI:Testable I:=Scale.Small.testable z.G I
 obtain⟨s,rfl⟩:=ls.internal
 obtain ⟨j,a,T,g,k⟩:=pair_rep_hy b.panX I
 obtain ⟨l,S,y⟩:=(rep_arr k (rep_std _ Stamp)).exists_rep s
 obtain ⟨m,U,r⟩:=(rep_std l.stage ℝ).exists_rep u
 have G:=(g.reidx l).reidx m
 have dr:Rep m.stage b.Desks (fun i=>(a (l (m i))).1.1.1.1.Row (a (l (m i))).2):=
  b.rowX.symm ▸ mHr G (fun q=>q.1.1.1.1.Row q.2)
 obtain ⟨n,D,o⟩:=dr.exists_rep d
 have fr:Rep n.stage (z.feed.Map b.R z.String) (fun i=>(a (l (m (n i)))).1.2.Hom (a (l (m (n i)))).1.1.1.2):=
  b.viaX.symm ▸ mHr (G.reidx n) (fun q=>q.1.2.Hom q.1.1.1.2)
 obtain ⟨b₁,F,p⟩:=fr.exists_rep f
 have M:=(((k.reidx l).reidx m).reidx n).reidx b₁
 obtain ⟨v,_,fi⟩:=reindex_of_eventually ((rep_finite M).mp (inferInstance:HFinite I).out)
 have H:=((G.reidx n).reidx b₁).reidx v
 have R:=((r.reidx n).reidx b₁).reidx v
 have Y:=(((y.reidx m).reidx n).reidx b₁).reidx v
 have K:=M.reidx v
 have O:=(o.reidx b₁).reidx v
 have B:=p.reidx v
 obtain ⟨hw,hr,hx⟩:=b.fan120 H
 obtain ⟨P,J,_⟩:=boR hw
 have C:=(rep_truth (mHr P (fun q=>q.Curtained))).mp c
 have L:=(rep_truth (mHr P (fun q=>Score q.theater.P q.K0))).mp t
 have th₀:=mHr P (fun q=>(q.N:ℝ))
 have A:=(ple (phnat (rep_hcard K)) th₀).mp sm
 have Z:=(b.test120 H R B).mp h
 have E:=(sep120 K Y).mp sep
 have U':=(ple R (sum120 K Y fi)).mp reach
 have V:=(tr_all _ _ (fun i=>Slot.t (s i)≤z.fader)
   (fun i x=>(S (m (n (b₁ (v i)))) x).t ≤ ((a (l (m (n (b₁ (v i)))))).1.1.1.1.N:ℝ)) K
   (fun _ r _ g=>ple (Lift.rep_map Stamp.t (rep_ieval (K.reidx r) (rep_std _ Stamp) (Y.reidx r) g))
    (th₀.reidx r))).mp th
 have dy:=rBy (aR (fun q=>q.1.2.Hom q.1.1.1.2) H B)
  (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
  (b.swabX.symm ▸ mHr H (fun q=>q.1.1.2.Swab q.2))
 have W:=(tr_all _ _ (fun i=>b.wash d (s i) (b.dye f))
   (fun i x=>let t:=a (l (m (n (b₁ (v i)))));t.1.1.2.dye t.2 (F (v i))∈t.1.1.2.wash (D (b₁ (v i))) (S (m (n (b₁ (v i)))) x)) K
   (fun _ r _ g=>b.waR (H.reidx r) (O.reidx r)
    (rep_ieval (K.reidx r) (rep_std _ Stamp) (Y.reidx r) g) (dy.reidx r))).mp w
 have x:=aR (fun q=>q.1.Ore q.2) (aR (fun q=>q.Shape) P hr) hx
 have ll:=aR (fun q=>q.1.1.Row q.2) x O
 have q:=aR (fun q=>q.1.1.1.2.Hom q.2) (aR (fun q=>q.1.1.1.Shape) ll J) B
 have N:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHr P (fun t=>t.toScenery))
 rw[Lift.map_eq] at N
 have S':=phnat (α:=ℝ) (rep_hcard (A:=z.Voices) (mHr hw (fun q=>q.2.T)))
 apply (ple (mHr q (fun t=>t.1.1.1.1.1.tOh t.1.1.1.2 t.1.1.2 t.2)) (pm S' (pd (po _) (phnat N)))).mpr
 filter_upwards [C,L,A,Z,E,U',V,W] with i c t a₁ z₀ e u₀ l₀ w₀
 letI:=t.laws
 letI:=fi i
 letI:=Fintype.ofFinite (T (l (m (n (b₁ (v i))))))
 exact (a (l (m (n (b₁ (v i)))))).1.1.2.washed_out ⟨a₁,l₀,e,u₀⟩ c z₀ w₀

omit [Spectrum.WAPI] in
private lemma record120 {j:StJ121}{w:Sample→plT}{k:z.Ticket}{g:z.Via b.R z.Sock}
   {K:∀i,(w i).1.1.1.1.U}{G:∀i,(w i).1.2.Hom (w i).1.1.2.Sock}
   (h:Rep j b.panX w)(t:Rep j k K)(a:Rep j g G)(p:z.Projects b.x (z.lot k) g):
   ∀ᶠ i in NSA.base j,FQ.Projects (w i).2 ((w i).1.1.2.lot (K i)) (G i):=by
 obtain ⟨H,U,Y⟩:=b.fan120 h
 obtain ⟨P,S,R⟩:=boR H
 have O:=rBy (aR (fun t=>t.1.1.U) H t) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) (poT P R)
 have fr:Rep j z.feed.f (fun i=>(w i).1.1.1.1.frame):=mHr P Production.frame
 have r:Tr j (z.Projects b.x (z.lot k) g) (fun i=>FQ.Projects (w i).2 ((w i).1.1.2.lot (K i)) (G i)):=
  NSA.Transfer.Prog.tr_readProp _ _ _ _ (pu9 (pu9 (pu9 (pu9 (pu9 (pu9 NSA.Transfer.Prog.models_empty fr) U) R) Y) O) a)
 exact r.mp p
private lemma low120(z:Run)[z.toPlayhouse.OffBook]:AlmostLE z.G.v (z.strings*(1/z.n)) 0:=by
 have v:Grow (EjS 50).v z.G.v 1:=Scale.le_def.mp z.v.range.2
 have r:Much z.G.v 1 (Q 510000001):=by
   intro h
   exact (Ej_trigger 50).2.2 (Grow.change h (Grow.change v (EjS_cmp 50).1))
 have w:Much z.G.v 1 (z.n:fixed ℝ):=by
   rw[z.facts.2.1]
   exact Much.trans_grow r (K36.rise (Q_pos _).le (Q_strictMono.monotone (by decide)))
 have m:=Much.mul_bounded (K36.inv w) z.strings_spec.2.2
 change Much _ (max (_-0) 0) 1
 rw[sub_zero,one_div,max_eq_left (mul_nonneg (zero_le_one.trans z.strings_spec.1) (inv_nonneg.mpr (trop_hnatCast _))),mul_comm]
 exact m
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 18000 in
lemma kill_cube{u g}(hu:z.Size u)(ls:Legal s)
  (spot:∀i,z.Spot (s i))
  (sep:∀i j,i≠j→(s i).Apart (s j))
  (reach:u≤hsum (fun i=>(s i).mu))
  (pr:z.Projects b.x (z.lot (z.cubeKey u)) g)
  (wash:∀ᶠ d in b.rows,∀i,b.wash d (s i) (b.dye (z.pull.comp g))):
  z.C.act (z.pull.comp g) b.a=0:=by
 obtain⟨d,l,w⟩:=(b.late.and wash).exists
 suffices away:b.listen d (z.pull.comp g)≤z.strings*(1/z.n) from
  b.reflect l _ ((AlmostLE.of_le away).trans (low120 z))
 refine b.washed ls spot sep reach ?_ w
 have h:=z.cube_print hu
 have e:=z.cube_width u
 have c:=z.curtain
 obtain ⟨j,a,k⟩:=exists_rep_hy b.panX
 obtain ⟨hw,hr,_⟩:=b.fan120 k
 obtain ⟨P,_,S⟩:=boR hw
 obtain ⟨i,G,t⟩:=(viT (R:=b.R) (S:=z.Sock) P hr S).exists_rep g
 obtain ⟨o,K,l⟩:=(mHr (P.reidx i) (fun t=>t.U)).exists_rep (z.cubeKey u)
 obtain ⟨v,F,m⟩:=(mHr ((P.reidx i).reidx o) (fun t=>Flyer t.toScenery)).exists_rep (z.cube u)
 have M:=((k.reidx i).reidx o).reidx v
 obtain ⟨H,U,_⟩:=b.fan120 M
 obtain ⟨p,s,r⟩:=boR H
 have J:=l.reidx v
 have D:=(t.reidx o).reidx v
 have A:=b.record120 M J D pr
 have B:=(rep_truth (mHr p (fun P=>P.Curtained))).mp c
 obtain ⟨R,T⟩:=z.fly120X p m J h e (z.empty_cube_width _)
 apply (b.test120 M R (cmpM p U r s D (both122 H).1)).mpr
 filter_upwards [A,B,T] with j a₀ b₀ t₀
 exact ((a (i (o (v j)))).1.1.2.released_blend a₀ t₀.1 b₀ (.inl 0)).range

end Bench
lemma detect{t}{a:z.Note}(spot:z.Spot t)
   (ha:((z.axis t.mu).contains (a)))
   (quiet:∀ᶠ b:z.Bench in atTop,b.echo t a=0):a=0:=by
 have hx:=z.size_mu spot
 obtain⟨b,⟨g,pr,rfl⟩,q⟩:=((z.axis_read ha).and quiet).exists
 rw[b.echo_spec _ (b.mild (b.short_cube hx pr)),b.paint_zero,b.soaked_iff] at q
 apply b.kill_cube hx (s:=fun _:fixed Unit=>t) (by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) (fun _=>spot) _ _ pr
 · exact q.mono (fun _ h _=>h)
 · intro i j h
   obtain ⟨_,_,_,a,b⟩:=pair_rep_hy i j
   exact (h ((a.eq_iff b).mpr (Eventually.of_forall fun _=>Subsingleton.elim _ _))).elim
 · obtain ⟨J,T,H⟩:=exists_rep_hy t
   have M:=rep_std J Unit
   have K:=rep_iconst M (rep_std _ Stamp) H
   have R:=Bench.sum120 M K (fun _=>inferInstance)
   simp only[iconst_apply] at R
   apply (ple (pm (Lift.rep_map Stamp.t H) (Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand H))) R).mpr
   exact Eventually.of_forall fun _=>by simp
lemma detect_eq{t}{a a' :z.Note}(spot:z.Spot t)
  (ha:((z.axis t.mu).contains (a)))(ha' :((z.axis t.mu).contains (a')))
  (quiet:∀ᶠ b:z.Bench in atTop,b.echo t a=b.echo t a'):a=a':=by
 apply sub_eq_zero.mp
 apply z.detect spot (Zone.sub_mem _ ha ha')
 filter_upwards [quiet,z.axis_diff t (z.size_mu spot) ha ha'] with b e h
 exact h.trans (sub_eq_zero.mpr e)
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Playback
section
namespace Run
variable (z:Run)
open Filter
variable [PrismAPI] [z.toPlayhouse.OffBook]
namespace Bench
variable {z}(b:z.Bench)
private lemma branch120 {z:Run}{j:StJ121}{a:Sample→Production}(h:Rep j z.p a):
  Rep j z.Col (fun i=>(a i).Col):=by
 obtain ⟨f,t⟩:=flT z.toPlayhouse h
 exact rep_arr (NF.rep_Gal f) (NF.rep_mat f t t)
private lemma readD120 {j:StJ121}{a:Sample→plT}
  {f:z.Via b.R z.String}{w:∀ i,(a i).1.2.Hom (a i).1.1.1.2}
  (k:Rep j b.panX a)(hf:Rep j f w):
  Rep j (b.dye f) (fun i=>(a i).1.1.2.dye (a i).2 (w i)):=by
 have yy:=pHr (s:=b.panX) (fun q=>q.1.2.Hom q.1.1.1.2) b.viaX k hf
 exact rHr (s:=pairH b.panX (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX)
  (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
  (b.swabX.trans (mHp b.panX (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX
   (fun q=>q.1.1.2.Swab q.2)).symm) yy

private lemma beltR120 {j:StJ121}{a:Sample→plT}
  {A:z.Col}{U:∀ i,(a i).1.1.1.1.Col}{c:b.Swab}{x:∀ i,(potT (a i)).G}
  (k:Rep j b.panX a)(ha:Rep j A U)(h:Rep j c x):
  Rep j (b.belt A c) (fun i=>(a i).1.1.2.belt (U i) (x i)):=by
 have l:=aR (fun t=>t.1.1.1.1.Col) k ha
 have v:=aR (fun t=>t.1.1.1.2.Swab t.1.2) l h
 exact rBy v (fun t=>t.1.1.1.1.2.Swab t.1.1.2)
  (fun t=>t.1.1.1.1.2.belt t.1.2 t.2) h.type
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
private lemma subR120 {j:StJ121}{a:Sample→plT}(M:Rep j b.panX a)
 {x y:b.Swab}{u v:∀ i,(a i).1.1.2.Swab (a i).2}(h:Rep j x u)(k:Rep j y v):
 Rep j (x-y) (fun i=>u i-v i):=Wire.rep_wsub (b.swabRep M) h k
set_option maxHeartbeats 420000 in
set_option maxRecDepth 16000 in
private lemma single120 {z:Run}{s:Slot}{u v:fixed ℝ}{A:z.Col}{k:z.Ticket}
 (stamp:(z.card s u v A).Print k)
 {j:StJ121}{p:Sample→Production}{K:∀i,(p i).U}
 {T:Sample→Stamp}{x y:Sample→ℝ}{a:∀i,(p i).Col}
 (P:Rep j z.p p)(J:Rep j k K)
 (t:Rep j s T)(r:Rep j u x)(q:Rep j v y)(c:Rep j A a):
 ∀ᶠ i in NSA.base j, (Flyer.single (p i).toScenery (T i) (x i) (y i) (a i)).Print ((p i).item (K i)).sku (p i).tix:=by
 have B:=Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk P t) r) q
 have ef:=rBy (aR (fun u=>u.1.1.1.Col) B c) (fun u=>Flyer u.1.1.1.1.toScenery)
  (fun u=>Flyer.single u.1.1.1.1.toScenery u.1.1.1.2 u.1.1.2 u.1.2 u.2)
  (mHr P (fun P=>Flyer P.toScenery))
 have E:=aR (fun t=>Flyer t.toScenery) P ef
 have Z:=aR (fun t=>t.1.U) E J
 have R:=rep_truth (mHr Z (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))
 exact R.mp stamp
set_option maxHeartbeats 380000 in
private lemma att120 {j:StJ121}{w:Sample→plT}{d:b.Desks}
 {D:∀i,(w i).1.1.1.1.Row (w i).2}(l:b.Late d)(M:Rep j b.panX w)(L:Rep j d D):
 ∀ᶠ i in NSA.base j,(w i).1.1.1.1.Attends (w i).2 (D i):=by
 obtain ⟨H,U,Y⟩:=b.fan120 M
 have P:=(boR H).1
 have r:=pHr (s:=z.p) (x:=b.R.val) (fun P=>P.Shape) (shap9 z) P U
 have X:=pHr (s:=b.sr9b) (x:=b.x) (fun t=>t.1.Ore t.2) b.or9 r Y
 have F:=pHr (s:=b.tab9) (x:=d) (fun t=>t.1.1.Row t.2) rfl X L
 exact (rep_truth (mHr F (fun t=>t.1.1.1.Attends t.1.2 t.2))).mp (b.carries l)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 680000 in
private lemma sample120 (w:plT)(s:Stamp)(x y:ℝ)(a:w.1.1.1.1.Col)
 (g:w.1.2.Hom w.1.1.2.Sock)(k:w.1.1.1.1.U)(d:w.1.1.1.1.Row w.2)
 (p:FQ.Projects w.2 (w.1.1.2.lot k) g)
 (e:(Flyer.single w.1.1.1.1.toScenery s x y a).Print (w.1.1.1.1.item k).sku w.1.1.1.1.tix)
 (f:w.1.1.1.1.Curtained)(h:w.1.1.1.1.Attends w.2 d):
 w.1.1.2.dye w.2 ((w.1.1.2.spool (.inr 0)).comp g) -
  w.1.1.2.belt a (w.1.1.2.dye w.2 ((w.1.1.2.spool (.inl 0)).comp g)) ∈ w.1.1.2.wash d s:=
 w.1.1.2.groove w.2 p e f h
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 2048 in
private lemma play120 {k:z.Ticket}{s:Slot}{u v:fixed ℝ}{A:z.Col}{g:z.Via b.R z.Sock}
  (pr:z.Projects b.x (z.lot k) g)
  (stamp:(z.card s u v A).Print k)
  {d}(l:b.Late d){j:StJ121}{w:Sample→plT}{G:∀i,(w i).1.2.Hom (w i).1.1.2.Sock}
  {D:∀i,(w i).1.1.1.1.Row (w i).2}{K:∀i,(w i).1.1.1.1.U}
  {T:Sample→Stamp}{x y:Sample→ℝ}{a:∀i,(w i).1.1.1.1.Col}
  (M:Rep j b.panX w)(V:Rep j g G)(L:Rep j d D)(J:Rep j k K)
  (t:Rep j s T)(r:Rep j u x)(q:Rep j v y)(c:Rep j A a):
  b.wash d s (b.dye (z.push.comp g)-b.belt A (b.dye (z.pull.comp g))):=by
 obtain ⟨H,U,Y⟩:=b.fan120 M
 obtain ⟨P,S,R⟩:=boR H
 have A₀:=single120 stamp P J t r q c
 have C:=(rep_truth (mHr P (fun t=>t.Curtained))).mp z.curtain
 have D₀:=b.att120 l M L
 have T₀:=b.record120 M J V pr
 obtain ⟨pull,push⟩:=both122 H
 have left:=b.readD120 M (cmpM P U R S V push)
 have right:=b.beltR120 M c (b.readD120 M (cmpM P U R S V pull))
 have fin:=b.waR M L t (b.subR120 M left right)
 apply fin.mpr
 filter_upwards [A₀,C,D₀,T₀] with i e f h p
 exact sample120 (w i) (T i) (x i) (y i) (a i) (G i) (K i) (D i) p e f h
end Bench
structure CardSound (s:Slot) (x y:(fixed Real)) (A:z.Col):Prop where
 stamp:z.Spot s
 left:z.Size x
 right:z.Size y
 player:z.Handy A
namespace CardSound
variable {z} {s u v A}(k:z.CardSound s u v A)
lemma code(k:z.CardSound s u v A):(z.card s u v A).Print (z.cardKey s u v A):=
 (z.card_keeps z.v k.stamp k.left k.right k.player).stamp
variable {b:z.Bench}{g:z.Via b.R z.Sock}
 (pr:z.Projects b.x (z.lot (z.cardKey s u v A)) g)
include k pr
lemma short_pull:b.Short (z.pull.comp g):=b.short_spool pr k.code (by simpa only [Advert.width_here,Playhouse.card_x] using k.left)
lemma short_push:b.Short (z.push.comp g):=b.short_spool pr k.code (by simpa only [Advert.width_there,Playhouse.card_y] using k.right)
open Bench
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 48000 in
set_option synthInstance.maxSize 2048 in
lemma wash{d}(l:b.Late d):b.wash d s (b.dye (z.push.comp g)-b.belt A (b.dye (z.pull.comp g))):=by
 obtain ⟨j,w,T⟩:=exists_rep_hy b.panX
 obtain ⟨H,U,_⟩:=b.fan120 T
 obtain ⟨p,_,R⟩:=boR H
 obtain ⟨e,G,hg⟩:=(viT (R:=b.R) (S:=z.Sock) p U R).exists_rep g
 obtain ⟨m,D,hd⟩:=((show Rep j b.Desks _ from b.rowX.symm ▸ mHr T (fun t=>t.1.1.1.1.Row t.2)).reidx e).exists_rep d
 have h:=(p.reidx e).reidx m
 obtain ⟨n,K,hk⟩:=(mHr h (fun t=>t.U)).exists_rep (z.cardKey s u v A)
 obtain ⟨o,S,hs⟩:=(rep_std n.stage Stamp).exists_rep s
 obtain ⟨r,X,a⟩:=(rep_std o.stage ℝ).exists_rep u
 obtain ⟨i,Y,c⟩:=(rep_std r.stage ℝ).exists_rep v
 have P:=(((h.reidx n).reidx o).reidx r).reidx i
 obtain ⟨q,C,d⟩:=(branch120 P).exists_rep A
 have M:=(((((((T.reidx e).reidx m).reidx n).reidx o).reidx r).reidx i).reidx q)
 have V:=((((((hg.reidx m).reidx n).reidx o).reidx r).reidx i).reidx q)
 have L:=(((((hd.reidx n).reidx o).reidx r).reidx i).reidx q)
 have J:=((((hk.reidx o).reidx r).reidx i).reidx q)
 have W:=(((hs.reidx r).reidx i).reidx q)
 exact b.play120 pr k.code l M V L J W ((a.reidx i).reidx q) (c.reidx q) d

lemma echo:b.echo s (z.C.act z.push (z.C.act g b.a))=
   b.tint s A (b.echo s (z.C.act z.pull (z.C.act g b.a))):=by
 rw[←HX.act_comp,←HX.act_comp,b.echo_spec _ (b.mild (k.short_push pr)),b.echo_spec _ (b.mild (k.short_pull pr)),tint_paint,paint_eq,soaked_iff]
 exact b.late.mono (fun _=>k.wash pr)
omit pr in
lemma playback{p:z.C.Pin ⊤ _}(m:((z.pairzone s u v A).contains (p))):
 ∀ᶠ b:z.Bench in atTop,b.echo s p.snd=b.tint s A (b.echo s p.fst):=by
 obtain⟨a,h,rfl⟩:=Zone.mem_image.mp m
 simp only[both,HX.act_pair,Pin.fst_pair,Pin.snd_pair]
 filter_upwards [Bench.lot h] with b t
 obtain⟨g,pr,rfl⟩:=t
 exact k.echo pr
end CardSound
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Foyer.Schedule
section
variable [PrismAPI] [Spectrum.WAPI]
theorem virtuosity(hall:Hall):Virtuosity (fun z=>(Truth (mapH (z) (fun z=>z.Retail)))):=by
 intro z supplies retail
 let:=z.off_book supplies (by
  change Truth (mapH z.p (fun P=>P.toProgram.Retail))
  change Truth (mapH (mapH z.p (fun P=>P.toProgram)) (fun P=>P.Retail)) at retail
  rw[mHc] at retail
  exact retail)
 let d:CurtainCall z:= ⟨fun v r=>Classical.choice ((z.gala v r).engage hall supplies z.nilSale)⟩
 exact⟨d.piece,d.ready,d.signed,d.gauges⟩
theorem schedule(geo:Geo.Goal)(gate:Gate.Audience)(host:Hospitality)
  (fees: ∃K0,10^12≤K0∧Uniform K0)
  (ready:Oracle.Ready)(mill:FQ.Delivery)(hall:Hall):
  Delivered:=
 premiere geo gate host fees ready mill choreography (virtuosity hall)
end
end
end EllipticRank.Casting
end
end OAI.NumberTheory
end
