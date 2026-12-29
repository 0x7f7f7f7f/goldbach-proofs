import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F010
section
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
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Rigging
section
open NumberField WPrism DeskTheory Gate Gems FQ
namespace Scenery
variable (z:Scenery)
abbrev twins:=z.L ⊕ z.L
def join:z.Rod × z.Rod≃+ (z.twins→𝓞 z.K) where
 toFun x:=Sum.elim x.1 x.2
 invFun f:=(f ∘ .inl,f ∘ .inr)
 left_inv _:=rfl
 right_inv f:=by funext i; cases i <;> rfl
 map_add' _ _:=by funext i; cases i <;> rfl
def tandem:z.Rod × z.Rod≃+ z.Tape z.twins:=z.join.trans (z.kit.coord _)
end Scenery
namespace Production.Panel
variable {P:Production}{S:P.Shape}(F:P.Panel S)
abbrev Yarn:=F.Seats→P.Tape P.L
def halyard(a:P.Path):P.BandRead F.Seats P.L F.bull where
 toFun x s:=P.encode (F.music a x s.1 s.2)
 map_zero':=by funext s; exact map_zero P.encode
 map_add' _ _:=by funext s; simp
abbrev twinHorn:=F.bull.prod F.bull
def braces(a:P.Path):P.BandRead F.Seats P.twins F.twinHorn where
 toFun x s:=P.tandem (F.music a x.1 s.1 s.2,F.music a x.2 s.1 s.2)
 map_zero':=by funext s; exact map_zero _
 map_add' _ _:=by funext s; rw[Pi.add_apply,←map_add]; rfl
variable {f:Flyer P.toScenery}{k:P.U}{a:P.Path}
 (h:f.Print (P.item k).sku P.tix)(cover:P.Curtained)
 (empty:∀b,b≠a→f.span b=0)
include h cover empty
lemma recover{R:P.Shape}{x:P.Ore R} {g}
   (m:Projects x (F.lot k) g) {u v}
   (e:F.voiced x ((F.spool a).comp g) u=F.voiced x ((F.spool a).comp g) v):
   P.hear x g u=P.hear x g v:=by
 funext i
 apply F.spool_ext
 intro b
 have E:F.voiced x ((F.spool b).comp g) u=F.voiced x ((F.spool b).comp g) v:=by
   by_cases ha:b=a
   · subst b; exact e
   have r:=(F.released_blend m h cover b).range
   have neg:P.n*(f.span b-P.fold)<0:=mul_neg_of_pos_of_neg P.stage.n_pos (sub_neg.mpr (by rw[empty b ha]; exact P.fold_pos))
   exact ((r u).zero neg).trans ((r v).zero neg).symm
 have H:=congrArg F.record E
 rw[voiced_record,voiced_record] at H
 exact congrFun H i
lemma focus_halyard:P.Focus F.stops (P.n*(f.span a-P.fold)) (P.floor (F.lot k))
   (P.broadcast (F.lot k) (F.halyard a)):=by
 have m:=Projects.refl (F.lot k)
 have b:=F.released_blend m h cover a
 refine⟨?_,fun u s=>b.range u s.1 s.2,fun s=>
  (b.timbre s.1 s.2).by_eq (fun _ _=>congrArg P.encode)⟩
 intro u v e
 apply P.call_injective
 exact F.recover h cover empty m
  (funext fun i=>funext fun j=>P.encode.injective (congrFun e (i,j)))
lemma focus_braces:P.Focus F.stops (P.n*(f.span a-P.fold)) (P.floor (F.duo k k))
     (P.broadcast (F.duo k k) (F.braces a)):=by
 have l:=Projects.fst (F.lot k) (F.lot k)
 have r:=Projects.snd (F.lot k) (F.lot k)
 have b:=F.released_blend l h cover a
 have c:=F.released_blend r h cover a
 constructor
 · intro u v e
   have e' (s):=P.tandem.injective (congrFun e s)
   apply P.call_injective
   funext i
   exact Prod.ext
     (congrFun (F.recover h cover empty l
       (funext fun m=>funext fun n=>congrArg Prod.fst (e' (m,n)))) i)
     (congrFun (F.recover h cover empty r
       (funext fun m=>funext fun n=>congrArg Prod.snd (e' (m,n)))) i)
 · rintro u s ⟨(i|i),j⟩
   · exact b.range u s.1 s.2 (i,j)
   · exact c.range u s.1 s.2 (i,j)
 · intro s
   exact (b.timbre s.1 s.2).by_pair (c.timbre s.1 s.2)
     (fun _ _ e d=>congrArg P.tandem (Prod.ext e d))
end Production.Panel
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open Gate Gems FQ
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.SpectrumKey
section
open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Production
variable {P:Production}{p:Nat.Primes}{A:P.Port p}
 {R S U:P.Shape}{x:P.Ore R}{r:Voice R}
lemma heard_of_comp(f:U.Hom S)(g:R.Hom U){i j:(P.floor x).Ω}
  (h:P.hear x g i=P.hear x g j):
  P.hear x (f.comp g) i=P.hear x (f.comp g) j:=
 funext fun k=>congrArg f (congrFun h k)
lemma Relay.blind(hp:p∈P.primes)
  {u:Voice U}{g:R.Hom U}{mask:P.frame.K.V→Prop}{a:P.frame.Cmd r}
  (e:P.Relay g a (P.frame.blind u mask))
  {v:FinEmb P.K p}(m:mask (P.emb hp v)):
  P.earshot x a v=Test.exact P.scanTime (P.hear x g):=by
 rw[e.heard hp]
 unfold FQ.Frame.blind
 rw[if_pos m,Test.exact_shift,Test.exact_retime,Test.exact_pull,zero_add,mul_comm]
 rw[show ⇑u.cast ∘ u.code ∘ P.hear x g=P.hear x g from funext fun _=>u.cast_code _]
 rfl
namespace Trial
lemma from_exact{I T:Type} [Finite I]
   (D:P.Trial A x T)
   {y:(P.floor x).Ω→T→I→𝓞 P.K}
   {α:Type}{g:(P.floor x).Ω→α}
   (m:Flow.Read.exact P.scanTime g∈D.t)
   (fact:Function.FactorsThrough y g):
   D.val y∈A.sea I D.c:=by
 let:=Fintype.ofFinite I
 refine (P.reads (fun _=>le_rfl) (y · D.seat) D.c.v D.w).mp ?_ _ _ D.mem
 obtain⟨u,rfl⟩:=(Function.factorsThrough_iff y).mp fact
 intro i r _
 rw[Ray.heard]
 simpa only [sub_zero] using! D.att.exact (Test.mem_add.mpr (.inl m))
   ((A.P D.c.v).tone (fun a=>P.kit.coord I (u a D.seat)) r)
   ((P.horn A D.c.v).ray i).label
end Trial
namespace Panel
variable (F:P.Panel S)(D:P.Trial A x F.Seats)
def wave(f:R.Hom S):D.c.Vec P.L:=D.val (fun i j=>F.voiced x f i j.1 j.2)
lemma wave_earth(f):F.wave D f∈A.earth P.L D.c:=D.c.P.blend_O _ _
lemma wave_from{α:Type}{l:(P.floor x).Ω→α}
  (m:Flow.Read.exact P.scanTime l∈D.t)
  {f}(fact:Function.FactorsThrough (P.hear x f) l):
  F.wave D f∈A.sea P.L D.c:=by
 unfold wave voiced
 refine D.from_exact m fun _ _ e=> ?_
 simp only[Function.comp_apply,fact e]
lemma wave_tap(hp:p∈P.primes) {f}
  (s:D.Sees (P.frame.tap r f)):
  F.wave D f∈A.sea P.L D.c:=by
 rw[Trial.Sees,P.tap_heard hp] at s
 exact F.wave_from D (s _ (Test.mem_exact.mpr rfl)) (fun _ _=>id)
lemma wave_mask(hp:p∈P.primes)
  {u:Voice U}{g:R.Hom U}{mask:P.frame.K.V→Prop}{a:P.frame.Cmd r}
  (e:P.Relay g a (P.frame.blind u mask))
  (s:D.Sees a)(m:mask (P.emb hp D.c.v))(f:U.Hom S):
  F.wave D (f.comp g)∈A.sea P.L D.c:=by
 rw[Trial.Sees,e.blind hp m] at s
 exact F.wave_from D (s _ (Test.mem_exact.mpr rfl)) (fun _ _=>heard_of_comp f g)
lemma wave_halyard(g:R.Hom F.Sock) (a):D.val (P.audibleTapes x g (F.halyard a))=
   F.wave D ((F.spool a).comp g):=by
 unfold wave
 refine congrArg D.val (funext fun i=>funext fun j=> ?_)
 exact P.encode.symm_apply_apply _
local instance:Module P.frame.g.𝕜 F.Sock.Sig:=F.Sock.mod
abbrev left(g:R.Hom (F.Sock.prod F.Sock)) (a):=(F.spool a).comp ((LinearMap.fst ..).comp g)
abbrev right(g:R.Hom (F.Sock.prod F.Sock)) (a):=(F.spool a).comp ((LinearMap.snd ..).comp g)
lemma wave_zip(f g:R.Hom S):D.val (fun i j=>Sum.elim (F.voiced x f i j.1 j.2) (F.voiced x g i j.1 j.2))=
     Atlas.zip (F.wave D f) (F.wave D g):=by
 funext i;cases i <;> simp[wave,Trial.val,Atlas.zip,blend_apply]
lemma wave_braces(g:R.Hom (F.Sock.prod F.Sock)) (a):D.val (P.audibleTapes x g (F.braces a))=
   Atlas.zip (F.wave D (F.left g a)) (F.wave D (F.right g a)):=by
 rw[←wave_zip]
 refine congrArg D.val (funext fun i=>funext fun j=> ?_)
 exact (P.kit.coord _).symm_apply_apply _
end Panel
end Production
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
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Mast
section
namespace Run
variable (z:Run)
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open scoped Classical
abbrev BdR:=Σ w:(Σ P:Production,P.Shape),w.1.Panel w.2
lemma dfT.{u,v}{J:StJ121}{Γ:Type u}{A:Γ→Type v}{f:∀ t,A t}
  {e:Prog.Env Γ}{I:NSA.Obj.{v}}{s:Sample→Γ}{T:Sample→Type v}{y:∀ i,T i}
  (t:Models J e s)(ti:Rep J I (fun i=>A (s i)))
  (eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (Prog.read Γ A f e I (Prog.fits _ _ _ _ _ _ t ti)) y:=
 (rep_read _ _ _ _ _ _ _ t).trans eq
lemma vce {z:Run}{j:StJ121}{a:Sample→Production}
   {R:z.feed.sig.Wire}{u:∀ i,(a i).Shape}(hp:Rep j z.p a)(hu:Rep j R.val u):
   Rep j (z.Horn R) (fun i=>FQ.Voice (u i)):=by
 have hf:Rep j z.feed.f (fun i=>(a i).frame):=mHr hp (fun P=>P.frame)
 apply tTL
 · exact pM121 (pM121 models_empty hf) hu
 · rfl
section
variable {z}{j:StJ121}{w:Sample→BdR}
 (hw:Rep j (ptT z) w)
include hw
lemma cbT:
  Rep j z.p (fun i=>(w i).1.1)∧Rep j z.String.val (fun i=>(w i).1.2)∧
  Rep j z.Sock.val (fun i=>(w i).2.Sock):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mHr hw (fun t=>t.1.1)
 have a:Rep j (seatT121 z) (fun i=>(w i).1):=
  (bkT (seatT121 z) (fun t=>t.1.Panel t.2)
   (I:=mapH (seatT121 z) (fun t=>t.1.Panel t.2)) z.panel rfl) ▸ mHr hw Sigma.fst
 have h:=Bench.snT (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (suT z) a
 have hS:Rep j z.feed.shapes (fun i=>(w i).1.1.Shape):=
  (suT z) ▸ mHr hp (fun P:Production=>P.Shape)
 exact ⟨hp,h,rBy hw (fun t=>t.1.1.Shape) (fun t=>t.2.Sock) hS⟩
end
abbrev bulls:=z.Both z.bull z.bull
section
variable {z}{j:StJ121}{w:Sample→BdR}{U:z.feed.sig.Wire}{v:∀i,(w i).1.1.Shape}
 {I:NSA.Obj.{0}}{J:Sample→Type}{r:z.Horn U}{b:∀ i,FQ.Voice (v i)}
 (hw:Rep j (ptT z) w)
 (hv:Rep j U.val v)(hr:Rep j r b)(hi:Rep j I J)
include hw
lemma bull121:Rep j z.bull (fun i=>(w i).2.bull):=by
 obtain ⟨hp,_,ht⟩:=cbT hw
 have h:=vce (R:=z.Sock) hp ht
 have out:=rBy hw (fun t=>FQ.Voice t.2.Sock) (fun t=>t.2.bull) h
 exact out
include hv hr hi
lemma luR:
  Rep j (z.Lineup I r) (fun i=>(w i).1.1.BandRead (w i).2.Seats (J i) (b i)):=by
 have h₁:=aR (fun t=>t.1.1.Shape) hw hv
 have h₂:=aR (fun t=>FQ.Voice t.2) h₁ hr
 have h:=mHr (Lift.rep_map₂ Prod.mk h₂ hi) (fun t=>t.1.1.1.1.1.BandRead t.1.1.1.2.Seats t.2 t.1.2)
 exact h
end
section
variable {z}{j:StJ121}{w:Sample→BdR}(hw:Rep j (ptT z) w)
include hw
lemma pair121:
   Rep j (Knobs.prod (K:=z.feed.knobs) z.Sock z.Sock).val (fun i=>(w i).2.Sock.prod (w i).2.Sock):=by
 obtain ⟨hp,_,hs⟩:=cbT hw
 have h:Rep j z.feed.f (fun i=>(w i).1.1.frame):=mHr hp (fun P=>P.frame)
 apply dT
 · exact pM121 (pM121 (pM121 models_empty h) hs) hs
 · rfl
lemma bulls121:
   Rep j z.bulls (fun i=>(w i).2.twinHorn):=by
 obtain ⟨hp,_,hs⟩:=cbT hw
 have h:Rep j z.feed.f (fun i=>(w i).1.1.frame):=mHr hp (fun P=>P.frame)
 have b:=bull121 hw
 apply dfT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 (pM121 models_empty h) hs) hs) b) b
 · exact vce (R:=(Knobs.prod (K:=z.feed.knobs) z.Sock z.Sock)) hp (pair121 hw)
 · rfl
private lemma twinR120:Rep j z.cfg.twin (fun i=>(w i).1.1.twins):=by
 apply tTL
 · exact pM121 models_empty (Bench.flT z.toPlayhouse (cbT hw).1).2
 · rfl
end
set_option maxHeartbeats 750000 in
def halyard:z.Lineup z.cfg.L z.bull:=WdB120.valH (pnT z) (fun t=>⟨_,t.2.halyard (.inl 0)⟩) (by
 obtain ⟨j,w,h⟩:=exists_rep_hy (ptT z)
 obtain ⟨p,_,r⟩:=cbT h
 have l:Rep j z.cfg.L (fun i=>(w i).1.1.L):=(Bench.flT z.toPlayhouse p).2
 exact payload_inj ((luR h r (bull121 h) l).trans
  (mHr h (fun t=>t.1.1.BandRead t.2.Seats t.1.1.L t.2.bull)).symm))
set_option maxHeartbeats 950000 in
def braces:z.Lineup z.cfg.twin z.bulls:=WdB120.valH (pnT z) (fun t=>⟨_,t.2.braces (.inl 0)⟩) (by
 obtain ⟨j,w,h⟩:=exists_rep_hy (ptT z)
 exact payload_inj ((luR h (pair121 h) (bulls121 h) (twinR120 h)).trans
  (mHr h (fun t=>t.1.1.BandRead t.2.Seats t.1.1.twins t.2.twinHorn)).symm))
variable [PrismAPI] [z.toPlayhouse.OffBook]
abbrev sail(x:(fixed Real)):=z.lot (z.cubeKey x)
abbrev mast:=z.sail z.master
abbrev masts:=z.combine z.mast z.mast
lemma cued_sail{x}(hx:z.Size x):z.Cued (z.sail x) z.bull:=z.horn_on (z.cube_fit hx) (z.cube_print hx)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private lemma foc120{x:fixed ℝ}(hx:z.Size x):
   z.Focus (z.sail x) z.halyard (z.rangeLog x)∧
   z.Focus (z.combine (z.sail x) (z.sail x)) z.braces (z.rangeLog x):=by
 obtain ⟨j,w,h⟩:=exists_rep_hy (ptT z)
 have p:=(cbT h).1
 obtain ⟨l,K,k⟩:=(mHr p (fun P=>P.U)).exists_rep (z.cubeKey x)
 obtain ⟨i,A,a⟩:=(mHr (p.reidx l) (fun P=>Flyer P.toScenery)).exists_rep (z.cube x)
 have H:=(h.reidx l).reidx i
 obtain ⟨P,S,R⟩:=cbT H
 have T:=k.reidx i
 obtain ⟨B,D⟩:=z.fly120X P a T (z.cube_print hx) (z.cube_width x) (z.empty_cube_width x)
 have C:=(rep_truth (mHr P (fun P=>P.Curtained))).mp z.curtain
 have f:Rep i.stage z.feed.f (fun t=>(w (l (i t))).1.1.frame):=mHr P (fun u=>u.frame)
 have L:Rep i.stage z.cfg.L (fun t=>(w (l (i t))).1.1.L):=(Bench.flT z.toPlayhouse P).2
 have N:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHr P (fun t=>t.toScenery))
 rw[Lift.map_eq] at N
 have W:=pm (phnat (α:=ℝ) N) (ps B (mHr P (fun P=>P.fold)))
 have O:=rBy (aR (fun t=>t.1.1.U) H T) (fun t=>t.1.1.1.Ore t.1.2.Sock)
    (fun t=>t.1.2.lot t.2) (poT P R)
 have V:Rep i.stage (z.combine (z.sail x) (z.sail x))
   (fun t=>(w (l (i t))).2.duo (K (i t)) (K (i t))):=by
  apply dT
  · exact pM121 (pM121 (pM121 (pM121 (pM121 models_empty f) R) R) O) O
  · rfl
 constructor
 · have b:=bull121 H
   have m:=luR H R b L
   have g:Rep i.stage z.halyard (fun t=>(w (l (i t))).2.halyard (.inl 0)):=
    rBy H (fun t=>t.1.1.BandRead t.2.Seats t.1.1.L t.2.bull) (fun t=>t.2.halyard (.inl 0)) m
   have h₁:=aR (fun t=>t.1.1.Shape) H R
   have h₂:=aR (fun t=>FQ.Voice t.2) h₁ b
   have h₃:=aR (fun t=>t.1.1.1.1.Ore t.1.2) h₂ O
   have h₄:=aR (fun t=>t.1.1.1.1.1.1.BandRead t.1.1.1.1.2.Seats t.2 t.1.1.2) (Lift.rep_map₂ Prod.mk h₃ L) g
   apply (rep_truth (mHr (Lift.rep_map₂ Prod.mk h₄ W) (fun t=>t.1.1.1.1.1.1.1.1.Focus t.1.1.1.1.1.1.2.stops t.2
     (t.1.1.1.1.1.1.1.1.floor t.1.1.1.2) (t.1.1.1.1.1.1.1.1.broadcast t.1.1.1.2 t.1.2)))).mpr
   filter_upwards [C,D] with t c d
   exact (w (l (i t))).2.focus_halyard d.1 c d.2
 · have b:=bulls121 H
   have Q:=pair121 H
   have J:=twinR120 H
   have m:=luR H Q b J
   have g:Rep i.stage z.braces (fun t=>(w (l (i t))).2.braces (.inl 0)):=
    rBy H (fun t=>t.1.1.BandRead t.2.Seats t.1.1.twins t.2.twinHorn) (fun t=>t.2.braces (.inl 0)) m
   have h₁:=aR (fun t=>t.1.1.Shape) H Q
   have h₂:=aR (fun t=>FQ.Voice t.2) h₁ b
   have h₃:=aR (fun t=>t.1.1.1.1.Ore t.1.2) h₂ V
   have h₄:=aR (fun t=>t.1.1.1.1.1.1.BandRead t.1.1.1.1.2.Seats t.2 t.1.1.2) (Lift.rep_map₂ Prod.mk h₃ J) g
   apply (rep_truth (mHr (Lift.rep_map₂ Prod.mk h₄ W) (fun t=>t.1.1.1.1.1.1.1.1.Focus t.1.1.1.1.1.1.2.stops t.2
     (t.1.1.1.1.1.1.1.1.floor t.1.1.1.2) (t.1.1.1.1.1.1.1.1.broadcast t.1.1.1.2 t.1.2)))).mpr
   filter_upwards [C,D] with t c d
   exact (w (l (i t))).2.focus_braces d.1 c d.2
lemma focus_sail{x}(hx:z.Size x):z.Focus (z.sail x) z.halyard (z.rangeLog x):=(z.foc120 hx).1
lemma focus_masts:z.Focus z.masts z.braces (z.rangeLog z.master):=(z.foc120 z.size_master).2
lemma aboard:z.Cued z.mast z.bull:=z.cued_sail z.size_master
lemma together:z.Cued z.masts z.bulls:=z.aboard.combine z.aboard
variable [z.Starry]
lemma weight_sail{x}(hx:z.Size x):(z.rc (z.sail x)).dim=z.base.unit*z.G.res x:=
 (z.tapped_axis hx).dim.symm.trans (z.dims hx)
lemma laden:z.Laden z.mast z.halyard:=by
 refine⟨z.aboard,z.focus_sail z.size_master,z.cfg.modL,?_⟩
 rw[z.cfg.multiple_L,Scale.res_one,one_mul]
 exact z.weight_sail z.size_master
lemma laden₂:z.Laden z.masts z.braces:=by
 refine⟨z.together,z.focus_masts,z.cfg.modTwin,?_⟩
 rw[masts,z.rc_combine z.aboard.toFeed z.aboard.toFeed,Zone.dim_prod,z.cfg.multiple_twin,Scale.res_ofNat,mast,z.weight_sail z.size_master,
  two_mul,mul_add]
end Run
end
end EllipticRank.Casting
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open WdB121
namespace OAI.NumberTheory
open RankCircuits
noncomputable section
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorister
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace Run
variable (z:Run)
open Filter
variable [PrismAPI] [z.toPlayhouse.OffBook]
namespace Bench
variable {z}(b:z.Bench)
omit [z.toPlayhouse.OffBook] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1250000 in
lemma wash_off {d f}(h:b.Off d f) (s):b.wash d s (b.dye f):=by
 obtain ⟨j,a,t,ha,ht⟩:=pair_rep_hy b.panX s
 have dr:Rep j b.Desks (fun i=>(a i).1.1.1.1.Row (a i).2):=
  b.rowX.symm ▸ mHr ha (fun q=>q.1.1.1.1.Row q.2)
 obtain ⟨l,u,hd⟩:=dr.exists_rep d
 have fr:Rep l.stage (z.feed.Map b.R z.String) (fun i=>(a (l i)).1.2.Hom (a (l i)).1.1.1.2):=
  b.viaX.symm ▸ mHr (ha.reidx l) (fun q=>q.1.2.Hom q.1.1.1.2)
 obtain ⟨m,w,hf⟩:=fr.exists_rep f
 have k:=(ha.reidx l).reidx m
 have yy:=aR (fun q=>q.1.2.Hom q.1.1.1.2) k hf
 have hc:Rep m.stage (b.dye f) (fun i=>(a (l (m i))).1.1.2.dye (a (l (m i))).2 (w i)):=
  rBy yy (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
   (b.swabX.symm ▸ mHr k (fun q=>q.1.1.2.Swab q.2))
 apply (b.waR k (hd.reidx m) ((ht.reidx l).reidx m) hc).mpr
 have hr:Rep m.stage b.panR (fun i=>(a (l (m i))).1):=
  (bkT b.panR (fun q=>q.1.1.1.Ore q.2) b.x b.poolX) ▸ mHr k Sigma.fst
 have hx:=snT (s:=b.panR) (x:=b.x) (fun q=>q.1.1.1.Ore q.2) b.poolX k
 have hx' :=pHr (s:=b.getR) (fun q=>q.1.Ore q.2) b.poolR (b.repR hr) hx
 have d' :=pHr (s:=b.getX) (fun q=>q.1.1.Row q.2) (I:=b.Desks) rfl hx' (hd.reidx m)
 have hp:Rep m.stage (ptT z) (fun i=>(a (l (m i))).1.1):=
  (bkT (ptT z) (fun q=>q.1.1.Shape) b.R.val (pShape z)) ▸ mHr hr Sigma.fst
 have hs:Rep m.stage (seatT121 z) (fun i=>(a (l (m i))).1.1.1):=
  (bkT (seatT121 z) (fun q=>q.1.Panel q.2)
    (I:=mapH (seatT121 z) (fun q=>q.1.Panel q.2)) z.panel rfl) ▸ mHr hp Sigma.fst
 have hv:=snT (s:=z.p) (x:=z.String.val) (fun P:Production=>P.Shape) (suT z) hs
 have ss:=aR (fun q=>q.1.1.1.Shape) d' hv
 have ff:=aR (fun q=>q.1.1.1.2.Hom q.2) ss hf
 have off:=rep_truth (mHr ff (fun q=>q.1.1.2.Vanish (q.1.1.1.1.1.hear q.1.1.1.2 q.2)))
 exact (off.mp h).mono fun i hi=>(a (l (m i))).1.1.2.dye_clean hi _
omit [z.toPlayhouse.OffBook] in
lemma wash_sub (d s) {c p}(h:b.wash d s c)(k:b.wash d s p):
  b.wash d s (c-p):=by
 rw [sub_eq_add_neg]; exact b.wash_add _ _ _ _ h (b.wash_neg _ _ _ k)
set_option maxHeartbeats 1000000 in
lemma wash_test {u v s g d f}(l:b.Late d)(k:z.CardSound s u v 1)
  (pr:z.Projects b.x (z.lot (z.cardKey s u v 1)) g)
  (out:b.Off d (z.push.comp g))
  (diff:b.Off d (z.pull.comp g-f))(short:b.Short f):
  b.wash d s (b.dye f):=by
 have stripe:=k.wash pr l
 rw [belt_one] at stripe
 have a:=b.wash_sub _ _ (b.wash_off out _) stripe
 rw [sub_sub_cancel] at a
 have c:=b.wash_off diff s
 rw [(b.tight_diff (show z.loud≤5*z.loud by
  have hz:0≤z.loud:=mul_nonneg (zero_le_two.trans z.master_min)
   (show 0≤(z.n:fixed Real) by rw [z.facts.2.1]; exact (Q_pos _).le)
  exact le_mul_of_one_le_left hz (by norm_num)) (k.short_pull pr) short).2] at c
 simpa using b.wash_sub _ _ a c
end Bench
variable [Spectrum.WAPI]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1250000 in
lemma detect_all {I:NSA.Obj.{0}} [z.G.Small I] [HFinite I] {s:I→Slot}
  (ls:Legal s)(spot:∀ i,z.Spot (s i))
  (sep:∀ i j,i≠j→(s i).Apart (s j))
  {x u}(hx:z.Size x)(hu:z.Size u)(reach:x≤hsum (fun i=>(s i).mu))
  {a:z.Note}(ha:((z.axis x).contains (a)))
  (ker:∀ i,((z.pairzone (s i) u (s i).mu 1).contains (a.pair 0))):a=0:=by
 letI:=z.feed.sig.coherent
 obtain ⟨b,⟨m,c,e⟩,g,lg,p⟩:=
  ((z.axis_read ha).and (Bench.pairs (k:=fun i=>z.cardKey (s i) u (s i).mu 1)
   (legal_fun fun J _ h=>
    Plot.app (Plot.app (Plot.app (z.legal_cardKey.map (ls.map h)) (legal_auto u J))
     (Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map Stamp.t (ls.map h))
      (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand (ls.map h))))) (legal_auto (1:z.Col) J)) a 0 ker)).exists
 rw [←e]
 apply b.kill_cube hx ls spot sep reach c
 have out:=b.off_all (fun i=>z.push.comp (g i))
  (legal_fun fun J _ h=>
   Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
    (Knobs.Coherent.legal_comp (K:=z.feed.sig.toKnobs) J)
    (legal_auto b.R J)) (legal_auto z.Sock J)) (legal_auto z.String J))
    (legal_auto z.push J)) (lg.map h)) (fun i=>(p i).2.2)
 have diff:=b.off_all (fun i=>z.pull.comp (g i)-z.pull.comp m)
  (legal_fun fun J _ h=>
   Plot.app (Plot.app (Plot.app (Plot.app
    (Knobs.Coherent.legal_hsub (K:=z.feed.sig.toKnobs) J)
    (legal_auto b.R J)) (legal_auto z.String J))
    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
     (Knobs.Coherent.legal_comp (K:=z.feed.sig.toKnobs) J)
     (legal_auto b.R J)) (legal_auto z.Sock J)) (legal_auto z.String J))
     (legal_auto z.pull J)) (lg.map h))) (legal_auto (z.pull.comp m) J))
  (fun i=>by rw [Bench.ZeroCue,HX.act_sub_map,e,(p i).2.1,sub_self])
 filter_upwards [out,diff,b.late] with d h k l i
 exact b.wash_test l ⟨spot i,hu,z.size_mu (spot i),z.handy_one⟩ (p i).1
  (h i) (k i) (b.short_cube hx c)
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.MarkerInk
section
namespace Run
variable (z:Run)
open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t:Slot}{x y:(fixed Real)}{A:z.Col}
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma fits (h:z.cfg.Strip x):z.Size x:=
 z.strip_fits h
abbrev V:=z.sheets.V
abbrev X:=z.sheets.X
def note (p:(z.V x).El ⊤):z.Note:=
 (z.sheets.v x).val p
lemma note_axis (p:(z.V x).El ⊤)(h:z.cfg.Strip x):
  ((z.axis x).contains (z.note p)):=by
 rw [←z.axis_strip h]; exact (z.sheets.v x).val_mem p
@[simp] lemma note_zero:z.note (0:(z.V x).El ⊤)=0:=rfl
@[simp] lemma note_add (p q:(z.V x).El ⊤):z.note (p+q)=z.note p+z.note q:=
 Zone.val_add ..
lemma note_injective:Function.Injective (z.note (x:=x)):=
 fun _ _ h=>(z.sheets.v x).val_inj.mp h
@[simp] lemma note_view (a:z.Note) (h:(((z.V x).num).contains (a))):
 z.note ((z.V x).view a h)=a:=rfl
lemma pair_sub {R:((HX.Obj.prod (z.V x) (z.V y))).Sub}
  {p:(z.V x).El ⊤}{q:(z.V y).El ⊤}:
  ((R).contains (p.pair q))↔((R.zone).contains ((z.note p).pair (z.note q))):=by
 induction p using El.ind; induction q using El.ind
 exact Sub.view_mem
namespace Bench
variable {z}(b:z.Bench)
abbrev mark (s)(p:(z.V x).El ⊤):=
 b.echo s (z.note p)
@[simp] lemma mark_zero (s):b.mark s (0:(z.V x).El ⊤)=0:=b.echo_zero s
end Bench
lemma mark_add (s)(p q:(z.V x).El ⊤)(h:z.cfg.Strip x):
  ∀ᶠ b:z.Bench in atTop,b.mark s (p+q)=b.mark s p+b.mark s q:=by
 unfold Bench.mark
 rw [z.note_add p q]
 exact z.axis_plus s (z.fits h) (z.note_axis p h) (z.note_axis q h)
lemma marked_ext [Spectrum.WAPI] (hs:z.Lamp s){p q:(z.X s).El ⊤}
  (h:∀ᶠ b:z.Bench in atTop,b.mark s p=b.mark s q):p=q:=
 z.note_injective (z.detect_eq hs.1 (z.note_axis p hs.mu) (z.note_axis q hs.mu) h)
lemma sheet_dim [z.Starry] (h:z.cfg.Strip x):
  (z.V x).dim=z.base.unit*z.G.res x:=by
 change (z.sheets.v x).obj.dim=_
 rw [Zone.dim_obj,z.axis_strip h,z.dims (z.fits h)]
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.WheelTurn
section
open NumberField DeskTheory Gate Gems FQ Spectrum
namespace Flyer.Released
variable [PrismAPI] {z:Scenery}{r:Shard}{p:z.Demo r}
 {s:Stamp}{u w:ℝ}{a:z.Col}
set_option maxRecDepth 16384 in
private lemma converted121 (f:Flyer z)(h:f.Released p)(v:z.Seat r)
  (t:Stamp)(a:z.Col)
  (tag:∃d,Usher.Coherent f.A d∧
   ∀ σ i,p.desk.2.Tagged (Frost.entry z.n t σ)
     (fun u=>Usher.form f.A d σ (letter (p.signal u) v) i))
  (e:∀ j,f.flicker (p.signal j) v=Frost.maskMap a
    (z.album (p.signal j) (.inl 0) v,z.album (p.signal j) (.inr 0) v)):
  (Frost.dyeMask z.theater.P z.n t a).check p.desk.2
    (fun i=>(z.album (p.signal i) (.inl 0) v,z.album (p.signal i) (.inr 0) v)):=
 tag.elim fun d k=>
  fun σ i=> ⟨d,(fun j=>Usher.form f.A d σ (letter (p.signal j) v) i),
    ⟨k.1.1,fun j=>(f.flicker_value k.1 (p.signal j) v σ i).trans
      (congrArg (fun m:Frost.SpectrumWire z.K z.L=>(d:z.K)*m σ i) (e j))⟩,k.2 σ i⟩
set_option maxRecDepth 16384 in
private lemma evalSingle121 (h:(single z s u w a).Released p)(v:z.Seat r):
  ∀ j,(single z s u w a).flicker (p.signal j) v=Frost.maskMap a
   (z.album (p.signal j) (.inl 0) v,z.album (p.signal j) (.inr 0) v):=
 fun j=>congrFun (h.linear 0 (fun _ hj=>if_neg hj) j) v
set_option maxRecDepth 16384 in
private lemma tagged121 (f:Flyer z)(h:f.Released p)(v:z.Seat r)
  (b:z.Rings f.s)(a:z.Col)
  (e:∀ j,f.flicker (p.signal j) v=Frost.maskMap a
   (z.album (p.signal j) (.inl 0) v,z.album (p.signal j) (.inr 0) v)):
  (Frost.dyeMask z.theater.P z.n (z.core f.s b) a).check p.desk.2
   (fun i=>(z.album (p.signal i) (.inl 0) v,z.album (p.signal i) (.inr 0) v)):=
 converted121 f h v (z.core f.s b) a (h.tag.elim fun d k=> ⟨d,k.1,k.2 b v⟩) e
set_option maxRecDepth 16384 in
private lemma atStamp121 (f:Flyer z)(h:f.Released p)(v:z.Seat r)
  (s:Stamp)(es:f.s=s)(b:z.Rings s)(a:z.Col)
  (e:∀ j,f.flicker (p.signal j) v=Frost.maskMap a
   (z.album (p.signal j) (.inl 0) v,z.album (p.signal j) (.inr 0) v)):
  (Frost.dyeMask z.theater.P z.n (z.core s b) a).check p.desk.2
   (fun i=>(z.album (p.signal i) (.inl 0) v,z.album (p.signal i) (.inr 0) v)):=by
 subst s
 exact tagged121 f h v b a e
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
lemma masked (h:(single z s u w a).Released p)(v:z.Seat r)
  (b:z.Rings s):
  (Frost.dyeMask z.theater.P z.n (z.core s b) a).check p.desk.2
   (fun i=>(z.album (p.signal i) (.inl 0) v,z.album (p.signal i) (.inr 0) v)):=
 atStamp121 (single z s u w a) h v s rfl b a (evalSingle121 h v)
end Flyer.Released
namespace Production.Panel
variable {P:Production}{S R:P.Shape}(F:P.Panel S)
 {p:Nat.Primes}{A:P.Port p}{x:P.Ore R}
 (D:P.Trial A x F.Seats)
abbrev windward (g:R.Hom F.Sock):=(F.spool (.inl 0)).comp g
abbrev leeward (g:R.Hom F.Sock):=(F.spool (.inr 0)).comp g
abbrev floatLine (f:R.Hom S) (t):=
 F.voiced x f t D.seat.1 D.seat.2
variable [PrismAPI] {s:Stamp}{u w:ℝ}{a:P.Col}
 {k:P.U}{g:R.Hom F.Sock}
 (pr:Projects x (F.lot k) g)
 (stamp:(Flyer.single P.toScenery s u w a).Print (P.item k).sku P.tix)
 (cover:P.Curtained)(l:s.b≤P.bar)(safe:P.Safe s D.c)
include pr stamp cover l safe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1250000 in
lemma post {d}(hd:Frost.Denomu a d) (σ i):
  (D.c.room s).Posted D.ray D.w σ (fun t=>
   d*F.floatLine D (F.leeward g) t i -
    Track.act ((d:P.K) • a σ) (F.floatLine D (F.windward g) t) i):=by
 obtain ⟨j,_,_,release,val⟩:=F.active pr stamp cover D.seat.1
 have h:=D.post l safe j (fun b=>(Frost.twist_tag hd _).mp
  (release.masked D.seat.2 b) σ i)
 convert h using 1
 funext t
 simp only [floatLine,windward,leeward,val,Function.comp_apply,
  Frost.twist,Pi.sub_apply,Pi.smul_apply]
 rw [nsmul_eq_mul]
end Production.Panel
end
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Tonal
section
open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Production.Panel
variable {P:Production}{S R:P.Shape}(F:P.Panel S)
 {p:Nat.Primes}{A:P.Port p}{x:P.Ore R}
 (D:P.Trial A x F.Seats)
private abbrev line (f:R.Hom S) (i):=F.voiced x f i D.seat.1 D.seat.2
private abbrev spectro (i:(P.floor x).Ω)(d:F.Swab x):P.L→P.K:=
 d D.seat.1 i D.seat.2 1
local instance:Sub (D.c.Vec P.L):=inferInstanceAs (Sub (P.L→D.c.P.F))
set_option synthInstance.maxSize 2048 in
lemma wave_diff {f g h}(e:F.dye x h=F.dye x f-F.dye x g):
  F.wave D h=F.wave D f-F.wave D g:=by
 rw [eq_sub_iff_add_eq] at e
 have subStep:∀ a b c:P.L→D.c.P.F,a+c=b→a=b-c:=
  fun _ _ _=>eq_sub_iff_add_eq.mpr
 refine subStep (F.wave D h) (F.wave D f) (F.wave D g) ?_
 have l:F.line D h+F.line D g=F.line D f:=by
  funext i j; apply Subtype.ext
  exact congrFun (congrArg (F.spectro D i) e) j
 exact (blend_add _ D.hue (F.line D h) (F.line D g)).symm.trans
  (congrArg (D.c.P.blend D.hue) l)
lemma wave_nib {f g}{M:Matrix P.L P.L P.K}
  (e:F.dye x g=F.belt (fun _=>M) (F.dye x f)):
  F.wave D g=A.nib M D.c (F.wave D f):=
 blend_mul _ D.hue M (F.line D f) (F.line D g)
  (fun i=>congrArg (F.spectro D i) e.symm)
end Production.Panel
end
end EllipticRank.Casting
end
end OAI.NumberTheory
open OAI.NumberTheory.RankCircuits.NSA
open WdB121
namespace OAI.NumberTheory
open RankCircuits
noncomputable section
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Waveband
section
namespace Run
open Filter
variable [PrismAPI] (z:Run)
abbrev Wand (R:z.feed.sig.Wire):=z.Via R z.String
abbrev Bit (o:Obs z.G):=z.H.Pin o z.String
variable {R U:z.feed.sig.Wire}{r:z.Horn R}{x:z.Pool R}{p:HPrime}
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
private noncomputable def chA (P:Production)(q:Nat.Primes):P.Port q:=
 Classical.ofNonempty
set_option maxHeartbeats 890000 in
private lemma data122 {j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   (u:Params)(hp:Rep j p q)
   (hk:Rep j u.k (fun i=>(a i).toStationField))
   (hn:Rep j u.n (fun i=>(a i).n))
   (hb:Rep j u.bar (fun i=>(a i).bar)):
   Rep j (u.chip p) (fun i=>(chA (a i) (q i)).Chip)∧
   Rep j (u.cloud p) (fun i=>(chA (a i) (q i)).measure)∧
   Rep j (u.dust p) (fun i=>(chA (a i) (q i)).g.err)∧
   Rep j (u.platesOf p) (fun i=>(a i).Port (q i))∧
   Rep j (u.atlas p) (fun i=>chA (a i) (q i)):=by
 have k:=models_push PUnit.{1} (fun _=>StationField) _ _ u.k _ _ models_empty hk
 have n:=models_push _ (fun _=>ℕ) _ _ u.n _ _ k hn
 have b:=models_push _ (fun _=>ℝ) _ _ u.bar _ _ n hb
 have hm:Rep j u.maps (fun i=>chA (a i)):=by
   unfold Params.maps
   exact rep_read ((_:(_:(_:PUnit.{1}) × StationField) × ℕ) × ℝ) (fun v=> ∀ q:Nat.Primes,Atlas v.1.1.2 q v.1.2 v.2)
     (fun _ _=>Classical.ofNonempty) _ _ _ _ b
 have x:=models_push _ (fun _=>Nat.Primes) _ _ p _ _ k hp
 have y:=models_push _ (fun _=>ℕ) _ _ u.n _ _ x hn
 have d:=models_push _ (fun _=>ℝ) _ _ u.bar _ _ y hb
 have t:=models_push _ (fun r=> ∀ l:Nat.Primes,Atlas r.1.1.1.2 l r.1.2 r.2) _ _
   u.maps _ _ d hm
 have v:=models_push PUnit.{1} (fun _=>Nat.Primes) _ _ p _ _ models_empty hp
 have w:=models_push _ (fun _=>StationField) _ _ u.k _ _ v hk
 have i:=models_push _ (fun _=>ℕ) _ _ u.n _ _ w hn
 have l:=models_push _ (fun _=>ℝ) _ _ u.bar _ _ i hb
 have m:=models_push _ (fun r=> ∀ h:Nat.Primes,Atlas r.1.1.2 h r.1.2 r.2) _ _
   u.maps _ _ l hm
 refine ⟨?_,?_,?_,?_,?_⟩
 · unfold Params.chip
   exact rep_readType _ _ _ _ t
 · unfold Params.cloud
   exact rep_read _ _ _ _ _ _ _ t
 · unfold Params.dust
   apply dT
   · exact m
   · rfl
 · unfold Params.platesOf
   exact rep_readType _ _ _ _ d
 · have hM:=models_push _ (fun r=> ∀ v:Nat.Primes,Atlas r.1.1.2 v r.1.2 r.2) _ _ u.maps _ _ b hm
   have hP:=models_push _ (fun _=>Nat.Primes) _ _ p _ _ hM hp
   unfold Params.atlas
   exact rep_read _ _ _ _ _ _ _ hP
set_option maxHeartbeats 1000000 in
private lemma clR {j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hp:Rep j p q):
   Rep j (z.cfg.chip p) (fun i=>(chA (a i) (q i)).Chip)∧
   Rep j (z.cfg.cloud p) (fun i=>(chA (a i) (q i)).measure)∧
   Rep j (z.cfg.dust p) (fun i=>(chA (a i) (q i)).g.err)∧
   Rep j (z.cfg.platesOf p) (fun i=>(a i).Port (q i))∧
   Rep j (z.cfg.atlas p) (fun i=>chA (a i) (q i)):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=
   mHr ha (fun P:Production=>P.toScenery)
 apply data122 (a:=a) z.cfg hp
 · change Rep j (snapshot (sceneOf z.p)).k _
   have v:=Lift.rep_map Scenery.toStationField hs
   rw [Lift.map_eq] at v
   exact v
 · change Rep j (snapshot (sceneOf z.p)).n _
   have v:=Lift.rep_map (fun r:Scenery=>r.dial.n) hs
   rw [Lift.map_eq] at v
   exact v
 · change Rep j (snapshot (sceneOf z.p)).bar _
   have v:=Lift.rep_map Scenery.bar hs
   rw [Lift.map_eq] at v
   exact v
private abbrev up122.{u,v}{G:Type u}(e:Prog.Env G)(A:G→Type v){J:NSA.Obj.{v}}(x:J):=
 Prog.push G A J e x
private abbrev env122 (u:Params)(p:HPrime):=
 up122 (up122 (up122 (up122 (up122 Prog.empty (fun _=>StationField) u.k)
  (fun _=>Nat.Primes) p) (fun _=>ℕ) u.n) (fun _=>ℝ) u.bar)
  (fun t=> ∀ b:Nat.Primes,Atlas t.1.1.1.2 b t.1.2 t.2) u.maps
private abbrev point122 (P:Production)(p:Nat.Primes):=
 (⟨⟨⟨⟨⟨PUnit.unit,P.toStationField⟩,p⟩,P.n⟩,P.bar⟩,chA P⟩:
  Σ t:(Σ _:(Σ _:(Σ _:(Σ _:PUnit.{1},StationField),Nat.Primes),ℕ),ℝ),
   ∀ b:Nat.Primes,Atlas t.1.1.1.2 b t.1.2 t.2)
set_option maxHeartbeats 1000000 in
private lemma bas {j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hq:Rep j p q):
   Models j (env122 z.cfg p) (fun i=>point122 (a i) (q i))∧
   Rep j z.cfg.L (fun i=>(a i).L)∧
   Rep j z.cfg.k (fun i=>(a i).toStationField)∧
   Rep j z.cfg.n (fun i=>(a i).n)∧
   Rep j z.cfg.bar (fun i=>(a i).bar):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=
   mHr ha (fun P:Production=>P.toScenery)
 have hk:=Lift.rep_map Scenery.toStationField hs
 have hn:=Lift.rep_map (fun r:Scenery=>r.dial.n) hs
 have hb:=Lift.rep_map Scenery.bar hs
 rw [Lift.map_eq] at hk hn hb
 refine ⟨?_,?_,hk,hn,hb⟩
 · have k:=models_push PUnit.{1} (fun _=>StationField) _ _ z.cfg.k _ _ models_empty hk
   have n:=models_push _ (fun _=>ℕ) _ _ z.cfg.n _ _ k hn
   have b:=models_push _ (fun _=>ℝ) _ _ z.cfg.bar _ _ n hb
   have hm:Rep j z.cfg.maps (fun i=>chA (a i)):=by
     unfold Params.maps
     exact rep_read ((_:(_:(_:PUnit.{1}) × StationField) × ℕ) × ℝ)
       (fun v=> ∀ q:Nat.Primes,Atlas v.1.1.2 q v.1.2 v.2)
       (fun _ _=>Classical.ofNonempty) _ _ _ _ b
   exact pM121 (models_push _ _ _ _ _ _ _
     (pM121 (pM121 k hq) hn) hb) hm
 · exact rep_readType _ (fun t=>t.2.L) _ _
     (models_push _ (fun _=>Scenery) _ _ _ _ _ models_empty hs)
section
variable {z}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)
include hw hq hu hy
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private lemma samples122:
  Rep j (z.specimen p x) (fun i=>
   (w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mHr hw (fun t=>t.1.1)
 have ha:=(z.clR hp hq).2.2.2.2
 have hr:=aR (fun t=>t.1.1.Shape) hw hu
 have hx:=aR (fun t=>t.1.1.1.Ore t.2) hr hy
 have he:=aR (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) ha
 exact mHr he (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats)
variable {D:z.specimen p x}{d:∀ i,
 (w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 (hd:Rep j D d)
include hd
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma cll:Rep j (z.cell D) (fun i=>(d i).c):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mHr hw (fun t=>t.1.1)
 have hc:=z.clR hp hq
 have hr:=aR (fun t=>t.1.1.Shape) hw hu
 have hx:=aR (fun t=>t.1.1.1.Ore t.2) hr hy
 have he:=aR (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
 have hv:=aR (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
 exact rHr (fun t=>t.1.2.Chip) (fun t=>t.2.c)
  (payload_inj (hc.1.trans (mHr hv (fun t=>t.1.2.Chip)).symm)) hv
end
section
variable {z}{j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
 (ha:Rep j z.p a)(hq:Rep j p q)
 {s:Slot}{w:Sample→Stamp}{e:fixed ℕ}{n:Sample→ℕ}
 {c:z.cfg.Cell p}{C:∀ i,(chA (a i) (q i)).Chip}
 {r:z.cfg.Pen p}{R:∀ i,(chA (a i) (q i)).Rod (a i).L (a i).L}
 {X Y:z.cfg.soil p}{x y:∀ i,(chA (a i) (q i)).Land (a i).L}
 {u v:z.cfg.yarn c}{U V:∀ i,(C i).Vec (a i).L}
include ha hq
private lemma vecType122 (hc:Rep j c C):
   Rep j (z.cfg.yarn c) (fun i=>(C i).Vec (a i).L):=by
 obtain ⟨b,l,_⟩:=z.bas ha hq
 apply tTL
 · exact pM121 (pM121 b hc) l
 · rfl
private lemma seaRep122:
   Rep j (z.cfg.sea:z.cfg.soil p) (fun i=>(chA (a i) (q i)).sea (a i).L):=by
 obtain ⟨b,l,_⟩:=z.bas ha hq
 apply dT
 · exact pM121 b l
 · rfl
private lemma earthRep122:
   Rep j (z.cfg.earth:z.cfg.soil p) (fun i=>(chA (a i) (q i)).earth (a i).L):=by
 obtain ⟨b,l,_⟩:=z.bas ha hq
 apply dT
 · exact pM121 b l
 · rfl
private lemma hdR (hc:Rep j c C)(h:Rep j X x)(k:Rep j u U):
  Tr j (Params.Land.Holds X u) (fun i=>U i∈x i (C i)):=by
 obtain ⟨b,l,_⟩:=z.bas ha hq
 unfold Params.Land.Holds
 exact tr_readProp _ _ _ _ (pM121 (models_push _ _ _ _ _ _ _
  (pM121 (pM121 b l) hc) h) k)
end
private structure WaveSamples (z:Run) {R:z.feed.sig.Wire} {x:z.Pool R} {p:HPrime}
  (D:z.specimen p x) (f:z.Wand R) where
 j:StJ121
 w:Sample→BdR
 q:Sample→Nat.Primes
 S:∀ i,(w i).1.1.Shape
 y:∀ i,(w i).1.1.Ore (S i)
 d:∀ i,(w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats
 g:∀ i,(S i).Hom (w i).1.2
 hw:Rep j (ptT z) w
 hq:Rep j p q
 hu:Rep j R.val S
 hy:Rep j x y
 hd:Rep j D d
 hf:Rep j f g
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1250000 in
private lemma wvS (D:z.specimen p x)(g:z.Wand R):
  Nonempty (WaveSamples z D g):=by
 obtain ⟨j,w,q,hw,hq⟩:=pair_rep_hy (ptT z) p
 have hp:=(cbT hw).1
 have hS:Rep j z.feed.shapes (fun i=>(w i).1.1.Shape):=
  (suT z) ▸ mHr hp (fun P:Production=>P.Shape)
 obtain ⟨a,S,ha⟩:=hS.exists_rep R.val
 obtain ⟨b,y,hb⟩:=(poT (R:=R) (hp.reidx a) ha).exists_rep x
 have hw₁:=(hw.reidx a).reidx b
 have hq₁:=(hq.reidx a).reidx b
 have hs₁:=ha.reidx b
 obtain ⟨c,d,hc⟩:=(samples122 hw₁ hq₁ hs₁ hb).exists_rep D
 obtain ⟨l,f,hl⟩:=((viT (R:=R) (S:=z.String) (cbT hw₁).1 hs₁
  (cbT hw₁).2.1).reidx c).exists_rep g
 have hw₂:=(hw₁.reidx c).reidx l
 have hq₂:=(hq₁.reidx c).reidx l
 exact ⟨⟨l.stage,_,_,_,_,_,_,hw₂,hq₂,(hs₁.reidx c).reidx l,(hb.reidx c).reidx l,hc.reidx l,hl⟩⟩
private noncomputable abbrev rrD.{u,v}{A:Type u}{s:Hy A}{j:StJ121}
  {a:Sample→A}(h:Rep j s a)(F:A→Type v)(f:∀ a,F a)
  {I:NSA.Obj.{v}}(k:Rep j I (fun i=>F (a i))):I:=
 readH s F f (payload_inj (k.trans (mHr h F).symm))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
def wave (D:z.specimen p x)(f:z.Wand R):
  z.cfg.yarn (z.cell D):=by
 let t:=Classical.choice (z.wvS D f)
 have hw:=t.hw
 have hq:=t.hq
 have hu:=t.hu
 have hy:=t.hy
 have hd:=t.hd
 have hf:=t.hf
 have hp:=(cbT hw).1
 have hc:=z.clR hp hq
 have ha:=aR (fun t=>t.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hw hq) hc.2.2.2.2
 have hr:=aR (fun t=>t.1.1.1.1.Shape) ha hu
 have hx:=aR (fun t=>t.1.1.1.1.1.Ore t.2) hr hy
 have hv:=aR (fun t=>t.1.1.1.1.1.1.Trial t.1.1.2 t.2 t.1.1.1.1.2.Seats) hx hd
 have hm:=aR (fun t=>t.1.1.2.Hom t.1.1.1.1.1.1.2) hv hf
 have hD:=cll hw hq hu hy hd
 exact rrD hm (fun t=>t.1.2.c.Vec t.1.1.1.1.1.1.1.1.L)
  (fun t=>t.1.1.1.1.1.1.2.wave t.1.2 t.2) (vecType122 hp hq hD)
section
variable {z}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)
include hw hq hu hy
variable {D:z.specimen p x}{d:∀ i,
 (w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 (hd:Rep j D d)
include hd
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private lemma wvR {f:z.Wand R}{g:∀ i,(u i).Hom (w i).1.2}(hf:Rep j f g):
   Rep j (z.wave D f) (fun i=>(w i).2.wave (d i) (g i)):=by
 have hp:Rep j z.p (fun i=>(w i).1.1):=(paT z) ▸ mHr hw (fun t=>t.1.1)
 have hc:=z.clR hp hq
 have ha:=aR (fun t=>t.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hw hq) hc.2.2.2.2
 have hr:=aR (fun t=>t.1.1.1.1.Shape) ha hu
 have hx:=aR (fun t=>t.1.1.1.1.1.Ore t.2) hr hy
 have hv:=aR (fun t=>t.1.1.1.1.1.1.Trial t.1.1.2 t.2 t.1.1.1.1.2.Seats) hx hd
 have hm:=aR (fun t=>t.1.1.2.Hom t.1.1.1.1.1.1.2) hv hf
 have hD:=cll hw hq hu hy hd
 obtain ⟨ht,hL,_⟩:=z.bas hp hq
 have hV:Rep j (z.cfg.yarn (z.cell D)) (fun i=>(d i).c.Vec (w i).1.1.L):=by
   apply tTL
   · exact pM121 (pM121 ht hD) hL
   · rfl
 exact rHr (fun t=>t.1.2.c.Vec t.1.1.1.1.1.1.1.1.L) (fun t=>t.1.1.1.1.1.1.2.wave t.1.2 t.2)
   (payload_inj (hV.trans (mHr hm (fun t=>t.1.2.c.Vec t.1.1.1.1.1.1.1.1.L)).symm)) hm
end
lemma wave_earth (D:z.specimen p x)(f:z.Wand R):
  (Square.Params.Land.Holds z.cfg.earth (z.wave D f)):=by
 obtain ⟨⟨j,w,q,S,y,d,g,hw,hq,hu,hy,hd,hf⟩⟩:=z.wvS D f
 have hp:=(cbT hw).1
 have c:=cll hw hq hu hy hd
 have e:=earthRep122 hp hq
 have v:=wvR hw hq hu hy hd hf
 apply (hdR hp hq c e v).mpr
 exact Eventually.of_forall fun i=>(w i).2.wave_earth (d i) (g i)
private lemma castRep121.{u}{j:StJ121}{I J:NSA.Obj.{u}}(e:I=J)
  {x:I}{A:Sample→Type u}{y:∀ i,A i}(hx:Rep j x y):
  Rep j (cast (congrArg NSA.Obj.El e) x) y:=by
 subst J
 exact hx
private lemma tap121 {z:Run}{j:StJ121}{a:Sample→Production}
   {R U:z.feed.sig.Wire}{u v:∀ i,(a i).Shape}
   {r:z.Horn R}{b:∀ i,FQ.Voice (u i)}
   {f:z.Via R U}{g:∀ i,(u i).Hom (v i)}
   (hp:Rep j z.p a)(hu:Rep j R.val u)(hv:Rep j U.val v)(hr:Rep j r b)(hf:Rep j f g):
   Rep j (z.feed.tap r f) (fun i=>(a i).frame.tap (b i) (g i)):=by
 have ha:Rep j z.feed.f (fun i=>(a i).frame):=mHr hp (fun P=>P.frame)
 apply dfT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 (pM121 models_empty ha) hu) hv) hr) hf
 · apply tTL
   · exact pM121 (pM121 (pM121 models_empty ha) hu) hr
   · rfl
 · rfl
private lemma hasR {z:Run}{j:StJ121}{a:Sample→Production}
  {q:Sample→Nat.Primes}(hp:Rep j z.p a)(hq:Rep j p q):
  Tr j (z.cfg.Has p) (fun i=>q i∈(a i).primes):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=
  mHr hp (fun P:Production=>P.toScenery)
 have ht:Rep j z.cfg.primes (fun i=>(a i).primes):=by
  change Rep j (snapshot (sceneOf z.p)).primes _
  have k:=models_push Unit (fun _=>Scenery) (fixed Scenery) Prog.empty (sceneOf z.p)
    (fun _=>()) _ models_empty hs
  exact rep_read (Σ _:Unit, Scenery) (fun _=>Finset Nat.Primes)
    (fun r=>r.2.primes) _ (HFinset hPrimes) _ _ k
 exact HFinset.rep_mem (rep_std j Nat.Primes) ht hq
section
variable {z}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R:z.feed.sig.Wire}{u:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 {D:z.specimen p x}{d:∀ i,(w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)(hd:Rep j D d)
include hw hq hu hy hd
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
private lemma sees121 {r:z.Horn R}{b:∀ i,FQ.Voice (u i)}
  {t:z.Call r}{v:∀ i,(w i).1.1.frame.Cmd (b i)}(hr:Rep j r b)(ht:Rep j t v):
  Tr j (z.Sees D t) (fun i=>(d i).Sees (v i)):=by
 have hc:=z.clR (cbT hw).1 hq
 have h₁:=aR (fun t=>t.1.1.Shape) hw hu
 have hx:=aR (fun t=>t.1.1.1.Ore t.2) h₁ hy
 have he:=aR (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
 have hd' :=aR (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
 have h₂:=aR (fun t=>FQ.Voice t.1.1.1.1.2) hd' hr
 have h₃:=aR (fun t=>t.1.1.1.1.1.1.1.1.frame.Cmd t.2) h₂ ht
 have out:=rep_truth (mHr h₃ (fun t=>t.1.1.2.Sees t.2))
 exact out
end
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma wave_tap (hp:z.cfg.Has p)(D:z.specimen p x)(f:z.Wand R)
  (h:z.Sees D (z.feed.tap r f)):
  (Square.Params.Land.Holds z.cfg.sea (z.wave D f)):=by
 obtain ⟨⟨j,w,q,S,y,d,g,hw,hq,hu,hy,hd,hf⟩⟩:=z.wvS D f
 obtain ⟨a,b,hb⟩:=(vce (R:=R) (cbT hw).1 hu).exists_rep r
 have hw' :=hw.reidx a
 have hq' :=hq.reidx a
 have hu' :=hu.reidx a
 have hy' :=hy.reidx a
 have hd' :=hd.reidx a
 have hf' :=hf.reidx a
 obtain ⟨ha,hs,_⟩:=cbT hw'
 have ht:=tap121 (R:=R) (U:=z.String) ha hu' hs hb hf'
 have hv:=wvR hw' hq' hu' hy' hd' hf'
 have hc:=cll hw' hq' hu' hy' hd'
 apply (hdR ha hq' hc (seaRep122 ha hq') hv).mpr
 filter_upwards [(hasR ha hq').mp hp,(sees121 hw' hq' hu' hy' hd' hb ht).mp h] with i hi hi'
 exact (w (a i)).2.wave_tap (d (a i)) hi hi'
section
variable {z}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {R U:z.feed.sig.Wire}{u v:∀ i,(w i).1.1.Shape}{x:z.Pool R}
 {y:∀ i,(w i).1.1.Ore (u i)}
 {D:z.specimen p x}{d:∀ i,(w i).1.1.Trial (chA (w i).1.1 (q i)) (y i) (w i).2.Seats}
 {I:NSA.Obj.{0}}{J:Sample→Type}{r:z.Horn U}{b:∀ i,FQ.Voice (v i)}
 (hw:Rep j (ptT z) w)(hq:Rep j p q)(hu:Rep j R.val u)(hy:Rep j x y)(hd:Rep j D d)
 (hv:Rep j U.val v)(hr:Rep j r b)(hi:Rep j I J)
include hw
include hv hr hi
include hq hu hy hd
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
private lemma pig121 {g:z.Via R U}{G:∀ i,(u i).Hom (v i)}(hg:Rep j g G)
   {f:z.Lineup I r}{F:∀ i,(w i).1.1.BandRead (w i).2.Seats (J i) (b i)}
   (hf:Rep j f F):
   Rep j (z.pigment D g f) (fun i=>(d i).val ((w i).1.1.audibleTapes (y i) (G i) (F i))):=by
 have hp:=(cbT hw).1
 have hc:=z.clR hp hq
 have h₁:=aR (fun t=>t.1.1.Shape) hw hu
 have hx:=aR (fun t=>t.1.1.1.Ore t.2) h₁ hy
 have he:=aR (fun t=>t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
 have hd' :=aR (fun t=>t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
 have h₂:=aR (fun t=>t.1.1.1.1.1.1.1.Shape) hd' hv
 have h₃:=aR (fun t=>t.1.1.1.1.1.2.Hom t.2) h₂ hg
 have h₄:=aR (fun t=>FQ.Voice t.1.1.2) (Lift.rep_map₂ Prod.mk h₃ hi) hr
 have h₅:=aR (fun t=>t.1.1.1.1.1.1.1.1.1.1.1.BandRead t.1.1.1.1.1.1.1.1.1.2.Seats t.1.2 t.2) h₄ hf
 have hD:=cll hw hq hu hy hd
 have hv' :Rep j (z.cfg.vec (z.cell D) I) (fun i=>(d i).c.Vec (J i)):=by
   apply tTL
   · exact pM121 (pM121 (z.bas hp hq).1 hD) hi
   · rfl
 have h:=rBy h₅ (fun t=>t.1.1.1.1.1.2.c.Vec t.1.1.2)
   (fun t=>t.1.1.1.1.1.2.val (t.1.1.1.1.1.1.1.1.1.1.1.1.audibleTapes t.1.1.1.1.1.1.1.1.2 t.1.1.1.2 t.2)) hv'
 exact h
end
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
lemma pigment_halyard (D:z.specimen p x)(g:z.Via R z.Sock):
  z.pigment D g z.halyard=z.wave D (z.pull.comp g):=by
 obtain ⟨⟨j,w,q,S,y,d,_,hw,hq,hu,hy,hd,_⟩⟩:=z.wvS D (z.pull.comp g)
 obtain ⟨hp,_,ht⟩:=cbT hw
 obtain ⟨a,G,hg⟩:=(viT (R:=R) (S:=z.Sock) hp hu ht).exists_rep g
 have h:=hw.reidx a
 obtain ⟨ha,hs,hv⟩:=cbT h
 have hq' :=hq.reidx a
 have hu' :=hu.reidx a
 have hy' :=hy.reidx a
 have hd' :=hd.reidx a
 have hl:=(z.bas ha hq').2.1
 have hb:=bull121 h
 have hm:=luR h hv hb hl
 have hf:Rep a.stage z.halyard (fun i=>(w (a i)).2.halyard (.inl 0)):=by
  have res:=rBy h (fun t=>t.1.1.BandRead t.2.Seats t.1.1.L t.2.bull)
   (fun t=>t.2.halyard (.inl 0)) hm
  exact res
 have hx:=pig121 h hq' hu' hy' hd' hv hb hl hg hf
 have hy₁:=cmpM ha hu' hv hs hg (both122 h).1
 have hy₂:=wvR h hq' hu' hy' hd' hy₁
 exact (hx.eq_iff hy₂).mpr (Eventually.of_forall fun i=>
  (w (a i)).2.wave_halyard (d (a i)) (G i) (.inl 0))
abbrev Flash:=Knobs.prod (K:=z.feed.knobs) z.Sock z.Sock
abbrev portside:=Knobs.fst (K:=z.feed.knobs) z.Sock z.Sock
abbrev starboard:=Knobs.snd (K:=z.feed.knobs) z.Sock z.Sock
section
variable {P:Production}{S:P.Shape}(F:P.Panel S)
local instance:Module P.frame.g.𝕜 F.Sock.Sig:=F.Sock.mod
private abbrev fst121:(F.Sock.prod F.Sock).Hom F.Sock:=LinearMap.fst ..
private abbrev snd121:(F.Sock.prod F.Sock).Hom F.Sock:=LinearMap.snd ..
end
section
variable {z}{j:StJ121}{w:Sample→BdR}(hw:Rep j (ptT z) w)
include hw
private lemma twin121 (p:HPrime){q:Sample→Nat.Primes}(hq:Rep j p q):
   Rep j z.cfg.twin (fun i=>(w i).1.1.twins):=by
 apply tTL
 · exact pM121 models_empty (z.bas (cbT hw).1 hq).2.1
 · rfl
private lemma proj121:
   Rep j z.portside (fun i=>fst121 (w i).2)∧Rep j z.starboard (fun i=>snd121 (w i).2):=by
 obtain ⟨hp,_,hs⟩:=cbT hw
 have h:Rep j z.feed.f (fun i=>(w i).1.1.frame):=mHr hp (fun P=>P.frame)
 constructor
 · apply dT
   · exact pM121 (pM121 (pM121 models_empty h) hs) hs
   · rfl
 · apply dT
   · exact pM121 (pM121 (pM121 models_empty h) hs) hs
   · rfl
private lemma zip121 {q:Sample→Nat.Primes}(hq:Rep j p q)
   {c:z.cfg.Cell p}{C:∀ i,(chA (w i).1.1 (q i)).Chip}(hc:Rep j c C)
   {u v:z.cfg.yarn c}{U V:∀ i,(C i).Vec (w i).1.1.L}(hu:Rep j u U)(hv:Rep j v V):
   Rep j (z.cfg.zip u v) (fun i=>Atlas.zip (U i) (V i)):=by
 obtain ⟨b,l,_⟩:=z.bas (cbT hw).1 hq
 apply dfT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 b l) hc) hu) hv
 · apply tTL
   · exact pM121 (pM121 b hc) (twin121 hw p hq)
   · rfl
 · rfl
end
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
lemma pigment_braces (D:z.specimen p x)(g:z.Via R z.Flash):
  z.pigment D g z.braces=
   z.cfg.zip (z.wave D (z.pull.comp (z.portside.comp g)))
    (z.wave D (z.pull.comp (z.starboard.comp g))):=by
 obtain ⟨⟨j,w,q,S,y,d,_,hw,hq,hu,hy,hd,_⟩⟩:=z.wvS D (z.pull.comp (z.portside.comp g))
 obtain ⟨hp,_,ht⟩:=cbT hw
 obtain ⟨a,G,hg⟩:=(viT (R:=R) (S:=z.Flash) hp hu (pair121 hw)).exists_rep g
 have h:=hw.reidx a
 obtain ⟨ha,hs,hv⟩:=cbT h
 have hq' :=hq.reidx a
 have hu' :=hu.reidx a
 have hy' :=hy.reidx a
 have hd' :=hd.reidx a
 have ht' :=pair121 h
 have hb:=bulls121 h
 have hl:=twin121 h p hq'
 have hm:=luR h ht' hb hl
 have hf:Rep a.stage z.braces (fun i=>(w (a i)).2.braces (.inl 0)):=by
  have res:=rBy h (fun t=>t.1.1.BandRead t.2.Seats t.1.1.twins t.2.twinHorn)
   (fun t=>t.2.braces (.inl 0)) hm
  exact res
 have hx:=pig121 h hq' hu' hy' hd' ht' hb hl hg hf
 have le:=cmpM ha hu' ht' hv hg (proj121 h).1
 have ri:=cmpM ha hu' ht' hv hg (proj121 h).2
 have h₁:=wvR h hq' hu' hy' hd' (cmpM ha hu' hv hs le (both122 h).1)
 have h₂:=wvR h hq' hu' hy' hd' (cmpM ha hu' hv hs ri (both122 h).1)
 have hr:=zip121 h hq' (cll h hq' hu' hy' hd') h₁ h₂
 exact (hx.eq_iff hr).mpr (Eventually.of_forall fun i=>
  (w (a i)).2.wave_braces (d (a i)) (G i) (.inl 0))
namespace Session
variable {z}{o:Obs z.G}(b:z.Session p o)
abbrev pointsTo (f:z.Wand b.port):z.Bit o:=z.H.act f b.pin
lemma wave_zero (hp:z.cfg.Has p) {f}(e:b.pointsTo f=0):
  ∀ᶠ D in b.filter,(Square.Params.Land.Holds z.cfg.sea (z.wave D f)):=by
 have s:b.Silent (z.feed.tap b.horn f):=by
  rw [Silent,z.mute_tap p b.cued]
  exact Zone.mem_ker.mpr ⟨b.mem,e⟩
 exact (b.sees_silent (FQ.Input.valid_tap f) s).mono (fun D=>z.wave_tap hp D f)
end Session
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Anchor
section
section
variable {G:Scale}{sigX:Sig G}{H:HX G sigX}{o:Obs G}
 {A B C D:sigX.Wire}
structure SpanIso (X:H.Zone A) (f:sigX.Arr A B) (Y:H.Zone B):Prop where
 onto:X.image f=Y
 dim:Y.dim=X.dim
namespace SpanIso
variable {X:H.Zone A}{f:sigX.Arr A B}{Y:H.Zone B}
 (h:SpanIso X f Y)
include h
lemma act {x:H.Pin o A}(m:((X).contains (x))):((Y).contains (H.act f x)):=by
 rw [← h.onto]; exact Zone.act_mem_image _ m
lemma lift {y:H.Pin o B}(m:((Y).contains (y))):∃x,(X).contains x∧H.act f x=y:=by
 rw [← h.onto] at m; exact Zone.mem_image.mp m
lemma inj {x y:H.Pin o A}(m:((X).contains (x)))(n:((X).contains (y)))
  (e:H.act f x=H.act f y):x=y:=by
 have b:X.ker f= ⊥ :=by
  have:=X.dim_ker_add_image f
  rw [h.onto,h.dim] at this
  exact Zone.dim_eq_zero.mp (by simpa using this)
 have a:((X.ker f).contains (x-y)):=
  Zone.mem_ker.mpr ⟨X.sub_mem m n,by simp [e]⟩
 rw [b,Zone.mem_bot] at a
 exact sub_eq_zero.mp a
lemma dim_image {U}(l:U≤X):(U.image f).dim=U.dim:=
 Zone.dim_image_of_inj fun _ m e=>h.inj (l m) X.zero_mem (by simp [e])
lemma mem {U}(l:U≤X){x:H.Pin o A}(m:((X).contains (x))):
  ((U.image f).contains (H.act f x))↔((U).contains (x)):=by
 refine ⟨fun a=> ?_,Zone.act_mem_image f⟩
 obtain ⟨y,n,e⟩:=Zone.mem_image.mp a
 exact h.inj (l n) m e ▸ n
lemma prod {U:H.Zone C}{g:sigX.Arr C D}{V:H.Zone D}
   (k:SpanIso U g V):SpanIso (X.prod U) (f.prod g) (Y.prod V):=by
 constructor
 · rw [Zone.image_prod,h.onto,k.onto]
 · rw [Zone.dim_prod,Zone.dim_prod,h.dim,k.dim]
end SpanIso
end
namespace Run
variable (z:Run)
abbrev draws:=z.pull.prod z.pull
variable [PrismAPI] [z.toPlayhouse.OffBook]
abbrev fleet (p:HPrime):=z.base.red₂ p (z.axis z.master)
lemma legal_fleet:Legal z.fleet:=
 legal_fun fun J _ hp=>
  Plot.app (Plot.app (z.base.legal_red₂.map hp) (legal_auto z.String J))
   (legal_auto (z.axis z.master) J)
variable [z.Starry]
lemma sail_iso (p) {x}(hx:z.Size x):
  SpanIso (z.flood p (z.sail x)) z.pull (z.base.red₂ p (z.axis x)):=by
 have h:=z.tapped_axis hx
 rw [axis,h.redImage]
 exact ⟨rfl,(h.red p).dim⟩
lemma anchor (p):SpanIso (z.flood p z.mast) z.pull (z.fleet p):=
 z.sail_iso p z.size_master
lemma anchors (p):
  SpanIso (z.flood p z.masts) z.draws ((z.fleet p).prod (z.fleet p)):=by
 rw [masts,z.flood_combine p z.aboard.toFeed z.aboard.toFeed]
 exact (z.anchor p).prod (z.anchor p)
lemma aboard_fleet (p) {x}(hx:z.Size x):
  z.base.red₂ p (z.axis x)≤z.fleet p:=
 z.base.Q.red_mono _ (z.widen hx z.size_master (AlmostLE.of_le hx.2))
end Run
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.SoloLane
section
namespace Run
variable (z:Run)
open Filter
variable [PrismAPI]
namespace Bench
variable {z}(b:z.Bench)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
private lemma rwD {j:StJ121}{a:Sample→plT}
  {f:z.Wand b.R}{w:∀ i,(a i).1.2.Hom (a i).1.1.1.2}
  (k:Rep j b.panX a)(hf:Rep j f w):
  Rep j (b.dye f) (fun i=>(a i).1.1.2.dye (a i).2 (w i)):=by
 have yy:=pHr (s:=b.panX) (fun q=>q.1.2.Hom q.1.1.1.2) b.viaX k hf
 exact rHr (s:=pairH b.panX (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX)
  (fun q=>q.1.1.1.2.Swab q.1.2) (fun q=>q.1.1.1.2.dye q.1.2 q.2)
  (b.swabX.trans (mHp b.panX (fun q=>q.1.2.Hom q.1.1.1.2) f b.viaX
   (fun q=>q.1.1.2.Swab q.2)).symm) yy

private lemma belt121 {j:StJ121}{a:Sample→plT}
  {A:z.Col}{U:∀ i,(a i).1.1.1.1.Col}{c:b.Swab}{x:∀ i,(potT (a i)).G}
  (k:Rep j b.panX a)(ha:Rep j A U)(h:Rep j c x):
  Rep j (b.belt A c) (fun i=>(a i).1.1.2.belt (U i) (x i)):=by
 have l:=aR (fun t=>t.1.1.1.1.Col) k ha
 have v:=aR (fun t=>t.1.1.1.2.Swab t.1.2) l h
 exact rBy v (fun t=>t.1.1.1.1.2.Swab t.1.1.2)
  (fun t=>t.1.1.1.1.2.belt t.1.2 t.2) h.type

open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
section
variable {j:StJ121}{w:Sample→BdR}{u:∀ i,(w i).1.1.Shape}
 {y:∀ i,(w i).1.1.Ore (u i)}{g:z.Via b.R z.Sock}{G:∀ i,(u i).Hom (w i).2.Sock}
 (hw:Rep j (ptT z) w)(hu:Rep j b.R.val u)(hy:Rep j b.x y)(hg:Rep j g G)
include hw hu hy hg
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
private lemma spun121 {a:z.Path}{A:∀ i,(w i).1.1.Path}(ha:Rep j a A):
 Rep j (b.dye ((z.spool a).comp g)) (fun i=>(w i).2.dye (y i) (((w i).2.spool (A i)).comp (G i))):=by
 obtain ⟨h,s,r⟩:=cbT hw
 have T:=aR (fun t=>t.1.1.1.Ore t.2) (aR (fun t=>t.1.1.Shape) hw hu) hy
 have a':=rBy (aR (fun t=>t.1.1.Path) hw ha) (fun t=>t.1.2.Sock.Hom t.1.1.2) (fun t=>t.1.2.spool t.2) (viT h r s)
 exact b.rwD T (cmpM h hu r s hg a')
set_option maxHeartbeats 1400000 in
private lemma inlet121 {i:z.Pod}{v:∀ i,(w i).1.1.Pad}(hi:Rep j i v):
 Rep j (b.dye ((z.spool (z.stepIn i)).comp g)) (fun i=>(w i).2.dye (y i) (((w i).2.spool (.inl (v i))).comp (G i))):=by
 have h:=(cbT hw).1
 have x:=aR (fun t:Production=>t.Pad) h hi
 have a:=rBy x (fun t=>t.1.Path) (fun t=>.inl t.2) (mHr h (fun t=>t.Path))
 exact b.spun121 hw hu hy hg a
end
section
variable {j:StJ121}{w:Sample→plT}
 {g:z.Via b.R z.Sock}{G:∀ i,(w i).1.2.Hom (w i).1.1.2.Sock}
 (M:Rep j b.panX w)(hw:Rep j (ptT z) (fun i=>(w i).1.1))
 (hu:Rep j b.R.val (fun i=>(w i).1.2))(hy:Rep j b.x (fun i=>(w i).2))(hg:Rep j g G)
include M hw hu hy hg
set_option maxRecDepth 48000 in
set_option maxHeartbeats 2900000 in
private lemma aside121 {i:z.Pod}{v:∀ i,(w i).1.1.1.1.Pad}(hi:Rep j i v)
 {d:b.Desks}{D:∀ i,(w i).1.1.1.1.Row (w i).2}(hd:Rep j d D)
 {s:Slot}{S:Sample→Stamp}(hs:Rep j s S):
 Tr j (∀ x,x≠i→b.wash d s (b.dye ((z.spool (z.stepIn x)).comp g)))
 (fun t=>∀ x,x≠v t→(w t).1.1.2.dye (w t).2 (((w t).1.1.2.spool (.inl x)).comp (G t))∈(w t).1.1.2.wash (D t) (S t)):=by
 refine tr_all z.Pod (fun i=>(w i).1.1.1.1.Pad)
  (fun x=>x≠i→b.wash d s (b.dye ((z.spool (z.stepIn x)).comp g)))
  (fun t x=>x≠v t→(w t).1.1.2.dye (w t).2 (((w t).1.1.2.spool (.inl x)).comp (G t))∈(w t).1.1.2.wash (D t) (S t)) hi.type ?_
 intro x q l h
 have w₁:=b.inlet121 (hw.reidx q) (hu.reidx q) (hy.reidx q) (hg.reidx q) h
 have w₂:=b.waR (M.reidx q) (hd.reidx q) (hs.reidx q) w₁
 have w₃:=tr_not _ _ (h.eq_iff (hi.reidx q))
 exact tr_arrow _ _ _ _ w₃ w₂
end
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
private lemma diff121 {j:StJ121}{a:Sample→plT}(M:Rep j b.panX a)
 {x y:b.Swab}{u v:∀ i,(a i).1.1.2.Swab (a i).2}(h:Rep j x u)(k:Rep j y v):
 Rep j (x-y) (fun i=>u i-v i):=Wire.rep_wsub (b.swabRep M) h k

variable [z.toPlayhouse.OffBook]
def bypass (i:z.Pod)(g:z.Via b.R z.Sock)(j:z.Pod):z.Via b.R z.String:=by
 let f:=(z.spool (z.stepIn j)).comp g
 have v:=b.viaX.trans (mHp b.panR (fun t=>t.1.1.1.Ore t.2) b.x b.poolX
  (fun t=>t.2.Hom t.1.1.2))
 let u:=pairH b.panR (fun t=>t.2.Hom t.1.1.2) f v
 have e:z.Pod=mapH u (fun t=>t.1.1.1.1.Pad):=by
  refine Eq.symm ((mHp b.panR (fun t=>t.2.Hom t.1.1.2) f v (fun t=>t.1.1.1.Pad)).trans ?_)
  refine (mHp (ptT z) (fun t=>t.1.1.Shape) b.R.val (pShape z) (fun t=>t.1.1.Pad)).trans ?_
  rw [← mHc (ptT z) (fun t=>t.1.1) (fun P:Production=>P.Pad),paT]
  rfl
 let r:=pairH u (fun t=>t.1.1.1.1.Pad) i e
 have h:z.Pod=mapH r (fun t=>t.1.1.1.1.1.Pad):=
  e.trans (mHp u (fun t=>t.1.1.1.1.Pad) i e (fun t=>t.1.1.1.1.Pad)).symm
 have w:=v.trans (mHp b.panR (fun t=>t.2.Hom t.1.1.2) f v (fun t=>t.2.Hom t.1.1.2)).symm
 have y:=w.trans (mHp u (fun t=>t.1.1.1.1.Pad) i e (fun t=>t.1.2.Hom t.1.1.1.2)).symm
 exact readH (pairH r (fun t=>t.1.1.1.1.1.Pad) j h) (fun t=>t.1.1.1.2.Hom t.1.1.1.1.1.2)
  (fun t=>if t.2=t.1.2 then 0 else t.1.1.2)
  (y.trans (mHp r (fun t=>t.1.1.1.1.1.Pad) j h (fun t=>t.1.1.2.Hom t.1.1.1.1.2)).symm)
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma side_off (i:z.Pod)(g:z.Via b.R z.Sock)
   (mute:∀ j,j≠i→z.C.act (z.spool (z.stepIn j)) (z.C.act g b.a)=0):
   ∀ᶠ d in b.rows,∀ j,j≠i→b.Off d ((z.spool (z.stepIn j)).comp g):=by
 have:=z.pod_small z.v
 obtain ⟨f,lf,hi,hj⟩:=WdB121.maskRow (K:=z.feed.sig) (T:=z.String)
   z.ticketNo z.row g i
 have e j (hne:j≠i):f j=(z.spool (z.stepIn j)).comp g:=by
   rw [hj j hne,z.row_col,Playhouse.seat_ticket]
 have off:=b.off_all f lf fun j=>by
   by_cases ne:j=i
   · rw [ne,hi]
     exact HX.act_zero_map _
   · rw [e j ne,ZeroCue,HX.act_comp,mute _ ne]
 exact off.mono (fun _ h j ne=>by rw [←e j ne]; exact h j)
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 48000 in
set_option synthInstance.maxSize 2048 in
private lemma soloCore121 {k g}(pr:z.Projects b.x (z.lot k) g)
   {f:Advert z.toPlayhouse}(stamp:f.Print k)(i:z.Pod)
   {d}(l:b.Late d)(side:∀ j,j≠i→b.Off d ((z.spool (z.stepIn j)).comp g)) 
   {j:StJ121}{w:Sample→plT}(M:Rep j b.panX w)
   (H:Rep j (ptT z) (fun i=>(w i).1.1))(U:Rep j b.R.val (fun i=>(w i).1.2))
   (Y:Rep j b.x (fun i=>(w i).2))
   {G:∀ i,(w i).1.2.Hom (w i).1.1.2.Sock}(V:Rep j g G)
   {D:∀ i,(w i).1.1.1.1.Row (w i).2}(L:Rep j d D)
   {K:∀ i,(w i).1.1.1.1.U}(J:Rep j k K)
   {F:∀ i,Flyer (w i).1.1.1.1.toScenery}(hf:Rep j f F)
   {I:∀ i,(w i).1.1.1.1.Pad}(hi:Rep j i I):
   b.wash d f.s (b.dye (z.push.comp g) -
    b.belt (f.A i) (b.dye ((z.spool (z.stepIn i)).comp g))):=by
 obtain ⟨P,S,R⟩:=cbT H
 have X:=aR (fun t=>t.1.Ore t.2) (aR (fun t=>t.Shape) P U) Y
 have E:=aR (fun t=>Flyer t.toScenery) P hf
 have Z:=aR (fun t=>t.1.U) E J
 have A:=rep_truth (mHr Z (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))
 have C:=rep_truth (mHr P (fun t=>t.Curtained))
 have D':=rep_truth (mHr (aR (fun t=>t.1.1.Row t.2) X L) (fun t=>t.1.1.1.Attends t.1.2 t.2))
 have O:=rBy (aR (fun t=>t.1.1.U) H J) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) (poT P R)
 have fr:Rep j z.feed.f (fun i=>(w i).1.1.1.1.frame):=mHr P Production.frame
 have B':Tr j (z.Projects b.x (z.lot k) g) (fun i=>FQ.Projects (w i).2 ((w i).1.1.2.lot (K i)) (G i)):=
  tr_readProp _ _ _ _ (pM121 (pM121 (pM121 (pM121 (pM121 (pM121 models_empty fr) U) R) Y) O) V)
 have Q:=mHr P (fun t=>t.Pad)
 have s:=mHr E (fun t=>t.2.s)
 have v:Rep j (0:z.Pod) (fun j=>(0:(w j).1.1.1.1.Pad)):=rBy P (fun t=>t.Pad) (fun _=>0) Q
 have vf:=aR (fun t:Production=>t.Pad) P v
 have o':=rBy vf (fun t=>t.1.Path) (fun t=>.inr t.2) (mHr P (fun t=>t.Path))
 have left:=b.spun121 H U Y V (a:=z.there) o'
 obtain ⟨_,l',k',_⟩:=z.bas P (rep_std j (⟨2,Nat.prime_two⟩:Nat.Primes))
 have col:=rep_arr (NF.rep_Gal k') (NF.rep_mat k' l' l')
 have ac:Rep j f.A (fun j=>(F j).A):=rBy E (fun t=>t.1.Pad→t.1.Col) (fun t=>t.2.A) (rep_arr Q col)
 have right:=b.belt121 M (rep_ieval Q col ac hi) (b.inlet121 H U Y V hi)
 have fin:=b.waR M L s (b.diff121 M left right)
 apply fin.mpr
 have asd:=b.aside121 M H U Y V hi L s
 have other:=asd.mp (fun j ne=>b.wash_off (side j ne) _)
 have c:=C.mp z.curtain
 have e':=A.mp stamp
 have l₁:=D'.mp (b.carries l)
 have p₁:=B'.mp pr
 filter_upwards [e',c,l₁,p₁,other] with t h₁ h₂ h₃ h₄ h₅
 have proof:=(w t).1.1.2.paints_one h₄ h₁ h₂ h₃ (I t) h₅
 exact proof
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 48000 in
set_option synthInstance.maxSize 2048 in
lemma solo_wash {k g}(pr:z.Projects b.x (z.lot k) g)
  {f:Advert z.toPlayhouse}(stamp:f.Print k)(i:z.Pod)
  {d}(l:b.Late d)(side:∀ j,j≠i→b.Off d ((z.spool (z.stepIn j)).comp g)):
  b.wash d f.s (b.dye (z.push.comp g) -
   b.belt (f.A i) (b.dye ((z.spool (z.stepIn i)).comp g))):=by
 obtain ⟨j,w,T⟩:=exists_rep_hy b.panX
 have t:Rep j b.panR (fun i=>(w i).1):=(bkT b.panR _ b.x b.poolX) ▸ mHr T Sigma.fst
 have hw:Rep j (ptT z) (fun i=>(w i).1.1):=(bkT (ptT z) _ b.R.val (pShape z)) ▸ mHr t Sigma.fst
 have hu:=snT (s:=ptT z) (x:=b.R.val) (fun q=>q.1.1.Shape) (pShape z) t
 have hy:=snT (s:=b.panR) (x:=b.x) (fun q=>q.1.1.1.Ore q.2) b.poolX T
 have B:=cbT hw
 have p:=B.1
 obtain ⟨e,G,hg⟩:=(viT (R:=b.R) (S:=z.Sock) p hu B.2.2).exists_rep g
 obtain ⟨m,D,hd⟩:=((show Rep j b.Desks _ from b.rowX.symm ▸ mHr T (fun t=>t.1.1.1.1.Row t.2)).reidx e).exists_rep d
 have h:=(p.reidx e).reidx m
 obtain ⟨n,K,hk⟩:=(mHr h (fun t=>t.U)).exists_rep k
 obtain ⟨o,F,hf⟩:=(mHr (h.reidx n) (fun t=>Flyer t.toScenery)).exists_rep f
 obtain ⟨r,I,hi⟩:=(mHr ((h.reidx n).reidx o) (fun t=>t.Pad)).exists_rep i
 have H:=((((hw.reidx e).reidx m).reidx n).reidx o).reidx r
 have U:=((((hu.reidx e).reidx m).reidx n).reidx o).reidx r
 have Y:=((((hy.reidx e).reidx m).reidx n).reidx o).reidx r
 have V:=(((hg.reidx m).reidx n).reidx o).reidx r
 have L:=((hd.reidx n).reidx o).reidx r
 have J:=(hk.reidx o).reidx r
 have M:=((((T.reidx e).reidx m).reidx n).reidx o).reidx r
 exact b.soloCore121 pr stamp i l side M H U Y V L J (hf.reidx r) hi
lemma solo_lane {k g}(pr:z.Projects b.x (z.lot k) g)
  {f:Advert z.toPlayhouse}(stamp:f.Print k)(fit:f.Fit)(i:z.Pod)
  (mute:∀ j,j≠i→z.C.act (z.spool (z.stepIn j)) (z.C.act g b.a)=0):
  b.echo f.s (z.C.act z.push (z.C.act g b.a))=
   b.tint f.s (f.A i) (b.echo f.s (z.C.act (z.spool (z.stepIn i)) (z.C.act g b.a))):=by
 have read a:=b.echo_spec f.s (b.mild (b.short_spool pr stamp (fit.nominal a)))
 rw [←HX.act_comp, ←HX.act_comp,show z.push=z.spool z.there from rfl,
  read z.there,read (z.stepIn i),tint_paint,paint_eq,soaked_iff]
 filter_upwards [b.late,b.side_off i g mute] with d l side
 exact b.solo_wash pr stamp i l side
end Bench
variable [z.toPlayhouse.OffBook]
lemma cart_playback (sale:z.NilSale)
  {c:Quote}{f:z.cfg.Cart}(hc:z.cfg.Client c)(hf:z.cfg.Filled c f)
  {p:z.C.Pin ⊤ _}(m:((z.cartzone c f).contains (p)))
  (i:Quota)(mute:∀ j,j≠i→p.fst.eval j=0):
  ∀ᶠ b:z.Bench in atTop,b.echo c.s p.snd=
   b.tint c.s (f i) (b.echo c.s (p.fst.eval i)):=by
 obtain ⟨a,h,rfl⟩:=Zone.mem_image.mp m
 have read j:(z.C.act z.wheel a).fst.eval j=z.C.act (z.spool (z.stepIn (z.seat j))) a:=by
  rw [wheel,HX.act_pair,Pin.fst_pair,Pin.eval, ← HX.act_comp,z.row_col j]
 simp only [read] at mute ⊢
 simp only [wheel,HX.act_pair,Pin.snd_pair]
 filter_upwards [Bench.lot h] with b q
 obtain ⟨g,pr,rfl⟩:=q
 rw [←z.cart_s c f]
 simpa only [Playhouse.cart_A,Playhouse.ticket_seat] using
  b.solo_lane pr (z.cart_print sale hc hf) (z.cart_fit hc hf) (z.seat i)
   (fun j ne=>by
    rw [←z.seat_ticket j]; apply mute
    exact fun e=>ne (by rw [←e,Playhouse.seat_ticket]))
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Stalls
section
namespace Run
variable (z:Run)
open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t:Slot}{x y:(fixed Real)}{A:z.Col}
section
omit [PrismAPI]
variable {G' :Scale}{kx:HX.Sig G'}{C' :HX G' kx}{X Y:C'.Obj}
lemma hull_eq (h:X.den= ⊥){R:C'.Zone X.wire}(le:R≤X.num):
  (X.hull R).zone=R:=by
 change (R ⊓ X.num) ⊔ X.den=R
 rw [h,sup_bot_eq,inf_eq_left.mpr le]
lemma den_prod (h:X.den= ⊥)(k:Y.den= ⊥):((HX.Obj.prod (X) (Y))).den= ⊥ :=by
 rw [←Zone.dim_eq_zero]
 change (X.den.prod Y.den).dim=_
 rw [Zone.dim_prod,h,k]; simp
end
def ribbon (s:Slot)(x y:(fixed Real))(A:z.Col):((HX.Obj.prod (z.V x) (z.V y))).Sub:=
 ((HX.Obj.prod (z.V x) (z.V y))).hull (z.pairzone s x y A)
lemma legal_ribbon:Legal z.ribbon:=
 legal_fun fun _ _ hs=>plot_fun fun _ a _ hx=>
  plot_fun fun _ b _ hy=>plot_fun fun J c _ hA=>
   Plot.app (Plot.app (HX.Obj.legal_hull J)
    (Plot.app (Plot.app (HX.Obj.legal_prod J) (z.sheets.legal_V.map ((hx.reindex b).reindex c)))
     (z.sheets.legal_V.map (hy.reindex c))))
    (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J)
     (legal_auto z.Sock J)) (legal_auto (Knobs.prod z.String z.String) J))
     (z.legal_cable.map
      (Plot.app (Plot.app (Plot.app (z.legal_cardKey.map (((hs.reindex a).reindex b).reindex c))
       ((hx.reindex b).reindex c)) (hy.reindex c)) hA))) (legal_auto z.both J))
lemma deny (x y):((HX.Obj.prod (z.V x) (z.V y))).den= ⊥ :=
 den_prod rfl rfl
variable [z.Starry] (hs:z.Lamp s)(hx:z.cfg.Strip x)(hy:z.cfg.Strip y)(ha:z.Handy A)
include hs hx hy ha
lemma ribbon_zone:(z.ribbon s x y A).zone=z.pairzone s x y A:=by
 refine hull_eq (z.deny ..) ?_
 change _≤(z.sheets.v x).prod (z.sheets.v y)
 rw [z.axis_strip hx,z.axis_strip hy]
 exact z.pairzone_le hs.1 (z.fits hx) (z.fits hy) ha
lemma ribbon_dim:
  (z.V x).dim+(z.V y).dim-(z.X s).dim≤(z.ribbon s x y A).dim:=by
 rw [z.sheet_dim hx,z.sheet_dim hy,z.sheet_dim hs.mu,
  ←mul_add,←mul_sub,Sub.dim,z.ribbon_zone hs hx hy ha,z.deny,Zone.dim_bot,sub_zero]
 exact z.pairzone_dim hs.1 (z.fits hx) (z.fits hy) ha
lemma ribbon_play {p:(z.V x).El ⊤}{q:(z.V y).El ⊤}
  (m:((z.ribbon s x y A).contains (p.pair q))):
  ∀ᶠ b:z.Bench in atTop,b.mark s q=b.tint s A (b.mark s p):=by
 rw [z.pair_sub,z.ribbon_zone hs hx hy ha] at m
 simpa only [Pin.fst_pair,Pin.snd_pair] using
  CardSound.playback ⟨hs.1,z.fits hx,z.fits hy,ha⟩ m
omit hy in
lemma ribbon_graph [Spectrum.WAPI]:
  (z.ribbon s x s.mu A).IsGraph ⊤ :=by
 let R:=z.ribbon s x s.mu A
 have vert:R.vert= ⊥ :=by
  apply eq_bot_iff.mpr
  rw [Sub.le_iff]
  intro q m
  rw [Sub.mem_bot]
  apply z.marked_ext hs
  filter_upwards [z.ribbon_play hs hx hs.mu ha (Sub.mem_vert.mp m)] with b e
  rw [e,Bench.mark_zero,map_zero,Bench.mark_zero]
 have dom:R.dom= ⊤ :=by
  have d:=z.ribbon_dim hs hx hs.mu ha
  change _≤R.dim at d
  rw [←R.dim_vert_add_dom,vert,Sub.dim_bot,zero_add,add_sub_cancel_right] at d
  exact Sub.eq_of_le_of_dim_ge le_top d
 rw [Sub.isGraph_iff,dom,vert]
 exact ⟨fun _ h=>h,fun _ h=>h⟩
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Letterhead
section
open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
local instance chipGroup121 {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} (c:A.Chip) (I:Type):AddCommGroup (c.Vec I):=
 inferInstanceAs (AddCommGroup (I→c.P.F))
local instance chipMod121 {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} (c:A.Chip) (I:Type):Module c.P.F (c.Vec I):=
 inferInstanceAs (Module c.P.F (I→c.P.F))
namespace Production.Panel
variable {P:Production}{S R:P.Shape}(F:P.Panel S)
 {p:Nat.Primes}{A:P.Port p}{x:P.Ore R}
 (D:P.Trial A x F.Seats)
variable [PrismAPI] {s:Stamp}{u w:ℝ}{a:P.Col}
 {k:P.U}{g:R.Hom F.Sock}
 (pr:Projects x (F.lot k) g)
 (stamp:(Flyer.single P.toScenery s u w a).Print (P.item k).sku P.tix)
 (cover:P.Curtained)(l:s.b≤P.bar)(safe:P.Safe s D.c)
include pr stamp cover l safe
lemma letter {r:A.Rod P.L P.L}(e:ℕ)
  (n:A.Note s r (fun _=>a))
  (pay:∀ t∈(A.berth (I:=P.L) s ⟨0,0⟩ D.c),(↑(D.c.P.uu ^ e):D.c.P.F) • r D.c t∈(A.berth (I:=P.L) s ⟨0,0⟩ D.c)):
  (↑(D.c.P.uu ^ e):D.c.P.F) •
   (r D.c (F.wave D (F.windward g))-F.wave D (F.leeward g))
    ∈A.ghost s D.c ⊔ A.sea P.L D.c:=by
 have eq:(A.berth (I:=P.L) s ⟨0,0⟩ D.c)=lanes P.L (D.c.room s).lat:=by
  rw [Atlas.berth,Cabin.berth_zero]; rfl
 obtain ⟨d,hd⟩:=Frost.exists_denomu a
 rw [uu_pow,← neg_sub _ (r D.c _),smul_neg]
 rw [eq,uu_pow] at pay
 exact neg_mem ((n D.c).duo (A.fits _ P.wf _) D.mem pay hd.1.ne' hd.2
  (F.post D pr stamp cover l safe hd))
end Production.Panel
end
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.SignalFlag
section
namespace Run
variable (z:Run)
abbrev Mask:=IPred z.feed.loc
variable [PrismAPI] {p:HPrime}

open NumberField
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter

private lemma restrict121 {A:Type*}{j:StJ121}{s:Hy A}{a:Sample→A}
  {P:A→Prop}{h:mapH s P=std True}(k:Rep j s a)(p:∀ i,P (a i)):
  Rep j (cutH s P h) (fun i=>(⟨a i,p i⟩:Subtype P)):=by
 apply rep_hy.mpr
 suffices ∀ u v:GermKit.G (Subtype P),GermKit.G.map Subtype.val u=GermKit.G.map Subtype.val v→u=v by
  apply this
  have e:=congrArg (germEquiv A) (show mapH (cutH s P h) Subtype.val=s from
   (cutH_exists s P h).choose_spec)
  rw [mapH,Equiv.apply_symm_apply,rep_hy.mp k] at e
  exact e
 intro u v e
 obtain ⟨j,x,y,ex,ey⟩:=GermKit.pair_surj u v
 rw [← ex,← ey] at e ⊢
 have t:GermKit.g j (fun i=>(x i).val)=GermKit.g j (fun i=>(y i).val):=e
 exact GermKit.geq.mpr ((GermKit.geq.mp t).mono fun _ q=>Subtype.ext q)

private lemma loc121 {z:Run}{j:StJ121}{a:Sample→Production}
   (h:Rep j z.p a):Rep j z.feed.loc (fun i=>(a i).frame.K.V):=by
 have f:Rep j z.feed.f (fun i=>(a i).frame):=mHr h (fun x=>x.frame)
 apply tTL
 · exact pM121 models_empty f
 · rfl

private abbrev signal121 (p:HPrime):=
 pairH (zipH (ptT z) p) (fun t=>t.1.1.1.Port t.2) (z.cfg.atlas p) (by
  obtain ⟨j,w,q,h,k⟩:=pair_rep_hy (ptT z) p
  exact payload_inj ((z.clR (cbT h).1 k).2.2.2.1.trans
   (mHr (Lift.rep_map₂ Prod.mk h k) (fun t=>t.1.1.1.Port t.2)).symm))

private abbrev signs121 (hp:z.cfg.Has p):=
 cutH (z.signal121 p) (fun t=>t.1.2∈t.1.1.1.1.primes) (by
  obtain ⟨j,w,q,h,k⟩:=pair_rep_hy (ptT z) p
  have a:=(cbT h).1
  have t:=aR (fun t=>t.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk h k)
   (z.clR a k).2.2.2.2
  exact ((mHr t (fun t=>t.1.2∈t.1.1.1.1.primes)).eq_iff (rep_std j True)).mpr
   (((hasR a k).mp hp).mono fun _ l=>eq_true l))

private abbrev SignalPort:=Σ t:BdR × Nat.Primes,t.1.1.1.Port t.2
private abbrev SignalTag:= {t:SignalPort // t.1.2∈t.1.1.1.1.primes}

private lemma sgR {z:Run}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
  (h:Rep j (ptT z) w)(k:Rep j p q)(hp:z.cfg.Has p)
  (l:∀ i,q i∈(w i).1.1.primes):Rep j (z.signs121 hp)
   (fun i=>(⟨⟨(w i,q i),chA (w i).1.1 (q i)⟩,l i⟩:SignalTag)):=by
 have u:=aR (fun t=>t.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk h k)
  (z.clR (cbT h).1 k).2.2.2.2
 exact restrict121 (P:=fun t:SignalPort=>t.1.2∈t.1.1.1.1.primes) u l

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
def morse (hp:z.cfg.Has p)(c:z.cfg.Cell p):z.feed.loc:=
 readH (pairH (z.signs121 hp) (fun t=>t.1.2.Chip) c (by
  obtain ⟨j,w,q,h,k⟩:=pair_rep_hy (ptT z) p
  obtain ⟨r,_,l⟩:=reindex_of_eventually ((hasR (cbT h).1 k).mp hp)
  exact payload_inj (((z.clR (cbT h).1 k).1.reidx r).trans
   (mHr (sgR (h.reidx r) (k.reidx r) hp l) (fun t=>t.1.2.Chip)).symm)))
  (fun t=>t.1.1.1.1.1.1.frame.K.V)
  (fun t=>t.1.1.1.1.1.1.emb t.1.2 t.2.v) (by
   obtain ⟨j,w,q,h,k⟩:=pair_rep_hy (ptT z) p
   have a:=(cbT h).1
   obtain ⟨r,_,l⟩:=reindex_of_eventually ((hasR a k).mp hp)
   obtain ⟨s,_,hc⟩:=((z.clR a k).1.reidx r).exists_rep c
   have v:=aR (fun t=>t.1.2.Chip) ((sgR (h.reidx r) (k.reidx r) hp l).reidx s) hc
   exact payload_inj ((((loc121 a).reidx r).reidx s).trans
    (mHr v (fun t=>t.1.1.1.1.1.1.frame.K.V)).symm))

private lemma mrR {z:Run}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
  {c:z.cfg.Cell p}{C:∀ i,(chA (w i).1.1 (q i)).Chip}
  (h:Rep j (ptT z) w)(k:Rep j p q)(hp:z.cfg.Has p)
  (l:∀ i,q i∈(w i).1.1.primes)(hc:Rep j c C):
  Rep j (z.morse hp c) (fun i=>(w i).1.1.emb (l i) (C i).v):=
 rBy (aR (fun t=>t.1.2.Chip) (sgR h k hp l) hc)
  (fun t=>t.1.1.1.1.1.1.frame.K.V) (fun t=>t.1.1.1.1.1.1.emb t.1.2 t.2.v)
  (loc121 (cbT h).1)

private lemma pred121 {I:NSA.Obj.{0}}{j:StJ121}{A:Sample→Type}
  {p:IPred I}{a:∀ i,A i→Prop}{x:I}{y:∀ i,A i}
  (h:Rep j p a)(m:Rep j x y):Tr j (x∈p) (fun i=>a i (y i)):=
 rep_truth (rep_ieval m.type (rep_std j Prop) h m)

private lemma place121 {z:Run}{j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   {f:IPred (z.cfg.k.fin p)}{F:∀ i,FinEmb (a i).K (q i)→Prop}
   (h:Rep j z.p a)(k:Rep j p q)(hf:Rep j f F):
   Rep j (z.cfg.placeFlag f) (fun i (c:(chA (a i) (q i)).Chip)=>F i c.v):=by
 apply dT
 · exact pM121 (z.bas h k).1 hf
 · rfl
variable (hp:z.cfg.Has p)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16384 in
lemma morse_exists (f:IPred (z.cfg.k.fin p)):
   ∃m:z.Mask,∀ c,c∈z.cfg.placeFlag f↔z.morse hp c∈m:=by
 obtain ⟨j,w,q,h,k⟩:=pair_rep_hy (ptT z) p
 have a:=(cbT h).1
 obtain ⟨r,_,l⟩:=reindex_of_eventually ((hasR a k).mp hp)
 obtain ⟨s,F,hf⟩:=(rep_arr ((NF.rep_fin (z.bas a k).2.2.1 k).reidx r)
   (rep_std _ Prop)).exists_rep f
 have H:=(h.reidx r).reidx s
 have K:=(k.reidx r).reidx s
 have A:=(cbT H).1
 have B:=sgR H K hp (fun i=>l (s i))
 have t:=aR (fun v=>FinEmb v.1.1.1.1.1.K v.1.1.2→Prop) B hf
 have m:=rBy t (fun v=>v.1.1.1.1.1.1.frame.K.V→Prop)
   (fun v i=> ∃u,v.2 u∧v.1.1.1.1.1.1.emb v.1.2 u=i)
   (rep_arr (loc121 A) (rep_std _ Prop))
 let M:=rrD t (fun v=>v.1.1.1.1.1.1.frame.K.V→Prop)
   (fun v i=> ∃u,v.2 u∧v.1.1.1.1.1.1.emb v.1.2 u=i)
   (rep_arr (loc121 A) (rep_std _ Prop))
 refine ⟨M,fun c=> ?_⟩
 obtain ⟨d,u,hc⟩:=(z.clR A K).1.exists_rep c
 have g:=mrR (H.reidx d) (K.reidx d) hp (fun i=>l (s (d i))) hc
 apply (pred121 ((place121 A K hf).reidx d) hc).trans
 apply Iff.trans _ (pred121 (m.reidx d) g).symm
 constructor
 · intro h
   exact h.mono fun _ p=> ⟨_,p,rfl⟩
 · intro h
   filter_upwards [h] with i hi
   obtain ⟨v,hv,e⟩:=hi
   exact ((w (r (s (d i)))).1.1.emb (l (s (d i)))).injective e ▸ hv
variable {R U:z.feed.sig.Wire}
abbrev blind (u:z.Horn U)(m:z.Mask):=z.feed.blind u m

private lemma call121 {z:Run}{j:StJ121}{P:Sample→Production}
   {R:z.feed.sig.Wire}{X:∀ i,(P i).Shape}{r:z.Horn R}{B:∀ i,Voice (X i)}
   (h:Rep j z.p P)(x:Rep j R.val X)(b:Rep j r B):
   Rep j (z.Call r) (fun i=>(P i).frame.Cmd (B i)):=by
 have f:Rep j z.feed.f (fun i=>(P i).frame):=mHr h (fun t=>t.frame)
 apply tTL
 · exact pM121 (pM121 (pM121 models_empty f) x) b
 · rfl

private lemma blind121 {z:Run}{j:StJ121}{P:Sample→Production}
   {R:z.feed.sig.Wire}{X:∀ i,(P i).Shape}{r:z.Horn R}{B:∀ i,Voice (X i)}
   {m:z.Mask}{M:∀ i,(P i).frame.K.V→Prop}
   (h:Rep j z.p P)(x:Rep j R.val X)(b:Rep j r B)(k:Rep j m M):
   Rep j (z.blind r m) (fun i=>(P i).frame.blind (B i) (M i)):=by
 have f:Rep j z.feed.f (fun i=>(P i).frame):=mHr h (fun t=>t.frame)
 apply dfT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 models_empty f) x) b) k
 · exact call121 h x b
 · rfl

set_option maxHeartbeats 1100000 in
private lemma relay121 {z:Run}{j:StJ121}{P:Sample→Production}
  {R S:z.feed.sig.Wire}{x y:∀ i,(P i).Shape}
  {r:z.Horn R}{s:z.Horn S}{b:∀ i,Voice (x i)}{c:∀ i,Voice (y i)}
  {g:z.Via R S}{d:∀ i,(x i).Hom (y i)}
  {a:z.Call r}{u:z.Call s}{j₁:∀ i,(P i).frame.Cmd (b i)}{j₂:∀ i,(P i).frame.Cmd (c i)}
  (A:Rep j z.p P)(Y:Rep j R.val x)(X:Rep j r b)(W:Rep j S.val y)
  (U:Rep j s c)(Z:Rep j g d)(O:Rep j a j₁)(cut:Rep j u j₂):
  Tr j (z.Relay g a u) (fun i=>(P i).Relay (d i) (j₁ i) (j₂ i)):=by
 have i₀:=aR (fun P:Production=>P.Shape) A Y
 have i₁:=aR (fun t:Σ P:Production,P.Shape=>FQ.Voice t.2) i₀ X
 have j₀:=aR (fun t=>t.1.1.Shape) i₁ W
 have i₂:=aR (fun t=>FQ.Voice t.2) j₀ U
 have i₃:=aR (fun t=>t.1.1.1.2.Hom t.1.2) i₂ Z
 have i₄:=aR (fun t=>t.1.1.1.1.1.frame.Cmd t.1.1.1.2) i₃ O
 have i₅:=aR (fun t=>t.1.1.1.1.1.1.frame.Cmd t.1.1.2) i₄ cut
 have out:=rep_truth (mHr i₅ (fun t=>t.1.1.1.1.1.1.1.Relay t.1.1.2 t.1.2 t.2))
 exact out

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1900000 in
lemma wave_mask {x:z.Pool R}(D:z.specimen p x)
  {r:z.Horn R}{u:z.Horn U}{g:z.Via R U}
  {m:z.Mask}{a:z.Call r}(e:z.Relay g a (z.blind u m))
  (s:z.Sees D a)(h:z.morse hp (z.cell D)∈m)
  (f:z.Wand U):
  (Square.Params.Land.Holds z.cfg.sea (z.wave D (f.comp g))):=by
 obtain ⟨⟨j,w,q,S,y,d,_,hw,hq,hS,hy,hd,_⟩⟩:=z.wvS D (f.comp g)
 obtain ⟨P,L,_⟩:=cbT hw
 obtain ⟨t,V,hV⟩:=hS.type.exists_rep U.val
 obtain ⟨b,B,hB⟩:=((vce P hS).reidx t).exists_rep r
 let tb:=t.comp b
 obtain ⟨c,C,hC⟩:=(call121 (P.reidx tb) (hS.reidx tb) hB).exists_rep a
 let bc:=b.comp c
 obtain ⟨l,Z,hZ⟩:=((vce (P.reidx t) hV).reidx bc).exists_rep u
 let r₁:=bc.comp l
 obtain ⟨k,G,hG⟩:=((viT (P.reidx t) (hS.reidx t) hV).reidx r₁).exists_rep g
 let r₂:=r₁.comp k
 obtain ⟨n,F',hF⟩:=((viT (P.reidx t) hV (L.reidx t)).reidx r₂).exists_rep f
 let r₃:=t.comp (r₂.comp n)
 obtain ⟨o,M,hM⟩:=(rep_arr ((loc121 P).reidx r₃) (rep_std _ Prop)).exists_rep m
 obtain ⟨v,_,lq⟩:=reindex_of_eventually ((hasR (P.reidx (r₃.comp o)) (hq.reidx (r₃.comp o))).mp hp)
 let nv:=n.comp (o.comp v)
 let kv:=k.comp nv
 let lv:=l.comp kv
 let z₁:=c.comp lv
 let z₂:=b.comp z₁
 let z₃:=t.comp z₂
 have T:=hw.reidx z₃
 have J:=hq.reidx z₃
 have Y:=hS.reidx z₃
 have R:=hy.reidx z₃
 have E:=hd.reidx z₃
 have A:=P.reidx z₃
 have W:=hV.reidx z₂
 have U:=hZ.reidx kv
 have X:=hB.reidx z₁
 have N:=hM.reidx v
 have O:=hC.reidx lv
 have Z:=hG.reidx nv
 have F:=hF.reidx (o.comp v)
 have G:=cmpM A Y W (L.reidx z₃) Z F
 have tag:=cll T J Y R E
 have mark:=mrR T J hp lq tag
 have cut:=blind121 A W U N
 have rel:=(relay121 A Y X W U Z O cut).mp e
 apply (hdR A J tag (seaRep122 A J) (wvR T J Y R E G)).mpr
 filter_upwards [rel,(sees121 T J Y R E X O).mp s,(pred121 N mark).mp h] with i he hs hm
 exact (w (z₃ i)).2.wave_mask (d (z₃ i)) (lq i) he hs hm (F' (o (v i)))
open Filter
variable {z}{o:Obs z.G}
lemma Session.Access.blind {b d:z.Session p o} {g}
  (k:b.Access d g) {m}(h:d.Silent (z.blind d.horn m))
  (f:z.Wand d.port):
  ∀ᶠ D in b.filter,z.morse hp (z.cell D)∈m→
   (Square.Params.Land.Holds z.cfg.sea (z.wave D (f.comp g))):=by
 obtain ⟨a,v,e,s⟩:=k.listen (FQ.Input.valid_blind m)
 exact (b.sees_silent v (s.mpr h)).mono fun D saw seen=>
  z.wave_mask hp D e saw seen f
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.TransferColor
section
namespace Run.Bench
variable [PrismAPI] {z:Run}{p:HPrime}
 (b:z.Bench)(D:z.specimen p b.x)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter

private lemma vecSub121 {j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hq:Rep j p q)
   {c:z.cfg.Cell p}{C:∀ i,(chA (a i) (q i)).Chip}
   {u v:z.cfg.yarn c}{U V:∀ i,(C i).Vec (a i).L}
   (hc:Rep j c C)(h:Rep j u U)(k:Rep j v V):
   Rep j (u-v) (fun i=>Atlas.vecSub (U i) (V i)):=by
 obtain ⟨b,l,_⟩:=z.bas ha hq
 apply dT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 b l) hc) h) k
 · rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma wave_diff {f g h}(e:b.dye h=b.dye f-b.dye g):
  z.wave D h=z.wave D f-z.wave D g:=by
 obtain ⟨⟨j,w,q,S,y,d,A,hw,hq,hu,hy,hd,hf⟩⟩:=z.wvS D f
 obtain ⟨r,B,hg⟩:=hf.type.exists_rep g
 obtain ⟨s,C,hh⟩:=hg.type.exists_rep h
 have W:=(hw.reidx r).reidx s
 have Q:=(hq.reidx r).reidx s
 have U:=(hu.reidx r).reidx s
 have Y:=(hy.reidx r).reidx s
 have T:=(hd.reidx r).reidx s
 have F:=(hf.reidx r).reidx s
 have G:=hg.reidx s
 have X:=aR (fun t=>t.1.1.1.Ore t.2) (aR (fun t=>t.1.1.Shape) W U) Y
 have eq:=((Wire.rep_wadd (b.swabRep X) (b.rwD X hh) (b.rwD X G)).eq_iff
  (b.rwD X F)).mp (eq_sub_iff_add_eq.mp e)
 apply ((wvR W Q U Y T hh).eq_iff (vecSub121 (cbT W).1 Q (cll W Q U Y T)
  (wvR W Q U Y T F) (wvR W Q U Y T G))).mpr
 filter_upwards [eq] with i k
 exact (w (r (s i))).2.wave_diff (d (r (s i))) (eq_sub_iff_add_eq.mpr k)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private lemma nib121 {j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hq:Rep j p q)
   {M:z.cfg.mat}{m:∀ i,Matrix (a i).L (a i).L (a i).K}(hm:Rep j M m):
   Rep j (z.cfg.nib (p:=p) M) (fun i=>(chA (a i) (q i)).nib (m i)):=by
 obtain ⟨base,l,_⟩:=z.bas ha hq
 apply dT
 · exact models_assumeProof
     ((e:(Σ _:(Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
       ∀ q:Nat.Primes,Atlas t.1.1.1.2 q t.1.2 t.2),Type))×Matrix e.2 e.2 e.1.1.1.1.1.2.K)
     (fun t=>Finite t.1.2) _ _ z.cfg.finite.out
     (fun i=>⟨⟨point122 (a i) (q i),(a i).L⟩,m i⟩)
     (fun i=>(a i).finite) (pM121 (pM121 base l) hm)
 · congr 1

private lemma hit121 {j:StJ121}{a:Sample→Production}{q:Sample→Nat.Primes}
   (ha:Rep j z.p a)(hq:Rep j p q)
   {c:z.cfg.Cell p}{C:∀ i,(chA (a i) (q i)).Chip}
   {r:z.cfg.Pen p}{R:∀ i,(chA (a i) (q i)).Rod (a i).L (a i).L}
   {u:z.cfg.yarn c}{U:∀ i,(C i).Vec (a i).L}
   (hc:Rep j c C)(hr:Rep j r R)(h:Rep j u U):
   Rep j (r.hit u) (fun i=>R i (C i) (U i)):=by
 obtain ⟨b,l,_⟩:=z.bas ha hq
 apply dT
 · exact pM121 (pM121 (models_push _ _ _ _ _ _ _
     (pM121 (pM121 b l) l) hr) hc) h
 · rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma wave_nib {M:z.cfg.mat} {f g}
  (e:b.dye g=b.belt (z.cfg.vert M) (b.dye f)):
  z.wave D g=(z.cfg.nib M).hit (z.wave D f):=by
 obtain ⟨⟨j,w,q,S,y,d,A,hw,hq,hu,hy,hd,hf⟩⟩:=z.wvS D f
 obtain ⟨r,B,hg⟩:=hf.type.exists_rep g
 obtain ⟨_,l,k,_⟩:=z.bas (cbT hw).1 hq
 obtain ⟨s,N,hm⟩:=((NF.rep_mat k l l).reidx r).exists_rep M
 have W:=(hw.reidx r).reidx s
 have Q:=(hq.reidx r).reidx s
 have U:=(hu.reidx r).reidx s
 have Y:=(hy.reidx r).reidx s
 have T:=(hd.reidx r).reidx s
 have F:=(hf.reidx r).reidx s
 have G:=hg.reidx s
 have P:=(cbT W).1
 have v:=rep_iconst (NF.rep_Gal ((k.reidx r).reidx s)) hm.type hm
 have X:=aR (fun t=>t.1.1.1.Ore t.2) (aR (fun t=>t.1.1.Shape) W U) Y
 have eq:=((b.rwD X G).eq_iff (b.belt121 X v (b.rwD X F))).mp e
 apply ((wvR W Q U Y T G).eq_iff (hit121 P Q (cll W Q U Y T)
  (nib121 P Q hm) (wvR W Q U Y T F))).mpr
 filter_upwards [eq] with i k
 exact (w (r (s i))).2.wave_nib (d (r (s i))) (M:=N i) k
end Run.Bench
end
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Raft
section
namespace Run
variable (z:Run)
lemma by_unit {d:z.G.R}{w:(fixed Real)}
  (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v d.val (z.strings*w))):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((d / z.base.unit).val) w):=by
 have p:=zero_lt_one.trans_le z.strings_spec.1
 have m:z.G.Mod z.strings⁻¹:=B35.down z.G.mod_one (inv_pos.mpr p).le
  (inv_le_one_of_one_le₀ z.strings_spec.1)
 have e:d / z.base.unit=z.G.res (d.val / z.strings):=by
  rw [z.unit,Scale.res_div d.mod z.strings_spec.2.2 (C38.nz m p),Scale.res_val]
 rw [e]
 have n:z.G.Mod (d.val / z.strings):=by
  rw [div_eq_mul_inv]
  exact d.mod.mul m
 refine AlmostEq.trans (AlmostEq.symm (Scale.res_approx n)) ?_
 have k:=AlmostEq.mul_left h m
 rw [inv_mul_cancel_left₀ p.ne'] at k
 rw [div_eq_inv_mul]
 exact k
variable [PrismAPI] [z.toPlayhouse.OffBook] {p:HPrime}
abbrev raft (X:z.cfg.soil p):=(z.lock z.mast z.halyard X).image z.pull
abbrev raft₂ (X:z.cfg.ground p):=(z.lock z.masts z.braces X).image z.draws
omit [z.toPlayhouse.OffBook] in
private lemma legal_lock_im {I:NSA.Obj.{0}}
  {R T:z.feed.sig.Wire}
  (a:∀ p,z.cfg.Land p I→z.H.Zone R)(ha:Legal a)(b:z.Via R T):
  Legal (fun p X=>(a p X).image b):=by
 apply legal_fun
 intro D p hp
 apply plot_fun
 intro J r x hx
 exact ((((Zone.legal_image (C:=z.H)).map (legal_auto R J)).app (legal_auto T J)).app
  (((ha.map hp).reindex r).app hx)).app (legal_auto b J)
lemma legal_raft:Legal (@raft z _ _):=by
 exact z.legal_lock_im _ (z.lock_legal z.aboard z.halyard) _
lemma legal_raft₂:Legal (@raft₂ z _ _):=by
 exact z.legal_lock_im _ (z.lock_legal z.together z.braces) _
variable [z.Starry]
lemma raft_le (X:z.cfg.soil p):z.raft X≤z.fleet p:=
 (Zone.image_mono _ (z.lock_le z.aboard ..)).trans (z.anchor p).onto.le
lemma raft₂_le (X:z.cfg.ground p):z.raft₂ X≤(z.fleet p).prod (z.fleet p):=
 (Zone.image_mono _ (z.lock_le z.together ..)).trans (z.anchors p).onto.le
lemma raft_sea (hp:z.cfg.Has p):z.raft (p:=p) z.cfg.sea= ⊥ :=by
 rw [raft,z.lock_sea z.laden hp,Zone.image_bot]
variable [Spectrum.WAPI] (g:Provisions z.p)
include g
lemma raft_earth (hp:z.cfg.Has p):z.raft (p:=p) z.cfg.earth=z.fleet p:=by
 rw [raft,z.lock_earth g z.laden hp,(z.anchor p).onto]
lemma raft_dim (hp:z.cfg.Has p){X:z.cfg.soil p}(h:z.cfg.sea≤X):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((z.raft X).dim/z.base.unit).val) (z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))):=by
 rw [raft,(z.anchor p).dim_image (z.lock_le z.aboard ..)]
 exact z.by_unit (z.weight_lock g z.laden hp h)
lemma raft₂_dim (hp:z.cfg.Has p){X:z.cfg.ground p}(h:z.cfg.sea≤X):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((z.raft₂ X).dim/z.base.unit).val) (z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))):=by
 have k:=(z.anchors p).dim_image (z.lock_le z.together z.braces X)
 change (z.raft₂ X).dim=(z.lock z.masts z.braces X).dim at k
 rw [k]
 exact z.by_unit (z.weight_lock g z.laden₂ hp h)
end Run
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Intermission
section
namespace Run
variable (z:Run)
open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t:Slot}{x y:(fixed Real)}{A:z.Col}
variable [z.Starry] [Spectrum.WAPI]
open scoped Classical in
def castLine (s:Slot)(x:(fixed Real))(A:z.Col):(HX.Hom (z.V x) (z.X s)):=
 if h:z.Lamp s∧z.cfg.Strip x∧z.Handy A then
  (z.ribbon s x s.mu A).toHom (z.ribbon_graph h.1 h.2.1 h.2.2)
 else 0
lemma legal_castLine:Legal z.castLine:=by
 classical
 unfold castLine
 refine legal_fun fun _ _ hs=>plot_fun fun _ r _ hx=>plot_fun fun J q _ ha=> ?_
 have hs' :=(hs.reindex r).reindex q
 have hx' :=hx.reindex q
 have ht:=Lift.plot_map Stamp.t hs'
 have hb:=Lift.plot_map Stamp.toBand hs'
 have hm:=Lift.plot_map₂ (fun x y:ℝ=>x*y) ht (Lift.plot_map Band.ell hb)
 have hl {I:Probe} {x y:I→fixed Real} (a:Plot x) (b:Plot y):
     Plot (fun i=>x i≤y i):=
   legal_truth.map (Lift.plot_map₂ (fun u v:ℝ=>u≤v) a b)
 have price:Legal z.high.priceB:=by
   refine legal_fun fun W u hu=> ?_
   have total:Plot (fun i=>NF.total (u i)):=by
     unfold NF.total
     apply Transfer.Prog.plot_read
     apply Transfer.Prog.plot_push
     · exact legal_auto _ W
     · exact hu
   exact Lift.plot_map₂ (fun x y:ℝ=>x / y) total (legal_auto (z.high.n:fixed Real) W)
 have large:=legal_auto z.master J
 have spot:=(legal_and.map (hl ht large)).app
   ((legal_and.map (hl (Lift.plot_map Band.b hb) large)).app
     (hl (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.a hb)) large))
 have lamp:=(legal_and.map spot).app (hl ht (legal_auto z.bar J))
 have strip:=(legal_and.map (hl (legal_auto (0:fixed Real) J) hx')).app
   (hl hx' (legal_auto z.cfg.bar J))
 have handy:=hl (price.map ha) large
 have xx:=z.sheets.legal_V.map hx'
 have yy:=z.sheets.legal_X.map hs'
 have rr:=(((z.legal_ribbon.map hs').app hx').app hm).app ha
 refine plot_dite ((legal_and.map lamp).app ((legal_and.map strip).app handy)) ?_ ?_
 · refine plot_fun fun V t h _=> ?_
   exact Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_toHom V)
     (xx.reindex t)) (yy.reindex t)) (rr.reindex t)) (plot_proof fun i=>
       z.ribbon_graph (h i).1 (h i).2.1 (h i).2.2)
 · exact plot_fun fun V t _ _=>
     Plot.app (Plot.app (Hom.legal_zero V) (xx.reindex t)) (yy.reindex t)
lemma cast_graph (hs:z.Lamp s)(hx:z.cfg.Strip x)(ha:z.Handy A):
  (z.castLine s x A).graph=z.ribbon s x s.mu A:=by
 rw [castLine,dite_eq_left ⟨hs,hx,ha⟩,Sub.graph_toHom]
lemma cast_zone (hs:z.Lamp s)(hx:z.cfg.Strip x)(ha:z.Handy A):
  (z.castLine s x A).graph.zone=z.pairzone s x s.mu A:=by
 rw [z.cast_graph hs hx ha,z.ribbon_zone hs hx hs.mu ha]
lemma cast_mark (hs:z.Lamp s)(hx:z.cfg.Strip x)(ha:z.Handy A)
  (p:(z.V x).El ⊤):
  ∀ᶠ b:z.Bench in atTop,
   b.mark s (z.castLine s x A p)=b.tint s A (b.mark s p):=by
 apply z.ribbon_play hs hx hs.mu ha
 rw [←z.cast_graph hs hx ha]
 exact Hom.pair_mem_graph.mpr rfl
abbrev ev (s:Slot)(x:(fixed Real)):(HX.Hom (z.V x) (z.X s)):=z.castLine s x 1
abbrev br (s:Slot)(A:z.Col):(HX.Hom (z.X s) (z.X s)):=z.castLine s s.mu A
abbrev res (s t:Slot):(HX.Hom (z.X s) (z.X t)):=z.ev t s.mu
lemma legal_ev:Legal z.ev:=
 legal_fun fun _ _ hs=>plot_fun fun J r _ hx=>
  Plot.app (Plot.app (z.legal_castLine.map (hs.reindex r)) hx) (legal_auto (1:z.Col) J)
lemma legal_br:Legal z.br:=
 legal_fun fun _ _ hs=>plot_fun fun J r _ ha=>
  Plot.app (Plot.app (z.legal_castLine.map (hs.reindex r))
   (Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map Stamp.t (hs.reindex r))
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand (hs.reindex r))))) ha
lemma legal_res:Legal z.res:=
 legal_fun fun _ _ hs=>plot_fun fun _ r _ ht=>
  Plot.app (z.legal_ev.map ht)
   (Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map Stamp.t (hs.reindex r))
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand (hs.reindex r))))
lemma ev_mark (hs:z.Lamp s)(hx:z.cfg.Strip x)(p:(z.V x).El ⊤):
  ∀ᶠ b:z.Bench in atTop,b.mark s (z.ev s x p)=b.mark s p:=
 (z.cast_mark hs hx z.handy_one p).mono (fun b h=>h.trans (b.tint_one ..))
lemma br_mark (hs:z.Lamp s)(ha:z.Handy A)(p:(z.X s).El ⊤):
  ∀ᶠ b:z.Bench in atTop,b.mark s (z.br s A p)=b.tint s A (b.mark s p):=
 z.cast_mark hs hs.mu ha p
lemma res_mark (hs:z.Lamp s)(le:t≤ s)(p:(z.X s).El ⊤):
  ∀ᶠ b:z.Bench in atTop,b.mark t (z.res s t p)=b.mark t p:=
 z.ev_mark (hs.mono le) hs.mu p
lemma ev_self (hs:z.Lamp s):z.ev s s.mu=Hom.id _:=by
 apply HX.Hom.ext
 intro p
 rw [Hom.id_apply]
 exact z.marked_ext hs (z.ev_mark hs hs.mu p)
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.SignalLamp
section
namespace Run.Session
open Filter
variable {z:Run}{p:HPrime}{o:Obs z.G}(b:z.Session p o)
abbrev bench:z.Bench:=
 ⟨b.port,b.load,b.cued.toFeed,0,Zone.zero_mem _⟩
open Classical in
def canes (x:z.Bit o):z.Wand b.port:=
 if h:∃f,b.bench.Mild f∧b.pointsTo f=x then h.choose else 0
variable [PrismAPI]
def color (D:z.specimen p b.load)(x:z.Bit o):z.cfg.yarn (z.cell D):=
 z.wave D (b.canes x)
lemma color_earth (D) (x):(Square.Params.Land.Holds z.cfg.earth (b.color D x)):=
 z.wave_earth ..
variable [z.toPlayhouse.OffBook] (hp:z.cfg.Has p)
include hp
lemma match_wave {f g}(h:b.bench.Mild f)(k:b.bench.Mild g)
  (e:b.pointsTo f=b.pointsTo g):
  ∀ᶠ D in b.filter,(Square.Params.Land.Holds z.cfg.sea (z.wave D f-z.wave D g)):=by
 have ew:b.pointsTo (f-g)=0:=by rw [pointsTo,HX.act_sub_map]; exact sub_eq_zero.mpr e
 filter_upwards [b.wave_zero hp ew] with D hd
 rwa [← b.bench.wave_diff D (b.bench.tight_diff le_rfl h k).2]
lemma spec {f}(h:b.bench.Mild f):
  ∀ᶠ D in b.filter,Same z.cfg.sea (b.color D (b.pointsTo f)) (z.wave D f):=by
 have a:∃g,b.bench.Mild g∧b.pointsTo g=b.pointsTo f:= ⟨f,h,rfl⟩
 simp only [color,canes,dite_eq_left a]
 exact b.match_wave hp a.choose_spec.1 h a.choose_spec.2
lemma spec_diff {f g}(h:b.bench.Short f)(k:b.bench.Short g):
  ∀ᶠ D in b.filter,Same z.cfg.sea (b.color D (b.pointsTo f-b.pointsTo g))
   (b.color D (b.pointsTo f)-b.color D (b.pointsTo g)):=by
 have n:1≤(z.n:fixed ℝ):=by
  rw [z.facts.2.1]
  simpa only [abs_one,abs_of_pos (Q_pos _)] using (Q_large 1000000000).2.abs_lt.le
 have r:1≤z.loud:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ z.upper.1) n
 obtain ⟨d,e⟩:=b.bench.tight_diff (w:=z.loud) (by linarith only [r]) h k
 filter_upwards [b.spec hp (b.bench.tight_mono (by linarith only [r]) d),
  b.spec hp (b.bench.mild h),b.spec hp (b.bench.mild k)]
  with D l s t
 rw [b.bench.wave_diff D e,pointsTo,HX.act_sub_map] at l
 exact l.trans (s.sub t).symm
lemma spec_track {u v A}(ok:z.cfg.Pass u v A)
  {f}(h:b.bench.Short f):
  ∀ᶠ D in b.filter,Same z.cfg.sea
   ((z.cfg.nib A).hit (b.color D (b.pointsTo f)))
   (b.color D (z.H.act (z.base.track A) (b.pointsTo f))):=by
 obtain ⟨d,e⟩:=b.bench.dye_track ok h
 filter_upwards [b.spec hp d,b.spec hp (b.bench.mild h)] with D l s
 rw [b.bench.wave_nib D e,pointsTo,HX.act_comp] at l
 exact (s.hit (z.cfg.nib_sea ok.ok)).trans l.symm
end Run.Session
end
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Swell
section
namespace Run
variable (z:Run){R:z.feed.sig.Wire}{r:z.Horn R}{o:Obs z.G}
lemma muted_wait {x:z.Pool R}{p:HPrime}{y:z.H.Pin o R}
  (q:z.Cued x r)(m:((z.flood p x).contains (y))){u:z.Call r}(v:z.Valid u)
  {a}(pos:0≤a)(mod:z.G.Mod a):
  ((z.mute p x u).contains (y.roll (z.G.res a)))↔((z.mute p x (z.feed.waitCmd u a)).contains (y)):=by
 rw [mute,mute,z.press.mute_wait _ q.listen v pos mod,Zone.mem_rollPre,and_iff_right m]
variable [PrismAPI] [z.toPlayhouse.OffBook]
 {I:NSA.Obj.{0}} [fin:HFinite I]
 {p:HPrime}{d:z.cfg.Pulse p}{t:z.G.R}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
section
variable {z}{j:StJ121}{w:Sample→BdR}{q:Sample→Nat.Primes}
 {u:∀ i,(w i).1.1.Shape}{b:∀ i,Voice (u i)}{J:Sample→Type}
 (W:Rep j (ptT z) w)(Q:Rep j p q)(U:Rep j R.val u)(B:Rep j r b)
 {x:z.Pool R}{y:∀ i,(w i).1.1.Ore (u i)}(Y:Rep j x y)
include W U B
omit [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 1100000 in
private lemma delay121 {t:z.Call r}{T:∀ i,(w i).1.1.frame.Cmd (b i)}(h:Rep j t T)
 {a:fixed ℝ}{A:Sample→ℝ}(ha:Rep j a A):
 Rep j (z.feed.waitCmd t a) (fun i=>(w i).1.1.delay (T i) (A i)):=by
 have f:Rep j z.feed.f (fun i=>(w i).1.1.frame):=mHr (cbT W).1 (fun t=>t.frame)
 apply dT
 · exact pM121 (pM121 (pM121 (pM121 (pM121 models_empty f) U) B) h) ha
 · rfl
include Q Y
omit [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 900000 in
private lemma bonus121 {t l:z.Call r}{T L:∀ i,(w i).1.1.frame.Cmd (b i)}
 (h:Rep j t T)(k:Rep j l L):
 Tr j (z.Bonus p x t l) (fun i=>(w i).1.1.Bonus (y i) (q i) (T i) (L i)):=by
 have a:=aR (fun t:Production=>t.Shape) (cbT W).1 U
 have g:=aR (fun t=>Voice t.2) a B
 have o:=aR (fun t=>t.1.1.Ore t.1.2) g Y
 have u:=aR (fun t=>t.1.1.1.1.frame.Cmd t.1.1.2) (Lift.rep_map₂ Prod.mk o Q) h
 have v:=aR (fun t=>t.1.1.1.1.1.frame.Cmd t.1.1.1.2) u k
 have r:=rep_truth (mHr v (fun t=>t.1.1.1.1.1.1.Bonus t.1.1.1.2 t.1.1.2 t.1.2 t.2))
 exact r
omit Y [z.toPlayhouse.OffBook] in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
private lemma siren121 (H:Rep j I J)
 {m:∀ i,Fintype (J i)}(M:Rep j (HIdx.classical I).idxFin m)
 {f:z.Lineup I r}{F:∀ i,(w i).1.1.BandRead (w i).2.Seats (J i) (b i)}
 (hf:Rep j f F){X:z.cfg.Land p I}{V:∀ i,(chA (w i).1.1 (q i)).Land (J i)}(v:Rep j X V):
 Rep j (z.siren f X) (fun i=>letI:=m i; (w i).1.1.siren (chA (w i).1.1 (q i)) (F i) (V i)):=by
 have P:=(cbT W).1
 have a:=aR (fun t=>t.1.1.Shape) W U
 have g:=aR (fun t=>Voice t.2) a B
 have o:=aR (fun t=>t.1.1.1.1.1.BandRead t.1.1.1.2.Seats t.2 t.1.2) (Lift.rep_map₂ Prod.mk g H) hf
 have u:=aR (fun t=>t.1.1.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk o Q) (z.clR P Q).2.2.2.2
 have n:=aR (fun t=>Fintype t.1.1.1.2) u M
 have l:=aR (fun t=>t.1.2.Land t.1.1.1.1.2) n v
 have out:=rBy l (fun t=>t.1.1.1.1.1.1.1.1.1.1.frame.Cmd t.1.1.1.1.1.1.2)
  (fun t=>letI:=t.1.2;t.1.1.1.1.1.1.1.1.1.1.siren t.1.1.2 t.1.1.1.1.2 t.2) (call121 P U B)
 exact out
end
section
variable {z}{j:StJ121}{w:Sample→Production}{q:Sample→Nat.Primes}
 {J:Sample→Type}{D:∀ i,(chA (w i) (q i)).Chip→ℕ}
 (P:Rep j z.p w)(Q:Rep j p q)(Z:Rep j d D)
include P Q Z
omit [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 1500000 in
private lemma pull121 (H:Rep j I J){X:z.cfg.Land p I}{V:∀ i,(chA (w i) (q i)).Land (J i)}
 (v:Rep j X V)(h:z.cfg.sea≤X):
 Rep j ((z.cfg.time d).pull X) (fun i=>(Atlas.time (D i)).pull (V i))∧
 ∀ᶠ i in NSA.base j,Atlas.landLe ((chA (w i) (q i)).sea (J i)) (V i):=by
 have b:=(z.bas P Q).1
 have g:Rep j (z.cfg.time (I:=I) d) (fun i=>Atlas.time (I:=J i) (D i)):=by
  apply dT
  · exact pM121 (pM121 b H) Z
  · rfl
 have s:Rep j (z.cfg.sea:z.cfg.Land p I) (fun i=>(chA (w i) (q i)).sea (J i)):=by
  apply dT
  · exact pM121 b H
  · rfl
 constructor
 · apply dT
   · exact pM121 (pM121 (pM121 (pM121 b H) H) g) v
   · rfl
 · have t:Tr j (z.cfg.sea≤X) (fun i=>Atlas.landLe ((chA (w i) (q i)).sea (J i)) (V i)):=
    tr_readProp _ _ _ _ (pM121 (pM121 (pM121 b H) s) v)
   exact t.mp h
omit [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 2100000 in
private lemma beats121 {a:fixed ℝ}{A:Sample→ℝ}(m:Rep j a A):
 Tr j (∀ c:z.cfg.Cell p,a*z.n*c.freq≤d c*c.tick)
  (fun i=>∀ c:(chA (w i) (q i)).Chip,A i*(w i).n*c.cell.b≤D i c*c.P.μ)∧
 Tr j (∀ c:z.cfg.Cell p,d c*c.tick≤a*z.n*c.lo)
  (fun i=>∀ c:(chA (w i) (q i)).Chip,D i c*c.P.μ≤A i*(w i).n*c.cell.a):=by
 obtain ⟨b,_,_,n,_⟩:=z.bas P Q
 have f:=(z.clR P Q).1
 have l:=pm m (Lift.rep_map (fun n:ℕ=>(n:ℝ)) n)
 constructor <;> refine tr_all _ _ _ _ f ?_ <;> intro c r C K
 all_goals
  have t:Rep r.stage (Params.Cell.tick (z:=z.cfg) (p:=p) c) (fun i=>(C i).P.μ):=by
   apply dT
   · exact pM121 (b.reidx r) K
   · rfl
  have u:=pm (Lift.rep_map (fun n:ℕ=>(n:ℝ)) (rep_ieval (f.reidx r) (rep_std r.stage ℕ) (Z.reidx r) K)) t
 · have e:Rep r.stage (Params.Cell.freq (z:=z.cfg) (p:=p) c) (fun i=>(C i).cell.b):=by
    apply dT
    · exact pM121 (b.reidx r) K
    · rfl
   exact ple (pm (l.reidx r) e) u
 · have e:Rep r.stage (Params.Cell.lo (z:=z.cfg) (p:=p) c) (fun i=>(C i).cell.a):=by
    apply dT
    · exact pM121 (b.reidx r) K
    · rfl
   exact ple u (pm (l.reidx r) e)
end
set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
private lemma waits121 (hp:z.cfg.Has p)(x:z.Pool R)(f:z.Lineup I r)
 {X:z.cfg.Land p I}(h:z.cfg.sea≤X){a:fixed ℝ}(pos:0≤a)(d:z.cfg.Pulse p):
 ((∀ c:z.cfg.Cell p,a*z.n*c.freq≤d c*c.tick)→
 z.Bonus p x (z.feed.waitCmd (z.siren f X) a) (z.siren f ((z.cfg.time d).pull X)))∧
 ((∀ c:z.cfg.Cell p,d c*c.tick≤a*z.n*c.lo)→
 z.Bonus p x (z.siren f ((z.cfg.time d).pull X)) (z.feed.waitCmd (z.siren f X) a)):=by
 obtain ⟨j,w,q,hw,hq⟩:=pair_rep_hy (ptT z) p
 have P:=(cbT hw).1
 have hs:Rep j z.feed.shapes (fun i=>(w i).1.1.Shape):=suT z ▸ mHr P (fun t=>t.Shape)
 obtain ⟨l,u,hu⟩:=hs.exists_rep R.val
 obtain ⟨k,b,hb⟩:=(vce (R:=R) (P.reidx l) hu).exists_rep r
 obtain ⟨m,y,hy⟩:=(poT (R:=R) ((P.reidx l).reidx k) (hu.reidx k)).exists_rep x
 have w₁:=((hw.reidx l).reidx k).reidx m
 have q₁:=((hq.reidx l).reidx k).reidx m
 have u₁:=(hu.reidx k).reidx m
 obtain ⟨n,J,hj⟩:=(rep_std m.stage (Type)).exists_rep I
 obtain ⟨o,B,hf⟩:=(luR (w₁.reidx n) (u₁.reidx n) ((hb.reidx m).reidx n) hj).exists_rep f
 obtain ⟨r,L,hi⟩:=((rep_FintObj hj).reidx o).exists_rep (HIdx.classical I).idxFin
 have H:=(hj.reidx o).reidx r
 have W:=((w₁.reidx n).reidx o).reidx r
 have Q:=((q₁.reidx n).reidx o).reidx r
 have P₁:=(cbT W).1
 have e:Rep r.stage (z.cfg.parcel p I) (fun i=>(chA (w (l (k (m (n (o (r i))))))).1.1 (q (l (k (m (n (o (r i)))))))).Land (J (o (r i)))):=by
  apply tTL
  · exact pM121 (z.bas P₁ Q).1 H
  · rfl
 obtain ⟨s,V,hv⟩:=e.exists_rep X
 obtain ⟨u,D,hd⟩:=((rep_arr (z.clR P₁ Q).1 (rep_std _ ℕ)).reidx s).exists_rep d
 obtain ⟨v,A,ha⟩:=(rep_std u.stage ℝ).exists_rep a
 have W':=((W.reidx s).reidx u).reidx v
 have P':=(cbT W').1
 have Q':=((Q.reidx s).reidx u).reidx v
 have H':=((H.reidx s).reidx u).reidx v
 have U:=(((((u₁.reidx n).reidx o).reidx r).reidx s).reidx u).reidx v
 have B':=((((((hb.reidx m).reidx n).reidx o).reidx r).reidx s).reidx u).reidx v
 have Y:=(((((hy.reidx n).reidx o).reidx r).reidx s).reidx u).reidx v
 have F:=(((hf.reidx r).reidx s).reidx u).reidx v
 have M:=((hi.reidx s).reidx u).reidx v
 have X':=(hv.reidx u).reidx v
 have Z:=hd.reidx v
 have G:=pull121 P' Q' Z H' X' h
 have T:=delay121 W' U B' (siren121 W' Q' U B' H' M F X') ha
 have O:=siren121 W' Q' U B' H' M F G.1
 have K:=beats121 P' Q' Z ha
 have L':=(rep_truth (mHr P' (fun t=>Score t.theater.P t.K0))).mp z.score
 have pn:=(hasR P' Q').mp hp
 have nn:=(ple (rep_std _ (0:ℝ)) ha).mp pos
 constructor
 · intro lo
   apply (bonus121 W' Q' U B' Y T O).mpr
   filter_upwards [G.2,K.1.mp lo,L',pn,nn] with i h l c g n
   letI:=L (s (u (v i)))
   letI:=c.laws
   exact Production.delay_lo _ _ _ _ g _ h (mul_nonneg n (Nat.cast_nonneg _)) l
 · intro hi
   apply (bonus121 W' Q' U B' Y O T).mpr
   filter_upwards [G.2,K.2.mp hi,L',pn,nn] with i h l c g n
   letI:=L (s (u (v i)))
   letI:=c.laws
   exact Production.delay_hi _ _ _ _ g _ h (mul_nonneg n (Nat.cast_nonneg _)) l

lemma roll_lock {x:z.Pool R}{y:z.H.Pin o R}
   (hp:z.cfg.Has p)(q:z.Cued x r)(k:z.cfg.Plays d t)
   (f:z.Lineup I r){X:z.cfg.Land p I}(h:z.cfg.sea≤X)
   (m:((z.flood p x).contains (y))):
   ((z.lock x f X).contains (y.roll t))↔((z.lock x f ((z.cfg.time d).pull X)).contains (y)):=by
 have v:=z.valid_siren f X
 have w:=z.valid_siren f ((z.cfg.time d).pull X)
 unfold lock
 constructor
 · obtain ⟨a,pos,mod,rfl,lo⟩:=k.low
   rw [z.muted_wait q m v pos mod]
   intro u
   refine z.bonus hp q (v.waitCmd pos) w ?_ u
   exact (z.waits121 hp x f h pos d).1 lo
 · obtain ⟨a,pos,mod,rfl,hi⟩:=k.high
   rw [z.muted_wait q m v pos mod]
   intro u
   refine z.bonus hp q w (v.waitCmd pos) ?_ u
   exact (z.waits121 hp x f h pos d).2 hi
lemma raft_roll [z.Starry] {x:z.H.Pin o z.String}
  (hp:z.cfg.Has p)(k:z.cfg.Plays d t)
  {X:z.cfg.soil p}(h:z.cfg.sea≤X)
  (m:((z.fleet p).contains (x))):
  ((z.raft X).contains (x.roll t))↔((z.raft ((z.cfg.time d).pull X)).contains (x)):=by
 have:HFinite z.cfg.L:=z.toPlayhouse.fin
 obtain ⟨y,n,rfl⟩:=(z.anchor p).lift m
 rw [raft,raft,← Pin.act_roll,
   (z.anchor p).mem (z.lock_le z.aboard ..) (Zone.roll_mem _ t n),
   (z.anchor p).mem (z.lock_le z.aboard ..) n]
 exact z.roll_lock hp z.aboard k z.halyard h n
end Run
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.ChorusLaws
section
namespace Run
variable (z:Run)
local instance:HFinite z.high.L:=z.toPlayhouse.fin
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t:Slot}{x y:(fixed Real)}{A:z.Col}
variable [z.Starry] [Spectrum.WAPI]
lemma res_ev (hs:z.Lamp s)(le:t≤ s)(hx:z.cfg.Strip x):
  (z.res s t).comp (z.ev s x)=z.ev t x:=by
 have ht:=hs.mono le
 apply HX.Hom.ext
 intro p
 rw [Hom.comp_apply]
 apply z.marked_ext ht
 filter_upwards [z.ev_mark hs hx p,z.ev_mark ht hx p,z.res_mark hs le (z.ev s x p)]
  with b h k e
 rw [e,k]
 exact b.echo_mono le h
lemma res_br (hs:z.Lamp s)(le:t≤ s)(ha:z.Handy A):
  (z.res s t).comp (z.br s A)=(z.br t A).comp (z.res s t):=by
 have ht:=hs.mono le
 apply HX.Hom.ext
 intro p
 rw [Hom.comp_apply,Hom.comp_apply]
 apply z.marked_ext ht
 filter_upwards [z.br_mark hs ha p,z.br_mark ht ha (z.res s t p),
   z.res_mark hs le (z.br s A p),z.res_mark hs le p] with b h k e l
 rw [e,k,l]
 exact b.echo_tint_mono le h
lemma br_one (hs:z.Lamp s):z.br s 1=Hom.id _:=
 z.ev_self hs
lemma br_add {B}(hs:z.Lamp s)
  (ha:z.Handy A)(hb:z.Handy B)(hc:z.Handy (A+B)):
  z.br s (A+B)=z.br s A+z.br s B:=by
 apply HX.Hom.ext
 intro p
 rw [Hom.add_apply]
 apply z.marked_ext hs
 filter_upwards [z.br_mark hs ha p,z.br_mark hs hb p,z.br_mark hs hc p,
  z.mark_add s (z.br s A p) (z.br s B p) hs.mu] with b h k e l
 rw [l,e,h,k,b.tint_add]
lemma br_mul {B}(hs:z.Lamp s)
  (ha:z.Handy A)(hb:z.Handy B)(hc:z.Handy (A*B)):
  z.br s (A*B)=(z.br s A).comp (z.br s B):=by
 apply HX.Hom.ext
 intro p
 rw [Hom.comp_apply]
 apply z.marked_ext hs
 filter_upwards [z.br_mark hs ha (z.br s B p),z.br_mark hs hb p,z.br_mark hs hc p]
  with b h k e
 rw [e,h,k,b.tint_mul]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma br_full (hs:z.Lamp s)(ha:z.Handy A)(full:∀ σ,z.cfg.Full (A σ)):
   (z.br s A).Bijective:=by
 obtain ⟨B,e⟩:∃B:z.Col,B*A=1:=by
   classical
   obtain ⟨j,P,h⟩:=exists_rep_hy z.p
   have v:Rep j (sceneOf z.p) (fun i=>(P i).toScenery):=mHr h (fun t=>t.toScenery)
   have hk:=Lift.rep_map Scenery.toStationField v
   rw [Lift.map_eq] at hk
   have hl:Rep j z.high.L (fun i=>(P i).L):=by
     change Rep j (snapshot (sceneOf z.p)).L _
     exact rep_readType _ _ _ _ (pM121 models_empty v)
   have hh:=NF.rep_Gal hk
   have hm:=NF.rep_mat hk hl hl
   obtain ⟨r,M,u⟩:=(rep_arr hh hm).exists_rep A
   have k:=hk.reidx r
   have l:=hl.reidx r
   have g:=hh.reidx r
   have m:=hm.reidx r
   have y:=(tr_all z.high.k.Gal _ (fun σ=>z.cfg.Full (A σ))
     (fun i σ=>Function.Injective (M i σ).mulVec) g (by
       intro σ a b w
       exact NF.rep_fullCore (k.reidx a) (l.reidx a)
         (rep_ieval (g.reidx a) (m.reidx a) (u.reidx a) w) z.toPlayhouse.fin.out
         (fun i=>(P (r (a i))).finite))).mp full
   have t:=rep_iconst g m (NF.rep_matrixOne k l)
   refine (tr_ex z.Col _ (fun B=>B*A=1) (fun i B=>B*M i=1) (rep_arr g m) ?_).mpr ?_
   · intro B a N w
     have d:Rep a.stage (B*A) (fun i=>N i*M (a i)):=by
       apply dT
       · refine models_assumeProof _ _ _ _ _ _ ?_
           (pM121 (pM121 (models_push _ _ _ _ _ _ _
            (pM121 (pM121 models_empty (k.reidx a))
              (g.reidx a)) (l.reidx a)) w) (u.reidx a))
         exact fun i=>(P (r (a i))).finite
       · congr 1
     exact d.eq_iff (t.reidx a)
   · filter_upwards [y] with i e
     have u (σ):IsUnit (M i σ):=Matrix.mulVec_injective_iff_isUnit.mp (e σ)
     exact ⟨fun σ=> ↑((u σ).unit⁻¹),funext fun σ=>(u σ).unit.inv_mul⟩
 refine Hom.Injective.bijective (Hom.injective_iff_top.mpr ?_) le_rfl
 intro p q h
 apply z.marked_ext hs
 filter_upwards [z.br_mark hs ha p,z.br_mark hs ha q] with b k l
 rw [h] at k
 have eq:=congrArg (b.tint s B) (k.symm.trans l)
 rwa [←b.tint_mul,←b.tint_mul,e,b.tint_one,b.tint_one] at eq
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.MarkerBuoy
section
namespace Run
open Filter
variable [PrismAPI] (z:Run)
abbrev Dot:=Pixel z.base
variable {p:HPrime}{o:Obs z.G}
abbrev dot (b:z.Session p o)(D:z.specimen p b.load):z.Dot p o:=
 ⟨_,b.color D,b.color_earth D⟩
def sonar (p o):Filter (z.Dot p o):=
 atTop.bind fun b:z.Session p o=>b.filter.map (z.dot b)
lemma sonar_iff (P:z.Dot p o→Prop):
 (∀ᶠ ω in z.sonar p o,P ω)↔
  ∀ᶠ b:z.Session p o in atTop,∀ᶠ D in b.filter,P (z.dot b D):=Iff.rfl
variable {R:z.feed.sig.Wire}{r:z.Horn R}{x:z.Pool R}{m:z.H.Pin o R}
 (q:z.Cued x r)(mem:((z.flood p x).contains (m)))
omit [PrismAPI] in
abbrev session:z.Session p o:=
 ⟨_,_,_,q,_,mem⟩
include q mem
omit [PrismAPI] in
lemma reached:
  ∀ᶠ b in atTop,∃g,Session.Access b (z.session q mem) g:=
 Session.reaches _
lemma sonar_reach {P:z.Dot p o→Prop}
  (k:∀ (b:z.Session p o) g,b.Access (z.session q mem) g→
   ∀ᶠ D in b.filter,P (z.dot b D)):
  ∀ᶠ ω in z.sonar p o,P ω:=
 (z.sonar_iff _).mpr ((z.reached q mem).mono (by
  rintro b ⟨g,h⟩; exact k b g h))
variable [z.toPlayhouse.OffBook] (hp:z.cfg.Has p)
include hp
lemma sonar_lock {I:NSA.Obj.{0}} [HFinite I]
  (f:z.Lineup I r){X:z.cfg.Land p I}(h:z.cfg.sea≤X)
  {color:∀ ω:z.Dot p o,z.cfg.vec ω.cell I}
  (spec:∀ (b:z.Session p o)(g:z.Via b.port R),b.Access (z.session q mem) g→
   ∀ᶠ D in b.filter,Same z.cfg.sea (color (z.dot b D)) (z.pigment D g f)):
  ((z.lock x f X).contains (m))↔ ∀ᶠ ω in z.sonar p o,(Square.Params.Land.Holds X (color ω)):=by
 let:Nonempty (z.Session p o):= ⟨z.session q mem⟩
 rw [sonar_iff]
 refine eventually_const.symm.trans (eventually_congr ?_)
 filter_upwards [z.reached q mem] with b hg
 obtain ⟨g,k⟩:=hg
 refine (k.truth hp h f).trans (eventually_congr ?_)
 filter_upwards [spec b g k] with D e
 exact (e.mono h).holds.symm
lemma reading {b:z.Session p o}{g:z.Via b.port R}
  (k:b.Access (z.session q mem) g){f:z.Wand R}(hf:b.bench.Short (f.comp g)):
  ∀ᶠ D in b.filter,Same z.cfg.sea (b.color D (z.H.act f m)) (z.wave D (f.comp g)):=by
 have h:=b.spec hp (b.bench.mild hf)
 rw [Session.pointsTo,HX.act_comp,show z.H.act g b.pin=m from k.pin] at h
 exact h
end Run
end
end EllipticRank.Casting
end
end OAI.NumberTheory
end
