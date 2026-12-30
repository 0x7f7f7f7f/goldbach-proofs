import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P102
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P110
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Scale-> TD,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
universe uR vR wR
private lemma zoM {Γ:Type uR} {C:Context Γ}:
 Model C C.e (λz=>z):=⟨λg=>C.sound g⟩
private lemma zoN {Γ:Type uR} {C:Context Γ} {I:SB.{vR}}
 {a:Γ->Type vR} {x:I} {h:Val C I a}
 {Δ:Type wR} {e:Transfer.Prog.Env Δ} {f:Γ->Δ} (s:Model C e f):
 Model (extend C x h) e (λz=>f z.1):=⟨λg=>s.get g.1⟩
abbrev gI {Γ:Type uR} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
   constructor
   repeat' first
     | apply UF | apply hereD | (with_reducible apply L2) | (with_reducible apply C3)
     | (solve | repeat' first | with_reducible apply zoM | apply zoN | rfl)
     | (solve | repeat' first | apply UF | apply hereD | apply F4 | rfl)
     | (solve | repeat' first | rfl | apply UF | apply hereD | apply KF | apply F4)
     | apply C2 | apply W1 | apply Y1
     | apply Q2 | apply K1 | apply mapV | apply mapV₂ | apply W4 | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV
     | (intro;apply laterV)
     | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
   all_goals try rfl
   all_goals try (simp only [Sigma.casesOn];rfl)
   all_goals try rfl):=d
lemma gO {U R:SB.{0}} (g:HPerm (Packet U)) (x:Tape U R) (r:R):
  align g x r=g (x r):=by
 refine (ask (ad (ad (ad (ad (ad start R) U) g) x) r) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,g⟩,x⟩,r⟩
 rfl
structure Geo (A K B R I:Type) where
 s:K×A ↪ B
 c:Finset K
 e:R×K ≃ I
def Grid(A K B R I:SB.{0}):SB.{0}:=(obj (ad (ad (ad (ad (ad start A) K) B) R) I) (λρ=>Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))
namespace Grid
open scoped Classical
variable{A K B R I:SB.{0}}(w:Grid A K B R I)
def site(k:K) (i:A):B:=(by refine(im (ad (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) k) i) _).pick ?_;exact(λρ=>DFunLike.coe ρ.1.1.2.s (ρ.1.2,ρ.2)))
def on:HFinset K:=(by refine(im (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) _).pick ?_;exact(λρ=>ρ.2.c))
def row(r:R) (k:K):I:=(by refine(im (ad (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) r) k) _).pick ?_;exact(λρ=>DFunLike.coe ρ.1.1.2.e (ρ.1.2,ρ.2)))
def block(S:HFinset A):HFinset B:=(by refine(im (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) S) _).pick ?_;exact(λρ=>Finset.map ρ.1.2.s (ρ.1.2.c ×ˢ ρ.2)))
def push(g:HPerm (Packet A)):HPerm (Packet B):=(by refine(im (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) g) _).pick ?_;exact(λρ=>Wire.push ρ.1.2.s ρ.1.2.c ρ.2))
def move(p:HPerm A):HPerm B:=(by refine(im (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) p) _).pick ?_;exact(λρ=>Wire.move ρ.1.2.s ρ.2))
def read:(Arr (Tape B R) (Tape A I)):=(by refine(im (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) _).pick ?_;exact(λρ=>Wire.read ρ.2.s ρ.2.e))
def write(x:Tape A I):Tape B R:=(by refine(im (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) x) _).pick ?_;exact(λρ=>Wire.write ρ.1.2.s ρ.1.2.e ρ.2 λx x_1=>false))
lemma balanced:Balanced (read w):=by (refine(gI (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,B⟩,R⟩,I⟩,w⟩);exact Wire.balanced ..
lemma card (S):HFinset.card (block w S)=HFinset.card S*HFinset.card (on w):=by
 (refine(gI (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) S) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,B⟩,R⟩,I⟩,w⟩,S⟩);simp[WU]
@[simp] theorem empty:block w ∅ = ∅ :=by (refine(gI (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,B⟩,R⟩,I⟩,w⟩);simp
@[simp] theorem dK (S k i):site w k i∈block w S↔k∈on w/\i∈S:=by
 (refine(gI (ad (ad (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) S) k) i) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,B⟩,R⟩,I⟩,w⟩,S⟩,k⟩,i⟩);simp
abbrev N5:=(ρ:(_:(_:(_:(_:(_:Unit)×Type)×Type)×Type)×Type)×Type)×Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
abbrev cM:=(ρ:N5)×ρ.1.1.1.2
def eO(ρ:cM):=ρ.2∈Set.range ρ.1.2.s
def X8 (j:B):Prop :=
 pred (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) j)
  eO
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny in
set_option maxHeartbeats 500000 in
lemma HZ (j:B):
  X8 w j -> ∃ z:ProdObj K A,site w (ifst z) (isnd z)=j:=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 let C:Context cM:=ad U j
 obtain ⟨t,s,h⟩:=C.ok
 have ha:=h.1.1.1.1.1.1.2
 have hk:=h.1.1.1.1.1.2
 have hj:=h.2
 have z:Tr t (X8 w j) (λi=>(s i).2∈Set.range (s i).1.2.s):=zq (F:=eO) (C.sound h)
 refine λe=>(tr_ex (ProdObj K A) _ (λx=>site w (ifst x) (isnd x)=j)
  (λi y=>(s i).1.2.s y=(s i).2) (rep_prod hk ha) ?_).mpr (z.mp e)
 intro x r y l
 have k:=rep_ifst (hk.reidx r) (ha.reidx r) l
 have a:=rep_isnd (hk.reidx r) (ha.reidx r) l
 have u:Rep r.stage (site w (ifst x) (isnd x)) (λi=>(s (r i)).1.2.s (y i)) :=
  zr (zm (zm ((U.sound (s:=λi=>(s i).1) h.1).reidx r) k) a)
 exact u.eq_iff (hj.reidx r)
end Grid
end Reef
end XTR
end RankCircuits
end
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
open RankCircuits.NSA.Pin21
section
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
section
variable{J:SB.{0}}[G.Small J]{W:J->K.Wire}
namespace Motor
open Knobs
variable(H)
def rods (x:∀ j,H.Signal (W j)):(Arr J (exprs (H.port (pi W)))) :=
 opack λj=>H.send (single W j) (x j)
def pack (x:∀ j,H.Signal (W j)):H.Signal (pi W) :=
 haveI:=G.small_hFinite J
 Expr.sum (HFinset.univ J) (H.rods x)
set_option maxHeartbeats 554000 in
private lemma zet {T:Probe} {u:T->SB.{0}} [m:∀ i,G.Small (u i)]
  {W:∀ i,u i->K.Wire} {x:∀ i, ∀ j,H.Signal (W i j)}
  (hj:AD u) (hv:AD W) (hx:AD x):AD (λi=>H.pack (W:=W i) (x i)):=by
 have sm:=E5 (λa=>(inferInstance:K.Ar (u a)))
 have piw:=(((Coherent.legal_pi (K:=K.toKnobs) T).app hj).app sm).app hv
 have port:=(H.qPP T).app piw
 have expr:AD (λi=>exprs (H.port (pi (W i)))) :=
  Transfer.Prog.plot_readType _ _ (X1 _ _ (C4 _ T) port)
 letI:∀ a,ZF (u a):=λa => @E2 G _ (m a)
 have rr:AD (λi=>H.rods (W:=W i) (x i)):=by
  refine plot_opack hj expr ?_
  refine A4 λQ q u hu => ?_
  have sw:=((((Coherent.legal_single (K:=K.toKnobs) Q).app (hj.reindex q)).app (sm.reindex q)).app (hv.reindex q)).app hu
  exact ((((H.legal_send Q).app ((hv.reindex q).app hu)).app (piw.reindex q)).app sw).app ((hx.reindex q).app hu)
 haveI:∀ a,HFinite (u a):=λa => @Scale.small_hFinite G _ (m a)
 have un:AD (λa=>HFinset.univ (u a)):=by
  exact Scale.plot_univ hj
 dsimp only [pack,Expr.sum,Image.pick,ad,GB]
 exact M1 _ _ _
  (X1 _ _ (X1 _ _ (X1 _ _
   (X1 _ _ (X1 _ _ (C4 _ T) hj) (C4 _ T))
   port) un) rr)
set_option maxHeartbeats 535000 in
lemma legal_pack:LD (@pack _ _ _ _ H):=by
 refine T4 λ _ t ht=>A4 λ _ i h _=>A4 λ _ j w hw =>
  A4 λT k x hx => ?_
 have hj:=((ht.reindex i).reindex j).reindex k
 have hv:=hw.reindex k
 letI:∀ a,G.Small (t (i (j (k a)))):=λa=>h (j (k a))
 exact H.zet hj hv hx
variable(hw:LD W)
include hw
lemma zby (x y:H.Signal (pi W))
  (e:∀ j,H.send (eval W j) x=H.send (eval W j) y):
  x=y:=by
 apply sub_eq_zero.mp
 apply Expr.ext;intro k t i
 rw [Expr.row_zero]
 apply H.route_faithful hw
 intro j
 have l:H.send (eval W j) (x-y)=0:=by rw [qo,e,sub_self]
 simpa only[send,Expr.row_map,Expr.row_zero] using HY (λz=>Expr.row z k t i) l
variable{x:∀ j,H.Signal (W j)}(hx:LD x)
include hx
lemma rod (j):H.rods x j=H.send (single W j) (x j) :=
 by
  letI:ZF J:=E2 G J
  exact opack_apply (by
   refine T4 λT i hi => ?_
   have q:=((((Coherent.legal_single (K:=K.toKnobs) T).app (C4 J T)).app (E5 (λ _=>(inferInstance:K.Ar J)))).app (hw T)).app hi
   exact((((H.legal_send T).app (hw.map hi)).app (C4 _ T)).app q).app (hx.map hi)) j
lemma wV (j):H.send (eval W j) (H.pack x)=x j:=by
 have:=G.small_hFinite J
 letI:ZF J:=E2 G J
 unfold pack send
 have l:LD (λi=>(H.route (eval W j)).map (H.rods x i)):=by
   refine T4 λT _ hi => ?_
   exact ((((H.legal_send T).app (C4 (pi W) T)).app (C4 (W j) T)).app (C4 (eval W j) T)).app ((G4 (H.rods x) T).app hi)
 rw [Expr.map_sum,Expr.sum_single _ _ j (HFinset.mem_univ _)]
 · rw [opack_apply l,H.rod hw hx]
   change H.send _ _=_
   rw [← vH,Coherent.eval_single_self hw,H.zwi]
 · intro i n
   rw [opack_apply l,H.rod hw hx]
   change H.send _ _=_
   rw[← vH,Coherent.eval_single_of_ne (Ne.symm n) hw,H.zOR]
lemma zbz (p:∀ j,b.Good (x j)):b.Good (H.pack x) :=
 b.good_sum _ _ (λj=>by rw[H.rod hw hx];exact(p j).send _)
variable[o.q.Small J]
lemma zbA (p:∀ j,H.Live o (x j)):H.Live o (H.pack x) :=
 Live.sum _ _ (λj=>by rw[H.rod hw hx];exact(p j).send _)
lemma zbC (p:∀ j,H.Live o (x j))
  (h:∀ j,H.Silent o {see (H.eye (W j)) 0 (x j)}):
  H.Silent o {see (H.eye (pi W)) 0 (H.pack x)} :=
 Silent.sum _ _
  (λj=>by rw [H.rod hw hx];exact (p j).send _)
  (H.sense_eye _) (by (exact J2 _ _))
  (λj=>by rw[H.rod hw hx];exact(h j).send _)
end Motor
end
variable{x x':H.Signal A}
namespace Motor
def BX (H:Motor b K) (o:Obs G) (A:K.Wire):AddSubgroup (H.Signal A):={
 carrier:={x | H.Live o x}
 zero_mem':=Live.zero
 , add_mem':=Live.add
 neg_mem':=Live.neg
}
def subgroup {P:Type 1} [AddCommGroup P] (p:P->Prop) (z:p 0)
   (sub:∀ x y,p x->p y->p (x-y)):AddSubgroup P :=
 AddSubgroup.ofSub {x | p x} ⟨0,z⟩ (λx hx y hy=>by
   rw[← dcT];exact sub x y hx hy)
def zLd (H:Motor b K) (o:Obs G) (A:K.Wire):AddSubgroup (H.BX o A) :=
 subgroup (λx=>H.Silent o {see (H.eye A) 0 x.1}) (.null (H.sense_eye _) (by (exact J2 _ _)))
   (λ _ _=>Silent.sub)
def Point (H:Motor b K) (o:Obs G) (A:K.Wire):Type 1 :=
 H.BX o A ⧸ H.zLd o A
instance:AddCommGroup (H.Point o A):=by unfold Point;infer_instance
open Classical in
def snap (H:Motor b K) (o:Obs G) {A} (x:H.Signal A):H.Point o A :=
 if h:H.Live o x then QuotientAddGroup.mk (⟨x,h⟩:H.BX o A) else 0
end Motor
namespace Market.Live
private lemma CB (hx:H.Live o x):
  H.snap o x=QuotientAddGroup.mk (⟨x,hx⟩:H.BX o A):=by
 unfold snap
 exact dif_pos hx
lemma snap_eq (hx:H.Live o x) (hx':H.Live o x'):
  H.snap o x=H.snap o x'↔H.Silent o {see (H.eye A) 0 (x-x')}:=by
 rw [hx.CB,hx'.CB]
 exact QuotientAddGroup.eq_iff_sub_mem (N:=H.zLd o A) (x:=⟨_,hx⟩) (y:=⟨_,hx'⟩)
lemma snap_add (hx:H.Live o x) (hx':H.Live o x'):
  H.snap o (x+x')=H.snap o x+H.snap o x':=by
 rw [(hx.add hx').CB,hx.CB,hx'.CB]
 rfl
lemma zAw (hx:H.Live o x) (hx':H.Live o x'):
  H.snap o (x-x')=H.snap o x - H.snap o x':=by
 rw [(hx.sub hx').CB,hx.CB,hx'.CB]
 rfl
end Market.Live
namespace Motor
@[simp] theorem snap_zero (H:Motor b K) (o):H.snap o (0:H.Signal A)=0:=by
 rw [Market.Live.CB (show H.Live o (0:H.Signal A) from Live.zero)]
 rfl
end Motor
lemma Market.Live.zAv (hx:H.Live o x):
  H.snap o x=0↔H.Silent o {see (H.eye A) 0 x}:=by
 rw[← H.snap_zero,hx.snap_eq (Live.zero),sub_zero]
namespace Motor
lemma Point.rep (a:H.Point o A):∃ x,H.Live o x/\H.snap o x=a :=
 QuotientAddGroup.induction_on a
  (λx=>⟨x.1,x.2,Market.Live.CB (show H.Live o x.1 from x.2)⟩)
def act (H:Motor b K) {o:Obs G} {A B} (f:K.Arr A B) (a:H.Point o A):H.Point o B :=
 H.snap o (H.send f a.rep.choose)
end Motor
lemma Market.Live.act (hx:H.Live o x) (f:K.Arr A B):
  H.act f (H.snap o x)=H.snap o (H.send f x):=by
 obtain ⟨hy,e⟩:=(H.snap o x).rep.choose_spec
 rw [Motor.act,(hy.send f).snap_eq (hx.send f),← qo]
 exact((hy.snap_eq hx).mp e).send f
namespace Motor
lemma act_add (f:K.Arr A B) (a a':H.Point o A):
  H.act f (a+a')=H.act f a+H.act f a':=by
 obtain ⟨x,hx,rfl⟩:=a.rep;obtain ⟨y,hy,rfl⟩:=a'.rep
 rw [← hx.snap_add hy,(hx.add hy).act,hx.act,hy.act,send_add,
  (hx.send f).snap_add (hy.send f)]
@[simp] theorem act_id (a:H.Point o A):H.act (Knobs.id _) a=a:=by
 obtain⟨x,h,rfl⟩:=a.rep;rw[h.act,zwi]
lemma act_add_map (f k:K.Arr A B) (a:H.Point o A):
  H.act (f+k) a=H.act f a+H.act k a:=by
 obtain ⟨x,h,rfl⟩:=a.rep
 rw[h.act,h.act,h.act,zwn,(h.send f).snap_add (h.send k)]
lemma act_comp (k:K.Arr B C) (f:K.Arr A B) (a:H.Point o A):
  H.act (k.comp f) a=H.act k (H.act f a):=by
 obtain⟨x,h,rfl⟩:=a.rep;rw[h.act,h.act,(h.send f).act,vH]
abbrev zhC :=
 (internalSpace Dyn.{1}).witness
def Depicts (z:H.Signal A) (a:H.Point o A):Prop :=
 H.Live o z/\H.snap o z=a
instance:Law (H.Point o A) zhC:=Law.present Depicts
instance:AllLegal (H.Point o A) where
 legal_all a I:=by
  obtain ⟨x,h,rfl⟩:=a.rep
  exact (plot_present (λ _=>Depicts) _).mpr
   ⟨λ _=>x,C4 x I,λ _=>⟨h,rfl⟩⟩
section
variable{I:SB}{W:I->K.Wire}
lemma LK [ZF I] {a:∀ i,H.Point o (W i)} (h:LD a):
  ∃ (x:∀ i,H.Signal (W i)),
   LD x/\(∀ i,H.Live o (x i))/\a=λi=>H.snap o (x i):=by
 obtain ⟨z,hz,k⟩:=(legal_family_present_iff (λ _=>Depicts) _).mp h
 exact⟨z,hz,λi=>(k i).1,funext λi=>(k i).2.symm⟩
lemma legal_snap {x:∀ i,H.Signal (W i)}
  (h:∀ i,H.Live o (x i))
  (lx:LD x:=by exact J1 _):
  LD (λi=>H.snap o (x i)) :=
 legal_family_present (λ _=>Depicts) _ x lx
  (λi=>⟨h i,rfl⟩)
end
lemma Point.legal_zero:LD (λA=>(0:H.Point o A)):=by
 refine T4 λI W hW => ?_
 simp only [dbS,← H.snap_zero]
 refine legal_snap (x:=λi=>(0:H.Signal (W i))) (λ _=>Live.zero) ?_
 apply plot_iff_legal.mp
 exact M1 _ _ _ (X1 _ _ (C4 _ I) ((H.qPP I).app hW))
lemma Point.legal_add:
  LD (λA (a b:H.Point o A)=>a+b):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λI bR2 b hb => ?_;let A:=λj=>bX0 (bR1 (bR2 j));have hA:AD A:=((bH0.reindex bR1).reindex bR2);let a:=λj=>bX1 (bR2 j);have ha:AD a:=(bH1.reindex bR2)
 apply plot_iff_legal.mpr
 obtain ⟨x,lx,hx,ex⟩:=LK ha.asLegal
 obtain ⟨y,ly,hy,ey⟩:=LK hb.asLegal
 change LD (λi=>a i+b i)
 rw [ex,ey]
 simp only [← λi=>(hx i).snap_add (hy i)]
 refine legal_snap (W:=A) (x:=λi=>x i+y i) (λi=>(hx i).add (hy i)) ?_
 apply plot_iff_legal.mp
 exact M1 _ _ _ (X1 _ _ (X1 _ _
  (X1 _ _ (C4 _ I) ((H.qPP I).app hA)) (plot_iff_legal.mpr lx)) (plot_iff_legal.mpr ly))
lemma legal_act:LD (@act _ _ _ _ H o):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 a ha => ?_;let A:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hA:AD A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let B:=λj=>bX1 (bR2 (bR3 j));have hB:AD B:=((bH1.reindex bR2).reindex bR3);let f:=λj=>bX2 (bR3 j);have hf:AD f:=(bH2.reindex bR3)
 apply plot_iff_legal.mpr
 obtain ⟨x,lx,hx,rfl⟩:=LK ha.asLegal
 change LD (λi=>H.act (f i) (H.snap o (x i)))
 simp only [λi=>(hx i).act (f i)]
 refine legal_snap (W:=B) (x:=λi=>H.send (f i) (x i)) (λi=>(hx i).send (f i)) ?_
 apply plot_iff_legal.mp
 exact((((H.legal_send I).app hA).app hB).app hf).app (plot_iff_legal.mpr lx)
end EllipticRank.Engine.Motor
end
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
abbrev Ticket(H:Motor b K) (A:K.Wire):=Card b (H.port A)
variable{E:H.Ticket A}{i:Socket s}{u:Op s}{x:H.Signal A}{p:H.Point o A}
def pts (H:Motor b K) (E:H.Ticket A) (o:Obs G):AddSubgroup (H.Point o A) :=
 subgroup
  (λp=>∃ u:Op s,H.Plays o u/\H.Silent o ((EllipticRank.Engine.Op.load u E.g))/\H.snap o ((EllipticRank.Engine.Op.act u E.x))=p)
  ⟨0,.zero,.load_zero E.ok,by simp⟩
  (by
   rintro _ _ ⟨u,a,g,rfl⟩ ⟨v,d,h,rfl⟩
   exact ⟨_,a.sub d,g.load_sub h E.ok a.stable d.stable,by
    rw[Op.sub_act,(a.live E.good).zAw (d.live E.good)]⟩)
lemma zA (E:H.Ticket A) (a:H.Plays o u) (g:H.Silent o ((EllipticRank.Engine.Op.load u E.g))):
  H.snap o ((EllipticRank.Engine.Op.act u E.x))∈H.pts E o :=
 ⟨_,a,g,rfl⟩
lemma snap_mem (hx:H.Live o x):
   H.snap o x∈H.pts E o↔H.Hit o (H.eye A) E x :=
 ⟨λ⟨_,a,g,k⟩=>⟨_,a,g,((a.live E.good).snap_eq hx).mp k⟩,
  λ⟨_,a,g,k⟩=>⟨_,a,g,((a.live E.good).snap_eq hx).mpr k⟩⟩
def solver (H:Motor b K) {A:K.Wire} (E:H.Ticket A) (x:H.Signal A) :=
 E.mint x.home (H.eye A) x
open Transfer.Prog in
set_option maxHeartbeats 442000 in
private lemma zfJ {T:Probe} {a:T->Target s} {x:∀ i,Expr (a i)}
   (ha:AD a) (hx:AD x):AD (λi=>Expr.footprint (x i)):=by
 dsimp only [Expr.footprint,Image.pick,adB1,GB]
 refine plot_read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Expr ρ.1.2 ρ.2)
   (λρ=>Set (Alphabet.Store ρ.1.1.2))
   (λρ=>{i | ∃ k t,DFunLike.coe ρ.2 { tag:=k,time:=t,store:=i }≠0}) ?_
 exact plot_push _ _ (plot_push _ _ (C4 _ T) ha) hx
set_option maxHeartbeats 552000 in
lemma qQn:LD (@solver _ _ _ _ H):=by
 refine T4 λ _ A hA=>A4 λ _ j E hE=>A4 λ _ k x hx => ?_
 let Q:=(hA.reindex j).reindex k
 have port:=(H.qPP _).app Q
 have fw:=zfJ port hx
 have home:AD (λi=>Expr.home (x i)) :=
  (Market.zfK _).app fw
 exact(((((Card.legal_mint (B:=b) _).app port).app (hE.reindex k)).app home).app ((H.qOT _).app Q)).app hx
@[simp] theorem zBc (E:H.Ticket A) (x) (n):(H.solver E x n).nonce=n:=by
 simp[solver,Card.mint]
lemma zBd (hx:H.Live o x) (m:H.snap o x∈H.pts E o) (n):
  H.Ready o (H.solver E x n).socket ∧
  H.Silent o ((EllipticRank.Engine.Op.load (plug (H.solver E x n).socket) E.g)) ∧
  H.snap o ((EllipticRank.Engine.Op.act (plug (H.solver E x n).socket) E.x))=H.snap o x:=by
 obtain ⟨v,l⟩:=hx.home
 have z:=(v.Se (H.sense_eye _) hx.good l).mp ((snap_mem hx).mp m)
 obtain ⟨w,g⟩:=v.mint (H.sense_eye _) hx.good l z n
 exact⟨w,g.fst,((w.plays.live E.good).snap_eq hx).mpr g.snd⟩
lemma oj (m:p∈H.pts E o) (n:(ND ℕ)):
  ∃ j:Owner s,j.nonce=n/\H.Ready o j.socket ∧
   H.Silent o ((EllipticRank.Engine.Op.load (plug j.socket) E.g))/\H.snap o ((EllipticRank.Engine.Op.act (plug j.socket) E.x))=p:=by
 obtain ⟨_,h,rfl⟩:=p.rep
 exact⟨_,zBc ..,zBd h m n⟩
lemma TC:
   p∈H.pts E o ↔ ∃ i,H.Ready o i/\H.Silent o ((EllipticRank.Engine.Op.load (plug i) E.g)) ∧
    H.snap o ((EllipticRank.Engine.Op.act (plug i) E.x))=p :=
 ⟨λm=>let ⟨_,_,h⟩:=oj m 0;⟨_,h⟩,
  by rintro⟨_,w,g,rfl⟩;exact zA E w.plays g⟩
lemma qPE {I:SB} [ZF I] {W:I->K.Wire}
  (T:∀ i,H.Ticket (W i)) (p:∀ i,H.Point o (W i))
  (m:∀ i,p i∈H.pts (T i) o) (n:I->(ND ℕ))
  (lw:LD W:=by exact J1 _) (lt:LD T:=by exact J1 _)
  (lp:LD p:=by exact J1 _) (ln:LD n:=by exact J1 _):
  ∃ j:I->Owner s,LD j ∧
   ∀ i,(j i).nonce=n i/\H.Ready o (j i).socket ∧
    H.Silent o ((EllipticRank.Engine.Op.load (plug (j i).socket) ((T i).g))) ∧
    H.snap o ((EllipticRank.Engine.Op.act (plug (j i).socket) ((T i).x)))=p i:=by
 obtain ⟨x,lx,h,rfl⟩:=LK lp
 exact ⟨λi=>H.solver (T i) (x i) (n i),by
  refine T4 λQ i hi => ?_
  exact ((((H.qQn Q).app (lw.map hi)).app (lt.map hi)).app (lx.map hi)).app (ln.map hi),
  λi=>⟨zBc ..,zBd (h i) (m i) _⟩⟩
end Motor
namespace Motor.Point
open Knobs
variable{J:SB.{0}}[o.q.Small J]{W:J->K.Wire}
lemma tuple_ext (h:LD W) (p q:H.Point o (pi W))
  (e:∀ j,H.act (eval W j) p=H.act (eval W j) q):
  p=q:=by
 have:=o.small J
 obtain ⟨x,hx,rfl⟩:=p.rep
 obtain ⟨y,hy,rfl⟩:=q.rep
 rw [hx.snap_eq hy]
 let z j:=H.send (eval W j) (x-y)
 have l:LD z:=by
  refine T4 λQ i hi => ?_
  have ev:=((((Coherent.legal_eval (K:=K.toKnobs) Q).app (C4 J Q)).app (E5 (λ _=>(inferInstance:K.Ar J)))).app (h Q)).app hi
  exact ((((H.legal_send Q).app (C4 (pi W) Q)).app (h.map hi)).app ev).app (C4 (x-y) Q)
 rw [show x-y=H.pack z from (H.zby h _ _ (H.wV h l)).symm]
 refine H.zbC h l (λj=>(hx.sub hy).send _) (λj => ?_)
 unfold z
 rw[qo,← (hx.send _).snap_eq (hy.send _),← hx.act,← hy.act,e]
open Classical in
def tuple {J:SB.{0}} [o.q.Small J] {W:J->K.Wire}
  (a:∀ j,H.Point o (W j)):H.Point o (pi W) :=
 if h:∃ p, ∀ j,H.act (eval W j) p=a j then h.choose else 0
lemma tuple_eval (h:LD W) {a:∀ j,H.Point o (W j)} (ha:LD a) (j:J):
  H.act (eval W j) (tuple a)=a j:=by
 have:=o.small J
 letI:ZF J := @E2 G _ this
 have ex:∃ p, ∀ j,H.act (eval W j) p=a j:=by
  obtain ⟨x,l,hx,rfl⟩:=LK ha
  exact ⟨H.snap o (H.pack x),λi=>by rw [(H.zbA h l hx).act,H.wV h l]⟩
 rw[tuple,dite_eq_left ex];exact ex.choose_spec j
lemma legal_tuple:LD (@Motor.Point.tuple _ _ _ _ H o):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 a ha => ?_;let J:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hJ:AD J:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let sm:=λj=>bX1 (bR2 (bR3 j));have hsm:AD sm:=((bH1.reindex bR2).reindex bR3);let W:=λj=>bX2 (bR3 j);have hW:AD W:=(bH2.reindex bR3)
 have:∀ i,G.Small (J i):=λ _=>o.small _
 letI:∀ i,ZF (J i):=λi => @E2 G _ (this i)
 obtain ⟨z,hz,h⟩:=select2 hJ.asLegal (λi j w=>Depicts w (a i j)) (by
  intro _ _ i hi j hj
  exact (legal_family_present_iff (λ _=>Depicts) (λk=>a (i k) (j k))).mp (by
   refine T4 λ _ x hx => ?_
   exact (ha.asLegal.map (hi.map hx)).app (hj.map hx)))
 have l (i):LD (z i):=(plot_iff_legal.mpr hz).legal i
 have g i:=H.zbA (hW.legal i) (l i) (λj=>(h i j).1)
 have eq i:tuple (a i)=H.snap o (H.pack (z i)):=by
  refine tuple_ext (hW.legal i) _ _ (λj => ?_)
  rw [tuple_eval (hW.legal i) (ha.legal i),(g i).act,H.wV (hW.legal i) (l i),(h i j).2]
 simp only [eq,dbS]
 refine legal_snap g ?_
 apply plot_iff_legal.mp
 exact((((H.legal_pack I).app hJ).app (E5 _)).app hW).app (plot_iff_legal.mpr hz)
end Motor.Point
namespace Motor
variable(H)
def generic (o:Obs G) (E:H.Ticket A) :=
 H.snap o ((EllipticRank.Engine.Op.act (plug (sample E.g)) E.x))
lemma qFd (E:H.Ticket A):H.generic o E∈H.pts E o :=
 zA E (H.Xl o E.ok).plays (H.zy0 o E.ok)
lemma qFe (E F:H.Ticket A):
  H.generic o E∈H.pts F o↔o.Vanish (H.toll (H.eye A) E F):=by
 have h:=(H.Xl o E.ok).plays.live E.good
 have v:=H.rY o E.ok
 have l:=(E.x.onPlug (sample E.g)).mono (seed E.g).zH
 have t:v.tag h.good=E.into (sample E.g) :=
  Card.ext ((Board.wU _).trans (qX _)) rfl
 rw[generic,snap_mem h,v.Se (H.sense_eye _) h.good l,t,H.zIY (H.sense_eye _)]
lemma kW (E F:H.Ticket A):
  H.pts E o<=H.pts F o↔o.Vanish (H.toll (H.eye A) E F):=by
 have hr:=H.sense_eye A
 refine ⟨λl=>(H.qFe E F).mp (l (H.qFd E)),λz p m => ?_⟩
 obtain ⟨i,w,g,rfl⟩:=TC.mp m
 have h:=w.plays.live E.good
 obtain ⟨D,v,l⟩:=w
 have loc:=(E.wE i).mono l
 rw [snap_mem h,v.Se hr h.good loc.2]
 apply H.zI3 hr (E':=E.into i) (E:=v.tag h.good)
  (g.CO v loc.1) rfl F
 rw[H.zIY hr];exact z
def dim(E:H.Ticket A):=H.width (H.eye A) E
lemma legal_dim:LD (@dim _ _ _ _ H):=by
 change LD (λA (E:H.Ticket A) =>
  H.pay _ (E.vE (H.sense_eye A)) - H.pay _ E.ok)
 refine T4 λ _ A hA=>A4 λI u E hE => ?_
 have hw:=hA.reindex u
 have hf:=(((Card.legal_full (B:=b) I).app ((H.qPP I).app hw)).app hE).app ((H.qOT I).app hw)
 exact ((Scale.legal_sub I).app (((H.legal_pay I).app hf).app
  (E5 λi=>(E i).vE (H.sense_eye _)))).app
  (((H.legal_pay I).app hE.1).app (E5 λi=>(E i).ok))
lemma detect (E F:H.Ticket A) (o:Obs G) (l:H.pts E ⊤ <= H.pts F ⊤):
  H.dim E<=H.dim F/\H.pts E o<=H.pts F o ∧
  (H.pts F o<=H.pts E o↔o.Vanish (H.dim F - H.dim E)):=by
 rw [H.kW,vanish_top] at l
 have t:=H.skew (H.sense_eye A) F E
 rw [l,sub_zero] at t
 unfold dim
 rw [H.kW,H.kW,l,t]
 exact⟨sub_nonneg.mp (t ▸ H.toll_nonneg (H.sense_eye A) F E),(by rw[Obs.vanish_iff,zero_div,T1];exact ddX _),Iff.rfl⟩
end Motor
namespace Motor
structure Band (H:Motor b K) (A:K.Wire) where
 pts:∀ o,AddSubgroup (H.Point o A)
 dim:G.R
 ex:∃ E:H.Ticket A,pts=H.pts E/\dim=H.dim E
def band (H:Motor b K) {A:K.Wire} (E:H.Ticket A):H.Band A :=
 ⟨H.pts E,H.dim E,E,rfl,rfl⟩
@[simp] theorem qgY(E:H.Ticket A):(H.band E).pts=H.pts E:=rfl
@[simp] theorem qgS(E:H.Ticket A):(H.band E).dim=H.dim E:=rfl
namespace Band
lemma rep (U:H.Band A):∃ E:H.Ticket A,U=H.band E:=by
 obtain⟨_,_,E,rfl,rfl⟩:=U;exact⟨E,rfl⟩
variable(U V:H.Band A)
lemma detect (o:Obs G) (h:U.pts ⊤ <= V.pts ⊤):
  U.dim<=V.dim/\U.pts o<=V.pts o ∧
   (V.pts o<=U.pts o↔o.Vanish (V.dim - U.dim)):=by
 obtain ⟨E,rfl⟩:=U.rep;obtain ⟨F,rfl⟩:=V.rep
 exact H.detect E F o h
lemma ext (h:U.pts ⊤ = V.pts ⊤):U=V:=by
 have e:U.pts=V.pts :=
  funext λo=>UJ (U.detect V o h.le).2.1 (V.detect U o h.ge).2.1
 have d:U.dim=V.dim:=UJ (U.detect V ⊤ h.le).1 (V.detect U ⊤ h.ge).1
 cases U;cases V;congr
instance:Law (H.Band A) Card.space.witness :=
 Law.present (λE U=>U=H.band E)
lemma legal_band:LD (@band _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λI bR1 E h => ?_;let A:=λj=>bX0 (bR1 j);have hA:AD A:=(bH0.reindex bR1)
 exact(plot_present (λi E U=>U=H.band E) _).mpr ⟨E,h,λ _=>rfl⟩
instance:AllLegal (H.Band A) where
 legal_all U I:=by
  obtain ⟨E,rfl⟩:=U.rep
  exact((legal_band (H:=H) I).app (C4 A I)).app (C4 E I)
lemma present {I:SB} [ZF I] {W:I->K.Wire} {U:∀ i,H.Band (W i)}
  (h:LD U):
  ∃ E:∀ i,H.Ticket (W i),LD E/\U=λi=>H.band (E i):=by
 obtain ⟨E,h,k⟩:=(legal_family_present_iff (λ _ E U=>U=H.band E) _).mp h
 exact⟨E,h,funext k⟩
lemma legal_dim:LD (@dim _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λI bR1 U hU => ?_;let A:=λj=>bX0 (bR1 j);have hA:AD A:=(bH0.reindex bR1)
 obtain ⟨E,h,rfl⟩:=present hU.asLegal
 simp only [qgS]
 exact((H.legal_dim I).app hA).app (plot_iff_legal.mpr h)
def bottom (H:Motor b K) (A:K.Wire):H.Band A :=
 H.band ⟨⊥,0,b.OG,b.good_zero⟩
lemma qOc:LD (bottom H):=by
 refine T4 λI A hA => ?_
 unfold bottom
 apply ((legal_band (H:=H) I).app hA).app
 exact⟨C4 _ I,M1 _ _ _ (X1 _ _ (C4 _ I) ((H.qPP I).app hA))⟩
lemma zj0 (H:Motor b K) (A:K.Wire) (o):(bottom H A).pts o = ⊥ := by
 apply le_bot_iff.mp
 rintro _ ⟨x,_,_,rfl⟩
 change H.snap o ((EllipticRank.Engine.Op.act x 0))∈(⊥ : AddSubgroup (H.Point o A))
 simp
open Classical in
def uC (P:H.Point ⊤ A->Prop):H.Band A :=
 if h:∃ U:H.Band A, ∀ a,a∈U.pts ⊤ ↔ P a then h.choose else bottom H A
lemma DF {P:H.Point ⊤ A->Prop} {U:H.Band A}
  (h:∀ a,a∈U.pts ⊤ ↔ P a):uC P=U:=by
 have k:∃ U:H.Band A, ∀ a,a∈U.pts ⊤ ↔ P a:=⟨U,h⟩
 rw [uC,dite_eq_left k]
 apply ext;ext;rw[k.choose_spec,h]
end Motor.Band
def Card.plus {a:Target s} (E:Card b a) {g} (hg:b.Ok g):Card b a :=
 ⟨E.g⊔g,E.x,E.ok.sup hg,E.good⟩
namespace Motor
variable{E:H.Ticket A}{g:Guard s}{u v:Op s}
lemma zgC (pu:H.Plays o u) (silent:H.Silent o ((EllipticRank.Engine.Op.load u E.g))) (hg:b.Ok g)
  (more:H.Silent o ((EllipticRank.Engine.Op.load u g))):
  H.snap o ((EllipticRank.Engine.Op.act u E.x))∈H.pts (E.plus hg) o :=
 zA (E.plus hg) pu (by rw[Card.plus,Op.load_sup];exact silent.both more)
lemma qTu (k:H.Knows o (E.full (H.eye A)) g) (pu:H.Plays o u)
  (silent:H.Silent o ((EllipticRank.Engine.Op.load u E.g))) (hg:b.Ok g):
  H.snap o ((EllipticRank.Engine.Op.act u E.x))∈H.pts (E.plus hg) o↔H.Silent o ((EllipticRank.Engine.Op.load u g)):=by
 refine ⟨?_,zgC pu silent hg⟩
 rintro ⟨v,pv,h,e⟩
 change H.Silent o ((EllipticRank.Engine.Op.load v ((E.g⊔g)))) at h
 rw [Op.load_sup] at h
 have lock:=((pv.live E.good).snap_eq (pu.live E.good)).mp e
 have diff:H.Silent o ((EllipticRank.Engine.Op.load ((v-u)) (E.full (H.eye A)))):=by
  rw [Card.full,Op.load_sup,Op.load_only,Op.run_see,Op.sub_act]
  exact (h.fst.load_sub silent E.ok pv.stable pu.stable).both lock
 simpa using h.snd.load_sub (diff.trans (k.play (pv.sub pu))) hg pv.stable (pv.sub pu).stable
lemma zj6 (hg:b.Ok g):H.pts (E.plus hg) o<=H.pts E o:=by
 rintro _ ⟨u,p,h,rfl⟩
 change H.Silent o ((EllipticRank.Engine.Op.load u ((E.g⊔g)))) at h
 rw [Op.load_sup] at h
 exact zA E p h.fst
lemma quF (k:H.Knows ⊤ (E.full (H.eye A)) g) (hg:b.Ok g):
  H.dim (E.plus hg)=H.dim E - H.delta E.g g:=by
 have e:(E.plus hg).full (H.eye A)=E.full (H.eye A)⊔g:=sup_right_comm ..
 unfold dim width delta
 rw [e,k.IT]
 simp[Card.plus]
end EllipticRank.Engine.Motor
end
section
open RankCircuits.NSA.Pin21 RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
lemma qbs (x:Store s):(∃ y,L s y=x) \/ ∃ y,R s y=x:=by
 (refine (ask (ad (ad start s) x) _).use ?_;rintro ⟨⟨_,s⟩,x⟩)
 obtain ⟨(_|_),y,e⟩:=Alphabet.channel_surj (I:=Bool) x
 · exact .inl ⟨_,e⟩
 ·exact .inr ⟨_,e⟩
lemma Market.Ready.pair {M:Market b} {f i:Socket s}
  (r:M.Ready o f) (t:M.Ready o i) (a:f.Apart i):
  ∃ k:Socket s,M.Ready o k/\k.comp (L s)=f/\k.comp (R s)=i:=by
 obtain ⟨k,rfl,rfl⟩:=from_pair a
 obtain ⟨_,d,hl⟩:=r
 obtain ⟨_,e,hr⟩:=t
 refine ⟨k,⟨_,d.sup e,?_⟩,rfl,rfl⟩
 intro x m
 obtain ⟨y,rfl⟩:=k.mem_range.mp m
 rcases qbs y with ⟨z,rfl⟩|⟨z,rfl⟩ <;> rw [← Socket.comp_apply]
 · exact Board.G7 le_sup_left (hl (Socket.mem ..))
 ·exact Board.G7 le_sup_right (hr (Socket.mem ..))
namespace Motor
open Knobs
lemma Point.zjC {p q:H.Point o (prod A B)}
  (l:H.act (fst A B) p=H.act (fst A B) q)
  (r:H.act (snd A B) p=H.act (snd A B) q):p=q:=by
 rw [← act_id p,← act_id q,← Coherent.sum_id A B,act_add_map,act_add_map]
 simp only[act_comp,l,r]
variable(H)
def pair (x:H.Signal A) (y:H.Signal B):H.Signal (prod A B) :=
 H.send (inl A B) x+H.send (inr A B) y
lemma legal_pair:LD (@pair _ _ _ _ H):=by
 refine T4 λ _ A hA=>A4 λ _ i B hB=>A4 λ _ j E hE=>A4 λQ k F hF => ?_
 have p:=((hA.reindex i).reindex j).reindex k
 have q:=(hB.reindex j).reindex k
 have e:=hE.reindex k
 have t:=((Coherent.legal_prod (K:=K.toKnobs) Q).app p).app q
 have l:=((Coherent.legal_inl (K:=K.toKnobs) Q).app p).app q
 have r:=((Coherent.legal_inr (K:=K.toKnobs) Q).app p).app q
 have x:=((((H.legal_send Q).app p).app t).app l).app e
 have y:=((((H.legal_send Q).app q).app t).app r).app hF
 exact M1 _ _ _ (X1 _ _ (X1 _ _
  (X1 _ _ (C4 _ Q) ((H.qPP Q).app t)) x) y)
@[simp] theorem fst_pair (x:H.Signal A) (y:H.Signal B):
  H.send (fst A B) (H.pair x y)=x:=by
 rw [pair,send_add,← vH,← vH,Coherent.fst_inl,Coherent.fst_inr]
 simp
@[simp] theorem snd_pair (x:H.Signal A) (y:H.Signal B):
  H.send (snd A B) (H.pair x y)=y:=by
 rw [pair,send_add,← vH,← vH,Coherent.snd_inl,Coherent.snd_inr]
 simp
def product (E:H.Ticket A) (F:H.Ticket B):H.Ticket (prod A B) :=
 let w:=E.into (L s)
 let v:=F.into (R s)
 ⟨w.g⊔v.g,H.pair w.x v.x,w.ok.sup v.ok,(w.good.send _).add (v.good.send _)⟩
lemma qPT:LD (@product _ _ _ _ H):=by
 refine T4 λ _ A hA=>A4 λ _ i B hB=>A4 λ _ j E hE=>A4 λQ k F hF => ?_
 have p:=((hA.reindex i).reindex j).reindex k
 have q:=(hB.reindex j).reindex k
 have e:=hE.reindex k
 have u:=(((Card.legal_into (B:=b) Q).app ((H.qPP Q).app p)).app e).app (C4 (L s) Q)
 have v:=(((Card.legal_into (B:=b) Q).app ((H.qPP Q).app q)).app hF).app (C4 (R s) Q)
 exact⟨Market.BE u.1 v.1,((((H.legal_pair Q).app p).app q).app u.2).app v.2⟩
variable(E:H.Ticket A)(F:H.Ticket B)
lemma zj8 (p:H.Point o (prod A B)):
   p∈H.pts (H.product E F) o↔H.act (fst A B) p∈H.pts E o/\H.act (snd A B) p∈H.pts F o:=by
 have g (k:Socket s):
    H.Silent o ((EllipticRank.Engine.Op.load (plug k) ((H.product E F).g))) ↔
    H.Silent o ((EllipticRank.Engine.Op.load (plug (k.comp (L s))) E.g))/\H.Silent o ((EllipticRank.Engine.Op.load (plug (k.comp (R s))) F.g)):=by
   simp [product,Card.into,← Op.mul_load]
 have eval {k} (w:H.Ready o k):
    H.act (fst A B) (H.snap o ((EllipticRank.Engine.Op.act (plug k) ((H.product E F).x)))) =
     H.snap o ((EllipticRank.Engine.Op.act (plug (k.comp (L s))) E.x)) ∧
    H.act (snd A B) (H.snap o ((EllipticRank.Engine.Op.act (plug k) ((H.product E F).x)))) =
     H.snap o ((EllipticRank.Engine.Op.act (plug (k.comp (R s))) F.x)):=by
   have h:=w.plays.live (H.product E F).good
   rw [h.act,h.act,← H.WG,← H.WG]
   simp [product,Card.into,← Op.mul_act]
 constructor
 · intro m
   obtain ⟨k,w,h,rfl⟩:=TC.mp m
   rw [(eval w).1,(eval w).2]
   exact ⟨zA E (w.comp _).plays ((g k).mp h).1,
    zA F (w.comp _).plays ((g k).mp h).2⟩
 · rintro ⟨l,r⟩
   obtain ⟨i,ni,wi,hi,ei⟩:=oj l 0
   obtain ⟨j,nj,wj,hj,ej⟩:=oj r 1
   have n:i≠j:=by intro e;rw [e,nj] at ni;exact one_ne_zero ni
   obtain ⟨k,w,kl,kr⟩:=wi.pair wj (Owner.apart n)
   refine TC.mpr ⟨k,w,(g k).mpr ?_,Point.zjC ?_ ?_⟩
   · rw [kl,kr];exact ⟨hi,hj⟩
   · rw [(eval w).1,kl,ei]
   ·rw[(eval w).2,kr,ej]
namespace Band
variable{H}(U:H.Band A)(V:H.Band B)
def prod:H.Band (Knobs.prod A B) :=
 uC (λp=>H.act (fst A B) p∈U.pts ⊤ /\ H.act (snd A B) p∈V.pts ⊤)
lemma Jk:(H.band E).prod (H.band F)=H.band (H.product E F) :=
 DF (H.zj8 E F)
lemma zj7 (p:H.Point o (Knobs.prod A B)):
  p∈(U.prod V).pts o↔H.act (fst A B) p∈U.pts o/\H.act (snd A B) p∈V.pts o:=by
 obtain ⟨E,rfl⟩:=U.rep;obtain ⟨F,rfl⟩:=V.rep
 rw[Jk];exact H.zj8 E F p
lemma legal_prod:LD (@prod _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 V hV => ?_;let A:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hA:AD A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let B:=λj=>bX1 (bR2 (bR3 j));have hB:AD B:=((bH1.reindex bR2).reindex bR3);let U:=λj=>bX2 (bR3 j);have hU:AD U:=(bH2.reindex bR3)
 obtain ⟨E,hl,eq⟩:=present hU.asLegal
 change AD (λi=>prod (U i) (V i))
 rw [eq]
 obtain ⟨F,hr,rfl⟩:=present hV.asLegal
 simp only [Jk]
 have t:=((Coherent.legal_prod (K:=K.toKnobs) I).app hA).app hB
 exact ((legal_band (H:=H) I).app t).app
  (((((H.qPT I).app hA).app hB).app (plot_iff_legal.mpr hl)).app (plot_iff_legal.mpr hr))
end Motor.Band
namespace Motor
open Knobs
variable(H)
section
variable{J:SB.{0}}[G.Small J]{W:J->K.Wire}(E:∀ j,H.Ticket (W j))(hw:LD W)(he:LD E)
set_option maxHeartbeats 480000 in
private lemma zfH {T:Probe} {J:T->SB} {i:∀ t,J t}
  (hJ:AD J) (hi:AD i):AD (λt=>channel s (i t)):=by
 dsimp only [channel,Image.pick,ad,adB1,GB]
 exact M1 _ _ _ (X1 _ _
  (X1 _ _ (C4 _ T) hJ) hi)
private lemma zfM (hw:LD W) (he:LD E):
  LD (λj=>(E j).into (channel s j)):=by
 refine T4 λT i hi => ?_
 exact(((Card.legal_into (B:=b) T).app ((H.qPP T).app (hw.map hi))).app (he.map hi)).app (zfH (s:=s) (C4 J T) hi)
private lemma zfN (hw:LD W) (he:LD E):
  LD (λj=>((E j).into (channel s j)).g):=by
 refine T4 λT i hi => ?_
 exact((H.zfM E hw he).map hi).1
private lemma zfO (hw:LD W) (he:LD E):
  LD (λj=>((E j).into (channel s j)).x):=by
 refine T4 λT i hi => ?_
 exact((H.zfM E hw he).map hi).2
def stack (hw:LD W) (he:LD E):H.Ticket (pi W) :=
 ⟨gather (opack λj=>(EllipticRank.Engine.Op.load (plug (channel s j)) ((E j).g))),
  H.pack (λj=>(EllipticRank.Engine.Op.act (plug (channel s j)) ((E j).x))),
  b.zad _ (λj=>by letI:ZF J := @E2 G _ ‹G.Small J›; rw [opack_apply (f:=λj=>(EllipticRank.Engine.Op.load (plug (channel s j)) ((E j).g))) (H.zfN E hw he)];exact (E j).ok.inPlug _),
  H.zbz hw (H.zfO E hw he) (λj=>(E j).good.inPlug _)⟩
set_option maxHeartbeats 498000 in
private lemma zgN {T:Probe} {J:T->SB.{0}} [m:∀ i,G.Small (J i)]
  {F:∀ i,J i->Guard s} (hJ:AD J) (hF:AD F):
  AD (λi=>gather (opack (F i))):=by
 letI:∀ i,ZF (J i):=λi=>@E2 G _ (m i)
 letI:∀ i,HFinite (J i):=λi=>@Scale.small_hFinite G _ (m i)
 simp only [gather_splice]
 have un:AD (λi=>HFinset.univ (J i)):=Scale.plot_univ hJ
 have k:=plot_opack hJ (C4 _ T) hF
 unfold splice
 exact M1 _ _ _ (X1 _ _ (X1 _ _
  (X1 _ _ (X1 _ _ (C4 _ T) hJ) (C4 _ T)) un) k)
set_option maxHeartbeats 514000 in
private lemma zg8 {T:Probe} {J:T->SB.{0}} [m:∀ i,G.Small (J i)]
  {W:∀ i,J i->K.Wire} {E:∀ i, ∀ j,H.Ticket (W i j)}
  {lw:∀ i,LD (W i)} {le:∀ i,LD (E i)}
  (hJ:AD J) (hW:AD W) (hE:AD E):
  AD (λi=>H.stack (E i) (lw i) (le i)):=by
 have into:AD (λi j=>(E i j).into (channel s j)):=by
  refine A4 λI r j hj => ?_
  have q:=(H.qPP I).app ((hW.reindex r).app hj)
  exact (((Card.legal_into (B:=b) I).app q).app ((hE.reindex r).app hj)).app (zfH (s:=s) (hJ.reindex r) hj)
 have load:AD (λi j=>((E i j).into (channel s j)).g):=by
  refine A4 λI r j hj => ?_
  exact ((into.reindex r).app hj).1
 have act:AD (λi j=>((E i j).into (channel s j)).x):=by
  refine A4 λI r j hj => ?_
  exact ((into.reindex r).app hj).2
 exact⟨zgN (G:=G) hJ load,H.zet hJ hW act⟩
lemma qyJ (j):
  H.send (eval W j) (H.stack E hw he).x=(EllipticRank.Engine.Op.act (plug (channel s j)) ((E j).x)) :=
 H.wV hw (x:=λi=>(EllipticRank.Engine.Op.act (plug (channel s i)) ((E i).x))) (H.zfO E hw he) j
open NSA.ShelfModel in
private lemma zfI {Γ:Type*} {C:Context Γ}
  {I:SB.{0}} {J:Γ->Type} (hi:Val C I J)
  {f:NSA.Arr I (ND ℕ)} {F:∀ t,J t->ℕ} (hf:Val C f F)
  {i:I} {j:∀ t,J t} (h:Val C i j):
  Val C (ieval f i) (a:=λ _=>ℕ) (λt=>F t (j t)) :=
 ⟨λg=>P8 (hi.get g) (rep_std _ ℕ) (hf.get g) (h.get g)⟩
private lemma zfL (J:SB.{0}) (fin:HFinite J):
  ∃ n:(NSA.Arr J (ND ℕ)), ∀ j j',n j=n j'→j=j':=by
 classical
 revert fin
 let c:=ad start J
 have l:Rel c (HFinite J) (λt=>Finite t.2):=(askSt (ad start J) (HFinite J)).val
 have a:Val c (NSA.Arr J (ND ℕ)) (λt=>t.2->ℕ) :=
  ⟨λg=>NSA.rep_arr ((show Val c J (λt=>t.2) from UF).get g) (rep_std _ ℕ)⟩
 refine (ask c _ ⟨_,impV l (someV a λn=>everyV (KF UF) λj =>
  everyV (KF (KF UF)) λk =>
   impV (eqV (zfI (KF (KF (KF UF))) C3 L2)
    (zfI (KF (KF (KF UF))) C3 UF)) (eqV L2 UF))⟩).use ?_
 rintro ⟨_,K⟩ f
 letI:=Encodable.ofCountable K
 exact⟨Encodable.encode,λ _ _ h=>Encodable.encode_injective h⟩
set_option maxHeartbeats 566000 in
lemma zj9 [o.q.Small J] (p:H.Point o (pi W)):
   p∈H.pts (H.stack E hw he) o ↔ ∀ j,H.act (eval W j) p∈H.pts (E j) o:=by
 letI:ZF J := @E2 G _ ‹G.Small J›
 let T:=H.stack E hw he
 have tests {k} (w:H.Ready o k):
    H.Silent o ((EllipticRank.Engine.Op.load (plug k) T.g)) ↔
    ∀ j:J,H.Silent o ((EllipticRank.Engine.Op.load (plug (k.comp (channel s j))) ((E j).g))):=by
   simp only [T,stack]
   rw [Silent.qEZ w]
   exact forall_congr' λj=>by rw [opack_apply (f:=λj=>(EllipticRank.Engine.Op.load (plug (channel s j)) ((E j).g))) (H.zfN E hw he),← Op.mul_load,zhm]
 have act {k} (w:H.Ready o k) (j):
    H.act (eval W j) (H.snap o ((EllipticRank.Engine.Op.act (plug k) T.x))) =
    H.snap o ((EllipticRank.Engine.Op.act (plug (k.comp (channel s j))) ((E j).x))):=by
   rw [(w.plays.live T.good).act,← H.WG,H.qyJ,← Op.mul_act,zhm]
 constructor
 · intro m j
   obtain ⟨k,w,g,rfl⟩:=TC.mp m
   rw [act w]
   exact zA (E j) (w.comp _).plays ((tests w).mp g j)
 · intro h
   have fin:=G.small_hFinite J
   obtain ⟨n,inj⟩:=zfL J fin
   have hp:LD (λj=>H.act (eval W j) p):=by
    refine T4 λQ i hi => ?_
    have ev:=((((Coherent.legal_eval (K:=K.toKnobs) Q).app (C4 J Q)).app
     (E5 (λ _=>(inferInstance:K.Ar J)))).app (hw Q)).app hi
    exact ((((H.legal_act (o:=o) Q).app (C4 (pi W) Q)).app (hw.map hi)).app ev).app (C4 p Q)
   obtain ⟨v,lv,y⟩:=qPE E _ h n hw he hp (G4 n)
   obtain ⟨k,w,c⟩:=Ready.glue (λj=>(v j).socket) (by
    refine T4 λT x hx => ?_
    dsimp only [Owner.socket,Image.pick,ad,GB]
    exact M1 _ _ _ (X1 _ _ (C4 _ T) (lv.map hx)))
    (λj=>(y j).2.1) (λj j' a=>Owner.apart (λe=>a (inj j j' (by
     rw [← (y j).1,← (y j').1,e]))))
   refine TC.mpr ⟨k,w,(tests w).mpr (λj => ?_),Point.tuple_ext hw _ _ (λj => ?_)⟩
   · rw [c];exact (y j).2.2.1
   ·rw[act w,c];exact(y j).2.2.2
end
namespace Band
variable{H}
def pi {J:SB.{0}} [G.Small J] {W:J->K.Wire}
  (U:∀ j,H.Band (W j)):H.Band (Knobs.pi W) :=
 uC (λa=>∀ j,H.act (Knobs.eval W j) a∈(U j).pts ⊤)
lemma Pj {J:SB.{0}} [G.Small J] {W:J->K.Wire}
  (E:∀ j,H.Ticket (W j)) (hW:LD W) (hE:LD E):
  pi (λj=>H.band (E j))=H.band (H.stack E hW hE) :=
 DF (H.zj9 E hW hE)
lemma zj5 {J:SB.{0}} [o.q.Small J] [G.Small J] {W:J->K.Wire} (hW:LD W)
  {U:∀ j,H.Band (W j)} (hU:LD U) (a:H.Point o (Knobs.pi W)):
  a∈(pi U).pts o ↔ ∀ j,H.act (Knobs.eval W j) a∈(U j).pts o:=by
 letI:ZF J := @E2 G _ ‹G.Small J›
 obtain ⟨E,h,rfl⟩:=present hU
 rw [Pj E hW h]
 exact H.zj9 E hW h a
lemma legal_pi:LD (@pi _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 U hU => ?_;let J:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hJ:AD J:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let sm:=λj=>bX1 (bR2 (bR3 j));have hsm:AD sm:=((bH1.reindex bR2).reindex bR3);let W:=λj=>bX2 (bR3 j);have hW:AD W:=(bH2.reindex bR3)
 letI:∀ i,G.Small (J i):=sm
 letI:∀ i,ZF (J i):=λi => @E2 G _ (sm i)
 obtain ⟨E,h,k⟩:=select2 hJ.asLegal (λi j E=>U i j=H.band E) (by
  intro _ _ i hi j hj
  obtain ⟨E,h,k⟩:=present (U:=λp=>U (i p) (j p)) (by
   refine T4 λ _ z hz => ?_
   exact (hU.asLegal.map (hi.map hz)).app (hj.map hz))
  exact ⟨E,h,congrFun k⟩)
 have hE:=plot_iff_legal.mpr h
 rw [show U=λi j=>H.band (E i j) from funext λi=>funext (k i)]
 simp only [λi=>Pj (E i) (hW.legal i) (hE.legal i)]
 have ar:=E5 (λi=>(inferInstance:K.Ar (J i)))
 have p:=(((Coherent.legal_pi (K:=K.toKnobs) I).app hJ).app ar).app hW
 exact((legal_band (H:=H) I).app p).app (H.zg8 hJ hW hE)
end EllipticRank.Engine.Motor.Band
end
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
variable(H)
def image (E:H.Ticket A) (f:K.Arr A B):H.Ticket B :=
 ⟨E.g,H.send f E.x,E.ok,E.good.send f⟩
def Z9 (E:H.Ticket A) (f:K.Arr A B):H.Ticket A :=
 E.plus (H.ok_eye (E.good.send f))
lemma legal_image:LD (@image _ _ _ _ H):=by
 refine T4 λ _ A hA=>A4 λ _ i B hB=>A4 λ _ j E hE=>A4 λQ k F hF => ?_
 have p:=((hA.reindex i).reindex j).reindex k
 have q:=(hB.reindex j).reindex k
 have e:=hE.reindex k
 exact⟨e.1,((((H.legal_send Q).app p).app q).app hF).app e.2⟩
lemma qOx:LD (@Z9 _ _ _ _ H):=by
 refine T4 λ _ A hA=>A4 λ _ i B hB=>A4 λ _ j E hE=>A4 λQ k F hF => ?_
 have p:=((hA.reindex i).reindex j).reindex k
 have q:=(hB.reindex j).reindex k
 have e:=hE.reindex k
 have y:=((((H.legal_send Q).app p).app q).app hF).app e.2
 have h:=Market.AP (Market.BP ((H.qPP Q).app q)
  ((H.qOT Q).app q) (C4 0 Q) y)
 exact⟨Market.BE e.1 h,e.2⟩
variable(E:H.Ticket A)(f:K.Arr A B)
lemma pts_image (p:H.Point o B):
   p∈H.pts (H.image E f) o ↔ ∃ a∈H.pts E o,H.act f a=p:=by
 constructor
 · intro m
   obtain ⟨i,w,g,rfl⟩:=TC.mp m
   refine ⟨_,zA E w.plays g,?_⟩
   rw [(w.plays.live E.good).act,← H.WG];rfl
 · rintro ⟨_,m,rfl⟩
   obtain ⟨i,w,g,rfl⟩:=TC.mp m
   rw [(w.plays.live E.good).act,← H.WG]
   exact zA (H.image E f) w.plays g
lemma zOt (o:Obs G):
  H.Knows o (E.full (H.eye A)) {see (H.eye B) 0 (H.send f E.x)} :=
 (Knows.of_le (E.vE (H.sense_eye _)) le_sup_right).send f
lemma zj2 (a:H.Point o A):
   a∈H.pts (H.Z9 E f) o↔a∈H.pts E o/\H.act f a=0:=by
 by_cases m:a∈H.pts E o
 · rw [deI m]
   obtain ⟨i,w,g,rfl⟩:=TC.mp m
   rw [Z9,qTu (H.zOt E f o) w.plays g,(w.plays.live E.good).act,← H.WG,
    (w.plays.live (E.good.send f)).zAv,Op.load_only,Op.run_see]
 ·exact iff_of_false (λk=>m (zj6 _ k)) (λk=>m k.1)
lemma qun:
  H.dim (H.Z9 E f)=H.dim E - H.dim (H.image E f) :=
 quF (H.zOt E f ⊤) _
namespace Band
variable{H}(U:H.Band A)(k:K.Arr A B)
def image:H.Band B:=uC (λp=>∃ a∈U.pts ⊤, H.act k a=p)
def cut:H.Band A:=uC (λa=>a∈U.pts ⊤ /\ H.act k a=0)
lemma rO:(H.band E).image k=H.band (H.image E k) :=
 DF (H.pts_image E k)
lemma OS:(H.band E).cut k=H.band (H.Z9 E k) :=
 DF (H.zj2 E k)
lemma pts_image (p:H.Point o B):
  p∈(U.image k).pts o ↔ ∃ a∈U.pts o,H.act k a=p:=by
 obtain⟨E,rfl⟩:=U.rep;rw[rO];exact H.pts_image E k p
lemma zj1 (a:H.Point o A):
  a∈(U.cut k).pts o↔a∈U.pts o/\H.act k a=0:=by
 obtain⟨E,rfl⟩:=U.rep;rw[OS];exact H.zj2 E k a
lemma legal_image:LD (@image _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 k hk => ?_;let A:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hA:AD A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let B:=λj=>bX1 (bR2 (bR3 j));have hB:AD B:=((bH1.reindex bR2).reindex bR3);let U:=λj=>bX2 (bR3 j);have hU:AD U:=(bH2.reindex bR3)
 obtain ⟨E,h,eq⟩:=present hU.asLegal
 change AD (λi=>image (U i) (k i))
 rw [eq]
 simp only [rO]
 exact((legal_band (H:=H) I).app hB).app (((((H.legal_image I).app hA).app hB).app (plot_iff_legal.mpr h)).app hk)
lemma legal_cut:LD (@cut _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 k hk => ?_;let A:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hA:AD A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let B:=λj=>bX1 (bR2 (bR3 j));have hB:AD B:=((bH1.reindex bR2).reindex bR3);let U:=λj=>bX2 (bR3 j);have hU:AD U:=(bH2.reindex bR3)
 obtain ⟨E,h,eq⟩:=present hU.asLegal
 change AD (λi=>cut (U i) (k i))
 rw [eq]
 simp only [OS]
 exact((legal_band (H:=H) I).app hA).app (((((H.qOx I).app hA).app hB).app (plot_iff_legal.mpr h)).app hk)
lemma rank_length:(U.cut k).dim+(U.image k).dim=U.dim:=by
 obtain ⟨E,rfl⟩:=U.rep
 rw [OS,rO]
 simp[H.qun]
lemma lift_image {I:Probe} {A B:I->K.Wire} {U:∀ i,H.Band (A i)}
  {f:∀ i,K.Arr (A i) (B i)} {p:∀ i,H.Point o (B i)}
  (hA:LD A) (hB:LD B) (hU:LD U) (hf:LD f) (hp:LD p)
  (k:∀ i,p i∈((U i).image (f i)).pts o):
  ∃ a:∀ i,H.Point o (A i),LD a /\ ∀ i,a i∈(U i).pts o/\H.act (f i) (a i)=p i:=by
 obtain ⟨E,h,rfl⟩:=present hU
 simp only [rO,qgY] at k
 have hi:LD (λi=>H.image (E i) (f i)):=by
  refine T4 λT z ez => ?_
  exact ((((H.legal_image T).app (hA.map ez)).app (hB.map ez)).app (h.map ez)).app (hf.map ez)
 obtain ⟨j,lj,w⟩:=qPE _ _ k (λ _=>0) hB hi hp (by refine T4 λT _ _ => ?_;exact C4 _ T)
 have q i:=(w i).2.1.plays.live (E i).good
 have lx:LD (λi=>Op.act (plug (j i).socket) (E i).x):=by
  refine T4 λT x hx => ?_
  have r:AD (λl=>(j (x l)).socket):=by
   dsimp only [Owner.socket,Image.pick,ad,GB]
   exact M1 _ _ _ (X1 _ _ (C4 _ T) (lj.map hx))
  exact ((((Card.legal_into (B:=b) T).app ((H.qPP T).app (hA.map hx))).app (h.map hx)).app r).2
 refine ⟨_,legal_snap q lx,λi=>⟨zA (E i) (w i).2.1.plays (w i).2.2.1,?_⟩⟩
 rw [(q i).act,← H.WG]
 exact(w i).2.2.2
end EllipticRank.Engine.Motor.Band
end
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
def model (H:Motor b K):HX G K where
 Pin:=H.Point
 Zone:=H.Band
 repr o U:=U.pts o
 length:=Band.dim
 act:=H.act
 act_add:=act_add
 act_id:=act_id
 act_comp:=act_comp
 act_add_map:=act_add_map
 ext:=Band.ext
 length_mono U V h:=(U.detect V ⊤ h).1
 detect o U V h:=(U.detect V o h).2.2
 botZone:=Band.bottom H
 imageZone:=Band.image
 cutZone:=Band.cut
 prodZone:=Band.prod
 repr_bot:=Band.zj0 H
 repr_image U f:=U.pts_image f
 repr_cut U f:=U.zj1 f
 repr_prod U V:=U.zj7 V
 rank_length:=Band.rank_length
 pinSpace _:=zhC
 zoneSpace:=Card.space.witness
 legal_zero _:=Point.legal_zero
 legal_add _:=Point.legal_add
 legal_act _:=Motor.legal_act
 legal_length:=Band.legal_dim
 legal_botZone:=Band.qOc
 legal_imageZone:=Band.legal_image
 legal_cutZone:=Band.legal_cut
 legal_prodZone:=Band.legal_prod
 lift_image:=Band.lift_image
 tuple:=Point.tuple
 piZone:=Band.pi
 legal_tuple _:=Point.legal_tuple
 legal_piZone:=Band.legal_pi
 tuple_eval:=Point.tuple_eval
 tuple_ext:=Point.tuple_ext
 repr_pi:=Band.zj5
end EllipticRank.Engine.Motor
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
variable(H)
def zone(E:H.Ticket A):H.model.Zone A:=H.band E
end OAI.NumberTheory.EllipticRank.Engine.Motor
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
variable(H)
lemma legal_zone:LD (@zone _ _ _ _ H):=Band.legal_band
lemma gH(U:H.model.Zone A):∃ E:H.Ticket A,U=H.zone E:=Band.rep U
lemma GP {I:SB} [ZF I] {W:I->K.Wire}
  {U:∀ i,H.model.Zone (W i)} (h:LD U):
  ∃ E:∀ i,H.Ticket (W i),LD E/\U=λi=>H.zone (E i) :=
 Band.present (U:=U) h
lemma qJk (E:H.Ticket A) (f:K.Arr A B):
  (H.zone E).image f=H.zone (H.image E f) :=
 Band.rO ..
lemma ker_zone (E:H.Ticket A) (f:K.Arr A B):
  (H.zone E).ker f=H.zone (H.Z9 E f) :=
 Band.OS ..
lemma zjD (E:H.Ticket A) (F:H.Ticket B):
  (H.zone E).prod (H.zone F)=H.zone (H.product E F) :=
 Band.Jk ..
lemma zfg {I:SB.{0}} [G.Small I] {W:I->K.Wire}
  (E:∀ i,H.Ticket (W i)) (hw:LD W) (he:LD E):
  H.model.piZone (λi=>H.zone (E i))=H.zone (H.stack E hw he) :=
 Band.Pj ..
lemma dim_zone (E:H.Ticket A):
 (H.zone E).dim=H.dim E:=rfl
lemma zPb (E F:H.Ticket A):
  LeAt o (H.zone E) (H.zone F)↔o.Vanish (H.toll (H.eye A) E F) :=
 H.kW E F
lemma zone_le (E F:H.Ticket A):
  H.zone E<=H.zone F↔H.toll (H.eye A) E F=0:=by
 simpa using H.zPb (o:=⊤) E F
def pin(o:Obs G) (x:H.Signal A):H.model.Pin o A:=H.snap o x
lemma JE (p:H.model.Pin o A):
  ∃ x,H.Live o x/\H.pin o x=p :=
 Point.rep p
lemma ziK {I:SB} [ZF I] {W:I->K.Wire}
  {p:∀ i,H.model.Pin o (W i)} (h:LD p):
  ∃ x:∀ i,H.Signal (W i),LD x/\(∀ i,H.Live o (x i)) ∧
   p=λi=>H.pin o (x i) :=
 LK h
lemma legal_pin {I:SB} {W:I->K.Wire} {x:∀ i,H.Signal (W i)}
  (h:∀ i,H.Live o (x i)) (l:LD x:=by exact J1 _):
  LD (λi=>H.pin o (x i)) :=
 legal_snap h l
lemma b9 {E:H.Ticket A} {p:H.model.Pin o A}:
  ((H.zone E).contains p) ↔ ∃ i,H.Ready o i/\H.Silent o ((EllipticRank.Engine.Op.load (plug i) E.g)) ∧
   H.pin o ((EllipticRank.Engine.Op.act (plug i) E.x))=p :=
 TC
lemma Yj (E:H.Ticket A) {u} (a:H.Plays o u) (g:H.Silent o ((EllipticRank.Engine.Op.load u E.g))):
  (H.zone E).contains (H.pin o ((EllipticRank.Engine.Op.act u E.x))) :=
 zA E a g
@[simp] theorem zfy:H.pin o (0:H.Signal A)=0:=H.snap_zero o
end Motor
namespace Market.Live
variable{x y:H.Signal A}
lemma pin_eq (hx:H.Live o x) (hy:H.Live o y):
 H.pin o x=H.pin o y↔H.Silent o {see (H.eye A) 0 (x-y)}:=hx.snap_eq hy
lemma zfx (hx:H.Live o x):
 H.pin o x=0↔H.Silent o {see (H.eye A) 0 x}:=hx.zAv
lemma zfw (hx:H.Live o x) (hy:H.Live o y):
 H.pin o (x+y)=H.pin o x+H.pin o y:=hx.snap_add hy
lemma Us (hx:H.Live o x) (f:K.Arr A B):
  H.model.act f (H.pin o x)=H.pin o (H.send f x) :=
 hx.act f
end EllipticRank.Engine.Market.Live
end
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
abbrev Tick(G:TD):={d:(ND ℝ) // 0<=d/\G.Mod d}
namespace Tick
lemma nonneg(d:Tick G):0<=d.val:=d.property.1
lemma mod(d:Tick G):G.Mod d.val:=d.property.2
lemma e9(d:Tick G):G.Mod (-d.val):=by (exact Grow.negLeft (mod d))
instance:Zero (Tick G):=⟨⟨0,AY,by (exact J2 _ _)⟩⟩
instance:Add (Tick G) :=
 ⟨λd e=>⟨d.val+e.val,NV d.nonneg e.nonneg,by (exact Grow.add (mod d) (mod e))⟩⟩
@[simp] theorem val_add(d e:Tick G):(d+e).val=d.val+e.val:=rfl
def run (d:Tick G) (a:H.model.Pin o A) :=
 H.pin o ((EllipticRank.Engine.Op.act (hop d.val) ((H.JE a).choose)))
variable(d e:Tick G)(a c:H.model.Pin o A)
lemma U7 {x:H.Signal A} (h:H.Live o x):
  d.run (H.pin o x)=H.pin o ((EllipticRank.Engine.Op.act (hop d.val) x)):=by
 obtain ⟨m,k⟩:=(H.JE (H.pin o x)).choose_spec
 rw [run,(m.hop d.mod).pin_eq (h.hop d.mod),← Op.act_sub]
 have z:=((m.pin_eq h).mp k).tick d.mod
 rw [Guard.tick_see,zero_add] at z
 exact z.earlier (by (exact J2 _ _)) d.nonneg
open NSA.Pin21 in
set_option maxHeartbeats 524000 in
lemma legal_run:LD (@run _ _ _ _ H o):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λI bR2 a ha => ?_;let A:=λj=>bX0 (bR1 (bR2 j));have hA:AD A:=((bH0.reindex bR1).reindex bR2);let d:=λj=>bX1 (bR2 j);have hd:AD d:=(bH1.reindex bR2)
 obtain ⟨x,l,h,rfl⟩:=H.ziK ha.asLegal
 change AD (λi=>(d i).run (H.pin o (x i)))
 simp only [λi=>(d i).U7 (h i),dbS]
 refine H.legal_pin (λi=>(h i).hop (d i).mod) ?_
 apply plot_iff_legal.mp
 have hv:AD (λi=>(d i).val):=hd
 have cl:AD (λi=>clk (s:=s) (d i).val):=by
  dsimp only [clk,Image.pick,ad,GB]
  exact M1 _ _ _ (X1 _ _ (C4 _ I) hv)
 have u:AD (λi=>hop (s:=s) (d i).val):=by
  dsimp only [hop,post,Image.pick,GB]
  exact M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ I) cl) hv)
 exact M1 _ _ _ (X1 _ _ (X1 _ _
  (X1 _ _ (C4 _ I) ((H.qPP I).app hA)) u) (plot_iff_legal.mpr l))
@[simp] theorem zOP:(0:Tick G).run a=a:=by
 obtain⟨x,h,rfl⟩:=H.JE a;simp[U7 _ h,show(0:Tick G).val=0 from rfl]
lemma run_run:e.run (d.run a)=(d+e).run a:=by
 obtain ⟨x,h,rfl⟩:=H.JE a;rw [d.U7 h,e.U7 (h.hop d.mod),U7 _ h]
 rw[← Op.mul_act,hop_hop,val_add,GV d.val]
@[simp] theorem run_add:d.run (a+c)=d.run a+d.run c:=by
 obtain ⟨x,h,rfl⟩:=H.JE a;obtain ⟨y,k,rfl⟩:=H.JE c
 rw [← h.zfw k,d.U7 (h.add k),d.U7 h,d.U7 k,
  Op.act_add,(h.hop d.mod).zfw (k.hop d.mod)]
@[simp] theorem run_sub:d.run (a-c)=d.run a - d.run c:=by
 rw[eq_sub_iff_add_eq,← run_add,sub_add_cancel]
lemma act_run (f:K.Arr A B):H.model.act f (d.run a)=d.run (H.model.act f a):=by
 obtain ⟨x,h,rfl⟩:=H.JE a
 rw[d.U7 h,h.Us,d.U7 (h.send f),(h.hop d.mod).Us,qH9]
lemma transport {E:H.Ticket A} {i} (w:H.Ready o i)
  (g:H.Silent o ((EllipticRank.Engine.Op.load (plug i) E.g))):
  H.Plays o (hop d.val*plug i) ∧
  H.Silent o ((EllipticRank.Engine.Op.load ((hop d.val*plug i)) E.g)) ∧
  d.run (H.pin o ((EllipticRank.Engine.Op.act (plug i) E.x)))=H.pin o ((EllipticRank.Engine.Op.act ((hop d.val*plug i)) E.x)):=by
 have p:H.Plays o (hop d.val*plug i):=by
  rw [hop,zia]
  exact (w.tick d.mod).post d.mod d.nonneg
 have hh:H.Silent o (((EllipticRank.Engine.Op.load ((hop d.val*plug i)) E.g)).shift d.val):=by
  rw [Op.mul_load];exact g.tick d.mod
 exact ⟨p,hh.trans (.zLe (p.stable.load E.ok) d.mod d.nonneg),
  by rw[Op.mul_act,d.U7 (w.plays.live E.good)]⟩
lemma run_mem (U:H.model.Zone A) {a:H.model.Pin o A} (h:((U).contains a)):
  ((U).contains (d.run a)):=by
 obtain ⟨E,rfl⟩:=H.gH U
 obtain ⟨i,w,g,rfl⟩:=H.b9.mp h
 obtain ⟨p,z,k⟩:=d.transport (E:=E) w g
 rw[k];exact H.Yj E p z
end EllipticRank.Engine.Tick
end
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
variable{a:Target s}
def Card.move (E:Card b a) {d} (md:G.Mod d):Card b a :=
 ⟨E.g.move (Socket.id s) d,(EllipticRank.Engine.Op.act (post (Socket.id s) d) E.x),
  E.ok.move _ md,E.good.post _ md⟩
set_option maxHeartbeats 524000 in
lemma Card.legal_move:LD (@Card.move _ _ b):=by
 refine T4 λ _ a ha=>A4 λ _ i E he=>A4 λ _ j d hd=>A4 λI k _ _ => ?_
 have hv:=hd.reindex k
 have e:=(he.reindex j).reindex k
 have u:AD (λz=>post (Socket.id s) (d (k z))):=by
   dsimp only [post,Image.pick,GB]
   exact M1 _ _ _ (X1 _ _ (C4 _ I) hv)
 have l:AD (λz=>Op.load (post (Socket.id s) (d (k z))) (E (j (k z))).g):=by
   dsimp only [Op.load,Image.pick,adB1,GB]
   exact M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ I) u) e.1)
 constructor
 · dsimp only [Card.move,Guard.move,Guard.shift,Image.pick,adB1,GB]
   exact M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ I) hv) l)
 · exact M1 _ _ _ (X1 _ _ (X1 _ _
    (X1 _ _ (C4 _ I) (((ha.reindex i).reindex j).reindex k)) u) e.2)
@[simp] theorem Socket.qpv (i:Socket s):i.comp (Socket.id s)=i :=
 Socket.ext _ _ (by simp)
@[simp] theorem Card.back (E:Card b a) {d} (md:G.Mod d):
   (E.move md.neg).move md=E:=by
 apply Card.ext
 · simp only [move,Guard.move_move]
   simp [Guard.move]
 ·simp[move,← Op.mul_act,Op.post_mul_post]
@[simp] theorem Card.out (E:Card b a) {d} (md:G.Mod d):
  (E.move md).move md.neg=E:=by
 simpa using E.back md.neg
private def values (H:Motor b K) (o:Obs G) (E:H.Ticket A) (x:H.Signal A) :=
 ∃ i,H.Ready o i/\H.Silent o ((EllipticRank.Engine.Op.load (plug i) E.g))/\(EllipticRank.Engine.Op.act (plug i) E.x)=x
private lemma qIc {E:H.Ticket A} {x} {d} (md:G.Mod d):
  values H o E x->values H o (E.move md) ((EllipticRank.Engine.Op.act (hop d) x)):=by
 rintro ⟨i,w,g,rfl⟩
 refine ⟨_,w.tick md,?_,?_⟩
 · simpa [Card.move,Guard.tick,Guard.move,Guard.load_shift,← Op.mul_load] using g.tick md
 ·simp[Card.move,hop,← Op.mul_act]
lemma Tick.mem_move (E:H.Ticket A) (d:Tick G) (p:H.model.Pin o A):
   ((H.zone (E.move d.mod)).contains p) ↔ ∃ q,(H.zone E).contains q/\d.run q=p:=by
 constructor
 · intro m
   obtain ⟨i,w,g,rfl⟩:=H.b9.mp m
   have z:=qIc (H:=H) (E:=E.move d.mod) d.e9 ⟨i,w,g,rfl⟩
   rw [Card.out] at z
   obtain ⟨j,v,h,t⟩:=z
   exact ⟨_,H.Yj E v.plays h,by
    rw [d.U7 (v.plays.live E.good),t, <- Op.mul_act,hop_hop]
    simp⟩
 · rintro ⟨_,m,rfl⟩
   obtain ⟨i,w,g,rfl⟩:=H.b9.mp m
   obtain ⟨j,v,h,t⟩:=qIc (H:=H) (E:=E) d.mod ⟨i,w,g,rfl⟩
   rw [d.U7 (w.plays.live E.good),← t]
   exact H.Yj _ v.plays h
end EllipticRank.Engine
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
variable(H)
def kernel (E:H.Ticket A) (d:Tick G):H.Ticket A :=
 E.plus (Budget.P4 (H.sense_eye A) d.e9 E.good)
set_option maxHeartbeats 524000 in
lemma qPi:LD (@kernel _ _ _ _ H):=by
 refine T4 λ _ A ha=>A4 λ _ i E he=>A4 λI j d hd => ?_
 have a:=(ha.reindex i).reindex j
 have e:=he.reindex j
 have h:AD (λz=>(d z).val):=hd
 have neg:AD (λz => -(d z).val):=U2 (λx:ℝ => -x) h
 exact ⟨Market.BE e.1 (Market.AP (Market.BP
  ((H.qPP I).app a) ((H.qOT I).app a) neg e.2)),e.2⟩
end Motor
namespace Tick
variable(d:Tick G)
lemma killed {x:H.Signal A} (hx:H.Live o x):
  d.run (H.pin o x)=0↔H.Silent o {see (H.eye A) (-d.val) x}:=by
 rw [d.U7 hx,(hx.hop d.mod).zfx]
 simpa using (zy3 (M:=H.toMarket) (o:=o)
  (g:={see (H.eye A) (-d.val) x}) d.mod)
lemma qVU (E:H.Ticket A) (p:H.model.Pin o A):
   ((H.zone (H.kernel E d)).contains p)↔((H.zone E).contains p)/\d.run p=0:=by
 rw [H.b9,H.b9]
 simp only [kernel,Card.plus,Op.load_sup,Op.load_only,Op.run_see,Silent.qjx]
 constructor
 · rintro ⟨i,w,⟨g,h⟩,rfl⟩
   exact ⟨⟨i,w,g,rfl⟩,(d.killed (w.plays.live E.good)).mpr h⟩
 · rintro ⟨⟨i,w,g,rfl⟩,h⟩
   exact⟨i,w,⟨g,(d.killed (w.plays.live E.good)).mp h⟩,rfl⟩
lemma quE (E:H.Ticket A):
  H.dim (E.move d.mod)=H.dim E - H.dim (H.kernel E d):=by
 have k:H.Knows ⊤ (E.full (H.eye A)) {see (H.eye A) (-d.val) E.x} :=
  (Knows.of_le (E.vE (H.sense_eye A)) le_sup_right).earlier d.e9 (neg_nonpos.mpr d.nonneg)
 rw [kernel,quF k,sub_sub_cancel]
 unfold delta
 rw [← H.move (E.ok.sup k.right) (Socket.id s) d.mod,
  <- H.move E.ok (Socket.id s) d.mod]
 simp[dim,width,Card.move,Card.full,Guard.move]
lemma zIB (tiny:G.Tiny d.val) (p:H.model.Pin o A)
  (h:d.run p=0):p=0:=by
 obtain ⟨x,hx,rfl⟩:=H.JE p
 rw [d.killed hx] at h
 exact hx.zfx.mpr (h.trans ((Knows.refl h.ok).close (by (exact Much.negLeft tiny))))
end EllipticRank.Engine.Tick
end
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.prev-> KF,NSA.Pin21.extend-> GB,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
section
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
variable{z:Input}
abbrev bM(z:Input):=HFinset (keys (abc z))
def AA (i:Socket (abc z)) (s:bM z):bM z :=
 (by refine(im (fgS z (fgI z (GB start z.2 C2) i UF) s L2) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT))))));exact(λρ=>Finset.image (Alphabet.Key.rename ρ.1.2 0) ρ.2))
lemma jW (i:Socket (abc z)) (s) (j:Key (abc z)):
  j∈ AA i s ↔ ∃ k:Key (abc z),k∈s/\k.rename i 0=j:=by
 (refine(askWire (fgK z (fgS z (fgI z (GB start z.f C2) i UF) s L2) j C3) _ (d:=?_)).use ?_;(constructor;(apply iffV;exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)))) (K1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) rfl vT)) UF));(apply someV;(case h=>exact(Q2 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT))));(case q=>exact λρ=>ρ.2∈ρ.1.1.2/\ρ.2.rename ρ.1.1.1.2 0=ρ.1.2);(case k=>intro;apply laterV;(apply andV;exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) C3) UF));(apply eqV;(apply K1;(iterate 4 apply Y1);apply W1;exact(K1 (Y1 W1 qh4) rfl vT);exact qh3;apply C2;exact UF;rfl;rfl);exact L2));rfl))));rintro⟨⟨⟨⟨_,cap0⟩,i⟩,s⟩,j⟩);simp
lemma JP (i:Socket (abc z)) {s t} (h:s<=t):
  AA i s<= AA i t:=by
 intro j u
 obtain ⟨a,b,rfl⟩:=(jW ..).mp u
 exact(jW ..).mpr ⟨_,h b,rfl⟩
lemma zjd (i:Socket (abc z)) {s} {j:Key (abc z)} (h:j∈ AA i s):
  j.store∈i.range:=by
 obtain⟨k,_,rfl⟩:=(jW ..).mp h;(refine(askWire (fgK z (fgI z (GB start z.f C2) i UF) k L2) _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 3 apply Y1);apply W1;exact(K1 (Y1 W1 C3) rfl vT);exact(K1 (Y1 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)) L2) rfl vT);(apply K1;apply Y1;apply Y1;apply W1;exact(K1 (Y1 W1 C3) rfl vT);(apply K1;(iterate 4 apply Y1);apply W1;exact(K1 (Y1 W1 C3) rfl vT);exact L2;apply C2;exact UF;rfl;rfl);rfl;rfl)));rintro⟨⟨⟨_,cap0⟩,i⟩,k⟩);exact⟨_,rfl⟩
@[simp] theorem TW (g h:Guard (abc z)):
 root (g⊔h)=root g⊔root h:=by (refine(askWire (fgG z (fgG z (GB start z.f C2) g UF) h L2) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) L2) UF) rfl vT)) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) (K1 (Y1 (Y1 W1 C3) L2) rfl vT)) (K1 (Y1 (Y1 W1 C3) UF) rfl vT)) rfl vT)));rintro⟨⟨⟨_,cap0⟩,g⟩,h⟩);ext;simp[roots,or_and_right,exists_or]
variable{a:Target (abc z)}
@[simp] theorem NE (r:Sensor a) (d x):
 root {see r d x}=x.support:=by (refine(askWire (GB (GB (GB (fgA z (GB start z.f C2) a UF) r (Q2 (Y1 (Y1 W1 (u0 z L2)) UF))) d C2) x (Q2 (Y1 (Y1 W1 (u0 z qh3)) C3))) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 W1 qh4) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)) qh3) C3) L2) UF) rfl vT)) rfl vT)) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)) qh3) UF) rfl vT)));rintro⟨⟨⟨⟨⟨_,cap0⟩,a⟩,r⟩,d⟩,x⟩);ext;simp[roots]
lemma Lp (i) (x:Expr a):
  ((EllipticRank.Engine.Op.act (plug i) x)).support<= AA i x.support:=by
 intro j m;rw[jW];exact(x.mem_post i 0).mp m
private lemma zrz {j:Key (abc z)} {g:Guard (abc z)}:
  j∈root g ↔ ∃ c∈g,j∈root {c}:=by
 (refine (askWire (fgK z (fgG z (GB start z.f C2) g UF) j L2) _ (d:=?_)).use ?_;(constructor;(apply iffV;exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) (K1 (Y1 (Y1 W1 C3) L2) rfl vT)) UF));(apply someV;(case h=>exact(Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT))));(case q=>exact λρ=>ρ.2∈ρ.1.1.2/\ρ.1.2∈roots {ρ.2});(case k=>intro;apply laterV;(apply andV;exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)))) C3) UF));exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)))) (K1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)))) UF) rfl vT)) rfl vT)) L2)));rfl))));rintro ⟨⟨⟨_,F⟩,g⟩,j⟩)
 simp[roots]
lemma zrC (i) (g:Guard (abc z)):
  root ((EllipticRank.Engine.Op.load (plug i) g))<= AA i (root g):=by
 intro j m
 obtain ⟨c,h,u⟩:=zrz.mp m
 obtain ⟨c,k,rfl⟩:=(post i 0).mem_load.mp h
 obtain ⟨a,r,d,x,rfl⟩:=Claim.form c
 rw [Op.run_see,NE] at u
 refine JP i ?_ (Lp i x u)
 rw [← NE r d x]
 intro t h
 exact zrz.mpr ⟨_,k,h⟩
namespace Firing
variable{ω:Oracle.Eye}{v:Mode z}{x y:Bed z}{p:Firing x}{s t:bM z}
private lemma qel {q:Firing x}:Agree s p q->t <= s->Agree t p q:=by
 let C:=GB (GB (GB (fgS z (fgS z (GB start z.f C2) s UF) t L2) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 qh3) UF))) q (Q2 (Y1 (Y1 W1 qh4) L2))
 (refine(askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh4) C3) L2) UF));(apply impV;(apply everyV;(case h=>exact(Q2 (Y1 W1 (K1 (Y1 W1 qh5) rfl vT))));(case q=>exact λi=>i.2∈i.1.1.1.1.2->i.2∈i.1.1.1.1.1.2);(case k=>intro;apply laterV;(apply impV;exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh6) rfl vT)))) qh4) UF));exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh6) rfl vT)))) qh5) UF)));rfl));exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh3) C3) L2) UF)))));intro u r l j m);exact r j (l j m)
lemma Free.down (h:p.Free ω v s) (l:t <= s):p.Free ω v t:=by
 refine ⟨h.mirror,h.ok,λq k => ?_⟩
 obtain ⟨f,hf,r⟩:=h.lifts q k
 exact⟨f,hf,qel r l⟩
variable(i:Socket (abc z))
def inside(p:Firing x):Firing x:=(by refine(im (fgI z (GB (GB (GB start z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) i C3) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 qh3) C3)));exact(λρ=>Assign.inner ρ.1.2 ρ.2 0))
def outside(p:Firing x):Firing x:=(by refine(im (fgI z (GB (GB (GB start z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) i C3) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 qh3) C3)));exact(λρ=>Assign.outer ρ.1.2 ρ.2 0))
lemma Ok.inside (h:p.Ok ω v):(p.inside i).Ok ω v:=by
 have e:p.inside i=p.cross (Socket.id _) i 0:=by
  (refine (askWire (fgI z (GB (GB (GB start z.f C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) i C3) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT);(apply K1;(iterate 6 apply Y1);apply W1;exact qh3;exact C3;exact L2;exact UF;apply C2;exact(K1 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)) rfl vT);rfl;rfl)));rintro ⟨⟨⟨⟨_,cap0⟩,x⟩,p⟩,i⟩);funext j
  have e:=Assign.outer_rename (p.inner i 0) (.refl _) 0 j
  unfold Alphabet.Key.rename at e;rw [add_zero] at e;exact e.symm
 rw[e];exact h.cross _ _ z.G.mod_zero AY
private lemma zbi {F:Frame} {X:Material F} (p:Assign X) (i:(letters F).Socket):
  p.outer i 0=(p.inner (.refl _) 0).outer i 0:=by
 congr 1;funext j;unfold Assign.inner Alphabet.Key.rename;rw[add_zero];rfl
lemma Ok.outside (h:p.Ok ω v):(p.outside i).Ok ω v:=by
 have e:p.outside i=p.cross i (Socket.id _) 0:=by
  (refine (askWire (fgI z (GB (GB (GB start z.f C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) i C3) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT);(apply K1;(iterate 6 apply Y1);apply W1;exact qh3;exact C3;exact L2;exact(K1 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)) rfl vT);apply C2;exact UF;rfl;rfl)));rintro ⟨⟨⟨⟨_,cap0⟩,x⟩,p⟩,i⟩);exact zbi p i
 rw[e];exact h.cross _ _ z.G.mod_zero AY
private lemma zbg {F:Frame} {X Y:Material F} {S:Finset (letters F).Key}
  {P:Assign X} {Q:Assign Y} {I:(letters F).Socket} {T:Y.Hom X}
  (e:∀ j∈S,P.pre T j=Q.inner I 0 j):
  ∀ j∈S.image (Alphabet.Key.rename I 0),(P.outer I 0).pre T j=Q j:=by
 intro j m
 obtain ⟨k,n,rfl⟩:=Finset.mem_image.mp m
 simp only [Assign.pre,Assign.outer_rename]
 exact e k n
private lemma qem {q:Firing y} {f:Link y x}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {S:∀ i,Finset (letters (F i)).Key} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (Y i)} {I:∀ i,(letters (F i)).Socket} {T:∀ i,Slab.Hom (Y i) (X i)}
  (hF:Val C z.f F) (hs:Val C s S) (hy:Val C y Y) (hx:Val C x X) (hp:Val C p P) (hf:Val C f T) (hq:Val C q Q) (hi:Val C i I):
  Agree s (p.pre f) (q.inside i)->Agree (AA i s) ((p.outside i).pre f) q:=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hs) hy) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hx) hy) hp) hf) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hy) hq) hi) rfl vT)));exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 (Y1 (Y1 W1 hF) hi) hs) rfl vT)) hy) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hx) hy) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hx) hp) hi) rfl vT)) hf) rfl vT)) hq))));intro t)
 exact zbg (S:=S t) (P:=P t) (Q:=Q t) (I:=I t) (T:=T t)
private lemma zbh {q:Firing y} {f:Link y x}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {S:∀ i,Finset (letters (F i)).Key} {P:∀ i,Assign (X i)}
  (hF:Val C z.f F) (hs:Val C s S) (hy:Val C y Y) (hx:Val C x X) (hp:Val C p P):
  Agree s (p.pre f) (q.inside i)->Agree (AA i s) ((p.outside i).pre f) q:=by
 let Z:=fgI z (GB (GB C f (Q2 (Y1 (Y1 (Y1 W1 hF) hy) hx))) q (Q2 (Y1 (Y1 W1 (KF hF)) (KF hy)))) i (KF (KF hF))
 exact qem i (C:=Z) (s:=s) (p:=p) (q:=q) (f:=f) (KF (KF (KF hF))) (KF (KF (KF hs))) (KF (KF (KF hy))) (KF (KF (KF hx))) (KF (KF (KF hp))) C3 L2 UF
lemma Free.outside (h:p.Free ω v s):(p.outside i).Free ω v (AA i s):=by
 refine ⟨h.mirror,h.ok.outside _,λ{qqi1} q k => ?_⟩
 obtain ⟨f,hf,r⟩:=h.lifts _ (k.inside i)
 refine ⟨f,hf,?_⟩
 let C:=(GB (GB (GB (fgS z (GB start z.f C2) s UF) qqi1 (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 qh3) UF)))
 exact zbh i (C:=C) (s:=s) (p:=p) (q:=q) (f:=f) qh4 qh3 C3 L2 UF r
def stitch (j) (p:Firing x) (q:Firing y) :=
 join i.range (p.outside i) (q.outside j)
lemma Free.stitch {q:Firing y} (h:p.Free ω v s) (k:q.Free ω v t)
   {i j} (a:i.Apart j):
   (stitch i j p q).Free ω v (AA i s⊔AA j t):=by
 refine (h.outside _).join _ (k.outside _) (λu m => ?_)
 rcases mem_sup.mp m with l|l
 · exact ⟨λ _=>l,λn=>(n (zjd i l)).elim⟩
 · have e:=a.symm (zjd j l)
   exact⟨λn=>((show u.store∉i.range from by simpa using e) n).elim,λ _=>l⟩
end Firing
end
end EllipticRank.Forge
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
namespace EllipticRank.Desk
open RankCircuits NSA Growth
variable{G H:TD}
def Carry(x:H.R) (a:G.R):Prop:=(AlmostEq G.v x.val a.val)
namespace Carry
variable{x y:H.R}{a b:G.R}
lemma sub (p:Carry x a) (q:Carry y b):Carry (x-y) (a-b):=by
 unfold Carry;rw [da7,da7]
 change (Much _ (_ - _) 1)
 rw [sub_sub_sub_comm]
 exact Scale.Tiny.sub p q
lemma mul (p:Carry x a) (q:Carry y b):Carry (x*y) (a*b):=by
 unfold Carry at *
 exact p.mul q (p.bounded a.mod) (q.bounded b.mod)
lemma res (le:G<=H) {r:(ND ℝ)} (hr:G.Mod r):
 Carry (H.res r) (G.res r):=by
 exact((A1 (hr.mono le)).shrink le).symm.trans (A1 hr)
lemma one:Carry (1:H.R) (1:G.R):=by unfold Carry;(exact dek (Eq.refl ↑1))
lemma ofNat (n:ℕ) [n.AtLeastTwo]:
 Carry (ofNat(n):H.R) (ofNat(n):G.R):=by unfold Carry;(exact dek (Eq.refl ↑(OfNat.ofNat n)))
lemma tiny (p:Carry x a) (h:G.Tiny x.val):a=0:=by
 apply deA.mpr
 exact (dcp p).trans (by
  rw [T1]
  change Much G.v (x.val - 0) 1
  rw [sub_zero]
  exact h)
lemma mono (p:Carry x a) (q:Carry y b) (h:x<=y):a<=b:=by
 exact dbI.mpr ((AlmostEq.congr_le p q).mp
  (W5 (daJ.mpr h)))
lemma transit {L:TD} {c:L.R} (le:L<=G) (p:Carry x a) (q:Carry a c):
  Carry x c :=
 (AlmostEq.shrink p le).trans q
lemma div (p:Carry x a) (q:Carry y b) (h:b≠0):Carry (x/y) (a/b):=by
 rw [JJ,JJ]
 apply p.mul
 unfold Carry at *
 rw [ddG,ddG]
 have ne:¬ G.Tiny y.val:=λk=>h (tiny q k)
 have hn:y.val≠0:=Grow.nonzeroNotTiny ne
 have hb:b.val≠0:=λe=>h (Scale.R.val_injective (e.trans daP.symm))
 have hm:G.Mod y.val⁻¹:=dbj ne
 have z:=(q.mul_left hm).mul_right (show G.Mod b.val⁻¹ from (b⁻¹).mod)
 rw [inv_mul_cancel₀ hn,FU,AK,mul_inv_cancel₀ hb,XU] at z
 exact z.symm
end EllipticRank.Desk.Carry
section
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX
namespace Tune
variable{G L:TD}{t:Tune G L}{X Y:G.R}{x y:L.R}
def Fits(t:Tune G L) (X:G.R):=L.Mod (X/t.unit).val
def score(t:Tune G L) (X:G.R):L.R:=L.res (X/t.unit).val
lemma Fits.span (h:t.Fits X):t.Span X (t.score X) :=
 A1 h
lemma Span.fits (h:t.Span X x):t.Fits X:=by
 unfold Span Fits at *
 (exact AlmostEq.grow (dcp h) (Scale.R.mod x))
lemma Span.score (h:t.Span X x):t.score X=x :=
 Scale.res_eq h
lemma Fits.of_le (h:t.Fits X) (p:0<=Y) (e:Y<=X):t.Fits Y:=by
 unfold Fits at *
 have upper:Y/t.unit<=X/t.unit:=by gcongr;exact t.pos.le
 have lower:0<=Y/t.unit:=HK p t.pos.le
 exact (M4 (by simpa only [← T1 (G:=G),daJ] using lower)
   (daJ.mpr upper)).trans h
lemma legal_score {P:Probe} {X:P->G.R} (h:LD X) (k:∀ p,t.Fits (X p)):
  LD (λp=>t.score (X p)):=by
 have a:LD (λp=>X p/t.unit):=by
  simp only [JJ]
  refine T4 λT i hi => ?_
  exact ((Scale.legal_mul T).app (h.map hi)).app (C4 (t.unit)⁻¹ T)
 obtain ⟨g,hg⟩:=a.approxRes
 refine legal_of_approx (λp=>g p) (G4 g) (λp => ?_)
 have hp:=(k p).span
 unfold Span at hp
 exact((hg p).shrink t.le).trans hp
abbrev zoom (t:Tune G L) (s:Obs L):Obs G where
 q:=s.q
 le:=s.le.trans t.le
 unit:=G.res s.unit.val*t.unit
 pos:=PU (by
  have q:G.Mod s.unit.val:=s.unit.mod.mono t.le
  rw [← db7,lt_iff_not_ge]
  intro h
  have b:=((J3 q G.mod_zero).mp h).shrink t.le
  exact(not_le.mpr s.pos) (dbI.mpr (by rw[T1];exact b))) t.pos
lemma Span.vanish (h:t.Span X x) (s:Obs L):
  (t.zoom s).Vanish X↔s.Vanish x:=by
 have v:(t.zoom s).Vanish X ↔
    (Much s.q.v ((X/t.unit).val) ((G.res s.unit.val).val)):=by
  change (Much s.q.v X.val ((G.res s.unit.val*t.unit).val))↔_
  have u:t.unit.val≠0:=by
    intro e;apply t.pos.ne';exact Scale.R.val_injective (e.trans daP.symm)
  rw [T2,E3]
  constructor
  · intro z
    have e:=z.mul_cancel_right (inv_ne_zero u)
    rw [AK,mul_inv_cancel₀ u,XU,← JJ] at e
    exact e
  · intro z
    have e:=z.mul_cancel_right u
    rw [div_mul_cancel₀ _ u] at e
    exact e
 rw [v]
 unfold Span at h
 have move {a b u v:Hy ℝ} (e:AlmostEq L.v a b)
    (d:AlmostEq L.v u v) (l:Grow L.v 1 v)
    (z:Much s.q.v b u):Much s.q.v a v:=by
  have left:Much s.q.v (a-b) v :=
    (Much.trans_grow e l).shrink s.le
  have right:Much s.q.v (u-v) v :=
    (Much.trans_grow d l).shrink s.le
  have low:Grow s.q.v u v:=by
    simpa only [sub_add_cancel] using right.grow.add (Q6 v)
  simpa only [sub_add_cancel] using left.add (z.trans_grow low)
 have close:AlmostEq L.v s.unit.val (G.res s.unit.val).val :=
  (A1 (s.unit.mod.mono t.le)).shrink t.le
 have low {v:Hy ℝ} (e:AlmostEq L.v s.unit.val v):Grow L.v 1 v:=by
  by_contra hn
  apply s.pos.ne'
  apply deA.mpr
  rw [T1]
  exact e.trans (by unfold AlmostEq;rw [sub_zero];exact hn)
 exact⟨move h.symm close.symm (low (ddw _)),move h close (low close)⟩
end Tune
variable{G L:TD}{kx:Sig G}{ky:Sig L}{C:HX G kx}{D:HX L ky}{X:C.Obj}{x:D.Obj}{t:Tune G L}{I:SB.{0}}[G.Small I][L.Small I]
namespace Tune
lemma qBd (t:Tune G L) {F:I->G.R} {f:I->L.R} {g:I->(ND ℝ)}
  (hg:LD g) (h:∀ i,(AlmostEq G.v (g i) ((F i).val))) (k:∀ i,(AlmostEq L.v (g i) ((f i).val))):
  t.Fix (Scale.sum F) (Scale.sum f):=by
 have:=L.small_hFinite I
 unfold Fix
 exact((ddV hg h).shrink t.le).symm.trans (ddV hg k)
lemma qBe (t:Tune G L) {g:I->(ND ℝ)}
  (hg:LD g) (h:∀ i,L.Mod (g i)):
  t.Fix (Scale.sum (λi=>G.res (g i))) (Scale.sum (λi=>L.res (g i))) :=
 t.qBd hg (λi=>A1 ((h i).mono t.le)) (λi=>by (exact A1 (h i)))
lemma qBc {F:I->G.R} {f:I->L.R} (hF:LD F)
  (h:∀ i,t.Fix (F i) (f i)):t.Fix (Scale.sum F) (Scale.sum f):=by
 have:Testable I:=E2 G I
 obtain ⟨g,hg,k⟩:=Legal.liftRes hF
 unfold Fix at h
 subst F
 exact t.qBd (g:=λi=>g i) (λ _=>A4 λJ _ _ a=>B1 (G4 g J) a)
  (λi=>by (exact A1 (hg i))) (λi=>((A1 (hg i)).shrink t.le).trans (h i))
end Tune
namespace Portal
variable{a:Portal t X x}
lemma meet {U:I->X.Sub} {u:I->x.Sub}
   (h:∀ i,a.Matches (U i) (u i)) (hU:LD U:=by assumption) (hu:LD u:=by assumption):
   a.Matches ((HX.Obj.Sub.meet (λi=>U i))) ((HX.Obj.Sub.meet (λi=>u i))):=by
 have lc:Legal (λi=>t.cell (U i)):=by unfold Tune.cell;exact λI_1=>dao λJ r x a=>dam (dam (dam (dam (HX.Obj.Sub.legal_pi J) (daf t.idx J)) (da6 λi=>t.small)) (dao
                                                 λJ_1 r x a=>C4 X J_1)) (A4 λJ_1 r x_1 a_1=>B1 (hU J_1) (B1 (T3 a J_1) (B1 (G4 r J_1) (XX J_1))))
 have eqn:t.cell (HX.Obj.Sub.meet U)=HX.Obj.Sub.meet (λi=>t.cell (U i)):=by
   apply HX.Obj.Sub.ext
   intro p
   rw [HX.Obj.Sub.mem_meet lc]
   simp (disch:=first | assumption | exact PW _) [Tune.cell]
   exact forall_comm
 intro p
 rw [eqn,HX.Obj.Sub.mem_meet lc,HX.Obj.Sub.mem_meet hu]
 exact forall_congr' λi=>h i p
variable{Y:I->C.Obj}{y:I->D.Obj}{b:∀ i,Portal t (Y i) (y i)}
lemma zfe {F:∀ i,(WD X (Y i))} {f:∀ i,(WD x (y i))}
   (h:∀ i,a.Maps (b i) (F i) (f i)) (hY:LD Y:=by assumption) (hy:LD y:=by assumption)
   (hF:LD F:=by assumption) (hf:LD f:=by assumption):
   a.Matches (Hom.pi F).ker (Hom.pi f).ker:=by
 rw [Hom.ker_pi (hA:=by exact λI=>hY I) (hf:=by exact λI=>hF I),Hom.ker_pi (hA:=by exact λI=>hy I) (hf:=by exact λI=>hf I)]
 exact meet (hU:=by exact λI_1=>A4 λJ r x a=>B1 (B1 (B1 (Hom.legal_ker J) (C4 X J)) (B1 (hY J) a)) (B1 (hF J) a))
   (hu:=by exact λI_1=>A4 λJ r x_1 a=>B1 (B1 (B1 (Hom.legal_ker J) (C4 x J)) (B1 (hy J) a)) (B1 (hf J) a)) (λi=>(h i).ker)
lemma Qj {F:∀ i,(WD X (Y i))} {f:∀ i,(WD x (y i))}
  (h:∀ i,a.Maps (b i) (F i) (f i)) (hY:LD Y:=by assumption) (hy:LD y:=by assumption)
  (hF:LD F:=by assumption) (hf:LD f:=by assumption):
  t.Span (Hom.pi F).range.dim (Hom.pi f).range.dim:=by
 have e:=a.dim.sub (zfe h hY hy hF hf).dim
 rwa[← (Hom.pi F).dim_ker_add_range, <- (Hom.pi f).dim_ker_add_range,ddc,ddc] at e
end EllipticRank.Low.Portal
end
namespace EllipticRank.FQ
section
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth HX
variable{z:Input}{r:Zoom z}{m:Mill z}{M:Mill r.high}
structure Shuttle (c:Chute r m M) (X:M.C.Obj) (x:m.C.Obj)
  extends Cable c X.wire x.wire where
 num:toCable.zip X.num=x.num
 den:toCable.zip X.den=x.den
namespace Shuttle
variable{c:Chute r m M}{X Y Z T:M.C.Obj}{x y v t:m.C.Obj}{I J:SB.{0}}[z.G.Small I][z.G.Small J](p:Shuttle c X x)(q:Shuttle c Y y)(k:Shuttle c Z v)
def send (U:X.Sub):x.Sub where
 zone:=p.zip U.zone
 lo:=p.den ▸ p.mono U.lo
 hi:=p.num ▸ p.mono U.hi
lemma legal_send:LD p.send:=by
 refine T4 λT U h => ?_
 exact(p.toCable.legal_zip T).app ((Obj.Sub.legal_zone.map (C4 X T)).app h)
lemma zone(U:X.Sub):(p.send U).zone=p.zip U.zone:=rfl
@[simp] theorem send_top:p.send ⊤ = ⊤ := db1 p.num
@[simp] theorem send_bot:p.send ⊥ = ⊥ := db1 p.den
@[simp] theorem send_inf (U V:X.Sub):
  p.send (U⊓V)=p.send U⊓p.send V :=
 db1 (p.zOX _ _)
lemma send_mono:Monotone p.send:=λ _ _ h =>
 Obj.Sub.zone_le.mp (p.mono (Obj.Sub.zone_le.mpr h))
lemma ht_send (U:X.Sub):
  letI:r.high.G.Light r.high.marks:=r.high.marks_light
  (AlmostEq z.G.v ((M.ht U.zone).val) ((m.ht (p.send U).zone).val)) :=
 p.qIL U.zone
lemma dim_send (U:X.Sub):
  (AlmostEq z.G.v U.dim.val ((p.send U).dim.val)):=by
 unfold Obj.Sub.dim;rw [zone,←p.den]
 rw [da7,da7]
 change (Much z.G.v (_ - _) 1)
 rw [sub_sub_sub_comm]
 exact Scale.Tiny.sub (G:=z.G) (p.quR U.zone) (p.quR X.den)
def prod:Shuttle c ((HX.Obj.prod X Y)) ((HX.Obj.prod x y)) where
 toCable:=p.toCable.prod q.toCable
 num:=(p.zO0 _ _ _).trans (by rw [p.num,q.num])
 den:=(p.zO0 _ _ _).trans (by rw[p.den,q.den])
@[simp] theorem zwp (U:X.Sub) (V:Y.Sub):
  (p.prod q).send (U.prod V)=(p.send U).prod (q.send V) :=
 db1 (p.zO0 _ _ _)
def pow (I:SB.{0}) [z.G.Small I]:
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  Shuttle c (X.pow I) (x.pow I):=by
 letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 exact {
  toCable:=p.toCable.pow I
  num:=by erw [Obj.pi_num (PW X),Obj.pi_num (PW x),p.toCable.zOZ (PW X.num),p.num]
  den:=by erw [Obj.pi_den,Obj.pi_den,p.toCable.zOZ (PW X.den),p.den] }
@[simp] theorem send_pow (U:X.Sub):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  (p.pow I).send (U.pow I)=(p.send U).pow I:=by
 have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 apply db1
 erw [zone,Obj.Sub.zone_pi (PW X) (PW U),Obj.Sub.zone_pi (PW x) (PW (p.send U))]
 exact p.zOZ (PW U.zone)
section
open RankCircuits.NSA.Tiny RankCircuits.NSA.ShelfModel RankCircuits.NSA.Transfer RankCircuits.NSA.Transfer.Prog Gems
private lemma qO {Γ:Type*} {C:Context Γ} {I:SB.{0}}
  (d:RankCircuits.NSA.Pin21.Image C I)
  (f:∀ t,d.ty t):Fits Γ d.ty f C.e I:=by
 obtain ⟨j,s,g⟩:=C.ok
 exact fits _ _ _ _ _ _ (C.sound g) (d.val.get g)
private def nD(F:Hy Frame):SB.{1}:=(readType ((_:PUnit.{1})×Frame) (λρ=>Shape ρ.2.g) (push _ (λρ=>Frame) _ Prog.empty (F)))
variable{F:Hy Frame}
private def z4(a b:nD F):SB.{0}:=(readType ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.1.2.Hom ρ.2) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (a)) (b)))
private def iD(a b:nD F):nD F:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>Shape ρ.1.1.2.g) (λρ=>ρ.1.2.prod ρ.2) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (a)) (b)) _ (zc (λw0=>(zx (F) (zs (Frame)) (λw1 w2=>(zd (a) (zt (zm zk w2)) (λw3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (λw6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))
private def zQe(x:nD F):z4 x x:=(Prog.read ((ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) (λρ=>ρ.2.Sig →ₗ[ρ.1.2.g.𝕜] ρ.2.Sig) (λρ=>LinearMap.id) (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (x)) (z4 x x) (by exact qO (im (ad (ad start F) x) (z4 x x)) _))
private def zQc(A B:nD F):z4 (iD A B) A:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.1.2.Sig×ρ.2.Sig →ₗ[ρ.1.1.2.g.𝕜] ρ.1.2.Sig) (λρ=>LinearMap.fst ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (A)) (B)) (z4 (iD A B) A) (by exact qO (im (ad (ad (ad start F) A) B) (z4 (iD A B) A)) _))
private def zQl(A B:nD F):z4 (iD A B) B:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.1.2.Sig×ρ.2.Sig →ₗ[ρ.1.1.2.g.𝕜] ρ.2.Sig) (λρ=>LinearMap.snd ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (A)) (B)) (z4 (iD A B) B) (by exact qO (im (ad (ad (ad start F) A) B) (z4 (iD A B) B)) _))
private def zQa(A B D:nD F) (f:z4 A B) (g:z4 B D):z4 A D:=(Prog.read ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2) (λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.2.Sig) (λρ=>ρ.1.2 ∘ₗ ρ.2) (push _ (λρ=>ρ.1.1.1.2.Hom ρ.1.1.2) _ (push _ (λρ=>ρ.1.2.Hom ρ.2) _ (push _ (λρ=>Shape ρ.1.1.2.g) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (A)) (B)) (D)) (g)) (f)) (z4 A D) (by exact qO (im (ad (ad (ad (ad (ad (ad start F) A) B) D) g) f) (z4 A D)) _))
private def zQi(A B D:nD F) (f:z4 D A) (g:z4 D B):z4 D (iD A B):=(Prog.read ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2) (λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.1.2.Sig×ρ.1.1.2.Sig) (λρ=>LinearMap.prod ρ.1.2 ρ.2) (push _ (λρ=>ρ.1.1.1.2.Hom ρ.1.2) _ (push _ (λρ=>ρ.1.1.2.Hom ρ.1.2) _ (push _ (λρ=>Shape ρ.1.1.2.g) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (D)) (A)) (B)) (f)) (g)) (z4 D (iD A B)) (by exact qO (im (ad (ad (ad (ad (ad (ad start F) D) A) B) f) g) (z4 D (iD A B))) _))
private def zP8(a b:nD F) (x y:z4 a b):z4 a b:=(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2) (λρ=>ρ.1.1.1.2.Hom ρ.1.1.2) (λρ=>ρ.1.2+ρ.2) (push _ (λρ=>ρ.1.1.2.Hom ρ.1.2) _ (push _ (λρ=>ρ.1.2.Hom ρ.2) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (F)) (a)) (b)) (x)) (y)) _ (zc (λw0=>(zx (F) (zs (Frame)) (λw1 w2=>(zd (a) (zt (zm zk w2)) (λw3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (λw6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (λw9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (λw12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))
private lemma zQd(a:z.sig.Wire):Knobs.id a=zQe (F:=z.f) a.val:=rfl
private lemma zQb(a b:z.sig.Wire):Knobs.fst a b=zQc (F:=z.f) a.val b.val:=rfl
private lemma zQk(a b:z.sig.Wire):Knobs.snd a b=zQl (F:=z.f) a.val b.val:=rfl
private lemma zP9 {a b d:z.sig.Wire} (f:z.sig.Arr a b) (g:z.sig.Arr b d):
 g.comp f=zQa (F:=z.f) a.val b.val d.val f g:=rfl
private lemma zQh {a b d:z.sig.Wire} (f:z.sig.Arr a b) (g:z.sig.Arr a d):
 f.pair g=zQi (F:=z.f) b.val d.val a.val f g:=rfl
private lemma zP7 {a b:z.sig.Wire} (f g:z.sig.Arr a b):
 f+g=zP8 (F:=z.f) a.val b.val f g:=rfl
end
def z3 (r:Zoom z) {a b:z.sig.Wire} (f:z.sig.Arr a b):
 r.high.sig.Arr (r.up a) (r.up b):=r.upMap f
private lemma sJ (r:Zoom z) {a b:z.sig.Wire}
 {f:z.sig.Arr a b} {g:r.high.sig.Arr (r.up a) (r.up b)}
 {t:z4 (F:=z.f) a.val b.val}
 (lo:f=t) (hi:g=t):z3 r f=g:=lo.trans hi.symm
private lemma qYf (r:Zoom z) (a:z.sig.Wire):
  z3 r (Knobs.id a) = @Knobs.id r.high.sig.toKnobs (r.up a) :=
 sJ r (zQd (z:=z) a) (zQd (z:=r.high) (r.up a))
private lemma qWm (r:Zoom z) (a b:z.sig.Wire):
  z3 r (Knobs.fst a b) = @Knobs.fst r.high.sig.toKnobs (r.up a) (r.up b) :=
 sJ r (zQb (z:=z) a b) (zQb (z:=r.high) (r.up a) (r.up b))
private lemma zjq (r:Zoom z) (a b:z.sig.Wire):
  z3 r (Knobs.snd a b) = @Knobs.snd r.high.sig.toKnobs (r.up a) (r.up b) :=
 sJ r (zQk (z:=z) a b) (zQk (z:=r.high) (r.up a) (r.up b))
private lemma qVr (r:Zoom z) {a b d:z.sig.Wire} (f:z.sig.Arr a b) (g:z.sig.Arr b d):
  z3 r (g.comp f)=(z3 r g).comp (z3 r f) :=
 sJ r (zP9 (z:=z) f g) (zP9 (z:=r.high) (z3 r f) (z3 r g))
private lemma zar (r:Zoom z) {a b d:z.sig.Wire} (f:z.sig.Arr a b) (g:z.sig.Arr a d):
  z3 r (f.pair g)=(z3 r f).pair (z3 r g) :=
 sJ r (zQh (z:=z) f g) (zQh (z:=r.high) (z3 r f) (z3 r g))
private lemma qUO (r:Zoom z) {a b:z.sig.Wire} (f g:z.sig.Arr a b):
  z3 r (f+g)=(z3 r f)+(z3 r g) :=
 sJ r (zP7 (z:=z) f g) (zP7 (z:=r.high) (z3 r f) (z3 r g))
def Knot (f:(WD X Y)) (g:(WD x y)):Prop :=
 ∃ a:Spell f, ∃ b:Spell g, ∀ u:M.C.Pin ⊤ X.wire,
  M.C.act q.out (M.C.act a.val u) =
   M.C.act (z3 r b.val) (M.C.act p.out u)
namespace Knot
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{A B D P Q S:κ.Wire}
private lemma qby (f:κ.Arr A P) (u:C.Pin ⊤ A):
 C.act f (C.act (Knobs.id _) u)=C.act (Knobs.id _) (C.act f u):=by simp
private lemma qbv (f:κ.Arr A P) (g:κ.Arr B Q) (u:C.Pin ⊤ (Knobs.prod A B)):
 C.act f u.fst=(C.act (f.prod g) u).fst:=by simp[act_prod]
private lemma qdd (f:κ.Arr A P) (g:κ.Arr B Q) (u:C.Pin ⊤ (Knobs.prod A B)):
 C.act g u.snd=(C.act (f.prod g) u).snd:=by simp[act_prod]
private lemma qbe (p:κ.Arr A P) (q:κ.Arr B Q) (k:κ.Arr D S)
  (a:κ.Arr A B) (a':κ.Arr B D) (b:κ.Arr P Q) (b':κ.Arr Q S)
  (h:∀ u:C.Pin ⊤ A,C.act q (C.act a u)=C.act b (C.act p u))
  (h':∀ u:C.Pin ⊤ B,C.act k (C.act a' u)=C.act b' (C.act q u))
  (u:C.Pin ⊤ A):
  C.act k (C.act (a'.comp a) u)=C.act (b'.comp b) (C.act p u):=by
 rw[act_comp,act_comp,h',h]
private lemma qc7 (p:κ.Arr A P) (q:κ.Arr B Q) (k:κ.Arr D S)
 (a:κ.Arr A B) (a':κ.Arr A D) (b:κ.Arr P Q) (b':κ.Arr P S)
 (h:∀ u:C.Pin ⊤ A,C.act q (C.act a u)=C.act b (C.act p u))
 (h':∀ u:C.Pin ⊤ A,C.act k (C.act a' u)=C.act b' (C.act p u))
 (u:C.Pin ⊤ A):
 C.act (q.prod k) (C.act (a.pair a') u)=C.act (b.pair b') (C.act p u):=by simp[act_prod,h,h']
private lemma qaz (p:κ.Arr A P) (q:κ.Arr B Q)
  (a a':κ.Arr A B) (b b':κ.Arr P Q)
  (h:∀ u:C.Pin ⊤ A,C.act q (C.act a u)=C.act b (C.act p u))
  (h':∀ u:C.Pin ⊤ A,C.act q (C.act a' u)=C.act b' (C.act p u))
  (u:C.Pin ⊤ A):
  C.act q (C.act (a+a') u)=C.act (b+b') (C.act p u):=by
 rw[C.act_add_map,C.act_add_map,act_add,h,h']
end
lemma id:p.Knot p (Hom.id X) (Hom.id x):=by
 refine ⟨Spell.id X,Spell.id x,?_⟩
 have e:=qYf r x.wire
 intro u
 exact Eq.trans ((qby (C:=M.C) p.out) u) (HY (λa=>M.C.act a (M.C.act p.out u)) e.symm)
lemma fst:(p.prod q).Knot p (Hom.fst X Y) (Hom.fst x y):=by
 refine ⟨Spell.fst .., Spell.fst ..,?_⟩
 have e:=qWm r x.wire y.wire
 intro u
 exact Eq.trans ((qbv (C:=M.C) p.out q.out) u) (HY (λa=>M.C.act a (M.C.act (p.prod q).out u)) e.symm)
lemma snd:(p.prod q).Knot q (Hom.snd X Y) (Hom.snd x y):=by
 refine ⟨Spell.snd .., Spell.snd ..,?_⟩
 have e:=zjq r x.wire y.wire
 intro u
 exact Eq.trans ((qdd (C:=M.C) p.out q.out) u) (HY (λa=>M.C.act a (M.C.act (p.prod q).out u)) e.symm)
variable{p q k}{f:(WD X Y)}{g:(WD x y)}
lemma comp {f':(WD Y Z)} {g':(WD y v)} (h':q.Knot k f' g') (h:p.Knot q f g):
  p.Knot k (f'.comp f) (g'.comp g):=by
 refine h.elim λa h=>h.elim λb h=>h'.elim λa' h'=>h'.elim λb' h' => ?_
 refine ⟨a'.comp a,b'.comp b,?_⟩
 have e:=qVr r b.val b'.val
 intro u
 exact Eq.trans ((qbe (C:=M.C) p.out q.out k.out a.val a'.val (z3 r b.val) (z3 r b'.val) h h') u) (HY (λa=>M.C.act a (M.C.act p.out u)) e.symm)
lemma pair {f':(WD X Z)} {g':(WD x v)} (h:p.Knot q f g) (h':p.Knot k f' g'):
  p.Knot (q.prod k) (f.pair f') (g.pair g'):=by
 refine h.elim λa h=>h.elim λb h=>h'.elim λa' h'=>h'.elim λb' h' => ?_
 refine ⟨a.pair a',b.pair b',?_⟩
 have e:=zar r b.val b'.val
 intro u
 exact Eq.trans ((qc7 (C:=M.C) p.out q.out k.out a.val a'.val (z3 r b.val) (z3 r b'.val) h h') u) (HY (λa=>M.C.act a (M.C.act p.out u)) e.symm)
lemma add {f':(WD X Y)} {g':(WD x y)} (h:p.Knot q f g) (h':p.Knot q f' g'):
  p.Knot q (f+f') (g+g'):=by
 refine h.elim λa h=>h.elim λb h=>h'.elim λa' h'=>h'.elim λb' h' => ?_
 refine ⟨a.add a',b.add b',?_⟩
 have e:=qUO r b.val b'.val
 intro u
 exact Eq.trans ((qaz (C:=M.C) p.out q.out a.val a'.val (z3 r b.val) (z3 r b'.val) h h') u) (HY (λa=>M.C.act a (M.C.act p.out u)) e.symm)
lemma image (h:p.Knot q f g) (U:X.Sub):
  q.send (f.image U)=g.image (p.send U):=by
 obtain ⟨a,b,h⟩:=h
 apply db1
 rw [←a.hom, <-b.hom,zone,ddd,ddd,zone,Cable.zO1,q.den]
 congr 1
 unfold Cable.zip
 rw [←c.drop_image,←dbv,←dbv]
 congr 1
 apply HX.Zone.ext;intro y;simp[db6,h,z3]
end Knot
lemma qyI (i:I):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  ∀ u:M.C.Pin ⊤ (X.pow I).wire,M.C.act p.out (u.eval i) =
  M.C.act (r.upMap (Knobs.eval (λ _=>x.wire) i)) (M.C.act (p.pow I).out u):=by
 have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 intro u
 change _=M.C.act (r.upMap (z.eval (λ _=>x.wire) i)) (M.C.act
  (Knobs.Arr.comp (r.fold (λ _=>x.wire)) (Knobs.block (λ _=>p.out))) u)
 symm
 erw [M.C.act_comp]
 refine (M.C.act_comp (r.upMap (z.eval (λ _=>x.wire) i)) (r.fold (λ _=>x.wire))
  (M.C.act (Knobs.block (λ _=>p.out)) u)).symm.trans ?_
 refine (HY (λa=>M.C.act a (M.C.act (Knobs.block (λ _=>p.out)) u))
  (r.eval_fold i (PW x.wire))).trans ?_
 exact Pin.eval_act_block (C:=M.C) (W:=λ _=>X.wire) (Z:=λ _=>r.up x.wire) (f:=λ _=>p.out) (i:=i) (x:=u) (PW X.wire) (PW (r.up x.wire)) (PW p.out)
lemma Knot.eval (i:I):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  (p.pow I).Knot p (Hom.eval (λ _=>X) i) (Hom.eval (λ _=>x) i) :=
 by
  have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  exact⟨Spell.eval .., Spell.eval .., p.qyI i⟩
end Shuttle
end
section
open RankCircuits NSA Growth HX
variable{z:Input}{r:Zoom z}{m:Mill z}{M:Mill r.high}
namespace Shuttle
variable{c:Chute r m M}{X Y Z T:M.C.Obj}{x y v t:m.C.Obj}{I J:SB.{0}}[z.G.Small I][z.G.Small J](p:Shuttle c X x)(q:Shuttle c Y y)(k:Shuttle c Z v)(R:((HX.Obj.prod X Y)).Sub)
lemma zwb:
  p.send R.dom=((p.prod q).send R).dom:=by
 simp only [Obj.Sub.dom,Descends.push_eq_image]
 exact(Knot.fst p q).image R
lemma send_range:
  q.send R.range=((p.prod q).send R).range:=by
 simp only [Obj.Sub.range,Descends.push_eq_image]
 exact(Knot.snd p q).image R
lemma zwt (U:X.Sub):
  q.send (R.relImage U)=((p.prod q).send R).relImage (p.send U):=by
 simp[Obj.Sub.relImage,send_range p q]
lemma zwu (V:Y.Sub):
  p.send (R.relPreimage V)=((p.prod q).send R).relPreimage (q.send V):=by
 simp[Obj.Sub.relPreimage,zwb p q]
private lemma zMh {G:TD} {κ:Sig G} {C:HX G κ} {X Y:C.Obj} (R:((HX.Obj.prod X Y)).Sub):
 R.vert=R.relImage ⊥ :=by apply HX.Obj.Sub.ext;intro a;simp[Obj.Sub.mem_relImage]
lemma zwx:q.send R.vert=((p.prod q).send R).vert:=by
 rw[zMh,zMh,zwt p q,send_bot]
lemma qFT (h:R.IsGraph ⊤):((p.prod q).send R).IsGraph ⊤ := by
 simp only [Obj.Sub.isGraph_iff,leAt_top] at h ⊢
 rw [←zwb p q, <-zwx p q, <-p.send_top, <-q.send_bot]
 exact⟨p.send_mono h.1,q.send_mono h.2⟩
def run(f:(WD X Y)):(WD x y):=⟨_,p.qFT q _ f.isGraph⟩
lemma zwh (f:(WD X Y)):
 (p.prod q).send f.graph=(p.run q f).graph:=rfl
lemma send_image (f:(WD X Y)) (U:X.Sub):
 q.send (f.image U)=(p.run q f).image (p.send U):=p.zwt q _ _
lemma send_preimage (f:(WD X Y)) (V:Y.Sub):
 p.send (f.preimage V)=(p.run q f).preimage (q.send V):=p.zwu q _ _
private lemma qFR {G:TD} {κ:Sig G} {C:HX G κ} {X Y:C.Obj} (f:(WD X Y)):
  f.graph=((Hom.id _).pair f).image ⊤ := by
 apply Obj.Sub.ext;intro a;rw[Hom.mem_graph,W6];simp[Obj.El.ext_iff]
lemma Knot.run {p:Shuttle c X x} {q:Shuttle c Y y} {f g} (h:p.Knot q f g):
  p.run q f=g:=by
 apply Hom.graph_injective
 rw[←zwh,qFR,qFR,((id p).pair h).image,send_top]
private lemma Xs {G:TD} {κ:Sig G} {C:HX G κ} {X Y Z:C.Obj}
   (R:((HX.Obj.prod X Y)).Sub) (S:((HX.Obj.prod Y Z)).Sub):
   S.after R =
   ((Hom.fst X _).pair ((Hom.snd Y Z).comp (Hom.snd ..))).image
    (((Hom.fst X _).pair ((Hom.fst Y Z).comp (Hom.snd ..))).preimage R ⊓
     (Hom.snd ..).preimage S):=by
 apply HX.Obj.Sub.ext;intro a
 simp [Obj.Sub.mem_after,W6,Obj.El.ext_iff]
 constructor
 · rintro ⟨y,hy⟩
   refine ⟨a.fst.pair (y.pair a.snd),?_⟩
   simpa using hy
 · rintro ⟨x,hx,h,h'⟩
   refine ⟨x.snd.fst,?_⟩
   rw [←h,←h',Obj.El.eta]
   exact hx
lemma Knot.preimage {p:Shuttle c X x} {q:Shuttle c Y y} {f g} (h:p.Knot q f g) (V:Y.Sub):
 p.send (f.preimage V)=g.preimage (q.send V):=by rw[send_preimage p q,h.run]
lemma zv6 (S:((HX.Obj.prod Y Z)).Sub):
  (p.prod k).send (S.after R)=((q.prod k).send S).after ((p.prod q).send R):=by
 have h:=Knot.snd p (q.prod k)
 have g:=Knot.fst p (q.prod k)
 rw [Xs,Xs,(g.pair ((Knot.snd q k).comp h)).image,send_inf,
  (g.pair ((Knot.fst q k).comp h)).preimage,h.preimage]
lemma run_comp (g:(WD Y Z)) (f:(WD X Y)):
  p.run k (g.comp f)=(q.run k g).comp (p.run q f) :=
 Hom.graph_injective (p.zv6 q k _ _)
@[simp] theorem run_id:p.run p (Hom.id _)=Hom.id _:=(Knot.id _).run
@[simp] theorem run_fst:(p.prod q).run p (Hom.fst _ _)=Hom.fst _ _ :=
 (Knot.fst ..).run
@[simp] theorem run_snd:(p.prod q).run q (Hom.snd _ _)=Hom.snd _ _ :=
 (Knot.snd ..).run
@[simp] theorem run_eval (i:I):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  (p.pow I).run p (Hom.eval (λ _=>X) i)=Hom.eval (λ _=>x) i :=
 (Knot.eval ..).run
@[simp] theorem run_pair (f:(WD X Y)) (g:(WD X Z)):
  p.run (q.prod k) (f.pair g)=(p.run q f).pair (p.run k g):=by
 have h0:=p.run_comp (q.prod k) q (Hom.fst ..) (f.pair g)
 rw [show (Hom.fst ..).comp (f.pair g)=f from Hom.ext λ _=>by simp,run_fst] at h0
 have h1:=p.run_comp (q.prod k) k (Hom.snd ..) (f.pair g)
 rw [show (Hom.snd ..).comp (f.pair g)=g from Hom.ext λ _=>by simp,run_snd] at h1
 rw [h0,h1]
 exact Hom.ext λ _=>by simp
@[simp] theorem run_add (f g:(WD X Y)):
  p.run q (f+g)=p.run q f+p.run q g:=by
 rw [show f+g=(Hom.fst Y Y+Hom.snd _ _).comp (f.pair g)
  from Hom.ext λ _=>by simp,
  p.run_comp (q.prod q),
  run_pair,((Knot.fst q q).add (Knot.snd q q)).run]
 exact Hom.ext λ _=>by simp
@[simp] theorem run_zero:p.run q 0=0:=by
 simpa using(p.run_add q 0 0).symm
@[simp] theorem send_sup (U V:X.Sub):
  p.send (U⊔V)=p.send U⊔p.send V :=
 db1 (p.toCable.zO1 U.zone V.zone)
end Shuttle
end
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth HX
variable{z:Input}{r:Zoom z}{m:Mill z}{M:Mill r.high}
structure Relay (c:Chute r m M) (N:SB.{0}) [z.G.Small N] (X:M.C.Obj) (x:m.C.Obj) where
 D:M.C.Obj
 lucid:X.Lucid
 clean:D.Lucid
 e:Fold (X.pow N) D
 h:Shuttle c D x
namespace Relay
variable{c:Chute r m M}{X Y Z T:M.C.Obj}{x y v t:m.C.Obj}{I J:SB.{0}}[z.G.Small I][z.G.Small J]{N:SB.{0}}[z.G.Small N](p:Relay c N X x)(q:Relay c N Y y)(k:Relay c N Z v)
def send(U:(X.pow N).Sub):=p.h.send (p.e.iso.image U)
lemma legal_send:LD p.send:=by
 refine T4 λT U h => ?_
 exact (p.h.legal_send T).app ((((Hom.legal_image T).app (C4 (X.pow N) T)).app
  (C4 p.D T)).app (C4 p.e.iso T) |>.app h)
lemma ht_send (U:(X.pow N).Sub):
  letI:r.high.G.Light r.high.marks:=r.high.marks_light
  (AlmostEq z.G.v ((M.ht U.zone).val) ((m.ht (p.send U).zone).val)):=by
 have:r.high.G.Light r.high.marks:=r.high.marks_light
 have:=p.lucid
 have:=Obj.Lucid.pow X N
 have:=p.clean
 rw [←p.e.weight M.ht_isWeight U]
 exact p.h.ht_send _
lemma dim_send (U:(X.pow N).Sub):
  (AlmostEq z.G.v U.dim.val ((p.send U).dim.val)):=by
 rw [←p.e.iso.dim_image U]
 exact p.h.dim_send _
@[simp] theorem send_bot:p.send ⊥ = ⊥ :=by simp[send]
@[simp] theorem send_top:p.send ⊤ = ⊤ := by
 change p.h.send (p.e.iso.orderIso ⊤) = ⊤
 rw[map_top,Shuttle.send_top]
@[simp] theorem send_inf (U V:(X.pow N).Sub):
  p.send (U⊓V)=p.send U⊓p.send V:=by
 simp[send,p.e.iso.image_inf]
@[simp] theorem send_sup (U V:(X.pow N).Sub):
  p.send (U⊔V)=p.send U⊔p.send V:=by
 simp[send,Hom.image_sup]
lemma send_mono:Monotone p.send :=
 λ _ _ g=>p.h.send_mono (Hom.image_mono _ g)
def patch (f:(WD X Y)) :=
 q.e.iso.hom.comp ((f.pow N).comp p.e.iso.symm.hom)
def run(f:(WD X Y)):=p.h.run q.h (p.patch q f)
lemma send_image (f:(WD X Y)) (U:(X.pow N).Sub):
  q.send ((f.pow N).image U)=(p.run q f).image (p.send U):=by
 unfold send run patch
 rw[←p.h.send_image,J5,J5,p.e.iso.symm_image_image]
lemma send_preimage (f:(WD X Y)) (V:(Y.pow N).Sub):
  p.send ((f.pow N).preimage V)=(p.run q f).preimage (q.send V):=by
 unfold send run patch
 rw [←p.h.send_preimage,L9,L9,q.e.iso.preimage_image]
 simp[Obj.Iso.preimage_eq]
@[simp] theorem run_id:p.run p (Hom.id X)=Hom.id x:=by
 rw [run,show p.patch p (Hom.id X)=Hom.id p.D from Hom.ext λ _=>by simp [patch]]
 exact p.h.run_id
lemma run_comp (g:(WD Y Z)) (f:(WD X Y)):
  p.run k (g.comp f)=(q.run k g).comp (p.run q f):=by
 unfold run patch
 rw [←Shuttle.run_comp]
 congr 1
 exact Hom.ext λ _=>by simp[← Hom.pow_comp]
@[simp] theorem run_add (f g:(WD X Y)):
  p.run q (f+g)=p.run q f+p.run q g:=by
 unfold run patch;rw [←Shuttle.run_add]
 congr 1
 exact Hom.ext λ _=>by simp[Hom.pow_add]
@[simp] theorem run_zero:p.run q 0=0:=by
 simpa using(p.run_add q 0 0).symm
@[simp] theorem run_neg (f:(WD X Y)):p.run q (-f) = -p.run q f:=by
 apply neg_eq_of_add_eq_zero_left _ |>.symm
 simp only [←run_add]
 simp
@[simp] theorem run_sub (f g:(WD X Y)):
 p.run q (f-g)=p.run q f - p.run q g:=by simp[dcT]
def lift [X.Lucid] (a:Shuttle c (X.pow N) x):Relay c N X x where
 D:=X.pow N
 lucid:=inferInstance
 clean:=Obj.Lucid.pow X N
 e:=Fold.refl _
 h:=a
lemma qRK [X.Lucid] [Y.Lucid] (a:Shuttle c (X.pow N) x) (b:Shuttle c (Y.pow N) y)
  (f:(WD X Y)):
  (lift a).run (lift b) f=a.run b (f.pow N):=by
 simp [run,lift,patch,Fold.refl]
 congr 1;exact Hom.ext λ _=>by simp
abbrev prod:Relay c N ((HX.Obj.prod X Y)) ((HX.Obj.prod x y)) where
 D:=(HX.Obj.prod p.D q.D)
 lucid:=by have:=p.lucid;have:=q.lucid;infer_instance
 clean:=by have:=p.clean;have:=q.clean;infer_instance
 e:=(Fold.prodPow X Y N).trans (p.e.prod q.e)
 h:=p.h.prod q.h
abbrev pow (I:SB.{0}) [z.G.Small I]:
  Relay c N (X.pow I) (x.pow I) where
 D:=p.D.pow I
 lucid:=by have:=p.lucid;exact Obj.Lucid.pow X I
 clean:=by have:=p.clean;exact Obj.Lucid.pow p.D I
 e:=(Fold.powSwap X I N).trans (p.e.pow I)
 h:=p.h.pow I
lemma patch_eq (f:(WD X Y)) (g:(WD p.D q.D))
  (h:∀ a:(X.pow N).El ⊤, q.e.iso (f.pow N a)=g (p.e.iso a)):p.patch q f=g :=
 Hom.ext λa=>by simp[patch,h]
@[simp] theorem run_fst:
  (p.prod q).run p (Hom.fst X Y)=Hom.fst x y:=by
 rw [run,patch_eq (p.prod q) p _ (Hom.fst p.D q.D)]
 · exact p.h.run_fst q.h
 intro a;simp[prod,Fold.prodPow,Obj.prodPow]
@[simp] theorem run_snd:
  (p.prod q).run q (Hom.snd X Y)=Hom.snd x y:=by
 rw [run,patch_eq (p.prod q) q _ (Hom.snd p.D q.D)]
 · exact p.h.run_snd q.h
 intro a;simp[prod,Fold.prodPow,Obj.prodPow]
@[simp] theorem run_eval (i:I):
  (p.pow I).run p (Hom.eval (λ _=>X) i)=Hom.eval (λ _=>x) i:=by
 rw [run,patch_eq (p.pow I) p _ (Hom.eval (λ _=>p.D) i)]
 · exact p.h.run_eval i
 intro a;simp [pow,Fold.powSwap]
 have:r.high.G.Small N:=inferInstance
 exact Obj.El.pi_ext λ _=>by simp
@[simp] theorem run_pair (f:(WD X Y)) (g:(WD X Z)):
  p.run (q.prod k) (f.pair g)=(p.run q f).pair (p.run k g):=by
 have h0:=p.run_comp (q.prod k) q (Hom.fst ..) (f.pair g)
 rw [show (Hom.fst ..).comp (f.pair g)=f from Hom.ext λ _=>by simp,run_fst] at h0
 have h1:=p.run_comp (q.prod k) k (Hom.snd ..) (f.pair g)
 rw [show (Hom.snd ..).comp (f.pair g)=g from Hom.ext λ _=>by simp,run_snd] at h1
 rw [h0,h1]
 exact Hom.ext λ _=>by simp
lemma send_pow (U:(X.pow N).Sub):
  (p.pow I).send ((X.powSwap I N).preimage (U.pow I))=(p.send U).pow I:=by
 simp only [send,pow,Fold.trans_iso,Fold.powSwap,Obj.Iso.image_trans,Obj.Iso.image_preimage]
 change (p.h.pow I).send ((p.e.iso.hom.pow I).image (U.pow I))=_
 rw[Hom.pow_image,Shuttle.send_pow]
lemma zwo (f:(WD X (Y.pow I))) (V:(Y.pow N).Sub):
  p.send ((((Y.powSwap I N).hom.comp (f.pow N))).preimage (V.pow I)) =
   (p.run (q.pow I) f).preimage ((q.send V).pow I):=by
 rw[L9,p.send_preimage (q.pow I),send_pow]
@[simp] theorem zsN (i:I):
  p.run (p.pow I) (Hom.single (λ _=>X) i)=Hom.single (λ _=>x) i:=by
 apply Hom.ext;intro u
 apply Obj.El.pi_ext;intro j
 suffices (Hom.eval (λ _=>x) j).comp (p.run (p.pow I) (Hom.single (λ _=>X) i)) =
   (Hom.eval (λ _=>x) j).comp (Hom.single _ i) by
  rw [←Hom.eval_apply,←Hom.comp_apply,this];simp
 classical
 nth_rw 1 [←run_eval p j]
 rw [←run_comp]
 have hh:(Hom.eval (λ _=>X) j).comp (Hom.single _ i)=if j=i then Hom.id X else 0:=by
  split
  · subst j;exact Hom.ext λ _=>by simp [Hom.eval_single_self (PW X)]
  · next h=>exact Hom.ext λ _=>by simp;rw [Hom.eval_single_of_ne h (PW X)]
 rw [hh];split
 · subst j;exact Hom.ext λ _=>by simp [Hom.eval_single_self (PW x)]
 ·next h=>exact Hom.ext λ _=>by simp;rw[Hom.eval_single_of_ne h (PW x)]
def Runs(f:(WD X Y)) (g:(WD x y)):Prop:=p.run q f=g
namespace Runs
lemma id:p.Runs p (Hom.id X) (Hom.id x):=p.run_id
lemma eval (i:I):(p.pow I).Runs p (Hom.eval (λ _=>X) i) (Hom.eval (λ _=>x) i) :=
 p.run_eval i
variable{p q k}{f:(WD X Y)}{g:(WD x y)}
lemma comp {f':(WD Y Z)} {g':(WD y v)} (h':q.Runs k f' g') (h:p.Runs q f g):
  p.Runs k (f'.comp f) (g'.comp g):=by
 unfold Runs at *; rw[p.run_comp q,h',h]
lemma neg (h:p.Runs q f g):p.Runs q (-f) (-g):=by
 unfold Runs at *; rw[run_neg,h]
lemma prod {l:Relay c N T t} {f':(WD Z T)} {g':(WD v t)}
  (h:p.Runs q f g) (h':k.Runs l f' g'):
  (p.prod k).Runs (q.prod l) (f.prod f') (g.prod g'):=by
 unfold Runs at *; unfold Hom.prod
 rw[run_pair,(p.prod k).run_comp p,(p.prod k).run_comp k,run_fst,run_snd,h,h']
end Runs
end Relay
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Testable-> ZF
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Obj-> oI,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
open scoped EllipticRank.FQ
variable{z:FQ.Input}
namespace Blend
open Transfer.Prog ShelfModel Transfer Tiny Filter
variable{I:oI.{0}}{W:I->z.Reg}[z.G.Small I]
private structure Origin (x:∀i,z.Ore (W i)) where
 j:Stage
 J:Sample->Type
 F:Sample->Frame
 A:∀i,J i->Shape (F i).g
 X:∀i k,Bundle (F i).C (A i k)
 fin:∀i,Finite (J i)
 hi:Rep j I J
 hf:Rep j z.f F
 hw:Rep j (z.skeleton W) A
 hb:Rep j (z.many W).val (λi=>letI:=fin i;Shape.pi (A i))
 qx:letI:=E2 z.G I; ∀hx:lL x,Rep j (packSec x hx) X
 hx:∀(k:I) (r:Reidx j) (u:∀i,J (r i)),Rep r.stage k u →
  Rep r.stage (x k) (λi=>X (r i) (u i))
private lemma origin(x:∀i,z.Ore (W i))(hw:lL W)(hx:lL x):
  Nonempty (Origin x):=by
 letI:ZF I:=E2 z.G I
 obtain⟨j,J,hi⟩:=exists_rep_hy I
 obtain⟨p,F,hf⟩:=(rep_std j Frame).exists_rep z.f
 have hi:=hi.reidx p
 have hA:Rep p.stage z.shapes (λi=>Shape (F i).g):=zt (zm zk hf)
 obtain⟨r,A,ha⟩:=(TQ hi hA).exists_rep (z.skeleton W)
 have hi:=hi.reidx r
 have hf:=hf.reidx r
 have hA:=hA.reidx r
 obtain⟨s,B,hb⟩:=hA.exists_rep (z.many W).val
 have hi:=hi.reidx s
 have hf:=hf.reidx s
 have ha:=ha.reidx s
 have q:=z.packs W hw
 have t:∀ᶠ i in base s.stage, ∃(_h:Finite (J (p (r (s i))))),B i=Shape.pi (A (s i)):=
  (tr_readProp ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Frame)×Shape ρ.2.g)×(ρ.1.1.2->Shape ρ.1.2.g)) (λρ=>∃(x:Finite ρ.1.1.1.2),ρ.1.2=Shape.pi ρ.2) _ _ (zm (zm (zm (zm zk hi) hf) hb) ha)).mp q
 obtain⟨l,_,h⟩:=reindex_of_eventually t
 have hi:=hi.reidx l
 have hf:=hf.reidx l
 have ha:=ha.reidx l
 have hb:=hb.reidx l
 let σ:=λi=>s (l i)
 let fin:=λi=>(h i).choose
 have hb':Rep l.stage (z.many W).val (λi=>letI:=fin i;Shape.pi (A (σ i))):=by
  have e:(λi=>B (l i))=(λi=>letI:=fin i;Shape.pi (A (σ i))):=
   funext λi=>(h i).choose_spec
  exact e ▸ hb
 have ht:Rep l.stage (opack (λi=>z.Ore (W i)))
   (λi k=>Bundle (F (r (σ i))).C (A (σ i) k)):=by
  refine opack_rep _ _ _ _ _ _ hi (rep_std _ (Type 1)) ?_
  intro k v u hu
  have e:=P8 (hi.reidx v) (((hA.reidx s).reidx l).reidx v) (ha.reidx v) hu
  rw[z.skeleton_apply W hw] at e
  exact zt (zm (zm zk (hf.reidx v)) e)
 obtain⟨w,X,hX⟩:=(rep_darr hi ht).exists_rep (packSec x hx)
 refine⟨⟨w.stage,_,_,_,X,λi=>fin (w i),hi.reidx w,hf.reidx w,ha.reidx w,hb'.reidx w,λ _=>hX,?_⟩⟩
 intro k t u hu
 have a:=(hi.reidx w).reidx t
 have b:=(ht.reidx w).reidx t
 have hv:=rep_deval a b (hX.reidx t) hu
 have ek:=P8 a (rep_std _ (Type 1)) b hu
 have ea:=opack_apply hx.family k
 have ek':=ek
 rw[ea] at ek'
 have l:=rep_itransport ek ek' ea (λ _=>rfl) hv
 change Rep _ (evalSec (packSec x hx) hx.family k) _ at l
 rw[eval_pack_sec] at l
 simpa using l
variable(x:∀i,z.Ore (W i))
private def family(h:Origin x)(i:Sample):=
 letI:=h.fin i
 letI:=Fintype.ofFinite (h.J i)
 Bundle.pi (h.X i)
abbrev Tray:=
 (ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Type)×(ρ.2->Shape ρ.1.2.g)) ×
  ((i:ρ.1.2)->Bundle ρ.1.1.2.C (ρ.2 i))
private abbrev Lot:={t:Tray // Finite t.1.1.2}
def output(t:Lot):=letI:=t.2;Bundle t.1.1.1.1.2.C (Shape.pi t.1.1.2)
def form(t:Lot):output t:=
 letI:=t.2
 letI:=Fintype.ofFinite t.1.1.1.2
 Bundle.pi t.1.2
def trays(hx:lL x):Env Lot:=
 letI:=E2 z.G I
 assumeProof Tray (λt=>Finite t.1.1.2) (IsHFinite I)
  (push _ (λρ=>(i:ρ.1.2)->Bundle ρ.1.1.2.C (ρ.2 i)) _
   (push _ (λρ=>ρ.2->Shape ρ.1.2.g) _ (push _ (λρ=>Type) _
    (push _ (λρ=>Frame) _ Prog.empty z.f) I) (z.skeleton W)) (packSec x hx))
  (z.G.small_hFinite I).out
lemma qiZ(h:Origin x)(hx:lL x):
  Models h.j (trays x hx) (λi=>⟨⟨⟨⟨⟨(),h.F i⟩,h.J i⟩,h.A i⟩,h.X i⟩,h.fin i⟩):=
 models_assumeProof _ _ _ _ _ _ _ (zm (zm (zm (zm zk h.hf) h.hi) h.hw) (h.qx hx))
def f9 (hw:lL W:=by assumption) (hx:lL x:=by assumption):
   z.Ore (z.many W):=
 read Lot output form (trays x hx) _ (by
   obtain⟨h⟩:=origin x hw hx
   exact fits _ _ _ _ _ _ (qiZ x h hx) (zt (zm (zm zk h.hf) h.hb)))
lemma qiB(hw:lL W)(hx:lL x):
  ∃h:Origin x,Rep h.j (f9 x hw hx) (family x h):=by
 obtain⟨h⟩:=origin x hw hx
 exact⟨h,rep_read _ _ _ _ _ _ _ (qiZ x h hx)⟩
lemma qim:
  lL (λ(W:I->z.Reg) (x:∀i,z.Ore (W i)) (hw:lL W) (hx:lL x)=>
   f9 x hw hx):=by
 letI:=E2 z.G I
 suffices h:∀(P:Probe) (W:P->I->z.Reg) (_:AD W)
   (x:∀i k,z.Ore (W i k)) (_:AD x) (hw:∀i,lL (W i))
   (hx:∀i,lL (x i)),AD (λi=>f9 (x i) (hw i) (hx i)) from
  T4 λ _ _ w=>A4 λ _ r _ a=>A4 λ _ s u _=>
   A4 λP t v _=>h P _ (((w.reindex r).reindex s).reindex t) _
    ((a.reindex s).reindex t) (λi=>u (t i)) v
 intro P W hW x hX hw hx
 have S:AD (λi=>z.skeleton (W i)):=plot_opack (C4 I P)
  (C4 _ P) (A4 λ _ s _ a=>plot_val ((hW.reindex s).app a))
 have G:AD (λi k=>z.Ore (W i k)):=A4 λ _ s _ a=>
  plot_readType _ _ (plot_push _ _ (C4 _ _) (plot_val ((hW.reindex s).app a)))
 have X:AD (λi=>packSec (x i) (hx i)):=
  ((((legal_packSec.{0,1}.map (C4 I P)).app G).app
   (E5 λ _=>E2 z.G I)).app hX).app (E5 hx)
 exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _
  (plot_push _ _ (C4 _ P) S) X))
lemma xV(h:Origin x)(hw:lL W){k:I.El}{r:Reidx h.j}{u:∀i,h.J (r i)}(ek:Rep r.stage k u):
  Rep r.stage (W k).val (λi=>h.A (r i) (u i)):=by
 letI:ZF I:=E2 z.G I
 have ha:Rep h.j z.shapes (λi=>Shape (h.F i).g):=zt (zm zk h.hf)
 rw[<-z.skeleton_apply W hw]
 exact P8 (h.hi.reidx r) (ha.reidx r) (h.hw.reidx r) ek
lemma proj (k:I) (hw:lL W:=by assumption) (hx:lL x:=by assumption):
   z.oreProjects (f9 x hw hx) (x k) (z.eval W k):=by
 obtain⟨h,e⟩:=qiB x hw hx
 obtain⟨r,u,hk⟩:=h.hi.exists_rep k
 have hf:=h.hf.reidx r
 have hb:=h.hb.reidx r
 have hw':=xV x h hw hk
 have hv:Rep r.stage (z.eval W k) (λi=>Input.want (letI:=h.fin (r i);(Shape.pi (h.A (r i))).Hom (h.A (r i) (u i))) (LinearMap.proj (R:=(h.F (r i)).g.𝕜) (φ:=λl=>(h.A (r i) l).Sig) (u i))):=
   zr (zm (zm (zm (zm (zm (zm zk hf) hb) hw') (h.hi.reidx r)) (h.hw.reidx r)) hk)
 have ht:Tr r.stage (z.oreProjects (f9 x hw hx) (x k) (z.eval W k))
    (λi=>Projects (family x h (r i)) (h.X (r i) (u i))
     (Input.want (letI:=h.fin (r i);(Shape.pi (h.A (r i))).Hom (h.A (r i) (u i))) (LinearMap.proj (R:=(h.F (r i)).g.𝕜) (φ:=λl=>(h.A (r i) l).Sig) (u i)))):=
   zq (zm (zm (zm (zm (zm (zm zk hf) hb) hw') (e.reidx r)) (h.hx k r u hk)) hv)
 refine ht.mpr (Eventually.of_forall λi=> ?_)
 letI:=h.fin (r i)
 letI:=Fintype.ofFinite (h.J (r i))
 simp[family]
 exact⟨⟨Sigma.mk (β:=λk=>(h.X (r i) k).l.I) (u i),sigma_mk_injective⟩,λ _=>rfl,λ _ _=>rfl⟩
def Admits(r:Pool z){a:z.Reg}(y:z.Ore a):Prop:=
 (Transfer.Prog.readProp ((ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Bundle ((ρ.1).2).C (ρ.2))×((((ρ.1).1).2).C.Key->Prop)) (λρ=>∀(i:((ρ.1).2).l.I),(ρ.2) (((ρ.1).2).l.slot i)) (Transfer.Prog.push ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Bundle ((ρ.1).2).C (ρ.2)) (λρ=>(((ρ.1).1).2).C.Key->Prop) (Book z) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g) (λρ=>Bundle ((ρ.1).2).C (ρ.2)) (Input.Ore z a) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>Shape (ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (z.2)) (a.1)) y) (r.1)))
lemma admits(r:Pool z)(he:∀i,Admits r (x i))
  (hw:lL W:=by assumption) (hx:lL x:=by assumption):
  Admits r (f9 x hw hx):=by
 obtain⟨h,e⟩:=qiB x hw hx
 have b:Rep h.j (Book z) (λi=>(h.F i).C.Key->Prop):=zt (zm zk h.hf)
 obtain⟨s,R,hs⟩:=b.exists_rep r.book
 have t:Tr s.stage (∀i,Admits r (x i))
   (λi=>∀k j,R i ((h.X (s i) k).l.slot j)):=by
  apply tr_all _ _ _ _ (h.hi.reidx s)
  intro k l u hk
  exact zq (zm (zm (zm (zm zk ((h.hf.reidx s).reidx l))
   (xV x h hw (r:=s.comp l) hk)) (h.hx k (s.comp l) u hk)) (hs.reidx l))
 have u:Tr s.stage (Admits r (f9 x hw hx))
   (λi=>∀j,R i ((family x h (s i)).l.slot j)):=
  zq (zm (zm (zm (zm zk (h.hf.reidx s)) (h.hb.reidx s)) (e.reidx s)) hs)
 refine u.mpr ((t.mp he).mono λi H=> ?_)
 rintro⟨k,j⟩
 exact H k j
lemma qiC{F:Frame}{J:Type}[Finite J]{A:J->Shape F.g}(X:∀k,Bundle F.C (A k)):
  letI:=Fintype.ofFinite J
  ((Bundle.pi X).l.size:ℝ)=(FMeasure.count Finset.univ).eval (λk=>((X k).l.size:ℝ)) ∧
  F.normOre (Bundle.pi X)=(FMeasure.count Finset.univ).eval (λk=>F.normOre (X k)):=by
 letI:=Fintype.ofFinite J
 simp[ddO,Frame.normOre,SlotList.total,SlotList.size,Bundle.pi,SlotList.pi,SlotList.ofFamily]
 exact Fintype.sum_sigma _
private lemma tally{j:Stage}{J:Sample->Type}(hi:Rep j I J)
  (fin:∀i,Finite (J i)) (f:I->nF ℝ) (F:∀i,J i->ℝ)
  (v:nF ℝ) (V:Sample->ℝ)
  (e:∀i,letI:=fin i;letI:=Fintype.ofFinite (J i)
   V i=(FMeasure.count Finset.univ).eval (F i))
  (hv:Rep j v V)
  (hf:∀(k:I) (r:Reidx j) (u:∀i,J (r i)),Rep r.stage k u →
   Rep r.stage (f k) (λi=>F (r i) (u i))):
  letI:=z.G.small_hFinite I
  v=hsum f:=
 (hv.eq_iff (rep_heval hi (HMeasure.rep_count hi
  (HFinset.rep_allS hi (z.G.small_hFinite I).out fin)) f F hf)).mpr
  (Eventually.of_forall e)
lemma Yi{j:Stage}{F:Sample->Frame}{B:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C (B i)}{b:z.Reg}{y:z.Ore b}(hf:Rep j z.f F)(hb:Rep j b.val B)(he:Rep j y X):
  Rep j (z.countOre y) (λi=>((X i).l.size:ℝ)) ∧
  Rep j (z.normOre y) (λi=>(F i).normOre (X i)):=
 ⟨zr (zm (zm (zm zk hf) hb) he),zr (zm (zm (zm zk hf) hb) he)⟩
private lemma sizes(hw:lL W)(hx:lL x):
   letI:=z.G.small_hFinite I
   z.countOre (f9 x hw hx)=hsum (λi=>z.countOre (x i)) ∧
   z.normOre (f9 x hw hx)=hsum (λi=>z.normOre (x i)):=by
 letI:=z.G.small_hFinite I
 obtain⟨h,e⟩:=qiB x hw hx
 have p:=λi=> @qiC (h.F i) (h.J i) (h.fin i) (h.A i) (h.X i)
 constructor
 · refine tally (z:=z) h.hi h.fin (λi=>z.countOre (x i)) (λi k=>((h.X i k).l.size:ℝ))
    (z.countOre (f9 x hw hx)) (λi=>((family x h i).l.size:ℝ)) (λi=>(p i).1) ?_ ?_
   · exact(Yi (z:=z) (b:=z.many W) (y:=f9 x hw hx) (X:=family x h) h.hf h.hb e).1
   intro k r u hu
   exact(Yi (z:=z) (b:=W k) (y:=x k) (F:=λi=>h.F (r i)) (B:=λi=>h.A (r i) (u i))
    (X:=λi=>h.X (r i) (u i)) (h.hf.reidx r) (xV x h hw (r:=r) hu) (h.hx k r u hu)).1
 · refine tally (z:=z) h.hi h.fin (λi=>z.normOre (x i)) (λi k=>(h.F i).normOre (h.X i k))
    (z.normOre (f9 x hw hx)) (λi=>(h.F i).normOre (family x h i)) (λi=>(p i).2) ?_ ?_
   · exact(Yi (z:=z) (b:=z.many W) (y:=f9 x hw hx) (X:=family x h) h.hf h.hb e).2
   intro k r u hu
   exact(Yi (z:=z) (b:=W k) (y:=x k) (F:=λi=>h.F (r i)) (B:=λi=>h.A (r i) (u i))
    (X:=λi=>h.X (r i) (u i)) (h.hf.reidx r) (xV x h hw (r:=r) hu) (h.hx k r u hu)).2
lemma fine(hf:∀i,z.Fine (x i))
  (hw:lL W  := by assumption) (hx:lL x:=by assumption):z.Fine (f9 x hw hx):=by
 have:=z.G.small_hFinite I
 have l:lL (λi=>z.countOre (x i)):=T4 λT _ h=>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (C4 _ T)
   (plot_val (hw.map h))) (hx.map h))
 have:=ddV (f:=λi=>z.G.res (z.countOre (x i))) l
  (λi=>A1 (hf i))
 rw[<-(sizes x hw hx).1] at this
 exact this.symm.grow (Scale.R.mod _)
lemma ingot(m:Mill z)(hf:∀i,z.Fine (x i))
   (hw:lL W  := by assumption) (hx:lL x:=by assumption):
   m.ingot (f9 x hw hx)=Zone.pi (λi=>m.useOre (x i) (hf i)):=by
 have:=z.G.small_hFinite I
 have f:=fine x hf hw hx
 have hu:lL (λi=>m.useOre (x i) (hf i)):=T4 λ _ y h=>
   ((m.legal_useOre.map (hw.map h)).app (hx.map h)).app (E5 λi=>hf (y i))
 apply dbw
 · apply dd7.mpr
   intro p hp
   apply(Zone.mem_pi hw hu).mpr
   intro i
   have p:=proj x i hw hx
   rw[Mill.useOre,<-m.proj_ingot (y:=x i) f (z.eval W i) p]
   exact dce _ hp
 · erw [Zone.dim_pi _ hw hu]
   have l:lL (λi=>z.normOre (x i)):=T4 λT _ h=>
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (C4 _ T)
     (plot_val (hw.map h))) (hx.map h))
   have e:=ddV (f:=λi=>(m.useOre (x i) (hf i)).dim) l
    (λi=>m.dim_ingot (hf i))
   rw[<-(sizes x hw hx).2] at e
   exact le_of_eq (deA.mpr (e.symm.trans (m.dim_ingot f)))
end EllipticRank.Flux.Blend
end
namespace EllipticRank.Flux
section
open scoped EllipticRank.FQ
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
namespace Pool.Paint
open Transfer.Prog Knobs Blend
variable{r:Pool z}{a b c:z.Reg}
lemma admits(d:r.Paint a):Admits r d.batch:=d.allowed
def map(d:r.Paint a)(f:z.knobs.Arr a b):r.Paint b:=
 ⟨d.src,d.batch,d.trap,f.comp d.out,d.lock,d.fine,d.allowed⟩
lemma legal_map:lL (@map z r):=by
 refine T4 λ _ _ a=>A4 λ _ t _ b=>A4 λ _ u _ h=>
  A4 λI v _ f=> ?_
 have d:=h.reindex v
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 have s:=(Paint.legal_src (r:=r)).map x |>.app d
 have g:=(Paint.legal_out (r:=r)).map x |>.app d
 have l:=((((Knobs.Coherent.legal_comp (K:=z.knobs) I).app s).app x).app y).app f
 exact⟨s,d.2.1,d.2.2.1,l.app g,d.2.2.2.2⟩
@[simp] theorem read_map (d:r.Paint a) (f:z.knobs.Arr a b) (m:Mill z):
  (d.map f).read m=(d.read m).image f:=
 dbv ..
def Ib(d:r.Paint a)(f:z.knobs.Arr a b):r.Paint a:=
 ⟨d.src,d.batch,Knobs.prod (K:=z.knobs) d.trap b,d.out,
  Arr.pair (K:=z.knobs) d.lock (f.comp d.out),d.fine,d.allowed⟩
lemma qil:lL (@Ib z r):=by
 refine T4 λ _ _ a=>A4 λ _ t _ b=>A4 λ _ u _ h=>
  A4 λI v _ f=> ?_
 have d:=h.reindex v
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 have s:=(Paint.legal_src (r:=r)).map x |>.app d
 have g:=(Paint.legal_out (r:=r)).map x |>.app d
 have l:=((((Knobs.Coherent.legal_comp (K:=z.knobs) I).app s).app x).app y).app f
 have t:=(Paint.qQG (r:=r)).map x |>.app d
 have p:=(Knobs.Coherent.legal_prod (K:=z.knobs) I).app t
 have q:=(((Knobs.Coherent.legal_pair (K:=z.knobs) I).app t).app y).app s
 exact⟨d.1,d.2.1,p.app y,g,(q.app d.2.2.2.2).app (l.app g)⟩
@[simp] theorem znp (d:r.Paint a) (f:z.knobs.Arr a b) (m:Mill z):
   (d.Ib f).read m=(d.read m).ker f:=by
 apply Zone.ext;intro x
 simp[read,Ib,db6]
 constructor
 · rintro⟨p,⟨hp,h,g⟩,rfl⟩
   exact⟨⟨p,⟨hp,h⟩,rfl⟩,g⟩
 · rintro⟨⟨p,⟨hp,h⟩,rfl⟩,g⟩
   exact⟨p,⟨hp,h,g⟩,rfl⟩
open ShelfModel Transfer Tiny Filter in
lemma qee{x:z.Ore a}{y:z.Ore b}(hx:Admits r x)(hy:Admits r y):
   Admits r (z.prodOre x y):=by
 obtain⟨j,F,hf⟩:=exists_rep_hy z.f
 have h:Rep j z.shapes (λi=>Shape (F i).g):=zt (zm zk hf)
 obtain⟨p,A,ha⟩:=h.exists_rep a.val
 obtain⟨q,B,hb⟩:=(h.reidx p).exists_rep b.val
 have hf:=(hf.reidx p).reidx q
 have ha:=ha.reidx q
 have l:Rep q.stage (z.Ore a) (λi=>Bundle (F (p (q i))).C (A (q i))):=
   zt (zm (zm zk hf) ha)
 have k:Rep q.stage (z.Ore b) (λi=>Bundle (F (p (q i))).C (B i)):=
   zt (zm (zm zk hf) hb)
 obtain⟨u,X,ex⟩:=l.exists_rep x
 obtain⟨v,Y,ey⟩:=(k.reidx u).exists_rep y
 have m:Rep v.stage (Book z) (λi=>(F (p (q (u (v i))))).C.Key->Prop):=
   zt (zm zk ((hf.reidx u).reidx v))
 obtain⟨w,R,hr⟩:=m.exists_rep r.book
 have hf:=((hf.reidx u).reidx v).reidx w
 have ha:=((ha.reidx u).reidx v).reidx w
 have hb:=((hb.reidx u).reidx v).reidx w
 have ex:=(ex.reidx v).reidx w
 have ey:=ey.reidx w
 have t:Tr w.stage (Admits r x) (λi=>∀j,R i ((X (v (w i))).l.slot j)):=
   zq (zm (zm (zm (zm zk hf) ha) ex) hr)
 have s:Tr w.stage (Admits r y) (λi=>∀j,R i ((Y (w i)).l.slot j)):=
   zq (zm (zm (zm (zm zk hf) hb) ey) hr)
 have ab:Rep w.stage (z.pair a b).val (λi=>(A (q (u (v (w i))))).prod (B (u (v (w i))))):=
   zr (zm (zm (zm zk hf) ha) hb)
 have xy:Rep w.stage (z.prodOre x y) (λi=>(X (v (w i))).prod (Y (w i))):=
   zr (zm (zm (zm (zm (zm zk hf) ha) hb) ex) ey)
 have d:Tr w.stage (Admits r (z.prodOre x y)) (λi=>∀j,
     R i (((X (v (w i))).prod (Y (w i))).l.slot j)):=
   zq (zm (zm (zm (zm zk hf) ab) xy) hr)
 refine d.mpr (((t.mp hx).and (s.mp hy)).mono λi H=> ?_)
 rintro(a | b)
 · exact H.1 a
 ·exact H.2 b
def prod(d:r.Paint a)(e:r.Paint b):r.Paint (Knobs.prod (K:=z.knobs) a b):=
 ⟨Knobs.prod (K:=z.knobs) d.src e.src,z.prodOre d.batch e.batch,Knobs.prod (K:=z.knobs) d.trap e.trap,
  Arr.prod (K:=z.knobs) d.out e.out,Arr.prod (K:=z.knobs) d.lock e.lock,
  z.fine_prodOre d.fine e.fine,qee d.admits e.admits⟩
lemma legal_prod:lL (@prod z r):=by
 refine T4 λ _ _ a=>A4 λ _ t _ b=>A4 λ _ u _ h=>
  A4 λI v _ e=> ?_
 have d:=h.reindex v
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 have s:=(Paint.legal_src (r:=r)).map x |>.app d
 have t:=(Paint.qQG (r:=r)).map x |>.app d
 have g:=(Paint.legal_src (r:=r)).map y |>.app e
 have l:=(Paint.qQG (r:=r)).map y |>.app e
 have p:=Knobs.Coherent.legal_prod (K:=z.knobs) I
 have q:=Knobs.legal_Arr_prod (K:=z.knobs) I
 refine⟨(p.app s).app g,?_,(p.app t).app l,
  (((((q.app s).app x).app g).app y).app d.2.2.2.1).app e.2.2.2.1,
  (((((q.app s).app t).app g).app l).app d.2.2.2.2).app e.2.2.2.2⟩
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (C4 _ I) (plot_val s)) (plot_val g)) d.2.1) e.2.1)
@[simp] theorem read_prod (d:r.Paint a) (e:r.Paint b) (m:Mill z):
  (d.prod e).read m=(d.read m).prod (e.read m):=by
 simp only[prod,read,Mill.useOre]
 erw [m.prod_ingot d.fine e.fine]
 rw[<-Zone.image_prod]
 congr 1
 apply Zone.ext;intro x;simp;tauto
def join(d e:r.Paint a):r.Paint a:=
 (d.prod e).map (Knobs.add _)
@[simp] theorem zns (d e:r.Paint a) (m:Mill z):
  (d.join e).read m=d.read m⊔e.read m:=by
 rw[join,read_map,read_prod]
 rfl
def JW(d:r.Paint a)(f:z.knobs.Arr a b)(e:r.Paint b):r.Paint a:=
 ((d.prod e).Ib (f.comp (fst ..) - snd ..)).map (fst ..)
lemma qio:lL (@JW z r):=by
 refine T4 λ _ _ a=>A4 λ _ t _ b=>A4 λ _ u _ d=>
  A4 λ _ v _ f=>A4 λI w _ e=> ?_
 have x:=(((a.reindex t).reindex u).reindex v).reindex w
 have y:=((b.reindex u).reindex v).reindex w
 have p:=((Knobs.Coherent.legal_prod (K:=z.knobs) I).app x).app y
 have q:=((Knobs.Coherent.legal_fst (K:=z.knobs) I).app x).app y
 have g:=((Knobs.Coherent.legal_snd (K:=z.knobs) I).app x).app y
 have r₁:=((((Knobs.Coherent.legal_comp (K:=z.knobs) I).app p).app x).app y).app (f.reindex w)
 have r₂:=(((Knobs.Coherent.legal_hsub (K:=z.knobs) I).app p).app y).app (r₁.app q)
 have r₃:=(((Paint.legal_prod (r:=r)).map x).app y).app ((d.reindex v).reindex w)
 have r₄:=(((Paint.qil (r:=r)).map p).app y).app (r₃.app e)
 exact(((Paint.legal_map (r:=r)).map p).app x |>.app (r₄.app (r₂.app g))).app q
@[simp] theorem znx (d:r.Paint a) (f:z.knobs.Arr a b) (e:r.Paint b)
  (m:Mill z):
  (d.JW f e).read m=(d.read m).whereIn f (e.read m):=by
 apply Zone.ext;intro x
 have act (x:m.C.Pin ⊤ (Knobs.prod (K:=z.knobs) a b)):
   m.C.act (f.comp (fst ..) - snd ..) x =
   m.C.act (f.comp (fst ..)) x - m.C.act (snd ..) x:=
  HX.act_sub_map ..
 simp[act,JW,db6,Pin.exists_pair,sub_eq_zero,deH]
def meet(d e:r.Paint a):r.Paint a:=
 d.JW (Knobs.id _) e
lemma legal_meet:lL (@meet z r):=by
 refine T4 λ _ _ a=>A4 λ _ u _ h=>A4 λI v _ e=> ?_
 have x:=(a.reindex u).reindex v
 have p:=(((Paint.qio (r:=r)).map x).app x).app (h.reindex v)
 exact(p.app ((Knobs.Coherent.legal_id (K:=z.knobs) I).app x)).app e
@[simp] theorem znt (d e:r.Paint a) (m:Mill z):
  (d.meet e).read m=d.read m⊓e.read m:=by
 apply Zone.ext;intro x;simp[meet]
def fresh(r:Pool z)(x:z.Ore a)(hx:z.Fine x)(ha:Admits r x):r.Paint a:=
 ⟨a,x,a,Knobs.id (K:=z.knobs) a,0,hx,ha⟩
@[simp] theorem znq (x:z.Ore a) (hx:z.Fine x) (ha:Admits r x) (m:Mill z):
  (fresh r x hx ha).read m=m.ingot x:=by
 apply Zone.ext;intro x;simp[fresh,read,Mill.useOre]
open ShelfModel Transfer Tiny Filter
def oK(z:Input):z.Ore z.empty:=
 Prog.read ((_:PUnit.{1})×Frame) (λu=>Bundle u.2.C (Shape.empty u.2.g))
  (λu=>Bundle.nil u.2.C) (push _ (λ _=>Frame) _ Prog.empty z.f) _ (by
   obtain⟨j,F,h⟩:=exists_rep_hy z.f
   have e:Rep j z.empty.val (λi=>Shape.empty (F i).g):=zr (zm zk h)
   exact fits _ _ _ _ _ _ (zm zk h) (zt (zm (zm zk h) e)))
lemma qic{j:Stage}{F:Sample->Frame}{A:∀i,Shape (F i).g}{x:z.Ore a}{X:∀i,Bundle (F i).C (A i)}(f:Rep j z.f F)(b:Rep j a.val A)(y:Rep j x X)(v:∀i,(X i).l.size=0):
  z.Fine x:=by
 have l:Rep j (z.countOre x) (λi=>((X i).l.size:ℝ)):=zr (zm (zm (zm zk f) b) y)
 have t:z.countOre x=0:=(l.eq_iff (pz j)).mpr
  (Eventually.of_forall λi=>by rw[v i];simp)
 unfold Input.Fine
 rw[t];exact z.G.mod_zero
lemma qAK:z.Fine (oK z):=by
 obtain⟨j,F,h⟩:=exists_rep_hy z.f
 refine qic (x:=oK z) (a:=z.empty) (z:=z)
  (X:=λi=>Bundle.nil (F i).C) (A:=λi=>Shape.empty (F i).g)
  h (zr (zm zk h)) (zr (zm zk h)) ?_
 intro i
 rw[SlotList.size]
 apply Fintype.card_eq_zero
lemma qed:Admits r (oK z):=by
 obtain⟨j,F,h⟩:=exists_rep_hy z.f
 have l:Rep j (Book z) (λi=>(F i).C.Key->Prop):=zt (zm zk h)
 obtain⟨s,R,hr⟩:=l.exists_rep r.book
 have h:=h.reidx s
 have e:Rep s.stage z.empty.val (λi=>Shape.empty (F (s i)).g):=zr (zm zk h)
 have y:Rep s.stage (oK z) (λi=>Bundle.nil (F (s i)).C):=zr (zm zk h)
 have t:Tr s.stage (Admits r (oK z))
   (λi=>∀k,R i ((Bundle.nil (F (s i)).C).l.slot k)):=
  zq (zm (zm (zm (zm zk h) e) y) hr)
 exact t.mpr (Eventually.of_forall λ _ j=>Empty.elim j)
def blank(r:Pool z)(a:z.Reg):r.Paint a:=
 (fresh r (oK z) qAK qed).map 0
@[simp] theorem zno (r:Pool z) (a:z.Reg) (m:Mill z):
  (blank r a).read m = ⊥ := by
 rw[blank,read_map]
 apply UJ _ bot_le
 rw[dcP];simp
variable{I:oI.{0}}[z.G.Small I]{W:I->z.Reg}
def pi(d:∀i,r.Paint (W i))
   (_hW:LD W:=by first | assumption | exact T4 λJ _ _=>C4 _ J)
   (hd:lL d:=by assumption):r.Paint (Knobs.pi (K:=z.knobs) W):=
 let hs:lL (λi=>(d i).src):=T4 λ _ _ a=>(hd.map a).1
 let hb:lL (λi=>(d i).batch):=T4 λ _ _ a=>(hd.map a).2.1
 ⟨z.many (λi=>(d i).src),
   f9 (λi=>(d i).batch) hs hb,z.many (λi=>(d i).trap),
   block (K:=z.knobs) (λi=>(d i).out),
   block (K:=z.knobs) (λi=>(d i).lock),
   Blend.fine _ (λi=>(d i).fine) hs hb,
   Blend.admits _ r (λi=>(d i).admits) hs hb⟩
lemma legal_pi:lL (@pi z r I _):=by
 refine T4 λ _ _ a=>A4 λ _ t q h=>
   A4 λ _ u _ _=>A4 λJ v p _=> ?_
 have d:=(h.reindex u).reindex v
 have x:=((a.reindex t).reindex u).reindex v
 have s:AD (λi k=>(q (u (v i)) k).src):=A4 λ _ w _ e=>(((d.reindex w).app e)).1
 have b:AD (λi k=>(q (u (v i)) k).batch):=A4 λ _ w _ e=>(((d.reindex w).app e)).2.1
 have l:AD (λi k=>(q (u (v i)) k).trap):=A4 λ _ w _ e=>(((d.reindex w).app e)).2.2.1
 have m:=((Knobs.Coherent.legal_pi (K:=z.knobs) J).app (C4 I J)).app
   (E5 λ _=>(inferInstance:z.knobs.Ar I))
 have n:=((Knobs.legal_block (K:=z.knobs) J).app (C4 I J)).app
   (E5 λ _=>(inferInstance:z.knobs.Ar I))
 refine⟨m.app s,?_,m.app l,((n.app s).app x).app ?_,((n.app s).app l).app ?_⟩
 · exact(((Blend.qim (z:=z) (I:=I)).map s |>.app b).app
    (E5 λi=>s.legal i)).app
    (E5 λi=>b.legal i)
 · exact A4 λ _ w _ e=>(((d.reindex w).app e)).2.2.2.1
 ·exact A4 λ _ w _ e=>(((d.reindex w).app e)).2.2.2.2
@[simp] theorem znw (d:∀i,r.Paint (W i)) (hW:lL W) (hd:lL d) (m:Mill z):
  (pi d hW hd).read m=Zone.pi (λi=>(d i).read m):=by
 have hs:lL (λi=>(d i).src):=T4 λ _ _ a=>(hd.map a).1
 have hb:lL (λi=>(d i).batch):=T4 λ _ _ a=>(hd.map a).2.1
 have ht:lL (λi=>(d i).trap):=T4 λ _ _ a=>(hd.map a).2.2.1
 have u:lL (λi=>m.useOre (d i).batch (d i).fine):=
  T4 λ _ x h=>((m.legal_useOre.map (hs.map h)).app (hb.map h)).app
   (E5 λi=>(d (x i)).fine)
 have l:lL (λi=>(d i).lock):=T4 λ _ _ a=>(hd.map a).2.2.2.2
 have g:lL (λi=>(d i).out):=T4 λ _ _ a=>(hd.map a).2.2.2.1
 have b:lL (λi=>(m.useOre (d i).batch (d i).fine).ker (d i).lock):=
  T4 λJ _ a=>((((Zone.legal_ker J).app (hs.map a)).app
   (ht.map a)).app (u.map a)).app (l.map a)
 simp only[pi,read]
 erw [Mill.useOre,Blend.ingot (λi=>(d i).batch) m (λi=>(d i).fine) hs hb,
  Zone.ker_block _ _ hs ht u l,Zone.image_block _ _ hs hW b g]
end Pool.Paint
end
open Gems FQ RankCircuits NSA HX Growth
open scoped EllipticRank.FQ
variable{z:FQ.Input}{m:Mill z}{r:Pool z}{X Y:m.C.Obj}{I:oI.{0}}[z.G.Small I]{A:I->m.C.Obj}
abbrev Shade(r:Pool z)(U:X.Sub):=
 {d:r.Paint X.wire // d.read m=U.zone}
abbrev Canvas(r:Pool z)(X:m.C.Obj):=
 Shade r (⊤ : X.Sub)×Shade r (⊥ : X.Sub)
lemma Plain.canvas(h:Plain r X):Nonempty (Canvas r X):=by
 rcases h with ⟨⟨d,hd⟩,⟨e,he⟩⟩
 exact⟨⟨⟨d,hd⟩,⟨e,he⟩⟩⟩
namespace Shade
open Pool
variable{U:X.Sub}{V:Y.Sub}
def move{T:X.Sub}(d:Shade r U)(e:U=T):Shade r T:=
 ⟨d.1,by subst T;exact d.2⟩
def prod(d:Shade r U)(e:Shade r V):Shade r (U.prod V):=
 ⟨d.1.prod e.1,by rw[Paint.read_prod,d.2,e.2];rfl⟩
def pi{T:∀i,(A i).Sub}(d:∀i,Shade r (T i))
   (hA:LD A:=by first | assumption | exact T4 λJ _ _=>C4 _ J)
   (hT:LD T:=by first | assumption | exact T4 λJ _ _=>C4 _ J)
   (hd:LD d:=by first | assumption | exact T4 λJ _ _=>C4 _ J):
   Shade r (HX.Obj.Sub.pi T):=
 ⟨Paint.pi (λi=>(d i).val) (T4 λ _ _ h=>(hA.map h).1)
   (T4 λ _ _ h=>plot_val (hd.map h)),by
   rw[Paint.znw,HX.Obj.Sub.zone_pi hA hT]
   simp only[show ∀i,_ from λi=>(d i).prop]⟩
def pow(d:Shade r U)(I:oI.{0})[z.G.Small I]:Shade r (U.pow I):=
 Shade.pi (λ _=>d)
def image{f:(hH X Y)}(d:Shade r U)(p:Spell f)(cy:Shade r (⊥ : Y.Sub)):
  Shade r (f.image U):=
 ⟨(d.val.map p.val).join cy.val,by
  rw[Paint.zns,Paint.read_map,d.2,cy.2]
  exact(by simpa only[p.hom] using! (p.desc.zone_image U).symm)⟩
def preimage{f:(hH X Y)}(d:Shade r V)(p:Spell f)(cx:Shade r (⊤ : X.Sub)):
  Shade r (f.preimage V):=
 ⟨cx.val.JW p.val d.val,by
  rw[Paint.znx,d.2,cx.2]
  exact(by simpa only[p.hom] using! (p.desc.zone_preimage V).symm)⟩
end Shade
namespace Canvas
def prod(c:Canvas r X)(d:Canvas r Y):Canvas r ((hO X Y)):=
 (c.1.prod d.1,c.2.prod d.2)
def pi (c:∀i,Canvas r (A i)) (hA:LD A:=by first | assumption | exact T4 λJ _ _=>C4 _ J)
   (hc:LD c:=by first | assumption | exact T4 λJ _ _=>C4 _ J):
   Canvas r ((HX.Obj.pi (λi=>A i))):=
 ((Shade.pi (λi=>(c i).1) hA (T4 λ _ _ h=>HX.Obj.Sub.legal_top.map (hA.map h))
   (T4 λ _ _ h=>(hc.map h).1)).move (HX.Obj.Sub.pi_top hA),
   (Shade.pi (λi=>(c i).2) hA (T4 λ _ _ h=>HX.Obj.Sub.legal_bot.map (hA.map h))
   (T4 λ _ _ h=>(hc.map h).2)).move HX.Obj.Sub.pi_bot)
def pow(c:Canvas r X)(I:oI.{0})[z.G.Small I]:
  Canvas r (X.pow I):=
 pi (λ _=>c)
def graph{f:(hH X Y)}(c:Canvas r X)(d:Canvas r Y)(p:Spell f):Shade r f.graph:=
 (c.1.image ((Spell.id X).pair p) (c.prod d).2).move (by
  apply Obj.Sub.ext;intro x;simp[Hom.mem_range,HX.Obj.El.ext_iff])
def source{f:(hH X Y)}(g:Shade r f.graph)(d:Shade r (⊥ : X.Sub)):
  Canvas r X:=
 ⟨(g.image (.fst ..) d).move (by apply Obj.Sub.ext;intro x;simp[W6,HX.Obj.El.exists_pair]),d⟩
end EllipticRank.Flux.Canvas
end OAI.NumberTheory
end
