import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P108
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P109
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI
namespace NumberTheory
namespace RFS
namespace FinSum
namespace Bin
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 (h:b.Respects e) (s:S.menu)
variable {X Y:S.tape.Cut}
namespace Respects
lemma good_view (hx:b.Fine X):(h.slot s).Good (b.view s X):=by
 change (b.span s 0).deg (b.view s X) ≠ ⊥
 have q:(b.span s 0).deg (b.view s X) =
   (S.charged b.H s (b.a+0)).deg (b.pre s (b.view s X)) +
    ↑(-(S.charged b.H s (b.a+0)).price (b.vLo s)) :=
  Bundle.deg_interval (S.charged b.H s (b.a+0)) (b.vLo s) (b.vHi s) (b.vLe s)
   ((S.good_charged ..).mpr (b.fine_lo.good_view s))
   ((S.good_charged ..).mpr (b.fine_hi.good_view s)) _
 rw [q]
 have g:=(S.good_charged b.H s (b.a+0)).mpr (hx.cut.good_view s)
 have e:=hx.good.pre_view s
 rw [e,g.price,← WithBot.coe_add]
 exact WithBot.coe_ne_bot
lemma pre_branch (σ) (U:(b.spanObj s).Cut) :
  b.pre s ((h.slot s).branch σ U)=b.vLo s⊔(S.slot s).branch σ (b.pre s U):=by
 rw [pre,BAction.branch,h.slot_pr_intervalMap]
 erw [Hom.pre_map,inf_eq_right.mpr (b.vLe s)]
 rfl
lemma split_view (hx:b.Good X):(h.slot s).Split (b.view s X):=by
 intro σ
 apply (Cut.pre_le_pre (b.vLo s) (b.vHi s) _ _).mp
 change b.pre s _<=b.pre s _
 rw [h.pre_branch,hx.pre_view]
 exact sup_le (hx.vLo_le_view s) (S.tie.split s hx.cut σ)
lemma cal_branch (σ) (hx:b.Good X) :
   (h.slot s).Cal ((h.slot s).branch σ (b.view s X)):=by
 apply h.slot_cal
 rw [h.pre_branch,hx.pre_view]
 apply (S.full s).cal_split ((S.tie.split s b.fine_lo.good).sup ((S.slot s).split_branch σ _))
 intro τ
 rw [(S.slot s).branch_sup]
 by_cases he:τ=σ
 · rw [he,BAction.branch_branch_self,
    sup_eq_right.mpr ((S.slot s).branch_mono σ (hx.vLo_le_view s))]
   exact S.tie.cal_branch s σ hx.cut
 · rw [(S.slot s).branch_branch_ne he,sup_bot_eq]
   exact S.tie.cal_branch s τ b.fine_lo.good
lemma len_branch (σ) (hx:b.Good X) :
  len ((h.slot s).branch σ (b.view s X))=s.val.width/D.g*b.wt X:=by
 rw [BAction.branch,h.slot_pr_intervalMap]
 erw [Hom.len_interval_map]
 change gap ((S.slot s).branch σ (b.pre s _)) _=_
 rw [hx.pre_view,gap,S.tie.len_branch s σ hx.cut,
  <- (S.tie.split s hx.cut).inf_range,inf_right_comm,
  inf_eq_right.mpr (hx.vLo_le_view s),vLo,
  (S.tie.split s b.fine_lo.good).inf_range,S.tie.len_branch s σ b.fine_lo.good,
  wt,mul_sub]
end Respects
end FinSum.Bin
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.fixed-> ND,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
open RankCircuits.NSA Pin21 RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RFS.Init
section
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth
def point{I:Obj} (i:I):IPred I:=(by refine(imB1 (adB1 (adB1 start I) i) _).pick ?_;exact(λ ρ j=>j=ρ.2))
structure Play extends Setup where
 dock:RankCircuits.Square.Dock toSetup.params
 history:RankCircuits.Square.History dock.station.toTrial
 venue:Venue d.K dock.station.curve
 match_mask (p:Nat.Primes) (v:FinEmb d.K p) {s m}:
  dock.station.Live s->dock.station.Valid m →
  (venue.panels p).proj v (dock.station.Y s (std p) m) =
   dock.station.fly s (std p) m m (dock.station.mask (point (fin d p v)))
namespace Play
open ScaleSeq
variable(u:Play)
abbrev z:=u.dock.station
instance:Pages u.z.toPlates:=u.z.pages
instance:PricePage u.z.toPlates:=u.z.price_page
instance:u.z.C.Compact:=u.z.compact
example:u.z.G.Pocket:=inferInstance
end Play
end
open RankCircuits Square
def Play.Paid(u:Play):Prop:=∀ n,PriceN u.z.toPlates n
def WY:Prop:=
 ∃ κ:ℝ,10^12<=κ /\ ∀ (u:Setup),u.κ=κ -> ∀ (p:XTR.Concert),
  ∃ x:Play,x.toSetup=u/\x.Paid/\Nonempty (Album x.z p)
end RFS.Init
open RankCircuits.NSA.Pin21
namespace RFS.Init.Setup
open RankCircuits NSA Square Growth Classical
variable(u:Setup)
def send(A:u.d.R):u.params.mat:=
 (by refine(imB1 (adB1 (adB1 (adB1 (adB1 start u.d.5) u.h.1) u.h.5) A) _).pick ?_;exact(λ ρ=>Represent.send ρ.1.2 ρ.2))
open NSA.Tiny NSA.Transfer NSA.ShelfModel
private lemma YK{j:ShelfModel.Stage}{U I:Sample->Type}
  {V:∀ i,Gate->Equiv.Perm (I i)}
  {A:u.d.R} {M:∀ i,Matrix (U i) (U i) (MonoidAlgebra u.d.K Gate)}
  (hs:XB j u.d.S U) (hi:XB j u.h.I I)
  (hv:XB j u.h.move V) (ha:XB j A M):
  XB j (u.send A) (λ i=>Represent.send (V i) (M i)):=
 zr (zm (zm (zm (zm zk hs) hi) hv) ha)
@[simp] theorem send_zero:u.send 0=0:=by
 (refine(askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) u.h.move) _).use ?_);exact λ w=>Represent.send_zero (S:=w.1.2) (K:=u.d.K) w.2
lemma send_add(A B:u.d.R):u.send (A+B)=u.send A+u.send B:=by
 suffices H:∀ {j:ShelfModel.Stage} {U I:Sample->Type}
   {V:∀ i,Gate->Equiv.Perm (I i)}
   {M N:∀ i,Matrix (U i) (U i) (MonoidAlgebra u.d.K Gate)},
   XB j u.d.S U->XB j u.h.I I->XB j u.h.move V →
   XB j A M->XB j B N->u.send (A+B)=u.send A+u.send B by
  obtain ⟨j,d,w⟩:=(adB1 (adB1 (adB1 (adB1 (adB1 start u.d.S) u.h.I) u.h.move) A) B).ok
  exact H w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
 intro j U I V M N hs hi hv ha hb
 have hadd:XB j (A+B) (λ i=>M i+N i):=zr (zm (zm (zm (zm zk hs) hs) ha) hb)
 have hp:=rep_prod hi hs
 have h2:=NF.rep_matrixAdd (zs (field u.d)) hp hp (u.YK hs hi hv ha) (u.YK hs hi hv hb)
 exact ((u.YK hs hi hv hadd).eq_iff h2).mpr
  (Filter.Eventually.of_forall λ i=>Represent.send_add (V i) (M i) (N i))
lemma send_scalar(x:Hy u.d.K):
  u.send (Op.scalar x)=u.params.scalar (by refine (imB1 (adB1 start x) _).pick ?_;exact (λ ρ=>ρ.2)):=by
 have e:=u.h.move_one
 (revert e;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start u.h.I) u.h.move) u.d.S) (idxDec (I:=u.d.S))) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩,cap4⟩,x⟩ e;letI:=cap4)
 change cap1 1=1 at e
 ext ⟨i,a⟩ ⟨j,b⟩
 by_cases h:a=b <;> simp[Matrix.one_apply,h,e]
@[simp] theorem jo:u.send 1=1:=by
 rw[← Op.scalar_one,send_scalar]
 (refine(askSt (adB1 (adB1 start u.h.I) u.d.S) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);simp
lemma send_pow(p:Nat.Primes)(d:ℝ):
  u.send (u.d.pow p d)=u.params.powMat (std p) (qExponent u.d.n p d):=by
 unfold Script.pow Op.qpow qScalar
 rw[send_scalar]
 (refine(askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) (qExponent u.d.n p d)) _).use ?_;rintro⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩);rfl
lemma yL {X:Type} {s:Set X} (hs:s.Finite) {x:Hy X} (h:(by refine Pin21.pred (adB1 start x) ?_;exact (λ ρ=>ρ.2∈s))):
   ∃ y:X,x=std y:=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>exact False.elim (by rw[RFS.Arch.wP False];(revert h;refine (askSt (adB1 start x) _).use ?_;rintro ⟨_,x⟩ h);exact h)
 | @insert y s _ _ ih=>
   have:x=std y\/(by refine Pin21.pred (adB1 start x) ?_;exact (λ ρ=>ρ.2∈s)):=by (revert h;refine (askSt (adB1 start x) _).use ?_;rintro ⟨_,x⟩ h);exact h
   exact this.elim (λ e=>⟨_,e⟩) ih
private lemma zwk{S I G K:Type} [Field K] (m:G->Equiv.Perm I)
  [Group G] [Finite I] [Fintype S] (A B:Matrix S S (MonoidAlgebra K G))
  (hm:∀ i j k, ∀ g∈(A i k).coeff.support, ∀ h∈(B k j).coeff.support,
   m (g*h)=m g*m h):
  letI:=Fintype.ofFinite (I×S)
  Represent.send m (A*B)=Represent.send m A*Represent.send m B:=by
 let:=Fintype.ofFinite I
 change _=_
 rw[HV (Fintype.ofFinite (I×S)) (inferInstance:Fintype (I×S))]
 exact Represent.send_mul _ _ _ hm
private def sX(s t:Set Gate):=
 pred (adB1 (adB1 start u.h.I) u.h.move) λ (w:(y:(_:Unit)×Type)×(Gate->Equiv.Perm y.2))=>
  ∀ g h:Gate,g∈s->h∈t->w.2 (g*h)=w.2 g*w.2 h
private lemma zQp{A B:u.d.R}{s t:Set Gate}
  (a:A.Supported s) (b:B.Supported t) (hc:u.sX s t)
  {j:ShelfModel.Stage} {U I:Sample->Type}
  {V:∀ i,Gate->Equiv.Perm (I i)} {D:∀ i,Fintype (U i)}
  {M N:∀ i,Matrix (U i) (U i) (MonoidAlgebra u.d.K Gate)}
  (hs:XB j u.d.S U) (hi:XB j u.h.I I) (hv:XB j u.h.move V)
  (hd:XB j (idxFin (I:=u.d.S)) D) (ha:XB j A M) (hb:XB j B N)
  (fin:∀ i,Finite (I i)):
  u.send (A*B)=u.send A*u.send B:=by
 have sa:Tr j (A.Supported s) (λ l=>∀ i k g,((M l) i k).coeff g≠0 -> g∈s):=
  zq (zm (zm zk hs) ha)
 have sb:Tr j (B.Supported t) (λ l=>∀ k i g,((N l) k i).coeff g≠0 -> g∈t):=
  zq (zm (zm zk hs) hb)
 have sc:Tr j (u.sX s t) (λ l=>
   ∀ g h:Gate,g∈s->h∈t->V l (g*h)=V l g*V l h):=
  zq (zm (zm zk hi) hv)
 have hmul:XB j (A*B) (λ l=>letI:=D l;M l*N l):=
  zr (zm (zm (zm (zm (zm (zm zk hs) hs) hs) hd) ha) hb)
 have h1:=u.YK hs hi hv hmul
 have hp:=rep_prod hi hs
 have hf (i:Sample):Finite (I i×U i):=by
  letI:=fin i
  letI:=D i
  infer_instance
 have h2:=NF.rep_mmul (zs (field u.d)) hp hp hp
  (u.YK hs hi hv ha) (u.YK hs hi hv hb) u.params.finite.out hf
 apply (h1.eq_iff h2).mpr
 refine (((sa.mp a).and (sb.mp b)).and (sc.mp hc)).mono ?_
 intro l hw
 letI:=D l
 letI:=fin l
 exact zwk (V l) (M l) (N l) λ i j k g hg h hh=>hw.2 g h
  (hw.1.1 i k g (Finsupp.mem_support_iff.mp hg)) (hw.1.2 k j h (Finsupp.mem_support_iff.mp hh))
private lemma zqh{Γ:Type*}{C:Context Γ}{g:Hy Gate}{f:Γ->Gate}
  (s:Set Gate) (h:Val C g (a:=λ _=>Gate) f):
  Pin21.Rel C (Pin21.pred (adB1 start g) (λ ρ:(_:Unit)×Gate=>ρ.2∈s)) (λ t=>f t∈s):=
 W4 (p:=λ w:(_:Unit)×Gate=>w.2∈s)
  (s:=λ t=>⟨(),f t⟩) (Y1 W1 h)
set_option maxHeartbeats 510000 in
lemma send_mul{A B:u.d.R}(hA:A.FiniteSupport)(hB:B.FiniteSupport):
   u.send (A*B)=u.send A*u.send B:=by
 obtain ⟨s,hs,a⟩:=hA
 obtain ⟨t,ht,b⟩:=hB
 have mul:∀ g h:Hy Gate,(by refine Pin21.pred (adB1 start g) ?_;exact (λ ρ=>ρ.2∈s))->(by refine Pin21.pred (adB1 start h) ?_;exact (λ ρ=>ρ.2∈t)) →
     u.h.move (by refine (imB1 (adB1 (adB1 start g) h) _).pick ?_;exact (λ ρ=>ρ.1.2*ρ.2))=u.h.move g*u.h.move h:=by
   intro g h hg hh
   obtain ⟨g,rfl⟩:=yL hs hg
   obtain ⟨h,rfl⟩:=yL ht hh
   have k:=u.h.move_mul g h
   (revert k;refine (askSt (adB1 (adB1 start u.h.I) u.h.move) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ k);change cap1 (g*h)=cap1 g*cap1 h at k;exact k
 have hc:u.sX s t:=by
   unfold sX
   revert mul
   refine (askSt (adB1 (adB1 start u.h.I) u.h.move) _ (d:=?_)).use ?_
   · constructor
     apply impV
     · refine everyV (q:=λ (w:(_:((y:(_:Unit)×Type)×(Gate->Equiv.Perm y.2)))×Gate)=>∀ y:Gate,w.2∈s->y∈t →
         w.1.2 (w.2*y)=w.1.2 w.2*w.1.2 y) C2 ?_
       intro x
       refine everyV (q:=λ (w:(_:(_:((y:(_:Unit)×Type)×(Gate->Equiv.Perm y.2)))×Gate)×Gate)=>w.1.2∈s->w.2∈t →
         w.1.1.2 (w.1.2*w.2)=w.1.1.2 w.1.2*w.1.1.2 w.2) C2 ?_
       intro y
       refine impV (zqh s L2) ?_
       refine impV (zqh t UF) ?_
       repeat' first
         | apply here | apply hereD | (with_reducible apply dbs) | (with_reducible apply dbF)
         | (with_reducible apply selfModelB1)
         | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply dea)
         | apply dac | apply dbn | apply dab
         | apply stepReader | apply Q2 | apply K1 | apply mapV | apply mapV₂ | apply stepTruth | apply W4 | apply eqV
     · exact W4 (Y1 (Y1 W1 L2) UF)
   exact λ _ h=>h
 let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start u.d.S) A) B) u.h.I) u.h.move) (idxFin (I:=u.d.S))
 obtain ⟨j,d,w⟩:=C.ok
 obtain ⟨r,_,hf⟩:=reindex_of_eventually ((rep_finite w.1.1.2).mp (inferInstance:HFinite u.h.I).out)
 exact u.zQp a b hc (w.1.1.1.1.1.2.reidx r) (w.1.1.2.reidx r)
   (w.1.2.reidx r) (w.2.reidx r) (w.1.1.1.1.2.reidx r) (w.1.1.1.2.reidx r) hf
end OAI.NumberTheory.RFS.Init.Setup
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Rep-> XB,NSA.Obj-> SB,NSA.Pin21.ask-> AB,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic RankCircuits.Tropic.Steps
section
open RankCircuits.NSA.Pin21
namespace RFS.Init.Setup
open RankCircuits NSA Square Growth Classical
variable(u:Setup)
open NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma send_ok{A:u.d.R}(h:A.Integral):u.params.OK (u.send A):=by
 (revert h;refine(askSt (adB1 (adB1 (adB1 (adB1 start u.d.S) A) u.h.I) u.h.move) _).use ?_;rintro⟨⟨⟨⟨_,cap0⟩,A⟩,cap3⟩,cap4⟩ h);exact Represent.send_ok _ _ h
def At{p:Nat.Primes}(v:FinEmb u.d.K p)(M:u.params.mat):=
 (by refine Pin21.pred (adB1 (adB1 (adB1 start u.h.1) u.d.5) M) ?_;exact(λ ρ=>∀ (i j:ρ.1.1.2×ρ.1.2), ‖DFunLike.coe v (ρ.2 i j)‖ <= 1))
lemma zv7{A:u.d.R}{p:Nat.Primes}{v:FinEmb u.d.K p}(h:A.IntegralAt v):
  u.At v (u.send A):=by
 (revert h;refine(askSt (adB1 (adB1 (adB1 (adB1 start u.d.S) A) u.h.I) u.h.move) _).use ?_;rintro⟨⟨⟨⟨_,cap0⟩,A⟩,cap3⟩,cap4⟩ h);exact Represent.send_local _ _ _ h
lemma zDK(p:Nat.Primes)(v:u.params.k.fin (std p)):
  ∃ w:FinEmb u.d.K p,v=fin u.d p w:=by
 let x:Hy (FinEmb u.d.K p):=(by refine (imB1 (adB1 start v) _).pick ?_;exact (λ ρ=>ρ.2))
 obtain ⟨w,e⟩:=yL Set.finite_univ (x:=x) (by (refine (askSt (adB1 start v) _).use ?_;rintro ⟨_,v⟩);trivial)
 refine ⟨w, ?_⟩
 dsimp[x] at e;(revert e;refine(askSt (adB1 start v) _).use ?_;rintro⟨_,v⟩ e);exact e
lemma zwe(g:Gate):
  u.send (Op.gate g)=((by refine (imB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) u.h.5) _).pick ?_;exact (λ ρ=>DFunLike.coe Matrix.of λ i j=>if i.1=DFunLike.coe (ρ.2 g) j.1/\i.2=j.2 then 1 else 0)):u.params.mat):=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) u.h.move) (idxDec (I:=u.d.S))) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩;letI:=cap3)
 ext ⟨i,a⟩ ⟨j,b⟩
 by_cases h:a=b <;> simp[h]
set_option maxHeartbeats 510000 in
lemma ko{A:u.d.R}(h:A.Pure):
  u.send A=((by refine (imB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) A) _).pick ?_;exact (λ ρ=> @DFunLike.coe ((ρ.1.1.2×ρ.1.2->ρ.1.1.2×ρ.1.2->(field u.d).K) ≃ Matrix (ρ.1.1.2×ρ.1.2) (ρ.1.1.2×ρ.1.2) (field u.d).K) (ρ.1.1.2×ρ.1.2->ρ.1.1.2×ρ.1.2->(field u.d).K) (λ x=>Matrix (ρ.1.1.2×ρ.1.2) (ρ.1.1.2×ρ.1.2) (field u.d).K) _ Matrix.of (λ (i:ρ.1.1.2×ρ.1.2)=>λ (j:ρ.1.1.2×ρ.1.2)=> @ite ((field u.d).K) ((i.1)=(j.1)) _ (@Matrix.map ρ.1.2 ρ.1.2 (MonoidAlgebra u.d.K Gate) u.d.K ρ.2 (λ (a:MonoidAlgebra u.d.K Gate)=> @DFunLike.coe (Gate →₀ u.d.K) Gate (λ x=>u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) (i.2) (j.2)) 0))):u.params.mat):=by
 have e:Op.ofMatrix A.matrix=A:=h.ofMatrix_matrix
 have one:=u.h.move_one
 (revert one;revert e;refine (askSt (adB1 (adB1 (adB1 (adB1 start u.d.S) A) u.h.I) u.h.move) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,A⟩,cap3⟩,cap4⟩ e one)
 change cap4 1=1 at one
 conv_lhs=>rw[←e]
 ext ⟨i,a⟩ ⟨j,b⟩
 simp[one]
lemma zwj(f:IPred u.d.S):
  u.send (Op.mask f)=((by refine (imB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) f) _).pick ?_;exact (λ ρ=>Matrix.diagonal λ i=>if ρ.2 (i.2) then 1 else 0)):u.params.mat):=by
 rw[u.ko (Op.pure_mask f)]
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) (idxDec (I:=u.d.S))) f) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,f⟩;letI:=cap2)
 change cap1->Prop at f
 ext ⟨i,a⟩ ⟨j,b⟩
 by_cases h:i=j <;> by_cases k:a=b <;> simp [h,k]
 split_ifs <;> simp
end RFS.Init.Setup
end
namespace RFS.Init.Setup
section
open RankCircuits NSA Square Growth
private lemma inj{I K:Type} [Finite I] [Field K] (A B:Matrix I I K):
  letI:=Fintype.ofFinite I
  ∀ [DecidableEq I],B*A=1->Function.Injective A.mulVec:=by
 intro _ h
 let:=Fintype.ofFinite I
 apply Function.LeftInverse.injective (g:=B.mulVec)
 intro x
 rw[Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
open Classical in
lemma zwd(u:Setup){A:u.d.R}(p:A.Pure)(h:IsUnit A):
  u.params.Full (u.send A):=by
 have l:=(u.send_mul p.inverse.supp p.supp).symm
 rw[Ring.inverse_mul_cancel _ h,u.jo] at l
 (revert l;refine (inspectHeld (hold (adB1 (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) u.h.move) (Ring.inverse A)) A) u.params.finite.out) _).use ?_;dsimp only [inspectHeld,imB1];rintro ⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,move⟩,B⟩,A⟩,ft⟩ l;letI:=ft;letI:=Fintype.ofFinite (I×U))
 exact @inj _ _ _ _ _ _ (λ _ _=>Classical.propDecidable _) l
end
open RankCircuits.NSA.Pin21 RankCircuits NSA Square Growth
variable(u:Setup)
lemma send_ht{A:u.d.R}(h:A.Good u.d.n):
  (AlmostLE 2 (u.params.ht (u.send A)) (std (A.cost u.d.n))):=by
 obtain ⟨s,hs,a⟩:=h.supp
 have hn:=RFS.Fits.large u.d.S (n:=u.d.n)
 have st:=(Op.st_div_of_small hn (RFS.Fits.small (S:=u.d.S))).add
  ((Op.st_std_div hn (Real.log ((s.ncard:ℝ)+1))).add h.hasSt)
 rw[←add_div, <-add_div,zero_add,zero_add] at st
 refine (show (AlmostLE 2 ((_:(ND ℝ))) _) from .of_le ?_).trans
  ((st.le (M3 _)).mp AY)
 refine LY ?_ (Op.cast_nonneg u.d.n)
 have ne:=u.d.ne
 have f:=(inferInstance:HFinite u.d.S).out
 have g:=(inferInstance:HFinite u.h.I).out
 have b:=A.bdd_logHouse
 have c:=A.logHouse_nonneg
 (revert a;revert c;revert b;revert g;revert f;revert ne;refine (askSt (adB1 (adB1 (adB1 (adB1 start u.d.S) u.h.I) A) u.h.move) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap3⟩,A⟩,cap9⟩ ne f g b c a;letI:=ne;letI:=f;letI:=g)
 exact Represent.send_ht _ _ c b s hs a
def Clears(x:Hy u.d.K)(A:u.params.mat)(b:ℝ):=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) A) x) u.d.6) ?_;exact(λ ρ=>Clear ρ.1.1.2 ρ.1.2 (b*Nat.cast ρ.2)))
open NSA.Transfer NSA.ShelfModel in
private lemma qc0{k:NF}{I:Obj.{0}} [hi:HFinite I] (x:k.K) (Z:k.mat I I):
  (x•(1:k.mat I I))*Z=x•Z:=by
 obtain ⟨j,K,U,hk,hu⟩:=pair_rep_hy k I
 obtain ⟨r,X,hx⟩:=(NF.rep_K hk).exists_rep x
 obtain ⟨v,M,hm⟩:=(NF.rep_mat (hk.reidx r) (hu.reidx r) (hu.reidx r)).exists_rep Z
 obtain ⟨t,_,hf⟩:=reindex_of_eventually ((rep_finite ((hu.reidx r).reidx v)).mp hi.out)
 have a:=((hk.reidx r).reidx v).reidx t
 have b:=((hu.reidx r).reidx v).reidx t
 have c:=(hx.reidx v).reidx t
 have d:=hm.reidx t
 have g:=NF.rep_matrixSMul a b b c (NF.rep_matrixOne a b)
 have h:=NF.rep_mmul a b b b g d hi.out hf
 apply (h.eq_iff (NF.rep_matrixSMul a b b c d)).mpr
 filter_upwards with i
 letI:=hf i
 letI:=Fintype.ofFinite (U (r (v (t i))))
 letI:=Classical.typeDecidableEq (U (r (v (t i))))
 exact(Matrix.smul_mul ..).trans (HY _ (Matrix.one_mul _))
set_option maxHeartbeats 420000 in
lemma zv9{A:u.d.R}(h:A.FiniteSupport)
  {x:Hy u.d.K} (hx:x≠0) (g:(Op.scalar x:u.d.R).Good u.d.n)
  (k:(Op.scalar x*A).Good u.d.n)
  {b:ℝ} (bg:(Op.scalar x:u.d.R).cost u.d.n<b)
  (bk:(Op.scalar x*A).cost u.d.n<b):
  u.Clears x (u.send A) b:=by
 have pn:=Op.cast_pos (RFS.Fits.large u.d.S (n:=u.d.n))
 have l:(Op.scalar x:u.d.R).logHouse <= std b*(u.d.n:(ND ℝ)):=
  (UK pn).mp (le_of_not_gt (λ e=>(g.hasSt.lt (M3 _)).mp bg (.of_le e.le)))
 have m:NF.ht (u.send (Op.scalar x*A)) <= std b*(u.d.n:(ND ℝ)):=by
  rw[←UK pn]
  change u.params.ht _<=_
  have k':=((M3 _).lt (M3 _)).mp bk
  exact le_of_not_gt λ e=>k' ((W5 e.le).trans (u.send_ht k))
 have eq:=u.send_mul g.supp h
 rw[u.send_scalar,Params.scalar,qc0] at eq
 have i:=u.send_ok k.integral
 rw[eq] at m i
 have g1:=Op.integral_scalar_iff.mp g.integral
 have g2:=Op.bdd_scalar_iff.mp (Op.scalar x:u.d.R).bdd_logHouse
 have g3:=(Op.scalar x:u.d.R).logHouse_nonneg
 generalize u.send A=Z at i m ⊢
 (revert m;revert l;revert i;revert g3;revert g2;revert g1;revert hx;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start x) u.d.S) (idxDec (I:=u.d.S))) u.h.I) Z) u.d.n) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨_,x⟩,U⟩,dec⟩,I⟩,Z⟩,n⟩ hx g1 g2 g3 i l m;letI:=dec)
 dsimp only at hx g1 g2 g3 i l m ⊢
 exact⟨hx,g1,i,(house_le.mpr ⟨g3,g2⟩).trans l,m⟩
end RFS.Init.Setup
section
open RankCircuits.NSA.Pin21
namespace RFS.Init.Setup
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps RankCircuits NSA Square Growth
variable(u:Setup)
def br(σ:u.d.Br):u.params.k.Gal:=(by refine(imB1 start _).pick ?_;exact(λ ρ=>σ))
lemma CF:Function.Surjective u.br:=by
 intro σ
 let x:Hy u.d.Br:=(by refine (imB1 (adB1 start σ) _).pick ?_;exact (λ ρ=>ρ.2))
 obtain ⟨τ,e⟩:=yL Set.finite_univ (x:=x) (by (refine (askSt (adB1 start σ) _).use ?_;rintro ⟨_,σ⟩);trivial)
 refine ⟨τ, ?_⟩
 dsimp[x] at e;(revert e;refine(askSt (adB1 start σ) _).use ?_;rintro⟨_,σ⟩ e);exact e.symm
private lemma qac(M:u.params.branch)(σ:u.d.Br)(Z:u.params.mat):
   ∃ N:u.params.branch,N (u.br σ)=Z /\ ∀ τ,τ≠σ->N (u.br τ)=M (u.br τ):=by
 classical
 let C:=adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) M) Z
 refine ⟨(imB1 C _).pick (λ ρ=>Function.update ρ.1.2 σ ρ.2),?_,?_⟩
 · refine (askSt C _).use ?_
   intro r
   exact Function.update_self ..
 · intro τ h
   refine (askSt C _).use ?_
   intro r
   exact Function.update_of_ne h _ _
private lemma qab{ι α β:Type*}(start:β)(ev:β->ι->α)
   (step:∀ M σ Z, ∃ N,ev N σ=Z /\ ∀ τ,τ≠σ->ev N τ=ev M τ)
   (F:ι->α) (s:Finset ι):∃ M, ∀ σ∈s,ev M σ=F σ:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact ⟨start,by simp⟩
 | @insert σ s h ih=>
   obtain ⟨M,m⟩:=ih
   obtain ⟨N,e,p⟩:=step M σ (F σ)
   refine ⟨N,λ τ hτ=> ?_⟩
   rcases Finset.mem_insert.mp hτ with rfl | hτ
   · exact e
   ·exact(p τ (ne_of_mem_of_not_mem hτ h)).trans (m τ hτ)
private lemma qza(A:u.d.Bop)(s:Finset u.d.Br):
  ∃ M:u.params.branch, ∀ σ∈s,M (u.br σ)=u.send (A σ):=
 qab (0:u.params.branch) (λ M σ=>M (u.br σ)) u.qac
  (λ σ=>u.send (A σ)) s
lemma qzc(A:u.d.Bop):
  ∃ M:u.params.branch, ∀ σ,M (u.br σ)=u.send (A σ):=by
 let:=Fintype.ofFinite u.d.Br
 simpa using u.qza A Finset.univ
def o1(A:u.d.Bop):u.params.branch:=(u.qzc A).choose
@[simp] theorem F8 (A:u.d.Bop) (σ):
 u.o1 A (u.br σ)=u.send (A σ):=(u.qzc A).choose_spec σ
lemma xM{M N:u.params.branch}(h:∀ σ,M (u.br σ)=N (u.br σ)):M=N:=by
 have k:∀ σ,M σ=N σ:=by
  intro σ;obtain ⟨τ,rfl⟩:=u.CF σ;exact h τ
 (revert k;refine(askSt (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) M) N) _).use ?_;rintro⟨⟨⟨⟨_,cap0⟩,cap1⟩,M⟩,N⟩ k);exact funext k
lemma sQ(A:u.d.R):u.o1 (u.d.lift A)=u.params.vert (u.send A):=
 u.xM (λ _=>by simp)
@[simp] theorem zvY:u.o1 1=1:=by
 apply u.xM;intro σ;simp;(refine(askSt (adB1 (adB1 start u.h.I) u.d.S) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);rfl
lemma zvS(A B:u.d.Bop):u.o1 (A+B)=u.o1 A+u.o1 B:=by
 apply u.xM;intro σ
 rw[F8,Pi.add_apply,send_add, <-u.F8, <-u.F8]
 (refine(askSt (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) (o1 u B)) _).use ?_;rintro⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩);rfl
lemma zvW{A B:u.d.Bop}
  (h:∀ σ,(A σ).FiniteSupport) (k:∀ σ,(B σ).FiniteSupport):
  u.o1 (A*B)=u.o1 A*u.o1 B:=by
 apply u.xM;intro σ
 rw[F8,Pi.mul_apply,u.send_mul (h σ) (k σ), <-u.F8, <-u.F8]
 (refine(inspectHeld (hold (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) (u.o1 A)) (u.o1 B)) u.params.finite.out) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,U⟩,X⟩,Y⟩,ft⟩;letI:=ft;letI:=Fintype.ofFinite (I×U));rfl
lemma zvX{A:u.d.Bop}(h:∀ σ,(A σ).Integral):
  u.params.OkB (u.o1 A):=by
 intro σ
 obtain ⟨τ,rfl⟩:=u.CF σ
 rw[F8]
 exact u.send_ok (h τ)
lemma zvZ{A:u.d.Bop}(h:A.Rat):
  (Grow 2 (u.params.priceB (u.o1 A)) 1):=by
 let:=Fintype.ofFinite u.d.Br
 obtain ⟨x,hx,g,k⟩:=Op.rat_common (s:=Finset.univ) (λ σ _=>h σ)
 obtain ⟨b,hb⟩:=(Set.finite_range λ σ=>(Op.scalar x*A σ).cost u.d.n).bddAbove
 obtain ⟨c,hc⟩:=exists_gt (max b ((Op.scalar x:u.d.R).cost u.d.n))
 rw[max_lt_iff] at hc
 have clear:∀ σ,u.Clears x (u.o1 A σ) c:=by
  intro σ
  obtain ⟨τ,rfl⟩:=u.CF σ
  rw[u.F8]
  exact u.zv9 (h τ).supp hx g (k τ (dcK _)) hc.2
   ((hb (Set.mem_range_self τ)).trans_lt hc.1)
 have le:u.params.priceB (u.o1 A) <= std c:=by
  unfold Params.priceB
  rw[UK (Op.cast_pos (RFS.Fits.large u.d.S))]
  (revert clear;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) x) u.d.n) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,x⟩,cap4⟩ clear)
  exact commonPrice_le clear
 (exact dcL ((trop_std c).1) (Params.priceB_nonneg u.params (u.o1 A)) le)
lemma FA{A:u.d.Bop}(h:A.Rat):u.params.CheapB (u.o1 A):=by
 (exact let _k0:=kb ((ND ℝ).El);let _b0:Basis _k0:=tab 5 [1,(u.params.priceB (u.o1 A))];let _r0:=u.params.d.v;dah (λ _u1=>ddi _k0 _r0 (fo _b0 0 1 _r0 _u1 (db3 _k0 (ScaleSeq.Ej 54) u.params.sharp.v 1 ((ScaleSeq.EjS_cmp 54).left) (dbL _k0 2 u.params.sharp.v 1 ((dcV u.params.toSettings).left))) (wk _b0 1 0 2 (zvZ u h) (dbL _k0 _r0 (u.params.priceB (u.o1 A)) 1 _u1) (Mag.twoMark _k0 _r0)) (by dsimp only[Checked,digit,_b0,tab];rfl))))
lemma zv8{A:u.d.R}(h:A.Rat u.d.n):u.params.Cheap (u.send A):=by
 rw[←u.params.cheapB_vert, <-u.sQ]
 exact u.FA (λ _=>h)
end RFS.Init.Setup
end
namespace RFS.Init.Setup
open RankCircuits.NSA.Pin21 RankCircuits
section
open NSA Square Growth Classical
variable(u:Setup){p:Nat.Primes}
def focus(v:FinEmb u.d.K p)(A:u.params.branch):
 u.params.localMat (std p):=(by refine(imB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) A) _).pick ?_;exact(λ ρ w=>if w=v then ρ.2 else 0))
def part(v:FinEmb u.d.K p)(A:u.d.Bop):=u.focus v (u.o1 A)
private lemma qcJ(v:FinEmb u.d.K p)(τ:u.d.Br):
 ‖v (τ (0:u.d.K))‖ <= 1:=by simp
private lemma qaF{α β:Type*}(f:α->β)
  (sur:Function.Surjective f) {P:β->Prop} (h:∀ x,P (f x)):∀ y,P y:=by
 intro y
 obtain ⟨x,rfl⟩:=sur y
 exact h x
lemma Ot{v:FinEmb u.d.K p}{A:u.d.Bop}
  (h:A.IntegralAt v) (σ:u.params.k.Gal):
  (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) σ) (o1 u A)) ?_;exact (λ ρ=>∀ (i j:ρ.1.1.1.2×ρ.1.1.2), ‖DFunLike.coe v (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ <= 1)):=by
 revert σ
 refine qaF u.br u.CF ?_
 intro τ
 have a:=u.zv7 (h τ)
 rw[←u.F8] at a
 (revert a;refine(askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) _).use ?_;rintro⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ a);exact a
lemma zdA{v:FinEmb u.d.K p}{A:u.d.Bop}(h:A.IntegralAt v):
  u.params.OkLocal (u.part v A):=by
 have a:=u.Ot h
 unfold part
 (revert a;refine (askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ a)
 intro w σ i j
 dsimp only
 split;subst w;exact a ..
 exact u.qcJ w σ
lemma qfZ{A:u.d.Bop}(h:∀ v:FinEmb u.d.K p,A.IntegralAt v):
  u.params.OkLocal (u.params.atPrime (std p) (u.o1 A)):=by
 have a:∀ v:u.params.k.fin (std p), ∀ σ:u.params.k.Gal,
    (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 start u.h.1) u.d.5) v) σ) (o1 u A)) ?_;exact (λ ρ=>∀ (i j:ρ.1.1.1.1.2×ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2 (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ <= 1)):=by
  refine qaF (fin u.d p) (λ v=> ?_) ?_
  · obtain ⟨w,e⟩:=u.zDK p v
    exact ⟨w,e.symm⟩
  intro w σ
  have a:=u.Ot (h w) σ
  (revert a;refine (askSt (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) σ) (o1 u A)) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,σ⟩,cap3⟩ a);exact a
 (revert a;refine(askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) _).use ?_;rintro⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ a);exact a
lemma qf8{v:FinEmb u.d.K p}{A:u.d.Bop}(h:A.BlockConst v)
   (g σ:u.params.k.Gal):
   (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 start g) u.h.1) u.d.5) (o1 u A)) σ) ?_;exact (λ ρ=>IsInertia v ρ.1.1.1.1.2->ρ.1.2 (ρ.1.1.1.1.2*ρ.2)=ρ.1.2 ρ.2)):=by
 revert g σ
 refine qaF u.br u.CF ?_
 intro k
 refine qaF u.br u.CF ?_
 intro τ
 by_cases e:IsInertia v k
 · have b:u.d.Block v (k*τ) τ:=by simpa [Script.Block]
   have a:=HY u.send (h _ _ b)
   rw[←u.F8, <-u.F8] at a
   (revert a;refine (askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ a);exact λ _=>a
 · (refine(askSt (adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)) _).use ?_;rintro⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩);exact λ hk=>(e hk).elim
set_option maxHeartbeats 560000 in
lemma zdw{v:FinEmb u.d.K p}{A:u.d.Bop}(h:A.BlockConst v):
  (by refine Pin21.pred (adB1 (adB1 (adB1 start u.h.1) u.d.5) (part u v A)) ?_;exact (λ ρ=>∀ (w:FinEmb (field u.d).K p) (g:Gal((field u.d).K/ℚ)) (σ:Gal((field u.d).K/ℚ)),IsInertia w g->ρ.2 w (g*σ)=ρ.2 w σ)):=by
 have a:=u.qf8 h
 unfold part
 let C:=adB1 (adB1 (adB1 start u.h.I) u.d.S) (o1 u A)
 have hv:Val C (u.focus v (u.o1 A)) (a:=λ t=>
    FinEmb (field u.d).K p->Gal((field u.d).K/ℚ) →
    Matrix (t.1.1.2×t.1.2) (t.1.1.2×t.1.2) (field u.d).K)
    (λ t w=>if w=v then t.2 else 0):=by
  constructor
  intro j s w
  unfold focus Image.pick
  exact NSA.Tiny.zr (C.sound w)
 have hg:Val C u.params.k.Gal (λ _=>Gal((field u.d).K/ℚ)):=
  (imB1 C u.params.k.Gal).val
 revert a
 refine (askSt C _ (d:=by
  constructor
  apply impV
  · refine everyV (a:=λ _=>Gal((field u.d).K/ℚ)) (q:=λ t=>∀ σ:Gal((field u.d).K/ℚ),IsInertia v t.2 →
       t.1.2 (t.2*σ)=t.1.2 σ) hg ?_
    intro g
    refine everyV (C:=extend C g hg) (a:=λ _=>Gal((field u.d).K/ℚ)) (q:=λ t=>
      IsInertia v t.1.2->t.1.1.2 (t.1.2*t.2)=t.1.1.2 t.2)
      (prev hg) ?_
    intro σ
    apply laterV
    · apply W4
      exact Y1 (Y1 (Y1 (Y1 (Y1 W1 L2)
       (prev (prev (prev (prev here))))) (prev (prev (prev here)))) C3) here
    · rfl
  · apply W4
    apply Y1
    · exact Y1 (Y1 W1 C3) L2
    · exact hv)).use ?_
 rintro ⟨⟨⟨_,I⟩,U⟩,B⟩ a
 intro w g σ i
 dsimp only
 split
 · subst w;exact a g σ i
 ·rfl
lemma clear(p:Nat.Primes){A:u.d.Bop}(h:A.Rat):
  ∃ d,0<=d /\ ∀ v:FinEmb u.d.K p,(u.d.lift (u.d.pow p d)*A).IntegralAt v:=by
 choose d nd k using λ σ=>(h σ).exists_integralAt p
 obtain ⟨e,b⟩:=(Set.finite_range d).bddAbove
 refine ⟨e,(nd 1).trans (b (Set.mem_range_self 1)),λ v σ=> ?_⟩
 have le:0<=e - d σ:=dbt.mpr (b (Set.mem_range_self σ))
 change (Op.qpow u.d.n p e*A σ).IntegralAt _
 rw[←sub_add_cancel e (d σ),Op.qpow_add,AK]
 exact((Op.good_qpow _ p le).integral.integralAt _).mul (k σ _)
private lemma qgW{S K G:Type} [Fintype S] [Field K] (x y:Matrix S S K) (σ:G):
  x*y*(0:G->Matrix S S K) σ=x*(0:G->Matrix S S K) σ:=by
 change x*y*(0:Matrix S S K)=x*(0:Matrix S S K)
 rw[Matrix.mul_zero,Matrix.mul_zero]
set_option maxHeartbeats 560000 in
lemma factor(v:FinEmb u.d.K p){A:u.d.Bop}(h:A.Rat)(d:ℝ):
   u.params.atPrime (std p) (u.o1 (u.d.lift (u.d.pow p d)*A))*u.focus v 1 =
   u.params.atPrime (std p) (u.o1 (u.d.lift (u.d.pow p d)))*u.part v A:=by
 rw[u.zvW _ (λ σ=>(h σ).supp)]
 · unfold part
   (refine (inspectHeld (hold (adB1 (adB1 (adB1 (adB1 start u.h.I) u.d.S) (u.o1 (u.d.lift (u.d.pow p d)))) (u.o1 A)) u.params.finite.out) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,U⟩,X⟩,Y⟩,ft⟩;letI:=ft;letI:=Fintype.ofFinite (I×U))
   funext w σ
   dsimp only
   by_cases e:w=v
   · subst w
     simp
   · simp [e]
     exact qgW (X σ) (Y σ) σ
 ·exact λ _=>(Op.rat_qpow _ _ _).supp
end
open Square NSA NumberField
variable(u:Setup)(d:RankCircuits.Square.Dock u.params)(h:d.station.Seated)
def order(p:Nat.Primes):(Arr (ND (FinEmb u.d.K p)) ((nf u.d).fin (std p))):=
 (by refine(imB1 start _).pick ?_;exact(λ ρ v=>v))
include h
lemma zZ(p:Nat.Primes):∃ P,d.station.Seats (std p) _ (u.order p) P:=
 h _ (u.has p) _ _ (by unfold order;(refine(askSt start _).use ?_;rintro _);exact Function.bijective_id)
set_option maxHeartbeats 560000 in
def house:Venue u.d.K d.station.curve where
 has:=u.has
 panels p:=(u.zZ d h p).choose.panels
 red a p v U:=by
  have card:Fintype.card (FinEmb u.d.K p)=Module.finrank ℚ u.d.K:=by
   simp [FinEmb,Embeddings.card]
  rw[← card]
  exact Venue.room (z:=d.station) (p:=std p) (I:=FinEmb u.d.K p)
   (P:=(u.zZ d h p).choose) (e:=u.order p)
   (u.has p) (u.zZ d h p).choose_spec a U v
set_option maxHeartbeats 560000 in
def book(hist:RankCircuits.Square.History d.station.toTrial):Play where
 toSetup:=u
 dock:=d
 history:=hist
 venue:=u.house d h
 match_mask p v _ _ hs hm:=by
  have eq:fin u.d p v=u.order p (std v):=by
   unfold fin order
   (refine (askSt start _).use ?_;rintro _);rfl
  rw[eq]
  exact(u.zZ d h p).choose_spec.masks hs hm v
end Setup
namespace Play
section
open Filter RankCircuits NSA Growth Square HX
variable(u:Play)
def H2(s:Slot)(T:u.d.Bop):(HX.Hom (u.z.X s) (u.z.X s)):=
 u.z.br s (u.o1 T)
lemma Tj(s:Slot)(A:u.d.R):
  u.H2 s (u.d.lift A)=u.z.ver s (u.send A):=by
 rw[H2,Setup.sQ]
variable{s:Slot}(hs:u.z.Live s)
include hs
lemma zgf:u.H2 s 1=Hom.id _:=by
 rw[H2,Setup.zvY]
 exact u.z.br_one hs
lemma Sj{T U:u.d.Bop}(h:T.Rat)(k:U.Rat):
  u.H2 s (T+U)=u.H2 s T+u.H2 s U:=by
 rw[H2,Setup.zvS]
 exact u.z.br_add hs (u.FA h) (u.FA k)
lemma zge{T U:u.d.Bop}(h:T.Rat)(k:U.Rat):
  u.H2 s (T*U)=(u.H2 s T).comp (u.H2 s U):=by
 rw[H2,Setup.zvW _ (λ σ=>(h σ).supp) (λ σ=>(k σ).supp)]
 exact u.z.br_mul hs (u.FA h) (u.FA k)
lemma zgc{A:u.d.R}(p:A.Pure)(h:A.Rat u.d.n)(k:IsUnit A):
  (u.H2 s (u.d.lift A)).Bijective:=by
 refine u.z.br_full hs (u.FA (λ _=>h)) ?_
 intro σ
 rw[u.sQ,Params.vert_apply]
 exact u.zwd p k
lemma zgg{t}(ht:t <= s){T:u.d.Bop}(h:T.Rat):
  (u.z.res s t).comp (u.H2 s T)=(u.H2 t T).comp (u.z.res s t):=
 u.z.res_br hs ht (u.FA h)
omit hs
def F5(s:Slot)(p:Nat.Primes)(m n:Mode)(T:u.d.Bop):
  (HX.Hom (u.z.Y s (std p) m) (u.z.Y s (std p) n)):=
 u.z.brY s (std p) m n (u.o1 T)
lemma zgi(s:Slot)(p:Nat.Primes)(m n:Mode)(A:u.d.R):
  u.F5 s p m n (u.d.lift A)=u.z.verY s (std p) m n (u.send A):=by
 rw[F5,Setup.sQ]
end
open RankCircuits.NSA.Pin21 Filter RankCircuits NSA Growth Square HX
variable(u:Play)
lemma escape(q:HPrime):(∃ p:Nat.Primes, ¬ Unram u.d.K p/\q=std p) ∨
   ¬ u.z.k.Ram q:=by
 by_cases h:u.z.k.Ram q
 · left
   obtain ⟨p,rfl⟩:=Setup.yL (cofinite_unram u.d.K) (x:=q)
    (by (revert h;refine (askSt (adB1 start q) _).use ?_;rintro ⟨_,q⟩ h);exact λ k=>k h)
   refine ⟨p,λ k=> ?_,rfl⟩
   rw[RFS.Arch.wP False];(revert h;refine (askSt start _).use ?_;rintro _ h);exact k h
 ·right;exact h
lemma fade(s:Slot)(q:HPrime)(h:¬ u.z.k.Ram q):
  u.z.Sub s q .sep .canon:=by
 have e:u.z.sepBill s q=0:=by
  (revert h;refine (askSt (adB1 (adB1 (adB1 start q) s) u.d.n) _).use ?_;rintro ⟨⟨⟨_,q⟩,s⟩,n⟩ h)
  rw[Unram.diffLog_eq h]
  simp
 have a:=u.z.sub_sep s q
 rwa[e,show((0:(ND ℕ)):(ND ℤ))=0 by (refine(askSt start _).use ?_;rintro _);simp,Mode.twist_zero] at a
variable(s:Slot)(p:Nat.Primes)
def mint(p:Nat.Primes)(d:ℝ):u.d.Bop:=u.d.lift (u.d.pow p d)
lemma XO(d:ℝ):(u.mint p d).Rat:=λ _=>Op.rat_qpow ..
def Flies(m n:Mode)(T:u.d.Bop):Prop:=
 u.z.FliesB s (std p) m n (u.o1 T)
set_option maxHeartbeats 560000 in
lemma PT(m:Mode){d:ℝ}(hd:0<=d):
  u.Flies s p m m (u.mint p d):=by
 rw[Flies,mint,Setup.sQ]
 exact Params.OK.flies (z:=u.z.toPlates) (A:=u.send (u.d.pow p d))
  (u.send_ok (Op.good_qpow u.d.n p hd).integral) s (std p) m
def Plain(m:Mode):Prop:=m = .canon\/m = .sep
lemma valid{m:Mode}(hm:Plain m):u.z.Valid m:=by
 rcases hm with rfl|rfl
 exact u.z.valid_canon
 exact u.z.valid_sep
lemma sub{m:Mode}(hm:Plain m):
  u.z.Sub s (std p) m .sep:=by
 rcases hm with rfl|rfl
 exact u.z.sub_shape (Mode.shape_min _) (by simp) _ _
 exact u.z.sub_refl ..
lemma qBU{m:Mode}(hm:Plain m){T}
  (h:u.Flies s p m m T):u.Flies s p m .sep T:=
 u.z.flies_to_sub (u.sub s p hm) h
lemma qBO{m:Mode}(hm:Plain m){T}
  (h:u.Flies s p .sep .sep T):u.Flies s p m .sep T:=
 u.z.flies_from_sub h (u.sub s p hm)
lemma flies_sep{T:u.d.Bop}(h:∀ v:FinEmb u.d.K p,T.IntegralAt v):
  u.Flies s p .sep .sep T:=
 u.z.flies_sep (u.qfZ h) AY AY AY s
lemma qBK{T:u.d.Bop}(h:T.Rat):
  ∃ d,0<=d/\u.Flies s p .sep .sep (u.mint p d*T):=by
 obtain ⟨d,hd,g⟩:=u.clear p h
 exact⟨d,hd,u.flies_sep s p g⟩
def Preserves(m:Mode)(T:u.d.Bop)(v:FinEmb u.d.K p):Prop:=
 T.IntegralAt v/\(m = .canon->T.BlockConst v)
lemma qBS{m:Mode}(hm:Plain m){T v}(h:u.Preserves p m T v):
   u.z.Flies s (std p) m m (u.part v T):=by
 rcases hm with rfl|rfl
 · refine u.z.flies_coherent (u.zdA h.1) ?_ AY AY s
   have a:=u.zdw (h.2 rfl)
   (revert a;refine (askSt (adB1 (adB1 (adB1 start u.toSetup.h.I) u.toSetup.d.S) (Setup.part u.toSetup v T)) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ a);exact a
 exact u.z.flies_sep (u.zdA h.1) AY AY AY s
lemma qBN{m:Mode}(hm:Plain m)(v:FinEmb u.d.K p):
  u.z.Flies s (std p) m m (u.focus v 1):=by
 rw[←u.zvY]
 exact u.qBS _ _ hm
  ⟨λ _=>Op.integral_one.integralAt _,λ _ _ _ _=>rfl⟩
lemma qBM(hs:u.z.Live s){m:Mode}(hm:Plain m)
  {T:u.d.Bop} (h:T.Rat) {d} (hd:0<=d)
  (hc:u.Flies s p m .sep (u.mint p d*T)) {v} (hp:u.Preserves p m T v):
  (u.F5 s p m .sep (u.mint p d*T)).comp ((u.venue.panels p).proj v _) =
  (u.F5 s p m .sep (u.mint p d)).comp (u.z.fly _ _ m m (u.part v T)):=by
 have hp':u.z.Has (std p):=u.has p
 rw[u.match_mask _ _ hs (u.valid hm),
  show u.z.mask (point (fin u.d p v))=u.focus v 1 by (refine (askSt (adB1 (adB1 start u.toSetup.h.I) u.toSetup.d.S) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);rfl]
 rw[F5,F5,Plates.brY,Plates.brY]
 rw[←u.z.fly_mul hs hp' (u.valid hm) (u.valid hm) u.z.valid_sep hc (u.qBN s p hm v)]
 rw[←u.z.fly_mul hs hp' (u.valid hm) (u.valid hm) u.z.valid_sep
  (u.qBU s p hm (u.PT s p m hd)) (u.qBS s p hm hp)]
 exact HY _ (u.factor v h d)
end RFS.Init.Play
section
open RankCircuits.NSA.Pin21
namespace RFS.Init.Play
open Filter RankCircuits NSA Growth Square HX
abbrev lip(s:Stamp):Slot:=std s
@[simp] theorem LO(s:Stamp):(lip s).a=std s.a:=by (refine(askSt start _).use ?_;rintro _);rfl
@[simp] theorem Wg(s:Stamp):(lip s).b=std s.b:=by (refine(askSt start _).use ?_;rintro _);rfl
@[simp] theorem YJ(s:Stamp):(lip s).t=std s.t:=by (refine(askSt start _).use ?_;rintro _);rfl
variable(u:Play)(s:Stamp)(p:Nat.Primes)
lemma MO:(lip s).Mod u.z.u:=by
 rw[Slot.Mod,LO,YJ,show (std s.a)⁻¹=std s.a⁻¹ from (std_inv s.a).symm]
 exact⟨J2 _ _,J2 _ _,J2 _ _⟩
lemma Q0:u.z.Live (lip s):=u.z.live (u.MO s)
def ON(d:ℝ):(ND ℕ):=(by refine(imB1 (adB1 start (((qExponent u.d.n p).toZeroHom.1) d)) _).pick ?_;exact(λ ρ=>Int.toNat ρ.2))
lemma Jd{d:ℝ}(hd:0<=d):
  (u.ON p d:(ND ℤ))=qExponent u.d.n p d:=by
 have h:=qExponent_nonneg (n:=u.d.n) (Fits.large u.d.S) p hd
 unfold ON
 (revert h;refine(askSt (adB1 start (qExponent u.d.n p d)) _).use ?_;rintro⟨_,cap0⟩ h);exact Int.toNat_of_nonneg h
lemma zgj{d:ℝ}(hd:0<=d)(m:Mode):
  u.F5 (lip s) p m m (u.mint p d)=u.z.powY (lip s) (std p) m (u.ON p d):=by
 rw[mint,zgi,Setup.send_pow,Plates.powY,u.Jd p hd]
lemma Yg:HPrime.log (std p)=std (Real.log p.val):=by (refine(askSt start _).use ?_;rintro _);rfl
lemma Id{d:ℝ}(hd:0<=d):
  HasSt (u.z.fare (std p) (u.ON p d)) d:=by
 rw[u.Jd p hd,Params.fare,Yg]
 exact qLog_hasSt (Fits.large u.d.S) p d
section
variable{m:Mode}
lemma Xg(hm:Plain m):
  HasSt ((lip s).t*HPrime.log (std p)*m.flag) (s.t*Real.log p.val):=by
 have h:m.flag=1:=by
  rw[Mode.flag,if_neg]
  rcases hm with rfl|rfl
  · refine (askSt start _).use ?_
    intro t
    change ¬ (0:Fin 3)=2
    decide
  · refine (askSt start _).use ?_
    intro t
    change ¬ (1:Fin 3)=2
    decide
 rw[YJ,Yg,h,XU]
 exact(M3 _).mul (M3 _)
lemma qWq(hm:Plain m){d:ℝ}(hd:0<=d){w:ℝ}
  (hw:w<s.lo p d):
  (u.F5 (lip s) p m m (u.mint p d)).range ≤
  (u.z.Y (lip s) (std p) m).rollIm (u.z.G.res (std w)):=by
 rw[u.zgj s p hd]
 apply u.z.powY_range_le (u.Q0 s) (u.has p) (u.valid hm) (by (exact J2 _ _))
 rw[Wg]
 refine .of_le (hasSt_lt ((M3 w).mul (M3 s.b))
  ((u.Id p hd).sub (Xg s p hm)) ?_).le
 rw[←lt_div_iff₀ s.pos',sub_div]
 exact hw.trans_le (sub_le_sub (dck _ _)
  (ddU (TZ s.t_pos.le (prime_log_pos p).le) s.pos s.lt.le))
lemma qWp(hm:Plain m){d:ℝ}(hd:0<=d){w:ℝ}
   (hw: -s.lo p (-d)<w):
   (u.z.Y (lip s) (std p) m).rollIm (u.z.G.res (std w)) ≤
   (u.F5 (lip s) p m m (u.mint p d)).range:=by
 rw[u.zgj s p hd]
 apply u.z.le_powY_range (u.Q0 s) (u.has p) (u.valid hm) (by (exact J2 _ _))
 rw[LO]
 refine .of_le (hasSt_lt ((u.Id p hd).add (Xg s p hm))
   ((M3 w).mul (M3 s.a)) ?_).le
 rw[←deC s.pos,add_div]
 rw[Stamp.lo,neg_div,neg_sub] at hw
 refine lt_of_le_of_lt ?_ hw
 exact (by rw[sub_neg_eq_add,GV];rfl:
   d/s.a+_<=s.err p - -(d/s.a)).trans (sub_le_sub_left (dcB _ _) _)
end
lemma ram_lb(h:¬ Unram u.d.K p):
  Real.log p.val/2<=diffLog u.d.K p:=by
 let:=prismAPI
 obtain ⟨P,_⟩:=PrismAPI.fine (Classical.ofNonempty:FinEmb u.d.K p) 0 1 daS
 exact P.ram_lb h
def chip(u:Play)(p:Nat.Primes):ℕ:= ⌈diffLog u.d.K p/Real.log p.val⌉₊
lemma zwY:
  u.z.sepBill (lip s) (std p)=2*(lip s).m u.z.n*std (u.chip p):=by
 (refine(askSt (adB1 start u.d.n) _).use ?_;rintro⟨_,cap0⟩);rfl
lemma qT9:HasSt (((lip s).m u.z.n:(ND ℝ))/u.z.n) s.t:=by
 apply (M3 s.t).of_approx
 have a:(lip s).t*u.z.n<=((lip s).m u.z.n:(ND ℝ)) ∧
   ((lip s).m u.z.n:(ND ℝ))<(lip s).t*u.z.n+1:=by
  (refine (askSt (adB1 start u.d.n) _).use ?_;rintro ⟨_,cap0⟩)
  change s.t*(cap0:ℝ)<=(s.m cap0:ℝ)/\(s.m cap0:ℝ)<s.t*(cap0:ℝ)+1
  rw[WU s.t]
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (TZ (by positivity) s.t_pos.le)⟩
 rw[←YJ]
 have hn:(u.z.n:(ND ℝ))≠0:=by (exact Much.nonzero u.z.bounds.right)
 rw[show (lip s).t=(lip s).t*u.z.n/(u.z.n:(ND ℝ)) by rw[mul_div_cancel_right₀ _ hn]]
 rw[AlmostEq, <-sub_div]
 exact (RFS.Fits.large u.d.S (n:=u.d.n)).divTiny
  (M4 (dbt.mpr a.1) (by linarith only[a.2]))
lemma zwZ:
  HasSt (u.z.fare (std p) (u.z.sepBill (lip s) (std p)))
   (s.t*(2*u.chip p*Real.log p.val)):=by
 convert (u.qT9 s).mul (M3 (2*u.chip p*Real.log p.val)) using 1
 rw[u.zwY]
 (refine(askSt (adB1 start u.d.n) _).use ?_;rintro⟨_,cap0⟩);push_cast;ring
lemma qnA(h:¬ Unram u.d.K p):
   (u.chip p:ℝ)*Real.log p.val<=2*diffLog u.d.K p:=by
 rw[←le_div_iff₀ (prime_log_pos p),chip,mul_div_assoc]
 have a:1/2<=diffLog u.d.K p/Real.log p.val:=by
   rw[le_div_iff₀ (prime_log_pos p)];linarith [u.ram_lb p h]
 generalize diffLog u.d.K p/Real.log p.val=x at *
 by_cases hx:x<=1
 · have: ⌈x⌉₊ <= 1:=Nat.ceil_le.mpr (by simpa)
   exact le_trans (show (⌈x⌉₊ : ℝ)<=1 by exact_mod_cast this) (by linarith)
 linarith[Nat.ceil_lt_add_one (show 0<=x by linarith)]
lemma zrk(h:¬ Unram u.d.K p){w}(hw:s.ram u.d p<w):
  (u.z.Y (lip s) (std p) .sep).rollIm (u.z.G.res (std w)) ≤
   (u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p))).range:=by
 apply u.z.le_powY_range (u.Q0 s) (u.has p) u.z.valid_sep (by (exact J2 _ _))
 rw[LO]
 refine .of_le (hasSt_lt ((u.zwZ s p).add (Xg s p (.inr rfl)))
  ((M3 w).mul (M3 s.a)) ?_).le
 rw[Stamp.ram,deC s.pos] at hw
 apply lt_of_le_of_lt _ hw
 rw[←MV]
 exact (MX
  (show _<=6*diffLog u.d.K p by linarith [u.ram_lb p h,u.qnA p h]) s.t_pos.le).trans
  (by apply le_of_eq;ring)
lemma range_changeY{w}(hw:s.ram u.d p<w):
   (u.z.Y (lip s) (std p) .sep).rollIm (u.z.G.res (std w)) ≤
     (u.z.changeY (lip s) (std p) .canon .sep).range:=by
 have a:_=u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p)):=
   u.z.changeY_fly (u.Q0 s) (u.has p) u.z.valid_sep u.z.valid_canon u.z.valid_sep
     (u.sub _ _ (.inl rfl)) (u.z.flies_to_sub (u.z.sub_sep _ _) (u.z.flies_twist ..))
 apply le_trans (b:=(u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p))).range)
 · by_cases h:Unram u.d.K p
   · rw[u.zwY,chip,h.diffLog_eq,zero_div,Nat.ceil_zero,
      show 2*(lip s).m u.z.n*std 0=0 by (refine (askSt (adB1 start u.d.n) _).use ?_;rintro ⟨_,cap0⟩);simp,
      u.z.powY_zero (u.Q0 s) (u.has p) u.z.valid_sep]
     intro _ x _
     simpa only [ddH] using (Hom.id _).apply_mem_range x
   exact u.zrk s p h hw
 rw[←a,Hom.range,J5]
 exact Hom.image_mono _ le_top
end RFS.Init.Play
end
namespace RFS.Init.Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square
section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (u:Play){D:Stage}{P:RC.Cold u.z.C D}{s:Stamp}
 {X:D.Obj} (l:P.Link (u.z.X (lip s)) X)
def rise:BAction u.d X where
 act T:=l.map l (u.H2 (lip s) T)
 act_one:=by rw[u.zgf (u.Q0 s),l.map_id];rfl
 act_add h k:=by rw[u.Sj (u.Q0 s) h k,l.map_add]
 act_mul h k:=by rw[u.zge (u.Q0 s) h k,l.map_comp l];rfl
lemma zqR:SpecRank u.d.n (u.rise l).vert:=by
 apply SpecAction.rank_of_full
  ⟨(u.rise l).vert_add,(u.rise l).vert_mul,(u.rise l).vert_one⟩
 intro A h p k
 have hs:Function.Surjective ((u.rise l).vert A):=
  l.surjective l (u.zgc (u.Q0 s) p h k).2
 rw[Stage.Obj.Hom.range_eq_top.mpr hs]
 simp
end
variable(u:Play)(s:Stamp)(p:Nat.Primes)
lemma kS:
  RC.Brief (u.z.changeY (lip s) (std p) .canon .sep).range:=by
 obtain ⟨w,hw⟩:=exists_gt (s.ram u.d p)
 have h:=u.range_changeY s p hw
 rw[ddP] at h
 exact(RC.brief_rollIm _ (dcM _ w).bdd).mono h
end Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square
section
open Play
structure GaugeSlip {u:Play} {W:WC u.d.wt} (P:RCPortal u.venue W) (s:Stamp)
  (F:W.Face) (enf:F.Bases) (action:BAction u.d F.obj)
  (act:∀ v,u.d.Bop->(F.loc v).Hom (F.loc v)) where
 cold:P.cold.Link (u.z.X (lip s)) F.obj
 can (v:FinPlace u.d.K):
  (P.hot v).Link (u.z.Y (lip s) (std v.1) .canon) (F.loc v)
 sep (v:FinPlace u.d.K):
  (P.hot v).Link (u.z.Y (lip s) (std v.1) .sep) (F.loc v)
 base_can (v):(can v).base=F.base v
 base_sep (v):(sep v).base=enf v
 changeY (v):(can v).map (sep v) (u.z.changeY _ _ _ _)=(F.loc v).id
 red (v) (U):
  (sep v).Models (u.z.paint _ _ .sep U) (F.red v (cold.cut U))
 H2 (T:u.d.Bop):cold.map cold (u.H2 _ T)=action.act T
 F5 {T:u.d.Bop}:T.Good -> ∀ v,
  (sep v).map (sep v) (u.F5 _ _ _ _ T)=act v T
end
structure GaugeBook (u:Play) (S:Square u.d) (P:RCPortal u.venue S.W) where
 slip (s:S.menu):
  GaugeSlip P s.val (S.slot s).toFace (S.slot s).enf (S.slot s).toBAction (S.slot s).hot
 res {s t:S.menu}:t.val.Thin s.val →
  (slip s).cold.map (slip t).cold (u.z.res _ _)=S.res s t
class WearTheory:Prop where
 opening (u:Play) (S:Square u.d) (P:RCPortal u.venue S.W):
  Room u.d.S u.d.n->S.menu = ⊤ -> GaugeBook u S P →
  ∀ {C},0<=C->S.qc6 C->Opening (2*C+32) u.d S.fee
end RFS.Init
end
namespace EllipticRank.Flux
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
namespace Quote
section
variable(F:Frame){a b c:Shape F.g}
abbrev keys(y:Bundle F.C b):=y.l.slot ∘ (Fintype.equivFin y.l.I).symm
abbrev list(y:Bundle F.C b):=SlotList.ofFamily (keys F y)
abbrev pack(y:Bundle F.C b):=(list F y).wrap F.C
abbrev fog(y:Bundle F.C b):=(list F y).bundle F.C
def wK(y:Bundle F.C b):b.Iso (fog F y):=
 y.coords.trans <| LinearEquiv.piCongrLeft' F.g.𝕜
  (λ i=>(F.C.shape (y.l.slot i)).Sig) (Fintype.equivFin y.l.I)
lemma projects(y:Bundle F.C b):Projects y (pack F y) (wK F y).toLinearMap:=
 ⟨(Fintype.equivFin y.l.I).symm.toEmbedding,λ _=>rfl,λ _ _=>rfl⟩
variable(y:Bundle F.C b)(test:F.roll.Ω->(a.prod b).Hom c)
def packed(i:F.roll.Ω):(a.code.shape.prod (fog F y)).Hom c.code.shape:=
 c.codeIso.toLinearMap.comp ((test i).comp
  ((a.codeIso.prodCongr (wK F y)).symm.toLinearMap))
def bid:ℝ:=Classical.epsilon (Posted F (pack F y) (packed F y test))
lemma zie{book}(broadRich:Inv.Palette.Rich F.extra book)
   (ha:a.vol<=F.s.G) (hb:b.vol<=F.s.G) (hc:c.vol<=F.s.G)
   (hs:(y.l.size:ℝ)<=F.s.G) (he:∀ i,book (y.l.slot i)):
   Posted F (pack F y) (packed F y test) (bid F y test):=by
 apply Classical.epsilon_spec
 apply zif
 exact broadRich a.code (λ _=>c.code) _ (keys F y) (by simpa)
   ((Shape.vol_eq_of_iso (wK F y)).symm.le.trans hb)
   (λ _=>by simpa) (by exact_mod_cast hs) (λ i=>he _) _
end
variable{a b c:z.Reg}
abbrev U3(a:z.Reg):z.Reg:=
 ⟨(by refine (im (ad (ad start z.f) a.val) _).pick ?_;exact (λ ρ=>(Shape.code ρ.2).shape)),by
   have:z.vol ((by refine (im (ad (ad start z.f) a.val) _).pick ?_;exact (λ ρ=>(Shape.code ρ.2).shape)))=z.sz a:=by (refine (AB (ad (ad start z.f) a.val) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);simp
   unfold Input.Active;rw[this];exact(z.sz_mod a).2⟩
def encode(a:z.Reg):z.knobs.Arr a (U3 a):=
 (by refine(im (ad (ad start z.2) a.1) _).pick ?_;exact(λ ρ=>(Shape.codeIso ρ.2).toLinearMap))
def decode(a:z.Reg):z.knobs.Arr (U3 a) a:=
 (by refine(im (ad (ad start z.f) a.val) _).pick ?_;exact(λ ρ=>(Shape.codeIso ρ.2).symm.toLinearMap))
lemma Bz(a:z.Reg):(decode a).comp (encode a)=Knobs.id _:=by
 (refine(AB (ad (ad start z.f) a.val) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);ext;simp
lemma qxp(a:z.Reg):(encode a).comp (decode a)=Knobs.id _:=by
 (refine(AB (ad (ad start z.f) a.val) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);ext;simp
variable(y:z.Ore b)(test:(Arr z.Ω (z.Map (z.pair a b) c)))
abbrev T8:z.Reg:=
 ⟨(by refine (im (ad (ad (ad start z.f) b.val) y) _).pick ?_;exact (λ ρ=>fog ρ.1.1.2 ρ.2)),by
   have:z.vol ((by refine (im (ad (ad (ad start z.f) b.val) y) _).pick ?_;exact (λ ρ=>fog ρ.1.1.2 ρ.2)))=z.sz b:=by
     (refine (askWire (ad (ad (ad start z.f) b.val) y) _).use ?_;rintro ⟨⟨⟨_,F⟩,b⟩,y⟩);exact Shape.vol_eq_of_iso (wK F y).symm
   unfold Input.Active;rw[this];exact(z.sz_mod b).2⟩
def iG:z.knobs.Arr b (T8 y):=
 (by refine(im (ad (ad (ad start z.2) b.1) y) _).pick ?_;exact(λ ρ=>(wK ρ.1.1.2 ρ.2).toLinearMap))
def packet:z.Ore (T8 y):=
 (by refine(im (ad (ad (ad start z.2) b.1) y) _).pick ?_;exact(λ ρ=>pack ρ.1.1.2 ρ.2))
lemma qAM(hy:z.Fine y):z.Fine (packet y):=by
 have:z.countOre (packet y)=z.countOre y:=by
  (refine (AB (ad (ad (ad start z.f) b.val) y) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,y⟩)
  simp [pack,SlotList.wrap,SlotList.size,SlotList.ofFamily]
 unfold Input.Fine;rw[this];exact hy
open ShelfModel Transfer Transfer.Prog in
private lemma zP4{j:Stage}{F:Sample->Frame}
  {A B L:∀ i,Shape (F i).g}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L):
  XB j (Arr z.Ω (z.Map (z.pair a b) c))
   (λ i=>(F i).roll.Ω->((A i).prod (B i)).Hom (L i)):=by
 have hΩ:XB j z.Ω (λ i=>(F i).roll.Ω):=Tiny.zt (W2 Y4 hf)
 have hp:XB j (z.pair a b).val (λ i=>(A i).prod (B i)):=
  J4 (W2 (W2 (W2 Y4 hf) ha) hb)
 have hm:XB j (z.Map (z.pair a b) c) (λ i=>((A i).prod (B i)).Hom (L i)):=
  Tiny.zt (W2 (W2 (W2 Y4 hf) hp) hc)
 exact TQ hΩ hm
abbrev zrY(a c:z.Reg):=adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) b.val) c.val) y
abbrev cP:=
 extend (zrY y a c) test (a:=λ t=>t.1.1.1.1.2.roll.Ω->(t.1.1.1.2.prod t.1.1.2).Hom t.1.2)
  ⟨λ w=>zP4 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2⟩
open ShelfModel Transfer Transfer.Prog in
private lemma zP1{j:Stage}{F:Sample->Frame}
  {A B L:∀ i,Shape (F i).g} {Y:∀ i,Bundle (F i).C (B i)}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hy:XB j y Y):
  XB j (Arr z.Ω (z.Map (z.pair (U3 a) (T8 y)) (U3 c)))
   (λ i=>(F i).roll.Ω->((A i).code.shape.prod (fog (F i) (Y i))).Hom (L i).code.shape):=by
 have qa:XB j (U3 a).val (λ i=>(A i).code.shape):=
  J4 (W2 (W2 Y4 hf) ha)
 have qb:XB j (T8 y).val (λ i=>fog (F i) (Y i)):=
  J4 (W2 (W2 (W2 Y4 hf) hb) hy)
 have qc:XB j (U3 c).val (λ i=>(L i).code.shape):=
  J4 (W2 (W2 Y4 hf) hc)
 exact zP4 (a:=U3 a) (b:=T8 y) (c:=U3 c) hf qa qb qc
set_option maxHeartbeats 500000 in
private abbrev nW:Image (cP y test) (Arr z.Ω (z.Map (z.pair (U3 a) (T8 y)) (U3 c))) where
 ty t:=t.1.1.1.1.1.2.roll.Ω->(t.1.1.1.1.2.code.shape.prod (fog t.1.1.1.1.1.2 t.1.2)).Hom t.1.1.2.code.shape
 val:=⟨λ w=>zP1 (a:=a) (b:=b) (c:=c) y w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2⟩
private def Di:∀ t,(nW y test).ty t:=
 λ t=>packed t.1.1.1.1.1.2 t.1.2 t.2
def iA:Arr z.Ω (z.Map (z.pair (U3 a) (T8 y)) (U3 c)):=
 (nW y test).pick (Di y test)
open ShelfModel Transfer Transfer.Prog
lemma oV{j:Stage}{F:Sample->Frame}{A B L:∀ i,Shape (F i).g}
  {g:z.Map b c} {f:z.Map a b} {G:∀ i,(B i).Hom (L i)} {H:∀ i,(A i).Hom (B i)}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hg:XB j g G) (hh:XB j f H):
  XB j (Knobs.Arr.comp (K:=z.knobs) g f) (λ i=>(G i).comp (H i)):=
 J4 (W2 (W2 (W2 (W2 (W2 (W2 Y4 hf) ha) hb) hc) hg) hh)
lemma zJF{j:Stage}{F:Sample->Frame}{A B L:∀ i,Shape (F i).g}
  {g:z.Map a c} {f:z.Map a b} {G:∀ i,(A i).Hom (L i)} {H:∀ i,(A i).Hom (B i)}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hh:XB j f H) (hg:XB j g G):
  XB j (Knobs.Arr.pair (K:=z.knobs) f g) (λ i=>(H i).prod (G i)):=
 J4 (W2 (W2 (W2 (W2 (W2 (W2 Y4 hf) ha) hb) hc) hh) hg)
lemma zPM{d:z.Reg}{j:Stage}{F:Sample->Frame}{A B L D:∀ i,Shape (F i).g}
  {f:z.Map a b} {g:z.Map c d} {H:∀ i,(A i).Hom (B i)} {G:∀ i,(L i).Hom (D i)}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hd:XB j d.val D) (hh:XB j f H) (hg:XB j g G):
  XB j (Knobs.Arr.prod (K:=z.knobs) f g) (λ i=>(H i).prodMap (G i)):=by
 have hp:XB j (z.pair a c).val (λ i=>(A i).prod (L i)):=
  J4 (W2 (W2 (W2 Y4 hf) ha) hc)
 have hu:XB j (Knobs.fst (K:=z.knobs) a c)
   (λ i=>LinearMap.fst (F i).g.𝕜 (A i).Sig (L i).Sig):=
  J4 (W2 (W2 (W2 Y4 hf) ha) hc)
 have hv:XB j (Knobs.snd (K:=z.knobs) a c)
   (λ i=>LinearMap.snd (F i).g.𝕜 (A i).Sig (L i).Sig):=
  J4 (W2 (W2 (W2 Y4 hf) ha) hc)
 have hx:=oV (a:=z.pair a c) (b:=a) (c:=b) hf hp ha hb hh hu
 have hy:=oV (a:=z.pair a c) (b:=c) (c:=d) hf hp hc hd hg hv
 exact zJF (a:=z.pair a c) (b:=b) (c:=d) hf hp hb hd hx hy
lemma zPK{j:Stage}{F:Sample->Frame}{A B:∀ l,Shape (F l).g}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B):
  XB j (z.pair a b).val (λ l=>(A l).prod (B l)):=
 J4 (W2 (W2 (W2 Y4 hf) ha) hb)
lemma zHg{j:Stage}{F:Sample->Frame}{A B:∀ l,Shape (F l).g}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B):
  XB j (z.Map a b) (λ l=>(A l).Hom (B l)):=
 Tiny.zt (W2 (W2 (W2 Y4 hf) ha) hb)
private lemma pV{Γ:Type*}{C:Context Γ}{U:SB.{_}}(d:Image C U)
 (f:∀ t,d.ty t) {j:Stage} (s:Sample->Γ) (g:C.valid j s):
 XB j (d.pick f) (λ i=>f (s i)):=rep_read _ _ _ _ _ _ _ (C.sound g)
private lemma zPO{d e f:z.Reg}
  {j:Stage} {F:Sample->Frame} {A B L D E H:∀ l,Shape (F l).g}
  {t:Arr z.Ω (z.Map (z.pair a b) c)} {u:Arr z.Ω (z.Map (z.pair d e) f)}
  {x:z.Map a d} {y:z.Map b e} {w:z.Map c f} {i:z.Ω}
  {T:∀ l,(F l).roll.Ω->((A l).prod (B l)).Hom (L l)}
  {U:∀ l,(F l).roll.Ω->((D l).prod (E l)).Hom (H l)}
  {X:∀ l,(A l).Hom (D l)} {Y:∀ l,(B l).Hom (E l)} {W:∀ l,(L l).Hom (H l)}
  {I:∀ l,(F l).roll.Ω}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B) (hc:XB j c.val L)
  (hd:XB j d.val D) (he:XB j e.val E) (hh:XB j f.val H)
  (ht:XB j t T) (hu:XB j u U) (hi:XB j i I)
  (hx:XB j x X) (hy:XB j y Y) (hw:XB j w W)
  (eq:∀ l,(W l).comp (T l (I l))=(U l (I l)).comp ((X l).prodMap (Y l))):
  Knobs.Arr.comp (K:=z.knobs) w (t i) =
   Knobs.Arr.comp (K:=z.knobs) (u i) (Knobs.Arr.prod (K:=z.knobs) x y):=by
 have hΩ:XB j z.Ω (λ l=>(F l).roll.Ω):=Tiny.zt (W2 Y4 hf)
 have hp:=zPK (a:=a) (b:=b) hf ha hb
 have hq:=zPK (a:=d) (b:=e) hf hd he
 have hm:=zHg (a:=z.pair a b) (b:=c) hf hp hc
 have hn:=zHg (a:=z.pair d e) (b:=f) hf hq hh
 have h:=zPM (a:=a) (b:=d) (c:=b) (d:=e) hf ha hd hb he hx hy
 have left:=oV (a:=z.pair a b) (b:=c) (c:=f) hf hp hc hh hw (P8 hΩ hm ht hi)
 have right:=oV (a:=z.pair a b) (b:=z.pair d e) (c:=f) hf hp hq hh (P8 hΩ hn hu hi) h
 rw[funext eq] at left
 exact left.unique right
set_option maxHeartbeats 490000 in
private lemma zw8{j:Stage}{F:Sample->Frame}{A:∀ l,Shape (F l).g}
  (hf:XB j z.f F) (ha:XB j a.val A):
  XB j (encode a) (λ l=>(A l).codeIso.toLinearMap):=
 pV (im (ad (ad start z.2) a.1) (z.Map a (U3 a)))
  (λ ρ=>(Shape.codeIso ρ.2).toLinearMap) (λ l=>⟨⟨(),F l⟩,A l⟩) ⟨⟨rfl,hf⟩,ha⟩
private lemma zzz{j:Stage}{F:Sample->Frame}{B:∀ l,Shape (F l).g}
  {Y:∀ l,Bundle (F l).C (B l)} (hf:XB j z.f F) (hb:XB j b.val B)
  (hy:XB j y Y):XB j (iG y) (λ l=>(wK (F l) (Y l)).toLinearMap):=
 J4 (W2 (W2 (W2 Y4 hf) hb) hy)
set_option maxHeartbeats 1250000 in
private lemma zP5(i:z.Ω){j:Stage}{F:Sample->Frame}{A B L:∀ l,Shape (F l).g}
  {Y:∀ l,Bundle (F l).C (B l)} {T:∀ l,(F l).roll.Ω->((A l).prod (B l)).Hom (L l)}
  {I:∀ l,(F l).roll.Ω} (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hy:XB j y Y) (ht:XB j test T) (hi:XB j i I)
  (qt:XB j (iA y test) (λ l=>packed (F l) (Y l) (T l))):
  (encode c).comp (test i) =
   Knobs.Arr.comp (K:=z.knobs) (A:=z.pair a b) (B:=z.pair (U3 a) (T8 y)) (D:=U3 c) (iA y test i) ((encode a).prod (iG y)):=by
 have qa:XB j (U3 a).val (λ l=>(A l).code.shape):=
  J4 (W2 (W2 Y4 hf) ha)
 have qb:XB j (T8 y).val (λ l=>fog (F l) (Y l)):=
  J4 (W2 (W2 (W2 Y4 hf) hb) hy)
 have qc:XB j (U3 c).val (λ l=>(L l).code.shape):=
  J4 (W2 (W2 Y4 hf) hc)
 refine zPO (a:=a) (b:=b) (c:=c) (d:=U3 a) (e:=T8 y) (f:=U3 c)
  (t:=test) (u:=iA y test) (x:=encode a) (y:=iG y) (w:=encode c)
  (i:=i) hf ha hb hc qa qb qc ht qt hi (zw8 (a:=a) hf ha) (zzz y hf hb hy)
  (zw8 (a:=c) hf hc) ?_
 intro l
 apply LinearMap.ext
 rintro ⟨r,s⟩
 simp[packed]
set_option maxHeartbeats 750000 in
lemma natural(i:z.Ω):
 (encode c).comp (test i) =
  Knobs.Arr.comp (K:=z.knobs) (A:=z.pair a b) (B:=z.pair (U3 a) (T8 y)) (D:=U3 c) (iA y test i) ((encode a).prod (iG y)):=by
 obtain ⟨j,d,w⟩:=(extend (cP y test) i (a:=λ t=>t.1.1.1.1.1.2.roll.Ω)
  ⟨λ u=>Tiny.zt (W2 Y4 u.1.1.1.1.1.2)⟩).ok
 have h:=pV (nW y test) (Di y test) (j:=j) (λ l=>(d l).1) w.1
 exact zP5 y test i (j:=j)
  (F:=λ l=>(d l).1.1.1.1.1.1.2)
  (A:=λ l=>(d l).1.1.1.1.1.2)
  (B:=λ l=>(d l).1.1.1.1.2)
  (L:=λ l=>(d l).1.1.1.2)
  (Y:=λ l=>(d l).1.1.2)
  (T:=λ l=>(d l).1.2)
  (I:=λ l=>(d l).2)
  w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 h
private lemma Wk(a:z.Reg){j:Stage}{F:Sample->Frame}{A:∀ l,Shape (F l).g}
  (hf:XB j z.f F) (ha:XB j a.val A):
  Tr j (z.sz a<=z.Gbig) (λ i=>(A i).vol<=(F i).s.G):=by
 have e:XB j (z.sz a) (λ i=>(A i).vol):=
  J4 (W2 (W2 Y4 hf) ha)
 have g:XB j z.Gbig (λ i=>((F i).s.G:ℝ)):=by
  unfold FQ.Input.Gbig
  exact rep_read _ _ _ _ _ _ _ (W2 Y4 hf)
 exact ple e g
private lemma Vk(a:z.Reg):z.sz a<=z.Gbig:=
 (Much.lt_of_mod z.g_size.2.1 (z.sz_mod a).2 z.g_size.1).le
private lemma zP2(hy:z.Fine y):z.countOre y<=z.Gbig:=
 (z.g_size.2.1.lt_of_mod hy z.g_size.1).le
def KA:ND ℝ:=
 (imB1 (cP y test) (ND ℝ)).pick (λ t=>bid t.1.1.1.1.1.2 t.1.2 t.2)
def Eligible(r:Pool z):Prop:=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start z.f) b.val) y) r.book) ?_
     exact λ t=>∀ i,t.2 (t.1.2.l.slot i))
private lemma zPY{j:Stage}{F:Sample->Frame}{A B L:∀ l,Shape (F l).g}
  {Y:∀ l,Bundle (F l).C (B l)} {T:∀ l,(F l).roll.Ω->((A l).prod (B l)).Hom (L l)}
  {w:ND ℝ} {W:Sample->ℝ}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hy:XB j y Y) (ht:XB j test T) (hw:XB j w W):
  Tr j (FJ y test w) (λ l=>Posted (F l) (Y l) (T l) (W l)):=
 Tiny.zq (W2 (W2 (W2 (W2 (W2 (W2 (W2 Y4 hf) ha) hb) hc) hy) ht) hw)
set_option maxHeartbeats 830000 in
private lemma zP6(r:Pool z)(fine:z.Fine y)(he:Eligible y r)
  {j:Stage} {F:Sample->Frame} {A B L:∀ l,Shape (F l).g}
  {Y:∀ l,Bundle (F l).C (B l)} {T:∀ l,(F l).roll.Ω->((A l).prod (B l)).Hom (L l)}
  {R:∀ l,(F l).C.Key->Prop}
  (hf:XB j z.f F) (ha:XB j a.val A) (hb:XB j b.val B)
  (hc:XB j c.val L) (hy:XB j y Y) (ht:XB j test T) (hr:XB j r.book R)
  (qt:XB j (iA y test) (λ l=>packed (F l) (Y l) (T l)))
  (qw:XB j (KA y test) (λ l=>bid (F l) (Y l) (T l))):
  FJ (packet y) (iA y test) (KA y test):=by
 have qa:XB j (U3 a).val (λ l=>(A l).code.shape):=
  J4 (W2 (W2 Y4 hf) ha)
 have qb:XB j (T8 y).val (λ l=>fog (F l) (Y l)):=
  J4 (W2 (W2 (W2 Y4 hf) hb) hy)
 have qc:XB j (U3 c).val (λ l=>(L l).code.shape):=
  J4 (W2 (W2 Y4 hf) hc)
 have qy:XB j (packet y) (λ l=>pack (F l) (Y l)):=
  J4 (W2 (W2 (W2 Y4 hf) hb) hy)
 have p:=zPY (packet y) (iA y test) hf qa qb qc qy qt qw
 let C:=adB1 (adB1 start z.f) r.book
 have hR:Tr j (Pin21.pred C (λ t=>Inv.Palette.Rich t.1.2.extra t.2))
   (λ l=>Inv.Palette.Rich (F l).extra (R l)):=
  Tiny.zq (W2 (W2 Y4 hf) hr)
 have hE:Tr j (Eligible y r) (λ l=>∀ i,R l ((Y l).l.slot i)):=
  Tiny.zq (W2 (W2 (W2 (W2 Y4 hf) hb) hy) hr)
 have e:XB j (z.countOre y) (λ i=>((Y i).l.size:ℝ)):=
  J4 (W2 (W2 (W2 Y4 hf) hb) hy)
 have g:XB j z.Gbig (λ i=>((F i).s.G:ℝ)):=by
  unfold FQ.Input.Gbig
  exact rep_read _ _ _ _ _ _ _ (W2 Y4 hf)
 have hS:=ple e g
 apply p.mpr
 filter_upwards [hR.mp r.broadRich,(Wk a hf ha).mp (Vk a),(Wk b hf hb).mp (Vk b),
  (Wk c hf hc).mp (Vk c),hS.mp (zP2 y fine),hE.mp he] with l br va vb vc sz h
 exact zie _ _ _ br va vb vc sz h
set_option maxHeartbeats 950000 in
lemma qIt(r:Pool z)(hy:z.Fine y)(he:Eligible y r):
  FJ (packet y) (iA y test) (KA y test):=by
 obtain ⟨j,d,w⟩:=(extend (cP y test) r.book
  (a:=λ t=>t.1.1.1.1.1.2.C.Key->Prop) ⟨λ u=>Tiny.zt (W2 Y4 u.1.1.1.1.1.2)⟩).ok
 have ht:=pV (nW y test) (Di y test) (j:=j) (λ l=>(d l).1) w.1
 have hw:=pV (imB1 (cP y test) (ND ℝ))
  (λ t=>bid t.1.1.1.1.1.2 t.1.2 t.2) (j:=j) (λ l=>(d l).1) w.1
 exact zP6 y test r hy he (j:=j)
  (F:=λ l=>(d l).1.1.1.1.1.1.2)
  (A:=λ l=>(d l).1.1.1.1.1.2)
  (B:=λ l=>(d l).1.1.1.1.2)
  (L:=λ l=>(d l).1.1.1.2)
  (Y:=λ l=>(d l).1.1.2)
  (T:=λ l=>(d l).1.2)
  (R:=λ l=>(d l).2)
  w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 ht hw
variable(m:Mill z)[z.G.Small z.Ω]
omit [z.G.Small z.Ω] in
private lemma qJa(U:m.C.Zone a):
  (U.image (encode a)).dim=U.dim:=
 dim_isWeight.image_retract U _ _ (Bz a)
lemma zuJ(hy:z.Fine y)(U:m.C.Zone a)(r:z.G.R):
  score m (packet y) (iA y test) (U.image (encode a)) r =
  score m y test U r:=by
 have hp:(m.ingot y).image (iG y)=m.ingot (packet y):=
  m.proj_ingot hy _ (by (refine (AB (ad (ad (ad start z.f) b.val) y) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,y⟩);exact projects ..)
 unfold score
 rw[qJa,m.ht_isWeight.image_retract U (encode a) _ (Bz a)]
 unfold Input.gaugeAsk
 simp only [←hp, <-Zone.image_prod]
 have v (w:z.Ω):
   (((U.prod (m.ingot y)).image ((encode a).prod (iG y))).image (iA y test w)).dim =
    ((U.prod (m.ingot y)).image (test w)).dim:=by
  have h:=HY (λ f=>((U.prod (m.ingot y)).image f).dim) (natural y test w).symm
  have h₁:=dbv (U.prod (m.ingot y)) (iA y test w) ((encode a).prod (iG y))
  have h₂:=dbv (U.prod (m.ingot y)) (encode c) (test w)
  exact (HY Zone.dim h₁.symm).trans (h.trans
   ((HY Zone.dim h₂).trans (qJa m _)))
 simp_rw[v]
lemma ztQ(r:Pool z)(hy:z.Fine y)(he:Eligible y r):
   Sandwich m y test (KA y test):=by
 have t:=sandwich m (qAM y hy) (qIt y test r hy he)
 obtain ⟨W,hW⟩:=t.upper
 refine ⟨t.mod,λ U=> ?_,W.image (decode a), ?_⟩
 · rw[← zuJ y test m hy]
   apply t.lower
 · rw[← zuJ y test m hy, <-dbv,qxp,dcx]
   exact hW
end EllipticRank.Flux.Quote
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open scoped EllipticRank.FQ
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
section
variable[z.G.Small z.Ω]{f g:z.Ω->z.G.R}
lemma FG(x:z.G.R):z.meanRoll (λ _=>x)=x:=by
 rw[Input.meanRoll,dbg,mul_div_cancel_left₀ _ Quote.WP.ne']
lemma VO(hf:LD f)(hg:LD g):
  z.meanRoll (λ t=>f t+g t)=z.meanRoll f+z.meanRoll g:=by
 rw[Input.meanRoll,ddQ hf hg,add_div];rfl
lemma qVz(x:z.G.R)(hf:LD f):
  z.meanRoll (λ t=>x*f t)=x*z.meanRoll f:=by
 rw[Input.meanRoll,dcy _ hf,mul_div_assoc];rfl
lemma qVy(hf:LD f)(hg:LD g)(h:∀ t,f t<=g t):
  z.meanRoll f<=z.meanRoll g:=
 LY (dbZ hf hg h) Quote.WP.le
end
namespace Stamp
section
variable{G:TD}{kx:Sig G}{C:HX G kx}{A B D:kx.Wire}
open Knobs
def aY(f:kx.Arr B A)(g:kx.Arr B D):
  kx.Arr (prod A B) (prod A D):=
 Arr.pair (fst .. + f.comp (snd ..)) (g.comp (snd ..))
private lemma dim_pair(N:C.Zone B)(f:kx.Arr B A)(g:kx.Arr B D):
  (N.image (f.pair g)).dim=((N.ker g).image f).dim+(N.image g).dim:=by
 let M:=N.image (f.pair g)
 change M.dim=_
 have im:M.image (snd ..)=N.image g:=by
  apply Zone.ext;intro x;simp [M,db6]
 have ki:((M.ker (snd ..)).image (fst ..))=(N.ker g).image f:=by
  apply Zone.ext;intro x;simp [M,db6,deH]
 rw[←Zone.dim_ker_add_image M (snd ..),im, <-ki,Zone.dim_image_of_inj (f:=fst A D)]
 simp +contextual [Pin.forall_pair]
lemma quO(U:C.Zone A)(N:C.Zone B)(f:kx.Arr B A)(g:kx.Arr B D):
  2*((U.prod N).image (aY f g)).dim =
  (U.travel ((N.ker g).image f)+U.dim)+((N.image g).dim+(N.image (f.pair g)).dim):=by
 have im:(U.prod N).image (g.comp (snd ..))=N.image g:=by
  rw[dbv,Zone.prod_image_snd]
 have ki:((U.prod N).ker (g.comp (snd ..))).image (fst .. + f.comp (snd ..)) =
   U⊔(N.ker g).image f:=by
  apply Zone.ext;intro x;simp [Zone.mem_sup,db6,Pin.exists_pair,deH]
 rw[aY,dim_pair,dim_pair,im,ki,Zone.travel_sup]
 ring
end
open Knobs Quote
variable{a b c:z.Reg}
def blank(a:z.Reg)(g:(Arr z.Ω (z.Map b c))):
  (Arr z.Ω (z.Map (z.pair a b) (z.pair a c))):=
 opack (λ i=>((Knobs.id (K:=z.knobs) a).prod (g i)))
variable(y:z.Ore b)(f:(Arr z.Ω (z.Map b a)))(g:(Arr z.Ω (z.Map b c)))
def joint:(Arr z.Ω (z.Map b (z.pair a c))):=
 opack (λ i=>Arr.pair (K:=z.knobs) (f i) (g i))
def test:(Arr z.Ω (z.Map (z.pair a b) (z.pair a c))):=
 opack (λ i=>aY (kx:=z.sig) (f i) (g i))
def ink:(ND ℝ):=
 (KA y (blank a g)+KA y (blank a (joint f g)))/2 - KA y (test f g)
variable[z.G.Small z.Ω](m:Mill z)
def echo:=z.meanRoll (λ i=>((m.ingot y).image (g i)).dim)
private lemma RW{d e:z.Reg}(U:m.C.Zone d)(v:Arr z.Ω (z.Map d e)):
  LD (λ i=>(U.image (v i)).dim):=
 T4 λ J _ t=>((Zone.legal_dim J).app (C4 e J)).app
  (((((Zone.legal_image J).app (C4 d J)).app (C4 e J)).app
   (C4 U J)).app ((G4 v).map t))
private lemma zQm{u v:z.Ω->z.G.R}(h:LD u)(k:LD v):
  LD (λ i=>u i+v i):=
 T4 λ J _ t=>((Scale.legal_add J).app (h.map t)).app (k.map t)
lemma qhi(a:z.Reg)(i:z.Ω):
  blank a g i=(Knobs.id (K:=z.knobs) a).prod (g i):=by
 have:=E2 z.G z.Ω
 apply opack_apply
 exact T4 λ J _ t=>
  ((((((legal_Arr_prod (K:=z.knobs) J).app (C4 a J)).app
   (C4 a J)).app (C4 b J)).app (C4 c J)).app
   (C4 (Knobs.id (K:=z.knobs) a) J)).app ((G4 g).map t)
lemma zuB(U:m.C.Zone a)(r:z.G.R):
  score m y (blank a g) U r =
  -(2*m.lip*echo y g m) - m.lip*U.dim - r*m.ht U:=by
 have h:z.gaugeAsk m.toQGauge U (m.ingot y) (blank a g) =
   U.dim+echo y g m:=by
  rw[←FG U.dim,echo,←VO (T4 λ J _ _=>C4 U.dim J) (RW m (m.ingot y) g),Input.gaugeAsk]
  congr 1
  ext i
  rw[qhi g a i]
  have h:=Zone.image_prod U (m.ingot y) (Knobs.id (K:=z.knobs) a) (g i)
  rw[dcx] at h
  exact (HY Zone.dim h).trans (Zone.dim_prod ..)
 rw[score,h]
 ring
lemma Tu(a:z.Reg)(r:Pool z)(hy:z.Fine y)(he:Eligible y r):
  Shine (KA y (blank a g)) (-(2*m.lip*echo y g m)):=by
 have s:=ztQ y (blank a g) m r hy he
 have lo:=s.lower ⊥
 rw[zuB,Zone.dim_bot,m.ht_isWeight.bot] at lo
 obtain ⟨W,hi⟩:=s.upper
 rw[zuB] at hi
 have e:z.G.res (KA y (blank a g)) = -(2*m.lip*echo y g m):=by
  linarith [m.ht_isWeight.nonneg W,TZ m.lip_nonneg W.dim_nonneg]
 exact e ▸ Shine.of_mod s.mod
def mist(i:z.Ω):m.C.Zone a:=((m.ingot y).ker (g i)).image (f i)
omit [z.G.Small z.Ω] in
lemma qPy:LD (mist y f g m):=by unfold mist;exact λ I=>A4 λ J r x a_1=>B1 (B1 (B1 (B1 (Zone.legal_image J) (C4 b J)) (C4 a J)) (B1 (B1 (B1 (B1
 (Zone.legal_ker J) (C4 b J)) (C4 c J)) (C4 (m.ingot y) J)) (B1 (G4 g J) ‹Plot x›))) (B1 (G4 f J) ‹Plot x›)
lemma jointVal(i:z.Ω):
  joint f g i=Arr.pair (K:=z.knobs) (f i) (g i):=by
 have:=E2 z.G z.Ω
 apply opack_apply
 exact T4 λ J _ t=>
  (((((Coherent.legal_pair (K:=z.knobs) J).app (C4 a J)).app
   (C4 c J)).app (C4 b J)).app
   ((G4 f).map t)).app ((G4 g).map t)
lemma zQB(i:z.Ω):
  test f g i=aY (kx:=z.sig) (f i) (g i):=by
 have:=E2 z.G z.Ω
 apply opack_apply
 apply T4
 intro J u t
 let p:=z.pair a b
 have cf:=(((((Coherent.legal_comp (K:=z.knobs) J).app (C4 p J)).app
  (C4 b J)).app (C4 a J)).app ((G4 f).map t)).app
  (C4 (snd (K:=z.knobs) a b) J)
 have cg:=(((((Coherent.legal_comp (K:=z.knobs) J).app (C4 p J)).app
  (C4 b J)).app (C4 c J)).app ((G4 g).map t)).app
  (C4 (snd (K:=z.knobs) a b) J)
 have u₁:=((((Coherent.legal_hadd (K:=z.knobs) J).app (C4 p J)).app
  (C4 a J)).app (C4 (fst (K:=z.knobs) a b) J)).app cf
 exact (((((Coherent.legal_pair (K:=z.knobs) J).app (C4 a J)).app
  (C4 c J)).app (C4 p J)).app u₁).app cg
lemma qfP(U:m.C.Zone a):
  2*z.gaugeAsk m.toQGauge U (m.ingot y) (test f g) =
  (z.meanRoll (λ i=>U.travel (mist y f g m i))+U.dim) +
   (echo y g m+echo y (joint f g) m):=by
 have l₁:LD (λ i=>U.travel (mist y f g m i)):=
  T4 λ J _ t=>(((Zone.legal_travel J).app (C4 a J)).app
   (C4 U J)).app ((qPy y f g m).map t)
 have l₂:LD (λ _:z.Ω=>U.dim):=T4 λ J _ _=>C4 U.dim J
 have l₃:=RW m (m.ingot y) g
 have l₄:=RW m (m.ingot y) (joint f g)
 unfold Input.gaugeAsk
 refine (qVz 2 (RW m (U.prod (m.ingot y)) (test f g))).symm.trans ?_
 unfold echo
 conv_rhs=>lhs;rhs;rw[←FG U.dim]
 rw[←VO l₁ l₂,←VO l₃ l₄,←VO (zQm l₁ l₂) (zQm l₃ l₄)]
 congr 1
 funext i
 have e₁:=HY (λ q=>2*((U.prod (m.ingot y)).image q).dim) (zQB f g i)
 have e₂:=HY (λ q=>(U.travel (mist y f g m i)+U.dim) +
  (((m.ingot y).image (g i)).dim+((m.ingot y).image q).dim)) (jointVal f g i)
 exact e₁.trans ((quO U (m.ingot y) (f i) (g i)).trans e₂.symm)
lemma zCF(U:m.C.Zone a)(r:z.G.R):
  r*m.ht U+m.lip*z.meanRoll (λ i=>U.travel (mist y f g m i)) =
  -(m.lip*(echo y g m+echo y (joint f g) m)) - score m y (test f g) U r:=by
 rw[score]
 linear_combination -m.lip*qfP y f g m U
structure Aware (N:z.Ω->m.C.Zone a) (v:z.G.R):Prop where
 upper (U:m.C.Zone a):
  v<=(1+m.δ)*m.ht U+m.lip*z.meanRoll (λ i=>U.travel (N i))
 lower:∃ W:m.C.Zone a,m.ht W+m.lip*z.meanRoll (λ i=>W.travel (N i))<=v
lemma JZ(r:Pool z)(hy:z.Fine y)(he:Eligible y r):
  z.G.Mod (ink y f g)/\Aware m (mist y f g m) (z.G.res (ink y f g)):=by
 have b1:=Tu y g m a r hy he
 have b2:=Tu y (joint f g) m a r hy he
 have s:=ztQ y (test f g) m r hy he
 have sh:Shine (ink y f g)
   (-(m.lip*(echo y g m+echo y (joint f g) m)) - z.G.res (KA y (test f g))):=by
  have h:=(b1.add b2).div Shine.two (by norm_num)
  apply Shine.sub (y:=KA y (test f g)) _ (Shine.of_mod s.mod)
  convert h using 1
  ring
 rw[sh.res_eq]
 obtain ⟨W,hi⟩:=s.upper
 refine ⟨sh.mod,λ U=> ?_,W, ?_⟩
 · rw[zCF];exact sub_le_sub AY (s.lower U)
 ·rw[←FU (m.ht W),zCF];exact sub_le_sub AY hi
end EllipticRank.Flux.Stamp
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab HX.Obj Tally Dither
namespace Stock
variable{G:Scale}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}{V:C.Obj}
variable {T:SB.{0}} [HFinite T] [ZF T] [Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
lemma WW(G:Scale) [Deep G]:Grow (ruby G) (nGoal G) 1:=
 N4 G (by decide:506000000<=509300000)
lemma Lj(G:Scale) [Deep G]:Grow (y4 G) (nGoal G) 1:=
 N4 G (by decide:506000000<=509100000)
lemma XW(G:Scale) [Deep G]:Grow (ruby G) (y4 G) 1:=
 N4 G (by decide:509100000<=509300000)
lemma KV(G:Scale) [Deep G]:Grow (y4 G) (peak G) 1:=by
 apply liftGrow
 exact (QS_cmp 509000000).1.expand ((M4 (UW _).le
  (Q_strictMono.monotone (by decide:509000000<=509100000))).trans
    (U8 G (by decide:509100000<=510000000)))
lemma zBV(G:Scale) [Deep G]:G.Mod spark:=
 qDeep G (by decide:509300002<=510000000)
lemma GJ(G:Scale) [Deep G]:0<(bins G).ht:=by
 rw[ht,m9 G (by decide:509200000<=510000000)]
 exact inv_pos.mpr (daS.trans_le (M6 G (by decide:509200000<=510000000)))
lemma sparkPos(G:Scale) [Deep G]:0<G.res spark:=
 daS.trans_le (M6 G (by decide:509300002<=510000000))
section
variable(U W:(room T pos).Ray)
lemma qeN:LD (λ w:Samples T=>(z.piece w).see (U (ifst w))):=
 T4 λ Q _ hw=>((Sector.legal_see.map (C4 V Q)).app
  (z.qPK.map hw)).app (U.legal.map (legal_ifst.map hw))
def I4:z.tray.lab.Ray:=
 ⟨λ w=>(z.piece w).see (U (ifst w)),z.qeN U⟩
lemma qOe:LD z.I4:=by
 refine T4 λ _ _ hu=> ?_
 refine A4 λ Q u _ hw=> ?_
 exact ((Sector.legal_see.map (C4 V Q)).app
  (z.qPK.map hw)).app ((Ray.legal_val.map (hu.reindex u)).app (legal_ifst.map hw))
lemma qfX(b:fixed ℝ):LD (λ t=>(U t).excess 0 (G.res b)):=
 T4 λ Q _ ht=>(((Flag.legal_excess.map (C4 V Q)).app
  (U.legal.map ht)).app (C4 0 Q)).app (C4 (G.res b) Q)
lemma qfA:LD (λ t=>(bins G).loss (U t) (W t) (z.X full t)):=
 T4 λ Q _ ht=>((((bins G).legal_loss.map (C4 V Q)).app
  (U.legal.map ht)).app (W.legal.map ht)).app ((z.X full).legal.map ht)
lemma qe9(X Y:(room T pos).Ray):
  LD (λ t=>(U t).quadGap (W t) (X t) (Y t)):=
 T4 λ Q _ ht=>((((Flag.legal_quadGap.map (C4 V Q)).app
  (U.legal.map ht)).app (W.legal.map ht)).app (X.legal.map ht)).app (Y.legal.map ht)
lemma qfF(b:fixed ℝ):
  LD (λ t i j=>((z.part t i j).see (U t)).excess 0 (G.res b)):=by
 refine T4 λ _ _ ht=>A4 λ _ u _ hi=>A4 λ Q v _ hj=> ?_
 have w:=(ht.reindex u).reindex v
 have p:=((z.legal_part.map w).app (hi.reindex v)).app hj
 have y:=(Sector.legal_obj.map (C4 V Q)).app p
 have x:=((Sector.legal_see.map (C4 V Q)).app p).app (U.legal.map w)
 exact(((Flag.legal_excess.map y).app x).app (Flag.legal_zero.map y)).app (C4 (G.res b) Q)
lemma qfE:
  LD (λ t i j=>((z.part t i j).see (U t)).d ((z.part t i j).see (W t))^2):=by
 refine T4 λ _ _ ht=>A4 λ _ u _ hi=>A4 λ Q v _ hj=> ?_
 have w:=(ht.reindex u).reindex v
 have p:=((z.legal_part.map w).app (hi.reindex v)).app hj
 have y:=(Sector.legal_obj.map (C4 V Q)).app p
 have x:=(Sector.legal_see.map (C4 V Q)).app p
 exact (Scale.legal_pow 2).map (((Flag.legal_d.map y).app
  (x.app (U.legal.map w))).app (x.app (W.legal.map w)))
lemma qfQ{f:T->Throw->Level->G.R}(l:LD f):
  LD (λ t i=>Scale.sum (f t i)):=
 T4 λ _ _ ht=>A4 λ Q u _ hi=>
  (((Scale.legal_sum Q).app (C4 Level Q)).app (E5 _)).app
   ((l.map (ht.reindex u)).app hi)
lemma qfD{f:T->Throw->Level->G.R}(l:LD f):
  LD (λ t=>ravg (λ i=>Scale.sum (f t i))):=
 Current.curAvgLeg (qfQ l)
lemma qfK(P:E.Ray)(b:fixed ℝ):LD (λ w=>(P w).excess 0 (G.res b)):=
 T4 λ Q _ hw=>
  have y:=E.legal_V.map hw
  (((Flag.legal_excess.map y).app (P.legal.map hw)).app (Flag.legal_zero.map y)).app
   (C4 (G.res b) Q)
@[simp] theorem qjI:z.I4 0=0:=by
 exact Ray.pilot_eq _ _ (λ w=>Sector.see_zero (z.piece w))
lemma Cv(b):f4 (z.I4 U) b <= f4 U b:=by
 refine le_trans (le_of_eq (z.zel (λ t i j=>
  ((z.part t i j).see (U t)).excess 0 (G.res b)) (z.qfF U b))) ?_
 unfold f4
 have l:=qfQ (z.qfF U b)
 refine Stat.le (CH (E:=room T pos) (Current.curAvgLeg l))
  (CH (E:=room T pos) (qfX U b)) ?_
 intro t
 refine Sums.pointwise _ _ false (Sums.self _ _ (l.app (C4 t))) (Display.probability _ _ _ rfl) True.intro ?_
 intro i
 simpa only [Sector.see_zero] using
  ((bins G).slices i (z.X full t)).excess (U t) 0 (G.res b)
def loss:=U.d2 W - (z.I4 U).d2 (z.I4 W)
lemma NO:
  z.loss U W=(room T pos).stat (λ t=>(bins G).loss (U t) (W t) (z.X full t)) (z.qfA U W):=by
 have h:=z.zel (λ t i j=>
  ((z.part t i j).see (U t)).d ((z.part t i j).see (W t))^2) (z.qfE U W)
 change (z.I4 U).d2 (z.I4 W)=_ at h
 rw[loss,h]
 refine Stat.same (Stat.sub (Ray.stat_d2 U W) (CH (E:=room T pos) (qfD (z.qfE U W)))) (CH (E:=room T pos) (z.qfA U W)) ?_
 intro t
 unfold Bins.loss;refine Sums.pointwise _ _ false (Sums.sub _ (Display.probability _ _ _ rfl) (Sums.self _ _ ((qfQ (z.qfE U W)).app (C4 t)))) (Sums.self _ _ ((bins G).lossesLegal (U t) (W t) (z.X full t))) True.intro ?_;intro;rfl
lemma Eh:0<=z.loss U W:=by
 rw[z.NO]
 refine Stat.le (stat_zero (room T pos)) (CH (E:=room T pos) (z.qfA U W)) ?_
 intro;exact Bins.loss_nonneg ..
lemma qjF:(z.I4 U).d2 (z.I4 W)<=U.d2 W:=
 dbt.mp (z.Eh ..)
lemma Bv{p}{U W}(e:(RankCircuits.XTR.Lab.Ray.Near p U W)):
  (RankCircuits.XTR.Lab.Ray.Near p (z.I4 U) (z.I4 W)):=
 dey e (Ray.d2_nonneg ..) (z.qjF U W)
lemma loss_edge(X Y:(room T pos).Ray):
  z.loss U W<=gap U W X Y+z.loss U X+z.loss W Y:=by
 rw[gap_eq,z.NO,z.NO,z.NO]
 refine Stat.le (CH (E:=room T pos) (z.qfA U W)) (Stat.add (Stat.add (CH (E:=room T pos) (qe9 U W X Y)) (CH (E:=room T pos) (z.qfA U X))) (CH (E:=room T pos) (z.qfA W Y))) ?_
 intro;exact Bins.loss_edge ..
lemma qTJ:
  z.loss U W ≤
   (16*G.res spark/(bins G).ht) *
   (1/4*gap U (z.X full) W 0 +
    (bins G).err*((U.energy+1)+(W.energy+1))) +
   2*f4 U spark+2*f4 W spark:=by
 rw[z.NO,gap_eq]
 unfold f4
 have k:=ddN (Stat.add (Stat.add (deo U) (stat_one _))
  (Stat.add (deo W) (stat_one _))) (bins G).err
 refine Stat.le (CH (E:=room T pos) (z.qfA U W)) (Stat.add (Stat.add
  (ddN (Stat.add (ddN (CH (E:=room T pos) (qe9 U (z.X full) W 0)) (1/4)) k) (16*G.res spark/(bins G).ht))
  (ddN (CH (E:=room T pos) (qfX U spark)) 2)) (ddN (CH (E:=room T pos) (qfX W spark)) 2)) ?_
 intro t
 apply ((bins G).loss_zero_bound (U t) (W t) (z.X full t) 0 (GJ G)
  (sparkPos G).le).trans
 rw[← mul_div_assoc, <- div_mul_eq_mul_div,Bins.bill]
 have d (F:(room T pos).Ray):(F t).d₁ 0<=(F t).pair (F t)+V.dim:=by
  (suffices q0:∀ (x y:UB (fixed ℝ)),Scale.Mod G x->Scale.Mod G y -> |x - 0| <= x*x+1 from (by rename_i qi1 qi2 qi3;let q1:=F.val t;let q2:=stageOf q1 q1;have q3:= @Stage.Eval.zero G κ C ((room T pos).V t) q1 q1 q2;have q4:=Stage.Eval.d₁ (@S7 G κ C ((room T pos).V t) q1 q1 q2) q3;have q5:=FH (@S7 G κ C ((room T pos).V t) q1 q1 q2) (@S7 G κ C ((room T pos).V t) q1 q1 q2);have q6:=W9 q5 (@Stage.dim G κ C ((room T pos).V t) q1 q1 q2);exact C7 _ (Stage.le q4 q6) q0));intro x;intros
  rw[sub_zero];exact ddj.mpr ⟨by nlinarith only [KU (2*x+1)],by nlinarith only [KU (2*x-1)]⟩
 rw[div_eq_inv_mul _ (4:G.R),one_div]
 gcongr
 · exact HK (TZ (by norm_num) (sparkPos G).le) (GJ G).le
 · exact AY
 · exact (bins G).err_nn
 · exact d U
 ·exact d W
lemma qRQ(a):
  (Much (ruby G) (z.loss (z.X a) (z.X (oppSet a))) 1):=by
 have r:Rect a full (oppSet a) ∅ := by simpa [full] using rect_oppSet a full
 have h:=(z.thin r).cheap
 rw[z.empty] at h
 have a₀:Grow (B3 G) (nGoal G) 1:=N4 G (by decide:506000000<=509400000)
 have a₁:Grow (B3 G) (ruby G) 1:=N4 G (by decide:509300000<=509400000)
 have a₂:Grow (Q3 G) (B3 G) 1:=KE G (by decide:509400000<=509999900)
 have mg:Grow (B3 G) (16*G.res spark/(bins G).ht) 1:=by
  rw[ht,m9 G (by decide:509200000<=510000000),div_inv_eq_mul]
  have c:Grow (B3 G) 16 1:=by
    rw[show (16:G.R)=2^4 by norm_num];exact (Z5 _).powOne _
  exact (c.mulOne (N4 G (by decide:509300002<=509400000))).mulOne
    (N4 G (by decide:509200000<=509400000))
 have me:Much (B3 G) (bins G).err 1:=by
  rw[err,breadth,QN_cast,Scale.res_div eC (qDeep G (by decide:509600000<=510000000))
    (λ e=>e (H9 (qOne _)))]
  exact (l9 G (by decide:509400000<509600000)).divTiny (liftGrow eC)
 have mu (s):=(ddY (z.mild s) a₀).add (Q6 _)
 have h₁:=me.mul_bounded ((mu a).add (mu (oppSet a)))
 have h₂:=(h.shrink a₂).tiny_by (Grow.divOne (Q6 _) (by norm_num:(1:G.R)<=4))
 have h₃:=((h₂.add h₁).tiny_by mg).shrink a₁
 have u:=h₃.add ((z.Po a).tiny_by (.twoBound _))
 exact (u.add ((z.Po (oppSet a)).tiny_by (.twoBound _))).of_bound
  (z.Eh ..) (z.qTJ _ _)
abbrev cast(r:Reads):=z.I4 (z.X r)
@[simp] theorem Bw:z.cast ∅ = 0:=by simp[cast]
lemma HF(a b):(AlmostEq (ruby G) ((z.cast a).d2 (z.cast b)) ((z.X a).d2 (z.X b))):=by
 have h:=(z.thin (rect_oppSet a b)).cheap
 have g:(Much (ruby G) (z.loss (z.X a) (z.X b)) 1):=by
  have s:=h.shrink (KE G (by decide:509300000<=509999900))
  exact ((s.add (z.qRQ a)).add (z.qRQ b)).of_bound (z.Eh ..)
   (z.loss_edge (z.X a) (z.X b) (z.X (oppSet a)) (z.X (oppSet b)))
 unfold loss at g;unfold cast;(exact dcp g)
lemma Cw(a):(AlmostEq (ruby G) ((z.cast a).energy) ((z.X a).energy)):=by
 simpa using z.HF a ∅
lemma Ra{a b c d}(r:Rect a b c d):
  Thin (y4 G) (z.cast a) (z.cast b) (z.cast c) (z.cast d):=by
 have h:=(z.thin r).cheap
 constructor;unfold gap at *
 have e:=(((((z.HF a b).add (z.HF b c)).add (z.HF c d)).add
  (z.HF d a)).sub (z.HF a c)).sub (z.HF b d)
 exact LA (e.symm.shrink (XW G))
  (h.shrink (KE G (by decide:509100000<=509999900)))
lemma yS(a):(z.cast a).Mild (nGoal G):=
 ((z.Cw a).shrink (WW G)).bounded (z.mild a)
def trim:(room T pos).Ray:=
 ⟨λ t=>(bins G).trim (z.X full t),T4 λ Q _ ht=>((bins G).legal_trim.map (C4 V Q)).app ((z.X full).legal.map ht)⟩
lemma Xb:spark<=depth:=by
 have m:Grow (Q 509300002) (2*spark*Q 509200000+1) 1:=
  (((Z5 _).mulOne (J6 _)).mulOne
   (VI (by decide:509200000<=509300002))).add (.refl _)
 have h:=(Q_gap (by decide:509300002<509400000)).leftDrop m (UW _)
 unfold depth F9
 rw[Qa,QN_cast,WU _ (Q 509200000)⁻¹,← div_eq_inv_mul]
 have p:=UW 509200000
 field_simp
 linarith only[h]
lemma Hq:(RankCircuits.XTR.Lab.Ray.Near (ruby G) (z.X full) z.trim):=by
 have h:(z.X full).d2 z.trim <= f4 (z.X full) spark:=by
  unfold f4
  refine Stat.le (Ray.stat_d2 (z.X full) z.trim) (CH (E:=room T pos) (qfX (z.X full) spark)) ?_
  intro t
  change ((z.X full t).d ((bins G).trim (z.X full t)))^2<=(z.X full t).excess 0 (G.res spark)
  unfold Bins.trim Flag.excess
  rw[show G.res spark=G.res' spark (zBV G) from rfl]
  let A:=z.X full t
  have x:= @S7 G κ C V A A (stageOf A A)
  have o:= @Stage.Eval.zero G κ C V A A (stageOf A A)
  have s:=A9 (dc5 _ (zBV G))
  have sum:=W9 (CQ x o s) (CQ o x s)
  have q:=Stage.Eval.clamp x _ _ (bins G).ma (bins G).mb
  refine C7 _ (Stage.le (dem x q) sum) ?_
  intro x;intros
  rw[zqI]
  change (x - min (max x (-depth)) depth)^2<=_
  rcases lt_or_ge x (-depth) with l|l
  · rw[max_eq_right l.le,min_eq_left (by linarith only [Xb,UW 509300002]: -depth<=depth)]
    rw[← neg_sq,neg_sub]
    exact (pow_le_pow_left₀ (dbt.mpr l.le)
      (le_trans (by linarith only [Xb]) (da1 _ _)) 2).trans
        (JU (KU _))
  rw[max_eq_left l]
  rcases le_total x depth with u|u
  · rw[min_eq_left u,sub_self,zero_pow (by decide:(2:ℕ)≠0)];exact NV (KU _) (KU _)
  rw[min_eq_right u]
  exact (pow_le_pow_left₀ (dbt.mpr u)
    (le_trans (by linarith only [Xb]) (KJ _ _)) 2).trans
      (YZ (KU _))
 exact(z.Po full).of_bound (Ray.d2_nonneg ..) h
end
def point(G:Scale) [Deep G] (j:Level):=(bins G).center (hval j)
lemma qPO:LD (point G):=by unfold point;exact λ I=>A4 λ J r x a=>B1 (Bins.legal_center (bins G) J) (M1 _ _ _ (X1 _ _ (C4 (Transfer.Prog.push PUnit.{1} (λ ρ=>ℕ) (fixed ℕ) Transfer.Prog.empty (o4+1)) J) ‹Plot x›))
lemma YC(j):G.Mod (point G j):=Bins.center_mod ..
abbrev level(w:Samples T):=ifst (isnd (isnd w))
abbrev notch(w:Samples T):=hval (isnd (isnd (isnd w)))
def pole:z.tray.lab.Ray:=
 ⟨λ w=>(z.piece w).obj.const _ (YC (G:=G) (level w)),T4 λ Q _ hw=>
  have y:=(Sector.legal_obj.map (C4 V Q)).app (z.qPK.map hw)
  ((HX.Obj.legal_const.map y).app ((qPO (G:=G)).map
   (legal_ifst.map (legal_isnd.map (legal_isnd.map hw))))).app (E5 _)⟩
lemma zhG:(RankCircuits.XTR.Lab.Ray.Near (y4 G) (z.cast full) z.pole):=by
 apply (z.Bv (z.Hq.mono (XW G))).trans
 have h:(z.I4 z.trim).d2 z.pole<=(bins G).ht*(bins G).ht:=by
  rw[← XU ((bins G).ht*_)]
  (suffices q0:∀ (w:UB (Samples T)),Flag.d (Sector.see (piece z w) (Bins.trim (bins G) ((X z full).val (ifst w)))) (Obj.const (Sector.obj (piece z w)) (point G (level w)) (YC (level w)))^2<=Bins.ht (bins G)*Bins.ht (bins G)*dim (Sector.obj (piece z w)) from (by have q9:= @Ray.stat_d2 G κ C (Tray.lab (tray z)) (I4 z (trim z)) (pole z);have q10:=ddN (@stat_one G κ C (Tray.lab (tray z))) (Bins.ht (bins G)*Bins.ht (bins G));have q11:= @id (∀ (w:UB (Tray.lab (tray z)).Ω),Flag.d ((I4 z (trim z)).val w) ((pole z).val w)^2<=Bins.ht (bins G)*Bins.ht (bins G)*dim ((Tray.lab (tray z)).V w)) q0;exact Stat.le q9 q10 q11));intro w
  let X:=(z.piece w).see ((bins G).trim (z.X full (ifst w)))
  have e:X.Within (point G (level w) - F9) (point G (level w)+F9):=by
   unfold X Bins.trim Sector.see;rw[CutMap.map_clamp]
   exact (bins G).within _ _ _
  unfold Bins.ht
  (suffices q0:∀ (x y:UB (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->point G (level w) - F9<=x/\x<=point G (level w)+F9->(x - point G (level w))^2<= F9*F9*1 from (by have q1:= @Stage.dim G κ C (Sector.obj (piece z w)) X X (stageOf X X);have q2:=Stage.Scalar.mul (dc5 _ (@Bins.mh G (bins G))) (dc5 _ (@Bins.mh G (bins G)));have q3:= @S7 G κ C (Sector.obj (piece z w)) X X (stageOf X X);have q4:= @dbQ _ κ C (Sector.obj (piece z w)) X X (stageOf X X) _ (YC (G:=G) (level w));have q5:=Stage.le (dem q3 q4) (KX q1 q2);have q6:=Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C _ X X _ _ _ (@EW G κ C _ X X _ X _ q3 _ _)) e;exact C7 _ q6 (id q0)));intro a b _ _ h
  rw[XU,← sq]
  apply sq_le_sq'
  · linarith only [h.1]
  · linarith only [h.2]
 have k:Much (y4 G) (bins G).ht 1:=by
  rw[ht,m9 G (by decide:509200000<=510000000)]
  exact (l9 G (by decide:509100000<509200000)).invTiny
 exact(k.mul_bounded k.grow).of_bound (Ray.d2_nonneg ..) h
lemma qmx(r):(RankCircuits.XTR.Lab.Ray.Near (y4 G) (z.cast r+z.cast (oppSet r)) z.pole):=by
 have h:Rect r full (oppSet r) ∅ := by simpa [full] using rect_oppSet r full
 have k:=(z.Ra h).near
 rw[Bw,Ray.plus_zero] at k
 exact k.trans z.zhG
def jog(k:(fixed ℕ)):=min ((k:(fixed ℝ))/skips) 1/K
lemma qPh:LD jog:=by
 refine T4 λ Q _ hk=> ?_
 have h:=U2 (λ k:ℕ=>(k:ℝ)) hk
 have v:=G2 (λ x y:ℝ=>x/y) h (C4 (skips:fixed ℝ) Q)
 exact G2 (λ x y:ℝ=>x/y)
  (G2 (λ x y:ℝ=>min x y) v (C4 1 Q)) (C4 (K:fixed ℝ) Q)
lemma OJ(k):
  0<=jog k/\jog k<=K⁻¹:=by
 unfold jog
 have s:0<=(k:fixed ℝ)/skips:=HK (U5 _) (UW _).le
 constructor
 · exact HK (le_min s XZ) (UW _).le
 ·rw[← one_div];exact LY (dck _ _) (UW _).le
lemma qK1(k):jog k^2<=1:=by
 have h:=(OJ k).2.trans (inv_le_one_of_one_le₀ (qOne _))
 simpa using pow_le_pow_left₀ (OJ k).1 h 2
lemma qK3(k:Jog):
   K*jog (hval k+1)=K*jog (hval k)+(skips:(fixed ℝ))⁻¹:=by
 have:(hval k:(fixed ℝ))+1 <= skips:=by (refine (ask (ad (ad MB (QN 509050000)) k) _).use ?_;rintro ⟨⟨_,cap0⟩,k⟩);exact_mod_cast k.isLt
 unfold jog;rw[G8,QW]
 rw[min_eq_left ((div_le_one (by (linarith only [U5 (hval k),this]))).mpr this),
     min_eq_left ((div_le_one (by (linarith only [U5 (hval k),this]))).mpr (by (linarith only [this])))]
 field_simp [show K≠0 by (linarith only[(Q_large 507000000).left])]
open Classical
def offset (G:Scale) [Deep G] (s:Bit) (j k):=
 if s=plus then jog k else -(point G j+jog k)
lemma legal_offset:LD (offset G):=by
 refine T4 λ _ _ hs=>A4 λ _ u _ hj=>A4 λ Q v _ hk=> ?_
 have c:=((legal_internal_eq Q).app (C4 Bit Q)).app ((hs.reindex u).reindex v)
 have a:=qPh.map hk
 exact plot_ite (c.app (C4 plus Q)) a
  (U2 (λ x:ℝ=> -x) (G2 (λ x y:ℝ=>x+y)
   ((qPO (G:=G)).map (hj.reindex v)) a))
lemma O3(s j k):G.Mod (offset G s j k):=by
 have a:G.Mod (jog k):=dcL (Grow.invBound (H9 (qOne _)))
  (OJ _).1 (OJ _).2
 unfold offset;split
 · exact a
 ·exact((YC _).add a).neg
lemma qf1:LD (λ (s:Bit) (w:Samples T)=>
  (z.piece w).obj.const _ (O3 (G:=G) s (level w) (notch w))):=by
 refine T4 λ _ _ hs=>A4 λ Q u _ hw=> ?_
 have y:=(Sector.legal_obj.map (C4 V Q)).app (z.qPK.map hw)
 have h:=legal_isnd.map (legal_isnd.map hw)
 have a:=(((legal_offset (G:=G)).map (hs.reindex u)).app (legal_ifst.map h)).app
  (legal_hval.map (legal_isnd.map h))
 exact((HX.Obj.legal_const.map y).app a).app (E5 _)
def o2(s:Bit):z.tray.lab.Ray:=
 ⟨λ w=>(z.piece w).obj.const _ (O3 (G:=G) s (level w) (notch w)),
  z.qf1.app (C4 s)⟩
lemma qQv:LD z.o2:=T4 λ _ _ hs=>z.qf1.map hs
lemma zDW(s):(z.o2 s).Mild (y4 G):=by
 have a:(z.cast full).Mild (y4 G):=ddY (z.yS full) (Lj G)
 have h:(z.o2 s).energy<=2*(z.pole.energy+1):=by
  refine Stat.le (deo (z.o2 s)) (ddN (Stat.add (deo z.pole)
    (@stat_one G κ C (Tray.lab (tray z)))) 2) ?_
  intro w
  let a:=stageOf ((z.cast full).val w) ((z.cast full).val w)
  have p:= @dbQ G κ C _ _ _ a _ (YC (G:=G) (level w))
  have x:= @dbQ G κ C _ _ _ a _ (O3 (G:=G) s (level w) (notch w))
  have q:=KX (W9 (FH p p) (@Stage.dim G κ C _ _ _ a)) (@C6 G 2)
  refine C7 _ (Stage.le (FH x x) q) ?_
  change ∀ x y:fixed ℝ,G.Mod x->G.Mod y -> offset G s (level w) (notch w)*offset G s (level w) (notch w) ≤
    2*(point G (level w)*point G (level w)+1)
  intros;unfold offset;split
  · nlinarith only [qK1 (notch w),KU (point G (level w))]
  · nlinarith only [KU (point G (level w) - jog (notch w)),
     qK1 (notch w)]
 exact dcL ((Z5 _).mulOne
  (Grow.add (a.near z.zhG) (.refl _))) (Ray.energy_nonneg _) h
variable(U V:z.tray.lab.Ray)
lemma zDZ(s):U.pair (V+z.o2 s) =
  U.pair V+U.pair (z.o2 s):=by
 refine Stat.same (dcq U (V+z.o2 s)) (Stat.add (dcq U V)
  (dcq U (z.o2 s))) ?_
 intro w
 have x:= @S7 G κ C _ _ _ (stageOf (U.val w) (V.val w))
 have y:= @Stage.Eval.y G κ C _ _ _ (stageOf (U.val w) (V.val w))
 have b:= @dbQ G κ C _ _ _ (stageOf (U.val w) (V.val w)) _
  (O3 (G:=G) s (level w) (notch w))
 exact C7 _ (Stage.eq (FH x (dd5 y b))
  (W9 (FH x y) (FH x b))) (λ _ _ _ _=>MV ..)
lemma step_pair'(s):(V+z.o2 s).pair U =
  V.pair U+(z.o2 s).pair U:=by
 refine Stat.same (dcq (V+z.o2 s) U) (Stat.add (dcq V U)
  (dcq (z.o2 s) U)) ?_
 intro w
 have x:= @S7 G κ C _ _ _ (stageOf (U.val w) (V.val w))
 have y:= @Stage.Eval.y G κ C _ _ _ (stageOf (U.val w) (V.val w))
 have b:= @dbQ G κ C _ _ _ (stageOf (U.val w) (V.val w)) _
  (O3 (G:=G) s (level w) (notch w))
 exact C7 _ (Stage.eq (FH (dd5 y b) x)
  (W9 (FH y x) (FH b x))) (λ _ _ _ _=>AV ..)
lemma step_add(s):(z.o2 s).pair (U+V) =
  (z.o2 s).pair U+(z.o2 s).pair V:=by
 refine Stat.same (dcq (z.o2 s) (U+V)) (Stat.add (dcq (z.o2 s) U)
  (dcq (z.o2 s) V)) ?_
 intro w
 have x:= @S7 G κ C _ _ _ (stageOf (U.val w) (V.val w))
 have y:= @Stage.Eval.y G κ C _ _ _ (stageOf (U.val w) (V.val w))
 have b:= @dbQ G κ C _ _ _ (stageOf (U.val w) (V.val w)) _
  (O3 (G:=G) s (level w) (notch w))
 exact C7 _ (Stage.eq (FH b (dd5 x y))
  (W9 (FH b x) (FH b y))) (λ _ _ _ _=>MV ..)
lemma zDU(s):
  U.pair (z.o2 s)+U.pair (z.o2 (rev s)) = -U.pair z.pole:=by
 rw[← sub_eq_zero,sub_neg_eq_add]
 refine Stat.same (Stat.add (Stat.add (dcq U (z.o2 s))
  (dcq U (z.o2 (rev s)))) (dcq U z.pole)) (@stat_zero G κ C (Tray.lab (tray z))) ?_
 intro w
 have x:= @S7 G κ C _ _ _ (stageOf (U.val w) (U.val w))
 have t (a):= @dbQ G κ C _ _ _ (stageOf (U.val w) (U.val w)) _
  (O3 (G:=G) a (level w) (notch w))
 have p:= @dbQ G κ C _ _ _ (stageOf (U.val w) (U.val w)) _
  (YC (G:=G) (level w))
 refine C7 _ (Stage.eq (W9
  (W9 (FH x (t s)) (FH x (t (rev s))))
  (FH x p)) (Stage.zero (stageOf (U.val w) (U.val w)))) ?_
 intros;rcases signs s with rfl|rfl <;> simp[offset] <;> ring
def launch(r:Reads)(s:Bit):=z.cast r+z.o2 s
lemma qMJ(r s):(z.launch r s).Mild (y4 G):=
 Ray.Mild.add (ddY (z.yS r) (Lj G)) (z.zDW s)
lemma qMK(t u r):
  (AlmostEq (y4 G) ((z.launch t u).pair (z.cast r)+(z.launch t u).pair (z.cast (oppSet r))) ((z.launch t u).pair z.pole)):=by
 have p:=(z.Ra (rect_oppSet r t)).pair
 have h:=(z.qmx r).pair_r (z.qMJ t u)
 simp only [launch,step_pair',step_add] at h ⊢
 (apply AlmostEq.absorb h (dcp p);linarith only[])
lemma qML(t u r s):
  Ray.Splits (y4 G) (z.launch t u) (z.launch r s) (z.launch (oppSet r) (rev s)):=by
 change Ray.Splits _ (z.launch t u) (z.cast r+z.o2 s) (z.cast (oppSet r)+z.o2 (rev s))
 rw[Ray.Splits,zDZ,zDZ]
 (apply AlmostEq.balance (qMK z t u r);linarith only[zDU z (z.launch t u) s])
def yg:Bay z.tray.lab (y4 G) where
 seed x y:=∃ r s,z.launch r s=x/\z.launch (oppSet r) (rev s)=y
 symm:=by
  rintro _ _ ⟨r,s,rfl,rfl⟩
  exact ⟨_,_,rfl,by simp⟩
 mild:=by
  rintro _ _ ⟨r,s,rfl,rfl⟩
  exact z.qMJ ..
 splits:=by
  rintro _ _ _ _ ⟨t,u,rfl,rfl⟩ ⟨r,s,rfl,rfl⟩
  exact z.qML t u r s
lemma qMG(r s):
  z.yg.Beam (z.launch r s) (z.launch (oppSet r) (rev s)):=
 z.yg.beam ⟨_,_,rfl,rfl⟩
end RankCircuits.XTR.Player.Stock
end
namespace EllipticRank.Casting
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits Square NSA HX ScaleSeq Growth FQ Flux Performance
namespace Playhouse
variable(z:Playhouse)
instance regime:Regime (z.input .high) where
 high:=AY
 discount:=(z.coin .high).1.ge
 lip_bound:=by rw[(z.coin .high).2];(exact (HQ 16).right)
 roll:=by
  rw[EjN,← z.bits]
  (refine (askWire (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩)
  change Nat.card (Inv.Roll.dyadic P.bits).Ω=2^(P.bits+1)
  rw[Nat.card_eq_fintype_card]
  exact Inv.Roll.card_dyadic _
 age:=by
  change (Grow 2 _ logHorizonCore)
  (exact((J6 _).trans_much (Slack_horizon_gap (i:=680000000) (by decide))).toWeaker.grow)
instance rollSmall:(z.input .high).G.Small (z.input .high).Ω where
 finite:=by (refine (askWire (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact inferInstance
 mod:=by
  rw[Regime.roll]
  exact X3 (show (EjS 30).Mod (Ej 30) from (HQ _).2)
   (CX (show 30<50 by decide)).le
abbrev pool:Pool (z.input .high):=
 @Pool.mk _ (by refine (im (ad start z.1) _).pick ?_;exact (λ ρ=>Production.eligible ρ.2))
  (by refine(AB (ad start z.p) _).use ?_;rintro⟨_,P⟩;exact P.broadRich) z.rollSmall
def paint(k:(z.I0 .high).U):
  z.pool.Paint (@Knobs.prod (z.input .high).knobs (z.rawWire .high) (z.rawWire .high)) where
 src:=(z.I0 .high).zcm
 batch:=(z.I0 .high).note ((z.I0 .high).mask k)
 trap:=(z.I0 .high).zcm
 out:=((z.I0 .high).pick 0).prod ((z.I0 .high).pick 0)
 lock:=0
 fine:=(z.I0 .high).qAL _
 allowed:=by (refine(AB (ad (ad start z.p) k) _).use ?_;rintro⟨⟨_,P⟩,k⟩);intro;exact⟨_,rfl⟩
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny
open Gate Arrow in
set_option maxHeartbeats 400000 in
lemma qb7(s:Performance) [s.Airy]:
  ∃ w:Arr s.U (s.input.Ore s.zcm), ∀ a,w a=s.note (s.mask a):=by
 obtain ⟨j,P,h⟩:=exists_rep_hy s.p
 have u:XB j s.U (λ i=>(P i).U):=zt (zm zk h)
 have t:XB j s.full (λ i=>(Script.Mark.mask none:Script.Mark (Program.script (P i).toProgram))):=zr (zm zk h)
 have o:XB j (s.note s.full) (λ i=>Script.note (Program.script (P i).toProgram)
   (Production.shard (P i)) (Script.Mark.mask none)):=zr (zm (zm zk h) t)
 obtain ⟨w,hw⟩:=(TQ u o.type).exists_represented
  (λ i x=>Script.note (Program.script (P i).toProgram)
   (Production.shard (P i)) (Script.Mark.mask (some x)))
 refine ⟨w,λ a=> ?_⟩
 obtain ⟨r,A,ha⟩:=u.exists_rep a
 have m:XB r.stage (s.mask a) (λ i=>(Script.Mark.mask (some (A i)):Script.Mark (Program.script (P (r i)).toProgram))):=
  zr (zm (zm zk (h.reidx r)) ha)
 exact (P8 (u.reidx r) (o.type.reidx r) (hw.reidx r) ha).unique
  (zr (zm (zm zk (h.reidx r)) m))
lemma legal_paint:LD z.paint:=by
 obtain ⟨w,h⟩:=qb7 (z.I0 .high)
 refine T4 λ I x a=> ?_
 have b:Plot (λ i=>(z.I0 .high).note ((z.I0 .high).mask (x i))):=by
  have e:=funext λ i=>h (x i)
  rw[← e]
  exact (G4 w).map a
 exact ⟨C4 (z.I0 .high).zcm I,b,C4 (z.I0 .high).zcm I,
  C4 (((z.I0 .high).pick 0).prod ((z.I0 .high).pick 0)) I,
  C4 (0:(z.input .high).knobs.Arr (z.I0 .high).zcm (z.I0 .high).zcm) I⟩
lemma Tl(k):
  (z.paint k).read (z.fuel .high).toMill=z.pins .high k:=by
 let t:=z.NA .high k
 have e:t.ker (0:(z.input .high).knobs.Arr _ (z.I0 .high).zcm)=t:=by
  apply Zone.ext;intro x;simp
 exact HY (λ m=>m.image (((z.I0 .high).pick 0).prod ((z.I0 .high).pick 0))) e
end EllipticRank.Casting.Playhouse
namespace RankCircuits.XTR.Player
section
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth ScaleSeq HX Lab HX.Obj Tally Dither
namespace Stock
variable{G:Scale}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}{V:C.Obj}
variable{T:SB.{0}}[HFinite T][ZF T][Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
open Room
lemma qT0:
  -2*G.res (bins G).a=(bins G).ht*(B3 G - 1):=by
 rw[ht,B3,show (bins G).a = -depth from rfl,depth,Qa]
 have m:=qDeep G (by decide:509400000<=510000000)
 have q:G.Mod 2:=Z5 _
 rw[height,QN_cast,Scale.res_neg,
  Scale.res_div ((m.sub G.mod_one).mul eC) q
   (λe=>e (H9 (by norm_num))),
  L3 (m.sub G.mod_one) eC,Scale.res_sub m G.mod_one]
 simp;ring
lemma qeY(A:V.Sub):LD (λb:V.Sub=>(b⊓A).dim):=
 T4 λQ _ hb=>(Sub.legal_dim.map (C4 V Q)).app
  (((Sub.legal_inf.map (C4 V Q)).app hb).app (C4 A Q))
lemma qeZ(A:V.Sub):LD (λs:V.Sector=>(s.lo⊓A).dim):=
 T4 λQ _ hs=>(qeY A).map
  ((Sector.legal_lo.map (C4 V Q)).app hs)
lemma qe2(A:V.Sub):
  LD (λs:V.Sector=>(s.lo⊓A).dim+(s.hi⊓A).dim):=
 T4 λQ _ hs=>(Scale.legal_add.map ((qeZ A).map hs)).app
  ((qeY A).map ((Sector.legal_hi.map (C4 V Q)).app hs))
private lemma page(x:V.Flag)(A:V.Sub):
  |(bins G).ht *
   (ravg (λi=>Scale.sum (λj=>
    (((bins G).part i x j).lo⊓A).dim +
    (((bins G).part i x j).hi⊓A).dim))
    - B3 G*A.dim) -
   2*A.flag.pair ((bins G).trim x)| ≤
   2*((bins G).err*A.dim):=by
 rw[Sub.pair_flag]
 have h:=(bins G).incidence x A
 have e:
   ravg (λi=>Scale.sum (λj=>
    (((bins G).part i x j).lo⊓A).dim +
    (((bins G).part i x j).hi⊓A).dim)) -
   2*ravg (λi=>Scale.sum (λj=>(((bins G).part i x j).lo⊓A).dim)) =
   A.dim:=by
  have a (F:V.Sector->G.R) (l:LD F):LD (λi j=>F ((bins G).part i x j)):=
   T4 λ _ _ hi=>A4 λQ u _ hj=>l.map
    (((((bins G).legal_part.map (C4 V Q)).app (hi.reindex u)).app
     (C4 x Q)).app hj)
  have lp:=a _ (qe2 A)
  have ll:=a _ (qeZ A)
  refine Sums.pointwise _ _ false (Sums.sub _ (Sums.self _ _ ((bins G).sumRows lp))
   (Sums.mul_left _ _ (Sums.self _ _ ((bins G).sumRows ll))))
   (Display.probability _ _ _ rfl) True.intro ?_;intro i
  have k:=((bins G).slices i x).sum_drop (λb=>(b⊓A).dim) (qeY A)
  simp only[top_inf_eq,bot_inf_eq,Sub.dim_bot,sub_zero] at k
  have li:=ll.app (C4 i)
  have pi:=lp.app (C4 i)
  rw[<-k,<-dcy 2 li,
   <-ddR pi (legal_bin Scale.legal_mul (PW 2) li)]
  congr 1
  funext j
  unfold Bins.part
  ring
 apply ddj.mpr
 obtain⟨h₁,h₂⟩:=ddj.mp h
 constructor <;> linarith only [HY (λa=>a*A.dim) (qT0 (G:=G)),
  HY (λa=>(bins G).ht*a) e,h₁,h₂]
variable(A:V.Sub)
def mix:=(z.tray.lo⊓(fixedCut (Ω:=Samples T) pos A)).dim+(z.tray.hi⊓(fixedCut (Ω:=Samples T) pos A)).dim
lemma qe0:
  LD (λt i j (_:Jog)=>
   ((z.part t i j).lo⊓A).dim+((z.part t i j).hi⊓A).dim):=
 T4 λ _ _ ht=>A4 λ _ u _ hi=>A4 λ _ v _ hj=>
  A4 λ _ w _ _=>(qe2 A).map
   ((((z.legal_part.map (((ht.reindex u).reindex v).reindex w)).app
    ((hi.reindex v).reindex w)).app (hj.reindex w)))
lemma qWF:
  |(bins G).ht*(B3 G*z.mix A - B3 G*((fixedCut (Ω:=T) pos A)).dim) -
   2*((fixedCut (Ω:=T) pos A)).bit.pair z.trim| <= 2*((bins G).err*((fixedCut (Ω:=T) pos A)).dim):=by
 have h:z.mix A=(room (Samples T) pos).stat (At (λt i j _=>
    ((z.part t i j).lo⊓A).dim+((z.part t i j).hi⊓A).dim)) (qfV (z.qe0 A)):=by
  unfold mix
  refine Stat.same (Stat.add (deq _) (deq _))
   (CH (E:=room (Samples T) pos) (qfV (z.qe0 A))) ?_
  intro;rfl
 rw[h,stat,Kj pos (λt i j _=>
    ((z.part t i j).lo⊓A).dim+((z.part t i j).hi⊓A).dim) (z.qe0 A)]
 have v:=deq (fixedCut (Ω:=T) pos A)
 have p:=dcq ((fixedCut (Ω:=T) pos A).bit) z.trim
 refine Stat.abs (Stat.sub (ddN (Stat.sub
  (CH (E:=room T pos) (qfD (T4 λ _ _ ht=>A4 λ _ u _ hi=>
   A4 λQ v _ hj=>(((((legal_ravg Q).app (C4 Jog Q)).app
    (E5 λ _=>(inferInstance:ZF Jog))).app (E5 _)).app (E5 _)).app
   ((((z.qe0 A).map ((ht.reindex u).reindex v)).app (hi.reindex v)).app hj))))
   (ddN v (B3 G))) (bins G).ht)
  (ddN p 2)) (ddN (ddN v (bins G).err) 2) ?_
 intro t
 simp only[ravg_const]
 exact page (z.X full t) A
lemma zJ9:(AlmostLE (ruby G) (((fixedCut (Ω:=T) pos A)).bit.pair z.trim) 0):=by
 have e:((fixedCut (Ω:=T) pos A)).bit.energy=((fixedCut (Ω:=T) pos A)).dim:=by
  let B:=fixedCut (Ω:=T) pos A
  refine Stat.same (deo B.bit) (deq B) ?_
  intro w
  change A.flag.pair A.flag=A.dim
  rw[Sub.pair_flag,Sub.moment_flag,inf_idem]
 have m:((fixedCut (Ω:=T) pos A)).bit.Mild (nGoal G):=by
  unfold Ray.Mild;rw[e];exact M4 (Cut.dim_nonneg _) (Cut.unit _)
 have h:=z.silent ((fixedCut (Ω:=T) pos A)).bit (λ _=>Ray.injective (funext (λ _=>rfl))) m
 exact(z.Hq.pair_r (show ((fixedCut (Ω:=T) pos A)).bit.Mild (ruby G)
  from ddY m (WW G))).symm.le.trans h
lemma zJ8(h:A = ⊤):(AlmostLE (ruby G) 0 (((fixedCut (Ω:=T) pos A)).bit.pair z.trim)):=by
 let Z:=Lab.const (room T pos) (-1) G.mod_one.neg
 have w:Z.energy=1:=by
  refine Stat.same (deo Z) (stat_one _) ?_
  intro t
  let B:=z.trim t
  have y:= @dbQ G κ C V B B (stageOf B B) (-1) G.mod_one.neg
  have q:= @Stage.dim G κ C V B B (stageOf B B)
  refine C7 _ (Stage.eq (FH y y) q) ?_
  intros;norm_num
 have n:Z.pair z.trim+((fixedCut (Ω:=T) pos A)).bit.pair z.trim=0:=by
  refine Stat.same (Stat.add (dcq Z z.trim)
   (dcq ((fixedCut (Ω:=T) pos A).bit) z.trim)) (stat_zero _) ?_
  intro t
  let B:=z.trim t
  change (V.const (-1) G.mod_one.neg).pair B+A.flag.pair B=0
  rw[Sub.pair_flag,h,Flag.moment_top]
  have y:= @dbQ G κ C V B B (stageOf B B) (-1) G.mod_one.neg
  have x:= @S7 G κ C V B B (stageOf B B)
  have q:= @Stage.zero G κ C V B B (stageOf B B)
  refine C7 _ (Stage.eq (W9 (FH y x) (Stage.Eval.tr x)) q) ?_
  intros;ring
 have m:Z.Mild (nGoal G):=by unfold Ray.Mild;rw[w];exact Q6 _
 have u:=z.silent Z (λ _=>Ray.injective (funext (λ _=>rfl))) m
 have e:=z.Hq.pair_r (show Z.Mild (ruby G) from ddY m (WW G))
 exact(e.symm.le.trans u).balance (by linarith only[n])
lemma qWD{x y:G.R}(h:AlmostLE (ruby G) ((bins G).ht*(B3 G*(x-y))) 0):
  x<=y+(y4 G)⁻¹*z.tray.share:=by
 have p:=daS.trans_le (M6 G (by decide:509100000<=510000000))
 have m:Grow (ruby G) (bins G).ht⁻¹ 1:=by
  rw[ht,m9 G (by decide:509200000<=510000000),inv_inv]
  exact N4 G (by decide:509200000<=509300000)
 have k:=h.mul_left_nonneg (inv_pos.mpr (GJ G)).le m
 rw[inv_mul_cancel_left₀ (GJ G).ne',mul_zero,AlmostLE,sub_zero] at k
 have u:=k.mul_lt (XW G) daS
 have v:max (B3 G*(x-y)) 0<(y4 G)⁻¹:=by
  rw[<-one_div];exact(lt_div_iff₀' p).mpr u
 rw[z.share,<-sub_le_iff_le_add',<-JJ]
 exact(le_div_iff₀ (WA G)).mpr
  (by rw[WU];exact(KJ ..).trans v.le)
lemma qx6(G:Scale)[Deep G]:Much (ruby G) (bins G).err 1:=by
 rw[err,breadth,QN_cast,Scale.res_div eC (qDeep G (by decide:509600000<=510000000))
   (λh=>h (H9 (qOne _)))]
 exact(l9 G (by decide:509300000<509600000)).divTiny (liftGrow eC)
lemma qHM:
  z.mix A<=((fixedCut (Ω:=Samples T) pos A)).dim+(y4 G)⁻¹*z.tray.share:=by
 have e:((fixedCut (Ω:=Samples T) pos A)).dim=((fixedCut (Ω:=T) pos A)).dim:=by
  simp only[Cut.dim,mean,fixedCut,ravg_const,room_mass]
 have h:=z.qWF A
 rw[<-mul_sub] at h
 rw[e]
 apply z.qWD
 let D:=((fixedCut (Ω:=T) pos A)).dim
 have c:Grow (ruby G) D 1:=M4 (Cut.dim_nonneg _) (Cut.unit _)
 have k:=C5 (((qx6 G).mul_bounded c).tiny_by (Z5 _))
 have u:=(z.zJ9 A).mul_left_nonneg (by norm_num) (Z5 _)
 exact(k.le.add u).balance (by
  unfold D;linarith only[(ddj.mp h).2])
lemma qT2:
  1 - (y4 G)⁻¹*z.tray.share<=z.tray.lo.dim+z.tray.hi.dim:=by
 have e:z.mix ⊤ = z.tray.lo.dim+z.tray.hi.dim:=by
  unfold mix;(suffices q0:∀(w:UB (Samples T)),Sub.dim ((piece z w).lo ⊓ ⊤)+Sub.dim ((piece z w).hi ⊓ ⊤)=Sub.dim (piece z w).lo+Sub.dim (piece z w).hi from (by have q9:= @deq G κ C (room (Samples T) pos) (Tray.lo (tray z));have q10:= @deq G κ C (room (Samples T) pos) (Tray.hi (tray z));have q11:= @id (∀(w:UB (room (Samples T) pos).Ω),Sub.dim ((Tray.lo (tray z)⊓fixedCut pos ⊤).val w)+Sub.dim ((Tray.hi (tray z)⊓fixedCut pos ⊤).val w)=Sub.dim ((Tray.lo (tray z)).val w)+Sub.dim ((Tray.hi (tray z)).val w)) q0;exact Stat.same (@Stat.add G κ C _ _ _ _ _ (@deq G κ C _ _) (@deq G κ C _ _)) (Stat.add q9 q10) q11));intro;rw[inf_top_eq,inf_top_eq]
 have d:(fixedCut (Ω:=T) pos ⊤).dim=1:=by
  (suffices q0:∀(w:UB T),Sub.dim (kx:=κ) (C:=C) (X:=V) ⊤ = dim V from (by rename_i qi1 qi2 qi3;have q1:= @deq G κ C (room T pos) (fixedCut pos ⊤);have q2:= @id (∀(w:UB (room T pos).Ω),Sub.dim ((fixedCut pos ⊤).val w)=dim ((room T pos).V w)) q0;exact Stat.same q1 (@stat_one G κ C (room T pos)) q2));intro;exact Sub.dim_top
 have h:=z.qWF ⊤
 rw[<-mul_sub,d,e] at h
 have w:=z.qWD (x:=1) (y:=z.tray.lo.dim+z.tray.hi.dim) (by
  have k:=C5 ((qx6 G).tiny_by (Z5 _))
  have u:=(z.zJ8 ⊤ rfl).mul_left_nonneg (by norm_num) (Z5 _)
  exact(k.le.add u).balance (by linarith only [(ddj.mp h).1]))
 linarith only[w]
lemma packed:z.tray.Packed (peak G):=by
 refine⟨z.tray.lo,z.tray.hi,_,?_,λw=>(z.piece w).le,
   ?_,⟨z.qT2,z.qHM⟩⟩
 · have u:Much (peak G) 1 (y4 G):=by
     intro m
     exact gapQ (by decide:509000000<509100000)
       (((daG (qDeep G (by decide:509100000<=510000000))).shrink
         (polishDeep G)).bounded (((RTrop.grow ..).mp m).expand (peakBridge G).2))
   simpa only[dbr] using u.invTiny.mul_cancel_right z.tray.share_pos.ne'
 · exact⟨by rw[GV z.tray.hi.dim];exact z.qT2,λA=>by
     intro;rw[GV];exact z.qHM A⟩
end Stock
end
section
open RankCircuits.NSA.Pin21 NSA Growth ScaleSeq HX Lab HX.Obj Tally Dither
namespace Stock
variable{G:Scale}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}{V:C.Obj}
variable{T:SB.{0}}[HFinite T][ZF T][Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
open Notch
abbrev dress(f:Curve G)(s:Bit)(j k)(X:V.Flag):=
 (X+V.const _ (O3 (G:=G) s j k)).rescore f f.mono f.mod f.legal
lemma qOy:LD (λV:C.Obj=>dress (V:=V)):=by
 refine T4 λ _ _ hv=>A4 λ _ r _ hf=>A4 λ _ s _ hs=>
  A4 λ _ t _ hj=>A4 λ _ u _ hk=>A4 λQ v _ hx=> ?_
 have a:=((((hv.reindex r).reindex s).reindex t).reindex u).reindex v
 have b:=Curve.legal_run.map ((((hf.reindex s).reindex t).reindex u).reindex v)
 have c:=(((legal_offset (G:=G)).map (((hs.reindex t).reindex u).reindex v)).app
  ((hj.reindex u).reindex v)).app (hk.reindex v)
 refine(((((Flag.legal_rescore.map a).app ?_).app b).app (E5 _)).app
  (E5 _)).app (E5 _)
 exact((Flag.legal_add.map a).app hx).app
  (((Obj.legal_const.map a).app c).app (E5 _))
private lemma overhead(s j)(X:V.Flag):
   ravg (λk:Jog=>
     (dress (Notch.dial G s) s j (hval k) X).d (dress (wind G s) s j (hval k) X)^2) ≤
     (2*G.res rawRad/G.res skips)*V.dim:=by
 classical
 let d k:=(dress (Notch.dial G s) s j k X).tr
 let t k:=if s=plus then d k else -d k
 have l:LD t:=by
   refine T4 λQ _ hk=> ?_
   have a:=(Flag.legal_tr.map (C4 V Q)).app
     ((((((qOy.map (C4 V Q)).app (C4 (Notch.dial G s) Q)).app
      (C4 s Q)).app (C4 j Q)).app hk).app (C4 X Q))
   exact plot_ite (C4 (s=plus) Q) a (Scale.legal_neg.map a)
 have ld (f:Curve G):LD (λk:Jog=>dress f s j (hval k) X):=
   T4 λQ _ hk=>(((((qOy.map (C4 V Q)).app
     (C4 f Q)).app (C4 s Q)).app (C4 j Q)).app
     (legal_hval.map hk)).app (C4 X Q)
 have dl:LD (λk:Jog=>
     (dress (Notch.dial G s) s j (hval k) X).d (dress (wind G s) s j (hval k) X)^2):=
   Kayak.legE (ld (Notch.dial G s)) (ld (wind G s))
 rw[ravg,rexpect_unif dl,ZW,div_mul_eq_mul_div]
 apply LY _ (daM.trans (M6 G (by decide:509050000<=510000000)))
 apply le_trans (b:=t skips - t 0)
 · rw[<-l.sum_step];refine dbZ dl (labStep (n:=skips) (f:=t) l) ?_;intro k
   have x:= @S7 G κ C V X X (stageOf X X)
   have cur:=dd5 x (@dbQ G κ C V X X (stageOf X X) _
     (O3 (G:=G) s j (hval k)))
   have nxt:=dd5 x (@dbQ G κ C V X X (stageOf X X) _
     (O3 (G:=G) s j (hval k+1)))
   have a:=dc4 cur _ (Notch.dial G s).mono (Notch.dial G s).mod (Notch.dial G s).legal
   have b:=dc4 cur _ (wind G s).mono (wind G s).mod (wind G s).legal
   have c:=dc4 nxt _ (Notch.dial G s).mono (Notch.dial G s).mod (Notch.dial G s).legal
   unfold t d dress;split
   · rename_i e
     refine C7 _ (Stage.le (dem a b)
      (Stage.Val.sub (Stage.Eval.tr c) (Stage.Eval.tr a))) ?_
     intro x;intros
     simp only[wind,Notch.dial,pose,offset,e,ite_true]
     apply pay
     rw[MV,MV,qK3];ring
   · rename_i e
     refine C7 _ (Stage.le (dem a b)
      (Stage.Val.sub (Stage.Val.neg (Stage.Eval.tr c)) (Stage.Val.neg (Stage.Eval.tr a)))) ?_
     intro x;intros
     simp only[wind,Notch.dial,pose,offset,BJ e,Curve.flip_run,neg_neg]
     rw[<-neg_sq]
     rw[show ∀a b:(fixed ℝ), -(-a - -b)=a-b from by intros;ring]
     have h:K * -(x + -(point G j+jog (hval k+1))) =
       K * -(x + -(point G j+jog (hval k)))+(skips:(fixed ℝ))⁻¹:=by
      linarith only [qK3 k]
     exact pay h
 · have b (k): |d k| <= G.res rawRad*V.dim:=by
     have x:= @S7 G κ C V X X (stageOf X X)
     have y:=dd5 x (@dbQ G κ C V X X (stageOf X X) _
      (O3 (G:=G) s j k))
     have a:=dc4 y _ (Notch.dial G s).mono (Notch.dial G s).mod (Notch.dial G s).legal
     have m:G.Mod (rawRad:fixed ℝ):=zradMod
      ((daV.monotone (by decide:507100000<=510000000)).trans Deep.high)
     have q:=KX (@Stage.dim G κ C V X X (stageOf X X)) (dc5 _ m)
     refine C7 _ (Stage.goal_abs (Stage.Eval.tr a) q) ?_
     intros;rw[XU];exact(Zz ..).2
   rw[AK];unfold t;split <;> linarith only[ddj.mp (b skips),ddj.mp (b 0)]
def tune(U:(room T pos).Ray)(s:Bit):=
 (z.I4 U+z.o2 s).bend (Notch.dial G s)
lemma qQI:LD z.tune:=by
 refine T4 λ _ _ hu=>A4 λQ r _ hs=> ?_
 exact(Ray.legal_bend.map ((Ray.legal_add.map
  (z.qOe.map (hu.reindex r))).app (z.qQv.map hs))).app
  ((Notch.legal_dial G).map hs)
variable(U:(room T pos).Ray)(s:Bit)
lemma zKl:(z.tune U s).ZBox rawRad:=by
 intro w;unfold tune;rw[Ray.bend_val]
 let L:=z.I4 U+z.o2 s
 (suffices q0:∀(x:UB (fixed ℝ)), ∀(y:UB (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @And (@Eq (UB (fixed ℝ)) (hintCast (hfloor ((Notch.dial G s).run x))) ((Notch.dial G s).run x)) (@And (@LE.le (UB (fixed ℝ)) _ (hintCast (-rawRad)) ((Notch.dial G s).run x)) ((Notch.dial G s).run x<=hintCast rawRad)) from (by have q9:= @S7 G κ C ((Tray.lab (tray z)).V w) (L.val w) (L.val w) (stageOf (L.val w) (L.val w));have q10:=dc4 q9 _ (@Curve.mono G (Notch.dial G s)) (@Curve.mod G (Notch.dial G s)) (@Curve.legal G (Notch.dial G s));exact C7 _ (Stage.Two.goal (stage_ZOn q10 (-rawRad) rawRad)) q0))
 intro x;intros
 obtain⟨e,b⟩:=Zz G s x
 exact⟨e,by simpa only[hintCast_neg] using ddj.mp b⟩
lemma ZQ:(z.tune U s).Whole (peak G):=
 (z.zKl U s).whole (zradNN _)
  (peakMod G (zradMod (daV.monotone (by decide:507100000<=509000000))))
lemma Jq:
  (RankCircuits.XTR.Lab.Ray.Near (peak G) (z.tune U s) ((z.I4 U+z.o2 s).bend (wind G s))):=by
 let c:=2*G.res rawRad/G.res skips
 suffices (z.tune U s).d2 ((z.I4 U+z.o2 s).bend (wind G s))<=c by
  have k:Much (peak G) 1 (G.res skips):=by
   intro e
   exact gapQ (by decide:509000000<509050000)
     (((A1 (qDeep G (by decide:509050000<=510000000))).shrink
       (polishDeep G)).bounded (((RTrop.grow ..).mp e).expand (peakBridge G).2))
  exact(k.divTiny ((Z5 _).mulOne
   (peakRes G (zradMod (daV.monotone (by decide:507100000<=509000000)))))).of_bound (Ray.d2_nonneg ..) this
 have lf:LD (λt i j (k:Jog)=>
  (dress (Notch.dial G s) s j (hval k) ((z.part t i j).see (U t))).d
   (dress (wind G s) s j (hval k) ((z.part t i j).see (U t)))^2):=by
  refine T4 λ _ _ ht=>A4 λ _ u _ hi=>A4 λ _ v _ hj=>
   A4 λQ w _ hk=> ?_
  have t₀:=((ht.reindex u).reindex v).reindex w
  have j₀:=hj.reindex w
  have p:=((z.legal_part.map t₀).app ((hi.reindex v).reindex w)).app j₀
  have y:=(Sector.legal_obj.map (C4 V Q)).app p
  have x:=((Sector.legal_see.map (C4 V Q)).app p).app (U.legal.map t₀)
  have ld (f:Curve G):=((((qOy.map y).app (C4 f Q)).app
   (C4 s Q)).app j₀).app (legal_hval.map hk)
  exact(Scale.legal_pow 2).map (((Flag.legal_d.map y).app
   ((ld (Notch.dial G s)).app x)).app ((ld (wind G s)).app x))
 have lg:LD (λt i j=>ravg λk:Jog=>
  (dress (Notch.dial G s) s j (hval k) ((z.part t i j).see (U t))).d
   (dress (wind G s) s j (hval k) ((z.part t i j).see (U t)))^2):=
  T4 λ _ _ ht=>A4 λ _ u _ hi=>
   A4 λQ v _ hj=>(((((legal_ravg Q).app (C4 Jog Q)).app
     (E5 λ _=>(inferInstance:ZF Jog))).app (E5 _)).app (E5 _)).app
     (((lf.map ((ht.reindex u).reindex v)).app (hi.reindex v)).app hj)
 refine le_trans (le_of_eq (z.zek (λt i j k=>
  (dress (Notch.dial G s) s j (hval k) ((z.part t i j).see (U t))).d
   (dress (wind G s) s j (hval k) ((z.part t i j).see (U t)))^2) lf)) ?_
 rw[<-XU c]
 refine Stat.le (CH (E:=room T pos) (qfD lg)) (ddN (stat_one _) c) ?_;intro t;refine Sums.pointwise _ _ false (Sums.self _ _ ((qfQ lg).app (C4 t))) (Display.probability _ _ _ rfl) True.intro ?_;intro i
 have e:((room T pos).V t).dim=Scale.sum (λj=>(z.part t i j).obj.dim):=
  ((bins G).slices i (z.X full t)).dim.symm
 rw[e]
 have lm:LD (λj=>(z.part t i j).obj.dim):=
  T4 λQ _ hj=>HX.Obj.legal_dim.map ((Sector.legal_obj.map (C4 V Q)).app
   (((z.legal_part.map (C4 t Q)).app (C4 i Q)).app hj))
 rw[<-dcy c lm]
 refine dbZ ((lg.app (C4 t)).app (C4 i))
  (legal_bin Scale.legal_mul (PW c) lm) ?_
 intro j;exact overhead ..
lemma zKm{U V}(e:(RankCircuits.XTR.Lab.Ray.Near (y4 G) U V)):
  (RankCircuits.XTR.Lab.Ray.Near (peak G) (z.tune U s) (z.tune V s)):=
 (z.Jq U s).trans ((((z.Bv e).add (.refl _)).bend (zOd G s)).mono
  (KV G) |>.trans (z.Jq V s).symm)
abbrev horn(r:Reads)(s):=z.tune (z.X r) s
lemma We(r s):(z.horn r s).Mild (peak G):=
 (z.ZQ (z.X r) s).mild
lemma qIi(r s t u):
  Ray.Splits (peak G) (z.horn t u) (z.horn r s) (z.horn (oppSet r) (rev s)):=by
 let f r s:=(z.launch r s).bend (wind G s)
 have h r s:z.yg.Beam (f r s) (f (oppSet r) (rev s)):=by
  unfold f;rw[<-zOb]
  exact(z.qMG r s).bend (zOd G s)
 have e r s:(RankCircuits.XTR.Lab.Ray.Near (peak G) (z.horn r s) (f r s)):=z.Jq (z.X r) s
 have k r s:=(e t u).pair (e r s) (z.We ..) (z.We ..)
 have v:AlmostEq (y4 G) ((f t u).pair (f r s) +
   (f t u).pair (f (oppSet r) (rev s))) 0:=(h r s).splits (h t u).fst
 exact((k r s).add (k (oppSet r) (rev s))).trans (v.shrink (KV G))
def Ve:Bay z.tray.lab (peak G) where
 seed x y:=∃r s,z.horn r s=x/\z.horn (oppSet r) (rev s)=y
 symm:=by
  rintro _ _ ⟨r,s,rfl,rfl⟩
  exact⟨_,_,rfl,by simp⟩
 mild:=by
  rintro _ _ ⟨r,s,rfl,rfl⟩
  exact z.We ..
 splits:=by
  rintro _ _ _ _ ⟨t,u,rfl,rfl⟩ ⟨r,s,rfl,rfl⟩
  exact z.qIi r s t u
lemma qIe(r s):z.Ve.Beam (z.horn r s) (z.horn (oppSet r) (rev s)):=
 z.Ve.beam ⟨_,_,rfl,rfl⟩
end Stock
end
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth ScaleSeq HX Lab HX.Obj Tally Dither
namespace Stock
variable{G:Scale}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}{V:C.Obj}
variable{T:SB.{0}}[HFinite T][ZF T][Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
open Gain
def fH(s:Bit)(r:Reads):=open Classical in if s=plus then r else oppSet r
lemma qfp:LD fH:=by
 classical
 refine T4 λ _ _ hs=>A4 λQ u _ hr=> ?_
 refine plot_ite ((((legal_internal_eq Q).app (C4 Bit Q)).app
  (hs.reindex u)).app (C4 plus Q)) hr ?_
 let A:=(_:PUnit.{1})×Type
 let B:=(ρ:A)×Finset ρ.2
 exact M1 {ρ:B // Finite ρ.1.2} (λρ=>Finset ρ.1.1.2)
  (λρ=>letI:Finite ρ.1.1.2:=ρ.2;((ρ.1.2:Set ρ.1.1.2)ᶜ).toFinite.toFinset)
  (Transfer.Prog.plot_assumeProof B (λρ=>Finite ρ.1.2)
   (X1 A (λρ=>Finset ρ.2) (C4 _ Q) hr))
@[simp] theorem Sl(r):fH plus r=r:=by simp[fH]
@[simp] theorem zng(r):fH minus r=oppSet r:=by simp[fH]
lemma zni(s r):fH (rev s) r=oppSet (fH s r):=by
 rcases signs s with rfl|rfl <;> simp
def call(r:Reads)(s:Bit):=z.horn (fH s r) s
lemma seed:∃d:Deck z.tray.lab,d.base=z.call/\d.Box rawRad:=by
 have lc:LD z.call:=T4 λ _ _ hr=>A4 λ _ u _ hs=>
  (z.qQI.map (z.legal_X.map ((qfp.map hs).app (hr.reindex u)))).app hs
 apply Deck.seed z.Ve z.call lc (λr s=>z.zKl _ _)
 intro r s
 unfold call;rw[zni]
 exact⟨z.qIe ..,z.ZQ ..,z.ZQ ..⟩
abbrev fade:=Q 506000002
open Notch in
private lemma shadow(x:(fixed ℝ))(j:(fixed ℕ)):
   (x - K⁻¹*K4 (hfloor (K*(x+jog j))))^2 ≤
     max (x-fade) 0^2+max (-fade-x) 0^2+K⁻¹^2:=by
 let u:=K⁻¹*(hfloor (K*(x+jog j)):(fixed ℝ))
 have d:=Notch.pos (K*(x+jog j))
 have k:0<K:=by (linarith only [(Q_large 507000000).1])
 have p:u<=x+jog j:=by unfold u;rw[ inv_mul_le_iff₀ k];exact d.1
 have q:x+jog j<=u+K⁻¹:=by
   rw[show K⁻¹=K⁻¹*1 by ring];unfold u
   rw[<-MV,le_inv_mul_iff₀ k];exact d.2.le
 rw[K4,mul_min_of_nonneg _ _ (by (positivity)),mul_max_of_nonneg _ _ (by (positivity)),mul_neg]
 change (x - min _ (max u _))^2<=_
 have g:fade<=K⁻¹*rawRad:=by
   rw[le_inv_mul_iff₀ k,hintCast_hnatCast]
   have f:Grow K fade 1:=(M4 (UW 506000002).le
     (Q_strictMono.monotone (by decide:506000002<=507000000))).trans (J6 K)
   exact(Q_gap (by decide:507000000<507100000)).leftDrop
     ((J6 K).mulOne f) (UW 507100000)
 have m: |x-u| <= K⁻¹:=ddj.mpr (by
   constructor <;> linarith only [p,q,(OJ j).1,(OJ j).2])
 let c:=K⁻¹*(rawRad:fixed ℝ)
 let v:=min c (max u (-c))
 have c₀:0<=c:=(UW _).le.trans g
 have vk:=(ddj.mp m)
 have hp:=KJ (x-fade) 0
 have hn:=KJ (-fade-x) 0
 change (x - v)^2<=_
 rcases le_total v x with e|e
 · rcases le_total (max u (-c)) c with h|h
   · have f:x - v<=K⁻¹:=by
      dsimp [v];rw[min_eq_right h]
      exact(sub_le_sub_left (KJ _ _) _).trans vk.2
     exact(pow_le_pow_left₀ (dbt.mpr e) f 2).trans
      (JU (NV (KU _) (KU _)))
   · have f:x - v <= max (x-fade) 0:=by
      dsimp [v];rw[min_eq_left h]
      exact(sub_le_sub_left g _).trans hp
     linarith only [pow_le_pow_left₀ (dbt.mpr e) f 2,KU (max (-fade-x) 0),KU K⁻¹]
 · rw[sub_sq_comm]
   rcases le_total u (-c) with h|h
   · have f:v - x <= max (-fade-x) 0:=by
      dsimp [v];rw[max_eq_right h,min_eq_right (neg_le_self c₀)]
      exact(sub_le_sub_right (neg_le_neg g) _).trans hn
     linarith only [pow_le_pow_left₀ (dbt.mpr e) f 2,KU (max (x-fade) 0),KU K⁻¹]
   · have f:v - x<=K⁻¹:=by
      dsimp [v];rw[max_eq_left h]
      exact(sub_le_sub_right (dck _ _) _).trans (by linarith only [vk.1])
     exact(pow_le_pow_left₀ (dbt.mpr e) f 2).trans
      (JU (NV (KU _) (KU _)))
lemma qIg(r):(RankCircuits.XTR.Lab.Ray.Near (nGoal G) (z.cast r) (cool.on (z.horn r plus))):=by
 have t:(Much (nGoal G) (f4 (z.X r) fade) 1):=
  z.soot _ (i:=506000000) (by decide) (by decide) (by
    rw[uO]
    exact dcL (dc6 (Z5 _) (QS_cmp 506000000).2)
     (U5 _) (xW r))
 have h:(z.cast r).d2 (cool.on (z.horn r plus)) ≤
    f4 (z.cast r) fade+(G.res' K⁻¹ (Grow.invBound (H9 (qOne 507000000))))^2:=by
  unfold f4 horn tune
  refine Stat.le (Ray.stat_d2 _ _) (Stat.add (CH (E:=z.tray.lab) (qfK (z.cast r) fade))
    (stat_const z.tray.lab ((G.res' K⁻¹ (Grow.invBound (H9 (qOne 507000000))))^2))) ?_
  intro w
  have fm:G.Mod fade:=qDeep G (by decide:506000002<=510000000)
  rw[show G.res fade=G.res' fade fm from rfl]
  unfold Flag.excess
  let L:=(z.piece w).see (z.X r (ifst w))
  have x:= @S7 G κ C _ L L (stageOf L L)
  have o:= @Stage.Eval.zero G κ C _ L L (stageOf L L)
  have s:=A9 (dc5 _ fm)
  have sum:=W9 (CQ x o s) (CQ o x s)
  have t:= @dbQ G κ C _ L L (stageOf L L) _ (O3 (G:=G) plus (level w) (notch w))
  have y:=dc4 (dd5 x t) _ (Notch.dial G plus).mono (Notch.dial G plus).mod (Notch.dial G plus).legal
  let w₁:=cool.curve G
  have f:=dc4 y _ w₁.mono w₁.mod w₁.legal
  have u:G.Mod K⁻¹:=Grow.invBound (H9 (qOne 507000000))
  have d:=KX (@Stage.dim G κ C _ L L (stageOf L L))
    (Stage.Scalar.pow (dc5 _ u) 2)
  refine C7 _ (Stage.le (dem x f) (W9 sum d)) ?_
  intro x;intros
  simp only[Notch.dial,Notch.pose,offset,ite_true,sub_zero,zero_add,XU]
  rw[<-dcT x fade]
  exact shadow x (notch w)
 have g:f4 (z.cast r) fade <= f4 (z.X r) fade:=z.Cv _ _
 have a:=t.of_bound (zAs _ _) g
 have m:Much (nGoal G) (G.res K⁻¹) 1:=by
  rw[m9 G (by decide:507000000<=510000000)]
  exact(l9 G (by decide:506000000<507000000)).invTiny
 have b:Much (nGoal G) (G.res K⁻¹^2) 1:=by
  rw[sq];exact m.mul_bounded m.grow
 exact(a.add b).of_bound (Ray.d2_nonneg _ _) h
lemma Wl(u:Pairing):
 (HFinset.card ({u}:Reads):(fixed ℝ))=1:=by (refine(ask (ad (ad MB (QN 506000000)) u) _).use ?_;rintro⟨⟨_,cap0⟩,u⟩);simp
variable{d:Deck z.tray.lab}(base:d.base=z.call)
include base
lemma near(r):(RankCircuits.XTR.Lab.Ray.Near (nGoal G) (z.cast r) (d.Y r plus)):=by
 rw[Deck.Y,base,call,Sl]
 exact z.qIg r
lemma energy(r):
  (AlmostEq (nGoal G) ((z.X r).energy) ((d.Y r plus).energy)):=by
 exact((z.Cw r).symm.shrink (WW G)).trans ((z.near base r).energy (z.yS r))
lemma zBr(u:Pairing)(b a:(fixed ℝ))(m:G.Mod a)(l:a<=b/2):
  (AlmostLE (nGoal G) (y3 (d.X u plus) b) (f4 (z.X {u}) a)):=by
 change (AlmostLE _ (y3 (d.Y {u} plus) b) _)
 have h:y3 (z.cast {u}) b <= f4 (z.cast {u}) a:=by
  unfold y3 f4
  refine Stat.le (deo _) (CH (E:=z.tray.lab) (qfK (z.cast {u}) a)) ?_
  intro w
  rw[show G.res a=G.res' a m from rfl]
  unfold Flag.excess
  let L:=(z.piece w).see (z.X {u} (ifst w))
  (suffices q0:∀(x y:UB (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(E1 G b).run x*(E1 G b).run x <= max (x + -a - 0) 0^2+max (0 + -a - x) 0^2 from (by rename_i qi1 qi2 qi3 qi4;have q1:= @S7 G κ C (Sector.obj (piece z w)) L L (stageOf L L);have q2:= @Stage.Eval.zero G κ C (Sector.obj (piece z w)) L L (stageOf L L);have q3:=CQ q1 q2 (A9 (dc5 _ m));have q4:=CQ q2 q1 (A9 (dc5 _ m));have q5:=dc4 q1 _ (@Curve.mono G (E1 G b)) (@Curve.mod G (E1 G b)) (@Curve.legal G (E1 G b));have q6:=Stage.le (FH q5 q5) (W9 q3 q4);exact C7 _ q6 q0))
  intro x;intros
  let P:=max (x + -a - 0) 0
  let N₀:=max (0 + -a - x) 0
  have k:a <= |b|/2:=l.trans (by gcongr;exact le_abs_self _)
  have h: |peel b x| <= max P N₀:=by
   apply ddj.mpr
   constructor
   · have e:=AU P N₀
     have u:=KJ (0 + -a - x) 0
     have v:=AU (0 + -a - x) 0
     have w:=KJ 0 (x-|b|/2)
     unfold peel;rw[min_def];split <;> unfold N₀ at e <;> linarith
   · have e:=KJ P N₀
     have u:=KJ (x + -a - 0) 0
     have v:=AU (x + -a - 0) 0
     have w:=dcB 0 (x+|b|/2)
     unfold peel;rw[max_def];split <;> unfold P at e <;> linarith
  have v:=pow_le_pow_left₀ (deM _) h 2
  rw[sq_abs] at v
  rw[<-sq]
  refine v.trans ?_
  change max P N₀^2<=P^2+N₀^2
  rcases le_total P N₀ with u|u
  · rw[max_eq_right u];exact JU (KU _)
  · rw[max_eq_left u];exact YZ (KU _)
 have g:(AlmostEq (nGoal G) (y3 (z.cast {u}) b) (y3 (d.Y {u} plus) b)):=
  ((z.near base {u}).bend (Mj b)).energy ((z.yS {u}).bend (Mj b))
 have e:_:=h.trans (z.Cv _ _)
 (apply AlmostLE.balance (AlmostEq.le (dcp g));linarith only[e])
lemma zi7:d.First:=by
 constructor
 · intro r u h
   have k:Rect r (SO r u) {u} ∅ := by
     unfold Rect
     (revert h;refine(ask (ad (ad (ad MB (QN 506000000)) r) u) _).use ?_;rintro⟨⟨⟨_,cap0⟩,r⟩,u⟩ h);intro i;by_cases e:i=u <;> simp[e,h]
   apply(z.near base _).symm.trans
   have t:=(z.Ra k).near
   rw[Bw,Ray.plus_zero] at t
   exact(t.symm.mono (Lj G)).trans ((z.near base r).add (z.near base {u}))
 · simpa using (z.near base ∅).symm
 · intro u
   change ¬ (Much _ ((d.Y {u} plus).energy) _)
   have k:=z.energy base {u}
   rw[X,qJQ] at k
   intro e
   exact z.hot (dot u) (LA (k.symm.shrink (gW G (by decide:100<=506000000))) e)
 · intro u
   change (d.Y {u} plus).Mild _
   have g:=z.growth {u}
   rw[Wl] at g
   have w:=g.trans (((Q6 _).add (.refl _)).powOne 3)
   have m:Grow (price G) (z.X {u}).energy 1:=by
     have s:=scaleBridge (G:=G) (T:=locPrice) (le_trans (daV.monotone
       (by decide:100<=509999900)) (qS3 G))
     exact(w.sqrtBound (show 0<=(z.X {u}).energy.val from Ray.energy_nonneg _)
       (max_eq_left (KU _)).symm).expand s.1
   exact((z.energy base {u}).symm.shrink (gW G (by decide:100<=506000000))).bounded m
 · intro r
   rw[Ray.near_zero,Gain.energy]
   let p:=jGoal G
   let n:=nGoal G
   have big:Much p 1 n:=l9 G (by decide:505000000<506000000)
   have nr:Grow p 1 n:=H9 (M6 G (by decide:506000000<=510000000))
   have q:Grow p.val (Q 506000000) n.val:=by
     have u:=(A1 (qDeep G (by decide:506000000<=510000000))).shrink p.mod
     have a:Much p.val (Q 506000000 - n.val) 1:=u
     simpa only[sub_add_cancel] using (a.grow.trans (show Grow p.val 1 n.val from nr)).add (Q6 n.val)
   have b:Grow p.val (HFinset.card r:fixed ℝ) n.val:=by
     refine(M4 (U5 _) (xW r)).trans ?_
     change Grow p.val (2*Q 506000000) n.val
     simpa only[dbr] using (Z5 p.val).mul q
   have c:Grow p.val locPrice.v 1:=
     (QS_cmp 100).1.expand ((M4 (UW _).le
       (Q_strictMono.monotone (by decide:100<=505000000))).trans (MJ G))
   have g:Grow p ((z.X r).energy^2) (n^3):=
     ((z.growth r).expand c).trans ((b.add (show Grow p.val 1 n.val from nr)).pow 3)
   have u:Much p (Player.pool.qEa G^2*(z.X r).energy) 1:=by
     rw[Deck.DP]
     intro e
     have w:Grow p (n^2) (z.X r).energy:=by
       have h:=e.mul (Q6 (n^2))
       change Grow p (1*n^2) (n⁻¹^2*(z.X r).energy*n^2) at h
       rwa [dbr,mul_right_comm,<-mul_pow,inv_mul_cancel₀ big.nonzero,one_pow,dbr] at h
     have h:=(w.pow 2).trans g
     apply big.mul_cancel_right (pow_ne_zero 3 big.nonzero)
     simpa only[dbr,<-pow_succ',<-pow_mul] using h
   have m:=(z.energy base r).shrink (N4 G (by decide:505000000<=506000000))
   exact LA (m.mul_left ((VV G).grow.powOne 2)) u
 · intro u
   have t:(Much (dGoal G) (f4 (z.X {u}) (Q 503500002)) 1):=
     z.soot _ (i:=503500000) (by decide) (by decide) (by (apply M4 <;> first | positivity | linarith only [(Q_large 503500000).1,uO {u},Wl u,U5 (HFinset.card (ink {u}))]))
   have k:Q 503500002<=clip/2:=by
     rw[le_div_iff₀ (by norm_num)]
     exact(Q_gap (by decide:503500002<504000000)).leftDrop
       ((J6 _).mulOne (.twoBound _)) (UW _)
   have h:=((z.zBr base u clip _ (qDeep G (by decide:503500002<=510000000)) k).shrink
     (N4 G (by decide:503500000<=506000000))).trans (C5 t).le
   rwa [AlmostLE,sub_zero,max_eq_left (tI _ _)] at h
 · intro u
   have t:(Much (MH G) (f4 (z.X {u}) (Q 500000002)) 1):=
     z.soot _ (i:=500000000) (by decide) (by decide) (by (apply M4 <;> first | positivity | linarith only [(Q_large 500000000).1,uO {u},Wl u,U5 (HFinset.card (ink {u}))]))
   have k:Q 500000002<=warm/2:=by
     rw[le_div_iff₀ (by norm_num)]
     exact(Q_gap (by decide:500000002<501000000)).leftDrop
       ((J6 _).mulOne (.twoBound _)) (UW _)
   have h:=((z.zBr base u warm _ (qDeep G (by decide:500000002<=510000000)) k).shrink
     (N4 G (by decide:500000000<=506000000))).trans (C5 t).le
   rwa[AlmostLE,sub_zero,max_eq_left (tI _ _)] at h
end Stock
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.start-> MB
namespace OAI.NumberTheory
open RankCircuits.NSA.Pin21
namespace RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab HX.Obj Tally Lookup
variable{I A B:SB.{0}}
def Wp(e:Patch I A) (f:Patch A B):Patch I B:=(by refine(im (ad (ad (ad (ad (ad MB I) A) B) e) f) _).pick ?_;exact(λρ=>Function.Embedding.trans ρ.1.2 ρ.2))
section
open NSA.ShelfModel NSA.Transfer NSA.Tiny
lemma qe4{j:ShelfModel.Stage}{X Y:Sample->Type}(x:Rep j I X)(y:Rep j A Y):Rep j (Patch I A) (λi=>X i ↪ Y i):=
 zt (zm (zm zk x) y)
lemma qfz{j:ShelfModel.Stage}{X Y Z:Sample->Type}(x:Rep j I X)(y:Rep j A Y)(z:Rep j B Z){e:Patch I A}{f:Patch A B}{E:∀i,X i ↪ Y i}{F:∀i,Y i ↪ Z i}(u:Rep j e E)(v:Rep j f F):
  Rep j (Wp e f) (λi=>(E i).trans (F i)):=
 zr (zm (zm (zm (zm (zm zk x) y) z) u) v)
lemma qfI{j:ShelfModel.Stage}{X Y:Sample->Type}(x:Rep j I X)(y:Rep j A Y){e:Patch I A}{p:HPerm I}{E:∀i,X i ↪ Y i}{P:∀i,Equiv.Perm (X i)}(u:Rep j e E)(v:Rep j p P):
  Rep j (raise e p) (λi=>Equiv.Perm.viaEmbedding (P i) (E i)):=
 zr (zm (zm (zm (zm zk x) y) v) u)
lemma qge{X Y Z:Type}(e:X ↪ Y)(f:Y ↪ Z)(p:Equiv.Perm X):
   Equiv.Perm.viaEmbedding p (e.trans f) =
     Equiv.Perm.viaEmbedding (Equiv.Perm.viaEmbedding p e) f:=by
 apply Equiv.ext;intro x
 by_cases h:x∈Set.range f
 · obtain⟨x,rfl⟩:=h
   rw[Equiv.Perm.viaEmbedding_apply]
   by_cases k:x∈Set.range e
   · obtain⟨x,rfl⟩:=k
     rw[Equiv.Perm.viaEmbedding_apply]
     exact Equiv.Perm.viaEmbedding_apply p (e.trans f) x
   rw[Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ k]
   exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro⟨u,w⟩;exact k ⟨u,f.injective w⟩)
 rw[Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
 exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro⟨u,w⟩;exact h ⟨e u,w⟩)
lemma zlD(e:Patch I A)(f:Patch A B)(p:HPerm I):
  raise (Wp e f) p=raise f (raise e p):=by
 refine zc λ _=>zx I (zs Type) λX x=>zx A (zs Type) λY y=>
  zx B (zs Type) λZ z=>zd e (qe4 x y) λr E u=>
  zd f (qe4 (y.reidx r) (z.reidx r)) λs F v=>
  zd p (rep_equiv (x.reidx (r.comp s)) (x.reidx (r.comp s))) λt P w=>zb ?_
 have a:=x.reidx ((r.comp s).comp t)
 have b:=y.reidx ((r.comp s).comp t)
 have c:=z.reidx ((r.comp s).comp t)
 have m:=u.reidx (s.comp t)
 have n:=v.reidx t
 exact zf (ze (qfI a c (qfz a b c m n) w)
  (qfI b c n (qfI a b m w))) (λ _=>qge ..)
lemma qeI{j:ShelfModel.Stage}{X Y:Sample->Type}(x:Rep j I X)(y:Rep j A Y){e:Patch I A}{p:I}{E:∀i,X i ↪ Y i}{P:∀i,X i}(u:Rep j e E)(v:Rep j p P):
  Rep j (e p) (λi=>E i (P i)):=
 zr (zm (zm (zm (zm zk x) y) u) v)
lemma qfq(e:Patch I A)(f:Patch A B)(p:I):
  Wp e f p=f (e p):=by
 refine zc λ _=>zx I (zs Type) λX x=>zx A (zs Type) λY y=>
  zx B (zs Type) λZ z=>zd e (qe4 x y) λr E u=>
  zd f (qe4 (y.reidx r) (z.reidx r)) λs F v=>
  zd p (x.reidx (r.comp s)) λt P w=>zb ?_
 have a:=x.reidx ((r.comp s).comp t)
 have b:=y.reidx ((r.comp s).comp t)
 have c:=z.reidx ((r.comp s).comp t)
 have m:=u.reidx (s.comp t)
 have n:=v.reidx t
 exact zf (ze (qeI a c (qfz a b c m n) w)
  (qeI b c n (qeI a b m w))) λ _=>rfl
end
def DK:Patch Pairing Dot:=
 (by refine(im (ad (ad (ad MB Block) Pairing) first) _).pick ?_
     exact(λρ=>⟨λx=>(ρ.2,x),λ _ _ e=>HY Prod.snd e⟩))
def place(k:Seats I):FieldPatch J I Dot:=
 Wp (Wp k active) DK
lemma qfG(x:Pairing):DK x=dot x:=by
 refine(ask (ad (ad (ad (ad MB Block) Pairing) first) x) _).use ?_
 intro;rfl
lemma zfR(k:Seats I)(j i):
  slotAt (place k) j i=dot (ipair live (k (ipair j i))):=by
 have g (a:Bank):active a=ipair live a:=by
  refine(ask (ad (ad MB (QN 506000000)) a) _).use ?_
  intro;rfl
 rw[slotAt_apply,place,qfq,qfq,qfG,g]
open NSA.ShelfModel NSA.Transfer NSA.Tiny
lemma qf0{j:ShelfModel.Stage}{X:Sample->Type}{N:Sample->ℕ}(x:Rep j I X)(n:Rep j J N){p:HPerm I}{P:∀i,Equiv.Perm (X i)}(v:Rep j p P):
  Rep j (reindex p) (λi=>Equiv.prodCongr (Equiv.refl (Fin (N i))) (P i)):=
 zr (zm (zm (zm zk n) x) v)
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> oI,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab HX.Obj Tally
section
open Lookup
variable{I A B:NSA.Obj.{0}}
section
open NSA.ShelfModel NSA.Transfer NSA.Tiny
abbrev qg4(A:Type):=Equiv.Perm (A->Bool)
lemma qe3{I U:oI.{0}}{n:nF ℕ}{j:ShelfModel.Stage}{A B:Sample->Type}{N:Sample->ℕ}(h:Rep j I A)(g:Rep j U B)(k:Rep j n N){e:FieldPatch n I U}{E:∀i,Fin (N i)×A i ↪ B i}(r:Rep j e E){p:HPerm (Packet I)}{P:∀i,qg4 (A i)}(q:Rep j p P):
  Rep j (echo e p) (λi=>Local.echo (E i) (P i)):=
 zr (zm (zm (zm (zm (zm zk h) g) k) r) q)
lemma qwJ(e:FieldPatch J I A)(p:HPerm I):
   echo e (sew p)=sew (raise e (reindex p)):=by
 refine zc λ _=>zx I (zs Type) λX x=>zx A (zs Type) λY y=>
   zx J (zs ℕ) λN n=>zd e (qe4 (rep_prod (rep_hfin n) x) y) λs E u=>
   zd p (rep_equiv (x.reidx s) (x.reidx s)) λt P v=>zb ?_
 have a:=x.reidx (s.comp t)
 have b:=y.reidx (s.comp t)
 have c:=n.reidx (s.comp t)
 have h:=u.reidx t
 refine zf (ze (qe3 a b c h (rep_sew a v))
   (rep_sew b (qfI (rep_prod (rep_hfin c) a) b h (qf0 a c v)))) ?_
 intro i₀
 let p:=P i₀
 let e:=E (t i₀)
 apply Equiv.ext;intro x
 let r:=Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl _) p) e
 funext y
 change _=x (r.symm y)
 obtain⟨u,rfl⟩:=r.surjective y
 rw[r.symm_apply_apply]
 by_cases h:u∈Set.range e
 · obtain⟨⟨j,i⟩,rfl⟩:=h
   unfold r;rw[Equiv.Perm.viaEmbedding_apply]
   refine(Local.echo_at e (Equiv.arrowCongr p (Equiv.refl Bool)) x j (p i)).trans ?_
   change x (e (j,p.symm (p i)))=x (e (j,i))
   rw[Equiv.symm_apply_apply]
 rw[show r u=u from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
 exact Local.echo_off _ _ _ _ (λj i h'=>h ⟨(j,i),h'.symm⟩)
end
end
end RankCircuits.XTR.Player
end
end OAI.NumberTheory
end
