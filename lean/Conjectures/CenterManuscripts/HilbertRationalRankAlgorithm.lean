import Conjectures.Bsd.ClosureApexGateW28Reserve.AGApex
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGGate
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGStar
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P127
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P128
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd in
private theorem zzStar:ShaAvInitialBaseV1.BlockStarGoal:=
 ShaStarGoalOfRichStepV1 (ShaStarEuclideanOfFlatsV1 (ShaAvHwFlatsApiOfP443V1 UpperFlatsHwAssembledV1 UpperFlatsEucInductionV1 ShaAvP443FlatsIndstepV1)) ShaStarFlatsInnerTripodV1 ShaStarGrowStepV1
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Scale-> TD
namespace OAI.NumberTheory
section
section
open RankCircuits.NSA.Pin21 RankCircuits.NSA Pin21
namespace EllipticRank.PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
open scoped Classical
section
variable(I:Type)
end
end PlateBuild
end EllipticRank
end
end
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Plot renaming reindex->qi
open RankCircuits.NSA.Plot renaming app->qa
open RankCircuits.NSA renaming plot_fun->qf
open RankCircuits.NSA.Transfer.Prog renaming plot_read->qr
open RankCircuits.NSA.Transfer.Prog renaming plot_push->qs
open RankCircuits.NSA renaming legal_auto->ql
open RankCircuits.NSA renaming plot_proof->qp
open RankCircuits.NSA Pin21
namespace EllipticRank.PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
abbrev Pass(p:Plate h X) (A:Wire D):=Card (budget p) (port A)
def LG(E:Pass p A):File p:=⟨E.g,E.ok⟩
def MG(E:Pass p A):W0 p A:=⟨E.x,E.good⟩
def flag(E:Pass p A):=scope (LG E) (MG E)
lemma legal_flag:LD (@flag D G kx C h X p):=by
 unfold flag LG MG;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>qa (qa (qa (qQc J_1) (qi ‹AD x› r)) (plot_subtype_mk (qa (qa (Card.Ig J_1) (qa (qPP J_1) (qi ‹AD x› r))) ‹AD x_1›))) (plot_subtype_mk (qa (qa (Card.legal_x J_1) (qa (qPP J_1) (qi ‹AD x› r))) ‹AD x_1›))
lemma ZE(E:Pass p A):p.Tight (flag E):=zHT ..
lemma qBq (E:Pass p A) (i):flag (E.into i)=flag E :=
 zuv i (d:=0) (by (exact J2 _ _)) (LG E) (MG E)
lemma qBp (E:Pass p A) (f:Arr A B):
  flag ((motor p).image E f)=(run h X f).image (flag E) :=
 zuy (LG E) (MG E) f
lemma UM(g:File p):(motor p).cost g.val=price g:=e8 g
lemma Dy (g:File p) (x:W0 p A):
  (motor p).cost (g.val ⊔ {see (eye A) 0 x.val}) =
  (motor p).cost g.val+p.length (scope g x):=by
 let c:=check (zLA p A) (d:=0) (by (exact J2 _ _)) x
 rw [UM]
 exact(UM (merge g (unit c))).trans (price_width _ c x rfl)
lemma cost_full (E:Pass p A):
  (motor p).cost (E.full (eye A))=(motor p).cost E.g+p.length (flag E) :=
 Dy (LG E) (MG E)
lemma dim_zone (E:Pass p A):((motor p).zone E).dim=p.length (flag E):=by
 change (motor p).cost (E.full (eye A)) - (motor p).cost E.g=_
 rw[cost_full];abel
lemma Ey (E:Pass p A) (i):
 (motor p).cost (E.into i).g=(motor p).cost E.g:=(motor p).inPlug E.ok i
lemma qqd (g k:File p) (x y:W0 p A) {U}
  (i:g.val.On U) (j:k.val.On Uᶜ) (m:x.val.On U) (n:y.val.On Uᶜ):
  (motor p).cost ((merge g k).val ⊔ {see (eye A) 0 (less x y).val}) =
   (motor p).cost g.val+(motor p).cost k.val+p.length (scope g x⊔scope k y):=by
 rw[Dy,UM,UM,UM,zi2 i j,zuw i j m n]
lemma qqL {E F:Pass p A} {U} (i:F.On U) (j:E.On Uᶜ):
  (motor p).cross (eye A) E F =
  (motor p).cost F.g+(motor p).cost E.g+p.length (flag F⊔flag E):=by
 rw [Market.cross,Card.lock,←sup_assoc,sup_comm E.g F.g]
 exact qqd (LG F) (LG E) (MG F) (MG E) i.1 j.1 i.2 j.2
lemma toll (E F:Pass p A):
  (motor p).toll (eye A) E F=p.length (flag E⊔flag F) - p.length (flag F):=by
 rw [Market.toll,
  qqL (F.wE _) ((E.wE _).mono LR),Ey,Ey,
  cost_full,qBq,qBq,sup_comm (flag F)]
 abel
lemma zone_le (E F:Pass p A):
  (motor p).zone E<=(motor p).zone F ↔
   p.length (flag E⊓flag F)=p.length (flag E):=by
 rw [Motor.zone_le (motor p) E F]
 change (motor p).toll (eye A) E F=0↔_
 rw [toll]
 have e:=p.length_modular (ZE E) (ZE F)
 constructor <;> intro z <;> linarith only[e,z]
lemma zone_mono {E F:Pass p A} (i:flag E<=flag F):
 (motor p).zone E<=(motor p).zone F:=by rw[zone_le,inf_eq_left.mpr i]
lemma zone_eq {E F:Pass p A} (e:flag E=flag F):
  (motor p).zone E=(motor p).zone F :=
 UJ (zone_mono e.le) (zone_mono e.ge)
lemma qRn {U V W:(on h X A).Sub}
  (u:p.Tight U) (v:p.Tight V) (w:p.Tight W)
  (i:p.length (U⊓V)=p.length U) (j:p.length (U⊓W)=p.length U):
  p.length (U⊓(V⊓W))=p.length U:=by
 apply UJ (p.length_mono (p.tight_inf u (p.tight_inf v w)) u inf_le_left)
 have k:=qJn v (p.tight_inf u w) u inf_le_left
 rw [inf_comm V U,inf_left_comm V U W,i,j] at k
 linarith only[k]
lemma zone_inf {E F K:Pass p A} (e:flag K=flag E⊓flag F):
  (motor p).zone K=(motor p).zone E⊓(motor p).zone F:=by
 apply UJ (le_inf (zone_mono (e.le.trans inf_le_left))
  (zone_mono (e.le.trans inf_le_right)))
 suffices ∀ Y:(motor p).model.Zone A,
   Y<=(motor p).zone E->Y<=(motor p).zone F->Y<=(motor p).zone K from
  this _ inf_le_left inf_le_right
 intro Y
 obtain ⟨B,rfl⟩:=(motor p).gH Y
 rw [zone_le B E,zone_le B F,zone_le B K,e]
 exact qRn (ZE B) (ZE E) (ZE F)
def signal {r:Sensor (port A)} (hr:Valid p r) :=
 unit (check hr (d:=0) (by (exact J2 _ _)) (generic p A))
lemma zAP (l:Line R) {r:Sensor (port A)} (hr:Valid p r):
  sol l (signal hr)=(scan l (generic p A)).preimage (qjk p A r):=by
 rw[signal,BQ,EL _ _ (generic p A) rfl]
def assign {r:Sensor (port A)} (hr:Valid p r):Pass p A :=
 ⟨_,_,(signal hr).prop,(generic p A).prop⟩
set_option maxHeartbeats 700000 in
lemma qN1:LD (@assign D G kx C h X p):=by
 unfold assign signal unit check;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a_1=>qf λJ_2 r_1 x_2 a_2=>(qa (qa (qa (qa (qa (Card.legal_mk J_2) (qa (qPP J_2) (qa (T3 a J_2) (qa (G4 r J_2) (qa (G4 r_1 J_2) (XX J_2):):):):):) (qr ((ρ:(_:PUnit.{1})×Type 1)×ρ.2) (λρ=>Finset ρ.1.2) (λρ=>{ρ.2}) (qs ((_:PUnit.{1})×Type 1) (λρ=>ρ.2) (ql _ J_2) (qr ((ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Sensor ρ.2)×ℝ)×Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (λρ=>Alphabet.Claim ρ.1.1.1.1.2) (λρ=>{ target:=ρ.1.1.1.2,sensor:=ρ.1.1.2,offset:=ρ.1.2,expr:=ρ.2 }) (qs ((_:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Sensor ρ.2)×ℝ) (λρ=>Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (qs ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Sensor ρ.2) (λρ=>ℝ) (qs ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target) (λρ=>ρ.1.2.Sensor ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>ρ.2.Target) (ql _ J_2) (qa (qPP J_2) (qa (T3 a J_2) (qa (G4 r J_2) (qa (G4 r_1 J_2) (XX J_2):):):):)) (qa (T3 a_1 J_2) (qa (G4 r_1 J_2) (XX J_2):):)) (ql (0:NSA.Obj.El (ND ℝ)) J_2)) (plot_val (qa (qO2 J_2) (qa (T3 a J_2) (qa (G4 r J_2) (qa (G4 r_1 J_2) (XX J_2):):):):)))))):) (plot_val (qa (qO2 J_2) (qa (T3 a J_2) (qa (G4 r J_2) (qa (G4 r_1 J_2) (XX J_2):):):):)):) (qp λi=>Subtype.prop (signal (x_2 i))):) (qp λi=>Subtype.prop (generic p (x (ieval r (ieval r_1 i))))):)
lemma qBo {r:Sensor (port A)} (hr:Valid p r):
   flag (assign hr)=qjk p A r:=by
 change scope (signal hr) (generic p A)=_
 apply UJ
 · rw [scope,reach,zAP,C9]
 · refine le_trans ?_ (eH (rX A))
   rw [reach,zAP,zt9]
   rw [Obj.Sub.le_iff]
   exact λx s=>Hom.mem_image.mpr ⟨x,Hom.mem_preimage.mpr (by simpa),by simp⟩
lemma qy0 {P:Probe} (A:P->Wire D)
  {U:∀ i,(on h X (A i)).Sub} (t:∀ i,p.Tight (U i))
  (ha:LD A) (hu:LD U):
  ∃ E:∀ i,Pass p (A i),LD E /\ ∀ i,flag (E i)=U i:=by
 obtain ⟨r,_,hr,e⟩:=encode p A t ha hu
 exact⟨λi=>assign (hr i),by exact λI=>qf λJ r_1 x a=>qa (qa (qa (qN1 J) (qa (ha J) a)) (qa (‹LD r› J) a)) (qp λi=>hr (x i)),λi=>(qBo _).trans (e i)⟩
lemma exhibit {U:(on h X A).Sub} (t:p.Tight U):∃ E:Pass p A,flag E=U:=by
 obtain ⟨_,_,e⟩:=qy0 (λ _:Probe.solo=>A) (λ _=>t) (PW _) (PW _)
 exact⟨_,e (std .unit)⟩
open scoped Classical
def dJ (p:Plate h X) {A:Wire D} (U:(on h X A).Sub) :=
 if t:p.Tight U then (motor p).zone (exhibit t).choose
 else (motor p).zone (assign (zLA p A))
lemma dE (E:Pass p A):dJ p (flag E)=(motor p).zone E:=by
 rw [dJ,dite_eq_left (ZE E)]
 exact zone_eq (exhibit (ZE E)).choose_spec
def strict (p:Plate h X):p.Strict where
 K:=(motor p).model
 pass:=dJ p
 legal_pass:=by
  refine T4 λ _ A0 h0=>A4 λ _ s U0 h1=>A4 λP r t ht => ?_
  let A:=λi=>A0 (s (r i))
  have hA:AD A:=(h0.reindex s).reindex r
  let U:=λi=>U0 (r i)
  have hU:AD U:=h1.reindex r
  obtain ⟨E,hE,e⟩:=qy0 A t hA.asLegal hU.asLegal
  have:(λi=>dJ p (U i))=λi=>(motor p).zone (E i) :=
   funext λi=>(HY (dJ p) (e i).symm).trans (dE (E i))
  change AD (λi=>dJ p (U i))
  rw [this];exact ((Motor.legal_zone (motor p) P).app hA).app ((hE P).app (XX P))
 dim_pass t:=by
  obtain ⟨_,rfl⟩:=exhibit t
  rw [dE,dim_zone]
 pass_inf t v:=by
  obtain ⟨_,rfl⟩:=exhibit t
  obtain ⟨_,rfl⟩:=exhibit v
  obtain ⟨_,e⟩:=exhibit (p.tight_inf t v)
  rw [←e,dE,dE,dE,zone_inf e]
 pass_image f _ t:=by
  obtain ⟨E,rfl⟩:=exhibit t
  rw [←qBp E f,dE ((motor p).image E f),dE E]
  exact ((motor p).qJk E f).symm
 onto ha _ hv:=by
  obtain ⟨E,hE,rfl⟩:=(motor p).GP hv
  exact⟨λi=>flag (E i),by exact λI=>qf λJ r x a=>qa (qa (legal_flag J) (qa (ha J) a)) (qa (hE J) a),λi=>ZE _,λi=>dE _⟩
lemma build:Plate.Theorem:=λp=>⟨strict p⟩
end EllipticRank.PlateBuild
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
open scoped Classical
def toe(r:G.R):=min 1 r.val/Q 0
def radius(r:G.R) (n:(ND ℕ)):=min 1 (max 0 (toe r*H3 n))
lemma FB (r:G.R) (n:(ND ℕ)):
  0<=radius r n/\radius r n<=1:=
 ⟨le_min XZ (KJ ..),dcB ..⟩
def share (S:Mask) (n:(ND ℕ)):(ND ℝ):=
 ((n:(ND ℝ))+1/Q 0)^2/((HFinset.card S:(ND ℝ))+1)^3
def echo (Z:Cube V) (r:G.R) (S:Mask) (n:(ND ℕ)):=
 ex (Z S) (Z ∅) (G.res (radius r n))
def prize (Z:Cube V) (r:G.R) (S:Mask) (n:(ND ℕ)):=
 G.res (share S n)*echo Z r S n^2
abbrev Candidate:=(ProdObj Mask (HFin (bank+1)))
instance:root.Small (HFin (bank+1)):=W3 (by
 rw[G8,QW];exact Scale.Mod.add root_cmp.2 root.mod_one)
lemma Tk:(1:ND ℝ)<=Q 0:=(Q_large 0).2.le_one (ddu _)
lemma zkA:ledgerD.Mod (Q 0):=
 X3 (QS_cmp _).2 (daV.monotone (by decide:0<=510000000))
lemma zkB(G:TD):G.Mod (1/Q 0):=Grow.divOne (Q6 _) Tk
lemma tD (n:ND ℕ):0<(n:ND ℝ)+1/Q 0:=
 (add_pos_of_nonneg_of_pos (U5 _) (one_div_pos.mpr (ddu _)))
lemma iL (S:Mask) (n:ND ℕ):0<share S n:=
 ddK (pow_pos (tD _) _) (daS.trans_le (YM _))
lemma tX (S:Mask) {n:ND ℕ} (h:n<=bank):ledgerD.Mod (share S n):=by
 have a:ledgerD.Mod n:=C1 (X3 root_cmp.2 root_le_ledger)
  (U5 _) (dbJ.mpr h)
 exact Grow.divOne (ddn (a.add (zkB _)) _) (YM _)
lemma zxx (S:Mask) (n:ND ℕ):ledgerD.Mod (share S n)⁻¹:=by
 have e:ledgerD.Mod ((n:ND ℝ)+1/Q 0)⁻¹:=by
  refine C1 zkA (inv_pos.mpr (tD _)).le ?_
  rw[← one_div,UK (tD _),MV,mul_one_div,div_self (ddu _).ne']
  exact JU (TZ (ddu _).le (U5 _))
 have c:=EE root_le_ledger (UO S)
 unfold share;rw[inv_div,JJ,← inv_pow]
 exact dc6 (ddn (c.add ledgerD.mod_one) _) (ddn e _)
lemma Gm {x:ND ℝ} (u:G.Mod x) (v:G.Mod x⁻¹) (p:0<x):
   Grow 2 (G.res x).val x/\Grow 2 x (G.res x).val:=by
 have h:G.Tiny (x-(G.res x).val):=A1 u
 have k:Much G.v (2*((x - (G.res x).val)*x⁻¹)) 1:=
   ddW (h.mul_mod v) (Z5 _)
 rw[← AK,← JJ] at k
 obtain ⟨lo,hi⟩:=k.tinyBound
 have a:=(lt_div_iff₀ p).mp lo
 have b:=(deC p).mp hi
 exact ⟨(M4 (by linarith) (show (G.res x).val<=2*x by linarith)).trans
   ((Z5 _).leftOne _),
   (M4 p.le (show x<=2*(G.res x).val by linarith)).trans
   ((Z5 _).leftOne _)⟩
lemma zxw (u:ledgerD<=G) (S:Mask) {n:ND ℕ} (h:n<=bank):
  Grow 2 (G.res (share S n)).val (share S n)/\Grow 2 (share S n) (G.res (share S n)).val:=
 Gm ((tX _ h).mono u) ((zxx _ _).mono u) (iL _ _)
private lemma qd5:LD (λ S:Mask=>HFinset.card S):=
 T4 λ Q _ h=>M1 _ _ _ (X1 _ _ (C4 _ Q) h)
private lemma qdY:LD share:=by
 refine T4 λ _ _ h=>A4 λ W u _ hn=> ?_
 have a:=U2 (λ n:ℕ=>(n:ℝ)) hn
 have b:=U2 (λ n:ℕ=>(n:ℝ)) (qd5.map (h.reindex u))
 have c:=G2 (λ x y:ℝ=>x+y) a (C4 (1/Q 0) W)
 have d:=G2 (λ x y:ℝ=>x+y) b (C4 (1:ND ℝ) W)
 exact G2 (λ x y:ℝ=>x/y)
  (U2 (λ x:ℝ=>x^2) c) (U2 (λ x:ℝ=>x^3) d)
set_option maxHeartbeats 320000 in
lemma contest (coarse:ledgerD<=G) {Z:Cube V} (lz:LD Z) (r:G.R):
   ∃ S n,S ⊆ deck/\n<=bank /\ ∀ T,T ⊆ deck -> ∀ m,m<=bank →
    prize Z r T m<=prize Z r S n:=by
 let ok (S:Mask):=if S ⊆ deck then S else ∅
 have lok:LD ok:=by exact λ I=>A4 λ J r x a=>plot_ite (plot_internal_forall (Transfer.Prog.plot_readType _ _ (C4 (Transfer.Prog.push PUnit.{1} (λ ρ=>ℕ) (ND ℕ) Transfer.Prog.empty cols) J)) (A4 λ J_1 r x_1 a=>B1 (B1 (legal_forall_proof J_1) (Transfer.Prog.plot_readProp _ _ (X1 _ _ (X1 _ _ (C4 (Transfer.Prog.push PUnit.{1} (λ ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) J_1) (B1 (T3 ‹Plot x› J_1) (B1 (G4 r J_1) (XX J_1)))) ‹Plot x_1›))) (A4 λ J_2 r_1 x_2 a=>Transfer.Prog.plot_readProp _ _ (X1 _ _ (C4 (Transfer.Prog.push ((_:PUnit.{1})×Type) (λ ρ=>Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (λ ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) deck) J_2) (B1 (T3 ‹Plot x_1› J_2) (B1 (G4 r_1 J_2) (XX J_2))))))) ‹Plot x› (C4 ∅ J)
 have:Nonempty Candidate:=by unfold Candidate Mask;(refine (ask (ad (ad MB cols) (SlackN 700000000)) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);infer_instance
 let offer (c:Candidate):=prize Z r (ok (ifst c)) (hval (isnd c))
 have ms (S:Mask) (n:HFin (bank+1)):G.Mod (share S (hval n)):=by
   have h:hval n<=bank:=by (refine (ask (ad (ad MB (SlackN 700000000)) n) _).use ?_;rintro ⟨⟨_,cap0⟩,n⟩);exact Nat.le_of_lt_succ n.isLt
   exact (tX S h).mono coarse
 have ofr:LD offer:=by
   have ls:=qdY
   have lr:LD (radius r):=by
    refine T4 λ W _ hn=> ?_
    have a:=U2 (λ n:ℕ=>(n:ℝ)) hn
    have b:=G2 (λ (x:ℝ) (n:ℕ)=>x^n) a (C4 wind W)
    have c:=G2 (λ x y:ℝ=>x*y) (C4 (toe r) W) b
    have d:=G2 (λ x y:ℝ=>max x y) (C4 (0:ND ℝ) W) c
    exact G2 (λ x y:ℝ=>min x y) (C4 (1:ND ℝ) W) d
   have me n:G.Mod (radius r n):=by (exact M4 ((FB r n).1) ((FB r n).2))
   change LD (λ c:Candidate=>
    G.res' _ (ms (ok (ifst c)) (isnd c)) *
     ex (Z (ok (ifst c))) (Z ∅) (G.res' _ (me (hval (isnd c))))^2)
   refine T4 λ Q _ hc=> ?_
   have s:=lok.map (legal_ifst.map hc)
   have n:=legal_hval.map (legal_isnd.map hc)
   have p:=(ls.map s).app n
   have u:=((qOR.map (C4 V Q)).app (lz.map s)).app
    (lz.map (C4 ∅ Q))
   exact (Scale.legal_mul.map ((Scale.legal_res'.map p).app (E5 _))).app
    ((Scale.legal_pow 2).map (u.app
     ((Scale.legal_res'.map (lr.map n)).app (E5 _))))
 obtain ⟨c,k⟩:=ofr.exists_max
 refine ⟨ok (ifst c),hval (isnd c),?_,?_,λ T t m h=> ?_⟩
 · exact show ok (ifst c) ⊆ deck from by unfold ok;split;assumption;(refine (ask (ad (ad MB cols) deck) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);simp
 · exact show hval (isnd c)<=bank from by (refine (ask (ad (ad (ad MB (SlackN 700000000)) cols) c) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,c⟩);exact Nat.le_of_lt_succ c.2.isLt
 · obtain ⟨p,rfl⟩:∃ p:HFin (bank+1),hval p=m:=by (revert h;refine (ask (ad (ad MB m) (SlackN 700000000)) _).use ?_;rintro ⟨⟨_,m⟩,cap1⟩ h);exact ⟨⟨m,Nat.lt_succ_of_le h⟩,rfl⟩
   simpa[offer,ok,t] using k (ipair T p)
structure Winner (V:C.Obj) (f:File) where
 Z:Cube V
 r:G.R
 S:Mask
 n:(ND ℕ)
 coarse:ledgerD<=G
 raw:Raw f Z r
 subset:S ⊆ deck
 cap:n<=bank
 best:∀ T,T ⊆ deck -> ∀ m,m<=bank->prize Z r T m<=prize Z r S n
lemma winner (coarse:ledgerD<=G) (go:Gossip V) (np:NoPort V) (f:File):
  ∃ W,Stack V W/\Nonempty (Winner W f):=by
 obtain ⟨W,Z,r,s,h⟩:=raw coarse go np f
 obtain ⟨S,n,d,b,m⟩:=contest coarse h.legal r
 exact⟨W,s,⟨⟨_,_,_,_,coarse,h,d,b,m⟩⟩⟩
end RankCircuits.XTR.Reef
end
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
open Grid
lemma qds {I:SB.{0}} {x y z w:I->V.Flag}
  (lx:LD x) (ly:LD y) (lz:LD z) (lw:LD w):
  LD (λ i=>(x i).quadGap (y i) (z i) (w i)):=
 T4 λ Q _ hi=>((((Flag.legal_quadGap.map (C4 V Q)).app
  (lx.map hi)).app (ly.map hi)).app (lz.map hi)).app (lw.map hi)
lemma Dock.locate {s} (h:Dock f X m s)
   {U K:SB.{0}} [locTier.Small U] (w:Grid U K A Reed Reed)
   (l:Menu U) (p:∀ g,g∈l->push w g∈f)
   (off:∀ a,Off s (block w a)) (c:∀ a,HFinset.card (block w a)=HFinset.card a):
   Located ledgerD locPrice locTier LocStep V l (drag w (reset X)):=by
 have lx:LD X:=h.surf.legal
 have lr:=qP0 lx
 have ly:=jT w (reset X) lr
 have z:drag w (reset X) ∅ = λ _=>0:=by funext;simp [drag]
 have rd:Reads (reset X):=by
   intro a x y t;unfold reset;split
   · rfl
   exact h.surf.reads a x y t
 refine ⟨h.surf.mass,h.large,ly,Nc w rd,by rw[z];intros;rfl,
   ?_,?_,?_,?_,?_,?_⟩
 · intro a g v ok
   apply qEQ (Nc w rd) ok
   intro u
   rw[qvT w rd lr]
   obtain ⟨v₁,v₂⟩:=zks w u
   exact h.gate _ _ (p g v) ⟨v₁,.inr v₂⟩
 · intro a q
   change Small _ _ (d2 (drag w _ a) _)
   rw[qvV w rd lr]
   exact h.perm _ _
 · intro a b v d r
   let y:=drag w (reset X)
   rw[show ravg (λ x=>(y a x).quadGap (y b x) (y v x) (y d x)) =
    gap (y a) (y b) (y v) (y d) by unfold Kayak.gap d2;refine Sums.pointwise _ _ false (Sums.self _ _ (qds (ly.app (C4 a)) (ly.app (C4 b)) (ly.app (C4 v)) (ly.app (C4 d)))) (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (y5 ly a b)) (Sums.self _ _ (y5 ly b v))) (Sums.self _ _ (y5 ly v d))) (Sums.self _ _ (y5 ly d a))) (Sums.self _ _ (y5 ly a v))) (Sums.self _ _ (y5 ly b d))) True.intro ?_;intro;rfl,
    qvS w rd lr]
   exact h.smooth _ _ _ _ ⟨rect w r,off _,off _,off _,off _⟩
 · intro i
   obtain ⟨j,e⟩:∃ j:A,block w {i} = {j}:=by
    have u:=c {i}
    (revert u;refine (ask (ad (ad (ad (ad (ad (ad (ad (ad MB A) K) U) chunks) height) G3) w) i) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,U⟩,cap3⟩,cap4⟩,cap5⟩,w⟩,i⟩ u)
    exact Finset.card_eq_one.mp (u.trans (by simp))
   change ¬ Small _ _ (d2 (drag w (reset X) {i}) (λ _=>0))
   rw[← z,Mc w rd lr,e,empty]
   exact h.active _
 · intro a
   change (Grow locPrice.v ((d2 (drag w (reset X) a) (λ _=>0)/V.dim).val^2) _)
   rw[← z,Mc w rd lr,empty,← c a]
   exact h.growth _
 · intro a _ _ u v
   change Small _ _ (ex (drag w (reset X) a) (λ _=>0) _)
   rw[← z,kT w rd lr]
   exact h.tail _ u (by rw[c];exact v)
end RankCircuits.XTR.Reef
section
open RankCircuits.Growth
section
open RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
lemma qvl {x y z:ND ℝ} (h:Grow z x y) (n:y≠0):
 Grow z (x/y) 1:=by simpa only[← JJ,div_self n] using h.mul (Q6 y⁻¹)
lemma zC2 {x y z:ND ℝ} (h:Grow z (x^2) (y^2)):
   Grow z x y:=by
 by_cases n:y=0
 · rw[n] at h ⊢; rw[zero_pow (by decide:(2:ℕ)≠0)] at h
   have:=h.eq_zero
   have this:=sq_eq_zero_iff.mp this
   rw[this];exact Q6 _
 have d:=qvl h (pow_ne_zero _ n)
 rw[← div_pow] at d
 have q:=Grow.sqrtBound d (deM (x/y)) (by rw[sq_abs,max_eq_left (KU _)])
 have l:=(ddf (abs_abs _).ge).trans q
 simpa only[div_mul_cancel₀ _ n] using l.leftOne y
lemma qle {x y z t:ND ℝ} (h:Grow z (x*t) (y*t)) (n:t≠0):Grow z x y:=by
 simpa only[AK,mul_inv_cancel₀ n,XU] using h.mul (Q6 t⁻¹)
lemma zpP {x:ND ℝ} (u:G.Mod x) (p:0<=x):Grow 2 (G.res x).val x:=by
 by_cases z:G.Tiny x
 · have n:G.res x=0:=Scale.res_eq (by rw[T1];exact C5 z)
   rw[n,T1];exact Grow.zero _
 exact (Gm u (dbj z)
   (p.lt_of_ne (λ e=>z (by rw[← e];exact G.tiny_zero)))).1
lemma NP (G:TD) (r:G.R) (n):G.Mod (radius r n):=
 M4 (FB ..).1 (FB ..).2
lemma eY {r:G.R} (a:0<r):0<toe r:=
 ddK (lt_min daS (show 0<r.val from a)) (ddu _)
lemma zIM {r:G.R} (n:¬ ledgerD.Tiny r.val):ledgerD.Mod (toe r)⁻¹:=by
 unfold toe;rw[inv_div,JJ];refine zkA.mul ?_
 rcases le_total 1 r.val with e|e
 · rw[min_eq_left e,inv_one];exact ledgerD.mod_one
 rw[min_eq_right e];exact dbj n
lemma bankOne:(1:ND ℕ)<=bank:=(dbJ (α:=ℝ)).mp (by rw[QW];exact J7)
lemma Dv (n:ND ℕ) {b:ND ℝ} (h:(n:ND ℝ)<=b) (u:1<=b):
  Grow 2 ((n:ND ℝ)+1/Q 0) b:=
 Grow.add (M4 (U5 _) h)
  ((Grow.divOne (Q6 (1:ND ℝ)) Tk).trans
   (M4 XZ u))
lemma zxv (S:Mask) {n:ND ℕ} (h:n<=bank):
  Grow 2 (share S n) ((bank:ND ℝ)^2):=by
 refine (M4 (iL S n).le
  (div_le_self (KU _) (YM _))).trans ?_
 exact(Dv n (dbJ.mpr h) J7).pow _
namespace Winner
variable{f:File}(w:Winner V f)
lemma zx6 (S n):
  0<=echo w.Z w.r S n/\echo w.Z w.r S n<=d2 (w.Z S) (w.Z ∅):=by
 have lz:LD w.Z:=w.raw.legal
 refine ⟨YF _ (lz.app (C4 S)) (lz.app (C4 ∅)), ?_⟩
 rw[← ex_zero];unfold echo;refine FT ?_ (lz.app (C4 S)) (lz.app (C4 ∅))
 rw[← G.res_zero]
 exact(J3 G.mod_zero (NP G w.r n)).mpr (.of_le (FB ..).1)
lemma upper (S):d2 (w.Z S) (w.Z ∅)<=V.dim:=by
 have lz:LD w.Z:=w.raw.legal
 unfold d2;refine Sums.pointwise _ _ false (Sums.self _ _ (legE (lz.app (C4 S)) (lz.app (C4 ∅)))) (Display.probability _ _ _ rfl) True.intro ?_;intro i
 unfold e;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->0<=x/\x<=1->0<=y/\y<=1->(x - y)^2<=1 from (by have q1:= @dbT G κ C V (w.Z S i) (w.Z ∅ i) (stageOf (w.Z S i) (w.Z ∅ i));have q2:= @Stage.Eval.y G κ C V (w.Z S i) (w.Z ∅ i) (stageOf (w.Z S i) (w.Z ∅ i));have q3:= @Stage.dim G κ C V (w.Z S i) (w.Z ∅ i) (stageOf (w.Z S i) (w.Z ∅ i));have q4:=Stage.usingHyp _ (Stage.le (dem q1 q2) q3) (Stage.Two.hyp (EW q2 0 1)) (Raw.unit (@raw G κ C V f w) ∅ i);have q5:=Stage.usingHyp _ q4 (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q1 _ _)) (Raw.unit (@raw G κ C V f w) S i);exact C7 _ q5 q0))
 intro;intros;nlinarith
lemma better (S) (m:S ⊆ deck) (n:ND ℕ) (h:n<=bank):
  Grow 2 (share S n*(echo w.Z w.r S n).val^2)
   (share w.S w.n*(echo w.Z w.r w.S w.n).val^2):=by
 have e:=daJ.mpr (w.best S m n h)
 have p:0<=(G.res (share S n)).val:=
  show (0:G.R)<=_ from by
   rw[← G.res_zero]
   exact (J3 G.mod_zero ((tX S h).mono w.coarse)).mpr (.of_le (iL S n).le)
 unfold prize at e;simp only [T2,Scale.R.val_pow] at e
 exact ((zxw w.coarse S h).2.mul (Q6 _)).trans
  ((M4 (TZ p (KU _)) e).trans
   ((zxw w.coarse w.S w.cap).1.mul (Q6 _)))
private lemma qdL:Grow (2:ND ℝ) 4000000 1:=
 (M4 (g:=2) (show (0:ND ℝ)<=4000000 by norm_num)
   (show(4000000:ND ℝ)<=2^22 by norm_num)).trans ((Z5 _).powOne 22)
private lemma qew {r z:G.R} (hp:0<r) (s:Much 2 (z.val^2) r.val):
  4000000*z^2<=r:=by
 have y:4000000*z.val^2<=r.val:=(s.mul_lt qdL (show 0<r.val from hp)).le
 apply daJ.mp
 rw[T2,Scale.R.val_ofNat,Scale.R.val_pow]
 exact y
private lemma qeu {r D X e z:G.R} (hq:0<D)
  (a:r/1000000<=X/D) (b:X<=2*e+2*z^2*D)
  (v:4000000*z^2<=r):r*D<=4000000*e:=by
 have f:r/1000000*D<=X:=(le_div_iff₀ hq).mp a
 linarith only[b,f,GX v hq.le]
private lemma qev (r D X e z:G.R) (hp:0<r) (hq:0<D)
  (a:r/1000000<=X/D) (b:X<=2*e+2*z^2*D)
  (s:Much 2 (z.val^2) r.val):Grow 2 (r.val*D.val) e.val:=by
 have j:=qeu hq a b (qew hp s)
 have k:=daJ.mpr j
 rw[T2,T2,Scale.R.val_ofNat] at k
 have p:0<=r.val*D.val:=
  TZ (show 0<=r.val from hp.le) (show 0<=D.val from hq.le)
 exact(M4 (g:=2) p k).trans (qdL.leftOne _)
lemma zjr {i} (m:i∈deck) (b:d2 (w.Z {i}) (w.Z ∅) ≤
  2*echo w.Z w.r {i} 1+2*G.res (radius w.r 1)^2*V.dim)
  (d:Much 2 ((radius w.r 1)^2) w.r.val):
  Grow 2 (w.r.val*V.dim.val) (echo w.Z w.r {i} 1).val:=by
 have q:0<V.dim:=daS.trans_le w.raw.big
 have c:=zpP (NP G w.r 1) (FB w.r 1).1
 exact qev w.r V.dim (d2 (w.Z {i}) (w.Z ∅)) (echo w.Z w.r {i} 1)
  (G.res (radius w.r 1)) w.raw.pos q (w.raw.signal i m) b ((c.pow 2).trans_much d)
lemma NZ:
  (Grow 2 ((w.r.val*V.dim.val)^2) (share w.S w.n*(echo w.Z w.r w.S w.n).val^2)):=by
 obtain ⟨i,m⟩:∃ i,i∈deck:=by
  have h:0<HFinset.card deck:=by
   rw[aN];apply (hnatCast_lt (α:=ℝ)).mp
   rw[hnatCast_zero,nL];exact pow_pos (daS.trans_le J7) _
  (revert h;refine (ask (ad (ad MB cols) deck) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ h);exact Finset.card_pos.mp h
 have a:=w.better {i} (by (revert m;refine (ask (ad (ad (ad MB cols) deck) i) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,i⟩ m);simpa) 1 bankOne
 have lz:LD w.Z:=w.raw.legal
 have b:=qyN (w.Z {i}) (w.Z ∅) (G.res (radius w.r 1))
 rw[← echo] at b
 have c:HFinset.card ({i}:Mask)=1:=by (refine (ask (ad (ad MB cols) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);simp
 have d:(Much 2 ((radius w.r 1)^2) w.r.val):=by
  have y:=eY w.raw.pos
  have q:=(Q_large 0).2.invTiny.mul_cancel_right (show w.r.val≠0 from (show 0<w.r.val from w.raw.pos).ne')
  rw[FU,← div_eq_inv_mul] at q
  refine dey q (KU _) ?_
  have small:=FB w.r 1
  exact (show (radius w.r 1)^2<=radius w.r 1 by
   rw[sq];exact mul_le_of_le_one_right small.1 small.2).trans (by
   unfold radius;rw[qBG,XU,max_eq_right y.le]
   exact (dck ..).trans (LY (dck ..) (ddu _).le))
 have l:=w.zjr m b d
 have f:Grow 2 1 (share {i} 1):=by
  have k:(1:ND ℝ)<=2^3*share {i} 1:=by
   rw[share,c,QW]
   have h:(0:ND ℝ)<1/Q 0:=one_div_pos.mpr (ddu _)
   nlinarith only [h,KU (1/Q 0)]
  exact (M4 XZ k).trans (((Z5 _).powOne _).leftOne _)
 have e:=f.mul (l.pow 2);rw[FU] at e;exact e.trans a
lemma shock:0<echo w.Z w.r w.S w.n ∧
  ¬ ledgerD.Tiny (echo w.Z w.r w.S w.n).val ∧
  ledgerD.Mod (echo w.Z w.r w.S w.n).val:=by
 obtain ⟨j,z⟩:=w.zx6 w.S w.n
 have e:ledgerD.Mod (echo w.Z w.r w.S w.n).val:=
  C1 w.raw.mass j (z.trans (w.upper _))
 have l:0<V.dim:=daS.trans_le w.raw.big
 have u:¬ ledgerD.Tiny (echo w.Z w.r w.S w.n).val:=by
  intro t
  have h:=((t.mul_mod e).mul_mod (tX w.S w.cap))
  rw[← pow_two,WU] at h
  have hh:ledgerD.Tiny ((w.r.val*V.dim.val)^2):=w.NZ.weaken.trans_much h
  have i:=(dbj w.raw.pays).mul
   (Grow.divOne (Q6 _) (show 1<=V.dim.val from w.raw.big))
  rw[one_div,show w.r.val⁻¹*V.dim.val⁻¹=(w.r.val*V.dim.val)⁻¹ by ring] at i
  have t':=hh.mul_mod (ddn i 2)
  rw[← mul_pow,mul_inv_cancel₀ (show w.r.val*V.dim.val≠0 from (show 0<w.r.val*V.dim.val from PU w.raw.pos l).ne'),one_pow] at t'
  exact t' (Q6 _)
 exact⟨j.lt_of_ne (λ w=>u (by rw[← w,T1];exact ledgerD.tiny_zero)),u,e⟩
lemma mesh:HFinset.card w.S <= short:=by
 rw[← aN];have h:=w.subset;(revert h;refine(ask (ad (ad (ad MB cols) w.S) deck) _).use ?_;rintro⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ h);exact Finset.card_le_card h
lemma fits:0<w.n/\HFinset.card w.S<= G3:=by
 have a:=w.raw.growth _ w.subset
 unfold Kayak.cap at a
 let N:=(w.n:ND ℝ)+1/Q 0
 let B:=(HFinset.card w.S:ND ℝ)+1
 let Y:=w.r.val*V.dim.val
 have y:0<Y:=PU (show 0<w.r.val from w.raw.pos)
   (daS.trans_le (show 1<=V.dim.val from w.raw.big))
 have c:0<B:=add_pos_of_nonneg_of_pos (U5 _) daS
 have v:Grow 2 (echo w.Z w.r w.S w.n).val (Y*B):=by
   have r:=EE (root_le_ledger.trans w.coarse) (UO w.S)
   have g:Grow 2 ((G.res (HFinset.card w.S)).val+1) B:=
    Grow.add ((zpP r (U5 _)).trans
     (M4 (U5 _) (YZ XZ)))
     (M4 XZ (JU (U5 _)))
   have e:=(UK (daS.trans_le w.raw.big)).mp a
   have z:=daJ.mpr ((w.zx6 w.S w.n).2.trans e)
   have l:=(M4 (g:=(2:ND ℝ)) (show 0<=(echo w.Z w.r w.S w.n).val from w.shock.1.le) z)
   simp only [T2,Scale.R.val_pow,Scale.R.val_ofNat,dbX,Scale.R.val_one] at l
   rw[show (2:ND ℝ)^100*w.r.val*((G.res (HFinset.card w.S)).val+1)*V.dim.val =
    2^100*(Y*((G.res (HFinset.card w.S)).val+1)) by unfold Y;ring] at l
   exact l.trans ((((Z5 _).powOne _).leftOne _).trans ((Q6 Y).mul g))
 have d:Grow 2 B (N^2):=by
   have b:=w.NZ.trans ((Q6 _).mul (v.pow 2))
   change Grow 2 (Y^2) (N^2/B^3*(Y*B)^2) at b
   have l:=b.mul (Q6 B)
   rw[WU (Y^2),show N^2/B^3*(Y*B)^2*B=N^2*Y^2 by field_simp [c.ne'] <;> ring] at l
   exact qle l (pow_ne_zero _ y.ne')
 constructor
 · by_contra! z
   have n:w.n=0:=UJ z (by generalize w.n=a;(refine (ask (ad MB a) _).use ?_;rintro ⟨_,a⟩);simp)
   have l:=(M4 XZ (show 1<=B from JU (U5 _))).trans d
   unfold N at l;rw[n,hnatCast_zero,zero_add,one_div] at l
   have t:=(Q_large 0).2.invTiny
   rw[pow_two] at l;exact (t.mul_bounded t.grow) l
 apply (dbJ (α:=ℝ)).mp
 rw[Fd]
 have b:Grow 2 (HFinset.card w.S:ND ℝ) ((bank:ND ℝ)^2):=
   (M4 (U5 _) (YZ XZ)).trans
    (d.trans ((Dv _ (dbJ.mpr w.cap) J7).pow _))
 have p:=pow_pos (daS.trans_le J7) 2
 have t:=((Q_Slack_gap 700000001).toWeaker.mul_cancel_right p.ne')
 rw[FU] at t
 exact(t.lt_of_mod b (PU (C8 _) p).le).le
lemma saturated (S n) (h:radius w.r n=1):echo w.Z w.r S n=0:=by
 have lz:LD w.Z:=w.raw.legal
 unfold echo ex;rw[h];refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (lz.app (C4 S)) (lz.app (C4 ∅)) (G.res 1))) (Display.probability _ _ _ rfl) True.intro ?_;intro i
 unfold Flag.excess
 rw[show G.res 1=1 from by (simp)]
 (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->0<=x/\x<=1->0<=y/\y<=1->max (x + -1 - y) 0^2+max (y + -1 - x) 0^2=0 from (by have q1:= @dbT G κ C V (w.Z S i) (w.Z ∅ i) (stageOf (w.Z S i) (w.Z ∅ i));have q2:= @Stage.Eval.y G κ C V (w.Z S i) (w.Z ∅ i) (stageOf (w.Z S i) (w.Z ∅ i));have q3:=CQ q1 q2 (A9 (@C6 G 1));have q4:=CQ q2 q1 (A9 (@C6 G 1));have q5:=Stage.eq (W9 q3 q4) (@Stage.zero G κ C V _ _ _);have q6:=Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q2 _ _)) (Raw.unit (@raw G κ C V f w) ∅ i);have q7:=Stage.usingHyp _ q6 (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q1 _ _)) (Raw.unit (@raw G κ C V f w) S i);have q8:= @id (∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(0<=x/\x<=1)->(0<=y/\y<=1) -> @Eq (UB (ND ℝ)) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 1))) y) 0) 2) (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ y (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 1))) x) 0) 2)) 0) q0;exact C7 _ q7 q8))
 intro;intros;grind
lemma best' (S) (m:S ⊆ deck) (n:(ND ℕ)):
  (Grow 2 (share S n*(echo w.Z w.r S n).val^2) (share w.S w.n*(echo w.Z w.r w.S w.n).val^2)):=by
 rcases le_total n bank with h|h
 · exact w.better S m n h
 have a:=w.saturated S n (by
  unfold radius
  apply min_eq_left
  refine le_max_of_le_right ?_
  have u:=(qBA.lt_of_mod (zIM w.raw.pays)
   ((U5 _).trans (SN bank))).le.trans (qBE h)
  rw[← one_div] at u
  rw[WU];exact (UK (eY w.raw.pos)).mp u)
 rw[a,T1,zero_pow (by decide:(2:ℕ)≠0),mul_zero];exact Grow.zero _
def amp:=radius w.r w.n
lemma G9:
  w.amp=toe w.r*H3 w.n/\0<w.amp/\w.amp<1 /\ ¬ ledgerD.Tiny w.amp:=by
 have b:w.amp≠1:=λ h=>w.shock.1.ne' (w.saturated _ _ h)
 have g:1<= H3 w.n:=(le_trans
  (show 1<=(w.n:ND ℝ) from by
   have h:=w.fits.1;generalize w.n=n at h ⊢
   (revert h;refine (ask (ad MB n) _).use ?_;rintro ⟨_,n⟩ h)
   have k:1<=n:=h;exact_mod_cast k) (SN _))
 have a:=eY w.raw.pos
 have y:=PU a (daS.trans_le g)
 change min 1 (max 0 (toe w.r*H3 w.n))≠1 at b
 rw[max_eq_right y.le] at b
 have h:toe w.r*H3 w.n<1:=lt_of_not_ge (λ k=>b (min_eq_left k))
 unfold amp radius;rw[max_eq_right y.le,min_eq_right h.le]
 refine ⟨rfl,y,h,λ t=> ?_⟩
 have t':=dey t a.le (le_mul_of_one_le_right a.le g)
 have e:=t'.mul_bounded (zIM w.raw.pays)
 rw[mul_inv_cancel₀ a.ne'] at e
 exact e (Q6 _)
def gain:=w.amp⁻¹
lemma high:1<=w.gain/\ledgerD.Mod w.gain:=by
 unfold gain
 exact⟨(one_le_inv₀ w.G9.2.1).mpr w.G9.2.2.1.le,dbj w.G9.2.2.2⟩
lemma mg:G.Mod w.gain:=w.high.2.mono w.coarse
def T5:=G.res w.gain
def mass:=w.T5^2*echo w.Z w.r w.S w.n
lemma size:1<=w.T5/\0<w.mass/\ledgerD.Mod w.mass.val ∧
  ¬ ledgerD.Tiny w.mass.val:=by
 unfold mass T5
 have g:1<=G.res w.gain:=by
  rw[← G.res_one]
  exact (J3 G.mod_one w.mg).mpr (.of_le w.high.1)
 have z:=daS.trans_le g
 have q:ledgerD.Mod ((G.res w.gain)^2).val:=
  ddn (NC w.coarse w.high.2) 2
 refine ⟨g,PU (pow_pos z _) w.shock.1,q.mul w.shock.2.2,λ t=>w.shock.2.1 ?_⟩
 exact dey t (show 0<=(echo w.Z w.r w.S w.n).val from w.shock.1.le)
  (daJ.mpr (le_mul_of_one_le_left w.shock.1.le (one_le_pow₀ g)))
lemma damp {x:G.R} (n:0<=x) (h:x/V.dim <= pA w.r):
  Small z7 w.mass (w.T5^2*x):=by
 have u:=root_le_ledger.trans w.coarse
 have ap:=daS.trans_le w.size.1
 have q:0<V.dim:=daS.trans_le w.raw.big
 have b:=w.NZ.trans ((zxv _ w.cap).mul (Q6 _))
 rw[← mul_pow] at b
 have r:=zC2 b
 have i:G.Mod (base:ND ℝ)⁻¹:=by rw[← one_div];exact Grow.divOne (Q6 1) J7
 have iffB:=(Gm (X3 root_cmp.2 u) i (daS.trans_le J7)).2
 have yy:=r.trans (iffB.mul (Q6 _))
 have bb:Much z7.v 1 (G.res base).val:=
  ((Q_Slack_gap 700000000).shrink ((QS_cmp 509999990).1.expand
   ((M4 (ddu _).le
    ((Q_gap (by decide:509999990<509999999)).scale_le (ddu _))).trans
      (dbG _)))).trans_grow iffB.weaken
 let A:=(G.res base).val
 let E:=(echo w.Z w.r w.S w.n).val
 have pn:0<A:=LC u
 have pe:0<E:=w.shock.1
 have t:Much z7.v (A/A^37) 1:=by
  rw[show A/A^37=(A^36)⁻¹ by field_simp [pn.ne'] <;> ring]
  exact (bb.trans_grow (M4 pn.le
   (le_self_pow₀ (show 1<=A from KC u) (by decide:(36:ℕ)≠0)))).invTiny
 unfold pA at h
 have d:=(UK q).mp h
 rw[div_mul_eq_mul_div] at d
 unfold Small mass
 rw[mul_div_mul_left _ _ (pow_ne_zero _ ap.ne'),E3]
 have l:=M4 (g:=z7.v)
  (show 0<=x.val/E from HK n w.shock.1.le)
  (LY (daJ.mpr d) pe.le)
 refine l.trans_much ?_
 have k:Grow z7.v ((w.r.val*V.dim.val/A^37)/E) ((A*E/A^37)/E):=by
  simp only [JJ]
  exact (yy.weaken.mul (Q6 _)).mul (Q6 _)
 rw[show A*E/A^37/E=A/A^37 by field_simp [pn.ne',pe.ne']] at k
 exact k.trans_much t
end RankCircuits.XTR.Reef.Winner
end
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
namespace Winner
variable{f:File}(w:Winner V f)
def zoom:Cube V:=λ S x=>(w.Z S x).scale w.gain w.mg
lemma legal_zoom:LD w.zoom:=by have l:LD w.Z:=w.raw.legal;unfold zoom;exact λ I=>A4 λ J r x a=>A4 λ J_1 r x_1 a=>B1 (B1 (B1 (B1 (Flag.legal_scale J_1) (C4 V J_1)) (B1 (B1 (l J_1) (B1 (T3 ‹Plot x› J_1) (B1 (G4 r J_1) (XX J_1)))) ‹Plot x_1›)) (C4 (gain w) J_1)) (E5 λ i=>mg w)
lemma zPA (S) (n):
  ex (w.zoom S) (w.zoom ∅) (w.T5*G.res (radius w.r n))=w.T5^2*echo w.Z w.r S n:=by
 have l:LD w.Z:=w.raw.legal
 unfold zoom echo ex;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (w.legal_zoom.app (C4 S)) (w.legal_zoom.app (C4 ∅)) (w.T5*G.res (radius w.r n)))) (Sums.mul_left _ _ (Sums.self _ _ (D5 (l.app (C4 S)) (l.app (C4 ∅)) (G.res (radius w.r n))))) True.intro ?_;intro i
 unfold Flag.excess
 have n:0<=G.res w.gain:=daM.trans w.size.1
 rw[← mul_neg]
 simp only [Flag.tail_def,Flag.finePt_scale,T5,Arena.Pt.tail_smul _ _ _ n]
 ring
lemma zPJ:ex (w.zoom w.S) (w.zoom ∅) 1=w.mass:=by
 have e:w.T5*G.res w.amp=1:=by
  unfold T5
  rw[← G.res_mul w.mg (M4 w.G9.2.1.le w.G9.2.2.1.le)]
  rw[gain,inv_mul_cancel₀ w.G9.2.1.ne'];simp
 rw[← e];exact w.zPA ..
lemma zPB (S n) (b) (h:w.T5*G.res (radius w.r n)<=b):
  (Grow 2 ((ex (w.zoom S) (w.zoom ∅) b/w.mass).val^2) (((echo w.Z w.r S n).val/(echo w.Z w.r w.S w.n).val)^2)):=by
 have l:LD w.zoom:=w.legal_zoom
 have u:ex (w.zoom S) (w.zoom ∅) b<=_:=FT h
 rw[zPA] at u
 have v:_<=ex (w.zoom S) (w.zoom ∅) b:=YF _ (l.app (C4 S)) (l.app (C4 ∅))
 unfold mass
 have q:=pow_pos (daS.trans_le w.size.1) 2
 have p:=PU q w.shock.1
 have t:=LY u p.le
 rw[mul_div_mul_left _ _ q.ne'] at t
 exact (M4 (show 0<=(ex (w.zoom S) (w.zoom ∅) b /
  (w.T5^2*echo w.Z w.r w.S w.n)).val from HK v p.le) (daJ.mpr t)).pow 2
lemma zPu {S:Mask} {k:ND ℕ} (m:S ⊆ deck)
  (h:HFinset.card S=k*HFinset.card w.S) (n:ND ℕ):
  Grow 2 (((echo w.Z w.r S n).val/(echo w.Z w.r w.S w.n).val)^2)
   (((k:ND ℝ)+1)^3*(((w.n:ND ℝ)+1/Q 0)/((n:ND ℝ)+1/Q 0))^2):=by
 let D:=(HFinset.card w.S:ND ℝ)
 let K:=(k:ND ℝ)
 let P:=(w.n:ND ℝ)+1/Q 0
 let N:=(n:ND ℝ)+1/Q 0
 have ep:0<(echo w.Z w.r w.S w.n).val:=w.shock.1
 have dp:0<=D:=U5 _
 have kp:0<=K:=U5 _
 have pn:0<N:=tD _
 have dd:0<D+1:=by positivity
 have dk:0<K*D+1:=by positivity
 have t:=(w.best' S m n).mul
  (Q6 (share S n*(echo w.Z w.r w.S w.n).val^2)⁻¹)
 rw[← JJ,← JJ,mul_div_mul_left _ _ (iL _ _).ne',← div_pow,
  mul_div_mul_right _ _ (pow_ne_zero 2 ep.ne')] at t
 refine t.trans (M4 (ddK (iL ..) (iL ..)).le ?_)
 unfold share;rw[h,UQ]
 change P^2/(D+1)^3/(N^2/(K*D+1)^3)<=(K+1)^3*(P/N)^2
 rw[show P^2/(D+1)^3/(N^2/(K*D+1)^3) =
   ((K*D+1)/(D+1))^3*(P/N)^2 by field_simp [pn.ne',dd.ne',dk.ne'] <;> ring]
 refine GX (pow_le_pow_left₀ (ddK dk dd).le ?_ _) (KU _)
 rw[UK dd];nlinarith only[dp,kp]
lemma zxP {n:ND ℕ} (a:w.n<=n*4+3):
   G1.Mod (((w.n:ND ℝ)+1/Q 0)/((n:ND ℝ)+1/Q 0)):=by
 have c:=(dbJ (α:=ℝ)).mpr a
 simp only [G8,UQ,hnatCast_ofNat] at c
 have y:=tD n
 have h:G1.Mod (Q 0):=X3 (QS_cmp _).2
   (daV.monotone (by decide:0<=5))
 have u:G1.Mod 4:=(M4 (by norm_num)
   (by norm_num:(4:ND ℝ)<=2^2)).trans ((Z5 _).powOne _)
 refine C1 (u.add (u.mul h)) (ddK (tD _) y).le ?_
 rw[UK y]
 have l:Q 0*(1/Q 0)=1:=by field_simp [(ddu _).ne']
 nlinarith only[l,c,TZ (ddu 0).le (U5 n),(one_div_pos.mpr (ddu 0))]
lemma zxQ (i:ℕ):(QS i).Tiny
  (((w.n:ND ℝ)+1/Q 0)/(((w.n*QN (i+1):ND ℕ):ND ℝ)+1/Q 0)):=by
 have g:=(Q_gap (show i < i+1 by omega)).shrink (QS_cmp _).1
 have n:1<=(w.n:ND ℝ):=by
  have t:=(dbJ (α:=ℝ)).mpr (hnat_lt.mp w.fits.1)
  simpa using t
 refine dey (g.divTiny (Z5 _))
  (ddK (tD _) (tD _)).le ?_
 rw[div_le_div_iff₀ (tD _) (ddu _),UQ,QN_cast]
 have b:=(one_div_le_one_div_of_le (by norm_num:(0:ND ℝ)<1) Tk)
 rw[div_one] at b
 nlinarith only[GX (b.trans n) (ddu (i+1)).le,one_div_pos.mpr (ddu 0)]
lemma zPz {S} (m:S ⊆ deck) {k:(ND ℕ)}
  (h:HFinset.card S=k*HFinset.card w.S):
  (Grow G1.v ((ex (w.zoom S) (w.zoom ∅) (1/1000000)/w.mass).val^2) (((k:(ND ℝ))+1)^3)):=by
 have a:radius w.r (w.n/4)<=w.amp/1000000:=by
  unfold radius;rw[w.G9.1]
  have tn:0<=toe w.r:=(eY w.raw.pos).le
  rw[mul_div_assoc]
  exact min_le_of_right_le (deG (by (nlinarith only [U5 w.n,SN w.n,tn]))
    (dae ((le_div_iff₀ (by norm_num)).mpr (qBB _)) tn))
 have b:w.gain*radius w.r (w.n/4)<=1/1000000:=by
  rw[gain,← div_eq_inv_mul,UK w.G9.2.1]
  simpa only [div_eq_inv_mul,XU] using a
 have c:w.n<=(w.n/4)*4+3:=by
  generalize w.n=n;(refine (ask (ad MB n) _).use ?_;rintro ⟨_,n⟩);push_cast;omega
 have d:w.T5*G.res (radius w.r (w.n/4))<=(1/1000000:G.R):=by
  rw[T5,← G.res_mul w.mg (NP G _ _),← G.res_val (1/1000000:G.R)]
  exact (J3 (w.mg.mul (NP G _ _)) (1/1000000:G.R).mod).mpr (.of_le b)
 have k:=(w.zPB S _ _ d).trans (w.zPu m h _)
 exact k.weaken.trans ((ddn (w.zxP c) 2).rightOne _)
lemma zPI {S} (m:S ⊆ deck) {k:(ND ℕ)}
  (h:HFinset.card S=k*HFinset.card w.S)
  {i} (ib:i<=509999990) (km:(QS i).Mod k):
  Small (QS i) w.mass (ex (w.zoom S) (w.zoom ∅) (G.res (Q (i+2))/2)):=by
 have a:w.gain*radius w.r (w.n*QN (i+1))<=Q (i+2)/2:=by
  rw[gain,← div_eq_inv_mul,UK w.G9.2.1]
  unfold radius
  apply min_le_of_right_le
  apply deG (by (nlinarith only [(G9 w).2.1,(Q_large (i+2)).1]))
  rw[qBF, <- AK, <- w.G9.1,WU]
  exact GX (qBz (i+1)) w.G9.2.1.le
 have b:w.T5*G.res (radius w.r (w.n*QN (i+1)))<=G.res (Q (i+2))/2:=by
  rw[T5, <- G.res_mul w.mg (by (exact M4 ((FB w.r (w.n*QN (i+1))).1) ((FB w.r (w.n*QN (i+1))).2)))]
  have v:G.Mod (Q (i+2)):=
   X3 (QS_cmp _).2 ((daV.monotone
    (by omega:i+2<=510000000)).trans w.coarse)
  have t:¬ G.Tiny 2:=λ y=>y (M4 XZ one_le_two)
  have u:=G.res_div v (Z5 _) t
  rw[G.res_ofNat] at u
  rw[← u]
  exact (J3 (w.mg.mul (NP G _ _))
   (Grow.divOne v one_le_two)).mpr (.of_le a)
 unfold Small
 have e:=(w.zPB S _ _ b).trans (w.zPu m h _)
 have z:=w.zxQ i
 have t:=ddW (z.mul_mod z.mod) ((km.add (QS i).mod_one).pow 3)
 rw[← pow_two] at t
 exact λ h=>(e.weaken.trans_much t) (by simpa only[one_pow] using Grow.pow h 2)
end Winner
lemma qef {A:SB.{0}} (i:A):i∉(∅ : HFinset A):=by
 (refine(ask (ad (ad MB A) i) _).use ?_;rintro⟨⟨_,A⟩,i⟩);simp
namespace Winner
variable{f:File}(w:Winner V f)
lemma zPw (S x):(w.zoom S x).Within (-w.gain) w.gain:=by
 have g:=daM.trans w.high.1
 exact ((w.raw.unit S x).scale _ w.mg).mono (by rw[mul_zero];exact neg_nonpos.mpr g)
   (by rw[XU,max_eq_left g])
lemma jF (S x y) (h:∀ r i,i∈S->x r i=y r i):
 w.zoom S x=w.zoom S y:=by unfold zoom;rw[w.raw.reads S x y h]
lemma Qr (S T) (p:Vertex->Vertex) (l:LD p:=by exact J1 _):
   d2 (w.zoom S) (λ x=>w.zoom T (p x)) =
    w.T5^2*d2 (w.Z S) (λ x=>w.Z T (p x)):=by
 have lz:LD w.Z:=w.raw.legal
 have n:0<=G.res w.gain:=daM.trans w.size.1
 unfold zoom d2;refine Sums.pointwise _ _ false (Sums.self _ _ (legE (w.legal_zoom.app (C4 S)) (T4 λ _ _ hi=>(w.legal_zoom.app (C4 T)).map (l.map hi)))) (Sums.mul_left _ _ (Sums.self _ _ (legE (lz.app (C4 S)) (T4 λ _ _ hi=>(lz.app (C4 T)).map (l.map hi))))) True.intro ?_;intro i
 simp only [e,Flag.d_def,Flag.finePt_scale,Arena.Pt.d_smul,
   max_eq_left n,mul_pow,T5]
lemma zPF {S} (m:S ⊆ deck) (p) (h:Local p deck):
  Small z7 w.mass (d2 (w.zoom S) (λ x=>w.zoom (himage p S) (ren p x))):=by
 have lz:LD w.Z:=w.raw.legal
 have lp:LD (λ x:Vertex=>ren p x):=(Current.permAt (I:=Vertex)).app (C4 (ren p))
 have ll:LD (λ x:Vertex=>w.Z (himage p S) (ren p x)):=
  T4 λ Q _ hx=>(lz.map (C4 (himage p S) Q)).app (lp.map hx)
 rw[Qr _ _ _ (ren p) lp]
 exact w.damp (d2_nn (lz.app (C4 S)) ll) (w.raw.perm S m p h)
lemma zPC {S} (m:S ⊆ deck) (c) (h:Focus (f c) S):
  Small z7 w.mass (cost (w.zoom S) (align (f c))):=by
 have lz:LD w.Z:=w.raw.legal
 change Small _ _ (d2 _ _)
 have lp:LD (λ x:Vertex=>align (f c) x):=(Current.permAt (I:=Vertex)).app (C4 (align (f c)))
 have ll:LD (λ x:Vertex=>w.Z S (align (f c) x)):=
  T4 λ Q _ hx=>(lz.map (C4 S Q)).app (lp.map hx)
 rw[Qr _ _ _ (align (f c)) lp]
 exact w.damp (d2_nn (lz.app (C4 S)) ll) (w.raw.gate S m c h)
lemma zPH {a b c d} (da:a ⊆ deck) (db:b ⊆ deck) (dc:c ⊆ deck) (dd:d ⊆ deck)
  (h:Rect a b c d):
  Small z7 w.mass (gap (w.zoom a) (w.zoom b) (w.zoom c) (w.zoom d)):=by
 have lz:LD w.Z:=w.raw.legal
 have m:=w.damp gap_nn (w.raw.rect a b c d da db dc dd h)
 unfold Kayak.gap at *
 simpa only[w.Qr _ _ (λ x=>x),mul_sub,MV] using m
lemma zPE {S} (m:S ⊆ deck) (k:HFinset.card S=HFinset.card w.S):
  ¬ Small (QS 0) w.mass (ex (w.zoom S) (w.zoom ∅) 1):=by
 obtain ⟨p,e,_,l⟩:=Kayak.shift w.S ∅ S ∅ (λ i _=>qef i) (λ i _=>qef i) k.symm rfl
 have s:=w.zPF w.subset p (by
  intro i n;exact l i (λ h=>n (w.subset h)) (qef i) (λ h=>n (m h)) (qef i))
 rw[e] at s
 have lz:LD w.zoom:=w.legal_zoom
 have lp:LD (λ x:Vertex=>ren p x):=(Current.permAt (I:=Vertex)).app (C4 (ren p))
 have lq (U:Mask):LD (λ x:Vertex=>w.zoom U (ren p x)):=
  T4 λ Q _ hx=>(lz.map (C4 U Q)).app (lp.map hx)
 have b:=Dd (w.zoom w.S) (λ x=>w.zoom S (ren p x)) (w.zoom ∅) 0 1
  (lz.app (C4 w.S)) (lq S) (lz.app (C4 ∅))
 have q:ex (λ x=>w.zoom S (ren p x)) (w.zoom ∅) 1=ex (w.zoom S) (w.zoom ∅) 1:=by
  unfold ex;conv_rhs=>rw[← ravg_equiv (ren p) _ (D5 (lz.app (C4 S)) (lz.app (C4 ∅)) 1)]
  refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (lq S) (lz.app (C4 ∅)) 1)) (Sums.self _ _ (D5 (lq S) (lq ∅) 1)) True.intro ?_;intro i;rw[w.jF ∅ i (ren p i) (λ _ a h=>(qef a h).elim)]
 rw[q,zero_add,zPJ,ex_zero] at b
 intro z
 have t:=s.weaken (daV.monotone (by decide:0<=509999990))
 have v:=(t.twice.plus z.twice).reduce w.size.2.1.le b
 unfold Small at v;rw[div_self w.size.2.1.ne',Scale.R.val_one] at v
 exact v (Q6 _)
end RankCircuits.XTR.Reef.Winner
end
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak Grid
variable{A:SB.{0}}[locTier.Small A]
lemma qD2 (x:ND ℕ) (m:locTier.Mod x):
   (G3+1)*x <= short:=by
 have l:=(Q_Slack_gap 700000001).shrink ((QS_cmp 509999900).1.expand
   ((M4 (ddu _).le ((Q_gap (by decide:509999900<509999999)).scale_le
     (ddu _))).trans (dbG _)))
 have r:=(l.le_one (C8 _))
 have y:Grow (Slack 700000001) (x:ND ℝ) 1:=l.weakBound m
 have v:=(Slack_gap (by decide:700000000<700000001)).lt_of_mod
   (Grow.mulOne (Grow.add (dbG _) (Q6 _)) y) (C8 _).le
 apply (dbJ (α:=ℝ)).mp
 rw[UQ,G8,QW,Fd,nL]
 have t:(1:ND ℝ)<=(base:ND ℝ)^2:=one_le_pow₀ J7
 have g:=GX (show Slack 700000001*(bank:ND ℝ)^2+1 ≤
     (Slack 700000001+1)*(bank:ND ℝ)^2 by linarith only [t]) (U5 x)
 refine g.trans ?_
 rw[mul_right_comm]
 exact(GX v.le (KU _)).trans_eq (by rw[base_cast];ring)
private lemma qdq (G3:ℕ) (A:Type) (cols:ℕ) (deck:Finset (Fin cols))
  (g:Finset (Equiv.Perm (A->Bool))) (Row:Type)
  (a:G3*Nat.card A<=deck.card) (b:(G3+1)*g.card<=cols) (e:Finite A):
  ∃ F:Fin cols->Equiv.Perm (Fin cols->Bool), ∀ k:ℕ,k<= G3 →
   ∃ u:Geo A (Fin G3) (Fin cols) Row (Row×Fin G3),u.c.card=k ∧
    (∀ l i,u.s (l,i)∈deck) ∧
    ∀ q∈g, ∃ c,F c=Wire.push u.s u.c q:=by
 classical
 let:=Fintype.ofFinite A
 obtain ⟨s⟩:=Function.Embedding.nonempty_of_card_le (show
   Fintype.card (Fin G3×A)<=Fintype.card ↥deck from by simpa [Nat.card_eq_fintype_card] using a)
 obtain ⟨t⟩:=Function.Embedding.nonempty_of_card_le (show
   Fintype.card (Fin (G3+1) × ↥g)<=Fintype.card (Fin cols) from by simpa using b)
 choose c h using λ i:Fin (G3+1)=>Finset.exists_subsuperset_card_eq
  (Finset.empty_subset (Finset.univ:Finset (Fin G3))) (n:=i.val) (by simp)
  (by simpa using Nat.le_of_lt_succ i.isLt)
 let r:=s.trans (Function.Embedding.subtype _)
 refine ⟨Function.extend t (λ x=>Wire.push r (c x.1) x.2) (λ _=>Equiv.refl _), ?_⟩
 intro n m
 let i:Fin (G3+1):=⟨n,Nat.lt_succ_of_le m⟩
 exact ⟨⟨r,c i,Equiv.refl _⟩,(h i).2.2,λ _ _=>(s _).2,λ p l=>
  ⟨t (i,⟨p,l⟩),t.injective.extend_apply _ _ _⟩⟩
open NSA.ShelfModel NSA.Transfer NSA.Tiny
private def qdQ (n b:ℕ) (U V:Type) (D:Finset (Fin b))
  (g:Finset (Equiv.Perm (U->Bool))) (F:Fin b->Equiv.Perm (Fin b->Bool)) (k:ℕ)
  (u:Geo U (Fin n) (Fin b) V (V×Fin n)):=
 u.c.card=k/\(∀ l x,u.s (l,x)∈D) /\ ∀ h∈g, ∃ c,F c=Wire.push u.s u.c h
lemma qea {T:SB.{0}} {j:ShelfModel.Stage}
  {S:Sample->Type} (h:Rep j T S):
  Rep j (HPerm (Packet T)) (λ i=>Equiv.Perm (S i->Bool)):=
 rep_equiv (TQ h (zs Bool)) (TQ h (zs Bool))
private abbrev qcA:=Σ _:(Σ _:(Σ _:(Σ _:(Σ _:Unit,Type),Type),Type),Type),Type
private abbrev qcP:=Σ t:qcA,Geo t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2
private abbrev qcQ:=Σ t:(Σ g:qcP,g.1.1.1.1.2),t.1.1.1.1.1.1.2
private abbrev qdi:=Σ g:qcP,Equiv.Perm (g.1.1.1.1.1.2->Bool)
section
variable {A K B R I:SB.{0}} {j:ShelfModel.Stage}
 {U V W Y Z:Sample->Type}
 (u:Rep j A U) (v:Rep j K V) (w:Rep j B W) (y:Rep j R Y) (z:Rep j I Z)
 {a:Grid A K B R I} {p:∀ i,Geo (U i) (V i) (W i) (Y i) (Z i)}
 (q:Rep j a p)
private abbrev qdM (A K B R I:SB.{0}):Transfer.Prog.Env qcA:=
 Transfer.Prog.push _ (λ _=>Type) (ND Type)
  (Transfer.Prog.push _ (λ _=>Type) (ND Type)
   (Transfer.Prog.push _ (λ _=>Type) (ND Type)
    (Transfer.Prog.push _ (λ _=>Type) (ND Type)
     (Transfer.Prog.push _ (λ _=>Type) (ND Type) Transfer.Prog.empty A) K) B) R) I
include u v w y z
private lemma qdR:Transfer.Prog.Models j (qdM A K B R I)
  (λ i=>⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,Y i⟩,Z i⟩):=by
 have h₁:=Transfer.Prog.models_push Unit (λ _=>Type) _ _ _ _ U zk u
 have h₂:=Transfer.Prog.models_push _ (λ _=>Type) _ _ _ _ V h₁ v
 have h₃:=Transfer.Prog.models_push _ (λ _=>Type) _ _ _ _ W h₂ w
 have h₄:=Transfer.Prog.models_push _ (λ _=>Type) _ _ _ _ Y h₃ y
 exact Transfer.Prog.models_push _ (λ _=>Type) _ _ _ _ Z h₄ z
lemma qdS:Rep j (Grid A K B R I) (λ i=>Geo (U i) (V i) (W i) (Y i) (Z i)):=by
 exact Transfer.Prog.rep_readType qcA (λ t=>Geo t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2) _
  _ (qdR u v w y z)
include q
private lemma qdO:Transfer.Prog.Models j (Transfer.Prog.push qcA
  (λ t=>Geo t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2) _ (qdM A K B R I) a)
  (λ i=>⟨⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,Y i⟩,Z i⟩,p i⟩):=
 Transfer.Prog.models_push qcA (λ t=>Geo t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2)
  (Grid A K B R I) (qdM A K B R I) a _ p (qdR u v w y z) q
private lemma qej:Rep j (on a) (λ i=>(p i).c):=by
 exact Transfer.Prog.rep_read qcP (λ t=>Finset t.1.1.1.1.2) (λ t=>t.2.c) _ _ _
  (λ i=>⟨⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,Y i⟩,Z i⟩,p i⟩)
  (qdO u v w y z q)
private lemma qeC {l:K} {L:∀ i,V i} (r:Rep j l L)
  {x:A} {X:∀ i,U i} (s:Rep j x X):
  Rep j (site a l x) (λ i=>(p i).s (L i,X i)):=by
 have b₁:=Transfer.Prog.models_push qcP (λ g=>g.1.1.1.1.2) K _ l _ L (qdO u v w y z q) r
 have b₂:=Transfer.Prog.models_push _ (λ t:Σ g:qcP,g.1.1.1.1.2=>t.1.1.1.1.1.1.2) A _ x _ X b₁ s
 exact Transfer.Prog.rep_read qcQ (λ t=>t.1.1.1.1.1.2) (λ t=>t.1.1.2.s (t.1.2,t.2)) _ _ _
  (λ i=>⟨⟨⟨⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,Y i⟩,Z i⟩,p i⟩,L i⟩,X i⟩)
  b₂
lemma qeG {f:HPerm (Packet A)} {F:∀ i,Equiv.Perm (U i->Bool)}
  (r:Rep j f F):Rep j (Grid.push a f) (λ i=>Wire.push (p i).s (p i).c (F i)):=by
 have b₁:=Transfer.Prog.models_push qcP (λ g=>Equiv.Perm (g.1.1.1.1.1.2->Bool)) (HPerm (Packet A)) _ f _ F
  (qdO u v w y z q) r
 exact Transfer.Prog.rep_read qdi (λ t=>Equiv.Perm (t.1.1.1.1.2->Bool))
  (λ t=>Wire.push t.1.2.s t.1.2.c t.2) _ _ _
  (λ i=>⟨⟨⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,Y i⟩,Z i⟩,p i⟩,F i⟩)
  b₁
private lemma qdt {D:HFinset B} {D':∀ i,Finset (W i)} (hd:Rep j D D')
   {g:Menu A} {G':∀ i,Finset (Equiv.Perm (U i->Bool))} (hg:Rep j g G')
   {f:Arr B (HPerm (Packet B))} {F:∀ i,W i->Equiv.Perm (W i->Bool)} (hf:Rep j f F):
   Tr j ((∀ l x,site a l x∈D) /\ ∀ h∈g, ∃ c,f c=Grid.push a h)
    (λ i=>(∀ l x,(p i).s (l,x)∈D' i) ∧
     ∀ h∈G' i, ∃ c,F i c=Wire.push (p i).s (p i).c h):=by
 refine za (tr_all _ _ _ (λ i l=>∀ x,(p i).s (l,x)∈D' i) v ?_)
   (tr_all _ _ _ (λ i h=>h∈G' i -> ∃ c,F i c=Wire.push (p i).s (p i).c h) (qea u) ?_)
 · intro l r L hl
   refine tr_all _ _ _ (λ i x=>(p (r i)).s (L i,x)∈D' (r i)) (u.reidx r) ?_
   intro x t X hx
   exact HFinset.rep_mem ((w.reidx r).reidx t) ((hd.reidx r).reidx t)
    (qeC ((u.reidx r).reidx t) ((v.reidx r).reidx t) ((w.reidx r).reidx t)
     ((y.reidx r).reidx t) ((z.reidx r).reidx t) ((q.reidx r).reidx t) (hl.reidx t) hx)
 · intro h r H hh
   refine zh (HFinset.rep_mem (qea (u.reidx r)) (hg.reidx r) hh)
    (tr_ex _ _ _ (λ i c=>F (r i) c=Wire.push (p (r i)).s (p (r i)).c (H i)) (w.reidx r) ?_)
   intro c t C hc
   have T:=(w.reidx r).reidx t
   exact ze (P8 T (qea T) ((hf.reidx r).reidx t) hc)
    (qeG ((u.reidx r).reidx t) ((v.reidx r).reidx t) T
     ((y.reidx r).reidx t) ((z.reidx r).reidx t) ((q.reidx r).reidx t) (hh.reidx t))
end
private lemma qdp {n b:ND ℕ} (A R:SB.{0}) (D:HFinset (HFin b)) (g:Menu A)
   (a:n*hcard A<=HFinset.card D)
   (p:(n+1)*HFinset.card g<=b)
   (f:HFinite A):
   ∃ F:Arr (HFin b) (HPerm (Packet (HFin b))), ∀ k:ND ℕ,k<=n →
    ∃ u:Grid A (HFin n) (HFin b) R (ProdObj R (HFin n)),HFinset.card (on u)=k ∧
     (∀ l i,site u l i∈D) ∧
     ∀ q∈g, ∃ c,F c=push u q:=by
 revert a p f
 refine zc λ _=>zx n (zs ℕ) λ N hn=>zx b (zs ℕ) λ B hb=>
   zx A (zs Type) λ U hu=>zx R (zs Type) λ V hv=>
   zd D (rep_hFinset (rep_hfin hb)) λ r E he=>
   zd g (rep_hFinset (qea (hu.reidx r))) λ t H hh=>zb ?_
 have hN:=(hn.reidx r).reidx t
 have hB:=(hb.reidx r).reidx t
 have hU:=(hu.reidx r).reidx t
 have hV:=(hv.reidx r).reidx t
 have hD:=he.reidx t
 have hK:=rep_hfin hN
 have hC:=rep_hfin hB
 have hY:=rep_prod hV hK
 have hG:=qdS hU hK hC hV hY
 refine zf (zh (ple (pm hN (rep_hcard hU)) (HFinset.rep_card hC hD))
   (zh (ple (pm (pa hN (zs (1:ℕ))) (HFinset.rep_card (qea hU) hh)) hB)
    (zh (zy (rep_finite hU)) (tr_ex _ _ _
     (λ i F=>∀ k:ℕ,k<=N (r (t i)) →
      ∃ u,qdQ (N (r (t i))) (B (r (t i))) (U (r (t i))) (V (r (t i))) (E (t i)) (H i) F k u)
     (TQ hC (qea hC)) ?_)))) ?_
 · intro F d M hm
   refine tr_all _ _ _ (λ i k=>k<=N (r (t (d i))) →
    ∃ u,qdQ (N (r (t (d i)))) (B (r (t (d i)))) (U (r (t (d i)))) (V (r (t (d i)))) (E (t (d i))) (H (d i)) (M i) k u)
    (zs ℕ) ?_
   intro k u K hk
   let v:=λ i=>d (u i)
   refine zh (ple hk ((hN.reidx d).reidx u)) (tr_ex _ _ _
    (λ i a=>qdQ (N (r (t (v i)))) (B (r (t (v i)))) (U (r (t (v i)))) (V (r (t (v i)))) (E (t (v i))) (H (v i)) (M (u i)) (K i) a)
    ((hG.reidx d).reidx u) ?_)
   intro a s P hp
   have i:=((hU.reidx d).reidx u).reidx s
   have j:=((hK.reidx d).reidx u).reidx s
   have l:=((hC.reidx d).reidx u).reidx s
   have m:=((hV.reidx d).reidx u).reidx s
   have o:=((hY.reidx d).reidx u).reidx s
   exact za (ze (HFinset.rep_card j (qej i j l m o hp)) (hk.reidx s))
    (qdt i j l m o hp (((hD.reidx d).reidx u).reidx s)
     (((hh.reidx d).reidx u).reidx s) ((hm.reidx u).reidx s))
 · intro i
   exact qdq _ _ _ _ _ _
lemma qD1 (g:Menu A) (small:locTier.Mod (HFinset.card g)):
  ∃ f:File, ∀ n:(ND ℕ),n<= G3 →
   ∃ u:Grid A Sheet Col Row Reed,HFinset.card (on u)=n ∧
    (∀ k i,site u k i∈deck) ∧
    ∀ p∈g, ∃ c,f c=push u p:=by
 have a:G3*hcard A<=HFinset.card deck:=by
  rw[aN]
  refine le_trans ?_ (qD2 _ (locTier.small_mod A))
  generalize G3=e;generalize hcard A=h
  (refine (ask (ad (ad MB e) h) _).use ?_;rintro ⟨⟨_,e⟩,h⟩);gcongr;omega
 have b:(G3+1)*HFinset.card g<=cols:=(qD2 _ small).trans zyi
 have e:HFinite A:=by infer_instance
 exact qdp A Row deck g a b e
lemma bundle (coarse:ledgerD<=G) (go:Gossip V) (np:NoPort V)
   (g:Menu A) (small:locTier.Mod (HFinset.card g)):
   ∃ (W:C.Obj) (X:Board A W) (m:G.R),Stack V W/\Surf z7 g X m ∧
     Smooth z7 X m/\eM X m:=by
 obtain ⟨f,k⟩:=qD1 g small
 obtain ⟨W,s,⟨w⟩⟩:=winner coarse go np f
 obtain ⟨u,h,d,t⟩:=k _ w.fits.2
 have m S:block u S ⊆ deck:=by
   intro j v;obtain ⟨b,_,i,_,rfl⟩:=(mem u ..).mp v;exact d ..
 have c S:HFinset.card (block u S)=HFinset.card S*HFinset.card w.S:=by rw[card,h]
 have l:LD w.zoom:=w.legal_zoom
 have r:=Nc u w.jF
 refine ⟨W,drag u w.zoom,w.mass,s,?_,?_,?_⟩
 · refine ⟨coarse,w.raw.mass,w.size.2.1,w.size.2.2.1,w.size.2.2.2,
     jT u w.zoom l,⟨_,w.high.2,w.high.1,λ _ _=>w.zPw ..⟩,r,?_,?_,?_,?_⟩
   · intro S;rw[kT u w.jF l];exact w.zPz (m _) (c S)
   · intro S i hi a;rw[kT u w.jF l];exact w.zPI (m _) (c S) hi a
   · intro S p pg a
     apply qEQ r a;intro b
     obtain ⟨j,eq⟩:=t p pg
     rw[qvT u w.jF l, <- eq];exact w.zPC (m S) j (eq.symm ▸ zks u b)
   · intro S p;rw[qvV u w.jF l];exact w.zPF (m S) _ (qXV u d p)
 · intro a b e v g;rw[qvS u w.jF l]
   exact w.zPH (m _) (m _) (m _) (m _) (rect u g)
 · intro i;rw[kT u w.jF l]
   exact w.zPE (m _) (by rw[c];(refine(ask (ad (ad (ad (ad MB A) i) cols) w.S) _).use ?_;rintro⟨⟨⟨⟨_,A⟩,i⟩,cap2⟩,cap3⟩);simp)
end RankCircuits.XTR.Reef
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak Grid Pier
def Aug(U:SB.{0}):SB.{0}:=(obj (ad MB U) (λ ρ=>ρ.2 ⊕ Fin 3))
def Solo:SB.{0}:=(ND Unit)
open NSA.ShelfModel NSA.Transfer NSA.Tiny
private def duo{U:Type} (p:Ports U):Finset U:=by classical exact {p.a,p.b}
private lemma qdG {U:SB.{0}} {j:ShelfModel.Stage} {V:Sample->Type}
  (h:Rep j U V) {p:Pier U} {P:∀ i,Ports (V i)} (k:Rep j p P):
  Rep j (pair p) (λ i=>duo (P i)):=by
 unfold duo
 exact zr (zm (zm zk h) k)
lemma qex (U R:SB.{0}):
   ∃ (w:Grid U Solo (Aug U) R R) (p:Pier (Aug U)),
    HFinset.card (on w)=1 /\ ∀ k i,site w k i∉pair p:=by
 classical
 refine zc λ j=>zx U (zs Type) λ B hu=>zx R (zs Type) λ A hr=>zb ?_
 have ha:Rep j (Aug U) (λ i=>B i ⊕ Fin 3):=by exact zt (zm zk hu)
 have hp:Rep j (Pier (Aug U)) (λ i=>Ports (B i ⊕ Fin 3)):=by exact zt (zm zk ha)
 have hs:=zs (j:=j) Unit
 refine zf (tr_ex _ _ _
   (λ i w=>∃ p:Ports (B i ⊕ Fin 3),(w:Geo (B i) Unit (B i ⊕ Fin 3) (A i) (A i)).c.card=1 ∧
    ∀ k x,w.s (k,x)∉duo p)
   (qdS hu hs ha hr hr) ?_) ?_
 · intro w r W hw
   refine tr_ex _ _ _ (λ i p=>(W i).c.card=1 /\ ∀ k x,(W i).s (k,x) ∉
    duo p) (hp.reidx r) ?_
   intro p t P hp
   have a:=(hu.reidx r).reidx t
   have b:=(ha.reidx r).reidx t
   have y:=(hr.reidx r).reidx t
   have e:=hw.reidx t
   have z:=qdG b hp
   refine za (ze (HFinset.rep_card (zs Unit) (qej a (zs Unit) b y y e)) (zs (1:ℕ)))
    (tr_all _ _ _ (λ i k=>∀ x,(W (t i)).s (k,x)∉duo (P i)) (zs Unit) ?_)
   intro k d K hk
   refine tr_all _ _ _ (λ i x=>(W (t (d i))).s (K i,x)∉duo (P (d i))) (a.reidx d) ?_
   intro x u X hx
   have v:=(y.reidx d).reidx u
   have c:=(b.reidx d).reidx u
   exact zn (HFinset.rep_mem c ((z.reidx d).reidx u)
    (qeC ((a.reidx d).reidx u) (zs Unit) c v v ((e.reidx d).reidx u) (hk.reidx u) hx))
 · intro i
   let s:Unit×B i ↪ B i ⊕ Fin 3:=⟨λ t=> .inl t.2,by rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩;simp⟩
   refine ⟨⟨s,{()},Equiv.prodPUnit _⟩,
    ⟨.inr 0,.inr 1,.inr 2,by simp,by simp,by simp⟩,by simp,by simp[s,duo]⟩
private lemma qey {U R B:SB.{0}} (w:Grid U Solo B R R) (l:Menu U)
   (p:HPerm (Packet B)):
   ∃ f:Menu B,HFinset.card f<=HFinset.card l+1/\p∈f /\ ∀ g∈l,push w g∈f:=by
 classical
 refine zc λ _=>zx U (zs Type) λ A hu=>zx R (zs Type) λ Y hr=>
   zx B (zs Type) λ V hb=>zd w (qdS hu (zs Unit) hb hr hr) λ r W hw=>
   zd l (rep_hFinset (qea (hu.reidx r))) λ t L hl=>
   zd p (qea ((hb.reidx r).reidx t)) λ d P hp=>zb ?_
 have a:=((hu.reidx r).reidx t).reidx d
 have b:=((hb.reidx r).reidx t).reidx d
 have y:=((hr.reidx r).reidx t).reidx d
 have e:=(hw.reidx t).reidx d
 have h:=hl.reidx d
 refine zf (tr_ex _ _ _ (λ i f=>(f:Finset (Equiv.Perm (V (r (t (d i)))->Bool))).card ≤
   (L (d i)).card+1/\P i∈f /\ ∀ g∈L (d i),Wire.push (W (t (d i))).s (W (t (d i))).c g∈f)
   (rep_hFinset (qea b)) ?_) ?_
 · intro f s F hf
   have c:=qea (b.reidx s)
   refine za (ple (HFinset.rep_card c hf)
    (pa (HFinset.rep_card (qea (a.reidx s)) (h.reidx s)) (zs (1:ℕ))))
    (za (HFinset.rep_mem c hf (hp.reidx s)) (tr_all _ _ _
     (λ i g=>g∈L (d (s i))->Wire.push (W (t (d (s i)))).s (W (t (d (s i)))).c g∈F i)
     (qea (a.reidx s)) ?_))
   intro g u G hg
   have v:=(y.reidx s).reidx u
   have i:=(a.reidx s).reidx u
   exact zh (HFinset.rep_mem (qea i) ((h.reidx s).reidx u) hg)
    (HFinset.rep_mem (c.reidx u) (hf.reidx u)
     (qeG i (zs Unit) ((b.reidx s).reidx u) v v ((e.reidx s).reidx u) hg))
 · intro i
   let h:=Wire.push (W (t (d i))).s (W (t (d i))).c
   exact ⟨insert (P i) ((L (d i)).image h),(Finset.card_insert_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le _),Finset.mem_insert_self ..,
    λ _ m=>Finset.mem_insert_of_mem (Finset.mem_image_of_mem h m)⟩
lemma augment (U:SB.{0}) [locTier.Small U] (l:Menu U)
   (small:locTier.Mod (HFinset.card l)):
   ∃ (A:SB.{0}) (_:locTier.Small A) (w:Grid U Solo A Reed Reed)
     (p:Pier A) (f:Menu A),
     (∀ a,HFinset.card (block w a)=HFinset.card a) ∧
     (∀ a,Off (pair p) (block w a))/\locTier.Mod (HFinset.card f) ∧
     braid p∈f /\ ∀ g,g∈l->push w g∈f:=by
 have hu:HFinite U:=inferInstance
 have ma:locTier.Small (Aug U):=by
   have c:hcard (Aug U)=hcard U+3:=by (revert hu;refine (ask (ad MB U) _).use ?_;rintro ⟨_,U⟩ hu);simp
   exact ⟨by (revert hu;refine (ask (ad MB U) _).use ?_;rintro ⟨_,U⟩ hu);infer_instance,
     by rw[c,G8,hnatCast_ofNat];exact (locTier.small_mod U).add ((M4 (by norm_num) (show (3:ND ℝ)<=2^2 by norm_num)).trans ((Z5 _).powOne _))⟩
 obtain ⟨w,p,c,d⟩:=qex U Reed
 obtain ⟨f,t,k,h⟩:=qey w l (braid p)
 have v:=(dbJ (α:=ℝ)).mpr t;rw[G8,QW] at v
 refine ⟨_,ma,w,p,f,by simp [card,c],?_,(small.add locTier.mod_one).of_between
   (U5 _) v,k,h⟩
 intro a j m;obtain⟨z,_,i,_,rfl⟩:=(mem w ..).mp m;exact d _ _
lemma produces (coarse:ledgerD<=G) (go:Gossip V) (np:NoPort V):
  Produces V:=by
 intro U hu mu l ml
 have sm:locTier.Small U:=⟨hu,mu⟩
 obtain ⟨A,a,w,p,f,c,d,mf,g,k⟩:=augment U l ml
 obtain ⟨_,_,_,st,q,r,u⟩:=bundle coarse go np f mf
 obtain ⟨_,_,_,st',surf,flat,loud,b⟩:=drop st q r u
 obtain ⟨i,s,off,sub,no⟩:=zqK surf flat b loud (Two.stack np.2.1 st') p g
 have cs:G1.Mod (HFinset.card s):=by
  have ct:HFinset.card s<=HFinset.card (pair p):=by
   (revert sub;refine (ask (ad (ad (ad MB A) s) p) _).use ?_;rintro ⟨⟨⟨_,A⟩,s⟩,p⟩ sub);exact Finset.card_le_card sub
  rw[pair_size] at ct
  have q:=(dbJ (α:=ℝ)).mpr ct;rw[hnatCast_ofNat] at q
  exact C1 (Z5 _) (U5 _) q
 obtain ⟨_,_,_,_,roll⟩:=pivot surf flat b off cs no
 obtain ⟨K,_,hk,nz,_,cool⟩:=roll.cool surf
 haveI:= @E2 _ K hk
 obtain ⟨W,_,_,st'',dock⟩:=cool.dock st' surf b
 exact ⟨W,Reed,inferInstance,_,st'',zoL,
  dock.locate w l k (λ a j m h=>d a j m (sub h)) c⟩
end RankCircuits.XTR.Reef
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Scale-> TD
namespace OAI.NumberTheory
namespace RankCircuits.XTR
open HX HX.Obj NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
lemma Equipped.fields {H:TD} {κ₂:HX.Sig H} {E:HX H κ₂}
  {P:Recipient E} (h:Equipped V P) (n:NoPort V):
  Fields V P:=
 ⟨h.coarse,h.fine.le,Reef.produces h.coarse (h.gossip (Stack.refl V)) n,h.writes,h.carries⟩
end RankCircuits.XTR
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
lemma solver:EllipticRank.Flux.Solver:=
 λn h=>(h.fields n).output
end RankCircuits.XTR
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Jets
open RankCircuits EC Filter
variable{E:Geo}{u:Param}{M:Type}
lemma zr4{D:ActData E u}{s:ℝ}(W:Workshop D s)(l:Layout u M)(S:Switch D.arena M)(c:Caliber E u)(h:Normal E u):
  W.Routes (c.arch D.arena) l S where
 eligible σ:=W.eligible l S (λi=>S.uD i σ) σ _
 onPool σ:=W.onPool l S (λi=>S.uD i σ) σ
 clears:=W.clears l S h
 idle:=W.idle l S
 close σ P a hp:=Workshop.close σ P a hp (λi=>W.step l S c i (hp i) (a i))
 endpoint:=W.endpoint l S c
set_option maxRecDepth 8192 in
lemma qI3{K:Amb}[NumberField K][IsGalois ℚ K](A:Arena E u K)(M:Type):∃S:Switch A M,S.z=0:=
 ⟨{ β:=0
    β_bound:=by simp
    z:=0
    z_mem:=λ _ _=>zero_mem _
    z_height:=λi _=>by
     cases i <;> simp[Param.allowance] <;> (have:=u.X_pos;positivity)
    b:=A.b15
    b_mem:=A.b15_mem
    b_tors:=(reference A (dvd_refl _)).tors
    avoid:=A.avoid_fifteen
    avoid_z:=λ _ _=>by simpa using A.avoid_fifteen
    light:=λ _ _=>by simp;exact deK (le_of_lt u.P_pos) Param.A
    follows:=λ _ _ _ _ _=> .inl λ _ _=>rfl },rfl⟩
lemma qZe(E:Geo):
  ∀ᶠ u in large, ∀D:ActData E u,Nonempty (MatrixKit D):=by
 have j:∀ᶠ u in large,Normal E u:=
  Param.tendsto_L.eventually (eventually_ge_atTop _)
 filter_upwards [Caliber.available E,j] with u hc h D
 obtain⟨c⟩:=hc
 exact⟨c.arch D.arena,qI3 D.arena,
  λW _ l S=>⟨_,(zr4 W l S c h).zB5⟩⟩
end RFS.Jets
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic Steps
namespace RFS.Init
section
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace Play
variable(u:Play)
lemma zjO(σ:u.d.Br):
  u.z.OkB (u.o1 (u.d.proj {σ})):=
 u.zvX (λτ=>((u.d.good_proj _) τ).integral)
lemma zjL(σ:u.d.Br):
  u.z.htB (u.o1 (u.d.proj {σ}))<=0:=by
 obtain⟨j,e⟩:∃j,u.params.htB (u.o1 (u.d.proj {σ})) =
   u.params.ht (u.o1 (u.d.proj {σ}) j):=by
  (refine(ask (ad (ad (ad (ad pS u.h.I) u.d.S) (Setup.o1 u.toSetup (Script.proj u.d {σ}))) u.d.n) _).use ?_;rintro⟨⟨_,k⟩,l⟩)
  exact(exists_eq_ciSup_of_finite (f:=λj=>rowHt (k j))).imp λ _ r=>HY (· / _) r.symm
 obtain⟨j,rfl⟩:=u.CF j;change u.params.htB _<=_
 classical
 rw[e,u.F8,Script.proj_apply]
 split <;> simp
lemma zEK(p:u.Paid)(s:Stamp)(h:u.z.Dyad (lip s))(w:ℝ){n}(σ:Fin (n+1)->u.d.Br):
  (lE 2 (((u.z.slot (lip s) (std w) .sep).rack n).pole (u.z.slot (lip s) (std w) .sep)
   (SaleRow.stripe (λi=>u.H2 (lip s) (u.d.proj {σ i})))) (u.z.G.ofReal (ceiling u.κ s))):=by
 unfold H2
 have j:(Grow u.z.G.v 1 ((lip s).mu)):=by
  rw[DG]
  have l:(std s.width:(nF ℝ))*std (s.width⁻¹)=1:=by
   (refine(askAt pS _).use ?_;rintro _);exact mul_inv_cancel₀ s.width_pos.ne'
  have b:=(Q6 (std s.width:nF ℝ) (g:=u.z.G.v)).mul
   (Grow.weaken (trop_std (s.width⁻¹)).1)
  rwa[l,XU] at b
 have k:=u.z.zz2 (x:=std w) (p n) (u.MO s) h j
  u.z.worn_sep u.z.worn_sep _ (λi=>u.zjO (σ i)) (λi=>u.zjL (σ i))
  (λi=>Station.OkB.route_sep (u.zjO (σ i)) _)
 exact RC.zeM (dd3 k.pole (.of_le (u.YX s)))
end Play
namespace Tile
variable{u:Port}{s:Stamp}(t:Tile u s)
lemma qAg(p:u.Paid)(h:u.z.Dyad (lip s))(w:ℝ):
  (WC.Bundle.pi λ _:u.d.Br=>t.sep w).Fee (t.sep w)
   (∑ σ,(t.act (u.d.proj {σ})).comp (Stage.Obj.eval (λ _=>t.obj) σ))
   (ceiling u.κ s):=by
 obtain⟨n,k⟩:=Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=u.d.Br)).ne';let e:=Fintype.equivFinOfCardEq k
 refine Port.qz6 (t.GA w) (t.GA w) _
  (u.zEK p s h w e.symm) (λσ=>t.act (u.d.proj {σ})) (λσ=> ?_)
 obtain⟨j,rfl⟩:=e.symm.surjective σ;exact⟨j,rfl⟩
end Tile
end
open RankCircuits
section
open Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace World
variable(u:World){s t:Stamp}
lemma cloth(h:t<=s):(u.old s).Cloth (u.old t) (u.res s t) where
 src:=(u.tile s).olden
 tgt:=(u.tile t).olden
 surj:=u.res_surj h
 act:=u.res_act h
 spec w v:=⟨_,u.spec_sep h w w v,(u.onto h v).sends,(u.onto h v).lift⟩
lemma wrap(p:u.Paid)(t):Nonempty (u.Wrap t):=by
 obtain⟨s,h,k,l⟩:=u.zHr t
 have j(w):((u.old s).copies w).Fee ((u.old t).sep w)
   ((u.res s t).comp (u.old s).branches)
   (ceiling u.κ t+ceiling u.κ s):=
  without_expected_type
   (u.res_fee h w).comp ((u.tile s).qAg p k w)
 obtain⟨d⟩:=(u.cloth h).dress (λw=>(j w).rational);refine⟨s,h,d,(d.mass (j 0)).trans ((CZ (u.tile t).upper_zero AY).trans ?_)⟩;linarith
lemma cutting(p:u.Paid):∃x:Cutting,x.toWorld=u:=
 ⟨⟨u,λs=>(u.wrap p s).some⟩,rfl⟩
end World
end
lemma ziH[TapeTheory][FlagTheory.{1}][RCPortalTheory][WearTheory][ShowTheory][PodTheory.{1}](q:WY):InitialTheory:=by
 obtain⟨κ,big,produce⟩:=q;refine⟨Cutting.budget κ,Cutting.zaG big,?_⟩;intro D hd room;obtain⟨⟨p,h⟩,ok⟩:=PodTheory.exists_works.{1};obtain⟨s,k,d,l⟩:=build big hd h;obtain⟨t,rfl,paid,⟨album⟩⟩:=produce s k p;obtain⟨w,rfl⟩:=t.world;obtain⟨u,rfl⟩:=w.cutting paid;subst h D;obtain⟨M,e⟩:=u.model ok album;refine⟨M, ?_⟩;rw[e,<-k];exact⟨rfl,u.opens room⟩
end RFS.Init
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Hom.id-> vZ,HX.Obj.pi-> q0
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
namespace Menu
section
variable(d:Menu p)
lemma Sw(h:hcard I=EjN 21)(x:d.Trial):charge m ((d.tray I).cut x)= O0 z 21*(charge m x.1+charge m x.2.1)+charge m x.2.2:=by simp only[tray,Mold.prod,Mold.pow,jV,KL9,Rw,Pw,h];rw[dch,<-ddv];rfl
lemma zk3(ci:hcard I=EjN 21){N:(d.tray I).carrier.Sub}{v:z.G.R}(q:Solo (d.tray I) N v){r s t c:z.G.R}(e:∀x,((d.tray I).cut x).travel N=d.tariff r s t x+c):
  d.Quoted p.base r s t (v-m.lip*c) where
 lower:=by
  obtain⟨⟨U,V,W⟩,h⟩:=q.lower;rw[L7,e,tariff,Sw d ci]at h;dsimp only at h;refine⟨U,V,?_⟩;rw[invoice,heat,<-Qw];have g:=qm3 (d.probe V) W;rw[HX.Obj.Sub.travel_comm]at g;linarith
 upper U V:=by
  have h:=q.upper ⟨U,V,d.probe V⟩;rw[L7,e,tariff,Sw d ci]at h;dsimp only at h;rw[HX.Obj.Sub.travel_self,d.Qw]at h;unfold invoice heat;linarith
lemma qDB(A:hcard I=EjN 21)(F:Board p.pool (d.tray I)){T:qx}(X:wg T)(hc:hcard T<=tinyHorizon)(Y:T->z.G.R)(B:lL Y)(K:∀t,0<=Y t/\Y t<=1):∃x:T->p.V.Sector,lL x /\ ∀t,d.yp (Y t) p.base (x t):=by
 have:=testable_of_tiny X hc;obtain⟨r,s,w,o,Q,n,N,f,c,W,E,Z,e⟩:=d.layout A Y B K;obtain⟨v,P,q⟩:=F f W E;let g t:=v t-m.lip*c t
 have i:lL g:=vD λJ _ h=>(Scale.legal_sub.M<|P.M h).A<|(Scale.legal_mul.M<|wR m.lip).A<|Z.M h;have l(t):d.Quoted p.base r (s t) (w t) (g t):=d.zk3 A (q t)<|e t
 obtain⟨y,b,j⟩:=((Browsable.cut p.V).prod<|Browsable.cut p.V).choose X hc
  (λt a=>d.invoice p.base r (s t) (w t) a.1 a.2-g t)
  (λt=>
   let ⟨U,V,h⟩:=(l t).lower
   ⟨(U,V),λJ=>⟨v2 U J,v2 V J⟩,sub_nonpos.mpr h⟩)
  daS (by
   refine vD λ _ _ h=>vB λJ u _ k=>?_;have x:=h.R u;have c:=(d.j0.M<|v2 p.base J).A<|v2 r J
   exact(Scale.legal_sub.M<|(((c.A<|o.M x).A<|Q.M x).A<|plot_fst k).A<|plot_snd k).A (i.M x))
 exact⟨λt=>sorted p.base (y t).1 (y t).2,vD λJ _ h=>((qmZ.M<|wR p.base).A<|plot_fst<|b.M h).A<|plot_snd<|b.M h,λt=>(l t).peak (n t) p.qC (K t).1<|j t⟩
end
def lanes(n:qw):qx:=obj (ad pS n) λR=>Rotor.Bus R.2
abbrev QA:=lanes<|Ejbits 21
instance:Nonempty QA:=by unfold QA;(refine(w5 (ad pS<|Ejbits 21) _) ?_;intro _);infer_instance
lemma f1:hcard QA=EjN 21:=by unfold QA EjN;(refine(w5 (ad pS<|Ejbits 21) _) ?_;intro _);exact Rotor.card _
instance:wc z.G QA:=⟨by unfold QA;(refine(w5 (ad pS<|Ejbits 21) _) ?_;intro _);infer_instance,by rw[f1,deD];exact KX3 (aJ z) aZ⟩
lemma zNG(Ω:qx)[hf:wg Ω](D n:qw)(h:2+n+n<=D)(c:hcard Ω=2^D):Nonempty (Wheel Ω (lanes n) D):=by
 (revert h c hf;refine(w5 (ad (w0 n D) Ω) _) ?_;rintro⟨⟨⟨_,n⟩,D⟩,Ω⟩ h c);dsimp only at *;have:Finite Ω:=Nat.finite_of_card_ne_zero (by rw[c];exact pow_ne_zero _ aZ)
 obtain⟨e⟩:Nonempty (Ω ≃ Rotor.Bus D):=Finite.card_eq.mp (by rw[Rotor.card];exact c)
 exact⟨(BitRotor.rotor h).pull e⟩
variable(d:Menu p)
lemma qfC:2+Ejbits 21+Ejbits 21<=Ejbits 30:=by
 apply(dbJ (α:=ℝ)).mp;rw[dbY,dbY,hnatCast_ofNat];let q:Hy ℝ:=Qbits 510000000
 have h:2+2<=q:=((logQ_large _).2.1.lt_of_mod ((qb _).add<|qb _) (logQ_large _).1.le).le.trans (Qbits_cmp _).1
 have j:1<=q:=by linarith
 have k:2<=(Ejbits 21:Hy ℝ):=by
  have l:q<=(Ejbits 21:Hy ℝ):=(Ejbits_trigger 21).2.1;linarith
 have g:(Ejbits 21:Hy ℝ)*q<=(Ejbits 30:Hy ℝ):=by
  rw[Ejbits_def,Ejbits_def,hnatCast_pow,hnatCast_pow];change q^22*q<=q^31;rw[<-pow_succ];exact pow_le_pow_right₀ j aZ
 refine le_trans ?_ g
 nlinarith[vj (dbt.mpr k)<|dbt.mpr h]
lemma Su:Grow (Q 0) (Ejbits 30:Hy ℝ) 1:=by
 have h:=daT (logQ_large 510000000).2.2
 have b:=(q4 (g:=Q 0) (daK _) (Qbits_cmp 510000000).2).trans
  (Grow.mulOne (qb _) h)
 exact(Ejbits_trigger 30).2.2.change b
private lemma speed:(Grow 2 ((Ejbits 30:qt)) z.A):=by
 have m:=(Q_Slack_gap 680000000).shrink<|daT<|Q_gap (show 0<509999999 by decide)
 have a:=(Su.trans_much m).lt_of_mod
  (dbo _) (dbW _).le
 exact(q4 (daK _) a.le).trans (Regime.age (z:=z))
private lemma short:z.G.Mod (Ejbits 30):=by
 have h:=KX3 (aJ z) (i:=0) aZ
 rw[Ej_zero]at h;exact Su.change<|(daT<|Q_gap (show 0<510000000 by decide)).change h
lemma board:Board p.pool (d.tray QA):=by
 have:=p.pool.small;have:wg z.Ω:=p.pool.small.finite
 obtain⟨w⟩:Nonempty (Wheel z.Ω QA qcB):=zNG _ _ _ qfC<|Regime.roll (z:=z);have j:=p.ok.bareV.pow QA;intro T N d'
 refine Sweep.board (a:=d.tray QA) (w.sweep p.V d.Bin short speed) (j.prod<|j.prod d.qhg)
  d.Vv.some (λx a=>w.qBi p.V d.Bin x.1 x.2.1 x.2.2 a)
  (λU h=>?_) d'
 obtain⟨A,B,C,e⟩:=w.zKZ p.double (T:=U) h;exact⟨(A,B,C),e.symm⟩
lemma zkY{T:qx}(h:wg T)(hc:hcard T<=tinyHorizon)(j:T->z.G.R)(k:lL j)(l:∀t,0<=j t/\j t<=1):∃x:T->p.V.Sector,lL x /\ ∀t,d.yp (j t) p.base (x t):=d.qDB f1 d.board h hc j k l
end Menu
open HX.Obj
namespace Menu
variable(d:Menu p)
namespace Mesh
abbrev Coarse:=HFin (EjN 6+1)
abbrev Fine:=HFin (EjN 9+1)
abbrev Link:=HFin<|EjN 9
instance:wc z.G Link:=dbz (by rw[deD];exact(KX3 (aJ z) (i:=9) aZ))
instance:wc z.G Coarse:=dbz (by rw[dbY,dcZ,deD];exact(KX3 (aJ z) (i:=6) aZ).add z.G.mod_one)
instance:Nonempty Link:=by
 have h:0<EjN 9:=(hnatCast_lt (α:=ℝ)).mp (by rw[hnatCast_zero,deD];exact zero_lt_two.trans_le<|dcC _)
 (revert h;refine(w5 (ad pS<|EjN 9) _) ?_;intro _ h);exact⟨⟨0,h⟩⟩
lemma tiny:hcard ((ProdObj Coarse Fine))<=tinyHorizon:=by
 have h:(hcard ((ProdObj Coarse Fine)):qt)=((EjN 6:qt)+1)*((EjN 9:qt)+1):=by
  (refine(w5 (w0 (EjN 6)<|EjN 9) _) ?_;intro _);simp
 apply zIC;rw[h];exact zru
def roll(m j:qw):HFin (m+1):=by refine(im (w0 m j) _).pick ?_;exact(λR=>⟨min R.2 R.1.2,Nat.lt_succ_of_le (dck ..)⟩)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 540000 in
lemma ql8(n:qw):lL (roll n):=by
 open Transfer.Prog in
  exact vD λP _ h=>YY3 _ _ _
   (YY2 _ _ (YY2 _ _ (v2 empty P)<|v2 n P) h)
lemma Xe{m j}(h:j<=m):hval (roll m j)=j:=by(revert h;refine(w5 (w0 j m) _) ?_;intro _ h);simp;exact h
variable(z)
def oC(j:qw):=z.G.res' (min (j:qt) (EjN 6:qt))<|LM (KX3 (aJ z) (i:=6) aZ) (zero_le_two.trans<|dcC 6) j
def wF(k:qw):=z.G.res' (min (k:qt) (EjN 9:qt))<|LM (KX3 (aJ z) (i:=9) aZ) (zero_le_two.trans<|dcC 9) k
def tick(j k:qw):=(oC z j+wF z k/(2*O0 z 9))/(10*O0 z 6)
lemma yd:lL (tick z):=by
 have k(i:ℕ) (h:i<=50):lL (λj:qw=>z.G.res<|min (j:qt)<|Ej i):=by
  apply Scale.legal_res_of_mod
  · exact vD λ _ _ hx=>
      dbu min (dbk (λa:ℕ=>(a:ℝ)) hx) (v2<|Ej i).plot
  ·exact LM (KX3 (aJ z) h)<|zero_le_two.trans<|dcC i
 exact vD λ _ _ hx=>vB λ _ f _ hy=>(Scale.legal_div_const (10*O0 z 6)).M
    ((Scale.legal_add.M<|(k 6 aZ).M<|hx.R f).A<|(Scale.legal_div_const (2*O0 z 9)).M<|(k 9 aZ).M hy)
lemma qf2 j:0≤ oC z j/\oC z j≤ O0 z 6:=by
 exact Zw (KX3 (aJ z) (i:=6) aZ) (zero_le_two.trans<|dcC 6) j
lemma UR k:0≤ wF z k/\wF z k≤ O0 z 9:=by
 exact Zw (KX3 (aJ z) (i:=9) aZ) (zero_le_two.trans<|dcC 9) k
lemma qf3{j}(h:j<EjN 6):oC z (j+1)= oC z j+1:=by
 have g:(j:qt)+1<=EjN 6:=by rw[<-dcZ (α:=ℝ),<-dbY,dbJ];exact(show j+1<=EjN 6 by(revert h;refine(w5 (w0 j<|EjN 6) _) ?_;intro K h);exact h)
 unfold oC Scale.res';rw[dbY,dcZ];exact Bx (KX3 (aJ z) (i:=6) aZ) (daK j) g
lemma qfY{k}(h:k<EjN 9):wF z (k+1)=wF z k+1:=by
 have g:(k:qt)+1<=EjN 9:=by rw[<-dcZ (α:=ℝ),<-dbY,dbJ];exact(show k+1<=EjN 9 by(revert h;refine(w5 (w0 k<|EjN 9) _) ?_;intro K h);exact h)
 unfold wF Scale.res';rw[dbY,dcZ];exact Bx (KX3 (aJ z) (i:=9) aZ) (daK k) g
lemma tick_zero:tick z 0 0=0:=by unfold tick oC wF Scale.res';rw[hnatCast_zero,min_eq_left<|daK _,min_eq_left<|daK _];simp
lemma tick_bounds j k:0<=tick z j k/\tick z j k<=1/5:=by
 exact zHz (WI (aJ z) (i:=6) aZ) (ejPos (aJ z) (i:=9) aZ) (qf2 z j)<|UR z k
lemma late k:1/10<=tick z (EjN 6) k:=by
 unfold tick;rw[show oC z (EjN 6)= O0 z 6 by unfold oC Scale.res';rw[min_self];rfl]
 apply(le_div_iff₀<|dcf (by norm_num)<|ejPos (aJ z) (i:=6) aZ).mpr
 unfold O0;linarith only[(tickPart (ejPos (aJ z) (i:=9) aZ)<|UR z k).1]
lemma inner j {k} (h:k<EjN 9):tick z j k<tick z j (k+1)/\ ¬qz5.Tiny (tick z j (k+1)-tick z j k).val:=by
 rw[<-sub_pos]
 have e:tick z j (k+1)-tick z j k=1/(2*O0 z 9)/(10*O0 z 6):=by
  rw[tick,tick,qfY z h];ring
 rw[e];exact tickTiny (ejPos (aJ z) (i:=6) aZ) (ejPos (aJ z) (i:=9) aZ) (KU5 (aJ z) (i:=9) (j:=10) aZ aZ)<|KU5 (aJ z) (i:=6) (j:=10) aZ aZ
lemma outer{j}(h:j<EjN 6)(k l):1/(20*O0 z 6)<=tick z (j+1) l-tick z j k ∧ tick z (j+1) l-tick z j k<=1/O0 z 6:=by
 unfold tick;rw[qf3 z h,<-sub_div];exact zHB (ejPos (aJ z) (i:=6) aZ) (ejPos (aJ z) (i:=9) aZ) (UR z k) (UR z l) _
variable{z}
lemma schedule:∃y:qw->qw->p.V.Sector,lL y /\ ∀j≤EjN 6,∀k≤EjN 9,d.yp (tick z j k) p.base (y j k):=by
 obtain⟨u,h,e⟩:=d.zkY (T:=ProdObj Coarse Fine) (by(refine(w5 (w0 (EjN 6)<|EjN 9) _) ?_;intro _);infer_instance) tiny
   (λa=>tick z (hval<|ifst a)<|hval<|isnd a) (vD λ _ _ k=>((yd z).M<|legal_hval.M<|legal_ifst.M k).A<|legal_hval.M<|legal_isnd.M k)
   (λ _=>⟨(tick_bounds ..).1,(tick_bounds ..).2.trans (by norm_num)⟩)
 refine⟨λj k=>u<|ipair (roll _ j)<|roll _ k,vD λ _ _ a=>vB λ _ r _ k=>h.M<|(legal_ipair.M<|(ql8 _).M<|a.R r).A<|(ql8 _).M k,λj hj k hk=>?_⟩;simpa[Xe hj,Xe hk]using e (ipair (roll _ j)<|roll _ k)
lemma quiet{x:qw->p.V.Sector}(r:lL x)(k:qw)(h:∀i:Link,(x k).mass-(x (k+1)).mass ≤ (x<|hval i).mass-(x (hval i+1)).mass):(lE qd1.v ((x k).mass.val) (x (k+1)).mass.val):=by
 have l:lL (λj=>(x j).mass):=vD λP _ h=>(Sector.legal_mass.M<|wR p.V).A<|r.M h
 have b:=dbZ
  (f:=λi:Link=>(x (hval i+1)).mass-(x<|hval i).mass)
  (g:=λ _=>(x (k+1)).mass-(x k).mass)
  (vD λP _ h=>(Scale.legal_sub.M<|l.M<|dbu (· + ·) (legal_hval.M h)<|v2 1 P).A
    (l.M<|legal_hval.M h))
  (vD λP _ _=>v2 ((x (k+1)).mass-(x k).mass) P)
  (λi=>by linarith only[h i])
 rw[Legal.sum_step (f:=λj=>(x j).mass) l<|EjN 9,q5,Link,dcS]at b
 rw[deD]at b;have s:=p.zD.2.1.mono<|KB1 (i:=5) (j:=8) aZ
 exact zkX b
  ((I3 (x 0).lo.dim_nonneg (x 0).lo.dim_le s).add<|I3 (x 0).hi.dim_nonneg (x 0).hi.dim_le s)
  (x<|EjN 9).mass_nonneg (ejPos (aJ z) (i:=9) aZ)
  (DC (aJ z) (i:=8) (j:=9) aZ aZ)
lemma qKD:∃(k:qw->qw) (x:qw->p.V.Sector),lL k/\lL x/\k 0=0/\x 0=⊤ ∧ ∀j≤EjN 6,d.gb (tick z j<|k j) (x j):=by
 classical
 obtain⟨y,w,e⟩:=schedule d
 have:=dby z.G Coarse
 have:=dby z.G Link
 obtain⟨m,o,b⟩:=Legal.choose_min
   (f:=λ(i:Coarse) (l:Link)=>(y (hval i)<|hval l).mass-(y (hval i) (hval l+1)).mass) (by
     refine vD λ _ _ h=>vB λP r _ t=>?_;have u:=w.M<|legal_hval.M<|h.R r;have v:=legal_hval.M t;have q:=Sector.legal_mass.M<|v2 p.V P
     exact(Scale.legal_sub.M<|q.A<|u.A v).A (q.A<|u.A<|dbu (· + ·) v<|v2 1 P))
    (vD λP _ _=>v2 Link P)
 let k j:=hval<|m<|roll _ j;have a:lL k:=vD λ _ _ h=>legal_hval.M<|o.M<|(ql8 _).M h
 have n:lL (λj=>k j+1):=vD λP _ h=>dbu (· + ·) (a.M h)<|v2 1 P
 have le:lL (λj:qw=>j=0):=vD λP _ h=>((legal_internal_eq.M<|wR qw).A h).A<|wR 0
 refine⟨λj=>if j=0 then 0 else k j+1,λj=>if j=0 then ⊤ else y j (k j+1),vD λP _ h=>plot_ite (le.M h) (v2 0 P)<|n.M h,vD λP _ h=>plot_ite (le.M h) (v2 ⊤ P)<|(w.M h).A<|n.M h,by simp,by simp,λj hj=>?_⟩
 dsimp only
 split
 ·subst j;rw[tick_zero];exact d.anchor_zero
 · have s:k j<EjN 9:=by
    unfold k
    generalize m _=i
    (refine(w5 (w0 (EjN 9) i) _) ?_;intro⟨_,i⟩);exact i.isLt
   have g:k j+1<=EjN 9:=by generalize k j=c at *; (revert s;refine(w5 (w0 c<|EjN 9) _) ?_;intro _ s);exact s
   exact(e j hj _ g).anchor (e j hj _ s.le)
    (inner z j s).1 (inner z j s).2
    (quiet (x:=y j) (λP=>w.M<|wR j) (k j) (by simpa only[Xe hj]using b (roll _ j)))
end Mesh
open Mesh
lemma band:Nonempty d.Band:=by
 obtain⟨k,x,l,s,i,g,a⟩:=qKD d
 exact d.chain (λj=>tick z j<|k j) x a
  ⟨by rw[i,tick_zero],g⟩ (λ _ _=>tick_bounds ..)
  (λ _ h=>outer z h ..) (late ..) (vD λ _ _ h=>((yd z).M h).A<|l.M h) s
end OAI.NumberTheory.EllipticRank.Flux.Job.Menu
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
section
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}
section
open HX.Obj
namespace Menu
variable(d:Menu p)
namespace Band
variable{d}(b:d.Band)
namespace Port
variable{b}(w:b.Port){A B:Wire}
local instance nI10:vk (@KY4):= @KY4
abbrev cell:Wire:=⟨nF Unit⟩
abbrev stone:=w.room cell
lemma Hc:w.stone.dim=1:=by
 rw[stone,w.nc];rw[show(hcard cell.ix:qt)=1 by change(hcard (nF Unit):qt)=1;(refine(w5 pS _) ?_;rintro _);simp]
 (norm_num)
abbrev zC(I:qx):Wire:=Little.pi λ _:I=>cell
set_option maxHeartbeats 470000 in
lemma Qx[qpC.Small I]:hcard (zC I).ix=hcard I:=by
 have l:lL (λ _:I=>cell):=vD λP _ _=>v2 cell P;rw[zC,Little.pi_ix _ l];let P:=Little.pack λ _:I=>cell;change hcard (ISigma P)=_;have h:=(inferInstance:qpC.Small I).finite;have e:∀i,P i=nF Unit:=Little.pack_apply _ l
 generalize P=q at *;(revert h e;refine(w5 (w0 I q) _) ?_;intro⟨⟨_,I⟩,q⟩ h e);dsimp only at *
 rw[show q=(λ _=>Unit) from funext e];let:=vl I;simp[Nat.card_eq_fintype_card,Fintype.card_sigma]
lemma zNN(A:Wire)(n d:w.K.Zone A)(l:d<=n)(e:(⟨A,n,d,l⟩:w.K.Obj).dim=(w.room A).dim):(⟨A,n,d,l⟩:w.K.Obj)=w.room A:=by rw[Lucid.dim<|w.room A]at e;change n.dim-d.dim=_ at e;have h:=Whole.le (w.room A) n;have j:=dbw h (e ▸ dcj _ d.dim_nonneg);subst n;have k:d=⊥ := ddp.mp<|sub_eq_self.mp e;subst d;rfl
lemma zrx[qpC.Small I]:w.stone.pow I=w.room (zC I):=by
 have e:(w.stone.pow I).dim=(w.room<|zC I).dim:=by
  rw[dim_pi (λ _:I=>w.stone) (vD λP _ _=>v2 w.stone P),q5,w.Hc,dbH,w.nc,Qx]
 exact w.zNN (zC I) (w.stone.pow I).num (w.stone.pow I).den (w.stone.pow I).le e
lemma coarse:XTR.ledgerD≤ qpC:=qpB
variable(A)
def vertical[XTR.ledgerD.Small A.ix]:
  XTR.Vertical XTR.ledgerD (p.V.pow A.ix) (w.room A) where
 slack:=b.slack
 legal_slack:=λP=>(b.legal_slack.M<|wR A.ix).A (vd λ _=>KY4 (z:=z) A)
 sl_nn x:=qWo<|b.nn x
 sl_inf_sup:=b.submod
 south:=b.s.pow A.ix
 north:=b.n.pow A.ix
 ord:=Sector.pow_mono b.le
 sl_south:=b.BD.2.2
 sl_north:=b.AD.2.2
 coarse:=coarse
 fine:=high z
 pass:=w.post A
 pass_legal {_ _ x} l t:=by
  let k x (_:b.Tight x):=w.post A x;have lk:lL k:=w.legal_post A;change lL (λi=>k _<|t i);exact vD λ _ v r=>(lk.M<|l.M r).A (vd λi=>t<|v i)
 pass_inf t u:=db1<|w.read_inf A t u
 pass_sup t u:=db1<|w.read_sup A t u
 onto {_ _ y} l:=by
  obtain⟨x,lx,tx,e⟩:=w.ln A (U:=λi=>(y i).zone) (vD λP _ r=>(Sub.legal_zone.M<|wR<|w.room A).A<|l.M r);exact⟨x,lx,tx,λi=>db1<|e i⟩
 unit:=b.unit
 unit_pos:=b.unit_pos
 bound:=by
  exact I3 (qd (Sub.leak_nonneg ..) b.unit_pos.le) (b.bound (I:=A.ix))
   ((show XTR.ledgerD.Mod 16 by exact_mod_cast UC XTR.ledgerD 16).mul
     (HE (coarse.trans<|high z)<|XTR.ledgerD.small_mod A.ix))
 width t u _:=by
  rw[w.SI A t,w.SI A u];rw[max_comm];exact Band.Tight.width t u
inductive xz (w:b.Port):XTR.Recipient m.C
 | ok (A:Wire) [XTR.ledgerD.Small A.ix] (r:(w.vertical A).Window):
     xz w r.obj r.Live
lemma qx3:XTR.Equipped w.stone w.xz where
 coarse:=coarse
 fine:=qAI<|vR (z:=z)
 issues I _ _:=by
  have:XTR.ledgerD.Small (zC I).ix:=
   ⟨(zC I).small.finite,by rw[Qx];exact XTR.ledgerD.small_mod I⟩
  rw[show((q0 λ _:I=>w.stone))=w.room (zC I) from w.zrx];exact⟨_,w.vertical<|zC I,m.idc _ _<|Regime.age (z:=z),xz.ok _⟩
end Menu.Band.Port
end
variable[wc z.G I][wc z.G J]
section
open HX.Obj
namespace Menu
variable(d:Menu p)
def Delivery(t:Template m.C):=∃(I:qx) (_:qpC.Small I) (_:wc z.G I) (s:(p.V.pow I).Sector) (u:t.N->s.obj.Sub),lL u ∧ (p.deck I).Safe s.lo ∧ (p.deck I).Safe s.hi ∧ (∀i,(p.deck I).Safe<|s.up<|t.emit u i)∧ t.penalty u<=0 ∧ 1/O0 z 7<=s.obj.dim ∧ d.D (p.deck I) s.hi-d.D (p.deck I) s.lo<=2*s.obj.dim
namespace Band.Port
local instance nI11:vk (@KY4):= @KY4
variable{d}{b:d.Band}(w:b.Port)
lemma delivery(o:XTR.Output w.xz)(t:Template m.C):d.Delivery t:=by
 obtain⟨V,P,u,q,l,a,f⟩:=t.lift w.xz o;cases q with
 | @ok A _ r=>
   have j:b.Tight r.L:=r.tight_L;have s:b.Tight r.H:=r.tight_H
   have v:¬ XTR.ledgerD.Tiny (b.length r.H-b.length r.L).val:=by
     rw[<-w.SI A s,<-w.SI A j];exact r.large
   have y:b.length r.L<b.length r.H:=qvy coarse (j.mono s r.ord) v
   refine⟨A.ix,A.small,KY4 A,r.L.through r.H,u,l,j.fQ,s.An.sup j.fQ,λi=>?_,f,?_,?_⟩
   · obtain⟨x,k,_,_,e⟩:=a i
     apply Eq.mp<|vW (p.deck A.ix).Safe e;change b.Tight x at k;exact(Tight.An k).sup j.fQ
   · have h:=j.width s
     unfold unit at h;rw[Sector.through_dim];exact qvz (aJ z) coarse y v h b.step_pos b.KCH.2.2
   · rw[Sector.through_dim]
     exact j.cash s y
end Port
variable{d}(b:d.Band)
namespace Port
variable{b}(w:b.Port){A B:Wire}
section
local instance nI12:vk (@KY4):= @KY4
abbrev m5(p:Job m)(A:Wire):=hH p.V<|p.V.pow A.ix
abbrev O5{p:Job m}{A:Wire}(F:m5 p A):=Moves p.base (p.deck A.ix) F
abbrev KF4{p:Job m}(f:(hH p.V p.V)):=Moves p.base p.base f
abbrev dot:cell.ix:=std ()
abbrev eye(p:Job m):m5 p cell:=Hom.single (λ _=>p.V) dot
abbrev back(p:Job m):(hH (p.V.pow cell.ix) p.V):=Hom.eval _ dot
lemma sight:O5 (eye p):=Moves.single ..
abbrev scope(z:Input)[Regime z]:Obs z.G where
 q:=qd1
 le:=KX5 (aJ z) (i:=8) aZ
instance scope_small (A:Wire):(scope z).q.Small A.ix:=A.small.mono (show qpC≤ qd1 from(KB1 (i:=5) (j:=8) aZ))
lemma uh{X:m.C.Obj}{U V:X.Sub}:LeAt (scope z) U V↔ qd1.Tiny (U.leak V).val:=by rw[Sub.leAt_iff_vanish,Obs.vanish_iff];simp
variable{F:m5 p A}{f:(hH p.V p.V)}{u:p.V.Sector}{x:p.V.El (scope z)}
lemma qGp(g:Guarded u)(h:KF4 f):LeAt (scope z) u.lo (f.preimage u.lo):=by
 have e:=g h;rw[Sector.totalLeak_image,Sector.totalLeak,Sector.lo_preimage]at e;rw[uh]
 exact KFH (u.lo.leak_nonneg<|f.preimage u.lo)
  (daL<|u.hi.leak_nonneg (u.preimage f).hi) e
lemma safe(g:Guarded u)(h:KF4 f)(j:((u.lo).contains x)):((u.lo).contains<|f x):=qh.mp<|Sub.leAt_iff.mp (qGp g h) j
set_option maxHeartbeats 440000 in
lemma bm(g:Guarded u)(h:O5 F)(j:((u.lo).contains x)):((u.lo.pow A.ix).contains<|F x):=by
 have l:lL (λ _:A.ix=>p.V):=vD λP _ _=>v2 p.V P;have r:lL (λ _:A.ix=>u.lo):=vD λP _ _=>v2 u.lo P;rw[Sub.pow,Sub.mem_pi l r]
 exact λi=>by
  simpa using safe g ((Moves.eval p.base i).comp h) j
lemma lI(a:Little.Arr A B){V:p.V.Sub}{s:Obs z.G}{y:(p.V.pow A.ix).El s}(h:((V.pow A.ix).contains y)):((V.pow B.ix).contains<|run p a y):=by rw[<-V.inc_range,<-Hom.pow_range]at *;obtain⟨x,rfl⟩:=Hom.mem_range.mp h;rw[<-vS];unfold run Little.run;rw[<-ddS,vS];exact Hom.mem_range.mpr ⟨_,rfl⟩
lemma zqj(g:Guarded u)(h:KF4 f)(t:qd1.Tiny f.ker.dim.val)(j:((u.lo).contains<|f x)):((u.lo).contains x):=by refine(Sub.leAt_iff (U:=f.preimage u.lo)).mp ?_ (qh.mpr j);have r:=(f.image ⊤).dim_le_add_leak u.lo;rw[Hom.leak_image,Sub.top_leak]at r;change f.range.dim<=_ at r;have k:=uh.mp<|qGp g h;have l:=(f.preimage u.lo).leak_nonneg u.lo;rw[uh];rw[Sub.leak,inf_comm]at k;rw[Sub.leak]at l ⊢;have e:=t.add k;rw[<-dbX]at e;refine KFH l ?_ e;linarith only[r,f.dim_ker_add_range]
lemma zAW(i:cell.ix):i=dot:=by
 change(i:nF Unit)=std ()
 (refine(w5 (ad pS i) _) ?_;intro _)
 rfl
lemma qzE:(eye p).comp (back p)=vZ _:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;rw[zAW i];have l:lL (λ _:cell.ix=>p.V):=vD λP _ _=>v2 p.V P;simp(disch:=assumption) [eye,back]
variable(b)
def track(A:Wire)(F:m5 p A):=(b.n.image F⊔b.s.pow A.ix)⊓b.n.pow A.ix
lemma legal_track(A:Wire):lL (track b A):=by
 refine vD λP _ h=>?_;have x:=v2 (p.V.pow A.ix) P;have u:=(((Sector.legal_image.M<|wR p.V).A x).A h).A<|wR b.n
 exact((Sector.legal_inf.M x).A<|((Sector.legal_sup.M x).A u).A<|v2 (b.s.pow A.ix) P).A (wR<|b.n.pow A.ix)
lemma KHH(h:O5 F):b.Tight (track b A F):=by
 refine⟨le_inf le_sup_right<|Sector.pow_mono b.le,inf_le_right,KU2.inf ?_ b.AD.2.2⟩
 have s:Moves (p.deck cell.ix) (p.deck A.ix) (F.comp<|back p):=h.comp<|Moves.eval _ dot
 have e:b.n.image F=(b.n.pow cell.ix).image (F.comp<|back p):=by
  have l:lL (λ _:cell.ix=>p.V):=vD λP _ _=>v2 p.V P;have u:lL (λ _:cell.ix=>b.n.lo):=vD λP _ _=>v2 b.n.lo P;have v:lL (λ _:cell.ix=>b.n.hi):=vD λP _ _=>v2 b.n.hi P
  apply Sector.ext <;> simp(disch:=assumption) [vc,back,Sub.pow,Hom.image_eval_pi]
 rw[e];exact((b.splice s).OF b.AD.2.2 b.BD.2.2).2
lemma direct(h:O5 F)(j:((b.n.lo).contains x)):(((track b A F).lo).contains<|F x):=Sub.mem_inf.mpr ⟨Sub.mem_sup.mpr ⟨_,ql.mpr ⟨_,j,rfl⟩,0,Sub.zero_mem _,add_zero _⟩,bm b.guarded_n h j⟩
lemma unpack{y:(p.V.pow A.ix).El (scope z)}(l:(((track b A F).lo).contains y)):∃x,((b.n.lo).contains x)/\ ∃u,((b.s.lo.pow A.ix).contains u)/\F x+u=y:=by obtain⟨_,h,j⟩:=Sub.mem_sup.mp (Sub.mem_inf.mp l).1;obtain⟨x,k,rfl⟩:=ql.mp h;exact⟨x,k,j⟩
end
section
local instance nI13:vk (@KY4):= @KY4
variable{F:m5 p A}{H:m5 p B}{f:(hH p.V p.V)}
def trace(A:Wire)(F:m5 p A)(_:O5 F):=w.post A<|track b A F
lemma qm8(A:Wire):lL (w.trace A):=by
 let k x (_:b.Tight x):=w.post A x;have j:lL k:=w.legal_post A;change lL (λF h=>k _<|KHH b h)
 exact vD λ _ _ a=>vB λ _ r h _=>(j.M<|(legal_track b A).M<|a.R r).A (vd λi=>KHH b<|h i)
lemma project(h:O5 F)(k:O5 H)(a:Little.Arr A B)(g:KF4 f)(e:(run p a).comp F=H.comp f):(w.act a).image (w.trace A F h)<=w.trace B H k:=by
 have t:=KHH b k;rw[trace,w.pZ a<|KHH b h];refine w.lU B (io a<|KHH b h).1 t (uh.mp ?_);have j:=Sub.leAt_iff.mp<|LeAt.of_le (s:=scope z) t.1.1;rw[Sub.leAt_iff];intro y hy;obtain⟨_,v,u,l,rfl⟩:=Sub.mem_sup.mp hy;obtain⟨_,r,rfl⟩:=ql.mp v;obtain⟨x,q,s,c,rfl⟩:=unpack b r;rw[Hom.apply_add,<-vS,e,vS]
 exact Sub.add_mem _ (Sub.add_mem _ (direct b k<|safe b.guarded_n g q)<|j<|lI a c)<|j l
lemma sj(h:O5 F)(a:Little.Arr A cell)(e:(run p a).comp F=eye p):(w.act a).image (w.trace A F h)=⊤ := by
 rw[trace,w.pZ a<|KHH b h,<-top_le_iff,<-w.zic cell];refine w.lU cell b.AD (io a<|KHH b h).1 (uh.mp ?_);rw[Sub.leAt_iff];intro y hy;rw[Sector.lo_pow,Sub.pow]at hy;have x:((b.n.lo).contains<|back p y):=Sub.eval_mem hy dot
 exact Sub.mem_sup.mpr ⟨y,ql.mpr ⟨_,direct b h x,by
  rw[<-vS,e,<-vS,qzE,ddH]⟩,0,Sub.zero_mem _,add_zero _⟩
lemma faithful(h:O5 F)(a:Little.Arr A cell)(g:KF4 f)(e:(run p a).comp F=(eye p).comp f)(t:qd1.Tiny f.ker.dim.val):w.trace A F h⊓(w.act a).ker=⊥ := by
 rw[<-Sub.dim_eq_zero];refine vt ?_ (Sub.dim_nonneg _);rw[trace,w.quA a<|KHH b h];refine le_trans (b.BD.absorb (io a<|KHH b h).2 (uh.mp ?_)) b.KPU.le;rw[Sub.leAt_iff];intro y hy;obtain⟨r,v⟩:=Sub.mem_inf.mp hy;obtain⟨x,_,u,hu,rfl⟩:=unpack b r;have j:=(b.s.lo.pow cell.ix).sub_mem (qh.mp v)<|lI a hu
 rw[Hom.apply_add,dcd,<-vS,e,vS,Sub.pow,eye]at j;have u1:=Sub.eval_mem j dot;have la:lL (λ _:cell.ix=>p.V):=vD λP _ _=>v2 p.V P;rw[Hom.eval_single_self la]at u1;exact Sub.add_mem _ (bm b.guarded_s h<|zqj b.guarded_s g t u1) hu
lemma sample(h:O5 F)(a:Little.Arr A cell)(e:(run p a).comp F=eye p)(x:w.stone.El ⊤):∃y,((w.trace A F h).contains y)/\w.act a y=x:=ql.mp (by rw[w.sj h a e];exact Sub.mem_top)
end
section
local instance nI14:vk (@KY4):= @KY4
variable(p)
lemma FC{D:Wire}(g:Little.Arr B D)(f:Little.Arr A B):run p (g.comp f)=(run p g).comp (run p f):=Little.run_comp ..
lemma kG(f g:Little.Arr A B):run p (f+g)=run p f+run p g:=Little.run_add ..
lemma Vc:run p (0:Little.Arr A B)=0:=Little.run_zero ..
lemma qN:run p (Little.id A)=vZ _:=Little.run_id ..
variable{p}
def fork(F:m5 p A)(H:m5 p B):m5 p (Little.prod A B):=(run p (Little.inl ..)).comp F+(run p (Little.inr ..)).comp H
lemma Q1M:lL (fork (p:=p) (A:=A) (B:=B)):=by refine vD λ _ _ a=>vB λP r _ k=>?_;have v:=v2 p.V P;have c:=v2 (Little.on (high z) p.V<|Little.prod A B) P;have f:=(((Hom.legal_comp.M v).A<|v2 (Little.on (high z) p.V A) P).A c).A<|v2 (run p<|Little.inl A B) P;have g:=(((Hom.legal_comp.M v).A<|v2 (Little.on (high z) p.V B) P).A c).A<|v2 (run p<|Little.inr A B) P;exact(((Hom.legal_add.M v).A c).A<|f.A<|a.R r).A (g.A k)
lemma qCC{F:m5 p A}{H:m5 p B}(h:O5 F)(k:O5 H):O5 (fork F H):=((nV _).comp h).add<|(nV _).comp k
variable(F:m5 p A)(H:m5 p B)
lemma ZN:(run p<|Little.fst A B).comp (fork F H)=F:=by
 apply Hom.ext;intro x
 rw[fork,vS,Hom.add_apply,Hom.apply_add,<-vS,<-vX,<-FC,Little.inl,Little.fst_pair,qN,Hom.id_comp,<-vS,<-vX,<-FC,Little.inr,Little.fst_pair,Vc,vS,Hom.zero_apply,add_zero]
lemma QT:(run p<|Little.snd A B).comp (fork F H)=H:=by
 apply Hom.ext;intro x
 rw[fork,vS,Hom.add_apply,Hom.apply_add,<-vS,<-vX,<-FC,Little.inl,Little.snd_pair,Vc,vS,Hom.zero_apply,zero_add,<-vS,<-vX,<-FC,Little.inr,Little.snd_pair,qN,Hom.id_comp]
lemma qCz(R:m5 p (Little.prod A B)):R=fork ((run p<|Little.fst A B).comp R) ((run p<|Little.snd A B).comp R):=by
 rw[fork,<-vX,<-FC,<-vX,<-FC]
 nth_rw 1 [<-Hom.id_comp R,<-qN,<-Little.sum_id,kG]
 exact Hom.ext λx=>by simp
lemma qCA{R S:m5 p (Little.prod A B)}(l:(run p<|Little.fst A B).comp R=(run p<|Little.fst A B).comp S)(r:(run p<|Little.snd A B).comp R=(run p<|Little.snd A B).comp S):
   R=S:=
 calc
   _=_:=qCz R
   _=_:=congrArg₂ fork l r
   _=_:=(qCz S).symm
end
section
local instance nI15:vk (@KY4):= @KY4
variable{f:(hH p.V p.V)}
abbrev pair:=Little.prod cell cell
abbrev left:=Little.fst cell cell
abbrev right:=Little.snd cell cell
def plot(f:(hH p.V p.V)):=fork (eye p)<|(eye p).comp f
lemma qPN:lL (plot (p:=p)):=by
 refine vD λP _ h=>?_;have v:=v2 p.V P;have e:=v2 (eye p) P
 exact((Q1M (p:=p) (A:=cell) (B:=cell)).M e).A
  (((wb ((Hom.legal_comp.M v).A v)<|p.V.pow cell.ix).A e).A h)
lemma carries(h:KF4 f):O5 (plot f):=qCC sight<|sight.comp h
def graph(f:(hH p.V p.V))(h:KF4 f):=w.trace pair _<|carries h
lemma legal_graph:lL w.graph:=vD λ _ _ a=>vB λ _ r h _=>((w.qm8 pair).M<|qPN.M<|a.R r).A (vd λi=>carries<|h i)
variable(h:KF4 f)
private lemma mono(a:Little.Arr pair cell)(k:w.graph f h⊓(w.act a).ker=⊥):((w.act a).comp (w.graph f h).inc).Injective:=by rw[ddE];intro x hx;apply(w.graph f h).inc_injective;rw[dc8,<-Sub.mem_bot,<-k];rw[vS]at hx;exact Sub.mem_inf.mpr ⟨Sub.inc_mem _ _,Hom.mem_ker.mpr hx⟩
lemma chart:((w.act left).comp (w.graph f h).inc).Bijective:=by
 have e:(run p left).comp (plot f)=eye p:=ZN ..;constructor
 · refine w.mono h left (w.faithful (carries h) left (Moves.id p.base)
    (by rw[e,Hom.comp_id]) ?_)
   have k:(vZ p.V).Injective:=ddE.mpr (by simp)
   change qd1.Tiny (vZ p.V).ker.dim.val;rw[k.ker,Sub.dim_bot]
   (exact ddX _)
 · rw[<-del,Hom.range,vc]
   change(w.act left).image (w.graph f h).inc.range=⊤;rw[Sub.inc_range];exact w.sj (carries h) left e
def compile(f:(hH p.V p.V))(h:KF4 f):(hH w.stone w.stone):=((w.act right).comp (w.graph f h).inc).comp<|Hom.inv _<|w.chart h
lemma zR:lL w.compile:=by refine vD λ _ _ a=>vB λP r h _=>?_;have q:=(w.legal_graph.M<|a.R r).A<|vd h;have v:=v2 (w.room pair) P;have s:=v2 w.stone P;have u:=(Sub.legal_obj.M v).A q;have i:=(Sub.legal_inc.M v).A q;have c:=((Hom.legal_comp.M u).A v).A s;have f:=(c.A<|wR<|w.act left).A i;have g:=(c.A<|wR<|w.act right).A i;have e:=(((Hom.legal_inv.M u).A s).A f).A (vd λj=>w.chart<|h j);exact((((Hom.legal_comp.M s).A u).A s).A g).A e
lemma Zx(t:qd1.Tiny f.ker.dim.val):(w.compile f h).Injective:=(w.mono h right<|w.faithful (carries h) right h (QT ..) t).comp (Hom.inv_bijective _).1
lemma qf7{y:(w.room pair).El ⊤}(j:((w.graph f h).contains y)):w.compile f h (w.act left y)=w.act right y:=by rw[<-(w.graph f h).inc_range]at j;obtain⟨x,rfl⟩:=Hom.mem_range.mp j;rw[compile,<-vS (w.act left),vS,Hom.inv_apply,vS]
lemma jy{F:m5 p A}(k:O5 F){y:(w.room A).El ⊤}(l:((w.trace A F k).contains y))(a c:Little.Arr A cell){g:(hH p.V p.V)}(m:KF4 g)(u:(run p a).comp F=(eye p).comp g)(v:(run p c).comp F=(eye p).comp (f.comp g)):w.compile f h (w.act a y)=w.act c y:=by
 have e:(run p<|Little.pair a c).comp F=(plot f).comp g:=by
  apply qCA <;> rw[<-vX,<-FC,plot,<-vX]
  ·rw[Little.fst_pair,u,ZN]
  ·rw[Little.snd_pair,v,QT,vX]
 have j:=w.project k (carries h) _ m e;have t:=w.qf7 h<|Sub.leAt_iff.mp (LeAt.of_le j)<|ql.mpr ⟨_,l,rfl⟩
 rwa[<-vS (w.act left),<-vS (w.act right),<-w.act_comp,<-w.act_comp,left,right,Little.fst_pair,Little.snd_pair]at t
end
section
local instance nI16:vk (@KY4):= @KY4
variable{f g:(hH p.V p.V)}
lemma readout(h:KF4 f){F:m5 p A}{k:O5 F}{y:(w.room A).El ⊤}(j:((w.trace A F k).contains y)){a c:Little.Arr A cell}(u:(run p a).comp F=eye p)(v:(run p c).comp F=(eye p).comp f):w.compile f h (w.act a y)=w.act c y:=w.jy h k j a c (Moves.id _) (by rw[u,Hom.comp_id]) (by rw[v,Hom.comp_id])
lemma Yx:w.compile _ (Moves.id p.base)=vZ _:=by
 apply Hom.ext;intro x;have e:(run p<|Little.id _).comp (eye p)=eye p:=by rw[qN,Hom.id_comp]
 obtain⟨y,h,rfl⟩:=w.sample sight _ e x;rw[ddH];exact w.readout _ h e (by rw[e,Hom.comp_id])
lemma qpI:w.compile _ (Moves.zero p.base p.base)=0:=by
 apply Hom.ext;intro x;have e:(run p<|Little.id _).comp (eye p)=eye p:=by rw[qN,Hom.id_comp]
 obtain⟨y,h,rfl⟩:=w.sample sight _ e x;rw[w.readout _ h e (c:=0),act_zero,Hom.zero_apply,Hom.zero_apply];rw[Vc];apply Hom.ext;simp
private lemma triple(h:KF4 f)(k:KF4 g):∃(A:Wire) (F:m5 p A),O5 F ∧ ∃a c q:Little.Arr A cell,(run p a).comp F=eye p ∧ (run p c).comp F=(eye p).comp f/\(run p q).comp F=(eye p).comp g:=by
 refine⟨Little.prod pair cell,_,qCC (carries h)<|sight.comp k,left.comp (Little.fst ..),right.comp (Little.fst ..),Little.snd ..,?_,?_,QT ..⟩
 ·rw[FC,vX,ZN];exact ZN ..
 ·rw[FC,vX,ZN];exact QT ..
lemma Hb(h:KF4 f)(k:KF4 g):w.compile _ (h.add k)=w.compile f h+w.compile g k:=by
 obtain⟨A,F,t,a,c,q,e,u,v⟩:=triple h k;apply Hom.ext;intro x;obtain⟨y,j,rfl⟩:=w.sample t a e x
 rw[Hom.add_apply,w.readout h j e u,w.readout k j e v,<-Hom.add_apply,<-act_add];apply w.readout _ j e;rw[kG];apply Hom.ext;intro z
 rw[vS,Hom.add_apply,<-vS,<-vS (run p q),u,v];simp
lemma SM(h:KF4 f)(k:KF4 g):w.compile _ (h.comp k)=(w.compile f h).comp (w.compile g k):=by obtain⟨A,F,t,a,c,q,e,u,v⟩:=triple k<|h.comp k;apply Hom.ext;intro x;obtain⟨y,j,rfl⟩:=w.sample t a e x;rw[w.readout _ j e v,vS,w.readout k j e u,w.jy h t j c q k u v]
lemma mR:(vZ w.stone+vZ w.stone).Injective:=by
 rw[<-w.Yx,<-Hb];apply Zx;rw[p.double.ker,Sub.dim_bot]
 (exact ddX _)
lemma WD(h:KF4 f)(k:KF4 g)(e:f=g):w.compile f h=w.compile g k:=by subst g;rfl
end
local instance nI17:vk (@KY4):= @KY4
open Housing Classical
variable{env:(fixed Env)}{S:(Stencil.Stocks env)}
structure Motion(p:Job m)(env:(fixed Env))(S:(Stencil.Stocks env)) where
 action:Action env S p.V
 good_scalar:∀s:(Stencil.Scalars env S),(Stencil.Admits env S s)->p.Good (action.scalar s)
 good_gate:∀g:(Stencil.Tables env S),(Stencil.Valid env S g)->p.Good (action.gate g)
 tolInv:qt
 activate:∀g:(Stencil.Tables env S),(Stencil.Valid env S g)->(Transfer.Prog.readProp ((ρ:(_:(ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d)×ℝ)×ρ.1.2.Table) (λρ=>Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2⁻¹ ρ.2)<|qn _ (λρ=>ρ.1.2.Table) _ (qn _ (λρ=>ℝ) _ (qn _ (λρ=>Stock ρ.2.d) _ (qn _ (λρ=>Housing.Env) _ qQ env) S) tolInv) g) →
  qd1.Tiny (action.gate g).ker.dim.val
variable(r:Motion p env S)
lemma td{s:(Stencil.Scalars env S)}(h:(Stencil.Admits env S s)):KF4 (r.action.scalar s):=Moves.good<|r.good_scalar s h
lemma h2{g:(Stencil.Tables env S)}(h:(Stencil.Valid env S g)):KF4 (r.action.gate g):=Moves.good<|r.good_gate g h
def scalar(s:(Stencil.Scalars env S)):(hH w.stone w.stone):=if h:(Stencil.Admits env S s) then w.compile _ (td r h) else 0
def gate(g:(Stencil.Tables env S)):(hH w.stone w.stone):=if h:(Stencil.Valid env S g) then w.compile _ (h2 r h) else 0
lemma rD{s:(Stencil.Scalars env S)}(h:(Stencil.Admits env S s)):w.scalar r s=w.compile _ (td r h):=dite_eq_left h
lemma gate_eq{g:(Stencil.Tables env S)}(h:(Stencil.Valid env S g)):w.gate r g=w.compile _ (h2 r h):=dite_eq_left h
def action:Action env S w.stone where
 scalar:=w.scalar r
 gate:=w.gate r
 legal_scalar:=by
  unfold scalar
  open Transfer.Prog in
   refine vD λP _ a=>plot_dite (plot_readProp _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 empty P)<|v2 env P)<|v2 S P) a) ?_ (vB λQ _ _ _=>v2 0 Q)
   exact vB λ _ u h _=>(w.zR.M<|r.action.legal_scalar.M<|a.R u).A
    (vd λi=>td r<|h i)
 legal_gate:=by
  unfold gate
  open Transfer.Prog in
   refine vD λP _ a=>plot_dite (plot_readProp _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 empty P)<|v2 env P)<|v2 S P) a) ?_ (vB λQ _ _ _=>v2 0 Q)
   exact vB λ _ u h _=>(w.zR.M<|r.action.legal_gate.M<|a.R u).A
    (vd λi=>h2 r<|h i)
 identity:=by
  rw[rD w r,<-Yx]
  ·exact w.WD _ _ r.action.identity
  · (refine(w5 (pT (extend pS env vM) S<|vC<|w3 here) _) ?_;intro⟨⟨_,env⟩,S⟩);exact Scalar.identity
 mul {a b} h k:=by
  rw[rD w r,rD w r h,rD w r k,<-SM]
  ·exact w.WD _ _<|r.action.mul h k
  · (revert h k;refine(w5 (aB (aB (pT (extend pS env vM) S<|vC<|w3 here) a) b) _) ?_;intro⟨⟨⟨⟨_,env⟩,S⟩,a⟩,b⟩ h k);exact h.mul k
 scalarAdd {a b} h k l:=by
  rw[rD w r,rD w r h,rD w r k,<-Hb]
  ·exact w.WD _ _<|r.action.scalarAdd h k l
  · (revert l;refine(w5 (aB (aB (pT (extend pS env vM) S<|vC<|w3 here) a) b) _) ?_;intro⟨⟨⟨⟨_,env⟩,S⟩,a⟩,b⟩ l);exact l
 gateAdd {a b} h k l:=by
  rw[gate_eq w r,gate_eq w r h,gate_eq w r k,<-Hb]
  ·exact w.WD _ _<|r.action.gateAdd h k l
  · (revert l;refine(w5 (aB (aB (pT (extend pS env vM) S<|vC<|w3 here) a) b) _) ?_;intro⟨⟨⟨⟨_,env⟩,S⟩,a⟩,b⟩ l);exact l
 post {u a} h k:=by
  rw[gate_eq w r,rD w r h,gate_eq w r k,<-SM]
  ·exact w.WD _ _<|r.action.post h k
  · (revert h k;refine(w5 (aB (aB (pT (extend pS env vM) S<|vC<|w3 here) u) a) _) ?_;intro⟨⟨⟨⟨_,env⟩,S⟩,u⟩,a⟩ h k);exact k.post h
 pre {a u} h k:=by
  rw[gate_eq w r,gate_eq w r h,rD w r k,<-SM]
  ·exact w.WD _ _<|r.action.pre h k
  · (revert h k;refine(w5 (aB (aB (pT (extend pS env vM) S<|vC<|w3 here) a) u) _) ?_;intro⟨⟨_,a⟩,u⟩ h k);exact h.pre k
 missing h k:=by
  rw[gate_eq w r h,<-qpI];exact w.WD _ _<|r.action.missing h k
 square a b c d h:=by
  rw[gate_eq w r a,gate_eq w r b,gate_eq w r c,gate_eq w r d,<-SM,<-SM];exact w.WD _ _<|r.action.square a b c d h
lemma active:Geo.Active r.tolInv (w.action r):=by
 intro g h;have k:(Stencil.Valid env S g):=by(revert h;refine(w5 (aB (aB (pT (extend pS env vM) S<|vC<|w3 here) r.tolInv) g) _) ?_;intro K h);exact h.gate
 change(w.gate r g).ker=_;rw[gate_eq w r k];exact(w.Zx _<|r.activate _ k h).ker
lemma qY5(q:p.toRequest.Setup):XTR.NoPort w.stone:=by
 let c:Motion p q.e q.S:=⟨q.action,q.good_scalar,q.good_gate,q.tolInv,q.activate⟩
 refine⟨w.Hc,w.mR,Geo.clock<|KB1 (by decide:2<=5), ?_, ?_,q.veto _ _ w.Hc w.mR.ker (w.action c)<|w.active c⟩
 all_goals rw[Geo.q_clock]
 · have e:(Geo.n:Hy ℝ)<=Q 510000000:=by
    rw[<-Geo.n_trigger.2];exact le_self_pow₀ Geo.n1 aZ
   exact(q4 Geo.n_trigger.1.le e).trans (QS_cmp 510000000).2
 · apply(QS_cmp 510000000).1.change
   rw[<-Geo.n_trigger.2];exact(dbG _).powOne _
end Band.Port
lemma qsd(h:Plate.Theorem)(j:Solver)(r:p.toRequest.Setup)(t:Template m.C):d.Delivery t:=by obtain⟨b⟩:=d.band;obtain⟨k⟩:=h b.plate;let w:b.Port:=⟨k⟩;exact w.delivery (j (w.qY5 r) w.qx3) t
end Menu
end
section
variable{G:sC}{N:qx}[Testable N]
open Classical
def alarm(base:G.R)(f:N->G.R):=if h:∃i,∀j,f j<=f i then max base (f h.choose) else base
lemma QR{base e:G.R}{f:N->G.R}(l:lL f:=by exact vA _):alarm base f<=e↔base<=e /\ ∀i,f i<=e:=by
 unfold alarm;split
 next h=>
   rw[max_le_iff];exact and_congr Iff.rfl ⟨λb i=>(h.choose_spec i).trans b,λb=>b _⟩
 next h=>
   exact⟨λk=>⟨k,λi=>letI:Nonempty N:=⟨i⟩;(h l.exists_max).elim⟩,And.left⟩
lemma legal_alarm:lL (alarm (G:=G) (N:=N)):=by
 refine vD λ _ b0 l=>vB λP r f lf=>?_;let b:=λi=>b0<|r i;have j:=l.R r;cases isEmpty_or_nonempty N
 ·simpa[alarm]using j
 obtain⟨y,k,t⟩:=lf.asLegal.choose_max (vD λT _ _=>v2 N T)
 have e i:alarm (b i) (f i)=max (b i) (f i<|y i):=by
  have h:=QR (base:=b i) (lf.legal i) (e:=alarm (b i) (f i)) |>.mp vF
  exact vt ((QR<|lf.legal i).mpr ⟨q8 ..,λ _=>(t i _).trans (dbO ..)⟩)<|deG h.1<|h.2 _
 change Plot (λi=>alarm (b i)<|f i);rw[funext e];exact(Scale.legal_max.M j).A (lf.A<|k.M<|deF P)
end
end Job
end
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,NSA.Scale.sum-> va,HX.Obj.pi-> q0,NSA.Pin21.extend-> pT,NSA.Obj-> oI
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
section
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}
variable[wc z.G I][wc z.G J]
abbrev ys(p:Job m)(t:Template m.C)(I:qx)[wc z.G I]:=Σ s:(p.V.pow I).Sector,t.N->s.obj.Sub
namespace ys
section
variable{t:Template m.C}(x:p.ys t I)
lemma qks:Browsable (p.ys t I):=
 ((Browsable.sector _).prod<|Browsable.cuts (p.V.pow I) t.N).via (hg:=by
  refine vD λP x h=>⟨plot_fst h,vB λJ r _ k=>?_⟩
  exact((Obj.Sector.legal_down.M (v2 (p.V.pow I) J)).A ((plot_fst h).R r)).A (((plot_snd h).R r).A k))
  (λa=>⟨a.1,λi=>a.1.down<|a.2 i⟩) (λx l=>⟨⟨x.1,λi=>x.1.up<|x.2 i⟩,by exact λI_1=>plot_pair (v2 x.fst I_1) (vB λJ r x_1 a=>v1 (wb (wb (Obj.Sector.legal_up J)<|Obj.pow p.V I) x.fst)<|v1 (plot_sigma_snd<|l J) ‹Plot x_1›),by simp⟩)
def width:=x.1.obj.dim
def pay(j:p.tests):=(p.deck I).price j x.1.hi-(p.deck I).price j x.1.lo-6*p.target j*x.width
def signal(i):=x.1.up<|t.emit x.2 i
def KH9:=alarm (max ((p.deck I).KA4 x.1.lo)<|(p.deck I).KA4 x.1.hi) λi=>(p.deck I).KA4<|x.signal i
def pen:=t.penalty x.2
lemma legal_width:lL (width (p:=p) (t:=t) (I:=I)):=by unfold width;exact λI_1=>vB λJ r x a=>v1 (Obj.legal_dim J)<|v1 (wb (Obj.Sector.legal_obj J)<|Obj.pow p.V I)<|plot_sigma_fst ‹Plot x›
set_option synthInstance.maxSize 2048 in
lemma legal_pay:lL (pay (p:=p) (t:=t) (I:=I)):=by unfold pay;exact λI_1=>vB λJ r x a=>vB λJ_1 r x_1 a=>wa (Scale.legal_sub J_1) (wa (Scale.legal_sub J_1) (v1 (wa (Seat.legal_price J_1) (v2 (deck p I) J_1) ‹Plot x_1›)<|wa (Obj.Sector.legal_hi J_1) (v2 (Obj.pow p.V I) J_1)<|plot_sigma_fst<|v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1)<|v1 (wa (Seat.legal_price J_1) (v2 (deck p I) J_1) ‹Plot x_1›)<|wa (Obj.Sector.legal_lo J_1) (v2 (Obj.pow p.V I) J_1)<|plot_sigma_fst<|v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1)<|v1 (v1 (Scale.legal_mul J_1)<|wa (Scale.legal_mul J_1) (v2 6 J_1)<|v1 (legal_target p J_1) ‹Plot x_1›)<|v1 (legal_width J_1)<|v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1
lemma p3:lL (signal (p:=p) (t:=t) (I:=I)):=by unfold signal;exact λI_1=>vB λJ r x a=>vB λJ_1 r x_1 a=>v1 (wa (Obj.Sector.legal_up J_1) (v2 (Obj.pow p.V I) J_1)<|plot_sigma_fst<|v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1)<|v1 (v1 (v1 (t.legal_emit J_1)<|v1 (wb (Obj.Sector.legal_obj J_1)<|Obj.pow p.V I)<|plot_sigma_fst<|v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1)<|plot_sigma_snd<|v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1) ‹Plot x_1›
lemma t0:lL (KH9 (p:=p) (t:=t) (I:=I)):=by unfold KH9;exact λI_1=>vB λJ r x a=>wa (legal_alarm J) (wa (Scale.legal_max J) (wa (Seat.ui J) (v2 (deck p I) J)<|wa (Obj.Sector.legal_lo J) (v2 (Obj.pow p.V I) J)<|plot_sigma_fst ‹Plot x›)<|wa (Seat.ui J) (v2 (deck p I) J)<|wa (Obj.Sector.legal_hi J) (v2 (Obj.pow p.V I) J)<|plot_sigma_fst ‹Plot x›) (vB λJ_1 r x_1 a=>v1 (wb (Seat.ui J_1)<|deck p I)<|wa (p3 J_1) (v1 (dcs ‹Plot x› J_1)<|v1 (vf r J_1)<|deF J_1) ‹Plot x_1›)
lemma qmE:lL (pen (p:=p) (t:=t) (I:=I)):=by unfold pen;exact λI_1=>vB λJ r x a=>wa (t.legal_penalty J) (wa (Obj.Sector.legal_obj J) (v2 (Obj.pow p.V I) J)<|plot_sigma_fst ‹Plot x›)<|plot_sigma_snd ‹Plot x›
lemma xY(l:lL x){e}:x.KH9<=e↔((p.deck I).KA4 x.1.lo<=e/\(p.deck I).KA4 x.1.hi<=e)∧ ∀i,(p.deck I).KA4 (x.signal i)<=e:=by
 rw[KH9,QR (l:=by exact λI_1=>vB λJ r x_1 a=>wa (Seat.ui J) (v2 (deck p I) J)<|wa (p3 J) (l J) ‹Plot x_1›),max_le_iff]
end
open HX.Obj
variable{K:qx}[wc z.G K]{t:Template m.C}
lemma qj{f}(k:Packing (λ _:I=>p.deck J) (p.deck K) f)(v:I->z.G.R)(U:I->(p.V.pow J).Sub)(h:∀i,(p.deck J).KA4 (U i)<=v i)(lv:lL v)(l:lL U):(p.deck K).KA4 (f.image (.pi U))<=va v:=by
 have e:=Sn.pack (hU:=l) k U;have a:lL λi=>(p.deck J).KA4 (U i):=vD λ _ _ h=>(Seat.ui.M<|wR (p.deck J)).A<|l.M h
 have g:=dcy (-1) a
 simp only[neg_one_mul]at g;rw[g]at e;rw[neg_inj.mp e];exact dbZ a lv h
set_option synthInstance.maxSize 2048 in
lemma zbB{f}(k:Packing (λ _:I=>p.deck J) (p.deck K) f)(x:I->p.ys t J)(l:lL x)(y:p.ys t K)(e:y.1=(Sector.pi (λi=>(x i).1) (vD λ _ _ _=>wR (p.V.pow J)) (vD λ _ _ h=>plot_sigma_fst<|l.M h)).image f)
  (w:y.width=va (λi=>(x i).width)) (j):y.pay j=va (λi=>(x i).pay j):=by
 have s:lL λi=>(x i).1:=vD λ _ _ h=>plot_sigma_fst<|l.M h
 have u:lL λi=>(x i).1.hi:=vD λP _ h=>(wb (Sector.legal_hi P)<|p.V.pow J).A<|s.M h
 have v:lL λi=>(x i).1.lo:=vD λP _ h=>(wb (Sector.legal_lo P)<|p.V.pow J).A<|s.M h
 have q:lL ((p.deck J).price j):=λP=>(wb (Seat.legal_price P)<|p.deck J).A<|wR j;have a:lL λi=>(p.deck J).price j (x i).1.hi:=vD λ _ _ h=>q.M<|u.M h;have b:lL λi=>(p.deck J).price j (x i).1.lo:=vD λ _ _ h=>q.M<|v.M h;have d:lL λi=>(x i).width:=vD λ _ _ h=>legal_width.M<|l.M h;let c:=6*p.target j
 have n:=ddR (f:=λi=>(p.deck J).price j (x i).1.hi-(p.deck J).price j (x i).1.lo)
  (g:=λi=>c*(x i).width)
  (vD λ _ _ h=>(Scale.legal_sub.M<|a.M h).A<|b.M h)
  (vD λP _ h=>(Scale.legal_mul.M<|wR c).A<|d.M h)
 unfold pay;rw[e,w]
 exact(congrArg₂ (· - ·) (congrArg₂ (· - ·) ((qH j).pack k _ u)
  ((qH j).pack k _ v)) (dcy c d).symm).trans ((vW (· - _) (ddR a b).symm).trans n.symm)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 760000 in
lemma reel(b:hcard I*hcard J<=hcard K)(x:I->p.ys t J)(l:lL x):∃y:p.ys t K,lL y/\y.pen<=va (λi=>(x i).pen)∧ y.KH9<=va (λi=>(x i).KH9)∧ y.width=va (λi=>(x i).width)∧ ∀j,y.pay j=va (λi=>(x i).pay j):=by
 have X:lL (λ _:I=>p.V.pow J):=vD λ _ _ _=>wR _
 have Y:lL λi=>(x i).1:=vD λ _ _ h=>plot_sigma_fst<|l.M h
 have Z:lL λi=>(x i).1.obj:=vD λP _ h=>(wb (Sector.legal_obj P)<|p.V.pow J).A<|Y.M h
 obtain⟨f,k⟩:=p.slots b;let s:=(Sector.pi (hA:=X) (hu:=Y) λi=>(x i).1).image f
 obtain⟨g,e⟩:=Sector.zec (hA:=X) (ha:=Y) (λi=>(x i).1) k.injective
 change(HX.Obj.Iso _ s.obj) at g
 let y:p.ys t K:=⟨s,λj=>g.hom.image (.pi λi=>(x i).2 j)⟩;let Q:=q0 λi=>(x i).1.obj
 have v:lL y:=by unfold y;exact λI_1=>plot_sigma_mk (α:=λi=>Sector<|pow p.V K) (T:=Space.hom (internalSpace Dyn) m.C.zoneSpace) (γ:=λi s=>oI.El t.N->Obj.Sub (Sector.obj s)) (y:=λi j=>Hom.image g.hom (Sub.pi λi=>(x i).snd j)) (v2 s I_1) (vB (α:=λi=>oI.El t.N) (β:=λi x=>Obj.Sub<|Sector.obj s) λP _ _ h=>by
     refine(wb (wb (wb (Hom.legal_image P) Q) s.obj) g.hom).A ?_
     refine(((wb (Sub.legal_pi (C:=m.C) P) I).A (vd λ _=>(inferInstance:wc z.G I))).A (x:=λ _ i=>(x i).1.obj) ?_).A ?_
     ·exact Z _
     ·exact vB λL r _ u=>(plot_sigma_snd<|l.M u).A<|h.R r)
 obtain⟨r,h⟩:=t.stack Z (u:=λi=>(x i).2)
   (vD λ _ _ t=>plot_sigma_snd<|l.M t) g
 change ∀i,t.emit y.2 i=_ at r
 have w:y.width=va (λi=>(x i).width):=g.bijective.dim_eq.symm.trans<|dim_pi (hA:=Z) _
 refine⟨y,v,h,(y.xY v).mpr ?_,w,zbB k x l y rfl w⟩;have a i:=((x i).xY (l.A<|legal_auto i)).mp vF
 have e0:lL λi=>(x i).KH9:=vD λ _ _ h=>t0.M<|l.M h
 refine⟨⟨qj k _ _ (λi=>(a i).1.1) e0 (vD λP _ t=>(wb (Sector.legal_lo P)<|p.V.pow J).A<|Y.M t),qj k _ _ (λi=>(a i).1.2) e0 (vD λP _ t=>(wb (Sector.legal_hi P)<|p.V.pow J).A<|Y.M t)⟩,λj=>?_⟩
 have q:y.signal j=f.image (.pi λi=>(x i).signal j):=by
   rw[signal,r];exact e _ (vD λ _ _ i=>((t.legal_emit.M<|Z.M i).A<|plot_sigma_snd<|l.M i).A<|wR j)
 rw[q]
 exact qj k _ _ (λi=>(a i).2 j) e0 (vD λ _ _ i=>(p3.M<|l.M i).A<|wR j)
lemma pad(s:hcard J<=hcard K)(x:p.ys t J)(l:lL x):∃y:p.ys t K,lL y/\y.pen<=x.pen/\y.KH9<=x.KH9 ∧ y.width=x.width/\y.pay=x.pay:=by
 have e:hcard (nF Unit)=1:=by
   refine(w5 pS _) ?_;intro;simp
 have r:z.G.res (hcard<|nF Unit)=1:=by
   rw[e];rw[dcZ,dc7]
 obtain⟨y,k,j,w,b,h⟩:=reel (K:=K) (by rw[e,dbr];exact s)
   (λ _:nF Unit=>x) (vD λJ _ _=>l J)
 simp only[q5,r,dbr]at j w b h;exact⟨y,k,j,w,b,funext h⟩
end ys
namespace Mix
abbrev Pad:=HFin<|EjN 6
abbrev yy:=HFin<|EjN 10
instance:wc z.G Pad:=dbz<|KX3 (aJ z) (i:=6) aZ
instance:wc z.G yy:=dbz<|KX3 (aJ z) (i:=10) aZ
lemma zb2(I:qx)[qpC.Small I]:hcard I<=hcard Pad:=by
 rw[Pad,dcS,<-dbJ (α:=ℝ)];exact(dbJ (α:=ℝ)).mpr (KGX (i:=5) (j:=6) aZ<|qpC.small_mod I)
lemma zrU:hcard yy*hcard Pad<=hcard Big:=by rw[yy,Pad,Big,dcS,dcS,dcS,<-dbJ (α:=ℝ),dct];exact zIQ
lemma Nb(p:Job m):qWe.Mod (hcard p.tests):=p.ok.tests_small.2
instance (p:Job m):Testable p.tests:=dby z.G _
variable{t:Template m.C}
section
variable(d:Menu p)(x:p.ys t I)
def qD:=va λi=>x.pay<|d i
def loss:=alarm (max (max x.pen (x.KH9-O0 z 15))<|max (1/O0 z 7-x.width) (qD d x+O0 z 11)) λj=> |x.pay j| - O0 z 7
lemma legal_loss:lL (loss (t:=t) (p:=p) (I:=I)):=by unfold loss qD;exact λI_1=>vB λJ r x a=>vB λJ_1 r x_1 a=>wa (legal_alarm J_1) (wa (Scale.legal_max J_1) (wa (Scale.legal_max J_1) (v1 (ys.qmE J_1) ‹Plot x_1›)<|wb (v1 (Scale.legal_sub J_1)<|v1 (ys.t0 J_1) ‹Plot x_1›)<|O0 z 15)<|wa (Scale.legal_max J_1) (wa (Scale.legal_sub J_1) (v2 (1/O0 z 7) J_1)<|v1 (ys.legal_width J_1) ‹Plot x_1›)<|wb (v1 (Scale.legal_add J_1)<|v1 (v1 (wb (Scale.legal_sum J_1) Page) (vd λi=>(inferInstance:wc z.G Page))) (vB λJ_2 r_1 x_2 a=>wa (ys.legal_pay J_2) (v1 (dcs ‹Plot x_1› J_2)<|v1 (vf r_1 J_2)<|deF J_2)<|wa (wb (wb (legal_ieval J_2) Page) p.tests) (v1 (dcs ‹Plot x› J_2)<|v1 (vf r J_2)<|v1 (vf r_1 J_2)<|deF J_2) ‹Plot x_2›))<|O0 z 11) (vB λJ r x a=>v1 (v1 (Scale.legal_sub J)<|v1 (Scale.legal_abs J)<|wa (ys.legal_pay J) (v1 (dcs ‹Plot x_1› J)<|v1 (vf r J)<|deF J) ‹Plot x›)<|v2 (O0 z 7) J)
lemma trial(l:lL x){e}:loss d x<=e ↔ ((x.pen<=e/\x.KH9-O0 z 15<=e)∧ (1/O0 z 7-x.width<=e/\qD d x+O0 z 11<=e))∧ ∀j, |x.pay j| - O0 z 7<=e:=by
 have u:lL (λj=> |x.pay j| - O0 z 7):=vD λJ _ k=>(Scale.legal_sub.M<|Scale.legal_abs.M<|(ys.legal_pay.M<|l J).A k).A<|wR<|O0 z 7
 rw[loss,QR u,max_le_iff,max_le_iff,max_le_iff]
structure Fair:Prop where
 pen:x.pen<=x.width/100
 KH9:x.KH9<=2*O0 z 15
 width:1/O0 z 8<=x.width
 cash:qD d x ≤ -O0 z 11/2
 small (j): |x.pay j| ≤ 2*O0 z 7
lemma fair(l:lL x)(h:loss d x<=1/O0 z 9):Fair d x:=by
 obtain⟨⟨⟨a,b⟩,c,f⟩,g⟩:=(trial d x l).mp h;have q:=qzS (aJ z) a c
 exact⟨q.1,by rw[two_mul];exact sub_le_iff_le_add.mp<|b.trans<|bh (aJ z) 15 aZ,q.2,qmd (aJ z) f,λj=>by rw[two_mul];exact sub_le_iff_le_add.mp<|(g j).trans<|bh (aJ z) 7 aZ⟩
end
end Job.Mix
end
end Flux
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Obj-> oI
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
open Forge (qh3 qh4 qh5 qh6)
section
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}
variable[wc z.G I][wc z.G J]
namespace Mix
variable{t:Template m.C}
open HX.Obj
variable(d:Menu p)(x:p.ys t I)
lemma ztx:qD d x=(d.D (p.deck I) x.1.hi-d.D (p.deck I) x.1.lo-6*x.width)*d.denom:=by
 unfold qD ys.pay Menu.D
 simp_rw [show ∀j,6*p.target j*x.width=(6*x.width)*p.target j by intro;ring]
 rw[ddR,ddR,dcy]
 · rw[<-Menu.denom,sub_mul,sub_mul,
    div_mul_cancel₀ _ d.z5.ne',div_mul_cancel₀ _ d.z5.ne']
 ·exact d.uv
 ·exact d.t9 _ _
 ·exact d.t9 _ _
 ·exact vD λ _ _ i=>(Scale.legal_sub.M<|(d.t9 _ _).M i).A<|(d.t9 _ _).M i
 ·exact vD λP _ i=>(Scale.legal_mul.M<|wR (6*x.width)).A<|d.uv.M i
variable[qpC.Small I]
lemma zeh(a:(p.deck I).Safe x.1.lo)(b:(p.deck I).Safe x.1.hi)(j):|x.pay j| ≤ O0 z 7:=by
 have r:=p.Az (I:=I) (by
  rw[Big,dcS,<-dbJ (α:=ℝ)]
  exact(dbJ (α:=ℝ)).mpr (KGX (i:=5) (j:=12) aZ<|qpC.small_mod I))
 have lo:=r.mono j (p.deck I).eQ a bot_le;have hi:=r.mono j b (p.deck I).safe_top le_top;rw[(qH j).bot]at lo;have m:(p.deck I).X.dim=z.G.res (hcard I)*p.V.dim:=p.base.eW
 have w:x.width<=(p.deck I).X.dim:=by
  rw[ys.width,Sector.dim_obj];exact(dcj _ x.1.lo.dim_nonneg).trans x.1.hi.dim_le
 have h:0<=x.width:=x.1.obj.dim_nonneg;rw[ys.pay];refine qjJ (aJ z) lo hi (r.cap j) (r.mono j a b x.1.le) w h ?_ (p.OQ j).2.1;rw[m];exact(HE (KX5 (aJ z) (i:=5) aZ)<|qpC.small_mod I).mul p.zD.2.1
omit [qpC.Small I]in
private lemma quiet{U}(a:(p.deck I).Safe U):(p.deck I).KA4 U≤ O0 z 15:=by
 exact(cE (aJ z) (i:=14) (j:=15) aZ aZ (x:=(p.deck I).KA4 U) a).le
lemma zOI(g:d.Delivery t):∃y:p.ys t Pad,lL y/\loss d y<=0:=by
 obtain⟨J,i,j,s,u,q,a,b,c,r,width,h⟩:=g;let x:p.ys t J:=⟨s,u⟩
 have l:lL x:=λP=>plot_sigma_mk (α:=λ _=>Sector<|pow p.V J)
  (T:=Space.hom (internalSpace Dyn) m.C.zoneSpace)
  (γ:=λ _ s=>oI.El t.N->Obj.Sub (Sector.obj s)) (y:=λ _=>u) (v2 s P)<|q P
 change _<=x.width at width;change d.D (p.deck J) x.1.hi-d.D (p.deck J) x.1.lo<=2*x.width at h
 have e:qD d x+O0 z 11<=0:=by
  rw[ztx];exact qjK (aJ z) width h d.z5 d.ZA.2.2.2
 obtain⟨y,v,f,n,w,k⟩:=x.pad (zb2 J) l
 refine⟨_,v,(trial d y v).mpr ⟨⟨⟨f.trans r,sub_nonpos.mpr<|n.trans<|(x.xY l).mpr ⟨⟨quiet a,quiet b⟩,λi=>quiet<|c i⟩⟩,by rw[w];exact sub_nonpos.mpr width,by unfold qD;rw[k];exact e⟩,λj=>by rw[k];exact sub_nonpos.mpr<|zeh x a b j⟩⟩
end Job.Mix
end
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Legal-> lL,NSA.Scale.sum-> va
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
open Forge (qh3 qh4 qh5 qh6)
variable{z:wh}
section
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
namespace Mix
variable{t:Template m.C}
abbrev File(p:Job m):=Arr p.tests<|HFin (EjN 19+1)
abbrev Deck(p:Job m):=Arr (File p) (Arr Page p.tests)
def gs(d:Deck p):=∀(u:(Arr (File p) (Arr p.tests qt))) (R:qt),(∀c j, |u c j| ≤ R) → (∀c,hsum (λi=>u c<|d c i)≤ -(hcard p.tests*R)) → ∃c:(Arr yy<|File p),∀j,(max (hsum λi=>u (c i) j) 0)^2 ≤ (EjN 10:qt)*(hcard p.tests*R^2)
lemma strategy(p:Job m):∃d:Deck p,gs d:=by
 have j:=p.ok.exists_test;have k:=z.G.small_hFinite p.tests;have h:0<EjN 19:=(hnatCast_lt (α:=ℝ)).mp (by rw[hnatCast_zero,deD];exact zero_lt_two.trans_le<|dcC _)
 exact xb.strategy (EjN 19) (EjN 10) p.tests j k h
instance (p:Job m):wg (File p):=by
 have fi:=z.G.small_hFinite p.tests;unfold File
 (revert fi;refine(w5 (w0 p.tests<|EjN 19) _) ?_;intro _ fi)
 infer_instance
lemma few(p:Job m):hcard (File p)<=tinyHorizon:=by
 apply zIC;have b:(hcard p.tests:qt)*(2*hlog (Ej 19))<=Slack 2:=zzF<|Nb p;have j:=z.G.small_hFinite p.tests;have h:=dcC 19;unfold Ej at b h;unfold File Cloud
 generalize EjN 19=N at *
 (revert j b h;refine(w5 (ad (w0 p.tests N)<|Slack 2) _) ?_;intro⟨⟨_,N⟩,k⟩ j b h)
 rw[Nat.card_fun,Nat.card_fin,Nat.cast_pow]
 push_cast at *
 have e:((N:ℝ)+1)<=(N:ℝ)^2:=by nlinarith only[h]
 calc
   _<=((N:ℝ)^2)^_:=pow_le_pow_left₀ (by positivity) e _
   _<=_:=by
     rw[<-Real.log_le_log_iff (by positivity) (Real.exp_pos _),
       Real.log_pow,Real.log_pow,Real.log_exp]
     simpa using b
instance (p:Job m):Testable (File p):=testable_of_tiny inferInstance<|few p
lemma zw6(g:∀d:Menu p,d.Delivery t)(d:Deck p):∃x:File p->p.ys t Pad,lL x /\ ∀c,Fair (d c) (x c):=by
 obtain⟨x,l,h⟩:=Browsable.choose (hl:=vD λ _ _ a=>legal_loss.M<|(vf d).M a) (ys.qks (p:=p) (t:=t) (I:=Pad))
  inferInstance (few p) (λc=>loss<|d c) (λc=>zOI (d c)<|g<|d c)
  (ε:=1/O0 z 9)<|one_div_pos.mpr<|ejPos (aJ z) (i:=9) aZ
 exact⟨x,l,λc=>fair (d c) _ (λP=>l.M<|wR c)<|h c⟩
lemma rounds{d:Deck p}(h:gs d){x:File p->p.ys t Pad}(l:lL x)(g:∀c,Fair (d c)<|x c):∃c:(Arr yy<|File p),∀j,va (λi=>(x<|c i).pay j)≤ O0 z 10/O0 z 9:=by
 obtain⟨u,s,a⟩:=Legal.approxRes2 (f:=λc j=>(x c).pay j)
  (vD λ _ _ h=>vB λ _ r _ k=>(ys.legal_pay.M<|l.M<|h.R r).A k)
  (vD λP _ _=>v2 p.tests P)
 obtain⟨u,rfl⟩:=s.internal
 have k c j: |u c j| ≤ Ej 8:=available (aJ z) (a c j)<|(g c).small j
 have v c:hsum (λi=>u c<|d c i)≤ -(hcard p.tests*Ej 8):=by
  have e:(eG z.G.v (hsum λi=>u c<|d c i) (qD (d c)<|x c).val):=ddV (vD λ _ _ h=>(vf<|u c).M<|(vf<|d c).M h) λi=>a c<|d c i;exact enough (aJ z) (Nb p) e (g c).cash
 obtain⟨c,e⟩:=h u _ k v;refine⟨c,λj=>?_⟩
 have b:(eG z.G.v (hsum λi=>u (c i) j) (va λi=>(x<|c i).pay j).val):=ddV (vD λP _ i=>((wb (legal_ieval.M<|wR p.tests) qt).A<|s.M<|(vf c).M i).A<|wR j) λi=>a (c i) j;exact zrQ (aJ z) (Nb p) b<|e j
lemma mix(g:∀d:Menu p,d.Delivery t):
   ∃y:p.ys t Big,lL y/\y.pen<=y.width/100/\y.KH9≤ O0 z 16 ∧
     O0 z 10*(1/O0 z 8)<=y.width /\ ∀j,y.pay j≤ O0 z 10/O0 z 9:=by
 obtain⟨d,h⟩:=strategy p;obtain⟨x,l,f⟩:=zw6 g d;obtain⟨c,k⟩:=rounds h l f;have r:lL (λi=>x<|c i):=vD λ _ _ k=>l.M<|(vf c).M k;have u:lL (λi=>(x<|c i).width):=vD λ _ _ k=>ys.legal_width.M<|r.M k;obtain⟨y,s,v,w,e,a⟩:=ys.reel zrU (λi=>x<|c i) r;have q:z.G.res (hcard yy)= O0 z 10:=by rw[yy,dcS];rfl
 refine⟨y,s,v.trans ?_,w.trans ?_,?_,λj=>(a j).le.trans<|k j⟩
 · rw[e,div_eq_inv_mul,<-dcy]
   · refine dbZ (vD λ _ _ i=>ys.qmE.M<|r.M i)
       (vD λP _ i=>(Scale.legal_mul.M (v2 (100:z.G.R)⁻¹ P)).A<|u.M i) λi=>?_
     rw[<-div_eq_inv_mul];exact(f<|c i).pen
   ·exact u
 · calc
     _<=va (λ _:yy=>2*O0 z 15):=
       dbZ (vD λ _ _ i=>ys.t0.M<|r.M i)
         (vD λP _ _=>v2 (2*O0 z 15) P) λi=>(f<|c i).KH9
     _<=_:=by rw[q5,q];exact qnG<|vR (z:=z)
 · rw[e,<-q,<-q5]
   exact dbZ (vD λP _ _=>v2 (1/O0 z 8) P) u λi=>(f<|c i).width
lemma clear{U:(p.deck I).X.Sub}(h:(p.deck I).KA4 U≤ O0 z 16):p.Sync U:=by
 exact m8<|I3 ((p.deck I).Yn U) h<|KU5 (aJ z) (i:=16) (j:=16) aZ aZ
lemma answer(g:∀d:Menu p,d.Delivery t):p.toRequest.Answer t:=by
 obtain⟨y,l,e,w,h,k⟩:=mix g;obtain⟨⟨a,b⟩,r⟩:=(y.xY l).mp w;have one:1<=y.width:=Vw (aJ z) h;refine⟨_,y.2,clear a,clear b,λj=>?_,one,(λP=>plot_sigma_snd<|l P),λi=>clear<|r i,e⟩
 change(p.deck Big).price j y.1.hi-(p.deck Big).price j y.1.lo ≤
  10*p.target j*y.width
 specialize k j;rw[ys.pay]at k;exact qfk (aJ z) (p.OQ j).1 (p.OQ j).2.2 h k
end Job.Mix
end
lemma reduction(h:Plate.Theorem)(j:Solver):Theorem:=by refine⟨prediction,?_⟩;intro z _ m r a ok setup t;let p:Job m:=⟨a,r,ok,setup.double⟩;exact Job.Mix.answer (p:=p) λd=>d.qsd h j setup t
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,Square.Params.Land.Holds-> sH,NSA.Rep-> rR,NSA.Transfer.Prog.tr_readProp-> V8x,PrismAPI-> R1,Spectrum.WAPI-> R2,HPrime-> R3
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
section
open Filter
variable[R1](z:Run)[z.qr.OffBook]
 {p:R3} {o:Obs z.G} (hp:z.cfg.Has p)
 {I:Type} [Nonempty I] [Fintype I] {e:(Arr (fixed I)<|z.cfg.k.fin p)}
 {c:Palette z.H I}
open NSA.Transfer NSA.Tiny NumberField in
set_option maxHeartbeats 580000 in
private lemma XE7(h:pred (ad (w0 z.p p) e) λr=>Function.Bijective r.2)(d:z.cfg.Cell p)(j:I):d∈z.cfg.placeFlag (seatPoint<|e<|std j)↔z.tH hp e (z.uE hp d)=std j:=by
 let G:=z.X0E hp
 have v:Val G (Arr (fixed I)<|z.cfg.k.fin p) (λt=>I->FinEmb (X0O t.1).K t.1.1.2):=by constructor;intro a q r;exact dcR (zs I)<|NF.rep_fin ((z.X3V hp).get (s:=q) r) r.1.2
 obtain⟨a,q,m⟩:=(pT (pT G d<|z.X1Y hp) e (pR v)).ok
 let t:=λi=>(q i).1.1
 have M:G.valid a t:=m.1.1
 have V:=NF.rep_fin ((z.X3V hp).get (s:=t) M) M.1.2
 have R:rR a (seatPoint<|e<|std j) _:=zr (zm (zm zk V) (db2 (zs I) V m.2 (zs j)))
 have Q:rR a (z.cfg.placeFlag<|seatPoint<|e<|std j) _:=zr (zm ((z.X09 p).get (s:=λi=>(t i).1) M) R)
 have Y:rR a (z.uE hp d) _:=zr (zm (G.sound (s:=t) M) m.1.2)
 let D:=ad (w0 z.p p) e
 have b:D.valid a (λi=>⟨⟨⟨(),X0O (t i).1⟩,(t i).1.1.2⟩,(q i).2⟩):=⟨⟨⟨rfl,M.1.1.1.1.2⟩,M.1.2⟩,m.2⟩
 have H:=(V8x _ _ _ _ (D.sound b)).mp h
 have X:=(show rR a (z.tH hp e) _ from zr ((hold D hp).sound (j:=a) (s:=λi=>⟨⟨⟨⟨(),X0O (t i).1⟩,(t i).1.1.2⟩,(q i).2⟩,(t i).2⟩) b))
 refine(zi (rep_truth (db2 ((z.X1Y hp).get (s:=t) M) (zs Prop) Q m.1.2)) (ze (db2 ((z.X0y hp).get (s:=t) M) (zs I) X Y) (zs j))).mpr ?_
 refine H.mono ?_;intro i h
 let E:=(q i).2
 let f:=(X0O (t i).1).emb (t i).2
 suffices ∀v,v=E j↔Function.invFun (f ∘ E) (f v)=j from this _
 rintro v;obtain⟨k,rfl⟩:=h.2 v
 have e:Function.invFun (f ∘ E) (f (E k))=k:=Function.leftInverse_invFun (f.injective.comp h.1) k
 rw[e,h.1.eq_iff]
set_option maxHeartbeats 440000 in
lemma zvf[z.Starry](J:(pred (ad (w0 z.p p) e) λR=>Function.Bijective R.2))(X:z.press.toPlant.Fits (z.label z.v p) (z.tH hp e) c)(j:I){U:z.H.Zone z.B0}{i:z.Bit o}(l:U<=z.b3 p)(N:((U).contains i)):∃y,(c.pick {j} U).contains y/\((c.pick {j}ᶜ U).contains (i-y))∧ ∀ᶠ ω in z.KQ6 p o,Same z.cfg.sea ((z.cfg.prune<|z.cfg.placeFlag<|seatPoint<|e<|std j).hit<|ω.color i) (ω.color y):=by
 obtain⟨x,T,rfl⟩:=(z.anchor p).lift<|l N;let W:=(z.flood p z.mast).whereIn z.pull U
 have d:W.image z.pull<=U:=by
   intro o y h;obtain⟨a,t,rfl⟩:=db6.mp h;exact(ddT.mp t).2
 let m(s:Set I):z.Mask:=by
   refine(w9 (w0 z.feed.loc<|z.tH hp e) _) ?_;exact λρ v=>ρ.2 v∉s
 have r(s:Set I) {a} (t:((c.pick s W).contains a)):((c.pick s U).contains<|z.H.act z.pull a)∧ ∀ᶠ ω in z.KQ6 p o,z.uE hp ω.cell∈m s →
     (sH z.cfg.sea<|ω.color<|z.H.act z.pull a):=by
   refine⟨c.mono s d<|c.sends s W z.pull<|db6.mpr ⟨_,t,rfl⟩, ?_⟩
   have g:c.pick s (z.flood p z.mast)=z.kU p (m s):=X.veil s z.KG4.listen (m s) (by
     unfold m
     (refine(w8 (ad (w0 z.feed.2<|z.label z.v p)<|z.tH hp e) _) ?_;rintro⟨⟨_,p⟩,n⟩)
     intro v _;exact Iff.rfl)
   have Q:W<=z.flood p z.mast:=fun {_} _ h=>(ddT.mp h).1;exact z.So hp (Q<|c.pick_le s W t)<|g.le<|c.mono s Q t
 have f:(c.pick {j}ᶜ W⊔c.pick {j} W).contains x:=by
   rw[sup_comm,c.split];exact ddT.mpr ⟨T,N⟩
 obtain⟨a,t,b,Z,rfl⟩:=Zone.mem_sup.mp f;obtain⟨u,V⟩:=r _ t;obtain⟨q,A⟩:=r _ Z;rw[HX.act_add];refine⟨_,q,by simpa using u,?_⟩
 filter_upwards [z.Ro hp (l<|c.pick_le _ _ u)<|l<|c.pick_le _ _ q,V,A]
   with ω add pa pb
 have E:=z.XE7 hp (e:=e) J ω.cell j
 by_cases k:ω.cell∈z.cfg.placeFlag (seatPoint<|e<|std j)
 · rw[z.cfg.prune_on k]
   apply add.trans;rw[Same,dcd];rw[E]at k;exact pa ((auxSeat (z.tH hp e) (z.uE hp ω.cell) j).1 k)
 · rw[z.cfg.prune_off k]
   apply Same.symm;rw[Same,sub_zero];rw[E]at k;exact pb ((auxSeat (z.tH hp e) (z.uE hp ω.cell) j).2 k)
end
variable[R1](z:Run)[z.qr.OffBook][z.Starry]
lemma seated(hc:z.press.toPlant.B7)(t:Printing z.sheets)[Fair<|z.zF t z.VN]:(z.zF t z.VN).press.Seated:=by
 let b:=z.zF t z.VN;intro p hp I _ _ e he;obtain⟨c,hc⟩:=hc _ ((z.Yf z.v p).mp hp) _<|z.zu4 hp e (by(revert he;refine(w5 (ad (w0 z.p p) e) _) ?_;rintro⟨⟨⟨_,r⟩,p⟩,e⟩ he);exact he);refine⟨c,hc.dim,?_⟩;intro s m hs hm i;let f:=seatPoint<|e<|std i
 have j:b.VY c {i} (b.prune<|b.placeFlag f):=by
  intro o U x l h;obtain⟨y,u,e,k⟩:=z.zvf hp (e:=e) (by(revert he;refine(w5 (ad (w0 z.p p) e) _) ?_;rintro⟨_,e⟩ he);exact he) hc i l h;exact⟨y,u,e,k.filter_mono (z.JI ..)⟩
 have k:=b.cruise_note hp hs hm hm (b.note_mask f s) (b.prune_sends ..);exact j.paints k.paints k.source
end Run
variable[R1][R2]
lemma Run.funded(z:Run)[z.qr.OffBook](hc:z.press.toPlant.B7)(k:Provisions z.p)(l:z.M9):∃d:z.Engagement,(z.plates d.printing).Seated:=by
 obtain⟨a,j⟩:=z.span.2.1;obtain⟨p,h⟩:=z.qjh z.span l;let:=z.span.1;let b:=z.zF p z.VN;let:=z.fair k h
 exact⟨⟨z.span.1,a,j,(z.plates p).stitch b.stencil,z.zD6 h _,b.fitted,b.gauges,b.air,b.wind⟩,z.seated hc p⟩
lemma Playhouse.funded(z:Playhouse)(hc:∀v,(z.fuel v).toPlant.B7)(h:Provisions z.p)(j:(pred (pT pS z.1 vM) λR=>Program.qcy R.2.toProgram)):∃b:Showpiece z,b.Premiere/\Gauges (b.plates .mid .big)/\(b.plates .mid .big).Seated:=by
 let:=z.qZZ h j
 choose f hf using λv r=>(z.m3 v r).funded (hc v) h z.qY2
 let d:CurtainCall z:=⟨f⟩;exact⟨d.piece,⟨d.ready,d.signed,zgw z h⟩,d.gauges,hf .mid .big⟩
lemma zrF(x:Geo.Goal)(y:Gate.Audience)(c:Hospitality)(d:∃K0,10^12<=K0/\Uniform K0)(g:Oracle.Ready):Roster:=by
 obtain⟨K0,v,t⟩:=d;refine⟨K0,v,?_⟩;intro a cost i;obtain⟨s,r,h⟩:=ziI x c t a cost i;obtain⟨q,rfl,bits,k⟩:=qnF s r
 obtain⟨p,e,u⟩:∃p,zcL p=q/\(pred (pT pS p vM) λR=>Production.qbn R.2):=by
   have house:=r.privileges
   (revert house;refine(w5 (pT pS q vM) _) ?_;rintro⟨_,q⟩ house)
   exact booking y q house.house
 have l:pH p=(by refine(im (pT pS q vM) _).pick ?_;exact λR=>R.2.toScenery):=by
   (revert e;refine(w5 (ad (pT pS p vM) q) _) ?_;rintro⟨⟨_,p⟩,q⟩ e);change p.toProgram=q at e;subst q;rfl
 have j:Provisions p:=by
   refine⟨l.symm ▸ r, ?_,u⟩;rw[<-zsQ];have:((by refine(im (pT pS p vM) _).pick ?_;exact λρ=>ρ.2.bits):Hy ℕ)=(by refine(im (pT pS q vM) _).pick ?_;exact λρ=>ρ.2.bits):=by
     (revert e;refine(w5 (ad (pT pS p vM) q) _) ?_;rintro⟨⟨_,p⟩,q⟩ e);change p.toProgram=q at e;subst q;rfl
   rw[this,bits]
 let z:=j.zgv g FQ.delivery
 obtain⟨b,w⟩:=z.funded (λ _=>FQ.colored _) j
   (show(pred (pT pS p vM) λR=>Program.qcy R.2.toProgram) by(revert e k;refine(w5 (ad (pT pS p vM) q) _) ?_;rintro⟨⟨_,p⟩,q⟩ k e);change p.toProgram=q at e;subst q;exact k)
 refine⟨z,b,Soundstage.qVl ?_,w⟩;change snapshot (pH p)=_;rwa[l]
end EllipticRank.Casting
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
section
open RankCircuits.NSA
namespace RFS.Init
section
open EllipticRank RankCircuits
lemma produce:PNT.Effective/\WY:=by
 have:=prismAPI;have:=Spectrum.wapi_of_prism
 have h:=Apex.hospitality<|Conjectures.Bsd.ShaInitialV2.AG.starGoal zzStar;obtain⟨fees,s⟩:=Casting.fees h;have j:=Geo.zoV λc V=>SAM.sampling c V;have k:=Casting.zrF j EllipticRank.Gate.fullAudience h fees NSA.Oracle.ready;have l:=Flux.reduction PlateBuild.build XTR.solver;exact⟨s,Desk.zfY l Desk.sheet_music k⟩
end
instance [TapeTheory] [FlagTheory.{1}] [RCPortalTheory] [WearTheory] [ShowTheory] [PodTheory.{1}]:InitialTheory:=ziH produce.2
end RFS.Init
end
namespace RFS
lemma main:MainStatement:=have _:=zGb;have _:=cabinetPortalTheory;have _:=zor;have _:=zaX;have _:=edgeCollision;have _:=qfB;have _:=zi8;have _:=qd2 Jets.qZe;have _:=qqI
 reduceToSeed (@Seed.approx pads) Assembly.impossible
end OAI.NumberTheory.RFS

end
theorem Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm : (by
  classical
  exact let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point) :=
  RationalRank.of_computable (RationalRank.rank_from_sha OAI.NumberTheory.RFS.main)
