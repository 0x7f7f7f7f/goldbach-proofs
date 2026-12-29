import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D027
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D026
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Curve
open scoped Square.CastFees
namespace Freight
section
variable {G σ:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X:C.Obj} {X' :HPrime→ H.Obj} [C.Compact] [W.Graded]
set_option synthInstance.maxSize 2048 in
theorem turn {a:W.Bundle X X'} {f:(OAI.NumberTheory.RankCircuits.HX.Hom X X)} {c}
  (hf:f.Bijective) (h:a.Budget σ a f c):
  a.Budget σ a (f.inv hf) c:=by
 simpa using h.inverse (f.inv hf) (by apply Hom.ext;intro x;simp) (by apply Hom.ext;intro x;simp)
end
end Freight
set_option synthInstance.maxSize 2048 in
structure Freight (z:Station) (s:Slot) (f:(OAI.NumberTheory.RankCircuits.HX.Hom (z.X s) (z.X s))) (c:(fixed ℝ)):Prop where
 raw {x M}:z.u.Mod x→ z.Worn M→
  (z.slot s x M).Budget z.u (z.slot s x M) f c
 sq (k:SQ.Setup z) {x M}:z.u.Mod x→ k.Ready M→
  (k.slot s x M).Budget z.u (k.slot s x M) f c
namespace Freight
variable {z:Station} {s:Slot} {f g:(OAI.NumberTheory.RankCircuits.HX.Hom (z.X s) (z.X s))} {c d:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem comp (b:z.Freight s g d) (a:z.Freight s f c):
  z.Freight s (g.comp f) (c+d) where
 raw hx hm:=(b.raw hx hm).comp (a.raw hx hm)
 sq k _ _ hx hm:=(b.sq k hx hm).comp (a.sq k hx hm)
set_option synthInstance.maxSize 2048 in
theorem inv (a:z.Freight s f c) (hf:f.Bijective):
  z.Freight s (f.inv hf) c where
 raw hx hm:=turn hf (a.raw hx hm)
 sq k _ _ hx hm:=turn hf (a.sq k hx hm)
set_option synthInstance.maxSize 2048 in
theorem pure (b:z.Freight s (g.comp f) c) (hg:g.Bijective) (a:z.Freight s g 0):
  z.Freight s f c:=by
 have h:=(a.inv hg).comp b
 rwa [← Hom.comp_assoc,show (g.inv hg).comp g= Hom.id _ by apply Hom.ext;intro x;simp,Hom.id_comp,add_zero] at h
set_option synthInstance.maxSize 2048 in
theorem relax (b:z.Freight s f c) (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (c) (d)):
  z.Freight s f d where
 raw hx hm:=(b.raw hx hm).relax h
 sq k _ _ hx hm:=(b.sq k hx hm).relax h
variable {r:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem ver (hs:s.Mod z.u) {A} (ha:z.OK A)
  (hr:0≤ r) (mr:z.u.Mod r) (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (z.ht A) (r)):
  z.Freight s (z.ver s A) (r*s.nu) where
 raw {x M} hx hm:=by
  have y:z.u.Mod (x+ r):=by apply Scale.Mod.add<;> first | assumption | exact Scale.mod_one _
  have a:=z.slot_ver hs hx y hm hm ha (B35.plus (B35.le (le_refl x)) h) (fun _ _=> ha.flies ..)
  simpa [max_eq_right hr] using (z.slot_price_width (z.live hs) y hx hm).comp a
 sq k {x M} hx hm:=by
  have y:z.u.Mod (x+ r):=by apply Scale.Mod.add<;> first | assumption | exact Scale.mod_one _
  have a:=k.slot_ver hs hx y hm hm ha (B35.plus (B35.le (le_refl x)) h) (fun _ _=> ha.flies ..)
  simpa [max_eq_right hr] using (k.slot_price_width hs y hx hm).comp a
set_option synthInstance.maxSize 2048 in
theorem br [PlaceAPI] (hs:s.Mod z.u) {A} (ha:z.OkB A)
  (hr:0≤ r) (mr:z.u.Mod r) (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (z.htB A) (r)):
  z.Freight s (z.br s A) (z.frostFee s+ r*s.nu) where
 raw {x M} hx hm:=by
  have y:z.u.Mod (x+ r):=by apply Scale.Mod.add<;> first | assumption | exact Scale.mod_one _
  have a:=z.slot_frost hs hx y hm ha (B35.plus (B35.le (le_refl x)) h)
  simpa [max_eq_right hr] using (z.slot_price_width (z.live hs) y hx hm).comp a
 sq k {x M} hx hm:=by
  have y:z.u.Mod (x+ r):=by apply Scale.Mod.add<;> first | assumption | exact Scale.mod_one _
  have a:=k.slot_frost hs hx y hm ha (B35.plus (B35.le (le_refl x)) h)
  simpa [max_eq_right hr] using (k.slot_price_width hs y hx hm).comp a
set_option synthInstance.maxSize 2048 in
theorem denom (hs:s.Mod z.u) {b} (hb:z.OK (z.scalar b)) (nb:b≠ 0)
  (cb:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (z.ht (z.scalar b)) (0))
  (a:z.Freight s ((z.ver s (z.scalar b)).comp f) c):z.Freight s f c:=
 by
  have m:z.u.Mod (z.ht (z.scalar b)):=B35.bounded z.u.mod_zero z.u.mod_zero
   (B35.le (z.ht_nonneg _)) cb
  have d:z.Cheap (z.scalar b):=(B35.down m (z.price_nonneg _) (z.price_le hb)).mono z.gaps_d.1.le
  exact a.pure (z.ver_scalar_bijective (z.live hs) d nb)
   (by simpa using Freight.ver hs hb le_rfl z.u.mod_zero cb)
end Freight
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Tally Book Label Ticket IPred
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X:C.Obj} {I:NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
structure TicketJoin (P:I→ B.Ticket X) (L:IPred I→ B.Ticket X):Prop where
 legal:Legal L
 low {s i}:i∈ s→ P i≤ L s
 high {s R}:(∀ i,i∈ s→ P i≤ R)→ L s≤ R
open NSA.Transfer NSA.Transfer.Prog NSA.Pin21
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
lemma move39m {g a b x y:G.R} (h:pinLE g a b) (e:x-y=a-b):pinLE g x y:=by
 unfold pinLE
 rw [e]
 exact h
lemma past39:Legal (@past I):=by
 let p:Arr I (IPred I):=(im (ad start I) _).pick (fun _ i j=> WellOrderingRel j i)
 have e:past= ieval p:=by
  funext i
  unfold p
  refine (ask (ad (ad start I) i) _).use ?_
  rintro ⟨⟨_,A⟩,a⟩
  rfl
 rw [e]
 exact legal_ieval_const p
lemma next39:Legal (fun i:I=> plus i (past i)):=by
 refine legal_fun fun _ _ p=>?_
 exact (IPred.legal_plus.map p).app (past39.map p)
lemma sum39 [G.Small I] {r:G.R} (sm:Grow r (G.res (hcard I)) 1)
   {f g:I→G.R} (lf:Legal f) (lg:Legal g) (h:∀i,pinLE r (f i) (g i)):
   pinLE r (Scale.sum f) (Scale.sum g):=by
 letI:Testable I:=Scale.Small.testable G _
 by_cases ne:Nonempty I
 swap
 · exact AlmostLE.of_le (Scale.sum_mono lf lg (fun i=>(ne ⟨i⟩).elim))
 have ld:Legal (fun i=>f i-g i):=legal_fun fun _ _ p=>
   (Scale.legal_sub.map (lf.map p)).app (lg.map p)
 obtain ⟨i,ub⟩:=ld.exists_max
 have u:=Scale.sum_mono ld (legalK (f i-g i)) ub
 rw [Scale.sum_const,Scale.sum_sub lf lg] at u
 have nn:0≤G.res (hcard I):=by
   have l:0≤Scale.sum (fun _:I=>(1:G.R)):=Scale.sum_nonneg (legalK (1:G.R)) (fun _=>zero_le_one)
   rwa [Scale.sum_const,mul_one] at l
 have b:=AlmostLE.mul_left_nonneg (move39m (x:=f i-g i) (y:=0) (h i) (by abel)) nn sm
 rw [mul_zero] at b
 exact move39m (AlmostLE.trans (AlmostLE.of_le u) b) (by abel)
lemma sumEq39 [G.Small I] {r:G.R} (sm:Grow r (G.res (hcard I)) 1)
  {f g:I→G.R} (lf:Legal f) (lg:Legal g) (h:∀i,AlmostEq r (f i) (g i)):
  AlmostEq r (Scale.sum f) (Scale.sum g):=
 AlmostLE.antisymm (sum39 sm lf lg (fun i=>AlmostEq.le (h i)))
  (sum39 sm lg lf (fun i=>AlmostEq.le (AlmostEq.symm (h i))))
lemma legalDiff39 (f:IPred I→G.R) (l:Legal f):
  Legal (fun i=>f (plus i (past i))-f (past i)):=by
 exact legal_fun fun _ _ p=>(Scale.legal_sub.map (l.map (next39.map p))).app (l.map (past39.map p))
set_option maxHeartbeats 620000 in
theorem TicketJoin.chain [G.Small I] {P:I→ B.Ticket X} {L:IPred I→ B.Ticket X}
   (h:TicketJoin P L) (R)
   (sm:OAI.NumberTheory.RankCircuits.Growth.Grow (B.r) (G.res (hcard I)) (1))
   (lp:Legal P:=by solve_by_elim [legal_auto]):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (B.r) ((L fullP).m R) (Scale.sum (fun i=> (P i).m (L (past i)⊔ R))):=by
 have bot:=le_iff.mp (h.high (s:=emptyP) (R:=R) (by simp))
 have e:=AlmostLE.antisymm bot (m_nn (L emptyP) R)
 have start39:AlmostEq B.r ((L fullP).m R) ((L fullP).m R- (L emptyP).m R):=by
   unfold AlmostEq
   rw [show (L fullP).m R- ((L fullP).m R- (L emptyP).m R)=(L emptyP).m R-0 by abel]
   exact e
 have lm:Legal (fun s=>(L s).m R):=by
   exact legal_fun fun _ _ a=>((Ticket.legal_m.map (legal_auto X _)).app (h.legal.map a)).app (legal_auto R _)
 refine AlmostEq.trans start39 ?_
 rw [←telescope _ lm]
 refine sumEq39 sm (legalDiff39 _ lm) ?_ ?_
 · refine legal_fun fun _ _ a=>?_
   have j:=((Ticket.legal_sup.map (legal_auto X _)).app (h.legal.map (past39.map a))).app (legal_auto R _)
   exact ((Ticket.legal_m.map (legal_auto X _)).app (lp.map a)).app j
 intro i
 let s:=past i
 have l:L (plus i s)≤P i⊔ L s:=by
   refine h.high ?_
   intro k hk
   rcases mem_plus.mp hk with rfl|g
   · exact sub₁
   · exact (h.low g).trans sub₂
 have r:P i⊔ L s≤ L (plus i s):=
   supLE (h.low (by simp)) (h.high fun k kx=>h.low (by simp [kx]))
 have a:=AlmostEq.trans (AlmostLE.antisymm (mono_right l R) (mono_right r R))
   (Ticket.chain (P i) (L s) R)
 change AlmostEq B.r ((L (plus i s)).m R- (L s).m R) ((P i).m (L s⊔ R))
 unfold AlmostEq
 rw [show (L (plus i s)).m R- (L s).m R- (P i).m (L s⊔ R)=
     (L (plus i s)).m R- ((P i).m (L s⊔ R)+(L s).m R) by abel]
 exact a
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
namespace Book
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj} {T:C.Obj}
open Tally IPred
namespace Label
open Ticket
variable {I:NSA.Obj.{0}} [G.Small I]
set_option synthInstance.maxSize 2048 in
def Batch (a:B.Label X) (b:I→ B.Label X):Prop:=
 ∀ {W},a.Cheap W→ ∀ P,
  (pinLE B.r (Scale.sum fun i=> (a.cut W).m (P⊔ (b i).cut ⊤)) ((a.cut W).m P))
private lemma mLegal39 {D:NSA.Obj.{0}} (Q P:B.Ticket X) {c:D→B.Label X} (l:Legal c):
  Legal (fun i=>Q.m (P⊔ (c i).cut ⊤)):=by
 refine legal_fun fun J _ v=>?_
 have x:=legal_auto X J
 have u:=((Label.legal_cut.map x).app (l.map v)).app (legal_auto ⊤ J)
 exact ((Ticket.legal_m.map x).app (legal_auto Q J)).app (((Ticket.legal_sup.map x).app (legal_auto P J)).app u)
private lemma pLegal39 (a:B.Label X) (U:X.Sub) {b:I→B.Label X} {V:I→X.Sub}
  (lb:Legal b) (lv:Legal V):Legal (fun i=>a.pen (b i) (V i) U):=by
 refine legal_fun fun J _ v=>?_
 exact ((((Label.legal_pen.map (legal_auto X J)).app (legal_auto a J)).app (lb.map v)).app (lv.map v)).app (legal_auto U J)
set_option maxHeartbeats 620000 in
theorem batch
   (small:(Grow B.r (G.res (hcard I)) 1))
   {a:B.Label X} {b:I→ B.Label X} (c:IPred I→ B.Label X)
   (sq: ∀ s (i:I),i∉ s→ ∃ p,a.Diamond (b i) (c s) (c (plus i s)) p)
   (lb:Legal b:=by solve_by_elim [legal_auto]) (lc:Legal c:=by solve_by_elim [legal_auto]):
   a.Batch b:=by
 intro W h P
 let F:=fun s=>(a.cut W).m (P⊔ (c s).cut ⊤)
 have lf:Legal F:=mLegal39 (a.cut W) P lc
 refine AlmostLE.trans (show pinLE B.r _ (F fullP-F emptyP) from ?_) ?_
 · rw [← telescope F lf]
   refine sum39 small (mLegal39 (a.cut W) P lb) (legalDiff39 F lf) ?_
   intro i
   obtain ⟨p,k⟩:=sq _ i (not_past i)
   exact move39m (k.two h P) (by unfold F;abel)
 · exact move39m (AlmostLE.add
     (diminish (a.cut W) (sub₁ (P:=P) (Q:=(c fullP).cut ⊤)))
     (m_nn (a.cut W) (P⊔ (c emptyP).cut ⊤))) (by unfold F;abel)
set_option maxHeartbeats 720000 in
theorem Batch.step
  (small:(Grow B.r (G.res (hcard I)) 1))
  {a:B.Label X} {b:I→ B.Label X} (batch:a.Batch b)
  {s:B.Label Y} {f} (h:s.Arrow a f)
  (D:Y.Sub) (U:X.Sub) (V:I→ X.Sub)
  (pay:a.Cheap (f.pass D U))
  (test: ∀ i,s.send D f≤ a.cut (V i)⊔ (b i).cut ⊤)
  (lb:Legal b:=by solve_by_elim [legal_auto]) (lv:Legal V:=by solve_by_elim [legal_auto]):
  (pinLE B.r (s.d D- s.d (f.stop D U)) (a.d (f.pass D U)- a.d U-
    Scale.sum (fun i=> a.pen (b i) (V i) (f.pass D U)- a.pen (b i) (V i) U))):=by
 let Q:=a.cut (f.pass D U)
 let P:=s.send D f⊔ a.cut U
 have l:Legal (fun i=>a.pen (b i) (V i) (f.pass D U)-a.pen (b i) (V i) U):=
  legal_fun fun _ _ u=>(Scale.legal_sub.map ((pLegal39 a _ lb lv).map u)).app ((pLegal39 a _ lb lv).map u)
 have comp:∀i,pinLE B.r (a.pen (b i) (V i) (f.pass D U)-a.pen (b i) (V i) U)
    (Q.m (P⊔ (b i).cut ⊤)):=by
  intro i
  let T:=a.cut (V i)⊔ (b i).cut ⊤
  have e:P⊔ (b i).cut ⊤ ≤ a.cut U⊔ T:=
    supLE (supLE ((test i).trans sub₂) sub₁) (sub₂.trans sub₂)
  have j:=AlmostLE.trans (Ticket.triangle Q (P⊔ (b i).cut ⊤) T)
    (AlmostLE.add (AlmostLE.refl _) (charge e le_rfl))
  change pinLE B.r (Q.m T-(a.cut U).m T) _
  exact move39m j (by abel)
 have u:=AlmostLE.trans (sum39 small l (mLegal39 Q P lb) comp) (batch pay P)
 exact move39m (AlmostLE.trans u (AlmostEq.le (h.defect D U))) (by abel)
set_option maxHeartbeats 580000 in
theorem Batch.discounts
  (small:(Grow B.r (G.res (hcard I)) 1))
  {a:B.Label X} {b:I→ B.Label X} (batch:a.Batch b)
  (sa:a.Solid)
  (p:I→ G.R) (drop: ∀ i,a.Drop (b i) (p i))
  {V U:X.Sub} (v:a.Cheap V) (u:a.Cheap U)
  (lb:Legal b:=by solve_by_elim [legal_auto]) (lp:Legal p:=by solve_by_elim [legal_auto]):
  (pinLE B.r (Scale.sum (fun i=> p i* B.leak U V- a.pen (b i) V U)) (a.d (U⊓ V)+ a.d (U⊔ V)- (a.d U+ a.d V))):=by
 have m:=pLegal39 a U lb (V:=fun _=>V) (legalK V)
 have l:Legal (fun i=>p i* B.leak U V- a.pen (b i) V U):=by
  exact legal_fun fun I _ h=>(Scale.legal_sub.map ((Scale.legal_mul.map (lp.map h)).app
    (legal_auto (B.leak U V) I))).app (m.map h)
 have y:=sum39 small l (mLegal39 (a.cut (U⊔ V)) (a.cut U⊔ a.cut V) lb)
  (fun i=>AlmostEq.le ((drop i).defect v u))
 exact AlmostLE.trans y (AlmostLE.trans (batch (sa.sup u v) _) (AlmostEq.le (a.join_defect U V)))
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square HX
open NSA.Pin21 hiding ad im ask
open NSA.Pin25
variable {z:Archive} {s:Slot} {r:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem Signal.nonnegative {u:Swarm z} (h:Signal r u):0≤ r:=by
 have k:Nonempty z.k.Gal:=by
  refine (ask (ad sx z.k) _).use ?_
  rintro ⟨_,K⟩
  exact ⟨1⟩
 exact (h k.some (Classical.ofNonempty)).nonneg
set_option synthInstance.maxSize 2048 in
theorem bill_ne (E:EC.Env):bill E≠ 0:=by
 have p:=denom_pos E
 revert p
 refine (ask (ad (ad sx (job E)) (denom E)) _).use ?_
 rintro ⟨⟨_,j⟩,d⟩ p
 exact Nat.cast_ne_zero.mpr p.ne'
set_option synthInstance.maxSize 2048 in
theorem bill_ok (z:Archive):z.main.OK (z.main.scalar (bill z.E)):=
 z.main.ok_scalar (bill_whole _)
set_option synthInstance.maxSize 2048 in
theorem bill_light (z:Archive):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.u.v) (z.main.ht (z.main.scalar (bill z.E))) (0):=by
 apply AlmostLE.trans (.of_le (z.main.ht_scalar _))
 rw [z.main_n,pencilWidthN_cast]
 have a:=bill_home z.E
 have e:=fee_size z.E
 have l:z.main.u.Tiny (fee z.E/Q 1000000000):=by
  let s:=QS 200000000
  have m:Grow (Q 200000000) (max 2 |s.v|) 1:=by
   rw [abs_of_nonneg ((by norm_num:(0:Hy ℝ)≤2).trans s.two_le),max_eq_right s.two_le]
   exact (QS_cmp 200000000).1
  intro r
  apply Q_gap (by decide:200000000<1000000000)
  have b:=(r.mono_scale m).mul (Grow.refl (Q 1000000000))
  rw [one_mul,div_mul_cancel₀ _ (Q_pos _).ne'] at b
  refine b.trans (e.2.grow.weaken.trans ⟨1,?_⟩)
  rw [abs_of_pos (Q_pos _),pow_one,abs_one,mul_one]
  exact (Q_strictMono.monotone (by decide:211≤200000000)).trans
   ((le_abs_self _).trans (le_max_right _ _))
 apply B35.bound l
 rw [sub_zero]
 exact div_le_div_of_nonneg_right a.2 (Q_pos _).le
set_option synthInstance.maxSize 2048 in
theorem bill_cheap (z:Archive):z.main.Cheap (z.main.scalar (bill z.E)):=by
 have m:z.main.u.Mod (z.main.ht (z.main.scalar (bill z.E))):=
  B35.bounded z.main.u.mod_zero z.main.u.mod_zero (B35.le (z.main.ht_nonneg _)) (bill_light z)
 exact (B35.down m (z.main.price_nonneg _) (z.main.price_le (bill_ok z))).mono z.main.gaps_d.1.le
private lemma rmod39 (z:Archive) {r:Hy ℝ} (h:0≤r) (l:r≤Q 100000000):z.main.u.Mod r:=
 (VF.N36.mq (by decide:100000000≤200000000)).of_between h l
open Station
set_option synthInstance.maxSize 2048 in
theorem Signal.freight [PlaceAPI] (T:Torch z) (hs:s.Mod z.main.u)
  {u:Swarm z} (h:Signal r u) (hr:r≤ Q 100000000):
  z.main.Freight s (T.cold s u).hom (z.main.frostFee s+ r*s.nu):=by
 have saf:=h.safe hr
 have nn:=h.nonnegative
 apply Freight.denom hs (bill_ok z) (bill_ne _) (bill_light z)
 have ls:z.main.Live s:=z.main.live hs
 rw [T.cold_hom ls saf, ← z.main.br_smul ls (bill_cheap z) (saf.cheap T)]
 exact Freight.br hs (h.cleared_ok T) nn (rmod39 z nn hr) (B35.weaken z.main.ug35 (h.cleared_ht T))
set_option synthInstance.maxSize 2048 in
theorem Signal.freight_uniform (T:Torch z) (hs:s.Mod z.main.u)
  {v:Vibe z} (h:Signal r (uniform v)) (hr:r≤ Q 100000000):
  z.main.Freight s (T.cold s (uniform v)).hom (r*s.nu):=by
 have saf:=h.safe hr
 have nn:=h.nonnegative
 apply Freight.denom hs (bill_ok z) (bill_ne _) (bill_light z)
 have ls:z.main.Live s:=z.main.live hs
 rw [T.cold_hom ls saf, ← z.main.br_smul ls (bill_cheap z) (saf.cheap T)]
 have e:bill z.E• T.branch (uniform v)=
    z.main.vert (bill z.E• T.vertical v):=by
  rw [T.branch_uniform]
  have hv (Z:Params) (A) (b:Z.k.K):b• Z.vert A= Z.vert (b• A):=by
    rw [← Z.vert_scalar_mul,← Z.vert_mul,Z.scalar_mul_matrix]
  exact hv z.main.toParams (T.vertical v) (bill z.E)
 have ok:=h.cleared_ok T
 have ht:=h.cleared_ht T
 rw [e,z.main.okB_vert] at ok
 rw [e,z.main.htB_vert] at ht
 rw [e]
 exact Freight.ver hs ok nn (rmod39 z nn hr) (B35.weaken z.main.ug35 ht)
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
namespace OAI.NumberTheory.RankCircuits.Square.Station.Freight
open NSA
variable {z:Station} {s:Slot} {a b:(z.X s).Aut} {c d:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem inverse (h:z.Freight s a.hom c):z.Freight s a⁻¹.hom c:=
 h.inv a.bijective
set_option synthInstance.maxSize 2048 in
theorem mul (k:z.Freight s b.hom d) (h:z.Freight s a.hom c):
  z.Freight s (b*a).hom (c+d):=
 k.comp h
end OAI.NumberTheory.RankCircuits.Square.Station.Freight
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {X Y Z:C.Obj}
namespace Desk
open scoped Bounds
variable {D:Desk W}
namespace Label
open Tally
set_option synthInstance.maxSize 2048 in
def Enough (D:Desk W) (s:Scale):Prop:=
 s.Mod D.r∧ s.Mod D.mult
set_option synthInstance.maxSize 2048 in
def Belt (A B:D.Label X) (p:G.R) (s:Scale) (v:HPrime):Prop:=
 0≤ p∧ (Grow D.r p 1)∧ B.frame= A.frame∧
 ∃ i,A.a.Shrink B.a i s∧
  (∀ w∈ t.pays,w≠ v→ (i w).Surjective)∧
  ∀ U,(pinEq D.r (D.mult* A.a.fee i U) (p* D.len U))
variable {A B B' :D.Label X}
variable {c p q:G.R} {s:Scale} {v w:HPrime}
variable {i: ∀ v,(OAI.NumberTheory.RankCircuits.HX.Hom (B.hot v) (A.hot v))} {j: ∀ v,(OAI.NumberTheory.RankCircuits.HX.Hom (B'.hot v) (A.hot v))}
private theorem st39 {g:Scale} {r m x y:G.R}
  (hr:g.Mod r.val) (hm:g.Mod m.val) (p:0< m)
  (h:AlmostLE g.v x.val y.val):pinLE r (m*x) (m*y):=by
 have u:0≤ m.val:=(D37.positive38 p).le
 intro e
 have z:Grow r.val 1 (max (m.val*x.val-m.val*y.val) 0):=
  (RTrop.grow r 1 (max (m*x-m*y) 0)).mp e
 exact h.mul_left_nonneg u hm (z.change hr)
private theorem pm39 {x y r:G.R} (a:Grow r x 1) (b:Grow r y 1):Grow r (x*y) 1:=by
 simpa only [mul_one] using a.mul b
set_option maxHeartbeats 550000 in
private theorem modUp39 {D:Desk W} {x:G.R} (h:Grow D.r x 1):t.r.Mod x.val:=
 Grow.change (g:=t.r.v) (x:=D.r.val) (y:=x.val) (z:=1) h D.r_limit
private theorem between39 {r x y z:G.R} (a:Grow r x 1) (b:Grow r z 1)
  (i:pinLE r x y) (j:pinLE r y z):Grow r y 1:=by
 have d {u v:G.R} (h:pinLE r u v):u-v≤ 1:=by
  have q:=Much.abs_lt (show Much r (max (u-v) 0) 1 from h)
  rw [abs_one,abs_of_nonneg (le_max_right _ _)] at q
  exact (le_max_left _ _).trans q.le
 refine Grow.trans (Grow.of_abs_le ?_) (((Grow.trans (Grow.of_abs_le (abs_abs _).le) a).add
  (Grow.trans (Grow.of_abs_le (abs_abs _).le) b)).add (Grow.refl _))
 apply le_trans _ (le_abs_self _);rw [abs_le]
 constructor<;> linarith only [d i,d j,abs_nonneg x,abs_nonneg z,neg_le_abs x,le_abs_self z]
private lemma pObj39 {I:NSA.Obj.{0}} {A B:I→H.Obj} (a:Legal A) (b:Legal B):
  Legal (fun i=>HX.Obj.prod (A i) (B i)):=
 legal_fun fun _ _ u=>(Obj.legal_prod.map (a.map u)).app (b.map u)
private lemma pHom39 {I:NSA.Obj.{0}} {A B C D:I→H.Obj} {f:∀ i,HX.Hom (A i) (B i)}
  {g:∀ i,HX.Hom (C i) (D i)} (a:Legal A) (b:Legal B) (c:Legal C) (d:Legal D)
  (p:Legal f) (q:Legal g):Legal (fun i=>(f i).prod (g i)):=
 legal_fun fun _ _ u=>(((((Hom.legal_prod.map (a.map u)).app (b.map u)).app
  (c.map u)).app (d.map u)).app (p.map u)).app (q.map u)
private lemma eq39m {g a b x y:G.R} (h:pinEq g a b) (e:x-y=a-b):pinEq g x y:=by
 unfold pinEq
 rw [e]
 exact h
private lemma sc39 {x y:G.R} (h:Enough D s) (p:pinEq s.v x.val y.val):
  pinEq D.r (D.mult*x) (D.mult*y):=by
 exact AlmostLE.antisymm (st39 h.1 h.2 D.mult_pos (AlmostEq.le p))
  (st39 h.1 h.2 D.mult_pos (AlmostEq.le (AlmostEq.symm p)))
set_option synthInstance.maxSize 2048 in
theorem Belt.flow (h:A.Belt B p s v) (hs:Enough D s):B.Flow A (Hom.id X):=by
 obtain ⟨_,_,e,i,l,_⟩:=h
 rw [Flow,dress_eq _ _ _ (Hom.id X) (by simp [e])]
 have k:=st39 (x:=B.a.pole A.a (Hom.id X)) (y:=0) (r:=D.r) hs.1 hs.2 D.mult_pos
  (by rw [Scale.R.val_zero];exact AlmostEq.le l.pole_zero)
 rwa [mul_zero] at k
set_option synthInstance.maxSize 2048 in
theorem shrink_ok (l:A.a.Shrink B.a i s) (e:B.frame= A.frame) (U):
  B.Ok U↔ A.Ok U:=by
 rw [ok_iff,ok_iff,e]
 exact l.mod_degree _
set_option synthInstance.maxSize 2048 in
theorem shrink_raw (l:A.a.Shrink B.a i s) (hs:Enough D s)
  (e:B.frame= A.frame) {U} (u:A.Ok U):
  (pinEq D.r (B.raw U) (A.raw U- D.mult* A.a.fee i (A.frame.image U))):=by
 rw [raw,e,raw,← mul_sub]
 have x:=l.degree ((A.ok_iff U).mp u)
 exact sc39 hs x
set_option synthInstance.maxSize 2048 in
theorem Belt.align (h:A.Belt B p s v) (hs:Enough D s):A.Align B (.refl X) (-p):=by
 obtain ⟨_,m,e,i,l,_,f⟩:=h
 refine ⟨Grow.trans (Grow.of_abs_le (abs_neg p).le) m,fun U=> ?_,fun {U} u=> ?_⟩
 · rw [Iso.image_refl,shrink_ok l e]
 · rw [Iso.image_refl]
   have k:=f (A.frame.image U)
   rw [len_iso] at k
   rw [neg_mul]
   refine AlmostEq.trans (shrink_raw l hs e u) ?_
   exact eq39m (AlmostEq.symm k) (by abel)
set_option synthInstance.maxSize 2048 in
def anti (X:C.Obj):=(Hom.id X).pair (-Hom.id X)
set_option synthInstance.maxSize 2048 in
omit [C.Compact] in
theorem anti_leak (U V V' :X.Sub):
  ((anti X).image U).leak (V.prod V')= U.leak (V⊓ V'):=by
 rw [Hom.leak_image,show (anti X).preimage (V.prod V')= V⊓ V' by apply Sub.ext;intro x;simp [anti]]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 630000 in
theorem anti_fee (li:Legal i) (lj:Legal j)
  (apart: ∀ w∈ t.pays,(i w).Surjective∨ (j w).Surjective)
  (T:((OAI.NumberTheory.RankCircuits.HX.Obj.prod X X)).Sub):
  A.a.fee i ((anti X).preimage T)+ A.a.fee j ((anti X).preimage T)≤
  ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod A.a A.a)).fee (fun w=> (i w).prod (j w)) T:=by
 unfold Bundle.fee
 have a:=A.a.legal_wear_p B.a.legal_hot li ((anti X).preimage T)
 have b:=A.a.legal_wear_p B'.a.legal_hot lj ((anti X).preimage T)
 rw [←Scale.sumOn_add t.pays a b]
 refine Scale.sumOn_mono t.pays (legal_fun fun _ _ h=>(Scale.legal_add.map (a.map h)).app (b.map h))
  ((Curve.Bundle.prod A.a A.a).legal_wear_p (pObj39 B.a.legal_hot B'.a.legal_hot)
   (pHom39 B.a.legal_hot A.a.legal_hot B'.a.legal_hot A.a.legal_hot li lj) T) ?_
 intro w hw
 let U:=(anti X).preimage T
 have hw' :=t.only hw
 have inc:(anti _).image (A.a.red w U)≤ ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod A.a A.a)).red w T:=
  ((A.a.arrow_id.pair A.a.arrow_id.neg).red hw' U).trans
   (((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod A.a A.a)).red_mono hw' (Hom.image_le.mpr le_rfl))
 unfold Bundle.wear
 rw [Bundle.range_prod_eq]
 refine le_trans ?_ (Sub.leak_mono_left inc _)
 rw [anti_leak]
 rcases apart w hw with h|h<;> simp [h.range,U]
set_option synthInstance.maxSize 2048 in
theorem anti_pre (A:D.Label X) (T):
  (anti X).preimage ((A.product A).frame.image T)=
  A.frame.image ((anti X).preimage T):=by
 apply A.frame.symm.image_inj.mp
 rw [Iso.symm_image_image,A.frame.image_symm]
 apply Sub.ext;intro x
 simp only [Hom.mem_preimage]
 rw [show anti X (A.frame x)= (A.product A).frame (anti X x) by simp [anti]]
 rw [Iso.apply_mem_image]
set_option synthInstance.maxSize 2048 in
theorem product_frame {A B B' :D.Label X} (h:B.frame= A.frame) (h' :B'.frame= A.frame):
  (B.product B').frame= (A.product A).frame:=by
 apply Iso.ext
 intro x
 change B.frame.hom.prod B'.frame.hom x=A.frame.hom.prod A.frame.hom x
 rw [h,h']
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 630000 in
theorem anti_raw
   (l:A.Belt B p s v) (r:A.Belt B' q s w) (hs:Enough D s) (ne:v≠ w)
   (a:A.Balanced c) (T:((OAI.NumberTheory.RankCircuits.HX.Obj.prod X X)).Sub):
   (pinLE D.r ((B.product B').raw T) (c* D.len T- (p+q)* D.len ((anti X).preimage T))):=by
 classical
 obtain ⟨_,pm,eb,i,L,u,f⟩:=l
 obtain ⟨_,qm,eb',j,R,u',g⟩:=r
 have k:=a.product a
 by_cases h:(A.product A).Ok T
 · have low:=mul_le_mul_of_nonneg_left (anti_fee L.legal_i R.legal_i
    (fun x hx=> if hv:x= v then Or.inr (u' x hx (by rw [hv]; exact ne))
     else Or.inl (u x hx hv)) ((A.product A).frame.image T)) D.mult_pos.le
   rw [anti_pre,mul_add] at low
   have fees:=AlmostEq.add (f (A.frame.image ((anti X).preimage T))) (g (A.frame.image ((anti X).preimage T)))
   rw [len_iso, ← add_mul] at fees
   have z:=shrink_raw (A:=A.product A) (B:=B.product B') (L.prod R) hs
    (product_frame eb eb') h
   rw [sub_eq_add_neg]
   rw [sub_eq_add_neg] at z
   refine AlmostLE.trans (AlmostEq.le z) (AlmostLE.add (k.upper T) ?_)
   have le:=AlmostLE.trans (AlmostEq.le (AlmostEq.symm fees)) (AlmostLE.of_le low)
   change (pinLE D.r (- (D.mult* ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod A.a A.a)).fee (fun w=> (i w).prod (j w)) ((A.product A).frame.image T))) _)
   exact move39m le (by abel)
 · have h' : ¬(B.product B').Ok T:=
    fun k=> h ((shrink_ok (A:=A.product A) (B:=B.product B') (L.prod R)
     (product_frame eb eb') T).mp k)
   refine AlmostLE.of_le ((B.product B').not_ok h' _ (modUp39 (D:=D) ?_))
   rw [sub_eq_add_neg]
   exact (pm39 a.price (k.len_mod T)).add (Grow.trans (Grow.of_abs_le (abs_neg _).le)
    (pm39 (pm.add qm) (a.len_mod ((anti X).preimage T))))
set_option synthInstance.maxSize 2048 in
def seam (X:C.Obj):=((Hom.id X).copair (Hom.id X)).ker
set_option synthInstance.maxSize 2048 in
theorem seam_eq:seam X= (anti X).image ⊤ :=by
 apply Sub.ext;intro x
 rw [Hom.mem_image]
 simp only [seam,Hom.mem_ker]
 constructor
 · intro h
   simp at h
   refine ⟨x.fst,by simp,?_⟩
   simp [anti,El.ext_iff,neg_eq_iff_add_eq_zero,h]
 · rintro ⟨y,_,rfl⟩
   simp [anti]
set_option synthInstance.maxSize 2048 in
theorem anti_inj:(anti X).Injective:=by
 intro s x y h; exact (by simpa [anti] using congrArg El.fst h)
set_option synthInstance.maxSize 2048 in
theorem seam_len:D.len (seam X)= D.len (⊤ :X.Sub):=by
 rw [seam_eq,len,len,anti_inj.dim_image]
set_option synthInstance.maxSize 2048 in
theorem seam_pre (D:Desk W) (T:((OAI.NumberTheory.RankCircuits.HX.Obj.prod X X)).Sub):
  D.len (⊤ :X.Sub)- D.len ((anti X).preimage T)≤ D.delta (seam X) T:=by
 have h:=(seam X).leak_le_delta T
 rw [seam_eq,Hom.leak_image,Sub.leak,top_inf_eq] at h
 rw [seam_eq,len,len,delta,← sub_div]
 exact div_le_div_of_nonneg_right h D.unit_pos.le
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 630000 in
theorem anti_bound
  (l:A.Belt B p s v) (r:A.Belt B' q s w) (hs:Enough D s) (ne:v≠ w)
  (a:A.Balanced c):
  (pinLE D.r ((B.product B').deg (seam X)) ((c-(p+q))* D.len (⊤ :X.Sub))):=by
 obtain ⟨T,h⟩:=(B.product B').recovery (seam X)
 have sl: |c| + p+ q≤ D.slope:=by
  have z:Grow D.r (|c|+p+q) 1:=((Grow.trans (Grow.of_abs_le (abs_abs c).le) a.price).add l.2.1).add r.2.1
  exact le_of_not_gt fun e=>D.slope_high ((Grow.of_abs_le (by
   rw [abs_of_nonneg D.slope_nn];exact e.le.trans (le_abs_self _))).trans z)
 have lip:c* D.len T- (p+q)* D.len ((anti X).preimage T)-
   D.slope* D.delta (seam X) T≤ (c-(p+q))* D.len (⊤ :X.Sub):=by
  have d:=D.len_delta (seam X) T
  rw [seam_len] at d
  have h:=mul_le_mul_of_nonneg_left (seam_pre D T) (add_nonneg l.1 r.1)
  have j:=mul_le_mul_of_nonneg_right sl (D.delta_nn (seam X) T)
  have b:=mul_le_mul_of_nonneg_left d (abs_nonneg c)
  rw [← abs_mul] at b
  linarith only [j,h,(abs_le.mp b).1]
 unfold Reaches at h
 refine AlmostLE.trans (AlmostLE.of_le (le_add_of_nonneg_right (B.product B').bump_nn)) ?_
 rw [h]
 exact almost_shift (anti_raw l r hs ne a T) (AlmostLE.of_le lip) (by abel)
set_option synthInstance.maxSize 2048 in
abbrev tag (A:D.Label X):D.book.Label X:=A
set_option synthInstance.maxSize 2048 in
theorem legal_tag:Legal (fun {X}=> @tag G _ C _ H _ t W _ X D):=by
 change Legal (fun {X} (A:D.Label X)=> A)
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 630000 in
theorem belt_crt
  (l:A.Belt B p s v) (r:A.Belt B' q s w) (hs:Enough D s) (ne:v≠ w)
  (a:A.Balanced c):
  A.tag.CRT B.tag B'.tag:=by
 refine Book.Label.crt_from_diag (l.flow hs) (r.flow hs) ?_
 change (pinLE D.r ((B.product B').deg (seam X)) (B.deg ⊤ + B'.deg ⊤ - A.deg ⊤))
 have e:=AlmostEq.sub (AlmostEq.add (a.align (l.align hs)).vol (a.align (r.align hs)).vol) a.vol
 exact AlmostLE.trans (anti_bound l r hs ne a) (AlmostEq.le (eq39m (AlmostEq.symm e) (by ring)))
set_option synthInstance.maxSize 2048 in
theorem Balanced.solid (a:A.Balanced c):A.tag.Solid where
 len:=a.len
 upper U:=by
  change (Grow D.r (max (A.deg U) 0) 1)
  rcases le_total (A.deg U) 0 with h|h
  · rw [max_eq_right h]; exact Grow.zero _
  rw [max_eq_left h]
  exact between39 (Grow.zero _) (pm39 a.price (a.len_mod U)) (AlmostLE.of_le h) (a.bound U)
 top:=by
  change (Grow D.r (A.deg ⊤) 1)
  exact between39 (pm39 a.price a.len) (pm39 a.price a.len) (AlmostEq.le (AlmostEq.symm a.vol)) (AlmostEq.le a.vol)
set_option synthInstance.maxSize 2048 in
theorem drop (a:A.Balanced c) (tint:B.Tint A q)
  (flow:B.Flow A (Hom.id X))
  (nn:0≤ p) (m:(Grow D.r p 1))
  (cost:(pinEq D.r q p)):
  A.tag.Drop B.tag p where
 arrow:=flow
 solid:=a.solid
 nn:=nn
 mod_p:=m
 twist {U} hu:=by
  have e:=tint.eq ((tint.cheap U).mpr hu)
  change (pinEq D.r (A.deg U- B.deg U) (p* D.len U))
  exact AlmostEq.trans (eq39m e (by abel):pinEq D.r (A.deg U- B.deg U) (q* D.len U))
   (AlmostEq.mul_right cost (a.len_mod U))
end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE, Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
open Tally Book Book.Label IPred
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X:C.Obj}
set_option synthInstance.maxSize 2048 in
def Book.kol (B:Book C) (U V:X.Sub):G.R:=1- B.len (U⊔ V)
set_option synthInstance.maxSize 2048 in
theorem Book.legal_kol:Legal (fun (U V:X.Sub)=> B.kol U V):=by
 refine legal_fun fun _ _ a=>plot_fun fun J r _ b=>?_
 have x:=legal_auto X J
 exact (Scale.legal_sub.map (legal_auto (1:G.R) J)).app
  ((B.legal_len.map x).app (((Sub.legal_sup.map x).app (a.reindex r)).app b))
set_option synthInstance.maxSize 2048 in
structure Mill (B:Book C) (X:C.Obj) where
 I:NSA.Obj.{0}
 [smallI:G.Small I]
 [neI:Nonempty I]
 J:NSA.Obj.{0}
 [smallJ:G.Small J]
 [neJ:Nonempty J]
 [testSample:Testable ((Arr I J))]
 V:C.Obj
 s:B.Label V
 a:B.Label X
 T:G.R
 b:G.R
 label:I→ B.Label X
 f:J→ ((OAI.NumberTheory.RankCircuits.HX.Hom V X))
 g:I→ J→ ((OAI.NumberTheory.RankCircuits.HX.Hom V X))
 A:I→ X.Sub
 refCut:I→ X.Sub
 opp:I→ X.Sub
 r:I→ G.R
 pair:I→ I→ G.R
 edge:I→ J→ B.Label X
 turn:J→ J→ J
 legal_label:Legal label
 legal_f:Legal f
 legal_g:Legal g
 legal_A:Legal A
 legal_refCut:Legal refCut
 legal_opp:Legal opp
 legal_r:Legal r
 legal_pair:Legal pair
 legal_edge:Legal edge
 legal_turn:Legal turn
namespace Mill
instance (m:Mill B X):G.Small m.I:=m.smallI
instance (m:Mill B X):G.Small m.J:=m.smallJ
instance (m:Mill B X):Nonempty m.I:=m.neI
instance (m:Mill B X):Nonempty m.J:=m.neJ
instance (m:Mill B X):Testable ((Arr m.I m.J)):=m.testSample
variable (z:Mill B X)
set_option synthInstance.maxSize 2048 in
instance:HFinite z.I:=G.small_hFinite _
set_option synthInstance.maxSize 2048 in
instance:HFinite z.J:=G.small_hFinite _
set_option synthInstance.maxSize 2048 in
abbrev Ω:=(Arr z.I z.J)
set_option synthInstance.maxSize 2048 in
def n:G.R:=G.res (hcard z.I)
set_option synthInstance.maxSize 2048 in
def w:G.R:=G.res (hcard z.J)/ 2
set_option synthInstance.maxSize 2048 in
def p:G.R:=z.w/ z.T
set_option synthInstance.maxSize 2048 in
def M:G.R:=z.n/ z.T
set_option synthInstance.maxSize 2048 in
def focus (U:X.Sub):z.V.Sub:=(OAI.NumberTheory.RankCircuits.HX.Obj.Sub.meet (fun j=> (z.f j).preimage U))
set_option synthInstance.maxSize 2048 in
theorem legal_focus:Legal z.focus:=by
 refine legal_fun fun W _ h=>?_
 refine (((Sub.legal_meet.map (legal_auto z.J W)).app (plot_proof _)).app
  (legal_auto z.V W)).app (plot_fun fun J r _ j=>?_)
 exact (((Hom.legal_preimage.map (legal_auto z.V J)).app (legal_auto X J)).app (z.legal_f.map j)).app (h.reindex r)
open scoped Classical in
set_option synthInstance.maxSize 2048 in
def pastCharge (i k:z.I):G.R:=
 if k∈ past i then z.pair i k else 0
set_option synthInstance.maxSize 2048 in
theorem legal_pastCharge:Legal z.pastCharge:=by
 classical
 refine legal_fun fun _ _ a=>plot_fun fun J r _ b=>?_
 have u:=a.reindex r
 refine plot_ite ?_ ((z.legal_pair.map u).app b) (legal_auto 0 J)
 exact legal_truth.map ((((legal_ieval.map (legal_auto z.I J)).app (legal_auto (fixed Prop) J)).app (past39.map u)).app b)
set_option synthInstance.maxSize 2048 in
def Fence (i:z.I) (α:z.Ω):Prop:=
 ∃ (e:z.I→ B.Label X) (V:z.I→ X.Sub),
  Legal e∧ Legal V∧ (z.label i).Batch e∧
  ∀ k,(z.label i).Drop (e k) (z.pastCharge i k/ z.T)∧
   (z.label i).Cheap (V k)∧
   (k∈ past i→
    (pinEq z.b (B.kol (V k) (z.A i)) (B.kol (z.refCut k) (z.refCut i))))∧
   ∀ D:z.V.Sub,
    (k∈ past i→ (z.g k (α k)).image D≤ z.A k)→
    z.s.send D (z.g i (α i))≤ (z.label i).cut (V k)⊔ (e k).cut ⊤
set_option synthInstance.maxSize 2048 in
class Good:Prop where
 b_mod:(Grow B.r z.b 1)
 T_size:0< z.T∧ (pinMuch z.b 1 z.T)∧ (Grow B.r z.T 1)
 p_large:(pinMuch z.b 1 z.p)
 p_mod:(Grow B.r z.p 1)
 M_mod:(Grow z.b z.M 1)
 len:B.len (⊤ :X.Sub)= 1
 width:B.len (⊤ :z.V.Sub)= z.w
 d_upper (U):(pinLE B.r (z.a.d U) 0)
 d_top:(pinEq B.r (z.a.d ⊤) 0)
 s_top:(pinEq B.r (z.s.d ⊤) 0)
 core (j):z.s.Arrow z.a (z.f j)
 separate:z.focus ⊥ = ⊥
 record (i j):z.s.Arrow (z.label i) (z.g i j)
 expand (i):(z.label i).Drop z.a (z.p* z.r i)
 r_cost (i):0≤ z.r i∧ (Grow z.b (z.r i) 1)
 pair_cost (i k):0≤ z.pair i k∧ (Grow z.b (z.pair i k) 1)
 pair_symm (i k):z.pair i k= z.pair k i
 pair_self (i):z.pair i i= 0
 A_cost (i):(pinMuch z.b (z.a.d (z.A i)) z.p)
 ref_cost (i):(pinMuch z.b (z.a.d (z.refCut i)) z.p)
 opp_cheap (i):z.a.Cheap (z.opp i)
 opp_len (i):B.len (z.opp i)= B.len (z.A i)
 opp_close (i):(pinMuch z.b (B.leak (z.opp i) (z.refCut i)) 1)∧
  (pinMuch z.b (B.leak (z.refCut i) (z.opp i)) 1)
 fence (i α):z.Fence i α
 turn_perm (j):Function.Bijective (z.turn j)
 drop (i j):z.a.Drop (z.edge i j) (z.r i/ z.T)
 batch_sheets (i):z.a.Batch (z.edge i)
 batch_records (k:z.I→ z.J):Legal k→ z.a.Batch (fun i=> z.edge i (k i))
 test (i j k D):(z.g i k).image D≤ z.A i→
  z.s.send D (z.f j)≤ z.a.cut (z.opp i)⊔ (z.edge i (z.turn j k)).cut ⊤
 probe (i U D):z.a.Cheap U→ D≤ z.focus U→
  (pinLE z.b (B.leak U (z.refCut i)- B.len U+ B.len D/ z.w) (avg (fun j=> B.leak D ((z.g i j).preimage (z.A i)))))
namespace Bounds
end Bounds
open scoped Bounds
set_option synthInstance.maxSize 2048 in
theorem n_pos:0< z.n:=G.small_card_pos _
set_option synthInstance.maxSize 2048 in
theorem w_pos:0< z.w:=half_pos (G.small_card_pos _)
variable [z.Good]
set_option synthInstance.maxSize 2048 in
theorem T_pos:0< z.T:=Good.T_size.1
set_option synthInstance.maxSize 2048 in
theorem p_pos:0< z.p:=div_pos z.w_pos z.T_pos
set_option synthInstance.maxSize 2048 in
theorem M_pos:0< z.M:=div_pos z.n_pos z.T_pos
set_option synthInstance.maxSize 2048 in
theorem p_mul_T:z.p* z.T= z.w:=div_mul_cancel₀ _ z.T_pos.ne'
set_option synthInstance.maxSize 2048 in
theorem M_mul_T:z.M* z.T= z.n:=div_mul_cancel₀ _ z.T_pos.ne'
namespace Bounds
end Bounds
set_option synthInstance.maxSize 2048 in
theorem n_mod:(Grow B.r z.n 1):=by
 rw [←z.M_mul_T]
 simpa only [mul_one] using (Grow.change (Good.M_mod (z:=z)) (Good.b_mod (z:=z))).mul (Good.T_size (z:=z)).2.2
set_option synthInstance.maxSize 2048 in
theorem w_mod:(Grow B.r z.w 1):=by
 rw [←z.p_mul_T]
 simpa only [mul_one] using (Good.p_mod (z:=z)).mul (Good.T_size (z:=z)).2.2
set_option synthInstance.maxSize 2048 in
theorem I_mod:(Grow B.r (G.res (hcard z.I)) 1):=z.n_mod
set_option synthInstance.maxSize 2048 in
theorem J_mod:(Grow B.r (G.res (hcard z.J)) 1):=by
 simpa only [w,add_halves] using z.w_mod.add z.w_mod
set_option synthInstance.maxSize 2048 in
theorem n_w:z.n/ z.w= z.M/ z.p:=by rw [M,p,div_div_div_cancel_right₀ z.T_pos.ne']
namespace Bounds
end Bounds
set_option synthInstance.maxSize 2048 in
theorem base:z.a.Solid where
 len:=by rw [Good.len z];exact Grow.refl _
 upper U:=by simpa only [sub_zero] using Much.grow (show Much B.r (max (z.a.d U- 0) 0) 1 from Good.d_upper U)
 top:=AlmostEq.bounded (Good.d_top (z:=z)) (Grow.zero _)
set_option synthInstance.maxSize 2048 in
theorem cheap_A (i):z.a.Cheap (z.A i):=Grow.trans (Grow.change (Much.grow (Good.A_cost i)) (Good.b_mod (z:=z))) (Good.p_mod (z:=z))
set_option synthInstance.maxSize 2048 in
theorem cheap_ref (i):z.a.Cheap (z.refCut i):=Grow.trans (Grow.change (Much.grow (Good.ref_cost i)) (Good.b_mod (z:=z))) (Good.p_mod (z:=z))
set_option synthInstance.maxSize 2048 in
theorem label_A (i):(z.label i).Cheap (z.A i):=
 (Good.expand i).cheap_iff.mpr (z.cheap_A i)
include z
set_option synthInstance.maxSize 2048 in
theorem len_bounds (U:X.Sub):0≤ B.len U∧ B.len U≤ 1:=
 ⟨B.len_nn U,(B.len_mono le_top).trans_eq (Good.len z)⟩
set_option synthInstance.maxSize 2048 in
theorem leak_bounds (U V:X.Sub):0≤ B.leak U V∧ B.leak U V≤ 1:=by
 constructor<;> nlinarith [B.leak_nn U V,B.leak_inf U V,z.len_bounds U,B.len_nn (U⊓ V)]
set_option synthInstance.maxSize 2048 in
theorem kol_bounds (U V:X.Sub):0≤ B.kol U V∧ B.kol U V≤ 1:=by
 constructor<;> (simp only [kol] at*; nlinarith [z.len_bounds (U⊔ V)])
set_option synthInstance.maxSize 2048 in
theorem len_A (i):(pinEq z.b (B.len (z.A i)) (B.len (z.refCut i))):=by
 have h:=Good.opp_close i
 rw [leak_inf,leak_inf,inf_comm (z.refCut i)] at h
 rw [← Good.opp_len i]
 exact AlmostEq.trans (show AlmostEq z.b (B.len (z.opp i)) (B.len (z.opp i⊓ z.refCut i)) from h.1)
  (AlmostEq.symm h.2)
omit [z.Good]
set_option synthInstance.maxSize 2048 in
theorem mass (f:z.I→ G.R) (hf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum f/ z.T= z.M* avg f:=by
 rw [sum_avg f hf,M,n];ring
set_option synthInstance.maxSize 2048 in
theorem mass' (f:z.I→ G.R) (hf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum (fun i=> f i/ z.T)= z.M* avg f:=by
 rw [← z.mass f hf]
 simpa only [div_eq_mul_inv,mul_comm] using (Scale.sum_mul z.T⁻¹ hf)
end Mill
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open Arena Growth NSA St
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Focus
variable {C:Focus V} {X Y:V.Pt} {x y:C.Tang}
variable {U:V.Pt}
def beta (C:Focus V) (U:V.Pt) (x:C.Tang):=
 sts (x.out.pair U- C.center.pair U)
lemma Tang.Seen.beta (h:x.Seen X) (u:(Grow 2 U.norm 1)):
  HasSt (X.pair U- C.center.pair U) (C.beta U x):=by
 have a:Grow 2 (x.out.pair U-C.center.pair U) 1:=by
  apply (Grow.of_abs_le ((x.out.abs_pair_sub C.center U).trans (le_abs_self _))).trans
  simpa only [one_mul] using (x.rep.bdd (seen_zero C)).mul u
 apply (has_sts a).of_approx
 change Much 2 (X.pair U-C.center.pair U-(x.out.pair U-C.center.pair U)) 1
 rw [sub_sub_sub_cancel_right]
 exact (Grow.of_abs_le ((X.abs_pair_sub x.out U).trans (le_abs_self _))).trans_much (Much.mul_bounded h.to_out u)
lemma Tang.Seen.betaDiff (h:x.Seen X) (k:y.Seen Y) (u:(Grow 2 U.norm 1)):
  HasSt (X.pair U- Y.pair U) (C.beta U x- C.beta U y):=by
 simpa using (h.beta u).sub (k.beta u)
lemma tilt_beta (C:Focus V) (u:(Grow 2 U.norm 1)):Tilt (C.beta U) where
 zero:=by
  have h:=(Tang.seen_zero C).beta u
  rw [sub_self] at h
  exact h.unique HasSt.zero
 conc x y {t} ht:=by
  have f:=HasSt.ofReal g t
  apply ((((HasSt.one.sub f).mul (x.rep.beta u)).add (f.mul (y.rep.beta u))).le
   ((x.rep.seg y.rep t).beta u)).mpr
  apply AlmostLE.of_le
  linear_combination x.out.pair_seg y.out U (ht.cast g).1 (ht.cast g).2
 modular x y:=by
  apply (((x.rep.beta u).add (y.rep.beta u)).le
   (((x.rep.inf y.rep).beta u).add ((x.rep.sup y.rep).beta u))).mpr
  have h:=x.out.pair_sort U y.out U
  rw [inf_idem,sup_idem] at h
  apply AlmostLE.of_le
  linarith only [h]
lemma tr_bdd (C:Focus V) (u:(Grow 2 U.norm 1)):(Grow 2 U.tr 1):=by
 have h:=U.abs_tr_sub 0
 rw [Pt.d_zero,Pt.tr_zero] at h
 have e:=V.mass.sqrt_props
 rw [C.mass,max_eq_left zero_le_one] at e
 rw [C.mass,(sq_eq_one_iff.mp e.2).resolve_right (by linarith [e.1]),mul_one,sub_zero] at h
 exact Grow.trans (Grow.of_abs_le (h.trans (le_abs_self _))) u
lemma beta_shift (u:(Grow 2 U.norm 1)) (x:C.Tang) (c:ℝ):
  C.beta U (shift x c)= C.beta U x+ c* sts U.tr:=by
 have h:=(x.rep.shift c).beta u
 rw [Pt.shift_pair,add_sub_right_comm] at h
 exact h.unique ((x.rep.beta u).add ((HasSt.ofReal g c).mul (has_sts (C.tr_bdd u))))
lemma norm_bdd (C:Focus V) (u:U.UI 0):(Grow 2 U.norm 1):=u.bdd (by rw [C.mass];exact Grow.refl _)
def push (C:Focus V) (U:V.Pt) (u:U.UI 0) (x:C.Tang):C.Tang:=
 C.proj (x.out+ U) (by simpa using x.out_ui.add u)
lemma Tang.Seen.push (h:x.Seen X) (u:U.UI 0):
  (C.push U u x).Seen (X+U):=by
 change (pinMuch 2 ((X+U).d (x.out+U)) 1)
 exact (Grow.of_abs_le (by rw [abs_of_nonneg (Pt.d_nonneg ..)];exact (X.d_add_right x.out U).trans (le_abs_self _))).trans_much h.to_out
private lemma dAdd39 (X U:V.Pt):(X+U).d X^ 2= U.norm^ 2:=by
 let j:=X.joint U
 apply j.stat_eq (j.stat_d (j.rep_add j.rep_X j.rep_Y) j.rep_X) (j.stat_norm j.rep_Y)
 apply j.of_all
 intro x y
 ring
lemma push_ok (C:Focus V) (u:U.UI 0):
  Push (C.beta U) (C.push U u) ((sts U.norm)^2) where
 mono _ _ l:=by
  obtain ⟨_,_,h,k,m⟩:=Tang.reps_le l
  exact (h.push u).mono (k.push u) (Pt.add_le_add_pt m le_rfl)
 bound x y:=by
  apply (((x.rep.push u).D (y.rep.push u)).le (x.rep.D y.rep)).mpr
  exact AlmostLE.of_le (pow_le_pow_left₀ (Pt.d_nonneg ..) (Pt.d_add_right ..) _)
 fixed x:=by
  have h:=(x.rep.push u).D x.rep
  rw [dAdd39] at h
  exact h.unique ((has_sts (C.norm_bdd u)).pow 2)
 upper x y:=by
  have m:=C.norm_bdd u
  apply (((x.rep.push u).D y.rep).le (((x.rep.D y.rep).add ((has_sts m).pow 2)).add
   ((HasSt.ofNat 2).mul (x.rep.betaDiff y.rep m)))).mpr
  apply AlmostLE.of_le
  simpa using x.out.d_add_sq y.out U 0
lemma tr_push (u:U.UI 0) (x:C.Tang):
  tr (C.push U u x)= tr x+ sts U.tr:=by
 have h:=(x.rep.push u).tr
 rw [Pt.tr_add,add_sub_right_comm] at h
 exact h.unique (x.rep.tr.add (has_sts (C.tr_bdd (C.norm_bdd u))))
lemma beta_smul (u:(Grow 2 U.norm 1)) {t:g.R} (p:0≤ t) (m:(Grow 2 t 1)) (x:C.Tang):
  C.beta (t• U) x= sts t* C.beta U x:=by
 have n:Grow 2 (t• U).norm 1:=by
  rw [Pt.norm_smul,max_eq_left p]
  simpa only [mul_one] using m.mul u
 have h:=x.rep.beta n
 rw [Pt.pair_smul,Pt.pair_smul,max_eq_left p,←mul_sub] at h
 exact h.unique ((has_sts m).mul (x.rep.beta u))
lemma active_smul {P:Plane C.Tang} (u:(Grow 2 U.norm 1)) (a:P.Active (C.beta U)) {t:g.R}
  (p:0≤ t) (m:(Grow 2 t 1)):P.Active (C.beta (t• U)):=
 (a.times (sts t)).congr fun _=> beta_smul u p m _
lemma active_axes {P:Plane C.Tang} (u:(Grow 2 U.norm 1))
  (x: ∀ t,0≤ C.beta U (P.base (t,0))+ C.beta U (P.base (-t,0)))
  (y: ∀ t,0≤ C.beta U (P.base (0,t))+ C.beta U (P.base (0,-t))):
  P.Active (C.beta U):=
 (C.tilt_beta u).active_of_axes P x y (fun t=> by
  rw [beta_shift u,beta_shift u,(C.tilt_beta u).zero]
  exact le_of_eq (by ring))
end Focus
end OAI.NumberTheory.RankCircuits.Velo
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX St
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {g:Scale} {z:Archive} {s:Slot}
variable {E:EC.Env} {δ θ:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def coarseK (E:EC.Env):ℝ:=100* (1+ ballast E+ E.r* (E.ℓ:ℝ)^2)
set_option synthInstance.maxSize 2048 in
theorem coarseK_pos (E:EC.Env):0< coarseK E:=by
 unfold coarseK; positivity
set_option synthInstance.maxSize 2048 in
theorem coarseK_standard (E:EC.Env):
  0< std (coarseK E):=by
 refine (ask sx _).use ?_;intro u;exact coarseK_pos E
set_option synthInstance.maxSize 2048 in
private theorem coarseK_bounds (E:EC.Env):
  2* (rank E* primeBase E^2)≤ std (coarseK E)∧
   50* (ballast E:(fixed ℝ))≤ std (coarseK E):=by
 refine (ask sx _).use ?_;intro u;unfold coarseK;norm_num
 constructor<;> linarith only [show 0≤ E.r* (E.ℓ:ℝ)^2 by positivity,
  show 0≤ (ballast E:ℝ) by positivity]
set_option synthInstance.maxSize 2048 in
def Kindling (δ:(fixed ℝ)):=
 (Q 1600)⁻¹≤ δ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (δ) (1)
namespace Torch
variable (T:Torch z)
set_option synthInstance.maxSize 2048 in
def coarse (δ:(fixed ℝ)) (k:Steps z):Vibe z:=
 T.flagAt (T.select δ) k
set_option synthInstance.maxSize 2048 in
theorem coarse_apply (δ:(fixed ℝ)) (k:Steps z) (i):
 T.coarse δ k i= T.badgeAt (T.select δ) (k i):=T.flagAt_apply _ _ _
set_option synthInstance.maxSize 2048 in
theorem kindling (h:Kindling δ):
  T.High (T.select δ)∧ T.heat (T.select δ)≤ δ∧
  δ< T.heat (T.select δ)* primeBase z.E^ 2:=
 T.select_limited ((levelPrice_bound z.E T.level ver).1.trans (by
  rw [targetPrice_ver];exact (inv_anti₀ (Q_pos _) (Q_strictMono.monotone (by decide:1600≤2000))).trans h.1)) h.2
set_option synthInstance.maxSize 2048 in
theorem coarse_safe (h:Kindling δ) {k:Steps z} (hk: ∀ i,Jet (k i)):
  Safe (uniform (T.coarse δ k)):=by
 refine (signal_uniform (r:=breeze) ?_).safe (Q_strictMono.monotone (by decide:27000000≤100000000))
 intro i
 rw [coarse_apply]
 exact (T.badgeAt_watch (T.kindling h).1 _).mono ((T.kindling h).1.bill_le (hk i))
set_option synthInstance.maxSize 2048 in
theorem coarse_signal (h:Kindling δ) {k:Steps z}
  (hk: ∀ i, |phase s.a (k i)| ≤ θ):
  Signal (std (coarseK z.E)* θ^2/ δ* s.a) (uniform (T.coarse δ k)):=by
 refine signal_uniform (fun i=> ?_)
 rw [coarse_apply]
 apply (T.badgeAt_watch (T.kindling h).1 _).mono
 rw [billAt_formula]
 specialize hk i
 rw [phase] at hk
 have sp:0<S:=(expJ_large 3).1
 have sl:1≤S:=P743Read.simpleMono sp (expJ_large 3).2
 have l:1+ 1/ S≤ 2:=by linarith only [div_le_self (show (0:Hy ℝ)≤1 from zero_le_one) sl]
 have dp:0<δ:=(inv_pos.mpr (Q_pos _)).trans_le h.1
 have p:0< T.heat (T.select δ):=pos_of_mul_pos_left (dp.trans (T.kindling h).2.2) (sq_nonneg _)
 have rn:0≤rank z.E:=zero_le_one.trans (rank_size z.E).1
 have an:=s.a_pos
 let x:=(k i:(fixed ℝ))/shearBase
 have s2:hsqrt s.a^ 2= s.a:=(trop_hsqrt s.a).2.trans (max_eq_left an.le)
 have ph:x^ 2≤ θ^2* s.a:=by
  have f:(x/ hsqrt s.a)^2≤ θ^2:=
   (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hk 2)
  rwa [div_pow,s2,div_le_iff₀ an] at f
 have he:(T.heat (T.select δ))⁻¹≤ primeBase z.E^ 2/ δ:=by
  rw [← one_div,div_le_div_iff₀ p dp,one_mul,mul_comm]
  exact (T.kindling h).2.2.le
 rw [div_eq_mul_inv _ (T.heat _)]
 calc
  _≤ rank z.E* (θ^2* s.a)* (primeBase z.E^ 2/ δ)* 2:=by
   exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ph rn) he
    (inv_pos.mpr p).le (mul_nonneg rn (mul_nonneg (sq_nonneg _) an.le))) l
    (add_nonneg zero_le_one (div_nonneg zero_le_one sp.le))
    (mul_nonneg (mul_nonneg rn (mul_nonneg (sq_nonneg _) an.le)) (div_nonneg (sq_nonneg _) dp.le))
  _= (2* (rank z.E* primeBase z.E^2))* θ^2/ δ* s.a:=by ring
  _≤ _:=mul_le_mul_of_nonneg_right
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (coarseK_bounds z.E).1 (sq_nonneg _)) dp.le) an.le
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
theorem coarse_freight
  (hs:s.Mod gS) (h:Kindling δ) (ht:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (θ) (1))
  {k:Steps z} (hk: ∀ i, |phase s.a (k i)| ≤ θ):
  z.main.Freight s (T.cold s (uniform (T.coarse δ k))).hom
    (std (coarseK z.E)* θ^2/ δ* s.mu):=by
 have dp:0<δ:=(inv_pos.mpr (Q_pos _)).trans_le h.1
 have c:gS.Mod (std (coarseK z.E)* θ^2/ δ* s.a):=by
  have di:gS.Mod δ⁻¹:=by
    refine B35.down (VF.N36.mq (by decide:1600≤1000000)) (inv_pos.mpr dp).le ?_
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Q_pos _)) h.1
  rw [div_eq_mul_inv]
  exact (((B35.unif (HasSt.of_std _).bdd _).mul ((B35.unif ht _).pow 2)).mul di).mul hs.1
 have d:gS≤z.main.u:=QS_strictMono.monotone (by decide:1000000≤200000000)
 have q:std (coarseK z.E)* θ^2/ δ* s.a≤ Q 100000000:=by
  have v:=Grow.change (x:=gS.v) c (QS_cmp 1000000).1
  exact (le_abs_self _).trans (by simpa only [abs_of_pos (Q_pos _)] using
    (Grow.trans_much v (Q_gap (by decide:1000000<100000000))).abs_lt.le)
 apply ((T.coarse_signal h hk).freight_uniform T (Slot.later35 hs d) q).relax
 apply AlmostLE.of_le
 rw [mul_assoc _ s.a]
 refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (coarseK_standard _).le (sq_nonneg _)) dp.le)
 rw [mul_comm];exact (le_div_iff₀ s.a_pos).mp s.nu_bounds.2
end Torch
set_option synthInstance.maxSize 2048 in
private theorem ballast_bdd (E:EC.Env):
   0≤ (ballast E:(fixed ℝ))∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((ballast E:(fixed ℝ))) (1):=by
 constructor
 · exact Nat.cast_nonneg _
 · exact (HasSt.natCast _).bdd
private lemma low40 {q:Hy ℝ} (qn:0≤q) (qm:Grow 2 1 q) (h:Kindling δ):
  Q 200^8*chill≤ q*δ:=by
 have m:Grow (Q 1600) (Q 1600) 1:=Grow.base_of_le le_rfl
 have n:Grow (Q 1600) (Q 200) 1:=Grow.trans (Grow.of_abs_le (by
  rw [abs_of_pos (Q_pos 200),abs_of_pos (Q_pos 1600)]
  exact Q_strictMono.monotone (by decide))) m
 have v:Grow (Q 1600) (Q 200^8* Q 1600) 1:=by simpa only [one_pow,one_mul] using (n.pow 8).mul m
 have b:=v.mul qm.weaken
 rw [mul_one,one_mul] at b
 have l:Q 200^8*Q 1600≤q*Q 1800:=by
  have k:=b.mul (Grow.refl q⁻¹)
  have ne:q≠0:=by intro e;rw [e] at qm;exact one_ne_zero qm.eq_zero
  rw [mul_inv_cancel₀ ne] at k
  rw [mul_comm q,← div_le_iff₀ (lt_of_le_of_ne qn (Ne.symm ne)),div_eq_mul_inv]
  exact (le_abs_self _).trans (by simpa only [abs_of_pos (Q_pos _)] using
   (k.trans_much (Q_gap (by decide:1600<1800))).abs_lt.le)
 apply le_trans _ (mul_le_mul_of_nonneg_left h.1 qn)
 rw [chill,←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ (Q_pos _) (Q_pos _)]
 exact l
private lemma depth40 (E:EC.Env):Camp.main.G.Mod (depthN E):=by
 rw [depthN_cast]
 exact ((VF.N36.mq (by decide:200≤200000000)).mono VF.N36.camp).pow 8
private lemma chill40:Camp.main.G.Mod chill:=by
 have h:1≤Q 1800:=by simpa only [abs_one,abs_of_pos (Q_pos _)] using (Q_large 1800).2.abs_lt.le
 exact B35.unit _ (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ h)
set_option synthInstance.maxSize 2048 in
private theorem spend (E:EC.Env) (h:Kindling δ) {q x:(fixed ℝ)}
  (qn:0≤ q) (qm:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (q) (1)∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (q)) (nn:0≤ x) (heat:x≤ δ):
  2* Camp.main.G.res (ballast E* (depthN E* chill+ (20* q)* x))≤
   Camp.main.G.res (std (coarseK E)* q* δ):=by
 have dp:0<δ:=(inv_pos.mpr (Q_pos _)).trans_le h.1
 have budget:
   depthN E* chill+ (20* q)* x≤ 25* q* δ:=by
  have vl:(20* q)* x≤ (20* q)* δ:=mul_le_mul_of_nonneg_left heat (by positivity)
  rw [depthN_cast]
  have lo:Q 200^8*chill≤q*δ:=low40 qn qm.2 h
  change Q 200^8*chill+ 20*q*x≤25*q*δ
  linarith only [vl,lo,mul_nonneg qn dp.le]
 have bb:=ballast_bdd E
 have spend:=(mul_le_mul_of_nonneg_left budget bb.1)
 have done:
   2* (ballast E* (depthN E* chill+ (20* q)* x))≤
   std (coarseK E)* q* δ:=by
  apply (mul_le_mul_of_nonneg_left spend (by norm_num:(0:(fixed ℝ))≤2)).trans
  calc
   _= (50* (ballast E:(fixed ℝ)))* q* δ:=by ring
   _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coarseK_bounds E).2 qn) dp.le
 have dm:=B35.unif h.2 Camp.main.G
 have u:=(B35.unif bb.2 Camp.main.G).mul (((depth40 E).mul chill40).add
  (((B35.unif (HasSt.ofNat (K:=Hy ℝ) 20).bdd _).mul (B35.unif qm.1 _)).mul (B35.down dm nn heat)))
 have v:=((B35.unif (HasSt.of_std (coarseK E)).bdd Camp.main.G).mul (B35.unif qm.1 _)).mul dm
 have k:=B35.res ((B35.twoMod _).mul u) v done
 rwa [Scale.res_mul (B35.twoMod _) u,Scale.res_ofNat] at k
variable [PlaceAPI]
variable {T:Torch z} {Y:Dome z.E→ (wharf z s).Pt} {p:Dome z.E}
set_option synthInstance.maxSize 2048 in
theorem Beacon.spray_coarse (b:Beacon T Y) (hs:z.main.Live s)
  (h:Kindling δ) (hp:NS p) {j} (hj:Jet j):
  2* (T.reef hs).spray (Y p) (T.badge j) (T.badgeAt (T.select δ) j)≤
   Camp.main.G.res (std (coarseK z.E)* p.swap.charge* δ):=by
 have cp:=charge_rate hp.pan_swap
 let n:=T.select δ
 let K:=20* p.swap.charge
 let c:=K* T.baseHeat
 have cm:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (K) (1)∧ 0≤ K:=by
  exact ⟨B35.mul1 (HasSt.ofNat 20).bdd cp.1,mul_nonneg (by norm_num) (HPanel.charge_nonneg _)⟩
 have lev (r):levelCharge c r= K* T.heat r:=by
  unfold c levelCharge Torch.heat; rw [mul_assoc]
 have bp:0≤ T.baseHeat:=(pos_of_mul_pos_left (show 0<T.baseHeat*(T.c:Hy ℝ)^2 from T.eta_pos) (sq_nonneg _)).le
 have hc:0≤ c:=mul_nonneg cm.2 bp
 have hi:T.High n:=(T.kindling h).1
 have heat:T.heat n≤ δ:=(T.kindling h).2.1
 have nn (r):0≤ T.heat r:=by unfold Torch.heat; positivity
 have dvd {r} (a:T.c∣ r) (d:r∣ n):T.High r:=by
  have e:=hi.2
  exact ⟨a,dvd_trans d e⟩
 have pay (r) (a:T.c∣ r) (d:r∣ n):
   (T.reef hs).Paid (Y p) r (Camp.main.G.res (chill+ levelCharge c r)):=by
  rw [lev]
  apply b.paid hs hp r (dvd a d).2
  have v:T.heat r≤T.heat n:=mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (trop_hnatCast _) (rung_le d hi.2) 2) bp
  exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg (nn r)).le.trans ((v.trans heat).trans (le_abs_self _)))) h.2
 refine (mul_le_mul_of_nonneg_left ((T.reef hs).climb (Y p) (depth40 _) hi.1 hi.2 hc
  (inv_pos.mpr (Q_pos _)).le (by rw [lev];exact (B35.unif cm.1 _).mul (B35.down (B35.unif h.2 _) (nn n) heat))
  chill40 pay (j• T.y)
  (fun r a d=> (dvd a d).batten hj)) (by norm_num:(0:Camp.main.G.R)≤ 2)).trans ?_
 rw [lev]
 exact spend z.E h (HPanel.charge_nonneg _) cp (nn n) heat
set_option synthInstance.maxSize 2048 in
theorem Torch.spray_project (T:Torch z) (hs:z.main.Live s)
  (X:(z.main.X s).Flag) (u v:Wave z.E):
  2* (T.reef hs).spray ((wharf z s).project X X.fits_same) u v=
   (T.cold s (plain z u)• X).d₁ (T.cold s (plain z v)• X)/ (z.main.X s).volumeUnit:=by
 rw [←Reef.d₁_eq,T.reef_act,T.reef_act,Torch.dock,Torch.dock,Arena.Obj.act,Arena.Obj.act,
  Arena.Obj.move_project,Arena.Obj.move_project]
 erw [Arena.Obj.d₁_project]
 exact Scale.res_val _
set_option synthInstance.maxSize 2048 in
theorem Beacon.d₁_coarse (b:Beacon T Y) (hs:z.main.Live s)
  (h:Kindling δ) (hp:NS p) (X:(z.main.X s).Flag)
  (hX:Y p= (wharf z s).project X X.fits_same)
  {j} (hj:Jet j):
  (T.cold s (uniform (T.flag (iconst _ j)))• X).d₁
     (T.cold s (uniform (T.coarse δ (iconst _ j)))• X)/ (z.main.X s).volumeUnit≤
    Camp.main.G.res (std (coarseK z.E)* p.swap.charge* δ):=by
 have f:=b.spray_coarse hs h hp hj
 rw [hX,Torch.spray_project] at f
 have e:T.flag (iconst _ j)=steady z (T.badge j):=by
  apply arr_ext;intro i;rw [Torch.flag_badge,iconst_apply,steady_apply]
 have g:T.coarse δ (iconst _ j)=steady z (T.badgeAt (T.select δ) j):=by
  apply arr_ext;intro i;rw [Torch.coarse_apply,iconst_apply,steady_apply]
 rw [e,g]
 exact f
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
open Tally Book Book.Label IPred
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X:C.Obj}
section
variable {I:NSA.Obj.{0}} [G.Small I]
open scoped Classical in
set_option synthInstance.maxSize 2048 in
def strip (U:I→ X.Sub) (P:IPred I):=
 (OAI.NumberTheory.RankCircuits.HX.Obj.Sub.meet (fun i=> (if i∈ P then U i else ⊤)))
set_option synthInstance.maxSize 2048 in
theorem legal_strip:Legal (fun (U:I→ X.Sub)=> strip U):=by
 exact fun J=>((Sub.legal_meetOn.map (legal_auto X J)).app (legal_auto I J)).app (plot_proof _)
set_option synthInstance.maxSize 2048 in
@[simp] theorem strip_empty (U:I→ X.Sub):strip U emptyP= ⊤ :=by simp [strip]
set_option synthInstance.maxSize 2048 in
@[simp] theorem strip_full (U:I→ X.Sub):strip U fullP= Sub.meet U:=by simp [strip]
set_option synthInstance.maxSize 2048 in
theorem strip_le {U:I→ X.Sub} {P:IPred I} {i:I} (h:i∈ P):
  strip U P≤ U i:=by
 classical
 simpa [strip,h] using Sub.meet_le (fun i=> if i∈ P then U i else ⊤) i
set_option synthInstance.maxSize 2048 in
theorem le_strip {U:I→ X.Sub} {P:IPred I} {D:X.Sub}
  (h: ∀ i∈ P,D≤ U i)
  (l:Legal U:=by solve_by_elim [legal_auto]):
  D≤ strip U P:=
 Sub.le_meetOn h l
set_option synthInstance.maxSize 2048 in
theorem strip_plus (U:I→ X.Sub) (i:I) (P:IPred I)
  (l:Legal U:=by solve_by_elim [legal_auto]):
  strip U (plus i P)= strip U P⊓ U i:=
 le_antisymm
  (le_inf (le_strip fun _ hj=> strip_le (by simp [hj])) (strip_le (by simp)))
  (le_strip fun j hj=> by
   rcases mem_plus.mp hj with rfl|hj
   · exact inf_le_right
   · exact le_trans inf_le_left (strip_le hj))
set_option synthInstance.maxSize 2048 in
theorem meet_telescope (d:X.Sub→ G.R) (U:I→ X.Sub) (D:X.Sub)
  (hd:Legal d:=by solve_by_elim [legal_auto]) (hu:Legal U:=by solve_by_elim [legal_auto]):
  Scale.sum (fun i=>
   d (D⊓ strip U (past i))- d (D⊓ strip U (past i)⊓ U i))=
   d D- d (D⊓ Sub.meet U):=by
 have h:Legal (fun P=> -d (D⊓ strip U P)):=by
  refine legal_fun fun J _ a=>Scale.legal_neg.map (hd.map ?_)
  exact ((Sub.legal_inf.map (legal_auto X J)).app (legal_auto D J)).app
   (((legal_strip (I:=I) (X:=X)).map (hu J)).app a)
 simpa only [neg_sub_neg,strip_empty,strip_full,strip_plus U _ _ hu,
  inf_assoc,inf_top_eq] using telescope (fun P=> - d (D⊓ strip U P)) h
private lemma ld39 {d:X.Sub→G.R} {U:I→X.Sub} (D:X.Sub) (hd:Legal d) (hu:Legal U):
  Legal (fun i=>d (D⊓ strip U (past i))-d (D⊓ strip U (past i)⊓ U i)):=by
 refine legal_fun fun J _ i=>?_
 have x:=legal_auto X J
 have v:=((Sub.legal_inf.map x).app (legal_auto D J)).app
  (((legal_strip (I:=I) (X:=X)).map (hu J)).app (past39.map i))
 exact (Scale.legal_sub.map (hd.map v)).app (hd.map (((Sub.legal_inf.map x).app v).app (hu.map i)))
end
namespace Book.Label
variable {a:B.Label X}
set_option synthInstance.maxSize 2048 in
theorem Solid.preimage (sa:a.Solid) {V:C.Obj} {b:B.Label V}
  (sb:b.Solid) {f} (h:a.Arrow b f)
  {U} (u:b.Cheap U):a.Cheap (f.preimage U):=by
 simpa [Hom.stop] using (sa.cut sb h sa.top u).1
set_option synthInstance.maxSize 2048 in
theorem Solid.meet (sa:a.Solid)
  {I:NSA.Obj.{0}} [G.Small I] [Nonempty I]
  (small:(Grow B.r (G.res (hcard I)) 1))
  {U:I→ X.Sub} (u: ∀ i,a.Cheap (U i))
  (hu:Legal U:=by solve_by_elim [legal_auto]):
  a.Cheap (Sub.meet U):=by
 have:=G.small_hFinite I
 have hd:Legal a.d:=fun J=>(Label.legal_d.map (legal_auto X J)).app (legal_auto a J)
 letI:Testable I:=Scale.Small.testable G _
 have T:=meet_telescope a.d U ⊤ hd hu
 have l:=ld39 ⊤ hd hu
 simp only [top_inf_eq] at T l
 obtain ⟨i,le⟩: ∃ i,a.d ⊤ - a.d (Sub.meet U)≤ G.res (hcard I)*
    (a.d (strip U (past i))- a.d (strip U (past i)⊓ U i)):=by
  rw [← T]
  let f:=fun i=> a.d (strip U (past i))- a.d (strip U (past i)⊓ U i)
  rw [sum_avg f l]
  obtain ⟨_,i,_,le⟩:=avg_range (f:=f) l
  exact ⟨i,mul_le_mul_of_nonneg_left le (G.small_card_pos I).le⟩
 let V:=strip U (past i)
 have t:Grow B.r (max (a.d V+ a.d (U i)- (a.d (V⊓ U i)+ a.d (V⊔ U i))) 0) 1:=
  Much.grow (a.supermod V (U i))
 have u':Grow B.r (-a.d (U i)) 1:=Grow.trans (Grow.of_abs_le (abs_neg _).le) (u i)
 have z:=(sa.upper (V⊔ U i)).add (t.add u')
 have hh:a.d V-a.d (V⊓ U i)≤ max (a.d (V⊔ U i)) 0+
     (max (a.d V+ a.d (U i)- (a.d (V⊓ U i)+ a.d (V⊔ U i))) 0+ -a.d (U i)):=by
  linarith only [le_max_left (a.d (V⊔ U i)) 0,
    le_max_left (a.d V+ a.d (U i)- (a.d (V⊓ U i)+ a.d (V⊔ U i))) 0]
 have lo:=le.trans (mul_le_mul_of_nonneg_left hh (G.small_card_pos I).le)
 have g:Grow B.r (-a.d ⊤) 1:=Grow.trans (Grow.of_abs_le (abs_neg _).le) sa.top
 have p:=small.mul z
 rw [mul_one] at p
 have m:=sa.upper (Sub.meet U)
 have k {x y v w:G.R} (s:Grow B.r (max x 0) 1) (q:Grow B.r y 1) (r:Grow B.r (-v) 1)
    (j:v-x≤ y) (h:w=x):Grow B.r w 1:=by
  subst w
  refine Grow.trans (Grow.of_abs_le ?_) (s.add (Grow.trans (Grow.of_abs_le (abs_abs _).le) (q.add r)))
  apply le_trans _ (le_abs_self _)
  rw [abs_le]
  constructor<;> linarith only [j,le_max_left x 0,le_max_right x 0,le_abs_self (y+ -v),abs_nonneg (y+ -v)]
 exact k m p g lo rfl
end Book.Label
namespace Mill
open scoped Bounds
variable (z:Mill B X) [z.Good]
set_option synthInstance.maxSize 2048 in
theorem source_upper (D):(pinLE B.r (z.s.d D) 0):=by
 have hd:Legal z.s.d:=fun J=>(Label.legal_d.map (legal_auto z.V J)).app (legal_auto z.s J)
 have hu:Legal (fun j=>(z.f j).preimage ⊥):=legal_fun fun J _ j=>
  (((Hom.legal_preimage.map (legal_auto z.V J)).app (legal_auto X J)).app (z.legal_f.map j)).app (legal_auto ⊥ J)
 have T:=meet_telescope z.s.d (fun j=> (z.f j).preimage ⊥) D hd hu
 rw [show Sub.meet _= _ from (Good.separate (z:=z)),inf_bot_eq,d_bot,sub_zero] at T
 have k:=sum39 z.J_mod (ld39 D hd hu) (legalK (0:G.R))
 suffices h:∀ j,pinLE B.r (z.s.d (D⊓ strip (fun i=>(z.f i).preimage ⊥) (past j))-
   z.s.d (D⊓ strip (fun i=>(z.f i).preimage ⊥) (past j)⊓ (z.f j).preimage ⊥)) 0 from by
  simpa only [T,Scale.sum_const,mul_zero] using k h
 intro j
 generalize D⊓ strip _ (past j)= A
 change pinLE B.r (z.s.d A- z.s.d ((z.f j).stop A ⊥)) _
 have e:=(Good.core j).grade A ⊥
 rw [z.a.d_bot] at e
 exact move39m (AlmostLE.trans e (AlmostLE.add (AlmostLE.of_le le_rfl)
  (Good.d_upper (z:=z) ((z.f j).pass A ⊥)))) (by abel)
set_option synthInstance.maxSize 2048 in
theorem source:z.s.Solid where
 len:=by rw [Good.width]; exact z.w_mod
 upper D:=by simpa only [sub_zero] using Much.grow (show Much B.r (max (z.s.d D-0) 0) 1 from z.source_upper D)
 top:=AlmostEq.bounded (Good.s_top (z:=z)) (Grow.zero _)
end Mill
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
namespace Stage
variable {z:Station} (S:Stage z)
open Desk
open scoped Bounds
set_option synthInstance.maxSize 2048 in
structure Loan where
 p:HPrime
 has:z.Has p
 near: ¬ S.k.Remote p
 ratio:S.k.coat p= .ratio
 e:(fixed ℕ)
 small:S.r.Mod (S.u* z.fare p e)
namespace Loan
variable {S} (L:S.Loan)
set_option synthInstance.maxSize 2048 in
def x:=z.fare L.p L.e
set_option synthInstance.maxSize 2048 in
def price:=S.u* L.x
set_option synthInstance.maxSize 2048 in
def bill:=z.G.res L.price
set_option synthInstance.maxSize 2048 in
theorem x_nn:0≤ L.x:=z.fare_nonneg _ _
set_option synthInstance.maxSize 2048 in
theorem price_nn:0≤ L.price:=mul_nonneg S.unit.1.le L.x_nn
set_option synthInstance.maxSize 2048 in
theorem price_mod:S.r.Mod L.price:=L.small
set_option synthInstance.maxSize 2048 in
theorem x_mod:S.k.f.Mod L.x:=by
 have m:=S.unit.2.2.mul (L.price_mod.mono S.gaps.2.le)
 rw [price,inv_mul_cancel_left₀ S.unit.1.ne'] at m
 exact m
private theorem fd37b (S:Stage z):S.k.f≤z.d:=S.k.fu37.trans z.gaps_d.1.le
private theorem rg37b (S:Stage z):S.r≤z.G:=S.gaps.2.le.trans (S.k.fu37.trans z.ug35)
set_option synthInstance.maxSize 2048 in
theorem load_mod:z.d.Mod (z.load L.e):=by
 have a:=L.x_mod.mono (fd37b S)
 rw [x,z.fare_eq] at a
 exact B35.fareUndo L.p.log_bounds.1 a
set_option synthInstance.maxSize 2048 in
theorem issue {p:HPrime} (hp:z.Has p) (hn: ¬ S.k.Remote p)
  (hr:S.k.coat p= .ratio) {c} (c₀:0≤ c) (cm:S.r.Mod c):
  ∃ L:S.Loan,L.p= p∧ c≤ L.price∧ (pinEq S.r.v L.price c):=by
 let v:=c/S.u
 have vn:0≤v:=div_nonneg c₀ S.unit.1.le
 have up:=mul_le_mul_of_nonneg_left (z.fare_step p v).1 S.unit.1.le
 have h:=AlmostEq.mul_left (z.step_sharp hp vn)
  (S.unit.2.1.mono (S.k.fu37.trans (z.ug35.trans z.sharp_ge)))
 have eq:S.u*v=c:=mul_div_cancel₀ _ S.unit.1.ne'
 rw [eq] at up h
 have through:AlmostEq S.r.v (S.u*z.fare p (z.step p v)) c:=
  Scale.Tiny.mono h ((rg37b S).trans z.sharp_ge)
 exact ⟨⟨p,hp,hn,hr,z.step p v,AlmostEq.bounded through cm⟩,rfl,up,through⟩
end Loan
set_option synthInstance.maxSize 2048 in
theorem squeeze {v} (va:S.s.a≤ v) (vb:v≤ S.s.b):
  (pinEq S.r.v (S.s.mu/ v/ S.s.nu) 1):=by
 have a:=S.s.a_pos
 have l:=S.s.nu_bounds
 have n:=S.s.nu_pos
 have m:=S.s.mu_pos
 have eq:(S.s.mu/ S.s.a- S.s.mu/ S.s.b)/ S.s.nu= S.s.ell:=by
  apply (div_eq_iff n.ne').mpr
  rw [Slot.mu,Slot.nu]
  ring
 have bd: |S.s.mu/ v/ S.s.nu- 1| ≤ S.s.ell:=by
  have av:S.s.mu/ v≤ S.s.mu/ S.s.a:=div_le_div_of_nonneg_left m.le a va
  have bv:S.s.mu/ S.s.b≤ S.s.mu/ v:=div_le_div_of_nonneg_left m.le (a.trans_le va) vb
  rw [←eq,← div_self n.ne', ←sub_div,abs_div,abs_of_pos n]
  refine div_le_div_of_nonneg_right ?_ n.le
  rw [abs_le]
  constructor<;> linarith only [av,bv,l.1,l.2]
 exact Grow.trans_much (Grow.of_abs_le (bd.trans (le_abs_self _))) S.thin.1
namespace Loan
variable {S} (L:S.Loan)
set_option synthInstance.maxSize 2048 in
theorem bill_nn:0≤ L.bill:=B35.nonneg (L.price_mod.mono (rg37b S)) L.price_nn
set_option synthInstance.maxSize 2048 in
theorem bill_mod:(Grow S.D.r L.bill 1):=D37.grow (rg37b S) (B35.resMod (rg37b S) L.price_mod)
private theorem xv37b {v} (va:S.s.a≤v):z.d.Mod (L.x/v):=by
 rw [div_eq_mul_inv]
 exact (L.x_mod.mul (Slot.mi36 S.good.1 va)).mono (fd37b S)
set_option synthInstance.maxSize 2048 in
theorem unit_roll {v} (va:S.s.a≤ v) (vb:v≤ S.s.b):
  (pinEq S.D.r (S.D.mult* z.G.res (L.x/v)* S.D.unit) L.bill):=by
 rw [S.mult_def,S.unit_def]
 have xv:=(L.xv37b va).mono z.dg35
 have m:=S.m_info.2.1.mono (S.k.fu37.trans z.ug35)
 have a:=(Slot.mu35 S.good.1).mono (S.k.fu37.trans z.ug35)
 rw [←Scale.res_mul m xv, ←Scale.res_mul (m.mul xv) a]
 have eq:S.m* (L.x/v)* S.s.mu= L.price* (S.s.mu/v/S.s.nu):=by
  unfold Stage.m price; ring
 have cv:=AlmostEq.mul_left (S.squeeze va vb) L.price_mod
 rw [mul_one] at cv
 rw [S.r_def,bill]
 apply (C38.same (rg37b S)).mpr
 refine AlmostEq.trans (AlmostEq.symm (Scale.Tiny.mono (Scale.res_approx ((m.mul xv).mul a)) (rg37b S))) ?_
 rw [eq]
 exact AlmostEq.trans cv (Scale.Tiny.mono (Scale.res_approx (L.price_mod.mono (rg37b S))) (rg37b S))
set_option synthInstance.maxSize 2048 in
theorem roll {v} (va:S.s.a≤ v) (vb:v≤ S.s.b) (U:S.V.Sub):
  (pinEq S.D.r (S.D.mult* (z.G.res (L.x/v)* U.dim)) (L.bill* S.D.len U)):=by
 have e:U.dim= S.D.unit* S.D.len U:=by
  rw [Desk.len,mul_div_cancel₀ _ S.D.unit_pos.ne']
 rw [e,←mul_assoc,←mul_assoc]
 refine AlmostEq.mul_right (L.unit_roll va vb) (Grow.of_abs_le ?_)
 rw [abs_of_nonneg (S.D.len_nn U),abs_one]
 exact (S.D.len_top U).trans_eq S.len
set_option synthInstance.maxSize 2048 in
abbrev patch:=S.k.coat.twist L.p L.e
set_option synthInstance.maxSize 2048 in
theorem ready:S.k.Ready L.patch:=
 S.k.ready_coat.twist L.near L.load_mod
set_option synthInstance.maxSize 2048 in
theorem under:z.Under S.s L.patch S.k.coat:=by
 intro p hp
 rw [patch,Swatch.twist_at]; split
 · exact z.sub_twist ..
 · exact z.sub_refl ..
set_option synthInstance.maxSize 2048 in
abbrev i (p):=z.changeY S.s p (L.patch p) (S.k.coat p)
set_option synthInstance.maxSize 2048 in
theorem active:L.p∈ S.k.roof.pays:=(S.k.pays_iff _).mpr ⟨L.has,L.near⟩
set_option synthInstance.maxSize 2048 in
theorem away (p) (hp:p∈ S.k.roof.pays) (ne:p≠ L.p):(L.i p).Surjective:=by
 have hp:=(S.k.pays_iff _).mp hp
 rw [i,patch,Swatch.twist_at_ne _ ne,z.changeY_self S.live hp.1
  (S.k.ready_coat.worn _ hp.1)]
 intro _ y; exact ⟨y,by simp⟩
set_option synthInstance.maxSize 2048 in
theorem shrink (t):
  (S.k.body S.s t).Shrink (S.k.slot S.s t L.patch) L.i:=
 S.k.slot_shrink S.live t L.ready S.k.ready_coat L.under
set_option synthInstance.maxSize 2048 in
theorem range:(L.i L.p).range= (z.powY S.s L.p (S.k.coat L.p) L.e).range:=by
 have v:=L.ready.worn L.p L.has
 rw [patch,Swatch.twist_at_self] at v
 rw [i,patch,Swatch.twist_at_self,
  z.range_powY S.live L.has (S.k.ready_coat.worn L.p L.has) v]
set_option synthInstance.maxSize 2048 in
theorem fee (t) (U:S.V.Sub):
  (S.k.body S.s t).fee L.i U=
   ((S.k.body S.s t).red L.p U).leak (z.powY S.s L.p (S.k.coat L.p) L.e).range:=by
 classical
 rw [← L.range]
 change _= (S.k.body S.s t).wear L.i U L.p
 refine Eq.trans ?_ (Scale.sumOn_spike _ L.active _)
 refine Scale.sumOn_congr _ ((L.shrink t).legal_wear_p U)
  (legal_fun fun _ _ h=>plot_ite (((legal_internal_eq.map (legal_auto (fixed Nat.Primes)).plot).app
   (legal_auto L.p).plot).app h) (legal_auto _).plot (legal_auto _).plot) ?_
 intro p hp
 split
 next e=> rw [e]
 next ne=> rw [Bundle.wear,(L.away p hp (Ne.symm ne)).range]; simp
set_option synthInstance.maxSize 2048 in
theorem roll_leak (t) (U:S.V.Sub) {v} (va:S.s.a≤ v) (vb:v≤ S.s.b):
  (pinEq S.D.r (S.D.mult* ((S.k.body S.s t).red L.p U).leak
   ((z.Y S.s L.p (S.k.coat L.p)).rollIm (z.G.res (L.x/v)))) (L.bill* S.D.len U)):=by
 have h:=S.k.roof.only L.active
 have k:0≤ z.G.res (L.x/v)∧ z.G.res (L.x/v)≤ z.G.res S.k.roof.bar:=by
  change _∧ _≤ z.G.res z.bar
  have m:=L.xv37b va
  have a:=div_nonneg L.x_nn (S.s.a_pos.trans_le va).le
  have g:=m.mono z.dg35
  exact ⟨B35.nonneg g a,B35.res g (z.on_r.2.mono (z.on_h.2.trans z.on_G.2.1).le)
   (B35.far m z.gaps_d.2 z.gaps.2.2.1).le⟩
 rw [((S.k.body S.s t).free_red h U).leak_rollIm ((S.k.body S.s t).free h),
   max_eq_left k.1,min_eq_left k.2]
 exact L.roll va vb U
set_option synthInstance.maxSize 2048 in
theorem thin_fee (t) (U:S.V.Sub):
   (pinEq S.D.r (S.D.mult* (S.k.body S.s t).fee L.i U) (L.bill* S.D.len U)):=by
 rw [L.fee]
 have hm:=S.k.ready_coat.worn L.p L.has
 have ff:(S.k.coat L.p).flag= 0:=by rw [L.ratio,Mode.flag,ite_eq_left]; rfl
 apply AlmostLE.antisymm
 · refine AlmostLE.trans ?_ (AlmostEq.le (L.roll_leak t U le_rfl S.s.lt.le))
   refine AlmostLE.of_le (mul_le_mul_of_nonneg_left (Sub.leak_anti_right _ ?_) S.D.mult_pos.le)
   apply z.le_powY_range S.live L.has hm ((L.xv37b le_rfl).mono z.dg35)
   rw [ff,mul_zero,add_zero,div_mul_cancel₀ _ S.s.a_pos.ne']; exact AlmostLE.refl _
 · refine AlmostLE.trans (AlmostEq.le (AlmostEq.symm (L.roll_leak t U S.s.lt.le le_rfl))) ?_
   refine AlmostLE.of_le (mul_le_mul_of_nonneg_left (Sub.leak_anti_right _ ?_) S.D.mult_pos.le)
   apply z.powY_range_le S.live L.has hm ((L.xv37b S.s.lt.le).mono z.dg35)
   rw [ff,mul_zero,sub_zero,div_mul_cancel₀ _ S.s.b_pos.ne']; exact AlmostLE.refl _
set_option synthInstance.maxSize 2048 in
def inset (t:(fixed ℝ)) (f:S.V.Aut):S.D.Label S.V:=
 ⟨_,S.k.slot S.s t L.patch,f⟩
set_option synthInstance.maxSize 2048 in
theorem belt (t) (f:S.V.Aut):
   ({ S.arc t with frame:=f }).Belt (L.inset t f) L.bill S.k.roof.r L.p:=
 ⟨L.bill_nn,L.bill_mod,rfl,L.i,L.shrink _,L.away,L.thin_fee _⟩
end Loan
set_option synthInstance.maxSize 2048 in
theorem enough:Label.Enough S.D S.k.roof.r:=
 ⟨S.D.r_limit,S.D.mult_good.2.1⟩
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
-- Aggregates earlier dependencies.
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open Arena Growth NSA St
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Focus
variable {C:Focus V} {X:V.Pt} {x:C.Tang} {U W:V.Pt}
variable {t s:ℝ}
lemma D_push_le (u:U.UI 0) (w:W.UI 0) (x y:C.Tang):
  D (C.push U u x) (C.push W w y)≤ D x y+ (sts (U.d W))^2+
   2*((C.beta U x- C.beta U y)+ (C.beta W y- C.beta W x)):=by
 have m:=(u.trans w.symm).bdd (by rw [C.mass];exact Grow.refl _)
 apply (((x.rep.push u).D (y.rep.push w)).le (((x.rep.D y.rep).add ((has_sts m).pow 2)).add
  ((HasSt.ofNat 2).mul ((x.rep.betaDiff y.rep (C.norm_bdd u)).add
   (y.rep.betaDiff x.rep (C.norm_bdd w)))))).mpr
 apply AlmostLE.of_le
 linarith only [x.out.d_add_sq y.out U W]
lemma d_push (u:U.UI 0) (x:C.Tang):
  HasSt ((x.out+U).d x.out) (sts U.norm):=by
 have e:(x.out+U).d x.out= U.norm:=by
  exact (sq_eq_sq₀ (Pt.d_nonneg ..) (Pt.norm_nonneg ..)).mp (dAdd39 ..)
 rw [e]
 exact has_sts (C.norm_bdd u)
variable {P:Plane C.Tang} {f l:Label}
lemma D_push_ge (u:U.UI 0) (w:W.UI 0)
  (a:P.Active (C.beta U)) (b:P.Active (C.beta W)) (p:PL f) (q:PL l):
  let x:=P.render f; let y:=P.render l
  D x y+ (sts U.norm- sts W.norm)^2+
   2*((C.beta U x- C.beta U y)+ (C.beta W y- C.beta W x))≤ D (C.push U u x) (C.push W w y):=by
 intro x y
 have r:D (C.push U u x) y+ D (C.push W w y) x≤ D x y+ D (C.push U u x) (C.push W w y)
   + 2*sts U.norm*sts W.norm:=by
  apply ((((x.rep.push u).D y.rep).add ((y.rep.push w).D x.rep)).le
   (((x.rep.D y.rep).add ((x.rep.push u).D (y.rep.push w))).add
    (((HasSt.ofNat 2).mul (d_push u x)).mul (d_push w y)))).mpr
  apply AlmostLE.of_le
  have j:=(x.out+U).d_quad x.out (y.out+W) y.out
  rw [Pt.d_comm x.out (y.out+W)] at j
  rwa [add_comm (x.out.d y.out^ 2)]
 dsimp only [x,y] at*
 rw [(C.push_ok u).D_render a p q,(C.push_ok w).D_render b q p,
  D_sym (P.render l) (P.render f)] at r
 linear_combination r
lemma scaled (u:U.UI 0) (t:ℝ):(g.ofReal t• U).UI 0:=by
 simpa using u.smul ((HasSt.ofReal g t).bdd:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (g.ofReal t) (1))
def flow (C:Focus V) (U:V.Pt) (u:U.UI 0) (t:ℝ):=
 C.push _ (scaled u t)
lemma Tang.Seen.flow (h:x.Seen X) (u:U.UI 0) (t:ℝ):
 (C.flow U u t x).Seen (X+ g.ofReal t• U):=h.push _
@[simp] lemma flow_zero (u:U.UI 0) (x:C.Tang):
  C.flow U u 0 x= x:=by
 have h:=x.rep.flow u 0
 rw [St.cast_zero,Pt.zero_smul_pt,Pt.add_zero_pt] at h
 exact h.unique x.rep
lemma scaled_norm (C:Focus V) (u:U.UI 0) (ht:0≤ t):
  sts (g.ofReal t• U).norm= t*sts U.norm:=by
 have b:0≤g.ofReal t:=by simpa only [cast_zero] using (cast_le g 0 t).mpr ht
 have h:=has_sts (C.norm_bdd (scaled u t))
 rw [Pt.norm_smul,max_eq_left b] at h ⊢
 exact h.unique ((HasSt.ofReal g t).mul (has_sts (C.norm_bdd u)))
lemma scaled_d_sq (C:Focus V) (u:U.UI 0) (ht:0≤ t) (hs:0≤ s):
  sts ((g.ofReal t• U).d (g.ofReal s• U))^ 2= (t-s)^2* sts U.norm^ 2:=by
 have b:0≤g.ofReal t:=by simpa only [cast_zero] using (cast_le g 0 t).mpr ht
 have c:0≤g.ofReal s:=by simpa only [cast_zero] using (cast_le g 0 s).mpr hs
 have v:=(has_sts (((scaled u t).trans (scaled u s).symm).bdd (by rw [C.mass];exact Grow.refl _))).pow 2
 have h:(g.ofReal t• U).d (g.ofReal s• U)^ 2= (g.ofReal t-g.ofReal s)^2* U.norm^ 2:=by
  rw [Pt.d_sq,Pt.norm_smul,Pt.norm_smul,Pt.pair_smul,Pt.smul_pair,Pt.pair_self,max_eq_left b,max_eq_left c]
  ring
 rw [h] at v
 exact v.unique ((((HasSt.ofReal g t).sub (HasSt.ofReal g s)).pow 2).mul ((has_sts (C.norm_bdd u)).pow 2))
lemma scaled_beta (u:U.UI 0) (ht:0≤ t) (x:C.Tang):
  C.beta (g.ofReal t• U) x= t*C.beta U x:=by
 have b:0≤g.ofReal t:=by simpa only [cast_zero] using (cast_le g 0 t).mpr ht
 simpa only [(HasSt.ofReal g t).sts_eq] using beta_smul (C.norm_bdd u) b (HasSt.ofReal g t).bdd x
lemma scaled_active (u:U.UI 0) (a:P.Active (C.beta U)) (ht:0≤ t):
  P.Active (C.beta (g.ofReal t• U)):=by
 have b:0≤g.ofReal t:=by simpa only [cast_zero] using (cast_le g 0 t).mpr ht
 exact active_smul (C.norm_bdd u) a b (HasSt.ofReal g t).bdd
lemma D_flow (u:U.UI 0) (a:P.Active (C.beta U)) (ht:0≤ t) (hs:0≤ s)
   (p:PL f) (q:PL l):
   D (C.flow U u t (P.render f)) (C.flow U u s (P.render l))=
    D (P.render f) (P.render l)+ (t-s)^2* sts U.norm^2
    + 2*(t-s)*(C.beta U (P.render f)- C.beta U (P.render l)):=by
 unfold flow
 apply le_antisymm
 · refine (D_push_le _ _ _ _).trans ?_
   simp only [scaled_d_sq C u ht hs,scaled_beta u ht,scaled_beta u hs]
   exact le_of_eq (by ring)
 · refine le_trans ?_ (D_push_ge _ _ (scaled_active u a ht) (scaled_active u a hs) p q)
   simp only [scaled_norm C u ht,scaled_norm C u hs,scaled_beta u ht,scaled_beta u hs]
   exact le_of_eq (by ring)
lemma flow_chord (u:U.UI 0) (a:P.Active (C.beta U)) (ht:0≤ t) (hs:0≤ s)
  (p:PL f) (q:PL l) {r} (hr:UnitSeg r):
  seg (C.flow U u t (P.render f)) (C.flow U u s (P.render l)) r=
   C.flow U u ((1-r)*t+r*s) (P.render (fun z=> (1-r)*f z+r*l z)):=by
 have h:=(p.scale (1-r)).add (q.scale r)
 have m:0≤ (1-r)*t+r*s:=add_nonneg (mul_nonneg hr.compl.1 ht) (mul_nonneg hr.1 hs)
 have lin:C.beta U (P.render (fun z=> (1-r)*f z+r*l z))=
   (1-r)*C.beta U (P.render f)+r*C.beta U (P.render l):=
  (a.add (p.scale _) (q.scale _)).trans (congrArg₂ _ (a.scale p (1-r)) (a.scale q r))
 apply eq_of_D
 refine (cat _ _ _ hr).trans ?_
 rw [D_flow u a ht m p h,D_flow u a hs m q h,D_flow u a ht hs p q,lin,P.render_seg p q hr,
   D_sym (P.render f) (seg _ _ _),D_sym (P.render l) (seg _ _ _)]
 have v:=mul_le_mul_of_nonneg_left (D_seg_left (P.render f) (P.render l) hr) hr.compl.1
 have w:=mul_le_mul_of_nonneg_left (D_seg_right (P.render f) (P.render l) hr) hr.1
 linear_combination v+w
lemma flow_sup (u:U.UI 0) (a:P.Active (C.beta U)) (ht:0≤ t)
  (p:PL f) (q:PL l):
  C.flow U u t (P.render f)⊔ C.flow U u t (P.render l)=
   C.flow U u t (P.render (fun z=> max (f z) (l z))):=
 ((C.push_ok (scaled u t)).sup (scaled_active u a ht) p q).symm
lemma flow_inf (u:U.UI 0) (a:P.Active (C.beta U)) (ht:0≤ t)
  (p:PL f) (q:PL l):
  C.flow U u t (P.render f)⊓ C.flow U u t (P.render l)=
   C.flow U u t (P.render (fun z=> min (f z) (l z))):=
 ((C.push_ok (scaled u t)).inf (scaled_active u a ht) p q).symm
lemma flow_shift (u:U.UI 0) (t:ℝ) (x:C.Tang) (c:ℝ):
  C.flow U u t (shift x c)= shift (C.flow U u t x) c:=by
 have h:=(x.rep.shift c).flow u t
 rw [Pt.shift_add] at h
 exact h.unique ((x.rep.flow u t).shift c)
lemma tr_flow (u:U.UI 0) (ht:0≤ t) (x:C.Tang):
  tr (C.flow U u t x)= tr x+ t*sts U.tr:=by
 have b:0≤g.ofReal t:=by simpa only [cast_zero] using (cast_le g 0 t).mpr ht
 have h:=(x.rep.flow u t).tr
 rw [Pt.tr_add,Pt.tr_smul,max_eq_left b,add_sub_right_comm] at h
 exact h.unique (x.rep.tr.add ((HasSt.ofReal g t).mul (has_sts (C.tr_bdd (C.norm_bdd u)))))
end Focus
end OAI.NumberTheory.RankCircuits.Velo
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→ G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→ Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→ Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→ Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→ Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→ Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→ Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→ Prop):=Prog.readProp G P u
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open Leaf
variable {P Q A B:Type}
def TVPair (K L:Channel P) (r:ℝ):Prop:=
 ∃ e:K.Out≃L.Out,∀ p,((K.k p).map e).tv (L.k p)≤ r
theorem TVPair.pull {K L:Channel P} {r:ℝ} (h:TVPair K L r) (f:Q→P):
  TVPair (K.pull f) (L.pull f) r:=
 let ⟨e,he⟩:=h; ⟨e,fun p=> he (f p)⟩
theorem TVPair.refl (K:Channel P):TVPair K K 0:=
 ⟨Equiv.refl _,fun p=> le_of_eq ((K.k p).tv_self)⟩
theorem TVPair.prod {K L K' L':Channel P} {r s:ℝ}
  (h:TVPair K L r) (h':TVPair K' L' s):
  TVPair (K.prod K') (L.prod L') (r+s):=by
 obtain ⟨e,h⟩:=h
 obtain ⟨e',h'⟩:=h'
 refine ⟨e.prodCongr e',fun p=> ?_⟩
 exact (Prob.tv_prod ((K.k p).map e) (L.k p) ((K'.k p).map e') (L'.k p)).trans
  (add_le_add (h p) (h' p))
variable [Finite A] [Nonempty A]
def heat (C:P→A→ℝ):Channel P:=⟨A,fun p=> gibbs (C p)⟩
set_option maxHeartbeats 1250000 in
theorem heat_match [Finite B]
   (C D:P→A→ℝ) (t:P→B) (move:B→Equiv.Perm A)
   {M r:ℝ}
   (rp:0≤ r)
   (c: ∀ p,∃ y,C p y≤0)
   (d: ∀ p,∃ y,D p y≤0)
   (h: ∀ p y,
     let z:=move (t p) y
     min (C p y) (D p z)≤M→ |D p z- C p y| ≤ r):
   TVPair ((heat C).prod (.delta t)) ((heat D).prod (.delta t))
     (r+ Nat.card A* Real.exp (-M)):=by
 let e:Equiv.Perm (A×B):=
   { toFun:=fun y=> (move y.2 y.1,y.2)
     invFun:=fun y=> ((move y.2).symm y.1,y.2)
     left_inv:=by intro; simp
     right_inv:=by intro; simp }
 refine ⟨e,fun p=> ?_⟩
 obtain ⟨_,lc⟩:=c p
 obtain ⟨_,ld⟩:=d p
 refine (Prob.tv_map ((gibbs (C p)).map (move (t p))) (gibbs (D p))
   (fun y=> (y,t p))).trans ?_
 refine (tv_gibbs _ _ _ rp (fun y=> M≤C p y) (fun y=> M≤D p y) ?_ ?_).trans
   (add_le_add le_rfl (max_le (gibbs_tail lc M) (gibbs_tail ld M)))
 · intro y hy
   have a:=h p y ((min_le_left ..).trans (le_of_not_ge hy))
   linarith [(abs_le.mp a).2]
 · intro y hy
   have a:=h p ((move (t p)).symm y)
   dsimp only at a
   rw [Equiv.apply_symm_apply] at a
   have b:=a ((min_le_right ..).trans (le_of_not_ge hy))
   linarith [(abs_le.mp b).1]
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- Selected declarations from OAI.NumberTheory.RankCircuits.Ramp.Relates
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmg
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
variable {G:Scale} {P Q A B:Obj.{0}}
open NSA.Pin21
def hot [f:HFinite A] [n:Nonempty A]
  (C:(Arr P (Arr A (fixed ℝ)))):HChannel P:=
 by
  refine (holdIm ((liftC ((ask (ad (ad (ad start P) A) C) (HFinite A)).keep f) (Nonempty A)).keep n) _).pick ?_
  rintro ⟨⟨⟨_,C⟩,fi⟩,ne⟩
  letI:=fi
  letI:=ne
  exact heat C
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
def markSD (s:(NSA.fixed ℝ)):(NSA.fixed ℝ):=hexp ((5*Igneous.W+s)/2)
theorem markSD_pos (s:(NSA.fixed ℝ)):0< markSD s:=Log.pos _
theorem log_markSD (s:(NSA.fixed ℝ)):hlog (markSD s)= (5*Igneous.W+s)/2:=Log.exp _
theorem markSD_window (s:(NSA.fixed ℝ)) (lo: -Igneous.W≤ s) (hi:s≤ 2*Igneous.W):
   expU 1023≤ markSD s∧ markSD s≤ expU 1024:=by
 constructor
 · rw [← Log.le (epU _) (markSD_pos _),log_expU,log_markSD]
   change Igneous.W≤ _;linarith [(pow_pos (Q_pos 0) 1024:0<Igneous.W)]
 · rw [← Log.le (markSD_pos _) (epU _),log_expU,log_markSD]
   change _≤ U^ 1025
   have u:4<U:=by
    have p:=Bnd.drop (smallNat 2 4) (Q_pos 0) (Q_large 0).2
    norm_num at p
    exact p
   rw [show U^1025=Igneous.W*U from pow_succ U 1024]
   have w:0<Igneous.W:=pow_pos (Q_pos 0) _
   linarith [mul_lt_mul_of_pos_left u w]
set_option maxHeartbeats 880000 in
theorem bitBuffer (s:(NSA.fixed ℝ)) (b:Bit) (cold:tau (bitSlot b)< s):
  slotScale (bitSlot b)* expU 8≤ markSD s:=by
 have p:=(slotScale_size (bitSlot b)).1
 rw [← Log.le (mul_pos p (epU _)) (markSD_pos _),Log.mul p (epU _),
  log_slotScale,log_expU,log_markSD,slotLog]
 change _+ U^9≤ _
 have d:2*U^9≤noiseCut:=by
  change _≤ U^10
  rw [show U^10= U^9* U from pow_succ _ 9,mul_comm (U^9) U]
  exact mul_le_mul_of_nonneg_right (qbig 0).le (pow_pos (Q_pos 0) 9).le
 linarith
variable (E:EC.Env)
abbrev Shape:=HGL Marker ℝ
abbrev MVec:=(NSA.Arr (Marker) ((NSA.fixed ℝ)))
def massQuad (F:Shape) (v:MVec):(NSA.fixed ℝ):=
 hvnorm (hmvec (hm F) v)^2
set_option maxHeartbeats 1150000 in
def markResid (x:Packet E) (z:Marks E):Marks E:=
 by
  refine (im (ad (ad (ad (ad start rack) (job E)) z) x) _).pick ?_
  rintro ⟨⟨_,z⟩,x⟩
  exact z-x.1
def markLift (x:Packet E) (z:Marks E):MVec:=
 unwind (markResid E x z)
def markCost (F:Shape) (s:(NSA.fixed ℝ))
  (x:Packet E) (z:Marks E):(NSA.fixed ℝ):=
 massQuad F ((markSD s)⁻¹• markLift E x z)
theorem markCost_nn (F:Shape) (s:(NSA.fixed ℝ)) (x:Packet E) (z:Marks E):
 0≤ markCost E F s x z:=sq_nonneg _
private lemma zero63 {I:Obj} [HIdx I] (M:HMatrix I I ℝ):
  hmvec M (0:Arr I (fixed ℝ))=0:=by
 refine (Pin21.askM (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad start I) (idxFin (I:=I)))
  (idxDec (I:=I))) M) _).use ?_
 rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,M⟩
 letI:=fi
 letI:=de
 exact Matrix.mulVec_zero M
set_option maxHeartbeats 1350000 in
theorem markCost_zero (F:Shape) (s:(NSA.fixed ℝ)) (x:Packet E):
  markCost E F s x (marks x)= 0:=by
 have h:markLift E x (marks x)= 0:=by
  refine (ask (ad (ad (ad start rack) (job E)) x) _).use ?_
  rintro ⟨_,x⟩
  simp [torLift,ZMod.valMinAbs_zero]<;> rfl
 rw [markCost,h,smul_zero,massQuad]
 rw [zero63,hvnorm_zero,zero_pow (by decide:2≠0)]
def intent (F:Shape) (s:(NSA.fixed ℝ)):HChannel (Packet E):=
 hot (opack fun x=>opack (markCost E F s x))
def glow (s:(NSA.fixed ℝ)) (x:Packet E):Bits E:=
 opack fun b=>if s≤ tau (bitSlot b) then Igneous.bits x b else 0
theorem glow_val (s:(NSA.fixed ℝ)) (x:Packet E) (b:Bit):
  glow E s x b= if s≤ tau (bitSlot b) then Igneous.bits x b else 0:=by
 apply opack_apply
 refine legal_fun fun J _ h=>plot_ite ?_ ((legal_ieval_const (Igneous.bits x)).map h) (legal_auto _ J)
 refine legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) (legal_auto s J) ?_)
 refine Lift.plot_map₂ (fun a b:ℝ=>a-b) (Lift.plot_map (fun a:ℕ=>(a:ℝ)) ?_) (legal_auto _ J)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty J)
  (legal_auto _ J)) (legal_ifst.map h))
def beacon (F:Shape) (s:(NSA.fixed ℝ)):HChannel (Packet E):=
 HChannel.prod (intent E F s) (HChannel.delta (opack (glow E s)))
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
abbrev Pair (n:(NSA.fixed ℕ)):=(NSA.ProdObj (HZMod n) (HZMod n))
def radius {n:(NSA.fixed ℕ)} (z:Pair n):(NSA.fixed ℝ):=
 max |center (ifst z)| |center (isnd z)|
variable (E:EC.Env)
abbrev Room (i:Level):=Pair (sideN E i)
def Arm (i:Level):Obj:=
 (zn (zu (zu (zu Prog.empty (fun ρ=>Igneous.Rack) Igneous.rack) (fun ρ=>EC.Job E) (Igneous.job E)) (fun ρ=>Fin (Igneous.Rack.levels ρ.1.2)) i) (fun ρ=>AddEquiv (EC.Grid (Igneous.Rack.side ρ.1.1.2 ρ.1.2 ρ.2)) ((ZMod (Igneous.Rack.side ρ.1.1.2 ρ.1.2 ρ.2))× (ZMod (Igneous.Rack.side ρ.1.1.2 ρ.1.2 ρ.2)))))
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
set_option maxHeartbeats 1300000 in
def coord {E} {i:Level} (a:Arm E i) (x:Letter E i):
  Room E i:=by
 refine (im (ad (ad (ad (ad (ad start rack) (job E)) i) a) x) _).pick ?_
 rintro ⟨⟨_,a⟩,x⟩
 exact a x
variable (r:Row)
def rowSD (t s:(NSA.fixed ℝ)):(NSA.fixed ℝ):=
 hexp ((5*Igneous.W+s+noiseCut- hlog (rowPrice E r t))/ 2)
theorem rowSD_pos (t s:(NSA.fixed ℝ)):
 0< rowSD E r t s:=Log.pos _
theorem log_rowSD (t s:(NSA.fixed ℝ)):
 hlog (rowSD E r t s)=
  (5*Igneous.W+s+noiseCut- hlog (rowPrice E r t))/ 2:=Log.exp _
theorem rowSD_trial (t s:(NSA.fixed ℝ)):
  hlog (rowSD E r t s)=
   hlog (side E (rowLevel r))- (trialP E r t- s)/ 2:=by
 rw [log_rowSD,price_log,height_cast,bitMass,log_side,trialP]
 ring
set_option maxHeartbeats 950000 in
theorem rowSD_window {t s:(NSA.fixed ℝ)} (tame: |t| ≤ clockCap)
   (lo: -Igneous.W≤ s) (hi:s≤ 2*Igneous.W):
   expJ 5≤ rowSD E r t s∧
   rowSD E r t s* expJ 5≤ side E (rowLevel r):=by
 have p:=rowSD_pos E r t s
 have jp:12<J:=by
   have q:=Bnd.drop (smallNat 2 12) (Q_pos 200) (Q_large 200).2
   norm_num at q
   exact q
 have j:0<J^6:=pow_pos (Q_pos 200) _
 have b:12*J^6≤J^7:=by
   rw [show J^7=J^6*J from pow_succ _ 6,mul_comm (J^6)]
   exact mul_le_mul_of_nonneg_right jp.le j.le
 have w:0≤Igneous.W:=pow_nonneg (Q_pos 0).le _
 have n:0≤noiseCut:=pow_nonneg (Q_pos 0).le _
 constructor
 · rw [← Log.le (epJ _) p,log_expJ,log_rowSD]
   change J^6≤ _
   linarith only [lo,w,n,b,j,price_small E r tame]
 · have u:0<side E (rowLevel r):=by
    rw [side_eq]
    exact div_pos (master_pos E) (zero_lt_one.trans_le (cut_size E _).1)
   rw [← Log.le (mul_pos p (epJ _)) u,Log.mul p (epJ _),
    log_expJ,rowSD_trial,trialP]
   change hlog (side E (rowLevel r))- (hlog (visibleRate E r t)- 5* Igneous.W- noiseCut- s)/ 2+ J^6≤ _
   have a:Igneous.W≤J:=(((selfB U).power 1024).drop (Q_pos 200) (Q_gap (by decide:0<200))).le
   have aj:J≤J^6:=by simpa only [pow_one] using (pow_le_pow_right₀ (qlow 200) (by decide:1≤(6:ℕ)))
   have v:noiseCut≤Igneous.W:=pow_le_pow_right₀ (qlow 0) (by decide:10≤(1024:ℕ))
   linarith only [visible_log E r tame,hi,b,v,a,aj,j]
theorem rowSD_buffer (t s:(NSA.fixed ℝ)):
  rowSD E r t s^ 2* rowPrice E r t= markSD s^ 2* expU 9:=by
 have p:=rowPrice_pos E r t
 have a:0< rowSD E r t s^ 2* rowPrice E r t:=mul_pos (pow_pos (rowSD_pos ..) _) p
 have b:0< markSD s^ 2* expU 9:=mul_pos (pow_pos (markSD_pos _) _) (epU _)
 have e:hlog (rowSD E r t s^ 2* rowPrice E r t)
   = hlog (markSD s^ 2* expU 9):=by
  rw [Log.mul (pow_pos (rowSD_pos ..) _) p,Log.mul (pow_pos (markSD_pos _) _) (epU _),Log.sq,Log.sq,
   log_expU,log_rowSD,log_markSD]
  change _= _+ noiseCut
  ring
 exact le_antisymm ((Log.le a b).mp e.le) ((Log.le b a).mp e.ge)
variable (a:Arm E (rowLevel r))
def glimpse (x:Packet E):Room E (rowLevel r):=
 coord a (letter E (letters x) r)
private def sub63 {n:fixed ℕ} (u v:Pair n):Pair n:=by
 refine (im (ad (ad (ad start n) u) v) _).pick ?_
 rintro ⟨⟨_,u⟩,v⟩
 exact u-v
def shadow (x:Packet E) (y:Room E (rowLevel r)):Room E (rowLevel r):=
 sub63 y (glimpse E r a x)
def pairCost {n:(NSA.fixed ℕ)} (σ:(NSA.fixed ℝ)) (z:Pair n):(NSA.fixed ℝ):=
 (center (ifst z)/ σ)^2+ (center (isnd z)/ σ)^2
def rowCost (t s:(NSA.fixed ℝ)) (x:Packet E) (y:Room E (rowLevel r)):(NSA.fixed ℝ):=
 pairCost (rowSD E r t s) (shadow E r a x y)
def listener (t s:(NSA.fixed ℝ)):HChannel (Packet E):=
 hot (opack fun x=>opack (rowCost E r a t s x))
theorem rowCost_nn (t s:(NSA.fixed ℝ)) (x:Packet E) (y:Room E (rowLevel r)):
 0≤ rowCost E r a t s x y:=add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem rowCost_zero (t s:(NSA.fixed ℝ)) (x:Packet E):
  rowCost E r a t s x (glimpse E r a x)= 0:=by
 unfold rowCost shadow
 generalize glimpse E r a x=y
 generalize rowSD E r t s=h
 suffices ∀ {n:fixed ℕ} (u:Pair n),pairCost h (sub63 u u)=0 from this y
 intro n u
 refine (ask (ad (ad (ad start n) u) h) _).use ?_
 rintro ⟨⟨⟨_,n⟩,u⟩,h⟩
 simp [torLift,ZMod.valMinAbs_zero]
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- Declarations before the final theorem in OAI.NumberTheory.RankCircuits.Ramp.Rewrap
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
open Matrix
section Standard
variable {E:EC.Env} {r:Rack}
def relabel (u:EC.Job E) (p:r.Paint) (b:r.Bits E):Equiv.Perm (r.Marks u) where
 toFun y:=Rack.repaint p y b
 invFun y:=Rack.repaint p⁻¹ y b
 left_inv y:=by beta_reduce; rw [← Rack.repaint_mul,inv_mul_cancel,Rack.repaint_one]
 right_inv y:=by beta_reduce; rw [← Rack.repaint_mul,mul_inv_cancel,Rack.repaint_one]
private theorem covers_affine {u:EC.Job E} (B:GL r.Marker ℤ)
   (z z' a:r.Marks u) (e:z'= stir B.val z+ a)
   (er:r.Marker→ ℝ) (h: ∀ i,Covers (a i) (er i)):
   (∀ i,Covers (z' i)
    ((Frames.zm B.val*ᵥ (fun j=>torLift (z j))+ er) i))∧
   ∀ i,Covers (z i)
    ((Frames.zm (B⁻¹).val*ᵥ ((fun j=>torLift (z' j))- er)) i):=by
 constructor
 · rw [e]
   intro i
   exact (covers_stir B.val (fun j=>covers_lift (z j)) i).add (h i)
 · have d:z= stir (B⁻¹).val (z'-a):=by rw [e,add_sub_cancel_right,← stir_mul]; simp
   rw [d]
   exact covers_stir (B⁻¹).val (fun j=>(covers_lift (z' j)).sub (h j))
theorem covers_relabel {u:EC.Job E} (p:r.Paint)
   (x:r.Packet u) (b:r.Bits E) (y:r.Marks u):
   let z:=y- x.1
   let z':=relabel u p b y- (Rack.paintPacket u p x).1
   let er:=Frames.zm p.delta*ᵥ (fun j=>(b j).val- ((x.2.1 j).val:ℝ))
   (∀ i,Covers (z' i)
    ((Frames.zm p.bend.val*ᵥ (fun j=>torLift (z j))+ er) i))∧
   ∀ i,Covers (z i)
    ((Frames.zm (p.bend⁻¹).val*ᵥ ((fun j=>torLift (z' j))- er)) i):=by
 refine covers_affine p.bend _ _
   (stir p.delta ((fun j=>((b j).val:ZMod u.d))- fun j=>((x.2.1 j).val:ZMod u.d))) ?_ _
   (covers_stir _ ?_)
 · change Rack.repaint _ _ _- Rack.repaint _ _ _= _
   rw [Rack.repaint_eq,Rack.repaint_eq,map_sub,map_sub]
   abel
 · intro j
   exact Covers.sub ⟨(b j).val,by simp⟩ ⟨(x.2.1 j).val,by simp⟩
end Standard
variable (E:EC.Env) (g:Move) (b:Tile) (s:(NSA.fixed ℝ)) (x:Packet E)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option maxHeartbeats 850000 in
def decoded:(NSA.Arr (Bits E) (HPerm (Marks E))):=
 by
  refine (im (ad (ad (ad (ad start rack) (job E)) g) b) _).pick ?_
  rintro ⟨⟨⟨_,u⟩,g⟩,b⟩
  exact relabel u (g.paint b)
def missing:(NSA.Arr (Bit) ((NSA.fixed ℝ))):=
 opack fun j=>(HZMod.val (glow E s x j):(NSA.fixed ℝ))
  - HZMod.val (Igneous.bits x j)
def haze:MVec:=
 hmvec (hzm (moveDelta g b)) (missing E s x)
end OAI.NumberTheory.RankCircuits.Ramp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous VF ScaleSeq
open Freeze hiding pin
section
variable {s:Slot}
private lemma gs52:gS≤pin:=QS_strictMono.monotone (by decide:1000000≤30000000)
private lemma pu52:pin≤Camp.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
private lemma gu52:gS≤Camp.main.u:=gs52.trans pu52
private lemma pg52:pin≤Camp.main.G:=pu52.trans N36.camp
private lemma gg52:gS≤Camp.main.G:=gs52.trans pg52
private lemma mu52 (hs:s.Good gS):Camp.main.G.Mod s.mu:=(Slot.mu35 hs.1).mono gg52
private lemma mn52 (hs:s.Good gS):Camp.main.G.res s.mu≠ 0:=by
 have m:Camp.main.G.Mod s.mu⁻¹:=by
  rw [Slot.mu,mul_inv]
  exact (hs.2.1.mul hs.2.2).mono gg52
 have a:=Scale.res_mul (mu52 hs) m
 rw [mul_inv_cancel₀ s.mu_pos.ne',Scale.res_one] at a
 exact left_ne_zero_of_mul_eq_one a.symm
end
variable [PlaceAPI] {z:Archive}
variable {s l r:Slot} {c:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def crack (z:Archive) (hs:s.Good gS) (h:s.Halves c l r):
   (OAI.NumberTheory.RankCircuits.HX.Obj.Iso (z.main.X s) ((OAI.NumberTheory.RankCircuits.HX.Obj.prod (z.main.X l) (z.main.X r)))):=
 ⟨_,(z.main.fork (z.main.live (Slot.good37 hs gu52).1) h).bij⟩
set_option synthInstance.maxSize 2048 in
structure Silhouette (z:Archive) (A: ∀ s,(z.main.X s).Flag):Prop where
 legal:Legal A
 halves {s l r:Slot} {c:(fixed ℝ)} (hs:s.Good gS) (hl:l.Good gS) (hr:r.Good gS)
  (h:s.Halves c l r):
  Flag.Twins gS (crack z hs h) (A s) (A l) (A r)
namespace Silhouette
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
private theorem mulout {x y:Camp.main.G.R} (hs:s.Good gS)
  (e:x= y/ (z.main.X s).volumeUnit):
  Camp.main.G.res s.mu* x= y:=by
 rw [e, ← z.main.volumeUnit_X (Slot.good37 hs gu52)]
 exact mul_div_cancel₀ _ (z.main.X s).volumeUnit_pos.ne'
variable {A B: ∀ s,(z.main.X s).Flag} (x:Silhouette z A) (y:Silhouette z B)
variable {n:(fixed ℕ)} [Nonempty (HFin n)]
include x y
set_option synthInstance.maxSize 2048 in
theorem squared (hs:s.Good gS) (hn:gS.Mod n):
  (pec (Camp.main.G.res gS.v) ((A s).nd (B s)^2) (ravg (fun i:HFin n=> (A (s.sector i)).nd (B (s.sector i))^2))):=by
 have:=Scale.small_hFin hn
 have:=Scale.Small.testable gS (HFin n)
 refine Pools.mean (f:=fun s=> (A s).nd (B s)^2) ?_
  hn gg52 hs (legal_fun fun J _ j=>
   (Scale.legal_pow 2).map (((Flag.legal_nd.map (z.main.legal_X.map j)).app (x.legal.map j)).app (y.legal.map j)))
 intro a l r c h _ _ ha hl hr
 rw [mulout ha ((A a).nd_sq _),mulout hl ((A l).nd_sq _),mulout hr ((A r).nd_sq _)]
 exact (x.halves ha hl hr h).squared (y.halves ha hl hr h) gg52
set_option synthInstance.maxSize 2048 in
theorem d₁ (hs:s.Good gS) (hn:gS.Mod n):
  (pec (Camp.main.G.res gS.v) ((A s).nd₁ (B s)) (ravg (fun i:HFin n=> (A (s.sector i)).nd₁ (B (s.sector i))))):=by
 have:=Scale.small_hFin hn
 have:=Scale.Small.testable gS (HFin n)
 refine Pools.mean (f:=fun s=> (A s).nd₁ (B s)) ?_
  hn gg52 hs (legal_fun fun J _ j=>
   ((Flag.legal_nd₁.map (z.main.legal_X.map j)).app (x.legal.map j)).app (y.legal.map j))
 intro a l r c h _ _ ha hl hr
 rw [mulout ha ((A a).nd₁_eq _),mulout hl ((A l).nd₁_eq _),mulout hr ((A r).nd₁_eq _)]
 exact (x.halves ha hl hr h).taxicab (y.halves ha hl hr h)
set_option synthInstance.maxSize 2048 in
theorem tail_sq (hs:s.Good gS) (hn:gS.Mod n)
  (u:Camp.main.G.R) (m:gS.Mod u.val):
  (pec (Camp.main.G.res gS.v) ((A s).ntail (B s) u^2) (ravg (fun i:HFin n=> (A (s.sector i)).ntail (B (s.sector i)) u^2))):=by
 have:=Scale.small_hFin hn
 have:=Scale.Small.testable gS (HFin n)
 refine Pools.mean (f:=fun s=> (A s).ntail (B s) u^2) ?_
  hn gg52 hs (legal_fun fun J _ j=>
   (Scale.legal_pow 2).map ((((Flag.legal_ntail.map (z.main.legal_X.map j)).app (x.legal.map j)).app (y.legal.map j)).app (legal_auto u J)))
 intro a l r c h _ _ ha hl hr
 rw [mulout ha ((A a).ntail_sq _ _),mulout hl ((A l).ntail_sq _ _),mulout hr ((A r).ntail_sq _ _)]
 exact (x.halves ha hl hr h).tails (y.halves ha hl hr h) gg52 _ m
set_option synthInstance.maxSize 2048 in
omit y in
theorem move {f: ∀ s,(z.main.X s).Aut} (leg:Legal f)
  (across: ∀ {s t},Slot.Good gS s→ Slot.Good gS t→ t≤ s→
   (z.main.res s t).comp (f s).hom= (f t).comp (z.main.res s t)):
  Silhouette z (fun s=> f s• A s) where
 legal:=legal_fun fun _ _ j=>((Flag.legal_smul.map (z.main.legal_X.map j)).app (leg.map j)).app (x.legal.map j)
 halves hs hl hr h:=by
  refine (x.halves hs hl hr h).move ?_
  simp only [crack]
  apply Hom.ext; intro a
  simpa using And.intro (Hom.congr (across hs hl h.left) a) (Hom.congr (across hs hr h.right) a)
end Silhouette
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
theorem mu_halves (h:s.Halves c l r):l.mu+ r.mu= s.mu:=by
 have e (a:Slot):a.mu= a.t* (hlog a.b- hlog a.a):=by
  obtain ⟨j,D,h⟩:=exists_rep_hy a.I
  have k:a.ell=hlog a.b-hlog a.a:=((Lift.rep_map Band.ell h).eq_iff
   (ps (Lift.rep_map Real.log (Lift.rep_map Band.b h)) (Lift.rep_map Real.log (Lift.rep_map Band.a h)))).mpr
    (.of_forall fun i=>Band.ell_eq (D i))
  rw [Slot.mu,k]
 rw [e,e,e,h.la,h.lb,h.lt,h.ra,h.rb,h.rt]
 ring
set_option synthInstance.maxSize 2048 in
private theorem midPrecision {u v:Camp.main.G.R} (e:pec (Camp.main.G.res pin.v) u v):
  pec (Camp.main.G.res gS.v) u v:=by
 apply (C38.same gg52).mpr
 exact Scale.Tiny.mono (G:=pin) ((C38.same pg52).mp e) gs52
set_option synthInstance.maxSize 2048 in
private theorem span {u v:Camp.main.G.R} (hl:l.Good gS)
  (e:pec (Camp.main.G.res pin.v) (u/ Camp.main.G.res l.mu) v):
  pec (Camp.main.G.res gS.v) u (v* Camp.main.G.res l.mu):=by
 have a:=AlmostEq.mul_right (midPrecision e)
  (show Grow (Camp.main.G.res gS.v) (Camp.main.G.res l.mu) 1 from
   (C38.changeG gg52).mpr (B35.resMod gg52 (Slot.mu35 hl.1)))
 rwa [div_mul_cancel₀ _ (mn52 hl)] at a
end
set_option synthInstance.maxSize 2048 in
theorem silhouette_of_dawn {o:Output z} (d:Dawn o):Silhouette z o.Y:=by
 refine ⟨o.legalY,?_⟩
 intro s l r c hs hl hr h
 have m (u):(o.Y u).Fits gS:=(d.boxY u).fits (N36.mq (by decide:1100≤1000000))
 have js:s.Good pin:=Slot.good37 hs gs52
 have jl:l.Good pin:=Slot.good37 hl gs52
 have jr:r.Good pin:=Slot.good37 hr gs52
 apply Flag.Twins.forge gg52 (m _) (m _) (m _)
 · intro t
   rw [Iso.cut_move,Flag.cut_prod, ← d.res js jl h.left, ← d.res js jr h.right]
   simp only [crack]
   rw [Hom.image_le]
   intro _ x a
   rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod,Hom.mem_image,Hom.mem_image]
   exact ⟨⟨x,a,by simp⟩,⟨x,a,by simp⟩⟩
 · intro t
   have w:=AlmostEq.symm (AlmostEq.add (span hl (d.length jl js t)) (span hr (d.length jr js t)))
   rwa [← mul_add, ← Scale.res_add (mu52 hl) (mu52 hr),
    mu_halves h,div_mul_cancel₀ _ (mn52 hs)] at w
set_option synthInstance.maxSize 2048 in
theorem Cab.silhouette_lamp (F:Cab z) {p:HParam} (hp:NS p):
  Silhouette z (fun s=> F.lamp s p):=
 silhouette_of_dawn (F.dawn_ret hp)
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous VF ScaleSeq
open Freeze hiding pin
variable [PlaceAPI] {z:Archive}
set_option synthInstance.maxSize 2048 in
structure Projected (z:Archive) (f: ∀ s,(z.main.X s).Aut):Prop where
 legal:Legal f
 across {s t:Slot}:s.Good gS→ t.Good gS→ t≤ s→
  Pas.Across (z.main.res s t) (f s) (f t)
namespace Projected
variable {f: ∀ s,(z.main.X s).Aut}
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
theorem act (p:Projected z f) {A} (h:Silhouette z A):
  Silhouette z (fun s=> f s• A s):=
 h.move p.legal (fun hs ht e=> p.across hs ht e)
variable (F:Cab z)
set_option synthInstance.maxSize 2048 in
theorem mast (k):Projected z (fun s=> F.torch.mast s k) where
 legal:=legal_fun fun J _ j=>(F.torch.legal_mast.map j).app (legal_auto k J)
 across hs _ h:=(Pas.link_res z (z.main.live (Slot.good37 hs gu52).1) h).mast ..
set_option synthInstance.maxSize 2048 in
theorem gun (k):Projected z (fun s=> F.torch.gun s k) where
 legal:=legal_fun fun J _ j=>(F.torch.legal_gun.map j).app (legal_auto k J)
 across hs _ h:=(Pas.link_res z (z.main.live (Slot.good37 hs gu52).1) h).gun ..
set_option synthInstance.maxSize 2048 in
theorem swing {m} (x:Pas.HP z.Spect (HFin m)) (w):
  Projected z (fun s=> F.torch.swing s x w) where
 legal:=legal_fun fun J _ j=>(((F.torch.legal_swing.map j).app (legal_auto m J)).app (legal_auto x J)).app (legal_auto w J)
 across hs _ h:=(Pas.link_res z (z.main.live (Slot.good37 hs gu52).1) h).swing ..
set_option synthInstance.maxSize 2048 in
theorem glide (w):Projected z (fun s=> F.glide s w):=
 swing ..
end Projected
set_option synthInstance.maxSize 2048 in
theorem Cab.project_move (F:Cab z) {p:HParam} (hp:NS p) (w):
  Silhouette z (fun s=> F.move s w p):=
 (Projected.glide F w).act (F.silhouette_lamp hp)
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous Harp Growth ScaleSeq
set_option synthInstance.maxSize 2048 in
def pulseTime:(fixed ℝ):=hexp 3
set_option synthInstance.maxSize 2048 in
theorem pulseTime_std:pulseTime= std (Real.exp 3):=by
 rw [pulseTime,Cash.L.HRules.stdExp,std_ofNat]
set_option synthInstance.maxSize 2048 in
theorem pulseTime_bounds:1≤ pulseTime∧ (Grow 2 pulseTime 1):=by
 rw [pulseTime_std]
 constructor
 · rw [←std_one,std_le]; exact Real.one_le_exp (by norm_num)
 exact grow_std _
set_option synthInstance.maxSize 2048 in
def adjust (c:(fixed ℝ)):(fixed ℝ):=max 0 (min c burnCap)
set_option synthInstance.maxSize 2048 in
theorem adjust_mod (c):gS.Mod (adjust c):=by
 exact B35.down (VF.N36.mq (by decide:250≤1000000)) (le_max_left _ _)
  (max_le (Q_pos _).le (min_le_right _ _))
namespace BurnOK
variable {c:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem adjust_eq (h:BurnOK c):adjust c= c:=by
 rw [adjust,min_eq_left h.2,max_eq_right]
 exact le_trans (inv_pos.mpr (Q_pos _)).le h.1
set_option synthInstance.maxSize 2048 in
theorem mod_g (h:BurnOK c):gS.Mod c:=by rw [← h.adjust_eq]; exact adjust_mod _
set_option synthInstance.maxSize 2048 in
theorem pos (h:BurnOK c):0< topS.res c:=by
 have a:topS.Mod burnCap:=VF.N36.mq (by decide:250≤1260000)
 have b:topS.Mod burnCap⁻¹:=B35.unit _ (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (qlow _))
 have d:0≤topS.res burnCap⁻¹:=by
  rw [←topS.res_zero,Scale.res_le_iff topS.mod_zero b]
  exact .of_le (inv_pos.mpr (Q_pos _)).le
 have e:topS.res burnCap⁻¹≠ 0:=by
  intro f
  have g:=Scale.res_mul b a
  rw [inv_mul_cancel₀ (Q_pos _).ne',Scale.res_one,f,zero_mul] at g
  exact one_ne_zero g
 exact lt_of_lt_of_le (lt_of_le_of_ne d (Ne.symm e))
  ((Scale.res_le_iff b (h.mod_g.mono (QS_strictMono.monotone (by decide:1000000≤1260000)))).mpr (.of_le h.1))
end BurnOK
variable (f:Fuel) (E:EC.Env)
set_option synthInstance.maxSize 2048 in
def Fuel.fire:Score E:=f.total (ign E)
set_option synthInstance.maxSize 2048 in
def Fuel.mock:Score E:=f.total (proxy E)
set_option synthInstance.maxSize 2048 in
private lemma total34 (g:Row→Hy ℝ→Score E) (hg:Legal g):
  Legal (fun f:Fuel=>f.total g):=by
 have a:Legal (fun i t j u=>g i t+g j u):=by
  refine legal_fun fun _ _ i=>plot_fun fun _ r _ t=>plot_fun fun _ s _ j=>plot_fun fun _ l _ u=>?_
  have w:=((hg.map (i.reindex r)).app t).reindex s
  exact (Score.legal_add.map (w.reindex l)).app ((hg.map (j.reindex l)).app u)
 exact legal_fun fun _ _ f=>((Fuel.legal_fold.map f).app hg.plot).app a.plot
set_option synthInstance.maxSize 2048 in
theorem Fuel.legal_fire:Legal (fun f:Fuel=> f.fire E):=total34 E _ (legal_ign E)
set_option synthInstance.maxSize 2048 in
theorem Fuel.legal_mock:Legal (fun f:Fuel=> f.mock E):=total34 E _ (legal_proxy E)
set_option synthInstance.maxSize 2048 in
theorem Fuel.total_uses (P:Note E→ Prop) (g:Row→ (fixed ℝ)→ Score E)
   (h: ∀ r t,f.Has r t→ (g r t).Uses P):(f.total g).Uses P:=by
 cases f using Fuel.cases
 · rw [total_one]; exact h _ _ (by simp)
 rw [total_pair]; exact (h _ _ (by simp)).add (h _ _ (by simp))
set_option synthInstance.maxSize 2048 in
theorem Fuel.fire_uses:
  (f.fire E).Uses (fun i=> ∃ r,f.Uses r∧ SingleRow r i):=
 f.total_uses E _ _ (fun r t h=>
  (uses_ign E r t).mono fun _ s=> ⟨r,h.uses,s⟩)
set_option synthInstance.maxSize 2048 in
theorem Fuel.mock_uses:
  (f.mock E).Uses (fun i=> ∃ r,f.Uses r∧ SingleRow r i):=
 f.total_uses E _ _ (fun r t h=>
  (uses_proxy E r t).mono fun _ s=> ⟨r,h.uses,s⟩)
private lemma pulse34:gS.Mod pulseTime:=Grow.weaken pulseTime_bounds.2
namespace Tag
set_option synthInstance.maxSize 2048 in
def score (d:Tag) (E:EC.Env):Score E:=
 d.fold 0
  (fun p c=> (p.fire E).scale (adjust c) (adjust_mod _))
  (fun r t j=> (flash E r t j).scale pulseTime pulse34)
set_option synthInstance.maxSize 2048 in
theorem legal_score:Legal (fun d:Tag=> d.score E):=by
 have a:Legal (fun (p:Fuel) (c:Hy ℝ)=>(p.fire E).scale (adjust c) (adjust_mod _)):=by
  refine legal_fun fun _ _ p=>plot_fun fun I u c h=>?_
  have q:Plot (fun i=>adjust (c i)):=by
   exact PV.hi (legal_auto 0 I) (PV.lo h (legal_auto burnCap I))
  exact ((Score.legal_scale.map q).app ((Fuel.legal_fire E).map (p.reindex u))).app (plot_proof _)
 have b:Legal (fun r t j=>(flash E r t j).scale pulseTime pulse34):=by
  refine legal_fun fun _ _ r=>plot_fun fun _ v _ t=>plot_fun fun I u _ j=>?_
  have f:=((((legal_flash E).map (r.reindex v)).app t).reindex u).app j
  exact ((Score.legal_scale.map (legal_auto pulseTime I)).app f).app (plot_proof _)
 exact legal_fun fun I _ d=>(((legal_fold.map d).app (legal_auto (0:Score E) I)).app a.plot).app b.plot
set_option synthInstance.maxSize 2048 in
theorem score_idle:idle.score E= 0:=fold_idle ..
set_option synthInstance.maxSize 2048 in
theorem score_burn (c):(burn f c).score E= (f.fire E).scale (adjust c) (adjust_mod _):=
 fold_burn ..
set_option synthInstance.maxSize 2048 in
theorem score_burn_of_ok {c} (h:BurnOK c):
  (burn f c).score E= (f.fire E).scale c h.mod_g:=by
 simp only [score_burn,h.adjust_eq]
set_option synthInstance.maxSize 2048 in
theorem score_pulse (r t i):
  (pulse r t i).score E= (flash E r t i).scale pulseTime pulse34:=
 fold_pulse ..
set_option synthInstance.maxSize 2048 in
theorem score_uses (d:Tag):
  (d.score E).Uses (fun i=> ∃ r,d.Uses r∧ SingleRow r i):=by
 cases d using Tag.cases with
 | idle=> rw [score_idle]; exact .zero
 | burn p c=>
  rw [score_burn]
  apply Score.Uses.scale
  simpa only [uses_burn] using p.fire_uses E
 | pulse r t j=>
  rw [score_pulse]
  apply Score.Uses.scale
  exact (uses_flash E r t j).mono fun i s=> ⟨r,by simp,s⟩
end Tag
set_option synthInstance.maxSize 2048 in
example:Legal (fun f:Fuel=> (Tag.burn f 1).score E):=by
 simp only [Tag.score_burn]
 exact legal_fun fun I _ f=>((Score.legal_scale.map (legal_auto (adjust 1) I)).app
  ((Fuel.legal_fire E).map f)).app (plot_proof _)
end OAI.NumberTheory.RankCircuits.Hearth
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Harp Growth ScaleSeq Hearth Arena
section band
variable {G:Scale} {A:Arena G} {E:EC.Env} {V:A.Obj}
variable (D:Instrument E V) {b} (a:Audible G b)
set_option synthInstance.maxSize 2048 in
theorem band_total (f:Fuel) (g):
  D.band a (f.total g)= f.total (fun r t=> D.band a (g r t)):=by
 cases f using Fuel.cases<;> simp [band_add]
set_option synthInstance.maxSize 2048 in
theorem band_total_apply (f:Fuel) (g) (X):
  D.band a (f.total g) X= f.total (fun r t=> D.band a (g r t) X):=by
 cases f using Fuel.cases<;> simp [band_add,Loss.add_apply]
end band
variable {A:Arena topS} {E:EC.Env} {V:A.Obj}
variable (D:Instrument E V)
set_option synthInstance.maxSize 2048 in
def fire (f:Fuel):=D.dense (f.fire E)
set_option synthInstance.maxSize 2048 in
def rate (f:Fuel):=D.dense (f.total (j E))
set_option synthInstance.maxSize 2048 in
def penalty (f:Fuel):=D.dense (f.total (fun r _=> pen E r))
set_option synthInstance.maxSize 2048 in
def cost (d:Tag):=D.dense (d.score E)
set_option synthInstance.maxSize 2048 in
theorem legal_fire:Legal (@fire A E V):=by
 refine legal_fun fun _ _ d=>plot_fun fun I r _ f=>?_
 exact (legal_loss.map (d.reindex r)).app ((Score.legal_raw.map ((Fuel.legal_fire E).map f)).app (legal_auto 0 I))
set_option synthInstance.maxSize 2048 in
theorem legal_rate:Legal (@rate A E V):=by
 refine legal_fun fun _ _ d=>plot_fun fun I r _ f=>?_
 exact (legal_loss.map (d.reindex r)).app ((Score.legal_raw.map ((total34 E _ (legal_j E)).map f)).app (legal_auto 0 I))
set_option synthInstance.maxSize 2048 in
theorem legal_penalty:Legal (@penalty A E V):=by
 have h:Legal (fun r (_:Hy ℝ)=>pen E r):=legal_fun fun _ _ r=>plot_fun fun _ l _ _=>(legal_pen E).map (r.reindex l)
 refine legal_fun fun _ _ d=>plot_fun fun I r _ f=>?_
 exact (legal_loss.map (d.reindex r)).app ((Score.legal_raw.map ((total34 E (fun r _=>pen E r) h).map f)).app (legal_auto 0 I))
set_option synthInstance.maxSize 2048 in
theorem legal_cost:Legal (@cost A E V):=by
 refine legal_fun fun _ _ d=>plot_fun fun I r _ f=>?_
 exact (legal_loss.map (d.reindex r)).app ((Score.legal_raw.map ((Tag.legal_score E).map f)).app (legal_auto 0 I))
variable (r:Row) (t:(fixed ℝ)) (s:Row) (u:(fixed ℝ))
set_option synthInstance.maxSize 2048 in
theorem fire_one:
  D.fire (.one r t)= D.dense (ign E r t):=by
 simp [fire,Fuel.fire,dense]
set_option synthInstance.maxSize 2048 in
theorem fire_pair:
  D.fire (.pair r t s u)= D.dense (ign E r t)+ D.dense (ign E s u):=by
 simp [fire,Fuel.fire,dense,band_add]
set_option synthInstance.maxSize 2048 in
theorem rate_one:
  D.rate (.one r t)= D.dense (j E r t):=by
 simp [rate,dense]
set_option synthInstance.maxSize 2048 in
theorem rate_pair:
  D.rate (.pair r t s u)= D.dense (j E r t)+ D.dense (j E s u):=by
 simp [rate,dense,band_add]
set_option synthInstance.maxSize 2048 in
theorem penalty_one:
  D.penalty (.one r t)= D.dense (pen E r):=by
 simp [penalty,dense]
set_option synthInstance.maxSize 2048 in
theorem penalty_pair:
  D.penalty (.pair r t s u)= D.dense (pen E r)+ D.dense (pen E s):=by
 simp [penalty,dense,band_add]
set_option synthInstance.maxSize 2048 in
theorem fire_apply (f:Fuel) (X):D.fire f X= D.rate f X+ D.penalty f X:=by
 cases f using Fuel.cases<;> simp [fire_one,fire_pair,rate_one,rate_pair,penalty_one,penalty_pair,ign,dense,band_add,Loss.add_apply]
 ring
set_option synthInstance.maxSize 2048 in
theorem rate_apply (f:Fuel) (X):
  D.rate f X= f.total (fun i a=> D.dense (j E i a) X):=
 D.band_total_apply ..
set_option synthInstance.maxSize 2048 in
@[simp] theorem penalty_shift (f:Fuel) (a):
 D.penalty (f.shift a)= D.penalty f:=by cases f using Fuel.cases<;> simp [penalty_one,penalty_pair]
set_option synthInstance.maxSize 2048 in
@[simp] theorem cost_idle:D.cost .idle= 0:=by simp [cost,dense,Tag.score_idle]
set_option synthInstance.maxSize 2048 in
theorem cost_burn (f) {c} (h:BurnOK c):
  D.cost (.burn f c)= topS.res c• D.fire f:=by
 rw [cost,Tag.score_burn_of_ok _ _ h]; exact D.band_scale ..
set_option synthInstance.maxSize 2048 in
theorem cost_burn_apply (f) {c} (h:BurnOK c) (X):
  D.cost (.burn f c) X= topS.res c* D.fire f X:=by
 rw [D.cost_burn _ h,Loss.smul_apply,max_eq_left h.pos.le]
set_option synthInstance.maxSize 2048 in
@[simp] theorem cost_burn_one (f):D.cost (.burn f 1)= D.fire f:=by
 apply Loss.ext;intro X; rw [D.cost_burn_apply _ burnOK_one,Scale.res_one,one_mul]
set_option synthInstance.maxSize 2048 in
theorem cost_pulse (i):
  D.cost (.pulse r t i)= topS.res pulseTime• D.dense (flash E r t i):=by
 rw [cost,Tag.score_pulse]; exact D.band_scale ..
end OAI.NumberTheory.RankCircuits.Harp.Instrument
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo
variable {A:Arena topS} {E:EC.Env} {V:A.Obj} [A.BoxCompact]
variable (D:Instrument E V)
set_option synthInstance.maxSize 2048 in
def Play (p:Permit):Rule V.Pt:=
 fun w X Y=> ∃ d,p.Allows d∧ Y= (D.cost d).prox w X
set_option synthInstance.maxSize 2048 in
def Trail (p:Permit) (S Y:V.Pt):Prop:=
 ∃ c:(fixed ℝ),(pinMuch 2 c (Q 460))∧ Reach (D.Play p) S c Y
set_option synthInstance.maxSize 2048 in
structure Charged (p:Permit) (S:V.Pt) (d:Tag)
  (w:Weights) (X:Pin→ V.Pt) (Y:V.Pt):Prop where
 allows:p.Allows d
 input (i):D.Trail p S (X i)
 eq:Y= (D.cost d).prox w X
set_option synthInstance.maxSize 2048 in
def Fired (p:Permit) (S:V.Pt) (d:Tag) (Y:V.Pt):Prop:=
 ∃ w X,D.Charged p S d w X Y
variable {D} {p q:Permit} {d:Tag} {w:Weights} {S Y Z:V.Pt} {X:Pin→ V.Pt}
set_option synthInstance.maxSize 2048 in
private lemma ma34 {x y:Hy ℝ} (h:pinMuch 2 x (Q 460)) (j:pinMuch 2 y (Q 460)):
 pinMuch 2 (max x y) (Q 460):=by rcases le_total x y with a|a; rw [max_eq_right a]; exact j; rw [max_eq_left a]; exact h
private lemma mt34:topS.Mod (Q 460):=VF.N36.mq (by decide:460≤1260000)
theorem Trail.self (D:Instrument E V) (p S):D.Trail p S S:=
 ⟨0,Grow.trans_much (Grow.zero _) (Q_large 460).2,.self ..⟩
set_option synthInstance.maxSize 2048 in
theorem Trail.trans (h:D.Trail p S Y) (h' :D.Trail p Y Z):D.Trail p S Z:=by
 obtain ⟨a,ma,ha⟩:=h
 obtain ⟨b,mb,hb⟩:=h'
 exact ⟨a+b,pinMuch.add ma mb,ha.trans hb⟩
set_option synthInstance.maxSize 2048 in
theorem Trail.mono (h:D.Trail p S Y) (e:p≤ q):D.Trail q S Y:=by
 obtain ⟨c,m,h⟩:=h
 refine ⟨c,m,h.weaken ?_⟩
 rintro _ _ _ ⟨d,a,r⟩; exact ⟨d,a.mono e,r⟩
set_option synthInstance.maxSize 2048 in
theorem Charged.output (h:D.Charged p S d w X Y):D.Trail p S Y:=by
 obtain ⟨a,ma,ha⟩:=h.input .a
 obtain ⟨b,mb,hb⟩:=h.input .b
 obtain ⟨c,mc,hc⟩:=h.input .c
 refine ⟨max a (max b c)+1,pinMuch.add (ma34 ma (ma34 mb mc)) (Q_large 460).2,Reach.gate (w:=w) (u:=X) ?_ ⟨d,h.allows,h.eq⟩⟩
 intro i; cases i
 · exact ha.mono (by grind)
 · exact hb.mono (by grind)
 · exact hc.mono (by grind)
set_option synthInstance.maxSize 2048 in
theorem Trail.prox (w:Weights) (ha:p.Allows d) (h: ∀ i,D.Trail p S (X i)):
  D.Trail p S ((D.cost d).prox w X):=
 Charged.output ⟨ha,h,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Charged.ok (h:D.Charged p S d w X Y):d.OK:=h.allows.ok
set_option synthInstance.maxSize 2048 in
theorem Charged.gap (h:D.Charged p S d w X Y) (Z):
  D.cost d Y+ fid w X Y+ Y.d Z^ 2/2≤ D.cost d Z+ fid w X Z:=by
 rw [h.eq]; exact Loss.gap ..
set_option synthInstance.maxSize 2048 in
theorem Charged.mono (h:D.Charged p S d w X Y) (e:p≤ q):
   D.Charged q S d w X Y:=
 ⟨h.allows.mono e,fun i=> (h.input i).mono e,h.eq⟩
set_option synthInstance.maxSize 2048 in
theorem Charged.fired (h:D.Charged p S d w X Y):D.Fired p S d Y:=
 ⟨w,X,h⟩
set_option synthInstance.maxSize 2048 in
theorem Fired.output (h:D.Fired p S d Y):D.Trail p S Y:=by
 obtain ⟨_,_,h⟩:=h; exact h.output
set_option synthInstance.maxSize 2048 in
theorem Fired.allows (h:D.Fired p S d Y):p.Allows d:=by
 obtain ⟨_,_,h⟩:=h; exact h.allows
set_option synthInstance.maxSize 2048 in
theorem Fired.ok (h:D.Fired p S d Y):d.OK:=h.allows.ok
set_option synthInstance.maxSize 2048 in
theorem Fired.mono (h:D.Fired p S d Y) (e:p≤ q):D.Fired q S d Y:=by
 obtain ⟨_,_,h⟩:=h; exact (h.mono e).fired
namespace Trail
set_option synthInstance.maxSize 2048 in
theorem bound {g:Scale} (h:D.Trail p S Y) (m:g.Mod (Q 460))
  (f:V.Pt→ g.R) (lf:Legal (fun Z:Subtype (D.Trail p S)=> f Z.val))
  {ε:g.R} (he:0≤ ε)
  (step: ∀ d w X Z,D.Charged p S d w X Z→
    f Z≤ w.E (fun i=> f (X i))+ ε):
  f Y≤ f S+ g.res (Q 460)* ε:=by
 have sub:Subharmonic (D.Play p) (D.Trail p S) f ε:=by
  refine ⟨lf,he,?_⟩
  rintro w X Z hX _ ⟨d,a,e⟩
  exact step d w X Z ⟨a,hX,e⟩
 obtain ⟨c,pay,h⟩:=h
 have u:c≤Q 460:=le_of_abs_le ((pinMuch.abs_lt pay).le.trans (abs_of_pos (Q_pos _)).le)
 have v:=Scale.Mod.of_between m h.nonneg u
 have b:=h.bound v
  (sub.restrict fun _ hz=> ⟨c,pay,hz⟩)
 exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((Scale.res_le_iff v m).mpr (AlmostLE.of_le u)) he))
set_option synthInstance.maxSize 2048 in
theorem principle {g:Scale} (h:D.Trail p S Y) (m:g.Mod (Q 460))
  (f:V.Pt→ g.R) (lf:Legal (fun Z:Subtype (D.Trail p S)=> f Z.val))
  (step: ∀ d w X Z,D.Charged p S d w X Z→
   f Z≤ w.E (fun i=> f (X i))):
  f Y≤ f S:=by
 simpa only [mul_zero,add_zero] using
  h.bound m f lf (ε:=0) le_rfl (by simpa)
set_option synthInstance.maxSize 2048 in
theorem box (h:D.Trail p S Y) {b} (hb:S.box b):Y.box b:=by
 have l:=h.principle mt34 (fun Z=> (V.const (-b)).owe Z 0) (legal_fun fun I _ x=>
  (((Pt.legal_owe.map (legal_auto V I)).app (legal_auto (V.const (-b)) I)).app x).app (legal_auto (0:topS.R) I))
  (by
   intro d w X Z hz
   rw [hz.eq]
   simpa using ((D.cost d).stable w).owe (fun _=> V.const (-b)) X 0)
 have r:=h.principle mt34 (fun Z=> Z.owe (V.const b) 0) (legal_fun fun I _ x=>
  (((Pt.legal_owe.map (legal_auto V I)).app x).app (legal_auto (V.const b) I)).app (legal_auto (0:topS.R) I))
  (by
   intro d w X Z hz
   rw [hz.eq]
   simpa using ((D.cost d).stable w).owe X (fun _=> V.const b) 0)
 have e (X Z:V.Pt):X.owe Z 0≤ 0↔ X≤ Z:=by
  rw [(X.owe_nonneg Z 0).ge_iff_eq,eq_comm,Pt.owe_eq_zero,Pt.shift_zero]
 exact ⟨(e ..).mp (l.trans ((e ..).mpr hb.1)),(e ..).mp (r.trans ((e ..).mpr hb.2))⟩
set_option synthInstance.maxSize 2048 in
theorem d_to (h:D.Trail p S Y) (zero: ∀ d,p.Allows d→ D.cost d Z= 0):
  Y.d Z≤ S.d Z:=by
 refine h.principle mt34 (fun X=> X.d Z) (legal_fun fun I _ x=>
  ((Pt.legal_d.map (legal_auto V I)).app x).app (legal_auto Z I)) ?_
 intro d w X U hu; rw [hu.eq]
 have e:(D.cost d).prox w (fun _=> Z)= Z:=by
  apply Loss.prox_eq
  generalize (D.cost d).prox .. = M
  rw [zero d hu.allows]
  unfold fid; rw [Weights.E_const,Weights.E_const,Pt.d_self]
  nlinarith [(D.cost d).nonneg M]
 simpa only [e] using ((D.cost d).stable w).d X (fun _=> Z)
set_option synthInstance.maxSize 2048 in
theorem d_aut (h:D.Trail p S Y) (i:V.Aut)
  (e: ∀ d,p.Allows d→ ∀ X,D.cost d (i X)= D.cost d X):
  Y.d (i Y)≤ S.d (i S):=by
 refine h.principle mt34 (fun X=> X.d (i X)) (legal_fun fun I _ x=>
  ((Pt.legal_d.map (legal_auto V I)).app x).app (i.legal_to.map x)) ?_
 intro d w X Z hz; rw [hz.eq,Loss.commute (e:=e d hz.allows)]
 exact ((D.cost d).stable w).d _ _
set_option synthInstance.maxSize 2048 in
theorem aut (h:D.Trail p S Y) (i:V.Aut)
  (e: ∀ d,p.Allows d→ ∀ X,D.cost d (i X)= D.cost d X)
  (s:i S= S):i Y= Y:=by
 have b:=h.d_aut i e
 rw [s,Pt.d_self] at b
 exact ((Pt.d_eq_zero ..).mp (b.antisymm (Pt.d_nonneg ..))).symm
set_option synthInstance.maxSize 2048 in
theorem pair (h:D.Trail p S Y)
  (zero: ∀ d,p.Allows d→ ∀ t:topS.R,D.cost d (t• Z)= 0):
  S.pair Z≤ Y.pair Z:=by
 by_contra! e
 obtain ⟨t,ht,g⟩: ∃ t:topS.R,0≤ t∧ S.norm^2< t* (S.pair Z- Y.pair Z):=by
  exact ⟨(1+S.norm^2)/(S.pair Z- Y.pair Z),div_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sub_pos.mpr e).le,by rw [div_mul_cancel₀ _ (sub_pos.mpr e).ne']; exact lt_one_add _⟩
 have b:=pow_le_pow_left₀ (Pt.d_nonneg ..) (h.d_to (fun d a=> zero d a t)) 2
 simp only [Pt.d_sq,Pt.pair_smul,max_eq_left ht] at b
 nlinarith
set_option synthInstance.maxSize 2048 in
theorem seg_res (h:D.Trail p S Y) (h' :D.Trail p S Z)
  {a} (ha:0≤ a∧ a≤ 1):D.Trail p S (Y.seg Z (topS.res a)):=by
 have t:=Trail.prox (Weights.two a ha) p.allows_idle (X:=triple Y Z Y)
  (fun i=> by cases i; exact h; exact h'; exact h)
 rw [D.cost_idle,Loss.zero_two] at t
 exact t
set_option synthInstance.maxSize 2048 in
theorem seg (h:D.Trail p S Y) (h' :D.Trail p S Z)
  {a} (ha:0≤ a∧ a≤ 1):D.Trail p S (Y.seg Z a):=by
 have e:topS.res (min (max a.val 0) 1)= a:=by
  rw [Scale.res_min (a.mod.max topS.mod_zero) topS.mod_one,Scale.res_max a.mod topS.mod_zero]
  simp [max_eq_left ha.1,min_eq_left ha.2]
 rw [← e]; exact h.seg_res h' (by constructor<;> grind)
end Trail
end OAI.NumberTheory.RankCircuits.Harp.Instrument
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
open Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable {X Y Z T:V.Flag}
private lemma down53 {x y:G.R} (p:0≤x) (q:x≤y):Grow 2 x y:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (q.trans (le_abs_self _)))
private lemma abs53 {x y:G.R} (q:|x|≤y):Grow 2 x y:=
 Grow.of_abs_le (q.trans (le_abs_self _))
def Unison (X Y:V.Flag):=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.nd Y) (1)
def Audible (X Y:V.Flag):=Grow (2) (X.nd Y) (1)
lemma Unison.audible (h:Unison X Y):Audible X Y:=Much.grow h
lemma tail_le {a:(fixed ℝ)} {m:G.Mod a} (h:X≤Y.shift a m):
  X.ntail Y 0≤ |G.res a|:=by
 have l:=Pt.tail_mono _ _ _ _ (Flag.unitPt_mono h) (le_refl Y.unitPt) (le_refl (0:G.R))
 refine l.trans ((Flag.ntail_le_nd ..).trans ?_)
 simpa only [Flag.shift_zero,Scale.res_zero,sub_zero] using nd_translate Y m G.mod_zero
lemma tail_zero {a:(fixed ℝ)} (m:G.Mod a) (h:X.Nudged Y a):
  X.ntail Y (-G.res a)=0:=by
 have p:X.shift (-a) m.neg≤Y.shift 0 G.mod_zero:=by simpa using h.shift_le m
 have l:=tail_le p
 rw [Flag.ntail_shift,zero_add,Scale.res_neg,Scale.res_zero,abs_zero] at l
 exact le_antisymm l (X.ntail_nonneg ..)
lemma audible {a} (h:X.Nudged Y a) (b:Grow (2) (a) (1):=by grind):
  Audible X Y:=by
 exact (h.close b).nd
lemma nd_add (X Y Z T:V.Flag):(X+Z).nd (Y+T)≤X.nd Y+Z.nd T:=by
 rw [Flag.nd,Flag.unitPt_add,Flag.unitPt_add]
 exact Pt.d_add ..
lemma nd_seg (X Z Y T:V.Flag) {p:(fixed ℝ)} (hp:0≤p∧p≤1):
  (X.seg Z p).nd (Y.seg T p)≤X.nd Y+Z.nd T:=by
 have m:G.Mod p:=B35.down G.mod_one hp.1 hp.2
 have q:=B35.nonneg m hp.1
 have l:G.res p≤1:=by
  simpa only [Scale.res_one] using (Scale.res_le_iff m G.mod_one).mpr (AlmostLE.of_le hp.2)
 rw [Flag.nd,Flag.unitPt_seg _ _ m,Flag.unitPt_seg _ _ m]
 apply (Pt.d_seg_diag _ _ _ _ q l).trans
 exact add_le_add (mul_le_of_le_one_left (Pt.d_nonneg ..) (sub_le_self _ q))
  (mul_le_of_le_one_left (Pt.d_nonneg ..) l)
namespace Unison
lemma refl (X:V.Flag):Unison X X:=by unfold Unison; rw [Flag.nd_self]; exact fun j=>one_ne_zero (Grow.eq_zero j)
lemma symm (h:Unison X Y):Unison Y X:=by unfold Unison; rwa [Y.nd_comm]
lemma trans (h:Unison X Y) (k:Unison Y Z):Unison X Z:=by
 exact Grow.trans_much (down53 (X.nd_nonneg Z) (X.nd_triangle Y Z)) (Much.add h k)
lemma move (h:Unison X Y) (i:(OAI.NumberTheory.RankCircuits.HX.Obj.Iso V W)):Unison (i.move X) (i.move Y):=by
 unfold Unison; rwa [i.nd_move]
lemma shift (h:Unison X Y) (a:(fixed ℝ)) (m:G.Mod a:=by grind):
  Unison (X.shift a m) (Y.shift a m):=by
 unfold Unison Flag.nd
 rw [Flag.unitPt_shift,Flag.unitPt_shift,Pt.d_shift_shift]
 exact h
lemma add (h:Unison X Y) (k:Unison Z T):Unison (X+Z) (Y+T):=by
 exact Grow.trans_much (down53 (Flag.nd_nonneg ..) (nd_add X Y Z T)) (Much.add h k)
lemma seg (h:Unison X Y) (k:Unison Z T) {p:(fixed ℝ)} (hp:0≤p∧p≤1):
  Unison (X.seg Z p) (Y.seg T p):=by
 exact Grow.trans_much (down53 (Flag.nd_nonneg ..) (nd_seg X Z Y T hp)) (Much.add h k)
end Unison
namespace Audible
lemma refl (X:V.Flag):Audible X X:=by unfold Audible; rw [Flag.nd_self]; exact Grow.zero _
lemma symm (h:Audible X Y):Audible Y X:=by unfold Audible; rwa [Y.nd_comm]
lemma trans (h:Audible X Y) (k:Audible Y Z):Audible X Z:=by
 exact Grow.trans (down53 (X.nd_nonneg Z) (X.nd_triangle Y Z)) (Grow.add h k)
lemma move (h:Audible X Y) (i:(OAI.NumberTheory.RankCircuits.HX.Obj.Iso V W)):Audible (i.move X) (i.move Y):=by
 unfold Audible; rwa [i.nd_move]
lemma shift (h:Audible X Y) (a:(fixed ℝ)) (m:G.Mod a:=by grind):
  Audible (X.shift a m) (Y.shift a m):=by
 unfold Audible Flag.nd
 rw [Flag.unitPt_shift,Flag.unitPt_shift,Pt.d_shift_shift]
 exact h
lemma add (h:Audible X Y) (k:Audible Z T):Audible (X+Z) (Y+T):=by
 exact Grow.trans (down53 (Flag.nd_nonneg ..) (nd_add X Y Z T)) (Grow.add h k)
lemma seg (h:Audible X Y) (k:Audible Z T) {p:(fixed ℝ)} (hp:0≤p∧p≤1):
  Audible (X.seg Z p) (Y.seg T p):=by
 exact Grow.trans (down53 (Flag.nd_nonneg ..) (nd_seg X Z Y T hp)) (Grow.add h k)
end Audible
namespace Unison
variable (h:Unison X Y) (k:Unison Z T)
include h
lemma ntr:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.ntr) (Y.ntr):=by
 exact Grow.trans_much (abs53 ((X.abs_ntr_sub_le_nd₁ Y).trans (X.nd₁_le_nd Y))) h
include k
lemma nd:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.nd Z) (Y.nd T):=by exact Grow.trans_much (abs53 (X.abs_nd_sub_pair Y Z T)) (Much.add h k)
lemma sq (a:Audible Y T):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.nd Z^2) (Y.nd T^2):=by
 have m:=AlmostEq.symm (h.nd k)
 rw [pow_two,pow_two]
 exact AlmostEq.symm (AlmostEq.mul m m a a)
lemma nowe (r):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.nowe Z r) (Y.nowe T r):=by
 exact Grow.trans_much (abs53 ((X.abs_nowe_sub Z Y T r).trans
  (add_le_add (X.nd₁_le_nd Y) (Z.nd₁_le_nd T)))) (Much.add h k)
lemma ntail (r):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.ntail Z r) (Y.ntail T r):=by exact Grow.trans_much (abs53 (X.abs_ntail_sub Z Y T r)) (Much.add h k)
end Unison
lemma Audible.shift_left (h:Audible X Y) (a:(fixed ℝ)) (b:Grow (2) (a) (1)):
  Audible (X.shift a (Grow.change b (B35.twoMod G))) Y:=by
 have m:G.Mod a:=Grow.change b (B35.twoMod G)
 have l:=nd_translate X m G.mod_zero
 rw [Flag.shift_zero,Scale.res_zero] at l
 apply Audible.trans _ h
 rw [sub_zero] at l
 have e:=B35.resMod (bot_le:(⊥:Scale)≤G) (show (⊥:Scale).Mod a from Grow.change b (B35.twoMod _))
 rw [Scale.Mod,Scale.v_bot] at e
 have k:Grow 2 (G.res a) 1:=by rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
 exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg (Flag.nd_nonneg ..)).le.trans l)) k
end OAI.NumberTheory.RankCircuits.Collision
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
abbrev Schema (E:EC.Env):=ISections (fun r:Row=>Arm E (rowLevel r))
variable {E:EC.Env}
private theorem armPlot69 (E:EC.Env):Legal (fun r:Row=>Arm E (rowLevel r)):=by
 refine legal_fun fun I _ h=>?_
 exact Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) (legal_ifst.map h))
def chartArm (a:Schema E) (r:Row):Arm E (rowLevel r):=
 evalSec a (armPlot69 E) r
theorem chartArm_eq (a:Schema E) (r):
 chartArm a r= evalSec a (armPlot69 E) r:=rfl
def drift (a:Schema E) (r:Row) (z:GridM E):(NSA.fixed ℝ):=
 radius (coord (chartArm a r) (chop (rowLevel r) z))
end OAI.NumberTheory.RankCircuits.Ramp
end
end
end
