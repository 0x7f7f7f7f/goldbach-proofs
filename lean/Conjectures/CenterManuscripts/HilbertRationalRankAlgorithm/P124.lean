import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P122
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Cross
namespace Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
omit [TapeTheory] [FlagTheory] in
private lemma via {X Y:Type*} [Flags X] [Flags Y] {m:Mesh d}
  {x y:X} {f g} (hx:m.Data x f) (hy:m.Data y g)
  {σ:Obj X->Obj X} {t:Obj X->Obj Y}
  {a b} (hs:Push a σ) (ht:Push b t) :
  (∫ w,dist (t (σ (cut x w))) (t (cut y w))) =
   d * ∑ i,dist (t (σ (f i))) (t (g i)):=by
 have hx':m.Data (push σ x:X) _:=hx.via hs
 have hx'':m.Data (push t (push σ x:X):Y) _:=hx'.via ht
 have hy'':m.Data (push t y:Y) _:=hy.via ht
 rw [← hx''.d1_eq hy'', <- integral_dist_cut]
 simp_rw [ht.cut_push,hs.cut_push]
variable [BasicPriceTheory] {M N:(S.slot s).obj.Cut}
lemma comparison (hM:r.Ready M) (hN:r.Ready N)
  {k} (hk:R.Fixed k) (u:FinEmb D.K p) {P} (hP:0<=P) :
  (∫ t,dist ((S.V d).trace ⟨p,u⟩ P (S.sendMotion d k (cut (r.flag M) t)))
     ((S.V d).trace ⟨p,u⟩ P (cut (r.flag N) t))) ≤
   d*(dist (R.bar s u P (((S.slot s).vert (Op.gate k)).map M)) (R.bar s u P N) +
    r.path.charge M (r.slide M) ⟨p,u⟩ hP+r.path.charge N (r.slide N) ⟨p,u⟩ hP):=by
 rw [via (Y:=F ((S.V d).bar ⟨p,u⟩ P).Cut) (r.data M) (r.data N)
   (S.sendMotion d k).toPush ((S.V d).grade_trace ⟨p,u⟩ hP).toPush]
 refine mul_le_mul_of_nonneg_left ?_ r.pos.le
 have h:(S.slot s).Stable (((S.slot s).vert (Op.gate k)).map M) :=
  hM.stable.map (D.rat_lift (Op.rat_gate k))
 exact (r.symmetry hk).comparison _ hP hM.ok hN.ok
  (r.stable_trace h u hP) (r.stable_trace hN.stable u hP)
end OAI.NumberTheory.RFS.Cross.Run
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Scale-> TD
namespace OAI
namespace NumberTheory
section
open RankCircuits.NSA.Pin21
namespace RankCircuits
namespace XTR
namespace Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
universe uR vR wR
namespace Grid
open scoped Classical
variable{A K B R I:SB.{0}}(w:Grid A K B R I)
private lemma inRange {Z Y X:Type} (s:Z×Y ↪ X) (c:Finset Z) (S:Finset Y) (j:X)
  (h:j∈(c ×ˢ S).map s):j∈Set.range s:=by
 obtain ⟨x,_,e⟩:=Finset.mem_map.mp h
 exact⟨x,e⟩
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny in
private lemma qja (S:HFinset A) (j:B) (m:j∈block w S):X8 w j:=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 let C:Context cM:=ad U j
 obtain ⟨t,s,h⟩:=C.ok
 have ha:=h.1.1.1.1.1.1.2
 have hb:=h.1.1.1.1.2
 have hj:=h.2
 obtain ⟨r,y,l⟩:=(rep_hFinset ha).exists_rep S
 have q:Tr r.stage (X8 w j) (λi=>(s (r i)).2∈Set.range (s (r i)).1.2.s) :=
  zq (F:=eO) ((C.sound h).reidx r)
 have a:Rep r.stage (block w S)
   (λi=>((s (r i)).1.2.c ×ˢ y i).map (s (r i)).1.2.s) :=
  zr (zm (α:=λρ:N5=>Finset ρ.1.1.1.1.1.2)
   ((U.sound (s:=λi=>(s i).1) h.1).reidx r) l)
 have z:=(HFinset.rep_mem (hb.reidx r) a (hj.reidx r)).mp m
 exact q.mpr (z.mono λi f=>inRange (s (r i)).1.2.s (s (r i)).1.2.c (y i) (s (r i)).2 f)
lemma mem (S) (j):j∈block w S ↔ ∃ k∈on w, ∃ i∈S,site w k i=j:=by
 constructor
 · intro h
   obtain ⟨z,rfl⟩:=HZ w j (qja w S j h)
   obtain ⟨u,v⟩:=(dK ..).mp h
   exact ⟨_,u,_,v,rfl⟩
 · rintro ⟨k,u,i,v,rfl⟩
   exact(dK ..).mpr ⟨u,v⟩
lemma rect {a b c d} (h:Rect a b c d):Rect (block w a) (block w b) (block w c) (block w d):=by
 intro j;by_cases g:∃ k i,site w k i=j
 · obtain ⟨k,i,rfl⟩:=g
   simp only [dK]
   by_cases m:k∈on w
   · simp only [m,true_and];exact h i
   · simp [m]
 push Not at g;simp[mem,g]
@[simp] theorem Vl (x r k i):read w x (row w r k) i=x r (site w k i):=by
 (refine(gI (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) x) r) k) i) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,B⟩,R⟩,I⟩,w⟩,x⟩,r⟩,k⟩,i⟩);simp[Wire.read,Wire.packet]
@[simp] theorem zOB (x r k i):write w x r (site w k i)=x (row w r k) i:=by
 (refine(gI (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) x) r) k) i) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,A⟩,K⟩,B⟩,R⟩,I⟩,w⟩,x⟩,r⟩,k⟩,i⟩);simp[Wire.write]
private lemma Oj {J:SB.{0}} (p:HPerm J) (S:HFinset J) (j:J):
  j∈himage p S ↔ ∃ i∈S,p i=j:=by
 refine (ask (ad (ad (ad (ad start J) p) S) j) _).use ?_
 rintro ⟨⟨⟨⟨_,J⟩,p⟩,S⟩,j⟩
 exact Finset.mem_map
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny in
set_option maxHeartbeats 500000 in
private lemma Zh (p k i):move w p (site w k i)=site w k (p i):=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 obtain ⟨t,s,h⟩:=U.ok
 have ha:=h.1.1.1.1.1.2
 have hk:=h.1.1.1.1.2
 have hb:=h.1.1.1.2
 obtain ⟨r,f,l⟩:=(rep_equiv ha ha).exists_rep p
 obtain ⟨a,y,v⟩:=(hk.reidx r).exists_rep k
 obtain ⟨b,z,e⟩:=((ha.reidx r).reidx a).exists_rep i
 let u (n:Sample):=s (r (a (b n)))
 have d:Models b.stage U.e u:=(((U.sound h).reidx r).reidx a).reidx b
 have lp:=(l.reidx a).reidx b
 have vv:=v.reidx b
 have bb:=((hb.reidx r).reidx a).reidx b
 have aa:=((ha.reidx r).reidx a).reidx b
 have ee:=rep_hevalEq aa aa lp e
 have m:Rep b.stage (move w p) (λn=>Wire.move (u n).2.s (f (a (b n)))) :=
  zr (α:=λρ:((ρ:N5)×Equiv.Perm ρ.1.1.1.1.1.2)=>Equiv.Perm ρ.1.1.1.1.2)
   (f:=λρ=>Wire.move ρ.1.2.s ρ.2)
   (zm (α:=λρ:N5=>Equiv.Perm ρ.1.1.1.1.1.2) d lp)
 have left:Rep b.stage (site w k i) (λn=>(u n).2.s (y (b n),z n)):=zr (zm (zm d vv) e)
 have right:Rep b.stage (site w k (p i))
   (λn=>(u n).2.s (y (b n),f (a (b n)) (z n))):=zr (zm (zm d vv) ee)
 exact ((rep_hevalEq bb bb m left).eq_iff right).mpr
  (Filter.Eventually.of_forall λn=>Wire.qXY (u n).2.s (f (a (b n))) (y (b n)) (z n))
lemma qXU (p S):himage (move w p) (block w S)=block w (himage p S):=by
 apply HFinset.ext;intro j;rw [Oj,mem]
 constructor
 · rintro ⟨t,e,rfl⟩
   obtain ⟨k,h,i,hi,rfl⟩:=(mem w S t).mp e
   exact ⟨k,h,p i,(Oj ..).mpr ⟨i,hi,rfl⟩,(Zh ..).symm⟩
 · rintro ⟨k,h,u,e,rfl⟩
   obtain ⟨i,hi,rfl⟩:=(Oj p S u).mp e
   exact⟨_,(dK w S k i).mpr ⟨h,hi⟩,Zh ..⟩
section
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny
private lemma qS2 {Z Y X:Type} (s:Z×Y ↪ X) (c:Finset Z)
  (g:Equiv.Perm (Y->Bool)) (x:X->Bool) (j:X) (h:j∉Set.range s):
  Wire.push s c g x j=x j :=
 Wire.UU s h (λk=>if k∈c then g (Wire.packet s k x) else Wire.packet s k x) x
set_option maxHeartbeats 1300000 in
private lemma qBf (p:HPerm A) (j:B) (n:¬ X8 w j):move w p j=j:=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 let C:Context cM:=ad U j
 obtain ⟨t,s,h⟩:=C.ok
 have ha:=h.1.1.1.1.1.1.2
 have hb:=h.1.1.1.1.2
 have hj:=h.2
 have d:=U.sound (s:=λi=>(s i).1) h.1
 obtain ⟨r,y,l⟩:=(rep_equiv ha ha).exists_rep p
 have v:Rep r.stage (move w p) (λi=>Wire.move (s (r i)).1.2.s (y i)) :=
  zr (α:=λρ:((ρ:N5)×Equiv.Perm ρ.1.1.1.1.1.2)=>Equiv.Perm ρ.1.1.1.1.2)
   (f:=λρ=>Wire.move ρ.1.2.s ρ.2)
   (zm (α:=λρ:N5=>Equiv.Perm ρ.1.1.1.1.1.2) (d.reidx r) l)
 have z:=rep_hevalEq (hb.reidx r) (hb.reidx r) v (hj.reidx r)
 have q':Tr r.stage (X8 w j) (λi=>(s (r i)).2∈Set.range (s (r i)).1.2.s) :=
  zq (F:=eO) ((C.sound h).reidx r)
 exact(z.eq_iff (hj.reidx r)).mpr (((zn q').mp n).mono λi k=>Wire.qXW (s (r i)).1.2.s (y i) k)
set_option maxHeartbeats 500000 in
private lemma zko (g x) (j:B) (n:¬ X8 w j):push w g x j=x j:=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 let C:Context cM:=ad U j
 obtain ⟨t,s,h⟩:=C.ok
 have ha:=h.1.1.1.1.1.1.2
 have hb:=h.1.1.1.1.2
 have hj:=h.2
 have d:=U.sound (s:=λi=>(s i).1) h.1
 have aa:=TQ ha (rep_std t Bool)
 obtain ⟨r,y,l⟩:=(rep_equiv aa aa).exists_rep g
 have v:Rep r.stage (push w g)
   (λi=>Wire.push (s (r i)).1.2.s (s (r i)).1.2.c (y i)) :=
  zr (zm (α:=λρ:N5=>Equiv.Perm (ρ.1.1.1.1.1.2->Bool)) (d.reidx r) l)
 have b:=rep_std r.stage Bool
 have u:=TQ (hb.reidx r) b
 obtain ⟨a,z,k⟩:=u.exists_rep x
 have v':=rep_hevalEq (u.reidx a) (u.reidx a) (v.reidx a) k
 have q':=zq (F:=eO) (((C.sound h).reidx r).reidx a)
 have bx:=(hb.reidx r).reidx a
 have jx:=(hj.reidx r).reidx a
 exact ((P8 bx (b.reidx a) v' jx).eq_iff (P8 bx (b.reidx a) k jx)).mpr
  (((zn q').mp n).mono λi m=>qS2 (s (r (a i))).1.2.s (s (r (a i))).1.2.c (y (a i)) (z i) (s (r (a i))).2 m)
end
lemma qXV {S} (h:∀ k i,site w k i∈S) (p):Local (move w p) S:=by
 intro j m;apply qBf
 intro e;obtain⟨z,rfl⟩:=HZ w j e;exact m (h ..)
private def bQ (i:I):ProdObj R K:=by
 refine (im (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) i) _).pick ?_
 exact λρ=>ρ.1.2.e.symm ρ.2
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny in
set_option maxHeartbeats 500000 in
private lemma zsa (i:I):∃ r k,row w r k=i:=by
 refine ⟨ifst (bQ w i),isnd (bQ w i),?_⟩
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 obtain ⟨t,s,h⟩:=U.ok
 have hk:=h.1.1.1.1.2
 have hr:=h.1.1.2
 have hi:=h.1.2
 obtain ⟨r,y,l⟩:=hi.exists_rep i
 have m:=(U.sound h).reidx r
 have a:Rep r.stage (bQ w i) (λn=>(s (r n)).2.e.symm (y n)) :=
  zr (zm (α:=λρ:N5=>ρ.1.2) m l)
 have x:=rep_ifst (hr.reidx r) (hk.reidx r) a
 have z:=rep_isnd (hr.reidx r) (hk.reidx r) a
 have b:Rep r.stage (row w (ifst (bQ w i)) (isnd (bQ w i)))
   (λn=>(s (r n)).2.e ((s (r n)).2.e.symm (y n))):=zr (zm (zm m x) z)
 exact(b.eq_iff l).mpr (Filter.Eventually.of_forall λn=>(s (r n)).2.e.apply_symm_apply (y n))
private lemma zxb {J:SB.{0}} (p:HPerm J) (x:Packet J) (i:J):
  sew p x (p i)=x i:=by
 refine (ask (ad (ad (ad (ad start J) p) x) i) _).use ?_
 rintro ⟨⟨⟨⟨_,J⟩,p⟩,x⟩,i⟩
 change x (p.symm (p i))=x i
 rw[p.symm_apply_apply]
lemma zr1 (p x):
  read w (align (sew (move w p)) x)=align (sew p) (read w x):=by
 apply arr_ext;intro v;apply arr_ext;intro j
 obtain ⟨r,k,rfl⟩:=zsa w v
 obtain ⟨i,rfl⟩:∃ i,p i=j:=(HEquiv.equiv p).surjective j
 rw[Vl,gO,gO,zxb,Vl,← Zh,zxb]
private def frame (k:K) (x:Packet B):Packet A:=by
 refine (im (ad (ad (ad (ad (ad (ad (ad (ad start A) K) B) R) I) w) k) x) _).pick ?_
 exact λρ=>Wire.packet ρ.1.1.2.s ρ.1.2 ρ.2
section
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny
set_option maxHeartbeats 500000 in
private lemma gE (k:K) (x:Packet B) (i:A):frame w k x i=x (site w k i):=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 obtain ⟨t,s,h⟩:=U.ok
 have ha:=h.1.1.1.1.1.2
 have hk:=h.1.1.1.1.2
 have hb:=h.1.1.1.2
 obtain ⟨r,y,f⟩:=hk.exists_rep k
 obtain ⟨a,z,l⟩:=(TQ (hb.reidx r) (rep_std r.stage Bool)).exists_rep x
 obtain ⟨b,v,e⟩:=((ha.reidx r).reidx a).exists_rep i
 let u (n:Sample):=s (r (a (b n)))
 have d:Models b.stage U.e u:=(((U.sound h).reidx r).reidx a).reidx b
 have fk:=(f.reidx a).reidx b
 have lx:=l.reidx b
 have bb:=((hb.reidx r).reidx a).reidx b
 have aa:=((ha.reidx r).reidx a).reidx b
 have m:Rep b.stage (frame w k x) (λn=>Wire.packet (u n).2.s (y (a (b n))) (z (b n))) :=
  zr (zm (zm d fk) lx)
 have q:Rep b.stage (site w k i) (λn=>(u n).2.s (y (a (b n)),v n)):=zr (zm (zm d fk) e)
 exact ((P8 aa (rep_std b.stage Bool) m e).eq_iff (P8 bb (rep_std b.stage Bool) lx q)).mpr
  (Filter.Eventually.of_forall λ _=>rfl)
set_option maxHeartbeats 700000 in
private lemma EK (k:K) (g:HPerm (Packet A)) (x:Packet B):
   frame w k (push w g x)=if k∈on w then g (frame w k x) else frame w k x:=by
 let U:Context N5:=ad (ad (ad (ad (ad (ad start A) K) B) R) I) w
 obtain ⟨t,s,h⟩:=U.ok
 have ha:=h.1.1.1.1.1.2
 have hk:=h.1.1.1.1.2
 have hb:=h.1.1.1.2
 obtain ⟨r,y,f⟩:=hk.exists_rep k
 obtain ⟨a,z,l⟩:=(TQ (hb.reidx r) (rep_std r.stage Bool)).exists_rep x
 have pa:=TQ ((ha.reidx r).reidx a) (rep_std a.stage Bool)
 obtain ⟨b,v,e⟩:=(rep_equiv pa pa).exists_rep g
 let u (n:Sample):=s (r (a (b n)))
 have d:Models b.stage U.e u:=(((U.sound h).reidx r).reidx a).reidx b
 have fk:=(f.reidx a).reidx b
 have lx:=l.reidx b
 have bb:=((hb.reidx r).reidx a).reidx b
 have aa:=pa.reidx b
 have cc:=((hk.reidx r).reidx a).reidx b
 have m:Rep b.stage (frame w k x) (λn=>Wire.packet (u n).2.s (y (a (b n))) (z (b n))) :=
   zr (zm (zm d fk) lx)
 have c:Rep b.stage (on w) (λn=>(u n).2.c):=zr d
 have q:=HFinset.rep_mem cc c fk
 have pp:Rep b.stage (push w g) (λn=>Wire.push (u n).2.s (u n).2.c (v n)) :=
   zr (zm (α:=λρ:N5=>Equiv.Perm (ρ.1.1.1.1.1.2->Bool)) d e)
 have px:=TQ bb (rep_std b.stage Bool)
 have fx:=rep_hevalEq px px pp lx
 have left:Rep b.stage (frame w k (push w g x))
    (λn=>Wire.packet (u n).2.s (y (a (b n))) (Wire.run (u n).2.s (u n).2.c (v n) (z (b n)))) :=
   zr (zm (zm d fk) fx)
 split
 · rename_i h
   exact (left.eq_iff (rep_hevalEq aa aa e m)).mpr
    ((q.mp h).mono λn a' =>
     (Wire.yV (u n).2.s (u n).2.c (v n) (z (b n)) (y (a (b n)))).trans (if_pos a'))
 · rename_i h
   exact (left.eq_iff m).mpr
    (((zn q).mp h).mono λn a' =>
     (Wire.yV (u n).2.s (u n).2.c (v n) (z (b n)) (y (a (b n)))).trans (if_neg a'))
end
lemma zr0 (g x r k i) (h:k∈on w):
  align (push w g) x r (site w k i)=align g (read w x) (row w r k) i:=by
 have y:read w x (row w r k)=frame w k (x r):=by
  apply arr_ext;intro j;rw [Vl,gE]
 rw[gO,gO,y,← gE,EK,if_pos h]
lemma zks {g S} (h:Focus g S):Focus (push w g) (block w S):=by
 have eq (x y:Packet B):
     (∀ j∈block w S,x j=y j) ↔
     (∀ k∈on w, ∀ i∈S,frame w k x i=frame w k y i):=by
   constructor
   · intro a k m i n;rw [gE,gE];exact a _ ((dK ..).mpr ⟨m,n⟩)
   intro a j m
   obtain ⟨k,u,i,v,rfl⟩:=(mem w S j).mp m
   rw [← gE,← gE]
   exact a k u i v
 refine ⟨λx y => ?_,λx j m => ?_⟩
 · rw [eq,eq]
   constructor
   · intro a k hk
     have b:=a k hk
     rw [EK,EK,if_pos hk,if_pos hk] at b
     exact (h.1 _ _).mp b
   · intro a k hk
     rw [EK,EK,if_pos hk,if_pos hk]
     exact (h.1 _ _).mpr (a k hk)
 · by_cases u:X8 w j
   · obtain ⟨z,rfl⟩:=HZ w j u
     rw [← gE,← gE,EK]
     split
     · rename_i k;exact h.2 _ _ λi=>m ((dK ..).mpr ⟨k,i⟩)
     · rfl
   ·exact zko w g x j u
end RankCircuits.XTR.Reef.Grid
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.fixed-> ND,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
section
open RankCircuits EC NSA Pas NumberField
namespace RFS
variable{E:Geo}{u:Param}
namespace Arch.Frame
open Jets Paint
variable{D:ActData E u}{d:ℕ}
def SY (D:ActData E u) (s:D.View->Grid d->Grid u.D) (t:Pt) (R:ℝ):Prop :=
 ∀ v (g:Grid d),dist (D.lens v ((g:Pt)+t)) (s v g:Pt)<=R
def Localized (F:Frame D d) (t:Pt) (w ε R:ℝ):Prop :=
 ∃ src dst:D.View->Grid d->Grid u.D,
  SY D src 0 R/\SY D dst t R ∧
  Sharp (D:=D.script) (ι:=Grid d) F.point (λv i j=>dst v i=src v j) (wet D.script F.raw) w ε
private def loc {S:Obj.{0}} [HIdx S] {K:Amb}
   (p:(Arr S (ND (Grid d)))) (t:Pt) (w ε R:ℝ) (M:HMatrix S S K) (n:(ND ℕ))
   (E:Geo) (u:Param):Prop :=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) p) M) n) ?_;exact (λρ =>
   letI:Fintype ρ.1.1.1.1.2:=ρ.1.1.1.2
   Jets.Localizes E u ρ.1.1.2 t ε ((ρ.2:ℕ)*(10*w)) R ρ.1.2))
private abbrev JD(d:ℕ) (u:Param):=(Grid d->Grid u.D)×(Grid d->Grid u.D)
open Classical in
private def covered {S:Type} [Fintype S] (b:S->Grid d) (Z:Matrix S S ℂ)
 (t:Pt) (w ε R:ℝ) (k:ℕ) (l:Pt ≃+ Pt) (a:JD d u) (Y:Matrix S S ℂ) :=
 (∀ g:Grid d,dist (l g) (a.1 g:Pt)<=R) ∧
 (∀ g:Grid d,dist (l (g.val+t)) (a.2 g:Pt)<=R) ∧
 (Y.rank:ℝ)<=ε*Fintype.card S ∧
 ∀ x y, ‖(if a.2 (b x)=a.1 (b y) then 0 else Z x y) - Y x y‖ <= Real.exp (-(k*(10*w)))
open Classical in
private def capture {S:Obj.{0}} [HIdx S]
   (p:(Arr S (ND (Grid d)))) (m:HMatrix S S ℂ) (t:Pt) (w ε R:ℝ)
   (n:(ND ℕ)) (l:Pt ≃+ Pt) (s:Hy (JD d u)) (F:HMatrix S S ℂ):Prop :=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) p) m) n) s) F) ?_;exact (λρ =>
   letI:Fintype ρ.1.1.1.1.1.1.2:=ρ.1.1.1.1.1.2
   covered ρ.1.1.1.1.2 ρ.1.1.1.2 t w ε R ρ.1.1.2 l ρ.1.2 ρ.2))
private lemma qPw {U:Type} [Fintype U] (v:D.View) (n:ℕ)
  (p:U->Grid d) (B:Matrix U U (MonoidAlgebra D.K Gate)) (t:Pt) (w ε R:ℝ)
  (h:Jets.Localizes E u p t ε ((n:ℝ)*(10*w)) R (B.map λa=>a.coeff 1)):
  ∃ s:JD d u, ∃ A:Matrix U U ℂ,
   covered p ((B.map λa=>a.coeff 1).map v.embedding) t w ε R n (D.lens v) s A:=by
 obtain ⟨s,r,-,s₁,r₁,F,hF,g⟩:=h (D.Ed v)
 exact⟨(s,r),F,s₁,r₁,hF,λx y=>by simpa only[D.qzr,Matrix.map_apply] using g x y⟩
private abbrev qQA{Γ:Type*} (_:Context Γ):=Γ
variable{w ε R:ℝ}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 940000 in
private lemma qRS [NeZero d] {F:Frame D d} {t:Pt} (v:D.View)
   (h:loc F.point t w ε R F.raw.matrix D.n E u):
   ∃ (s:Hy (JD d u)), ∃ A:HMatrix D.S D.S ℂ,
       capture F.point (wet D.script F.raw v) t w ε R D.n (D.lens v) s A:=by
 classical
 unfold wet
 revert h
 let C:=adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) D.n) F.point) F.raw
 refine Claim.use (C:=C) ?_ ?_
 · constructor
   apply impV
   · apply W4
     apply Y1
     · apply Y1
       · apply dab
         · apply dab
           · apply dab
             · exact dac
             · exact (prev (prev (prev (prev here))))
           · exact (prev (prev (prev here)))
         · exact (KF UF)
       · apply daj
         · apply dab
           · apply dab
             · exact dac
             · exact (prev (prev (prev (prev here))))
           · exact here
         all_goals rfl
     · exact (KF (KF UF))
   · refine someV (C:=C) (a:=λ _:qQA C=>JD d u) (q:=λr=>
       letI:Fintype r.1.1.1.1.1.2:=r.1.1.1.1.2
       ∃ A:Matrix r.1.1.1.1.1.2 r.1.1.1.1.1.2 ℂ,
         covered r.1.1.2 ((r.1.2.map λa=>a.coeff 1).map v.embedding)
           t w ε R r.1.1.1.2 (D.lens v) r.2 A) C2 ?_
     intro s
     apply laterV
     · apply someV
       case h =>
         apply daY
         apply dab
         · apply dab
           · exact dac
           · exact (prev (prev (prev (prev (prev here)))))
         · exact (KF (KF (KF (KF (KF UF)))))
       case k =>
         intro A
         apply dde
         apply dab
         · apply dab
           · apply dab
             · apply dab
               · apply dab
                 · apply dab
                   · apply dab
                     · exact dac
                     · exact (prev (prev (prev (prev (prev (prev here))))))
                   · exact (prev (prev (prev (prev (prev here)))))
                 · exact (prev (prev (prev here)))
               · apply daj
                 apply dab
                 · apply dab
                   · exact dac
                   · exact (prev (prev (prev (prev (prev (prev here))))))
                 · exact (prev (prev here))
                 all_goals rfl
             · exact (prev (prev (prev (prev here))))
           · exact (prev here)
         · exact UF
     · rfl
 rintro ⟨⟨⟨⟨⟨_,U⟩,fin⟩,n⟩,p⟩,B⟩ h
 letI:=fin
 have h':=qPw (D:=D) (U:=U) v n p B t w ε R h
 exact h'
open Classical in
private lemma qP7 {S:Type} [Fintype S] (b:S->Grid d) (Z:Matrix S S ℂ)
   (t:Pt) (w ε R:ℝ) (n:ℕ) (l:Pt ≃+ Pt) (s:JD d u) (A:Matrix S S ℂ)
   (h:covered b Z t w ε R n l s A):
   ∀ i j, ‖((Matrix.of λx y => @ite ℂ (s.2 (b x)=s.1 (b y)) (Classical.propDecidable _) 0 (Z x y)) - A) i j‖ ≤
    Real.exp ((n:ℝ) * -(10*w)):=by
 intro i j
 simp only [mul_neg,Matrix.sub_apply,Matrix.of_apply]
 have e:=h.2.2.2 i j
 by_cases he:s.2 (b i)=s.1 (b j)
 · simp only [if_pos he,mul_neg] at e ⊢
   exact e
 · simp only [if_neg he,mul_neg] at e ⊢
   exact e
private lemma qcp {S:Type} [Fintype S] (A:Matrix S S ℂ) (ε:ℝ)
  (h:(A.rank:ℝ)<=ε*Fintype.card S):(A.rank:ℝ)<=ε*Nat.card S:=by
 rw [Nat.card_eq_fintype_card]
 exact h
private lemma qPB {S:Obj.{0}} [HIdx S] (p:Arr S (ND (Grid d)))
  (M:HMatrix S S ℂ) (n:ND ℕ) (l:Pt ≃+ Pt) (s:JD d u) (A:HMatrix S S ℂ)
  (t:Pt) (w ε R:ℝ) (h:capture p M t w ε R n l (std s) A):
  (∀ g:Grid d,dist (l g) (s.1 g:Pt)<=R) ∧
  (∀ g:Grid d,dist (l (g.val+t)) (s.2 g:Pt)<=R) ∧
  (rk A:(ND ℝ)) <= std ε*hcard S ∧
  Lip (blocked p (λi j=>s.2 i=s.1 j) M - A) (n*std (-(10*w))):=by
 classical
 let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) n) p) M) A
 have hnear:(∀ g:Grid d,dist (l g) (s.1 g:Pt)<=R) ∧
   (∀ g:Grid d,dist (l (g.val+t)) (s.2 g:Pt)<=R):=by
  by_contra hn
  rw [wP False]
  revert h
  refine (askSt C _).use ?_
  exact λ _ v=>hn ⟨v.1,v.2.1⟩
 refine ⟨hnear.1,hnear.2,?_⟩
 revert h
 refine (askSt C _).use ?_
 intro x hx
 letI:Fintype x.1.1.1.1.1.2:=x.1.1.1.1.2
 exact⟨qcp x.2 ε hx.2.2.1,qP7 x.1.1.2 x.1.2 t w ε R x.1.1.1.2 l s x.2 hx⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 680000 in
private lemma qTj [NeZero d] {F:Frame D d} {t:Pt} (hw:0<=w)
  (h:loc F.point t w ε R F.raw.matrix D.n E u):
  Localized F t w ε R:=by
 classical
 have aux (v:D.View):
   ∃ (s:JD d u), ∃ A,
    (∀ g:Grid d,dist (D.lens v g) (s.1 g:Pt)<=R) ∧
    (∀ g:Grid d,dist (D.lens v (g.val+t)) (s.2 g:Pt)<=R) ∧
    (rk A:(ND ℝ)) <= std ε*hcard D.S ∧
    Lip (blocked F.point (λi j=>s.2 i=s.1 j) (wet D.script F.raw v) - A)
     (D.n*std (- (10*w))):=by
  obtain ⟨s,A,hs⟩:=qRS v h
  obtain ⟨s,rfl⟩:=MW.StdFinite.surj s
  exact ⟨s,A,qPB F.point (wet D.script F.raw v) D.n (D.lens v) s A t w ε R hs⟩
 choose s A hs hr ht he using aux
 refine ⟨λv=>(s v).1,λv=>(s v).2,λv g=>by simpa using hs v g,hr,A,ht,?_⟩
 exact Rate.mono (c := -(10*w)) (λv=>⟨_,he v,Paint.st_std D.script _⟩) (by linarith)
variable[NeZero d]{j k:(ND ℕ)}(J:ArchKit D.arena)
lemma qTl {a:ℝ} (h:Y7 u w d a ε R)
  (p:HP D.S (HCoord d j)) (hd:d ∣ u.D) (hj:Sized D.n j a) (t:u.Γ):
  Localized (tor J p t) (D.arena.iso t) w ε R:=by
 apply qTj (hj.pos.le.trans h.2.2.2.1)
 unfold tor
 simp only [ArchKit.torOp,Op.inflate_ofMatrix,Op.matrix_ofMatrix]
 have hl:=h.qS4 hj
 have hp:=hj.dyadic
 have ne:=(inferInstance:Nonempty D.S)
 (revert hl hp ne;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) D.n) j) p) _).use ?_;rintro ⟨⟨⟨⟨⟨_,U⟩,fin⟩,n⟩,j⟩,p⟩ hl hp ne;letI:=fin;letI:=ne)
 exact((J.tor_good d j hd hp t).loc _ _ _ hl).inflate p
lemma qTk {a b:ℝ} (h:Y7 u w d a ε R)
  (p:HP D.S ((ProdObj (HCoord d j) (HFin k)))) (hd:d ∣ u.D) (hj:Sized D.n j a)
  (hk:Sized D.n k b) (hb:b<=w):
  Localized (formal J p) 0 w ε R:=by
 apply qTj (hj.pos.le.trans h.2.2.2.1)
 unfold formal
 simp only [ArchKit.formalOp,Op.inflate_ofMatrix,Op.matrix_ofMatrix]
 have hl:=h.loc hj (hk.upper.trans (MX
  (MX (std_strictMono.monotone hb) (Op.cast_nonneg _)) zero_le_two))
 have hp:=hj.dyadic
 have ne:=(inferInstance:Nonempty D.S)
 (revert hl hp ne;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) D.n) j) k) p) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,U⟩,fin⟩,n⟩,j⟩,k⟩,p⟩ hl hp ne;letI:=fin;letI:=ne)
 exact((J.formal_good d j hd hp k).loc _ _ _ hl).inflate p
end RFS.Arch.Frame
end
namespace RFS.Arch
open RankCircuits EC NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon
section
variable [FlagTheory.{1}]
 {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
 {n:ℕ} {w:ℝ} (c:Canvas t n w)
 {ι:Type} [Fintype ι] {b:Blocks t.Cut ι}
omit [FlagTheory] in
lemma eU (d:ℕ) [NeZero d]:
  Real.log (Nat.card (Grid d))=2*Real.log d:=by
 simp[Nat.card_eq_fintype_card,Grid.card,Real.log_pow]
omit [FlagTheory] in
lemma Ee (u:Param):
  Real.log (Nat.card (Grid u.r))/u.h=2:=by
 rw [eU,div_eq_iff u.h_pos.ne']
 rfl
variable{r:ι->TapeBits->Grid u.r}
lemma Ag [Nonempty ι] (hb:m.Splits b) (hr:∀ i,Balanced (r i)):
  displ 0 (b.mix (λi=>m.f u (r i)))=gaussianReal 0 2:=by
 rw[hb.law_mix_f u hr,t.B8,Ee];norm_num
def grain (u:Param) (ρ:ℝ) :=
 u.ratio*(100*(2*u.h) * √√ρ)
include hm
lemma qvb [Nonempty ι] (hb:m.Splits b) {s:ι->TapeBits->Grid u.r}
  (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (s i))
  {ρ:ℝ} (h:∀ i,prob (λw=>r i w≠s i w)<=ρ):
  dist (b.mix (λi=>m.f u (r i))) (b.mix (λi=>m.f u (s i)))<=grain u ρ:=by
 simpa only[t.B8,eU,Real.sqrt_one,XU,grain,Param.h,X] using hb.dist_mix_f_le u hm.tensor hr hs h
lemma splits (T:Tiles t.Reg ι)
  (hg:∀ g i,Commute (t.act (Op.gate g)) (T.e i))
  (hs:∀ {U},t.Cheap U->t.Sp U -> ∀ i,(T.e i).Stable U):
  m.Splits T.blocks where
 fixed g i:=by
  rw [hm.action,t.motion_apply,T.block]
  exact (Hom.Stable.range (hg g i)).map_eq (t.act_gate_bijective _).1
 fits_eval z r:=(T.split _).mpr (hs (hm.cheap_eval z r) (hm.Ef z r))
namespace Canvas
lemma ZC:m.Splits c.prism.blocks :=
 splits hm _ c.gate_commute_prism (λh=>c.stable_prism h)
lemma qWj (p:(Arr D.S (ND ι))):m.Splits (c.mesh p).blocks :=
 splits hm _ (c.gate_commute_mesh p) (λh=>c.stable_mesh p h)
variable{x:TapeBits->Grid u.D}(hx:Orbit (T9 u) x)
def pixel (m:Meter (F t.Cut)) (x:TapeBits->Grid u.D) (v:D.View) :=
 m.f u (bin (T9 u) (D.lens v) x)
def image (m:Meter (F t.Cut)) (x:TapeBits->Grid u.D) :=
 c.prism.blocks.mix (pixel m x)
include hx
omit hm [t.Valid] in
lemma Ta {I} (h:DependsOn x I) (v):m.Ch I (pixel m x v) :=
 m.ch_f u (hx.bin_balanced _) (h.map (snap (T9 u) ∘ project (D.lens v)))
lemma Wa (v r):t.Cheap (cut (pixel m x v) r) :=
 hm.qns (Ta hx (dependsOn_univ x) v) r
lemma sU (v r):t.Sp (cut (pixel m x v) r) :=
 hm.qKj (Ta hx (dependsOn_univ x) v) r
lemma GU:displ 0 (c.image m x)=gaussianReal 0 2 :=
 Ag (c.ZC hm) (λv=>hx.bin_balanced (D.lens v))
lemma size_image:size (c.image m x)^2=2:=by
 have h:=(c.ZC hm).size_mix_f_sq u (λv=>hx.bin_balanced (D.lens v))
 rw [Ee,t.B8,FU] at h
 exact h
lemma Ts (g:Gate):
  m.act g (c.image m x)=c.image m (λw=>x (g⁻¹ w)):=by
 rw [image,image,(c.ZC hm).act_mix]
 exact HY _ (funext λ _=>m.act_f_eq u (hx.bin_balanced _) g)
lemma qEN {I} (d:DependsOn x I) {g:Gate} (hg:g.On Iᶜ) (r):
  t.Stable (Op.gate g) (cut (c.image m x) r):=by
 refine hm.zDk ?_ r
 rw [image,(c.ZC hm).act_mix]
 exact HY _ (funext λv=>(Ta hx d v).fixed hg disjoint_compl_left)
omit hx hm in
lemma zDl {a:(RFS.Stage.Obj.Hom t.Reg t.Reg)} (h:∀ v,Commute a (c.prism.e v)) {r}
  (s:∀ v,a.Stable (cut (pixel m x v) r)):
  a.Stable (cut (c.image m x) r):=by
 rw [image,Blocks.cut_mix]
 exact Hom.Stable.iSup λv=>(Hom.Stable.range (h v)).inf (s v)
lemma zkl {f:D.script.R} (hf:f.Good D.n) (hp:f.Pure) (hz:f.cost D.n<=0) (r):
  t.Stable f (cut (c.image m x) r) :=
 c.zDl (c.act_commute_prism hf hp hz) (λv=>sU hm hx v r hf hp)
lemma MZ (p r):(c.back p).Stable (cut (c.image m x) r) :=
 c.zDl (λv=>(c.commute_prism (c.retreat_rate p) v).symm)
  (λv=>c.stable_bracket (Wa hm hx v r) (sU hm hx v r) _)
end Canvas
end
section
variable [FlagTheory.{1}]
 {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
 {n:ℕ} {w:ℝ} (c:Canvas t n w)
 {d k:ℕ} [NeZero d] [NeZero k]
 (L:Frame D d) {hd:d ∣ u.D} {hk:k ∣ u.D} (hb:u.r ∣ k)
 (p:Pattern hd hk)
def jG (u:Param) (k:ℕ) (C R:ℝ) :=
 √(8*grain u (18*u.r*(C*R+3/k)))
namespace Canvas
abbrev Window(D:ActData E u) (d:ℕ):=D.View×Grid d
def xP (m:Meter (F t.Cut)) (p:Pattern hd hk) (f:Window D d->Grid u.D)
 (z:Window D d):=pixel m (p.pos (f z)) z.1
def yo (hd:d ∣ u.D) (x:Grid u.D) (z:Window D d) :=
 Grid.inc hd z.2+x
def Xf (s:D.View->Grid d->Grid u.D) (z:Window D d) :=
 (project (D.lens z.1)).symm (s z.1 z.2)
include hb
omit [FlagTheory] [NeZero d] [NeZero k] in
lemma uK(x):Orbit (T9 u) (p.pos x):=(p.orbit x).mono hb
include hm
omit [NeZero d] [NeZero k] in
private lemma qXX (x:Grid u.D) (r) (z:Window D d):
  t.motion (p.gate z.2) (cut (pixel m (p.pos x) z.1) r) =
   cut (xP m p (yo hd x) z) r:=by
 rw [t.motion_apply, <- hm.NS,xP,pixel,pixel,
  m.act_f_eq u ((uK hb p x).bin_balanced _)]
 exact HY (λf=>cut (m.f u f) r) (funext λw=>p.bin_gate _ _ _ w)
omit [NeZero k] in
lemma qif (x:Grid u.D) (r):
  (t.act (L.bend p.gate)).map (cut (c.image m (p.pos x)) r) =
   cut ((c.mesh L.point).blocks.mix (xP m p (yo hd x))) r:=by
 have hx:=uK hb p x
 rw [image,Blocks.cut_mix,
  c.qid _ _ (λv=>Wa hm hx v r) (λv=>sU hm hx v r),
  Blocks.cut_mix]
 exact HY _ (funext (qXX hm hb p x r))
variable{C R:ℝ}(hC:∀ w, |(p.b w:ℝ)| <= C)
include hC
lemma qYN {x:Grid u.D} {s} (h:Frame.SY D s x R) (r):
   dist ((t.act (L.bend p.gate)).map (cut (c.image m (p.pos x)) r))
    ((c.mesh L.point).blocks.glue (λz=>cut (xP m p (Xf s) z) r)) ≤
    jG u k C R:=by
 have bal (f:Window D d->Grid u.D) (z:Window D d) :=
   (uK hb p (f z)).bin_balanced (D.lens z.1)
 have spl:=c.qWj hm L.point
 rw [c.qif hm L hb p, <- Blocks.cut_mix]
 refine gaussian_cut_le (v:=2) (by norm_num) (Ag spl (bal _)) (Ag spl (bal _))
   t.B8 (Real.sqrt_nonneg _) ?_ r
 refine le_trans ?_ ((Real.sqrt_le_iff.mp AY).2)
 refine MX
   (qvb hm spl (bal _) (bal _) (λz => ?_)) (by norm_num)
 refine p.prob_ne_bin hb _ hC ?_
 rw [Xf, <- project_val _ ((project _).symm _),AddEquiv.apply_symm_apply,
   yo,AddSubgroup.coe_add,Grid.coe_inc]
 exact h z.1 z.2
lemma qJe {x:Grid u.D} {ε:ℝ} (h:L.Localized x w ε R):
   ∃ rel,Paint.Sharp (D:=D.script) L.point rel (wet D.script L.raw) w ε ∧
    ∀ a b:ℝ,b<=a →
    c.Match L p.gate rel (cut (c.image m p.start) a) (cut (c.image m (p.pos x)) b)
     (jG u k C R):=by
 obtain ⟨s,t',hs,ht,hl⟩:=h
 refine ⟨_,hl,λa b hab => ?_⟩
 rw [← p.pos_zero]
 refine ⟨_,_,?_,?_,?_,c.qYN hm L hb p hC (x:=0) hs a,
   c.qYN hm L hb p hC ht b⟩
 · exact λ _=>Wa hm (uK hb p _) _ _
 · exact λ _=>sU hm (uK hb p _) _ _
 · intro v i j hij
   simp only [xP,Xf,hij]
   exact antitone_cut _ hab
end Canvas
end
open Jets
section
variable [FlagTheory.{1}]
 {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
 {s:ℝ} (c:Canvas t (cells u) (width u s)) (J:ArchKit D.arena)
def DD(u:Param):=1/u.L^2
namespace Canvas
omit [FlagTheory] in
set_option maxRecDepth 4096 in
lemma zJe {k:ℕ} {C:ℝ} (hk':j5 u<=k) (hC:0<C):
 jG u k C (E9 u C)≤ MA u:=by (have hl:=u.L_pos;have hx:=u.X_pos;have hh:=u.h_pos
                              have hk:u.X*u.L^1000<=k:=(WK u).1.trans (by exact_mod_cast hk')
                              have a:18*u.r*(C*E9 u C+3/k)<=1/u.L^360:=by
                               refine (dae (daQ daE (ddU (by norm_num) (by positivity) hk)) (by positivity)).trans ?_
                               rw [E9]
                               change 18*u.X*_<=_
                               field_simp
                               ring_nf
                               linarith only [u.coefLN (a:=600) (b:=640) (c:=100) (by decide) (by norm_num),one_le_pow₀ u.L0 (n:=600)]
                              have b: √√(18*u.r*(C*E9 u C+3/k))<=1/u.L^90:=by
                               apply Real.sqrt_le_iff.mpr
                               refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
                               rw [div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul]
                               exact a
                              rw [jG,grain,Param.ratio,MA]
                              apply Real.sqrt_le_iff.mpr
                              refine ⟨by positivity,?_⟩
                              have t:u.h=(√u.h)^2:=(Real.sq_sqrt hh.le).symm
                              refine (dae (dae (dae b (by positivity)) (by positivity)) (by positivity)).trans ?_
                              have e:=Real.sqrt_pos_of_pos hh
                              field_simp
                              ring_nf
                              have hh1:1 <= √u.h:=Real.one_le_sqrt.mpr (by linarith only[u.ubh]);have a1:=u.coefLN (a:=1) (b:=30) (c:=1600) (by decide) (by norm_num);rw[pow_one] at a1;linarith only[u.hL,a1,le_mul_of_one_le_left (pow_pos hl 30).le hh1])
include hm
set_option maxRecDepth 4096 in
lemma qvh {d k:ℕ} [NeZero d] [NeZero k] {hd:d ∣ u.D} {hk:k ∣ u.D}
   (hb:u.r ∣ k) (hk':j5 u<=k) (p:Pattern hd hk)
   {C a:ℝ} (hC:0<C) (hb':∀ w, |(p.b w:ℝ)| <= C)
   (h:Y7 u (width u s) d a (MA u) (E9 u C))
   (hc:2*a*u.L^2<=c.span (rows u))
   {j:(ND ℕ)} (q:Pas.HP D.S (HCoord d j)) (hj:Sized D.n j a)
   (x:u.Γ):
   dist (warp (t.act ((Frame.tor J q x).test p.gate)) (c.image m p.start))
     (c.image m (p.pos (D.arena.iso x)))<= DD u:=by
 obtain ⟨_,hsharp,hmatch⟩:=c.qJe hm _ hb p hb'
   (x:=D.arena.iso x) (Frame.qTl J h q hd hj x)
 have hv:=Frame.Bq J q hd hj x
 have ho:=uK hb p (D.arena.iso x)
 have hg r:=(hmatch r r AY).qEu (cQ u) (c.MZ hm ho _ _)
   hv.good hv.pure (hv.cost.trans hc) hsharp
 have hu:=(hv.eligible (H:=⊤) (g:=p.gate) (λ _=>trivial)).act t
 rw [show (Frame.tor J q x).twist _ _=(Frame.tor J q x).test p.gate from rfl] at hg
 simp_rw [← cut_warp hu] at hg
 refine (dist_gaussian (show 0<u.L by exact u.L_pos)
   ?_ (c.GU hm ho) hg).trans ?_
 · simpa [c.GU hm (p.start_orbit.mono hb)] using
     displ_warp (t.act ((Frame.tor J q x).test p.gate)) 0 (c.image m p.start)
 · simp only [sub_neg_eq_add]
   have he:=zJe hk' hC
   generalize jG u k C (E9 u C)=r at he ⊢
   (have hl:=u.L_pos
    have hp:(0:ℝ)<rows u:=by exact_mod_cast NeZero.pos _
    have k:(rows u:ℝ)/cells u<=1/u.L^30:=by
      have hc:(0:ℝ)<cells u:=by exact_mod_cast NeZero.pos _
      rw [div_le_div_iff₀ hc (by positivity),FU]
      exact (MX (pow_le_pow_right₀ u.L0 (show 30<=70 by decide)) hp.le).trans (BI u).1
    have a: √(16000000/u.L^6)<=1/(3*u.L^2):=by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      field_simp
      linarith only [u.ubL,one_le_pow₀ u.L0 (n:=2),pow_le_pow_right₀ u.L0 (show 1<=2 by decide),pow_one u.L]
    rw [MA] at he
    rw [DD,MA]
    refine (CZ (CZ a (show √_<=1/(3*u.L^2) from ?_)) a).trans_eq (by ring)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    refine (MX (MX (MX (CZ (CZ (CZ (CZ AY he) he) k) k) zero_le_two) (by positivity)) (by positivity)).trans ?_
    field_simp
    ring_nf
    simpa only[pow_zero,XU] using u.coefLN (a:=0) (b:=24) (c:=360) (by decide) (by norm_num))
variable(W:Workshop D s){M:Type}(l:Layout u M)
def A3(m:Meter (F t.Cut)) (l:Layout u M):=c.image m (center D.arena l)
omit hm [FlagTheory] in
lemma zB:Orbit (T9 u) (center D.arena l) :=
 (center_orbit ..).mono (T9 u)
set_option maxRecDepth 4096 in
lemma zGS (β:M->ℤ) (hβ:∀ i, |β i| <= u.r) (x:u.Γ):
   dist (warp (t.act (W.B9 J l β x)) (c.A3 m l))
    (m.act (l.shift (λi=>β i•x)) (c.A3 m l))<= DD u:=by
 rw [W.zGR,A3,c.Ts hm (zB l),
   <- funext (layout_pos D.arena l (u.lvl_dvd none) β x)]
 refine c.qvh hm J (T9 u) (by exact Nat.le_of_dvd u.D_pos (Q4 u)) (layoutPattern D.arena l _ β)
   (C:=u.X) (by exact u.X_pos) ?_ (qAl u W.pos) ?_
   (W.station none) (u.j_sized D.large W.pos none) x
 · intro w
   show |(β (l.mark w):ℝ)| <= u.r
   exact_mod_cast hβ _
 · simp only [jScale,span]
   (have hl:=u.L_pos;have hs:=W.pos;have r:(0:ℝ)<rows u:=(by exact_mod_cast NeZero.pos _);have g:(0:ℝ)<cells u:=(by exact_mod_cast NeZero.pos _);rw[width, <-mul_div_assoc,le_div_iff₀ g];refine(MX (BI u).2 (by positivity)).trans ?_;field_simp;ring_nf;simpa only[pow_zero,XU] using u.coefLN (a:=0) (b:=23) (c:=4) (by decide) (by norm_num))
end Canvas
namespace Canvas
def focus (m:Meter (F t.Cut)) (x:D.View->TapeBits->Grid u.D) :=
 c.prism.blocks.mix λv=>m.f u (bin (Q4 u) (D.lens v) (x v))
include hm
set_option maxRecDepth 4096 in
lemma qu7 {x:D.View->TapeBits->Grid u.D}
  (hx:∀ v,Orbit (Q4 u) (x v)):
  dist (c.prism.blocks.mix (λv=>pixel m (x v) v)) (c.focus m x) <= Z1 u:=by
 apply le_of_sq_le_sq _ (by (have:=u.L_pos;unfold Z1;positivity))
 rw [dist_comm,focus]
 simp only [pixel]
 rw [(c.ZC hm).dist_mix_f_sq u (λv=>(hx v).bin_balanced _)
  (λv=>((hx v).mono (rT u)).bin_balanced _)
  (λv=>bin_finer (rT u) _ _ (x v)),
  t.B8,FU,eU,eU,← mul_sub]
 exact zLO u
lemma qu9 {x:TapeBits->Grid u.D} (hx:Orbit (Q4 u) x):
  dist (c.image m x) (c.focus m (λ _=>x)) <= Z1 u :=
 c.qu7 hm (λ _=>hx)
variable{M:Type}(l:Layout u M){α:Type}
def pY (D:ActData E u) (l:Layout u M) (f:M->u.Γ) (v:D.View) :=
 shiftCenter D.arena l (rounded D.arena (Q4 u) (D.lens v) ∘ f)
set_option maxRecDepth 4096 in
lemma qvi (f:M->u.Γ):
   dist (m.act (l.shift f) (c.A3 m l)) (c.focus m (pY D l f)) ≤
     Z1 u+Z1 u:=by
 let x:=shiftCenter D.arena l f
 have hx:Orbit (dvd_refl u.D) x:=shiftCenter_orbit ..
 have hy (v):Orbit (dvd_refl u.D) (pY D l f v):=shiftCenter_orbit ..
 have ea:m.act (l.shift f) (c.A3 m l)=c.image m x :=
   c.Ts hm (zB l) _
 rw [ea]
 refine (dist_triangle ..).trans (CZ ?_
   (c.qu7 hm (λv=>(hy v).mono (Q4 u))))
 refine (qvb hm (c.ZC hm)
   (λv=>(hx.mono (T9 u)).bin_balanced (D.lens v))
   (λv=>((hy v).mono (T9 u)).bin_balanced (D.lens v))
   (λv=>hx.prob_ne_bin (T9 u) (D.lens v)
     (y:=pY D l f v) (rounded_dist D.arena l (Q4 u) _ f))).trans ?_
 (have hl:=u.L_pos;have hx:=u.X_pos;have hh:=u.h_pos
  have e:u.X*u.L^1000 <= j5 u:=(WK u).1
  have f:=e.trans (show (j5 u:ℝ)<=u.D by exact_mod_cast Nat.le_of_dvd u.D_pos (Q4 u))
  have b: √√(18*u.r*(1/(j5 u:ℝ)+3/u.D))<=1/u.L^90:=by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    refine (MX (CZ (one_div_le_one_div_of_le (by positivity) e) (ddU (by norm_num) (by positivity) f)) (by positivity)).trans ?_
    change 18*u.X*_<=_
    field_simp
    ring_nf
    simpa only [pow_zero,XU] using u.coefLN (a:=0) (b:=640) (c:=72) (by decide) (by norm_num)
  have d:1/u.L <= Z1 u:=one_div_le_one_div_of_le (by positivity) ((Real.rpow_le_rpow_of_exponent_le u.L0 (show (1/3:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _))
  rw [grain,Param.ratio]
  refine (MX (MX b (by positivity)) (by positivity)).trans (le_trans ?_ d)
  field_simp
  ring_nf
  have hh1:1 <= √u.h:=Real.one_le_sqrt.mpr (by linarith only[u.ubh]);have a1:=u.coefLN (a:=1) (b:=89) (c:=200) (by decide) (by norm_num);rw[pow_one] at a1;linarith only[u.hL,a1,le_mul_of_one_le_left (pow_pos hl 89).le hh1])
lemma Rv (x:D.View->TapeBits->Grid u.D) (z:TapeBits->α):
  cadd (c.focus m x) (m.f u z) =
   c.prism.blocks.mix (λv =>
    cadd (m.f u (bin (Q4 u) (D.lens v) (x v))) (m.f u z)):=by
 have h:=c.ZC hm
 rw [Blocks.mix_cadd,(h.fits_f u z).mix_const]
 · rfl
 · exact λ _=>h.fits_f u _
 ·exact λ _=>h.fits_f u _
variable(q:M->α)(hq:Balanced (q ∘ l.mark))(a:α->u.Γ)
include hq
lemma qkZ:
  cadd (c.focus m (λ _=>center D.arena l)) (m.f u (q ∘ l.mark)) =
   cadd (c.focus m (pY D l (a ∘ q))) (m.f u (q ∘ l.mark)):=by
 rw [c.Rv hm,c.Rv hm]
 refine HY _ (funext λv => ?_)
 let shift:=rounded D.arena (Q4 u) (D.lens v) ∘ (a ∘ q)
 have hx:=balanced_bin_joint D.arena l (Q4 u) (D.lens v) hq
 have hy:=balanced_shift_joint D.arena l (Q4 u) (D.lens v) hq shift
 exact (m.f_prod u hx).symm.trans ((m.f_congr u hx hy
  (rounded_joint_iff D.arena l (Q4 u) _ q a)).trans (m.f_prod u hy))
set_option maxRecDepth 4096 in
lemma absorb {Y} (hy:dist (c.A3 m l) Y<=4*Z1 u):
  let H:=cadd Y (m.f u (q ∘ l.mark))
  dist (m.act (l.shift (a ∘ q)) H) H<=fog u:=by
 let Z:=m.f u (q ∘ l.mark)
 let g:=l.shift (a ∘ q)
 have e:m.act g Z=Z :=
  (m.act_f_eq u hq g).trans (HY (m.f u) (funext λ _=>by simp [g]))
 have d (x y):dist (cadd x Z) (cadd y Z)<=dist x y:=by
  simpa using dist_cadd_le x Z y Z
 have d₁:=(c.qu9 hm
  ((center_orbit D.arena l).mono (Q4 u)))
 have d₂:=c.qvi hm l (a ∘ q)
 have d₃:dist (m.act g Y) (m.act g (c.A3 m l))<=4*Z1 u:=by
  rw [Meter.act,dist_gateAct,dist_comm]
  exact hy
 show dist (m.act g (cadd Y Z)) (cadd Y Z)<=_
 rw [show m.act g (cadd Y Z)=cadd (m.act g Y) (m.act g Z) from gateAct_cadd .., e]
 let F:=c.focus m (λ _=>center D.arena l)
 have left:dist (cadd (m.act g Y) Z) (cadd F Z) ≤
   4*Z1 u+(Z1 u+Z1 u):=by
  dsimp only [F,Z]
  rw [c.qkZ hm l q hq a]
  exact (d ..).trans ((dist_triangle ..).trans (CZ d₃ d₂))
 have right:dist (cadd F Z) (cadd Y Z) <= Z1 u+4*Z1 u :=
  (d ..).trans ((dist_triangle ..).trans (CZ ((dist_comm ..).trans_le d₁) hy))
 exact(dist_triangle ..).trans ((CZ left right).trans (by (rw[Z1,fog];linarith only[u.slackDivL XZ (1/3) (1/10) 11 (by norm_num) (by norm_num)])))
end Canvas
end
section
variable(u:Param)
def H4:=(2*C0)/rows u
lemma cS:0< H4 u:=by (unfold H4 C0;have hp:(0:ℝ)<rows u:=(by exact_mod_cast NeZero.pos _);positivity)
def ribbon:=Levels.uniform (rows u) (-C0) (H4 u) (cS u)
lemma TP:(ribbon u).lo = -C0:=Levels.uniform_lo ..
lemma NK:(ribbon u).hi=C0:=by
 rw [ribbon,Levels.uniform_hi,H4]
 have:(rows u:ℝ)≠0:=by exact NeZero.ne _
 field_simp
 ring
lemma zqw:(ribbon u).mesh<= H4 u :=
 Levels.mesh_le _ (cS u).le λ _=>(Levels.uniform_jump ..).le
lemma zqz (i:Fin (ribbon u).n):
  ribbon u i.succ=C0 - i.rev.val*H4 u:=by
 nth_rw 1 [← NK u]
 change -C0+i.succ.val*H4 u = -C0+rows u*H4 u - _
 have hi:i.rev.val+i.succ.val=rows u:=by
  change _=(ribbon u).n
  rw [Fin.val_rev,Fin.val_succ]
  omega
 rw [show (rows u:ℝ)=i.rev.val+(i.succ.val:ℝ) by exact_mod_cast hi.symm]
 ring
namespace Canvas
variable {u} [FlagTheory.{1}]
 {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
 {s:ℝ} (c:Canvas t (cells u) (width u s)) {M:Type}
def Kp (m:Meter (F t.Cut)) (l:Layout u M) (i:Fin (ribbon u).n) :=
 c.taper (rows u) i.rev.val (cut (c.A3 m l) (ribbon u i.succ))
def O7 (m:Meter (F t.Cut)) (l:Layout u M) :=
 (ribbon u).flagF (c.Kp m l)
variable(l:Layout u M)
lemma Om:(ribbon u).Supports (c.O7 m l) :=
 (ribbon u).supports_flag _
lemma qS:InCap (-C0) C0 (c.O7 m l):=by
 simpa only[TP,NK] using(c.Om l (m:=m)).cap
include hm
lemma zED:Antitone (c.Kp m l):=by
 intro i j hij
 refine c.taper_mono (antitone_cut _ ((ribbon u).strictMono.monotone
  (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev];omega) ?_
 exact c.MZ hm (zB l) _ _
lemma Wy (i):
  cut (c.O7 m l) (ribbon u i.succ)=c.Kp m l i :=
 (ribbon u).cut_flag (c.zED hm l) i
lemma zDi {f:D.script.R} (hf:f.Good D.n) (hz:f.cost D.n<=0)
  (h:∀ r,t.Stable f (cut (c.A3 m l) r)):
  ∀ r,t.Stable f (cut (c.O7 m l) r):=by
 refine (c.Om l).cases_cut (t.stable_top _) (t.stable_bot _) ?_
 intro i
 rw [c.Wy hm]
 exact c.stable_taper hf hz (i.rev.isLt.le.trans (cQ u)) (h _)
lemma zFO:Symmetric t l.y.bits (c.O7 m l) where
 gate _ hg:=c.zDi hm l (Op.good_gate _) (Op.cost_gate ..).le
  (c.qEN hm (zB l) (center_dep ..) hg)
 pure _ hf hz hp:=c.zDi hm l hf hz (c.zkl hm (zB l) hf hp hz)
lemma Rp {r:ℝ} (h: -C0<r) (h':r<=C0):
   ∃ (a:ℝ) (p:ℕ),cut (c.O7 m l) r =
     c.taper (rows u) p (cut (c.A3 m l) a) ∧
    p<=rows u/\a=C0 - p*H4 u/\r<=a/\a<=r+H4 u:=by
 obtain ⟨i,hil,hir⟩:=(ribbon u).exists_Ioc (by rwa [TP]) (by rwa [NK])
   (t:=r)
 rw [(c.Om l).gap i hil hir,c.Wy hm]
 refine ⟨_,_,rfl,i.rev.isLt.le,zqz u i,hir,?_⟩
 linarith only[hil,(show _ - _<=_ from ((ribbon u).jump_le i).trans (zqw u))]
set_option maxRecDepth 4096 in
lemma qu8:dist (c.O7 m l) (clip (c.A3 m l) (-C0) C0) <= Z1 u:=by
 have hl: -C0<=C0:=neg_le_self (by norm_num [C0])
 refine (dist_of_cuts hl (c.qS l) (inCap_clip _ hl)
   (ε:=rows u/(cells u:ℝ)+H4 u) ?_).trans ?_
 · intro r hr
   obtain ⟨a,p,e,hp,-,ha,h'⟩:=c.Rp hm l hr.1 hr.2
   rw [e,cut_clip,BJ hr.1.not_ge,SJ hr.2]
   refine (dist_triangle _ (cut (c.A3 m l) a) _).trans (CZ
     (c.dist_taper (cQ u) hp (c.MZ hm (zB l) ..)) ?_)
   rw [dist_comm]
   exact (gaussian_cut_lip (v:=2) (by norm_num) (c.GU hm (zB l))
     ha).trans (by linarith only [h'])
 · rw [sub_neg_eq_add]
   (have hl:=u.L_pos;have hp:=u.P_pos
    have hr:(0:ℝ)<rows u:=by exact_mod_cast NeZero.pos _
    have hc:(0:ℝ)<cells u:=by exact_mod_cast NeZero.pos _
    have r:(rows u:ℝ)/cells u<=1/u.L^70:=by
      rw [div_le_div_iff₀ hc (by positivity),FU]
      exact (BI u).1
    have b:H4 u<=1/u.L^70:=by
      rw [H4,div_le_div_iff₀ hr (by positivity),FU]
      have a:=(u.coefLN (a:=70) (b:=71) (c:=2*C0) (by decide) (by norm_num [C0])).trans (u.LpowP (by norm_num))
      exact a.trans ((le_self_pow₀ u.P0 (by norm_num [A])).trans (QK u).1)
    have f:1/u.L <= Z1 u^2:=by
      rw [Z1,div_pow,one_pow,pow_two (u.L^(1/3:ℝ)), <-Real.rpow_add hl]
      exact one_div_le_one_div_of_le (by positivity) ((Real.rpow_le_rpow_of_exponent_le u.L0 (show (1/3:ℝ)+1/3<=1 by norm_num)).trans_eq (Real.rpow_one _))
    refine Real.sqrt_le_iff.mpr ⟨by unfold Z1;positivity,le_trans ?_ f⟩
    have k:0<=C0+C0:=by norm_num [C0]
    refine (MX (MX (CZ r b) k) k).trans ?_
    field_simp
    norm_num [C0]
    linarith only[u.ubL,pow_le_pow_right₀ u.L0 (show 1<=69 by decide),pow_one u.L])
end Canvas
end
section
variable [FlagTheory.{1}]
 {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
 {s:ℝ} (c:Canvas t (cells u) (width u s)) (J:ArchKit D.arena)
 {M:Type} (l:Layout u M)
open Pas
namespace Canvas
private abbrev base (D:ActData E u) (l:Layout u M) :=
 λw=>snap (Q4 u) (center D.arena l w)
private abbrev initial (D:ActData E u) (l:Layout u M) :=
 λw=>Grid.inc (Q4 u) (base D l w)
omit [FlagTheory] in
private lemma Au:Balanced (base D l) :=
 ((center_orbit ..).mono (Q4 u)).snap_balanced
include hm
private lemma start:
  dist (c.image m (initial D l)) (m.f u (base D l)) <= Z1 u:=by
 have hx:Orbit (Q4 u) (initial D l) :=
  coarse_orbit _ (l.y.relabel D.arena.iso.toEquiv)
 have e:c.focus m (λ _=>initial D l)=m.f u (base D l):=by
  refine Eq.trans ?_ ((c.ZC hm).fits_f u (base D l)).mix_const
  exact HY c.prism.blocks.mix (funext λv=>m.f_congr u
   (hx.bin_balanced (D.lens v)) (Au (D:=D) l)
   (λx y=>by simp [bin,initial,project_inc]))
 rw [← e]
 exact c.qu9 hm hx
variable{j:(ND ℕ)}
omit hm in
def Source {B:SB.{0}} (m:Meter (F t.Cut)) (l:Layout u M) (q:HP D.S B)
  (Y:F t.Cut) (b:ℝ):Prop :=
 ∃ (z:Chamber) (f:D.script.R),z.On l.y.bits/\t.Auto l.y.bits f/\OnPort q f ∧
  f.cost D.n<=b/\Y=warp (t.act f) (m.eval z)
include J
set_option maxRecDepth 4096 in
lemma enlarge (hs:0<s) (hj:Sized D.n j (EA u s))
   (q:HP D.S (HCoord (j5 u) j)):
   ∃ Y,Source m l q Y s/\dist (c.A3 m l) Y<=4*Z1 u:=by
 let P n x:=∃ Y,Source m l q Y ((n:ℕ)*(2*EA u s*u.L^2)) ∧
   dist (c.image m x) Y <= Z1 u+n*DD u
 suffices h:P (2*VK u) (center D.arena l) by
   obtain ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩:=h
   exact ⟨Y,⟨z,f,hz,hf,hq,hc.trans (by (have h:(u.t:ℝ)<=u.L:=(by rw [L,h,X,r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];linarith only [MX Real.log_two_gt_d9.le (db5 (α:=ℝ) u.t),db5 (α:=ℝ) u.t]);have a:(↑(2*VK u):ℝ)<=4e10*u.L:=(by unfold VK B;push_cast;linarith only [h]);have hl:=u.L_pos;refine (GX a (by unfold EA;positivity)).trans ?_;unfold EA;field_simp;ring_nf;simpa only [pow_zero,XU] using u.coefLN (a:=0) (b:=2) (c:=80000000000) (by decide) (by norm_num [C0]))),e⟩,hd.trans (by (have h:(u.t:ℝ)<=u.L:=(by rw [L,h,X,r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];linarith only [MX Real.log_two_gt_d9.le (db5 (α:=ℝ) u.t),db5 (α:=ℝ) u.t]);have a:(↑(2*VK u):ℝ)<=4e10*u.L:=(by unfold VK B;push_cast;linarith only [h]);have hl:=u.L_pos;have h1:1/u.L <= Z1 u:=one_div_le_one_div_of_le (by positivity) ((Real.rpow_le_rpow_of_exponent_le u.L0 (show (1/3:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _));have h2:4e10/u.L <= Z1 u:=(by simpa only [Real.rpow_one,mul_one_div,Z1] using u.slackDivL XZ 1 (1/3) 4e10 (by norm_num) (by norm_num));have e:4e10*u.L*DD u=4e10/u.L:=(by rw [DD];field_simp);linarith only [GX a (show 0<= DD u by unfold DD;positivity),e,h2,h1,show 0<1/u.L by positivity]))⟩
 refine schedule (Q4 u) (zvB u) (l.y.relabel D.arena.iso.toEquiv) P ?_ ?_
 · have hb:m.Ch l.y.bits (m.f u (base D l)) :=
     m.ch_f u (Au (D:=D) l) ((center_dep ..).map _)
   obtain ⟨z,hz,he⟩:=hb
   refine ⟨m.f u (base D l),⟨z,1,hz,.one,.one,by simp,by rw [t.act_one,warp_one];exact he.symm⟩,?_⟩
   rw [ddF,zero_mul,add_zero]
   exact c.start hm l
 · rintro n p hg hb ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ x
   obtain ⟨x,rfl⟩:=D.arena.iso.surjective x
   let g:=(Frame.tor J q x).test p.gate
   have hv:=Frame.Bq J q (Q4 u) hj x
   have ha:t.Auto l.y.bits g:=hv.auto t hg
   have hon:OnPort q g:=⟨_,Frame.zJd ..⟩
   refine ⟨warp (t.act g) Y,⟨z,g*f,hz,ha.mul hf,hon.mul hq,
     (ha.good.cost_mul_le hf.good).trans ((CZ (hv.zG9 p.gate) hc).trans
      (le_of_eq (by push_cast;ring))), ?_⟩, ?_⟩
   · rw [e,t.act_mul ha.rat hf.rat,warp_mul ha.bij hf.bij]
   · have h:=c.qvh hm J (rT u) AY p (C:=1) daS
      (λw=>by exact_mod_cast hb w) (zvJ u hs)
      (by unfold span;(have hl:=u.L_pos;have r:(0:ℝ)<rows u:=(by exact_mod_cast NeZero.pos _);have g:(0:ℝ)<cells u:=(by exact_mod_cast NeZero.pos _);rw [EA,width, <-mul_div_assoc (rows u:ℝ),le_div_iff₀ g];refine (MX (BI u).2 (by positivity)).trans ?_;field_simp;ring_nf;simpa only [pow_zero,XU] using u.coefLN (a:=0) (b:=33) (c:=4) (by decide) (by norm_num [C0]))) q hj x
     refine (dist_triangle ..).trans ((CZ ((dist_comm ..).trans_le h)
      ((dist_warp ..).trans_le hd)).trans (le_of_eq (by push_cast;ring)))
omit J
variable{A B:SB.{0}}{q:HP D.S B}{l}{Y:F t.Cut}{b:ℝ}
omit hm [t.Valid] in
lemma Source.recipe (h:Source m l q Y b) (r):
  t.Recipe m l.y.bits (cut Y r):=by
 obtain ⟨z,f,hz,hf,-,-,rfl⟩:=h
 rw [cut_warp hf.bij]
 exact .map hf (.ray hz r)
lemma Source.ht (h:Source m l q Y b) (hb:0<=b) (r):
  t.ht (cut Y r)<=b:=by
 obtain ⟨z,f,-,hf,-,hc,rfl⟩:=h
 rw [cut_warp hf.bij]
 have he:=hm.cheap_eval z r
 refine (t.ht_map_le hf.good he.small).trans ?_
 rw [he.ht,zero_add]
 nth_rw 1 [show b=b*1 from (XU b).symm]
 exact mul_le_mul hc ((len_mono le_top).trans_eq t.len_top) (Cut.len_nonneg _) hb
lemma Source.fresh [HIdx A] [HIdx B] (h:Source m l q Y b) {p:HP D.S A}
  (ho:hpOrth p q) (r):
  t.Fresh p (cut Y r):=by
 obtain ⟨z,f,-,hf,hq,-,rfl⟩:=h
 rw [cut_warp hf.bij]
 exact((hm.Ef z r).fresh p).map hf.rat hq ho
end Canvas
end
variable [FlagTheory.{1}]
 {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
 {s:ℝ} (c:Canvas t (cells u) (width u s)) (J:ArchKit D.arena)
namespace Canvas
omit [t.Valid] [FlagTheory] in
set_option maxRecDepth 4096 in
lemma zGg (hs:0<s) {a b x y:ℝ} {p q:ℕ}
  (ha:a=C0 - p*H4 u) (hb:b=C0 - q*H4 u)
  (hx:x<=a) (hy:b<=y+H4 u) (h:blur u<=x-y):
  b<=a/\p<=q/\fund u s*(2*(x-y))<=c.span (q-p):=by
 have h₁:2*H4 u<=blur u:=by (have hp:=u.P_pos;have hr:=(QK u).1;have r:(0:ℝ)<rows u:=lt_of_lt_of_le (pow_pos hp _) hr;rw [H4,blur,←mul_div_assoc,div_le_div_iff₀ r (by positivity),FU];exact (u.coefP (by norm_num [A]) (by norm_num [C0])).trans hr)
 have h₂:b<=a:=by linarith only [hx,hy,h,h₁,cS u]
 have hpq:p<=q:=by
  rw [ha,hb,sub_le_sub_iff_left,mul_le_mul_iff_of_pos_right (cS u)] at h₂
  exact_mod_cast h₂
 have hpx:2*(x-y)<=(↑(q-p):ℝ)*(4*H4 u):=by
  rw [Nat.cast_sub hpq]
  linarith only [ha,hb,hx,hy,h,h₁]
 refine ⟨h₂,hpq,(MX hpx (jE _ hs).le).trans ?_⟩
 rw [mul_left_comm]
 exact MX (by (have hl:=u.L_pos;have r:(0:ℝ)<rows u:=(by exact_mod_cast NeZero.pos _);have hc:(0:ℝ)<cells u:=(by exact_mod_cast NeZero.pos _);rw[H4,fund,width,le_div_iff₀ hc];refine(MX (BI u).2 (by norm_num[C0];positivity)).trans ?_;field_simp;ring_nf;simpa only[pow_zero,XU] using u.coefLN (a:=0) (b:=26) (c:=C0*16) (by decide) (by norm_num[C0]))) (by positivity)
variable{M:Type}(l:Layout u M)
include hm
set_option maxRecDepth 4096 in
private lemma qEo (hs:0<s)
   {d:ℕ} [NeZero d] {L:Frame D d} {g:Grid d->Gate} {rel}
   (he:∀ a b,b<=a →
    c.Match L g rel (cut (c.A3 m l) a) (cut (c.A3 m l) b) (F2 u))
   {x y} (h:blur u<=x-y)
   {f:D.script.R} (hf:f.Good D.n) (hp:f.Pure)
   (hc:f.cost D.n<=fund u s*(2*(x-y)))
   (hl:Paint.Sharp (D:=D.script) L.point rel (wet D.script f) (width u s) (F2 u)):
   gap ((t.act (L.twist g f)).map (cut (c.O7 m l) x)) (cut (c.O7 m l) y) ≤
    F2 u+F2 u+F2 u:=by
 have hxy:y<=x:=dbt.mp (le_trans (by (have:=u.P_pos;unfold blur;positivity)) h)
 rcases le_or_gt y (-C0) with hy|hy
 · rw [(c.qS l).cut_top hy,gap_of_le le_top]
   (have:=u.P_pos;unfold F2;positivity)
 rcases lt_or_ge C0 x with hx|hx
 · rw [(c.qS l).cut_bot hx,Hom.map_bot,gap_of_le bot_le]
   (have:=u.P_pos;unfold F2;positivity)
 obtain ⟨a,p,ex,-,ha,hx',-⟩:=c.Rp hm l (hy.trans_le hxy) hx
 obtain ⟨b,q,ey,hq,hb,-,hy'⟩:=c.Rp hm l hy (hxy.trans hx)
 obtain ⟨hab,hpq,hc'⟩:=c.zGg hs ha hb hx' hy' h
 rw [ex,ey]
 exact(he a b hab).gap_taper (cQ u) hpq hq hf hp (hc.trans hc') hl
variable (W:Workshop D s) (i:Fin u.cap) (β:M->ℤ)
 (hβ:∀ z, |β z| <= u.r)
include hβ
set_option maxRecDepth 4096 in
private lemma qCJ:
   ∃ rel,Paint.Sharp (D:=D.script) (W.P7 J i).point rel (wet D.script (W.P7 J i).raw)
       (width u s) (F2 u) ∧
     ∀ a b,b<=a →
       c.Match (W.P7 J i) (gates D.arena l (u.lvl_dvd _) β) rel
         (cut (c.A3 m l) a) (cut (c.A3 m l) b) (F2 u):=by
 have loc:(W.P7 J i).Localized 0 (width u s) (F2 u) (radius u) :=
   Frame.qTk J (qCI u W.pos i) _ (u.lvl_dvd _)
     (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos) (by exact MX (pow_le_pow_right₀ u.L0 (by decide)) W.pos.le)
 obtain ⟨rel,h₁,h₂⟩:=c.qJe hm _ (T9 u)
   (layoutPattern D.arena l (u.lvl_dvd _) β) (C:=u.X)
   (λw=>by show |(β (l.mark w):ℝ)| <= u.r;exact_mod_cast hβ _) (x:=0) loc
 refine ⟨rel,h₁,λa b hab => ?_⟩
 rw [Pattern.pos_zero] at h₂
 have he:jG u u.D u.X (radius u)≤ F2 u:=by (have hl:=u.L_pos;have hp:=u.P_pos;have hx:=u.X_pos;have hh:=u.h_pos
                                            have hd:(u.D:ℝ)=u.P^B:=by rw [u.D_real,Param.P,←pow_mul]
                                            have h1:u.X*radius u<=1/u.P^(1800*A):=by
                                             rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),dbr]
                                             refine (dau u.XP (by positivity)).trans ?_
                                             rw [dbe,←pow_succ]
                                             exact pow_le_pow_right₀ u.P0 (by norm_num [A])
                                            have h2:3/(u.D:ℝ)<=1/u.P^(1800*A):=by rw [hd];exact u.divP (by norm_num [B,A]) (by norm_num)
                                            have b: √√(18*u.r*(u.X*radius u+3/u.D))<=1/u.P^(400*A):=by
                                             refine Real.sqrt_le_iff.mpr ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
                                             refine (mul_le_mul (dae u.XP (by norm_num:(0:ℝ)<=18)) (daQ h1 h2) (by rw [radius,hd];positivity) (by positivity)).trans ?_
                                             rw [←add_div,←mul_div_assoc,div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul,div_le_div_iff₀ (by positivity) (by positivity),dbr]
                                             rw [show 18*u.P*(1+1)=36*u.P by ring,dbd,dbe u.P,←pow_succ]
                                             exact u.coefP (by norm_num [A]) (by norm_num)
                                            rw [jG,grain,Param.ratio,F2]
                                            refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
                                            refine (dae (dae (dae b (by positivity)) (by positivity)) (by positivity)).trans ?_
                                            field_simp
                                            ring_nf
                                            have hh1:1 <= √u.h:=Real.one_le_sqrt.mpr (by linarith only [u.ubh]);have a1:=u.coefP (a:=A*320+1) (b:=A*400) (c:=1600) (by norm_num [A]) (by norm_num);rw [pow_succ] at a1;linarith only [a1,GX (u.hL.trans u.LP) (deK hp.le (A*320)),le_mul_of_one_le_right (deK hp.le (A*400)) hh1])
 obtain ⟨U,V,hU,hU',hUV,hX,hY⟩:=h₂ a b hab
 exact⟨U,V,hU,hU',hUV,hX.trans he,hY.trans he⟩
open Op
set_option maxRecDepth 4096 in
private lemma qEk (j k:Fin (rows u)) (r:ℝ):
   gap (((t.tiles W.K7).cell (t.act (W.B4 J l i β)) j k).map
    (cut (c.O7 m l) (r - half u k))) (cut (c.O7 m l) (r - blur u - half u j)) ≤
    F2 u+F2 u+F2 u:=by
 have eqn:(t.tiles W.K7).cell (t.act (W.B4 J l i β)) j k =
    t.act (block W.K7 j*W.B4 J l i β*block W.K7 k):=by
   rw [t.act_mul ((rat_block ..).mul (W.PQ ..).rat) (rat_block ..),
    t.act_mul (rat_block ..) (W.PQ ..).rat]
   rfl
 rw [eqn]
 rcases lt_or_ge k j with h|h
 · rw [(W.zGZ ..).zero h,t.act_zero,Hom.zero_map,gap_of_le bot_le]
   (have:=u.P_pos;unfold F2;positivity)
 rw [W.DL, <- Frame.zKL]
 obtain ⟨rel,hl,he⟩:=c.qCJ hm J l W i β hβ
 have hv:=W.mJ J i
 refine c.qEo hm l W.pos he ?_ (((good_block ..).mul hv.good).mul (good_block ..))
   (((pure_block ..).mul hv.pure).mul (pure_block ..))
   ((W.qCU .. |>.cost h).trans ?_) ?_
 · simp only [half,full,Pi.smul_apply,smul_eq_mul]
   linarith only [tilt_strictAnti.antitone h]
 · rw [depth,depth,← mul_sub,← MV]
   apply MX _ (jE _ W.pos).le
   simp only [half,full,Pi.smul_apply,smul_eq_mul]
   linarith only [show 0<=blur u by (have:=u.P_pos;unfold blur;positivity)]
 · rw [wet_mul _ ((pure_block ..).mul hv.pure) (pure_block ..),
    wet_mul _ (pure_block ..) hv.pure]
   exact(hl.mask_left _).mask_right _
set_option maxRecDepth 4096 in
lemma qX1:movement t J W l i β (c.O7 m l) (half u)<=tol u:=by
 let z:=(blocks t W).add (c.O7 m l) (half u)
 let f:=t.act (W.B4 J l i β)
 have cap:InCap (-r0) r0 z:=by
   apply Blocks.mix_cap
   have hr:2*C0<=r0:=by norm_num [C0,r0]
   intro j
   refine ((c.qS l).shift _).mono ?_ ?_ <;>
     simp only [half,full,Pi.smul_apply,smul_eq_mul] <;>
     linarith only [hr,tilt_large j,tilt_nonpos j]
 have hg (r):gap (cut (warp f z) r) (cut z (r-blur u)) ≤
     rows u*((rows u:ℝ)*(F2 u+F2 u+F2 u)):=by
   dsimp only [f,z]
   rw [cut_warp (W.zGV t J l i β).bij,Blocks.cut_add,Blocks.cut_add]
   rw [show blocks t W=(t.tiles W.K7).blocks from rfl]
   refine ((t.tiles W.K7).gap_glue ..).trans
     ((dci λj _=>dci λk _ =>
      c.qEk hm J l W i β hβ j k r).trans ?_)
   simp [MV]
 refine (dist_of_leakage (neg_le_self (by norm_num [r0,C0])) (cap.warp f) cap t.B8
   (len_warp _ _) (by (have:=u.P_pos;unfold blur;positivity)) hg).trans ?_
 rw [sub_neg_eq_add]
 (have hp:=u.P_pos;have hr:(0:ℝ)<rows u:=by exact_mod_cast NeZero.pos _
  have a:=(QK u).2
  have b:(rows u:ℝ)*(rows u*(F2 u+F2 u+F2 u))<=blur u:=by
    rw [F2,blur,←dbd,←pow_two]
    refine (GX (pow_le_pow_left₀ hr.le a 2) (by positivity)).trans ?_
    rw [←add_div,←add_div,mul_pow,←pow_mul,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),FU,mul_right_comm _ _ (u.P^(44*A)),dbd _ _ (u.P^(44*A)),←pow_add]
    rw [mul_right_comm _ _ (1+1+1)]
    exact u.coefP (by norm_num [A]) (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨by rw [tol];positivity,?_⟩
  have ar:0<=r0+r0:=by norm_num [r0,C0]
  refine (MX (MX (CZ (MX b ar) AY) zero_le_two) ar).trans ?_
  rw [blur,tol]
  field_simp
  ring_nf
  linarith only[u.coefP (a:=A*40) (b:=A*44) (c:=4*r0+8*r0^2) (by norm_num[A]) (by norm_num[r0,C0])])
omit hβ in
set_option maxRecDepth 4096 in
lemma qpw {Y} (hy:dist (c.A3 m l) Y<=4*Z1 u):
  Comparator t J W l Y (c.O7 m l) where
 symm:=c.zFO hm l
 motion:=c.qX1 hm J l W
 close:=(dist_triangle ..).trans ((CZ (c.qu8 hm l)
  ((dist_clip_le ..).trans hy)).trans (by (rw[Z1,mist];linarith only[u.slackDivL XZ (1/3) (1/4) 5 (by norm_num) (by norm_num)])))
end Canvas
variable (W:Workshop D s)
 {M:Type} (l:Layout u M)
namespace Canvas
open Pas
include hm
lemma zcr:Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.A3 m l) (m.f u l.y)=2:=by
 have hx:=zB (D:=D) l
 have hb:=c.ZC hm
 have hd:dist (m.f u l.y) (c.A3 m l)^2 =
   Real.log (Nat.card u.Γ)/u.h - 2:=by
  rw [← (hb.fits_f u l.y).mix_const,A3,image]
  unfold pixel
  rw [hb.dist_mix_f_sq u (λ _=>l.y.balanced) (λ _=>hx.bin_balanced _),
   t.B8,FU,sub_div,Ee]
  intro v x y h
  simp only [bin,center,h]
 have hs:size (c.A3 m l)^2=2:=c.size_image hm hx
 rw [dist_sq_eq,m.size_f_sq u l.y.balanced,t.B8,hs] at hd
 rw[pair_comm];linarith only[hd]
variable{Y:F t.Cut}(hy:dist (c.A3 m l) Y<=4*Z1 u)
include hy
set_option maxRecDepth 4096 in
lemma correlation:1<=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (m.f u l.y):=by
 let Z:=clip Y (-C0) C0
 have hx:displ 0 (c.A3 m l)=gaussianReal 0 2 :=
  c.GU hm (zB l)
 have hd:dist (c.A3 m l) Z<=1/10^10 :=
  (dist_triangle ..).trans ((CZ (tail (show 0<C0 by norm_num [C0]) hx)
    ((dist_clip_le ..).trans hy)).trans (by (have he:4*Z1 u<=1/1e15:=(by rw [Z1,← mul_div_assoc,XU];exact (div_le_div_iff₀ (Real.rpow_pos_of_pos u.L_pos _) (by norm_num)).mpr (by rw [FU];exact u.coefL (by norm_num) (by norm_num)));refine (CZ AY he).trans ?_;rw [← le_sub_iff_add_le];apply Real.sqrt_le_iff.mpr;norm_num [C0])))
 have hs:size (m.f u l.y)<=10^6:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [m.size_f_sq u l.y.balanced,t.B8, <- Param.g]
  (rw [u.g_real,mul_div_cancel_right₀ _ u.h_pos.ne'];norm_num)
 have h:=(ddj.mp (abs_pair_sub_left (c.A3 m l) Z (m.f u l.y))).2.trans
  (mul_le_mul hd hs (size_nonneg _) (by positivity))
 rw [c.zcr hm] at h
 linarith only[h]
variable {B:SB.{0}} [HIdx B] (q:HP D.S B)
 (ho:hpOrth W.port q) (hs:Source m l q Y s)
include ho hs
set_option maxRecDepth 4096 in
lemma seed:Seed t m J W l Y where
 source:=by
  obtain ⟨z,f,hz,hf,-,-,e⟩:=hs
  exact ⟨z,f,hz,hf,e⟩
 recipe_Y:=hs.recipe
 fresh_Y:=hs.fresh hm ho
 size_Y:=by
  have hx:size (c.A3 m l)<=3/2 :=
   le_of_sq_le_sq ((c.size_image hm (zB l)).trans_le (by norm_num)) (by positivity)
  exact (size_triangle ..).trans ((CZ ((dist_comm ..).trans_le hy) hx).trans
   (by linarith only [show 4*Z1 u<=1/2 by (have he:4*Z1 u<=1/1e15:=(by rw [Z1,← mul_div_assoc,XU];exact (div_le_div_iff₀ (Real.rpow_pos_of_pos u.L_pos _) (by norm_num)).mpr (by rw [FU];exact u.coefL (by norm_num) (by norm_num)));linarith only [he])]))
 correlation:=c.correlation hm l hy
 absorb q hq a:=c.absorb hm l q hq a hy
 B9 β hβ x:=by
  refine (dist_triangle4 ..).trans ((CZ (CZ
   ((dist_warp ..).trans_le ((dist_comm ..).trans_le hy))
   (c.zGS hm J W l β hβ x))
   ((dist_gateAct ..).trans_le hy)).trans (by (have hl:=u.L_pos;have e:=u.slackDivL XZ (1/3) (1/10) 16 (by norm_num) (by norm_num);have t:=u.slackDivL XZ 2 (1/10) 2 (by norm_num) (by norm_num);unfold Z1 DD fog;rw[← Real.rpow_natCast u.L 2,Nat.cast_ofNat];linarith only[e,t])))
omit hy
set_option maxRecDepth 4096 in
lemma zDD (hB:SmallPort B D.n):Start t m W Y ((ribbon u).round Y):=by
 have h:=(ribbon u).supports_round Y
 refine ⟨⟨h.simple,by simpa only [TP,NK] using h.cap,
   ⟨l.y.bits,h.cases_cut .top .bot (λi => ?_)⟩, ?_⟩, ?_, ?_⟩
 · rw [Levels.cut_round]
   exact hs.recipe _
 · refine ⟨_,hpPair W.port q ho,
     ((WV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small).prod hB,
     λp hp=>⟨?_,h.cases_cut .top .bot (λi => ?_)⟩⟩
   · simpa using hp.sub_right hpFst
   · rw [Levels.cut_round]
     exact hs.fresh hm (by simpa using hp.sub_right hpSnd) _
 · have d:=(ribbon u).dist_round_clip Y
   rw [t.B8,Real.sqrt_one,FU,TP,NK] at d
   exact d.trans ((zqw u).trans (by (have hr:=(QK u).1;have hp:=u.P_pos;have hl:=u.L_pos;rw [H4,mist];apply (div_le_div_iff₀ (lt_of_lt_of_le (pow_pos hp _) hr) (Real.rpow_pos_of_pos hl _)).mpr;rw [FU];refine (MX (Real.rpow_le_rpow_of_exponent_le u.L0 (show (1/4:ℝ)<=1 by norm_num)) (by norm_num [C0]:0<=2*C0)).trans ?_;rw [Real.rpow_one];refine (MX u.LP (by norm_num [C0]:0<=2*C0)).trans (le_trans ?_ hr);simpa only [pow_one] using u.coefP (a:=1) (b:=45*A) (c:=2*C0) (by norm_num [A]) (by norm_num [C0]))))
 · rw [h.spread_eq t.ht_bot,t.ht_top,mul_zero,zero_add]
   simp_rw [Levels.cut_round]
   refine (dci λi _=>MX (hs.ht hm W.pos.le _)
     ((ribbon u).jump_pos i).le).trans ?_
   rw [← deu,Levels.sum_jump,TP,NK,sub_neg_eq_add]
   (have hl:=u.L_pos;rw[fund,mist,div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),WU (C0+C0),dbd];apply MX _ W.pos.le;rw[← Real.rpow_natCast (u.L^(1/4:ℝ)) 2, <- Real.rpow_mul hl.le, <- Real.rpow_natCast u.L 4];simpa only[FU] using u.slackL XZ ((1/4)*(2:ℕ)) (4:ℕ) (C0+C0) (by norm_num) (by norm_num[C0]))
end Arch.Canvas
open RankCircuits NSA Jets Arch
set_option maxRecDepth 4096 in
lemma qfB [FlagTheory.{1}]:ArchTheory where
 prepare {E u D S} t _ m J {s} W {M} l N _ hm hN:=by
  let j:=dyLen D.n (EA u s)
  have hj:Sized D.n j (EA u s):=dyLen_spec D.large (by (have:=W.pos;have:=u.L_pos;unfold EA;positivity))
  have hB:SmallPort (HCoord (j5 u) j) D.n :=
   (SmallPort.grid D.large (pX u)).prod hj.small
  obtain ⟨q,ho⟩:=D.room.fresh
   ((WV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small) hB W.port
  obtain ⟨c⟩:Nonempty (Canvas t (cells u) (width u s)) :=
   Canvas.nonempty _ (by (have:=W.pos;have:=u.L_pos;unfold width;positivity)) (NeZero.pos _)
  obtain ⟨Y,hs,hy⟩:=c.enlarge hm J l W.pos hj q
  exact ⟨Y,descent (charge t J W l) hm
   (c.seed hm J W l hy q ho hs)
   (Canvas.zDD hm W l q ho hs hB)
   (c.qpw hm J l W hy) hN⟩
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.ad-> aD,NSA.Pin21.ask-> aA,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Init
section
open RankCircuits Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
section
open SaleRow
namespace Port
variable{u:Port}
 {X Y:u.z.C.Obj} {X' Y':HPrime->u.z.H.Obj}
 {a:u.z.curve.Bundle X X'} {b:u.z.curve.Bundle Y Y'}
lemma zlj(h:RC.Fits a)(n):RC.Fits (a.rack n):=by
 induction n with
 | zero=>exact h
 | succ _ ih=>exact h.prod ih
lemma zli(a:u.z.curve.Bundle X X'){n}(f:Fin (n+1)->(hH X Y))(i:Fin (n+1)):
   ∃e,(stripe f).comp e=f i /\ ∃e',a.Arrow (a.rack n) e e':=by
 induction n with
 | zero=>
   rw[show i=0 by omega]
   exact⟨_,(f 0).comp_id,_,a.arrow_id⟩
 | succ n ih=>
   change ∃e,((f 0).copair (stripe (λj=>f j.succ))).comp e=f i ∧
     ∃e',a.Arrow (a.prod (a.rack n)) e e'
   refine Fin.cases ?_ (λj=> ?_) i
   ·exact⟨_,by apply HX.Hom.ext;intro z0;simp,_,a.arrow_inl (a.rack n)⟩
   · obtain⟨e,h,e',k⟩:=ih (λj=>f j.succ) j
     refine⟨_,?_,_,(a.arrow_inr _).comp k⟩;rw[<-h];apply HX.Hom.ext;intro z0;simp
set_option maxHeartbeats 480000 in
lemma qz6{ι:Type}[Fintype ι]{n}{A B:u.W.Bundle}(l:u.rc.Link a A)(m:u.rc.Link b B)(f:Fin (n+1)->(hH X Y)){c:ℝ}(h:(lE 2 ((a.rack n).pole b (stripe f)) (u.z.G.ofReal c)))(col:ι->((RFS.Stage.Obj.Hom A.obj B.obj)))(lift:∀i, ∃j,col i=l.cold.map m.cold (f j)):
  (WC.Bundle.pi λ _:ι=>A).Fee B (∑ i,(col i).comp (Stage.Obj.eval (λ _=>A.obj) i)) c:=by
 obtain⟨T,⟨k⟩⟩:=u.rc.has _ (zlj l.fits n);let g:=k.cold.map m.cold (stripe f)
 have s (i:ι):∃d,col i=g.comp d/\A.Integral T d:=by
  obtain⟨j,r⟩:=lift i;obtain⟨e,t,_,p⟩:=zli a f j;refine⟨_,?_,l.integral k e (by exact(RC.zeL (G:=u.z.G) (x:=a.pole (a.rack n) e) (y:=0) (g:=u.z.roof.h.v) p.pole).le)⟩
  rw[r,<-t];exact l.cold.map_comp k.cold m.cold _ _
 choose d hd hI using s
 have e:(∑ i,(col i).comp (Stage.Obj.eval (λ _=>A.obj) i)) =
   g.comp (∑ i,(d i).comp (Stage.Obj.eval _ i)):=by
  rw[Stage.Obj.Hom.comp_sum];apply Finset.sum_congr rfl;intro i _;rw[hd];rfl
 refine Eq.mpr (HY (λf=>(WC.Bundle.pi λ _:ι=>A).Fee B f c) e) ?_
 exact(k.fee m _ h).comp_integral
  (WC.Bundle.Integral.sum λi _=>(hI i).comp (WC.Bundle.integral_eval (λ _=>A) i))
end Port
end
lemma QQ{s t:Stamp}(h:t.Thin s):t<=s:=
 ⟨by rw[h.1];exact λ _ x=>x,h.2⟩
namespace Cutting
variable(u:Cutting)
abbrev sq:RFS.Square u.d where
 W:=u.W
 menu:=⊤
 slot s:=u.plate s
 full s:=u.full s
 V w:=(u.band w).B
 neutral w:=(u.band w).semistable
 ev s w:=(u.band w).ev s
 ev_integral s w:=u.ev_integral s w
 surj s:=⟨s.val.width,(u.band _).ev_surj s (by
  rw[screen,max_eq_left s.val.width_pos.le])⟩
 inj s w h:=(u.band w).ev_inj s (by
  rw[screen];exact std_le.mpr (deG h s.val.width_pos.le))
 send:=u.SK
 send_integral h _ _ k:=(u.tracking h k).integral
 ev_send s _ h _ _ k:=(u.tracking h k).eval s
 radix q _ _ _ hd hw h:=by
  obtain⟨s⟩:=Splice.exists_of u q hd hw h.symm;exact s.radix
 res s t:=u.res s t
 rhot s t:=u.rhot s t
 res_ev h w:=(u.band w).res_ev (QQ h)
 res_act h _ k:=u.res_act (QQ h) k
 rsync h:=u.rsync (QQ h)
 rhot_base h v:=(u.spec (QQ h) 0 0 v).sends
 rhot_enf h v:=(u.spec_sep (QQ h) 0 0 v).sends
 V_vol:=u.vol
 slot_vol s:=u.volume s
lemma Cd(v)(s:u.sq.menu)(w):
  u.sq.hotEval v s w=(u.band w).ey s v:=
 ((u.band w).sync s w v).hot
def seat(s:Stamp):u.sq.menu:=⟨s,trivial⟩
end Cutting
variable{u:Cutting}
namespace Strip.Align
variable{x y}{X:Strip u x}{Y:Strip u y}(i:X.Align Y)
abbrev warm(v):=X.B.hot Y.B i.hom v
lemma spec(v):X.B.Spec Y.B i.hom v (i.warm v):=i.integral.specialize v
lemma onto(v)(a)(ha:a∈Y.B.base v):∃b∈X.B.base v,i.warm v b=a:=
 ⟨_,(i.flip.spec v).sends ha,((i.spec v).sync.rightInverse (i.flip.spec v).sync
  i.iso.apply_symm_apply) a⟩
lemma eye(s v a):Y.ey s v (i.warm v a)=X.ey s v a:=by
 have t:=(Y.sync s 0 v).comp (i.spec v).sync;rw[show(Y.ev s).comp i.hom=X.ev s from Stage.Obj.Hom.ext (i.eval s)] at t;exact DFunLike.congr_fun (t.unique (X.sync s 0 v)) a
end Strip.Align
namespace Splice
variable{v:FinPlace u.d.K}{d n w}(s:Splice u v.1 d n w)
abbrev cut:(RFS.Tower.Hom (s.Z.B.loc v) (s.X.B.loc v)):=
 (s.Z.link.hot v).map (s.X.link.hot v) (u.z.cut (std v.1) s.z s.x)
lemma qrx:s.cut.comp (s.X.vy s.Z 1 v)=(s.X.B.loc v).id:=by
 rw[cut,Strip.vy,<-ddB,
  u.z.cut_vy (u.has v.1) s.X.width s.Z.width s.le,
  RC.Heat.Link.map_id]
lemma qrr:s.cut.comp ((u.band n).vy s.Z s.mat v)=0:=by
 rw[cut,Strip.vy,<-ddB,mat,
  u.z.cut_shift_zero (u.has v.1) (u.band n).width s.Z.width (.of_le s.sum_le)
   s.X.width (.of_le s.fare.ge),RC.Heat.Link.map_zero]
variable(T:Tape u.sq)[T.Valid]
abbrev gate:(RFS.Stage.Obj.Hom s.Z.B.obj ((u.band d).B.obj)):=
 (T.digit v.1 d w).comp s.full.hom
abbrev glow:(RFS.Tower.Hom (s.Z.B.loc v) ((u.band d).B.loc v)):=
 (u.sq.hotDigit T v d w).comp (s.full.warm v)
lemma qEW:
  s.Z.B.Sync (u.band d).B (s.gate T) v (s.glow T):=by
 have h:(u.band w).B.Integral (u.band d).B (T.digit v.1 d w):=T.digit_integral ..
 exact(h.specialize v).sync.comp (s.full.spec v).sync
lemma qES:(s.gate T).comp s.pre=s.left.hom:=by
 have h:=T.digit_prefix v.1 d s.d_le;rw[T.digit_self] at h;apply Stage.Obj.Hom.ext;intro a;change T.digit v.1 d w (s.full.hom (s.pre a))=_;rw[s.ziD];exact DFunLike.congr_fun h _
lemma qEM:(s.gate T).comp s.hop=0:=by
 have h:=T.digit_ker v.1 s.d0 w;rw[show w-d=n by rw[<-s.total,ddc]] at h
 apply Stage.Obj.Hom.ext;intro a;change T.digit v.1 d w (s.full.hom (s.hop a))=0;rw[s.qIa,<-Stage.Obj.Hom.mem_ker,h];exact Stage.Obj.Hom.mem_range.mpr ⟨a,rfl⟩
lemma digit(c):
  u.sq.hotDigit T v d w (s.full.warm v c)=s.left.warm v (s.cut c):=by
 have h:=s.X.qyT s.Z s.zdE v;have j:=(u.band n).qyT s.Z s.zdF v
 have p:(s.glow T).comp (s.X.vy s.Z 1 v)=s.left.warm v:=by
  have k:=(s.qEW T).comp h;rw[show s.X.vx s.Z 1=s.pre from rfl,s.qES] at k;exact k.unique (s.left.spec v).sync
 have q:(s.glow T).comp ((u.band n).vy s.Z s.mat v)=0:=by
  have k:=(s.qEW T).comp j;rw[show(u.band n).vx s.Z s.mat=s.hop from rfl,s.qEM] at k;exact k.unique (WC.Bundle.spec_zero ..).sync
 change s.glow T c=_
 obtain⟨a,b,rfl⟩:=WC.Bundle.spanning s.X.semistable (u.band n).semistable s.Z.semistable
  s.ziE.integral s.qIb.integral h j s.bijective c
 rw[map_add,map_add s.cut]
 simp only[<-ddL (f:=s.X.vy s.Z 1 v),
  <-ddL (f:=(u.band n).vy s.Z s.mat v),
  s.qrx,s.qrr,p,q]
 simp
end Splice
end
section
open RankCircuits.NSA.Pin21 RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace Cutting
lemma qkq{n:ℕ}(a:Fin n->ℝ):
  hsum (Lift.map a)=std (∑ i,a i):=by
 obtain⟨j,_,_⟩:=exists_rep_hy (std (0:ℕ));have k:=rep_std j (Fin n)
 have m:=rep_heval k
  (HMeasure.rep_count k (HFinset.rep_allS k (inferInstance:HFinite (fixed (Fin n))).out (λ _=>inferInstance)))
  (Lift.map a) (λ _=>a) (λ _ _ _ h=>Lift.rep_map a h)
 refine(m.eq_iff (rep_std j (∑ i,a i))).mpr (Eventually.of_forall λi=> ?_);rw[ddO];apply Finset.sum_congr _ (λ _ _=>rfl);ext;simp
lemma qjA{s t:Stamp}(h:s.Apart t):(lip s).Apart (lip t):=by
 rcases h with h|h
 · left;(refine(askSt start _).use ?_;rintro _);exact h
 ·right;(refine(askSt start _).use ?_;rintro _);exact h
set_option maxHeartbeats 460000 in
lemma joint(u:Cutting){n:ℕ}(s:Fin n->Stamp)(h:Pairwise (λi j=>(s i).Apart (s j))){w:ℝ}(hw:w = ∑ i,(s i).width)(x)(k:∀i,(u.band w).ev (s i) x=0):x=0:=by
 let f(i:fixed (Fin n)):Slot:=(by refine(im (ad pS i) _).pick ?_;exact(λR=>s R.2))
 have t(i):f (std i)=lip (s i):=by unfold f;(refine(askAt pS _).use ?_;rintro _);rfl
 have l(i:fixed (Fin n)):∃a,i=std a:=
  Setup.yL Set.finite_univ (by(refine(ask (ad pS i) _).use ?_;rintro⟨_,i⟩);trivial)
 have v(i):u.z.Live (f i):=by
  obtain⟨i,rfl⟩:=l i;rw[t];exact u.Q0 _
 have d:∀i j,i≠j->(f i).Apart (f j):=by
  intro i j hij;obtain⟨i,rfl⟩:=l i;obtain⟨j,rfl⟩:=l j;rw[t,t];have a:=h (show i≠j from λe=>hij (HY std e));exact qjA a
 have mu:(λi=>(f i).mu)=Lift.map (λi=>(s i).width):=by
  funext i;obtain⟨i,rfl⟩:=l i;rw[t,Play.DG]
  (refine(askSt start _).use ?_;rintro _);rfl
 have p:hsum (λi=>(f i).mu)=screen w:=by
  have y:0<=w:=hw ▸ dd2 (λi _=>(s i).width_pos.le);rw[screen,max_eq_left y,hw,mu,qkq]
 have r:lL f:=by unfold f;exact J1 _
 have m:lL (λi=>(f i).mu):=by
  rw[mu];exact T4 λ _ _ h=>U2 _ h
 have g:=u.z.ev_pi_inj (u.band w).width r v d (by
  rw[Scale.sum_res m (λi=>by
   obtain⟨i,rfl⟩:=l i;rw[t,Play.DG]
   exact J2 _ _),p])
 obtain⟨x,rfl⟩:=(u.band w).link.cold.pin.surjective x
 have:x=0:=by
  apply g;apply HX.Obj.El.pi_ext;intro i;have b:lL (λi=>u.z.X (f i)):=T4 λ _ _ q=>u.z.legal_X.map (r.map q)
  have c:lL (λi=>u.z.ev (f i) (screen w)):=
   T4 λJ _ q=>(u.z.legal_ev.map (r.map q)).app (C4 _ J)
  rw[Hom.eval_pi b c,Hom.eval_pi b c];obtain⟨i,rfl⟩:=l i;rw[t];apply(u.tile (s i)).cold.pin.injective;have z:=k i
  erw [Strip.ev,RC.Cold.Link.map_pin] at z
  rw[dc8,map_zero];exact z
 rw[this,map_zero]
end Cutting
end
open RankCircuits Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace Cutting
variable(u:Cutting)
section
variable(C D:u.Channel)
def eA:u.sq.Sections:=
 λw=>(u.band w).link.cold.cut (C.mix _)
def xQ(s:u.sq.menu):(u.sq.slot s).obj.Cut:=
 (u.tile s).cold.cut (C.mix _)
lemma qRB:HasSt C.level (sts C.level):=
 has_sts (M4 C.qRz C.level_le)
lemma OU(w):
  len (u.eA C w)=max w 0*sts C.level:=by
 have h:=(u.band w).link.cold.st_len (C.mix _);rw[C.Fc (u.band w).width,show u.z.G.res (screen w)=_ from u.z.G.res_std (max w 0)] at h;exact h.unique ((dcM _ _).mul (u.qRB C))
lemma qRh(s):
  len (u.xQ C s)=s.val.width*sts C.level:=by
 have h:=(u.tile s).cold.st_len (C.mix _)
 rw[C.Fc (u.Q0 s).mu,
  show u.z.G.res (lip s).mu=u.z.G.ofReal s.val.width by rw[Play.DG,ddP]] at h
 exact h.unique ((dcM _ _).mul (u.qRB C))
lemma qRb:
  len (u.eA C 1⊓u.eA D 1) =
   sts (ravg λi=>(C.crop 1 i⊓D.crop 1 i).dim):=by
 have h:=(u.band 1).link.cold.st_len (C.mix _⊓D.mix _);rw[RC.Cold.Link.cut_inf,C.quD D (u.band 1).width] at h;rw[<-show screen 1=1 by unfold screen;(refine(askAt pS _).use ?_;rintro _);simp]
 exact h.sts_eq.symm
lemma Bd(s w):
  (u.sq.ev s w).map (u.eA C w)<=u.xQ C s:=by
 have h:=(u.tile s).cold.cut_mono (C.qyF (u.Q0 s) (u.band w).width);rw[(u.band w).link.cold.cut_image] at h;exact h
lemma zMi{A}(h:C.Wave D A)(s):
  ((u.sq.slot s).vert A).map (u.xQ C s)<=u.xQ D s:=by
 have k:=(u.tile s).cold.cut_mono (h (u.Q0 s));rw[(u.tile s).cold.cut_image,<-u.Tj] at k;exact k
lemma qr8(w):(u.sq.V w).deg (u.eA C w)=0:=
 (u.band w).link.neutral (λU=> .of_le (u.z.sec_upper U))
  (.of_le (neg_nonpos.mp ((u.z.sec_lower _).trans_eq (C.qIF (u.band w).width))))
end
def overhead(κ:ℝ):=1+6*factor κ
def book:GaugeBook u.toPlay u.sq u.rc where
 slip s:=(u.tile s).slip
 res _:=rfl
lemma zHs:u.sq.qc6 (overhead u.κ):=by
 intro s hs t h;apply(u.upper t t.val.width).trans
 have nu:t.val.nu<=1:=by
   rw[<-t.val.rate_mul,h.rate]
   exact(MX h.width_le s.rate_pos.le).trans
     ((s.rate_mul).le.trans hs.nu)
 have a:t.val.a=s.t:=by rw[h.1,hs.1]
 calc
   _<=s.t*1+6*(factor u.κ*s.t):=by
     apply CZ (mul_le_mul (h.width_le.trans hs.width) nu t.val.nu_pos.le s.t_pos.le);apply MX _ (by norm_num)
     rw[ceiling,a,UK s.t_pos,AK,<-pow_two]
     exact MX
       (pow_le_pow_left₀ t.val.t_pos.le h.2 2) u.factor_pos.le
   _=_:=by unfold overhead;ring
def budget(κ:ℝ):=2*overhead κ+32
lemma zbp{κ:ℝ}(h:10^12<=κ):0<=overhead κ:=by
 unfold overhead factor;linarith
lemma zaG{κ:ℝ}(h:10^12<=κ):1<=budget κ:=by
 unfold budget;linarith[zbp h]
lemma opens[WearTheory](r:Room u.d.S u.d.n):Opening (budget u.κ) u.d u.sq.fee:=
 WearTheory.opening u.toPlay u.sq u.rc r rfl u.book (zbp u.big) u.zHs
end Init.Cutting
section
open RankCircuits NSA Growth HX
namespace RC.Heat.Link
variable{G:sC}{κ:HX.Sig G}{H:HX G κ}[H.Rolls]{B:G.R}{D:Stage}{M:D.Motion}[D.Strict]
variable{read:∀X:H.Obj,X.Sub->X.Sub->G.R}
 {P:Heat H B read M}
 {X Y Z:H.Obj} {x y z:Tower M}
lemma zq8(l:P.Link X x)(m:P.Link Y y)(n:P.Link Z z){d e:G.R}{r s:ℝ}(hd:HasSt d r)(he:HasSt e s)(hr:0<=r)(hs:0<=s){f:(hH X Y)}{g:(hH X Z)}(h:f.preimage (Y.rollIm d)<=g.preimage (Z.rollIm e)){a}(ha:a∈l.base)(hfa:l.map m f a∈m.base.down r):
  l.map n g a∈n.base.down s:=by
 have b:=brief_rollIm Y hd.bdd;have c:=brief_rollIm Z he.bdd;rw[<-m.lat_rollIm hd hr] at hfa;rw[<-n.lat_rollIm he hs]
 exact((l.mem_preimage n g c a).mp
  (l.lat_le (b.preimage f) h ((l.mem_preimage m f b a).mpr ⟨ha,hfa⟩))).2
end RC.Heat.Link
namespace Init
open RankCircuits.Square
open Play (lip)
variable{u:Cutting}
lemma zHW(u:Cutting)(s:Stamp)(v):
  ((u.tile s).hot v).base=(u.plate s).base v:=
 ((u.tile s).link 0).base v
namespace Splice
variable{v:FinPlace u.d.K}{d n w}(s:Splice u v.1 d n w)
def orb(a b:ℝ):=
 (s.X.link.hot v).map (s.X.link.hot v) (u.z.arc (std v.1) s.x (std a) (std b))
lemma arc(t:Stamp){r:ℝ}(hr:0<=r)(h:d+r*t.b<t.t*Real.log v.1.val){c}(hc:c∈s.Z.B.base v)(k:s.Z.ey t v c∈((u.plate t).base v).down r):
  s.orb t.a t.b (s.cut c)∈(s.X.B.base v).down r:=by
 have j:s.x+std r*(lip t).b<=(lip t).t*HPrime.log (std v.1):=by
  rw[Play.Wg,Play.YJ,Play.Yg]
  exact le_of_not_gt (λg=>((s.cost.add ((M3 r).mul (M3 t.b))).lt
   ((M3 _).mul (M3 _))).mp h (.of_le g.le))
 have g:=u.z.ey_prefix_eq (u.Q0 t) (u.has v.1) s.Z.width s.X.width s.le
  (e:=s.e) (by rw[s.fare];exact .refl _) (h:=std r) (J2 _ _) (.of_le j)
 rw[ddP,Play.LO,Play.Wg] at g;rw[orb,cut,<-ddL,<-ddB,<-s.X.link.base];rw[<-s.Z.link.base] at hc;rw[Strip.ey,<-zHW] at k;refine RC.Heat.Link.zq8 _ _ _ (.ofReal _ _) (.ofReal _ _) hr hr ?_ hc k;rw[<-g];exact Hom.preimage_mono _ le_sup_right
lemma ends(a:ℝ)(ha:0<a):
  s.orb a a=0/\s.orb a (a*v.1.val)=(s.X.B.loc v).id:=by
 have g:=u.z.arc_on (u.has v.1) s.X.width (a:=std a) (by(refine(askAt pS _).use ?_;rintro _);exact ha)
 have e:std (a*v.1.val)=std a*HPrime.num (std v.1):=by(refine(askAt pS _).use ?_;rintro _);rfl
 rw[orb,orb,g.left,e,g.right,RC.Heat.Link.map_zero,RC.Heat.Link.map_id];exact⟨rfl,rfl⟩
lemma diff{a b c:ℝ}(h:0<a)(i:a<=b)(j:b<=c)(k:c<=a*v.1.val)(x):
  s.orb a c x-s.orb a b x=s.orb b c x:=by
 have g:=u.z.arc_step (u.has v.1) s.X.width (a:=std a) (b:=std b) (c:=std c)
  (by simpa only[std_zero] using std_lt.mpr h) (std_le.mpr i)
  (std_le.mpr j) (by rw[<-show std (a*v.1.val)=std a*HPrime.num (std v.1) from by(refine(askAt pS _).use ?_;rintro _);rfl];exact std_le.mpr k)
 rw[orb,orb,orb,<-g,RadialView.slice,RC.Heat.Link.map_sub];rfl
end Init.Splice
end
namespace Init.Cutting
open RankCircuits NSA Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable(u:Cutting)
open RankCircuits.Square (Stamp)
variable(C D:u.Channel)
lemma zN2{w:ℝ}(hw:0<w):∃s:u.sq.menu,s.val.width=w:=
 ⟨u.seat { (Stamp.long 0) with
   t:=w/(Stamp.long 0).ell
   t_pos:=ddK hw (Stamp.long 0).ell_pos },
  div_mul_cancel₀ w (Stamp.long 0).ell_pos.ne'⟩
lemma critical(s):
  (u.sq.ev s s.val.width).map (u.eA C s.val.width)=u.xQ C s:=by
 apply eq_of_len_eq (u.Bd C s _)
 rw[Hom.len_map_of_injective (u.sq.inj s AY),u.OU,u.qRh,
  max_eq_left s.val.width_pos.le]
lemma zwc{A}(h:C.Wave D A)(k:A.Good u.d.n){w w'}(l:w+A.cost u.d.n<=w'):
  (u.sq.send A w w').map (u.eA C w)<=u.eA D w':=by
 rcases le_or_gt w' 0 with hw|hw
 ·exact(u.sq.bot_V hw _).trans_le bot_le
 obtain⟨s,rfl⟩:=u.zN2 hw
 rw[<-Hom.map_le_map_iff (u.sq.inj s AY),u.critical,
  <-Hom.comp_map,u.sq.ev_send s k l,Hom.comp_map]
 exact(Hom.map_mono _ (u.Bd ..)).trans (u.zMi C D h s)
lemma Ld:u.sq.Module (u.eA C):=
 λ _ k p _ _ l=>u.zwc C C (C.zNp k.rat p.pure) k l
variable[TapeTheory]
def o7:u.sq.tape.Cut:=u.sq.tape.generic (u.eA C)
lemma Vs{A}(h:C.Wave D A)(k:A.Good u.d.n):
  (u.sq.tape.act A).map (u.o7 C)<=u.o7 D:=
 u.sq.tape.generic_map_le k (u.Ld C) AY (λ _=>u.zwc C D h k AY)
lemma zBw:u.sq.tape.Sp (u.o7 C):=
 λ _ k p=>u.Vs C C (C.zNp k.rat p) k
lemma Qg:len (u.o7 C)=sts C.level:=by
 refine tendsto_nhds_unique_of_eventuallyEq
  (u.sq.tape.tendsto_generic (u.Ld C)) tendsto_const_nhds ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
 rw[u.OU,max_eq_left hw.le,mul_div_cancel_left₀ _ hw.ne']
lemma fX:u.sq.tape.sat (u.o7 C)=u.eA C:=by
 funext w
 rcases le_total w 0 with hw|hw
 ·exact(u.sq.bot_V hw _).trans (u.sq.bot_V hw _).symm
 have h:=u.sq.tape.le_sat (u.Ld C) (u.qr8 C) (X:=u.o7 C) AY w;refine(eq_of_len_eq h (UJ (len_mono h) ?_)).symm;rw[u.OU,max_eq_left hw,<-u.Qg];exact u.sq.tape.len_sat_le _ hw
lemma CS:u.sq.tape.Cheap (u.o7 C):=by
 have h w:w*len (u.o7 C)<=len (u.sq.tape.sat (u.o7 C) w):=by
  rw[u.fX,u.OU,<-u.Qg];exact GX (KJ ..) (Cut.len_nonneg _)
 have k:u.sq.tape.Small (u.o7 C):=⟨0,λw=>by simpa using h w⟩
 exact⟨k,UJ (ciSup_le λw=>sub_nonpos.mpr (h w)) k.ht_nonneg⟩
lemma qDK:u.sq.Frugal u.sq.tape (u.o7 C):=by
 refine⟨(u.CS C).small,λs=> ?_⟩;rw[u.Qg,<-u.qRh C s,u.fX];exact len_mono (iSup_le (u.Bd C s))
lemma qRf:
  len (u.o7 C⊓u.o7 D) =
   sts (ravg λi=>(C.crop 1 i⊓D.crop 1 i).dim):=by
 have h:=u.sq.tape.len_sat_cheap ((u.CS C).inf (u.CS D)) XZ;rw[u.sq.tape.sat_inf,u.fX,u.fX,FU] at h;exact h.symm.trans (u.qRb ..)
end Cutting
open RankCircuits Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
private lemma transfer(z:Station){s t r p k x}(h:z.Pairing t r p k)(hs:z.Live s)(hrs:r<=s)(hx:z.Width x)(q)(hq:z.G.res ((r.t-t.t)*p.log/r.b)=q):
  (z.ey s p x).preimage ((z.Y s p .canon).rollIm q) ≤
  (z.ey t p x).preimage ((z.Y t p .canon).rollIm q):=by
 have b:=z.lo_ker_le h;rw[hq] at b
 have j:(z.lo t r p).preimage ((z.Lens t r p).rollIm q)<=(z.Y t p .canon).rollIm q:=by
  rw[<-show(z.lo t r p).image ((z.Y t p .canon).rollIm q)=(z.Lens t r p).rollIm q by
   rw[Hom.image_rollIm,(z.lo_surj h).range];rfl,Hom.preimage_image]
  exact sup_le b AY
 intro _ a ha;rw[G5] at ha ⊢;apply j
 rw[G5,<-Hom.comp_apply,z.lo_ey h hx,Hom.comp_apply,
  <-z.resY_ey hs hrs h.has hx,Hom.comp_apply]
 exact Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ ha)
namespace Strip
variable{u:Cutting}{x}(X:Strip u x)(v:FinPlace u.d.K)(s t:Stamp)
lemma lens(ha:s.a<=v.1.val*t.a)(hb:v.1.val*t.b<=s.b)(ht:t.t<=s.t){a}(h:a∈X.B.base v)(k:X.ey s v a=0):
  X.ey t v a∈((u.plate t).base v).down
   ((s.t-t.t)*Real.log v.1.val/(v.1.val*t.b)):=by
 have q:(1:ℝ)<v.1.val:=by exact_mod_cast v.1.prop.one_lt
 have p:=lt_trans daS q
 let r:Stamp:={
  a:=v.1.val*t.a
  b:=v.1.val*t.b
  pos:=PU p t.pos
  lt:=mul_lt_mul_of_pos_left t.lt p
  t:=s.t
  t_pos:=s.t_pos
  b_le:=(MX t.b_le p.le).trans_eq (mul_left_comm _ _ _)
 }
 have j:u.z.Pairing (lip t) (lip r) (std v.1) 1:=by
  refine⟨u.Q0 _,u.Q0 _,u.has _,by exact std_lt.mpr (show 0<(1:ℕ) by decide), ?_, ?_⟩
  · (refine(askSt start _).use ?_;rintro _);change r.a=(v.1.val:ℝ)^(1:ℕ)*t.a;rw[pow_one]
  · (refine(askSt start _).use ?_;rintro _);change r.b=(v.1.val:ℝ)^(1:ℕ)*t.b;rw[pow_one]
 have l:r<=s:=⟨Band.subset_iff.mpr ⟨ha,hb⟩,AY⟩;let R:=(s.t-t.t)*Real.log v.1.val/(v.1.val*t.b)
 have w:0<=R:=
  HK (TZ (dbt.mpr ht) (Real.log_pos q).le) (PU p t.pos').le
 have g:=transfer u.z j (u.Q0 s) (OC l) X.width (u.z.G.ofReal R) (by
  rw[<-ddP];apply HY;(refine(askAt pS _).use ?_;rintro _);rfl)
 rw[<-X.link.base] at h;rw[ey,<-zHW]
 refine RC.Heat.Link.zq8 _ ((u.tile s).hot v) _
  (.ofReal _ _) (.ofReal _ _) w w g h ?_
 rw[ey] at k
 erw [k]
 exact Tower.Lat.zero_mem _
end Strip
lemma zHy{l:List Stamp}{t a b}(h:Stamp.Tiles t a b l)(P:ℝ->Prop)(pa:P a)(step:∀s∈l,s.t=t->a<=s.a->s.b<=b->P s.a->P s.b):
   P b:=by
 have le:∀{l a},Stamp.Tiles t a b l->a<=b:=by
   intro l
   induction l with
   | nil=>
     intro a h;exact le_of_eq h
   | cons s l ih=>
     rintro a ⟨_,rfl,h⟩;exact s.lt.le.trans (ih h)
 induction l generalizing a with
 | nil=>exact(show a=b from h) ▸ pa
 | cons s l ih=>
   obtain⟨et,rfl,h⟩:=h;apply ih h (step s (by simp) et AY (le h) pa)
   exact λv hv ht ha=>step v (List.mem_cons_of_mem _ hv) ht (s.lt.le.trans ha)
private lemma margin{b d e:ℝ}(hb:0<b)(h:d<e):
  ∃r:ℝ,0<r /\ ∀c≤b,d+r*c<e:=by
 obtain⟨r,j,k⟩:=exists_between (ddK (sub_pos.mpr h) hb);refine⟨r,j,λc hc=> ?_⟩;linarith[(lt_div_iff₀ hb).mp k,MX hc j.le]
namespace Cutting
variable(u:Cutting)
lemma shell(T:Tape u.sq)[T.Valid](v:FinPlace u.d.K){l:List u.sq.menu}{a t:ℝ}(ha:0<a)(hl:Stamp.Tiles t a (a*v.1.val) (l.map Subtype.val)){d:ℝ}(hd:0<d)(h:d<t*Real.log v.1.val):
  ∃r:ℝ,0<r /\ ∀w:ℝ,d<=w->∀x∈(u.band w).B.base v,
   (∀s∈l,u.sq.hotEval v s w x∈((u.plate s).base v).down r) →
   u.sq.hotDigit T v d w x∈((u.band d).B.base v).down r:=by
 have e:0<a*v.1.val:=PU ha (by exact_mod_cast v.1.prop.pos)
 obtain⟨r,f,margin⟩:=margin e h;refine⟨r,f,λw hw x hx k=> ?_⟩;obtain⟨p⟩:=Splice.exists_of u v.1 hd.le (dbt.mpr hw) (add_sub_cancel d w);obtain⟨c,n,rfl⟩:=p.full.onto v x hx;rw[p.digit];apply(p.left.spec v).sends.down;let L:=(p.X.B.base v).down r
 suffices g:p.orb a (a*v.1.val) (p.cut c)∈L by
  rw[(p.ends a ha).2] at g;exact g
 apply zHy hl (λb=>p.orb a b (p.cut c)∈L)
 ·rw[(p.ends a ha).1];exact L.zero_mem
 intro s hs es i j g
 rw[<-sub_add_cancel (p.orb a s.b (p.cut c)) (p.orb a s.a (p.cut c)),
  p.diff ha i s.lt.le j]
 refine L.add_mem (p.arc s f.le (by rw[es];exact margin _ j) n ?_) g
 obtain⟨s,q,rfl⟩:=List.mem_map.mp hs;have y:=k s q;rw[u.Cd,p.full.eye] at y;exact y
variable{s t:Stamp}
lemma zp2(h:t<=s)(X:u.sq.Sections):
  (u.res s t).map (u.sq.scene X (u.seat s))=u.sq.scene X (u.seat t):=by
 change(u.res s t).map (⨆ w,((u.band w).ev s).map (X w)) =
  ⨆ w,((u.band w).ev t).map (X w)
 erw [Stage.Obj.Hom.map_iSup]
 refine iSup_congr λw=> ?_
 erw [<-Stage.Obj.Hom.comp_map,(u.band w).res_ev h]
 rfl
lemma res_branch(h:t<=s)(σ)(X):
  (u.res s t).map ((u.tile s).board.branch σ X) =
   (u.tile t).board.branch σ ((u.res s t).map X):=by
 have e:(u.res s t).comp ((u.tile s).board.pr {σ}) =
   ((u.tile t).board.pr {σ}).comp (u.res s t):=
  u.res_act h (u.d.rat_proj _)
 unfold BAction.branch
 erw [<-Stage.Obj.Hom.comp_map,e,Stage.Obj.Hom.comp_map]
 rfl
lemma zuT:u.sq.Show where
 all _:=trivial
 shell:=u.shell
 radial X σ r l k s:=by
   let Y t:=(u.tile t).board.branch σ (u.sq.scene X (u.seat t))
   have g:=u.radial Y r (λt=>k (u.seat t)) (λt=>l (u.seat t))
    (by intro _ _ h;apply le_of_eq;unfold Y;erw [u.res_branch h,u.zp2 h]) s
   exact⟨k s,g.eq⟩
 upper:=⟨6*factor u.κ,PU (by norm_num) u.factor_pos,λs w=>
   (u.upper s w).trans_eq (by unfold ceiling;ring)⟩
 lens v s t ha hb ht w _ a h:=by
   rw[u.Cd,u.Cd];exact(u.band w).lens v s t ha hb ht h
 joint s h _ hw:=u.joint (λi=>(s i).val) h hw
end RFS.Init.Cutting
open RankCircuits.NSA Pin21
namespace RFS.Init.Cutting
open RankCircuits NSA Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable(u:Cutting)
open RankCircuits.XTR
open RankCircuits.Square (Album)
abbrev pod(p:Concert):Pod:=⟨p,u.h⟩
variable{p:Concert}(L:Album u.z p)
def XE(x:(u.pod p).Input):u.Channel where
 band i:=L.side (ifst (x i)) (ifst (isnd (x i))) (isnd (isnd (x i)))
 legal_band:=by
  refine T4 λJ _ h=> ?_;have q:=(G4 x).map h
  exact((L.legal_side.map (legal_ifst.map q)).app (legal_ifst.map (legal_isnd.map q))).app
   (legal_isnd.map (legal_isnd.map q))
 good i:=L.good ..
lemma zK8(x:(u.pod p).Input)(i):
 (u.XE L x).crop 1 i=(u.pod p).sub L.book (x i):=L.cut ..
lemma zNr(g:Gate)(x y:(u.pod p).Input)(e:∀i,y ((u.pod p).gate g i)=x i):
  (u.XE L x).Wave (u.XE L y) (Op.gate g):=by
 apply Play.Channel.zNl;intro i;change ∀i,y (u.h.move (std g) i)=x i at e;dsimp only[XE];rw[e]
variable[TapeTheory][ShowTheory]
abbrev fold:FinSum u.d:=(ShowTheory.dense u.zuT).fold
lemma nice(C:u.Channel):u.fold.Nice (u.o7 C):=
 ⟨(ShowTheory.dense u.zuT).fine (u.qDK C),u.zBw C⟩
def Eo(x:(u.pod p).Input):u.fold.states:=
 ⟨u.o7 (u.XE L x),(u.nice _).mem_states⟩
lemma zyU(g:Gate)(x y:(u.pod p).Input)(e:∀i,y ((u.pod p).gate g i)=x i):
  u.fold.motion g (u.Eo L x)<=u.Eo L y:=
 u.Vs _ _ (u.zNr L g x y e) (Op.good_gate _)
def leaves:(u.pod p).Leaves L.book u.fold.states where
 dim_pos:=(Play.Channel.Mq u.toPlay).symm ▸ daS
 action:=u.fold.motion
 cheap:=u.fold.cheapLattice
 leaf:=u.Eo L
 mem x:=u.CS (u.XE L x)
 length x y:=by
  rw[u.fold.total_states,FU,Play.Channel.Mq,div_one];have h:=u.qRf (u.XE L x) (u.XE L y)
  simp_rw [u.zK8] at h
  exact h
 equivariant g x y e:=by
  apply UJ (u.zyU L g x y e)
  have k:=(u.fold.motion g).embed.mono
   (u.zyU L g⁻¹ y x (λi=>by rw[<-e,map_inv,HPerm.apply_inv_self]))
  rwa[map_inv,RIso.apply_inv_apply] at k
variable[FlagTheory.{1}]
lemma model(h:(u.pod p).Works.{1})(L:Album u.z p):
  ∃M:Model u.d,M.toFinSum=u.fold:=by
 obtain⟨m,k,j⟩:=h (X:=u.fold.State) (u.leaves L);refine⟨⟨u.fold,m,k,?_⟩,rfl⟩;intro a t;rw[<-m.eval_one];exact j _ _
end RFS.Init.Cutting
end
namespace EllipticRank.Desk
section
open RankCircuits NSA NSA.Pin21 Growth HX Flux FQ
variable{z:Input}{m:Mill z}{r:Pool z}{X Y Z W:m.C.Obj}
structure Dress (r:Pool z) (f:(hH X Y)) where
 src:Canvas r X
 dst:Canvas r Y
 map:Shade r f.graph
abbrev pigment:Space:=(internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
 ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))
abbrev zy5:=pigment.prod pigment
abbrev basket:=zy5.prod (zy5.prod pigment)
variable{f:(hH X Y)}
instance:Law (Dress r f) basket:=
 Law.pull (β:=Canvas r X×Canvas r Y×Shade r f.graph) (λa=>(a.src,a.dst,a.map))
instance:AllLegal (Dress r f):=
 ⟨λa i=>⟨legal_all a.src i,legal_all a.dst i,legal_all a.map i⟩⟩
namespace Dress
def spell(cx:Canvas r X)(cy:Canvas r Y)(a:Spell f):Dress r f:=
 ⟨cx,cy,cx.graph cy a⟩
def id(cx:Canvas r X):Dress r (Hom.id X):=spell cx cx (Spell.id X)
def move{g:(hH X Y)}(a:Dress r f)(_e:f=g):Dress r g:=
 ⟨a.src,a.dst,a.map.move (by rw[_e])⟩
def meet{U V:X.Sub}(a:Shade r U)(b:Shade r V):Shade r (U⊓V):=
 ⟨a.val.meet b.val,by rw[Pool.Paint.znt,a.prop,b.prop];rfl⟩
def comp{g:(hH Y Z)}(b:Dress r g)(a:Dress r f):Dress r (g.comp f):=
 let c:=a.src.prod (b.src.prod b.dst);let l:=Spell.fst X ((hO Y Z));let rt:=Spell.snd X ((hO Y Z))
 let d:=meet (a.map.preimage (l.pair ((Spell.fst Y Z).comp rt)) c.1)
  (b.map.preimage rt c.1)
 ⟨a.src,b.dst,(d.image (l.pair ((Spell.snd Y Z).comp rt)) (a.src.prod b.dst).2).move (by
  apply Obj.Sub.ext;intro x
  simp[W6,Obj.El.ext_iff,Obj.El.exists_pair])⟩
def twin{g:(hH Z W)}(a:Dress r f)(b:Dress r g):Dress r (f.prod g):=
 let c:=a.src.prod b.src;let d:=a.dst.prod b.dst;let l:=Spell.fst ((hO X Z)) ((hO Y W));let rt:=Spell.snd ((hO X Z)) ((hO Y W));let p:=((Spell.fst X Z).comp l).pair ((Spell.fst Y W).comp rt);let q:=((Spell.snd X Z).comp l).pair ((Spell.snd Y W).comp rt)
 ⟨c,d,((a.map.prod b.map).preimage (p.pair q) (c.prod d).1).move
  (by apply Obj.Sub.ext;intro x;simp[Obj.El.ext_iff])⟩
def copair{g:(hH Z Y)}(a:Dress r f)(b:Dress r g):Dress r (f.copair g):=
 ((spell (a.dst.prod b.dst) a.dst ((Spell.fst Y Y).add (Spell.snd Y Y))).comp (a.twin b)).move
  (Hom.ext λ _=>by simp)
def neg(a:Dress r f):Dress r (-f):=
 ((spell a.dst a.dst (Spell.id Y).neg).comp a).move (Hom.ext λ _=>by simp)
def inverse(a:Dress r f)(h:f.Bijective):Dress r (f.inv h):=
 ⟨a.dst,a.src,(a.map.preimage ((Spell.snd Y X).pair (Spell.fst Y X)) (a.dst.prod a.src).1).move (by
  apply Obj.Sub.ext;intro u;simp;constructor
  ·intro e;rw[<-e];simp
  ·intro e;rw[<-e];simp)⟩
open Pool
lemma qkg:lL (@Paint.join z r):=by
 refine T4 λ _ _ a=>A4 λ _ u _ h=>A4 λI v _ e=> ?_;have x:=(a.reindex u).reindex v;have c:=(((Paint.legal_prod (r:=r)).map x).app x).app (h.reindex v)
 have y:=(Knobs.Coherent.legal_prod (K:=z.knobs) I).app x |>.app x
 exact(((Paint.legal_map (r:=r)).map y |>.app x).app (c.app e)).app
  ((Knobs.legal_add (K:=z.knobs) I).app x)
open NSA.Plot renaming app->qa,reindex->qr
lemma Mg:lL (@spell z m r):=by
 refine T4 λ _ _ h0=>A4 λ _ r1 _ h1=>A4 λ _ r2 _ h2=>A4 λ _ r3 _ h3=>A4 λ _ r4 _ h4=>A4 λJ r5 _ h5=> ?_;have j:=HX.Obj.legal_wire.map (qr (qr (qr (qr (qr h0 r1) r2) r3) r4) r5);have s:=HX.Obj.legal_wire.map (qr (qr (qr (qr h1 r2) r3) r4) r5);have c:=(qr (qr h3 r4) r5);have d:=(qr h4 r5);have p:=h5;have k:=Knobs.Coherent.legal_prod (K:=z.knobs) J;have i:=qa (Knobs.Coherent.legal_id (K:=z.knobs) J) j;have h:=qa (qa (qa (Knobs.Coherent.legal_pair (K:=z.knobs) J) j) s) j
 have g:=qa (qa k j) s
 have b:=qa (qa ((Paint.legal_prod (r:=r)).map j) s |>.app c.2) d.2
 have l:=qa (qa ((Paint.legal_map (r:=r)).map j) g |>.app c.1) (qa (qa h i) p)
 exact⟨c,d,qa (qa ((qkg (r:=r)).map g) l) b⟩
lemma legal_id:lL (@id z m r):=by
 refine T4 λ _ _ h0=>A4 λJ r1 _ h1=> ?_;have x:=(qr h0 r1);have c:=h1;have b:=qa (qa ((Dress.Mg (r:=r) (m:=m)).map x) x) (Hom.legal_id.map x);exact qa (qa (qa b c) c) (Spell.legal_id.map x)
lemma legal_comp:lL (@comp z m r):=by
 refine T4 λ _ _ h0=>A4 λ _ r1 _ h1=>A4 λ _ r2 _ h2=>A4 λ _ r3 _ h3=>A4 λ _ r4 _ h4=>A4 λ _ r5 _ h5=>A4 λJ r6 _ h6=> ?_;have p:=HX.Obj.legal_wire.map (qr (qr (qr (qr (qr (qr h0 r1) r2) r3) r4) r5) r6);have c:=HX.Obj.legal_wire.map (qr (qr (qr (qr (qr h1 r2) r3) r4) r5) r6);have x:=HX.Obj.legal_wire.map (qr (qr (qr (qr h2 r3) r4) r5) r6);have b:=(qr h5 r6);have a:=h6;have s:=Knobs.Coherent.legal_prod (K:=z.knobs) J;have o:=Knobs.Coherent.legal_fst (K:=z.knobs) J
 have Q:=Knobs.Coherent.legal_snd (K:=z.knobs) J;have y:=Knobs.Coherent.legal_pair (K:=z.knobs) J;have E:=Knobs.Coherent.legal_comp (K:=z.knobs) J;have e:=Paint.legal_prod (r:=r);have W:=Paint.qio (r:=r);have T:=qa (qa s p) c;have i:=qa (qa s c) x;have R:=qa (qa s p) x;have g:=qa (qa s p) i;have l:=qa (qa o p) i;have t:=qa (qa Q p) i;have u:=qa (qa (qa (qa (qa E g) i) c) (qa (qa o c) x)) t
 have v:=qa (qa (qa (qa (qa E g) i) x) (qa (qa Q c) x)) t;have f:=qa (qa (qa (qa (qa y p) c) g) l) u;have h:=qa (qa (qa (qa (qa y p) x) g) l) v;have n:=qa (qa (qa (e.map c) x) b.1.1) b.2.1.1;have m:=qa (qa (qa (e.map p) i) a.1.1) n;have q:=qa (qa (qa (e.map p) x) a.1.2) b.2.1.2;have j:=qa (qa (qa (qa (W.map g) T) m) f) a.2.2;have k:=qa (qa (qa (qa (W.map g) i) m) t) b.2.2;have d:=qa (qa ((Paint.legal_meet (r:=r)).map g) j) k
 have w:=qa (qa (qa ((Paint.legal_map (r:=r)).map g) R) d) h;exact⟨a.1,b.2.1,qa (qa ((qkg (r:=r)).map R) w) q⟩
lemma qQJ:lL (@twin z m r):=by
 refine T4 λ _ _ h0=>A4 λ _ r1 _ h1=>A4 λ _ r2 _ h2=>A4 λ _ r3 _ h3=>A4 λ _ r4 _ h4=>A4 λ _ r5 _ h5=>A4 λ _ r6 _ h6=>A4 λJ r7 _ h7=> ?_;have Q:=HX.Obj.legal_wire.map (qr (qr (qr (qr (qr (qr (qr h0 r1) r2) r3) r4) r5) r6) r7);have W:=HX.Obj.legal_wire.map (qr (qr (qr (qr (qr (qr h1 r2) r3) r4) r5) r6) r7);have E:=HX.Obj.legal_wire.map (qr (qr (qr (qr (qr h2 r3) r4) r5) r6) r7);have R:=HX.Obj.legal_wire.map (qr (qr (qr (qr h3 r4) r5) r6) r7);have a:=(qr h6 r7);have b:=h7
 have x:=Knobs.Coherent.legal_prod (K:=z.knobs) J;have T:=Knobs.Coherent.legal_fst (K:=z.knobs) J;have Z:=Knobs.Coherent.legal_snd (K:=z.knobs) J;have y:=Knobs.Coherent.legal_pair (K:=z.knobs) J;have N:=Knobs.Coherent.legal_comp (K:=z.knobs) J;have e:=Paint.legal_prod (r:=r);have F:=qa (qa x Q) W;have X:=qa (qa x E) R;have U:=qa (qa x Q) E;have V:=qa (qa x W) R;have g:=qa (qa x U) V;have k:=qa (qa x F) X;have l:=qa (qa T U) V
 have t:=qa (qa Z U) V;have h:=qa (qa N g) U;have j:=qa (qa N g) V;have u:=(qa (qa (qa h Q) (qa (qa T Q) E)) l);have v:=(qa (qa (qa j W) (qa (qa T W) R)) t);have p:=qa (qa (qa (qa (qa y Q) W) g) u) v;have s:=(qa (qa (qa h E) (qa (qa Z Q) E)) l);have w:=(qa (qa (qa j R) (qa (qa Z W) R)) t);have q:=qa (qa (qa (qa (qa y E) R) g) s) w;have f:=qa (qa (qa (qa (qa y F) X) g) p) q;have c:=qa (e.map Q) E;have d:=qa (e.map W) R
 have n:=qa (qa c a.1.1) b.1.1;have P:=qa (qa c a.1.2) b.1.2;have i:=qa (qa d a.2.1.1) b.2.1.1;have A:=qa (qa d a.2.1.2) b.2.1.2;have l:=qa (qa (qa (e.map U) V) n) i;have m:=qa (qa (qa (e.map F) X) a.2.2) b.2.2;have o:=qa ((Paint.qio (r:=r)).map g) k;exact⟨⟨n,P⟩,⟨i,A⟩,qa (qa (qa o l) f) m⟩
variable{I:oI.{0}}[z.G.Small I]
lemma qjs{α:Type*}{S:Space}[Law α S]{J:Probe}(I:oI.{0}){f:J->α}(h:Plot f):Plot (λj (_:I)=>f j):=
 A4 λ _ t _ _=>qr h t
private def pane{G:sC}{k:HX.Sig G}{C:HX G k}(X Y:C.Obj)(I:oI.{0})[G.Small I]:=
 λi:I=>((Spell.eval (λ _=>X) i).comp (Spell.fst (X.pow I) (Y.pow I))).pair
  ((Spell.eval (λ _=>Y) i).comp (Spell.snd (X.pow I) (Y.pow I)))
lemma qjy{G:sC}{k:HX.Sig G}{C:HX G k}(I:oI.{0})[G.Small I]:lL (λX Y:C.Obj=>pane X Y I):=by
 refine T4 λ _ _ h=>A4 λ _ j _ k'=>A4 λJ w _ i=> ?_;have x:=HX.Obj.legal_wire.map (qr (qr h j) w);have y:=HX.Obj.legal_wire.map (qr k' w);have e:=C4 I J;have a:=E5 λ _:J=>(inferInstance:k.toKnobs.Ar I);have p:=qa (qa (Knobs.Coherent.legal_pi (K:=k.toKnobs) J) e) a;have v:=qa (qa (Knobs.Coherent.legal_eval (K:=k.toKnobs) J) e) a;have X:=qa p (qjs I x);have Y:=qa p (qjs I y);have u:=qa (qa v (qjs I x)) i;have w:=qa (qa v (qjs I y)) i
 have s:=qa (qa (Knobs.Coherent.legal_prod (K:=k.toKnobs) J) X) Y;have c:=qa (Knobs.Coherent.legal_comp (K:=k.toKnobs) J) s;have q:=qa (qa (qa (qa c X) x) u) (qa (qa (Knobs.Coherent.legal_fst (K:=k.toKnobs) J) X) Y);have t:=qa (qa (qa (qa c Y) y) w) (qa (qa (Knobs.Coherent.legal_snd (K:=k.toKnobs) J) X) Y)
 exact qa (qa (qa (qa (Knobs.Coherent.legal_pair (K:=k.toKnobs) J) x) y) s |>.app q) t
lemma qkp{u:I->hH X Y}(p:∀i,Spell (u i))(hp:lL p):lL u:=by
 have d:lL (λi=>(p i).desc.hom):=
  T4 λJ x h=>qa (qa (qa (Descends.legal_hom.map (C4 X J))
   (C4 Y J)) (plot_val (hp.map h))) (E5 λi=>(p (x i)).desc)
 simpa only[Spell.hom] using d
def block{g:I->(hH X Y)}(a:∀i,Dress r (g i))
  (hg:lL g:=by assumption) (ha:lL a:=by assumption):
  Dress r (Hom.block (A:=λ _=>X) (B:=λ _=>Y) g):=
 let c:=Canvas.pi (A:=λ _=>X) (λi=>(a i).src)
  (T4 λJ _ _=>C4 _ J) (T4 λ _ _ h=>(ha.map h).1)
 let d:=Canvas.pi (A:=λ _=>Y) (λi=>(a i).dst)
  (T4 λJ _ _=>C4 _ J) (T4 λ _ _ h=>(ha.map h).2.1)
 let P:=pane X Y I;have j:lL P:=((qjy (C:=m.C) I).app (legal_all X)).app (legal_all Y);let p:=Spell.pi P (T4 λJ _ _=>C4 _ J) j
 have k:lL (λi=>(g i).graph):=
  T4 λJ _ h=>qa (qa (Hom.legal_graph.map (C4 X J)) (C4 Y J)) (hg.map h)
 let u:=Shade.pi (A:=λ _=>(hO X Y)) (T:=λi=>(g i).graph) (λi=>(a i).map)
  (T4 λJ _ _=>C4 _ J)
  k
  (T4 λ _ _ h=>(ha.map h).2.2)
 ⟨c,d,(u.preimage p (c.prod d).1).move (by
  apply Obj.Sub.ext;intro x;have l:=qkp P j;have s:lL (λ _:I=>X):=T4 λJ _ _=>C4 X J;have t:lL (λ _:I=>Y):=T4 λJ _ _=>C4 Y J;have v:lL (λ _:I=>hO X Y):=T4 λJ _ _=>C4 _ J;simp(disch:=assumption);constructor
  ·intro h;exact Obj.El.pi_ext λi=>by simpa(disch:=assumption) using h i
  ·intro h i;rw[<-h];simp(disch:=assumption))⟩
def copi{g:I->(hH X Y)}(d:Canvas r Y)(a:∀i,Dress r (g i))
  (hg:lL g:=by assumption) (ha:lL a:=by assumption):
  Dress r (Hom.copi (A:=λ _=>X) g):=
 (spell (d.pow I) d (Spell.codiag I Y)).comp (block a hg ha)
lemma qj3{J:Probe}{a:J->z.Reg}(p:Plot a)(d:∀i,I->r.Paint (a i))(k:Plot d):
  Plot (λi=>Pool.Paint.pi (d i) (T4 λJ _ _=>C4 _ J) (k.legal i)):=by
 have h:Plot (λi (_:I)=>a i):=A4 λ _ t _ _=>qr p t
 exact((qa ((Paint.legal_pi (r:=r) (I:=I)).map h) k).app
  (E5 λi=>h.legal i)).app (E5 λi=>k.legal i)
set_option maxHeartbeats 340000 in
lemma legal_block:lL (λX Y=> @block z m r X Y I _):=by
 refine T4 λ _ X h=>A4 λ _ l Y k=>A4 λ _ s _ _=>
  A4 λ _ t a d=>A4 λ _ u _ _=>A4 λJ v _ _=> ?_
 have Z:=qr (qr (qr (qr (qr h l) s) t) u) v;have N:=qr (qr (qr (qr k s) t) u) v;have x:=HX.Obj.legal_wire.map Z;have y:=HX.Obj.legal_wire.map N;have e:=qr (qr d u) v
 have q:=qj3 (r:=r) (I:=I) x (λi j=>(a (u (v i)) j).src.1.val)
  (A4 λ _ w _ b=>(qa (qr e w) b).1.1)
 have f:=qj3 (r:=r) (I:=I) x (λi j=>(a (u (v i)) j).src.2.val)
  (A4 λ _ w _ b=>(qa (qr e w) b).1.2)
 have c:=qj3 (r:=r) (I:=I) y (λi j=>(a (u (v i)) j).dst.1.val)
  (A4 λ _ w _ b=>(qa (qr e w) b).2.1.1)
 have n:=qj3 (r:=r) (I:=I) y (λi j=>(a (u (v i)) j).dst.2.val)
  (A4 λ _ w _ b=>(qa (qr e w) b).2.1.2)
 have E:=C4 I J;have F:=E5 λ _:J=>(inferInstance:z.knobs.Ar I);have G:=Knobs.Coherent.legal_prod (K:=z.knobs) J;have p:=qa (qa (Knobs.Coherent.legal_pi (K:=z.knobs) J) E) F;have A:=qa p (qjs I x);have B:=qa p (qjs I y);have Q:=qa (qa G A) B;have R:=qa (qa G x) y;have U:=qa p (qjs I R)
 have g:=qj3 (r:=r) (I:=I) R (λi j=>(a (u (v i)) j).map.val)
  (A4 λ _ w _ b=>(qa (qr e w) b).2.2)
 have o:=qa (qa ((Paint.legal_prod (r:=r)).map A) B |>.app q) c
 have T:=qa (qa (qa (Knobs.Coherent.legal_tuple (K:=z.knobs) J) Q) E) F;have M:=qa T (qjs I R);have P:=qa ((Paint.qio (r:=r)).map Q) U;have V:=qa ((qjy (C:=m.C) I).map Z) N
 have L:Plot (λi j=>(pane (X (l (s (t (u (v i)))))) (Y (s (t (u (v i))))) I j).val):=
  A4 λ _ w _ i=>plot_val (qa (qr V w) i)
 have W:=qa M L;have H:=qa (qa (qa P o) W) g;exact⟨⟨q,f⟩,⟨c,n⟩,H⟩
lemma qj0{J:Probe}{A:J->m.C.Obj}(d:∀i,Canvas r (A i))(h:Plot A)(p:Plot d):
  Plot (λi=>(d i).pow I):=by
 have x:=HX.Obj.legal_wire.map h
 exact⟨qj3 (r:=r) (I:=I) x (λi _=>(d i).1.val) (A4 λ _ w _ _=>(qr p w).1),
  qj3 (r:=r) (I:=I) x (λi _=>(d i).2.val) (A4 λ _ w _ _=>(qr p w).2)⟩
lemma legal_copi:lL (λX Y=> @copi z m r X Y I _):=by
 refine T4 λ _ _ h=>A4 λ _ l _ k=>A4 λ _ s _ g=>
  A4 λ _ t q d=>A4 λ _ u _ a=>A4 λ _ v _ w=>
   A4 λJ j _ b=> ?_
 have x:=qr (qr (qr (qr (qr (qr h l) s) t) u) v) j;have y:=qr (qr (qr (qr (qr k s) t) u) v) j;have f:=qr (qr (qr (qr g t) u) v) j;have e:=qr (qr (qr d u) v) j;have E:=C4 I J;have F:=E5 λ _:J=>(inferInstance:z.G.Small I);have X:=qa (qa (HX.Obj.legal_pow.map x) E) F;have Y:=qa (qa (HX.Obj.legal_pow.map y) E) F;have B:=qa ((Hom.legal_block (C:=m.C)).map E) F
 have G:=((qa B (qjs I x)).app
  (qjs I y)).app f
 have H:=qa (qa ((Hom.legal_codiag (C:=m.C)).map E) F) y;have K:=qa (qa ((Spell.legal_codiag (C:=m.C)).map E) F) y;have o:=qj0 (r:=r) (m:=m) (I:=I) (λi=>q (u (v (j i)))) y e;have p:=qa (qa ((Dress.Mg (m:=m) (r:=r)).map Y) y) H;have Q:=qa (qa (qa p o) e) K;have n:=qa (qa ((Dress.legal_block (m:=m) (r:=r) (I:=I)).map x) y) f;have W:=qa (qa (qa n (qr (qr a v) j)) (qr w j)) b;have l:=qa (qa (qa (qa ((Dress.legal_comp (m:=m) (r:=r)).map X) Y) y) G) H;have c:=qa (qa l Q) W
 exact⟨c.1,c.2.1,c.2.2⟩
lemma qjE:lL (@Canvas.prod z m r):=by
 refine T4 λ _ _ h=>A4 λ _ s _ k=>A4 λ _ t _ c=>
  A4 λJ u _ d=> ?_
 have x:=HX.Obj.legal_wire.map (qr (qr (qr h s) t) u);have y:=HX.Obj.legal_wire.map (qr (qr k t) u);have p:=qa ((Paint.legal_prod (r:=r)).map x) y;exact⟨qa (qa p (qr c u).1) d.1,qa (qa p (qr c u).2) d.2⟩
lemma qjG{J:Probe}{U V:J->m.C.Obj}{f g:∀i,hH (U i) (V i)}{d:∀i,Dress r (f i)}(h:Plot d)(e:∀i,f i=g i):
 Plot (λi=>(d i).move (e i)):=⟨h.1,h.2.1,h.2.2⟩
lemma legal_copair:lL (@copair z m r):=by
 refine T4 λ _ _ h0=>A4 λ _ r1 _ h1=>A4 λ _ r2 _ h2=>A4 λ _ r3 _ h3=>A4 λ _ r4 _ h4=>A4 λ _ r5 _ h5=>A4 λJ r6 _ h6=> ?_;have x:=(qr (qr (qr (qr (qr (qr h0 r1) r2) r3) r4) r5) r6);have y:=(qr (qr (qr (qr (qr h1 r2) r3) r4) r5) r6);have c:=(qr (qr (qr (qr h2 r3) r4) r5) r6);have f:=(qr (qr (qr h3 r4) r5) r6);have g:=(qr (qr h4 r5) r6);have a:=(qr h5 r6);have b:=h6
 have k:=HX.Obj.legal_prod.map x |>.app c
 have l:=HX.Obj.legal_prod.map y |>.app y
 have s:=Hom.legal_fst.map y |>.app y
 have q:=Hom.legal_snd.map y |>.app y
 have h:=qa (qa (qa (Hom.legal_add.map l) y) s) q;have i:=qa (qa (qa (qa (qa (Hom.legal_prod.map x) y) c) y) f) g
 have w:=qa ((qa (qa (qa (Spell.legal_add.map l) y) s) q).app
  (qa (Spell.legal_fst.map y) y)) (qa (Spell.legal_snd.map y) y)
 have t:=qa ((qjE (r:=r) (m:=m)).map y) y;have u:=qa (qa ((Dress.Mg (r:=r) (m:=m)).map l) y) h;have p:=qa (qa (qa u (qa (qa t a.2.1) b.2.1)) a.2.1) w;have v:=qa (qa (qa (qa ((Dress.qQJ (r:=r) (m:=m)).map x) y) c) y) f;have j:=qa (qa (qa (qa ((Dress.legal_comp (r:=r) (m:=m)).map k) l) y) i) h;have h:=qa (qa j p) (qa (qa (qa v g) a) b);unfold copair;exact qjG h _
lemma legal_neg:lL (@neg z m r):=by
 refine T4 λ _ _ h0=>A4 λ _ r1 _ h1=>A4 λ _ r2 _ h2=>A4 λJ r3 _ h3=> ?_;have x:=(qr (qr (qr h0 r1) r2) r3);have y:=(qr (qr h1 r2) r3);have f:=(qr h2 r3);have a:=h3;have g:=Hom.legal_id.map y;have h:=qa (qa (Hom.legal_neg.map y) y) g;have p:=qa (qa (qa (Spell.legal_neg.map y) y) g) (Spell.legal_id.map y);have l:=qa (qa ((Dress.Mg (r:=r) (m:=m)).map y) y) h;have b:=qa (qa (qa l a.2.1) a.2.1) p;have j:=qa (qa (qa (qa ((Dress.legal_comp (r:=r) (m:=m)).map x) y) y) f) h
 have h:=qa (qa j b) a;unfold neg;exact qjG h _
end Dress
end
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux Pool Dense
open scoped Classical
abbrev o6{X Y:z.H.C.Obj}:= @Dress _ (z.fuel .high).toMill X Y z.pool
def l6{x}(w:z.H.Width x):
  Canvas (m:=(z.fuel .high).toMill) z.pool (z.H.V x):=
 ⟨⟨(z.paint (z.t.cube x)).map (Knobs.fst ..),by
   rw[Paint.read_map,z.toPlayhouse.Tl];exact(z.signed.solo .high w).symm⟩,
  ⟨Paint.blank _ _,Paint.zno ..⟩⟩
lemma ztf:lL (λs x b=>z.t.card s x b):=by
 refine T4 λ _ _ h=>A4 λ _ t _ a=>A4 λI r _ b=> ?_;have q:=(G4 z.t.card).map ((h.reindex t).reindex r);have w:=C4 (z.I0 .high).U I;have c:=C4 (z.raw .high).branch I
 have u:=(((legal_ieval.map (C4 (nF ℝ) I)).app
  (C4 (Arr (z.raw .high).branch (z.I0 .high).U) I)).app q).app (a.reindex r)
 exact(((legal_ieval.map c).app w).app u).app b
lemma yG:lL (@l6 z):=by
 refine T4 λ _ _ h=>A4 λI r _ _=> ?_;have l:=z.legal_paint.map ((G4 z.t.cube).map (h.reindex r));let w:=z.rawWire .high;have k:=C4 (@Knobs.prod (z.input .high).knobs w w) I;have t:=(((Paint.legal_map (r:=z.pool)).map k).app (C4 w I)).app l
 exact⟨t.app (C4 (@Knobs.fst (z.input .high).knobs w w) I),
  C4 (Paint.blank z.pool w) I⟩
def sY(hs:z.H.Extra s)(w:z.H.Width x):z.o6 (z.H.ev s x):=
 ⟨z.l6 w,z.l6 (z.upper.g7 hs),
  ⟨z.paint (z.t.card s x 1),
   (z.toPlayhouse.Tl _).trans (z.signed.ev .high (Or.inr hs) w).solo.symm⟩⟩
def Uq{A}(hs:z.H.Live s)(ha:z.H.CheapB A):z.o6 (z.H.br s A):=
 ⟨z.l6 hs.mu,z.l6 hs.mu,
  ⟨z.paint (z.t.card s s.mu A),
   (z.toPlayhouse.Tl _).trans (z.signed.br .high hs ha).solo.symm⟩⟩
def LL{A}(p:z.H.Pass x y A):z.o6 (z.H.vx x y A):=
 Dress.spell (z.l6 p.left) (z.l6 p.right) ⟨z.H.track A,by
  obtain⟨h,e⟩:=z.H.vx_desc p
  exact⟨h,e.symm⟩⟩
def zLX(i):z.o6 (z.upper.ad i):=
 Dress.spell (z.l6 z.one) (z.l6 z.upper.stage) (Spell.ofDesc (z.upper.TG i))
section
variable{v:FQ.Input}{m:Mill v}{r:Pool v}{I:Probe}{X Y Z:I->m.C.Obj}{f:∀i,hH (X i) (Y i)}{g:∀i,hH (Y i) (Z i)}
lemma VE{a:∀i,Dress (m:=m) r (f i)}{b:∀i,Dress (m:=m) r (g i)}(x:Plot X)(y:Plot Y)(w:Plot Z)(p:Plot f)(q:Plot g)(h:Plot b)(k:Plot a):
  Plot (λi=>(b i).comp (a i)):=by
 have c:=(Dress.legal_comp (m:=m) (r:=r)).map x;exact(((((c.app y).app w).app p).app q).app h).app k
lemma qkj{f g:∀i,hH (X i) (Y i)}{d:∀i,Dress (m:=m) r (f i)}(h:Plot d)(e:∀i,f i=g i):
 Plot (λi=>(d i).move (e i)):=⟨h.1,h.2.1,h.2.2⟩
lemma Io{a:∀i,Canvas (m:=m) r (X i)}{b:∀i,Canvas (m:=m) r (Y i)}{d:∀i,Spell (f i)}(x:Plot X)(y:Plot Y)(p:Plot f)(h:Plot a)(k:Plot b)(q:Plot d):
  Plot (λi=>Dress.spell (m:=m) (a i) (b i) (d i)):=by
 have c:=(Dress.Mg (m:=m) (r:=r)).map x;exact((((c.app y).app p).app h).app k).app q
end
lemma pL:lL Slot.mu:=
 T4 λ _ _ s=>G2 (λx y:ℝ=>x*y) (U2 Stamp.t s)
  (U2 Band.ell (U2 Stamp.toBand s))
lemma Og:lL (@sY z):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>
  A4 λ _ t hs d=>A4 λI u p h=> ?_
 have s:=(b.reindex t).reindex u;have x:=((a.reindex r).reindex t).reindex u;have y:=pL.map s;have k:=((z.ztf.map s).app x).app (C4 (1:z.H.branch) I)
 exact⟨(z.yG.map x).app h,
  (z.yG.map y).app (E5 λi=>z.upper.g7 (hs (u i))),
  z.legal_paint.map k⟩
lemma qQO:lL (@Uq z):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>
  A4 λ _ t hs _=>A4 λI u _ _=> ?_
 have s:=((a.reindex r).reindex t).reindex u;have y:=pL.map s;have l:=(z.yG.map y).app (E5 λi=>(hs (u i)).mu);have c:=((z.ztf.map s).app y).app ((b.reindex t).reindex u);exact⟨l,l,z.legal_paint.map c⟩
lemma FO:lL (@LL z):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>
  A4 λ _ t _ c=>A4 λI u h _=> ?_
 have x:=((a.reindex r).reindex t).reindex u;have y:=(b.reindex t).reindex u;have d:=c.reindex u;have f:=((z.H.legal_vx.map x).app y).app d
 refine Io (m:=(z.fuel .high).toMill) (r:=z.pool)
  (z.H.legal_V.map x) (z.H.legal_V.map y) f ?_ ?_ ?_
 ·exact(z.yG.map x).app (E5 λi=>(h i).left)
 ·exact(z.yG.map y).app (E5 λi=>(h i).right)
 ·exact z.H.legal_track.map d
lemma qQM:lL (@zLX z):=by
 let F:Arr z.H.K6 z.H.intGrid:=by
  refine(im (aD (aD (aD pS z.H.L) z.H.k) z.H.spot) _).pick ?_
  exact λρ i=>
   let p:=if i.1.val=Nat.log 2 (Nat.card (ρ.1.1.2×Arch ρ.1.2.K)) then
    Layout.qxv ρ.2 i.2.1 else Layout.qBW ρ.2 i.1.val i.2.1 i.2.2.1
   if i.2.2.2=true then p.mat.transpose else p.mat
 have j:lL z.H.paddle:=by
  have h:z.H.paddle=ieval F:=by
   funext i;refine(aA (aD (aD (aD (aD pS z.H.L) z.H.k) i) z.H.spot) _).use ?_;intro;rfl
  rw[h];exact G4 F
 refine T4 λI _ h=> ?_
 refine Io (m:=(z.fuel .high).toMill) (r:=z.pool)
  (C4 (z.H.V 1) I) (C4 (z.H.V z.H.ports) I) (z.upper.qNX.map h)
  (C4 (z.l6 z.one) I) (C4 (z.l6 z.upper.stage) I) ?_
 exact z.upper.grid.legal_strut.map (j.map h)
def zL0(hs:z.H.Extra s)(tag:Hy (Fin 4))(j:(nF ℕ)):
  z.o6 (Marquee.Q8 (z:=z.H) z.ribbon s tag j):=
 let a:=z.sY hs z.upper.stage
 if p:tag=std 3/\z.H.Live s then
  ((z.Uq p.2 ((show z.H.Ribbon from z.ribbon).dO j)).comp a).move
   (by rw[Marquee.Q8,SJ p])
 else a.move (by rw[Marquee.Q8,BJ p])
def Vq(i:z.H.Ports):z.o6 (z.H.jA i):=
 z.LL (z.H.zK z.upper.stage i)
lemma zy8{z:Plates true}(f:z.Ribbon):lL f.gate:=by
 let F:Arr (nF ℕ) z.branch:=by
  refine(im (aD (aD (aD pS z.k) z.L) f) _).pick ?_;exact λρ (j:ℕ) σ=>if ρ.2 σ % 2^(j+1)<2^j then 0 else 1
 have h:f.gate=ieval F:=by
  funext j;refine(aA (aD (aD (aD (aD pS z.k) z.L) f) j) _).use ?_;intro;rfl
 rw[h];exact G4 F
lemma zy9(z:Params):lL z.Live:=by
 refine T4 λI _ h=> ?_;have p:=C4 z.slotCap I;have b:=U2 Stamp.toBand h;have a:=U2 (λy:ℝ=>y⁻¹) (U2 Band.a b)
 exact(legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y) (U2 Band.b b) p))).app
  ((legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y) a p))).app
   (legal_truth.map (G2 (λx y:ℝ=>x<=y) (U2 Stamp.t h) p)))
lemma zy7(z:Params):lL z.Extra:=by
 refine T4 λI _ h=> ?_;have b:=U2 Stamp.toBand h;have a:=U2 (λy:ℝ=>y⁻¹) (U2 Band.a b)
 exact(legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y)
   (U2 Stamp.t h) (C4 z.loft I)))).app
  ((legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y) a (C4 (z.bar^2) I)))).app
   (legal_truth.map (G2 (λx y:ℝ=>x<=y) (U2 Band.b b) (C4 z.slotCap I))))
lemma Jo(j:Fin 4):lL (λx:Hy (Fin 4)=>x=std j):=
 T4 λI _ h=>((legal_internal_eq.map (C4 (fixed (Fin 4)) I)).app h).app (C4 (std j) I)
lemma qQP:lL (@zL0 z):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>
   A4 λ _ t _ c=>A4 λI u _ d=> ?_
 have s:=((a.reindex r).reindex t).reindex u;have k:=c.reindex u;have v:=(b.reindex t).reindex u;have j:=d;have h:=((z.Og.map (C4 (z.H.ports:nF ℝ) I)).app s).app v;have l:=h.app (E5 λ _=>z.upper.stage);unfold zL0;dsimp only;refine plot_dite ((legal_and.map ((Jo 3).map k)).app ((zy9 z.H.toParams).map s)) ?_ ?_
 · refine A4 λJ w p _=> ?_
   have x:=s.reindex w;have g:=(zy8 (z:=z.H) z.ribbon).map (j.reindex w);have B:=((z.qQO.map x).app g).app (E5 λi=>(p i).2);have y:=z.H.legal_X.map x;have q:=(z.H.legal_ev.map x).app (C4 (z.H.ports:nF ℝ) J);refine qkj ?_ _
   refine VE (m:=(z.fuel .high).toMill) (r:=z.pool)
    (C4 (z.H.V z.H.ports) J) y y q ((z.H.legal_br.map x).app g) ?_ (l.reindex w)
   exact B.app (E5 λi=>(show z.H.Ribbon from z.ribbon).dO _)
 ·exact A4 λ _ w _ _=>qkj (l.reindex w) _
lemma qQU:lL (@Vq z):=by
 have v:lL (@hval z.H.ports):=T4 λI _ h=>M1 _ _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 z.H.ports I)) h)
 refine T4 λI x a=> ?_
 have m:=z.H.SF.map
  (G2 (λx y:ℕ=>x^y) (C4 (base z.H.n) I) (v.map a))
 exact(((z.FO.map (C4 (1:nF ℝ) I)).app
  (C4 (z.H.ports:nF ℝ) I)).app m).app
  (E5 λi=>z.H.zK z.upper.stage (x i))
def zL7(tag:Hy (Fin 4))(pad:z.H.K6)(j:(nF ℕ))(s:Slot)(i:z.H.Ports):
  z.o6 (z.upper.pick z.ribbon tag pad j s i):=
 if h:tag=std 0 then (z.zLX pad).move (by rw[Marquee.pick,SJ h])
 else if p:tag≠std 1/\z.H.Extra s then
  ((z.LL (z.upper.session p.2)).comp
   ((z.zL0 p.2 tag j).comp (z.Vq i))).move
   (by rw[Marquee.pick,BJ h,SJ p];rfl)
 else (z.LL (z.H.iP z.upper.stage (by(nlinarith only[(Params.EB z.H.toParams).left])) j)).move
  (by rw[Marquee.pick,BJ h,BJ p])
def zL8(a:z.H.dZ M5 o9):
  z.o6 (z.upper.select z.ribbon M5 o9 a):=
 z.zL7 (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
  (Bench.R8 (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))
set_option synthInstance.maxSize 2048 in
lemma qQV:lL (@zL7 z):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>A4 λ _ t _ c=>
   A4 λ _ u _ d=>A4 λI v _ e=> ?_
 have W:=(((a.reindex r).reindex t).reindex u).reindex v;have R:=((b.reindex t).reindex u).reindex v;have E:=d.reindex v;have j:=(c.reindex u).reindex v;unfold zL7;refine plot_dite ((Jo 0).map W) ?_ ?_
 ·exact A4 λ _ w _ _=>qkj (z.qQM.map (R.reindex w)) _
 refine A4 λJ w _ _=> ?_;have q:=W.reindex w;have s:=E.reindex w;have n:=j.reindex w;have l:=e.reindex w
 refine plot_dite ((legal_and.map (legal_not.map ((Jo 1).map q))).app
   ((zy7 z.H.toParams).map s)) ?_ ?_
 · refine A4 λL h p _=> ?_
   have k:=s.reindex h;have f:=C4 (z.H.V 1) L;have o:=C4 (z.H.V z.H.ports) L;have Q:=z.H.legal_X.map k;have T:=z.H.pE.map (l.reindex h)
   have Z:=(((Marquee.qOf (z:=z.H) z.ribbon).map k).app
     (q.reindex h)).app (n.reindex h)
   have c:=((((Hom.legal_comp.map f).app o).app Q).app Z).app T;have x:=pL.map k;have y:=C4 (z.H.ports:nF ℝ) L;have A:=C4 (1:z.H.mat) L;have g:=((z.H.legal_vx.map x).app y).app A;refine qkj ?_ _;refine VE (m:=(z.fuel .high).toMill) (r:=z.pool) f Q o c g ?_ ?_
   · exact(((z.FO.map x).app y).app A).app
      (E5 λi=>z.upper.session (p i).2)
   · refine VE (m:=(z.fuel .high).toMill) (r:=z.pool) f o Q T Z ?_
      (z.qQU.map (l.reindex h))
     exact(((z.qQP.map k).app (E5 λi=>(p i).2)).app
      (q.reindex h)).app (n.reindex h)
 · refine A4 λL h _ _=> ?_
   have p:=C4 (2:nF ℕ) L;have q:=G2 (λx y:ℕ=>x^y) p (n.reindex h);have t:=G2 (λx y:ℕ=>x % y) q (C4 (logUnit z.H.n) L);have A:=z.H.SF.map (G2 (λx y:ℕ=>x^y) p t)
   have g:=((z.FO.map (C4 (1:nF ℝ) L)).app
     (C4 (z.H.ports:nF ℝ) L)).app A
   refine qkj ?_ _
   exact g.app (E5 λ _=>z.H.iP z.upper.stage
     (by nlinarith only[z.H.EB.1]) _)
lemma qQW:lL (@zL8 z):=by
 have v:lL (@hval M5):=T4 λI _ h=>M1 _ _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 M5 I)) h)
 refine T4 λI _ h=> ?_;have b:=legal_isnd.map h;have c:=legal_isnd.map b;have d:=legal_isnd.map c
 exact((((z.qQV.map (legal_ifst.map h)).app (legal_ifst.map b)).app
  (v.map (legal_ifst.map c))).app (Bench.qOp.map (legal_ifst.map d))).app (legal_isnd.map d)
def zL6:z.o6 (z.H.parcel z.H.ports):=by
 unfold Plates.parcel
 haveI:(z.input .high).G.Small z.H.Ports:=inferInstanceAs (z.H.G.Small z.H.Ports)
 exact Dress.copi (g:=λi=>z.H.jA i) (z.l6 z.upper.stage) z.Vq z.H.pE z.qQU
def KL:z.o6 z.upper.T6:=
 z.zL6.inverse (z.upper.CV z.upper.stage)
def Tq(a:z.Guards):z.o6 (z.guard a):=
 Dress.move ((Dress.spell z.KL.dst (z.l6 z.one)
  (Spell.eval (I:=z.H.Ports) (λ _=>z.H.V 1) (isnd a))).comp (z.KL.comp (z.zL8 (ifst a)))) rfl
lemma qQN:lL z.Tq:=by
 refine T4 λI _ h=> ?_;have x:=C4 (z.H.V 1) I;have y:=C4 (z.H.V (z.H.ports:nF ℝ)) I;have w:=C4 ((z.H.V 1).pow z.H.Ports) I;have v:=(z.upper.qQd z.ribbon M5 o9).map (legal_ifst.map h);have l:=C4 z.upper.T6 I;have g:=((((Hom.legal_comp.map x).app y).app w).app l).app v;have a:=C4 z.H.Ports I;have b:=E5 λ _:I=>(inferInstance:z.H.G.Small z.H.Ports);have c:=PW (X:=z.H.Ports.El) (z.H.V 1) I;have j:=(((Hom.legal_eval.map a).app b).app c).app (legal_isnd.map h)
 unfold Tq;refine qkj ?_ _;refine VE (m:=(z.fuel .high).toMill) (r:=z.pool) x w x g j ?_ ?_
 · exact Io (m:=(z.fuel .high).toMill) (r:=z.pool) w x j
    (C4 z.KL.dst I) (C4 (z.l6 z.one) I)
    ((((Spell.legal_eval.map a).app b).app c).app (legal_isnd.map h))
 · exact VE (m:=(z.fuel .high).toMill) (r:=z.pool) x y w v l
    (C4 z.KL I) (z.qQW.map (legal_ifst.map h))
end EllipticRank.Desk.Roost
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank.Desk
open RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux
variable{c:Quote}
lemma Oy(h:z.H.Client c):z.H.Pass c.s.mu z.H.ports 1:=
 h.live.mu.pass z.upper.stage (W5 (by
  linarith only[HB.ell_pos c.s.I,h.live.f5.ports,Slot.ell_lt c.s]))
lemma Py(h:z.H.Client c):
  z.H.Pass (z.H.Y9 c) z.H.ports (z.H.natMat (z.H.I5 c.s.mu)):=
 z.H.VG h.live.mu.1 (z.upper.YA h) z.upper.stage
  (W5 (by unfold Params.Y9;linarith only[]))
def zL1(h:z.H.Client c):z.o6 (z.H.PM c):=
 (z.LL (z.Oy h)).copair (z.LL (z.Py h))
def zL2(h:z.H.Client c){f:Arr Quota z.qaN}(hf:z.H.Filled c f)(i:Quota):
  z.o6 ((z.H.br c.s (f i)).comp (z.H.ev c.s c.x)):=
 (z.Uq h.live ((hf i).cheap h (h.wide rfl).2)).comp
  (z.sY h.live.f5 (h.wide rfl).1.width)
lemma qQQ:lL (@zL1 z):=by
 refine T4 λ _ _ a=>A4 λI r h _=> ?_;have q:=a.reindex r;have u:=pL.map (Plates.YD.map q);have d:=(Plates.cN z.H.toParams).map q;have w:=C4 (z.H.ports:nF ℝ) I;have o:=C4 (1:z.H.mat) I;have A:=z.H.SF.map (z.H.Iz.map u);have f:=((z.H.legal_vx.map u).app w).app o;have g:=((z.H.legal_vx.map d).app w).app A;have l:=(((z.FO.map u).app w).app o).app (E5 λi=>z.Oy (h i));have t:=(((z.FO.map d).app w).app A).app (E5 λi=>z.Py (h i))
 have y:=(Dress.legal_copair (m:=z.high) (r:=z.pool)).map (z.H.legal_V.map u);exact(((((y.app (z.H.legal_V.map w)).app (z.H.legal_V.map d)).app f).app g).app l).app t
lemma qQR:lL (@zL2 z):=by
 refine T4 λ _ _ a=>A4 λ _ r h _=>A4 λ _ t _ b=>
   A4 λ _ u k _=>A4 λI v j e=> ?_
 have q:=(((a.reindex r).reindex t).reindex u).reindex v;have s:=Plates.YD.map q;have x:=Plates.OI.map q;have f:=(b.reindex u).reindex v;have A:=(((legal_ieval.map (C4 Quota I)).app (C4 z.qaN I)).app f).app e;have l:=(z.H.legal_ev.map s).app x;have w:=(z.H.legal_br.map s).app A;have y:=z.H.legal_X.map s;let p:=λi=>h (t (u (v i)));refine VE (m:=z.high) (r:=z.pool) (z.H.legal_V.map x) y y l w ?_ ?_
 · exact(((z.qQO.map s).app A).app (E5 λi=>(p i).live)).app
    (E5 λi=>(k (v i) (j i)).cheap (p i) ((p i).wide rfl).2)
 · exact(((z.Og.map x).app s).app (E5 λi=>(p i).live.f5)).app
    (E5 λi=>((p i).wide rfl).1.width)
def zL4(h:z.H.Client c){f:Arr Quota z.qaN}(hf:z.H.Filled c f):
  z.o6 (z.H.vG c f):=
 Dress.move ((Dress.copi (I:=Quota) (z.l6 h.live.mu) (z.zL2 h hf) (cX z.H c f)
  ((((z.qQR.app (legal_all c)).app (legal_all h)).app (legal_all f)).app (legal_all hf))).neg.copair
  (z.sY h.live.f5 (h.wide rfl).2.width)) rfl
def zL9(h:z.H.Client c){f:Arr Quota z.qaN}(hf:z.H.Filled c f):
  z.o6 (z.qT c f):=
 Dress.move (z.KL.comp ((z.zL1 h).comp ((z.zL4 h hf).twin
  (Dress.id (z.l6 (z.upper.YA h)))))) rfl
lemma qkc(a:Plates true):
  lL (λ(c:Quote) (f:a.Cart) (i:Quota)=>(a.br c.s (f i)).comp (a.ev c.s c.x)):=by
 refine T4 λ _ _ h=>A4 λ _ r _ f=>A4 λI t _ i=> ?_;have b:=(h.reindex r).reindex t;have s:=Plates.YD.map b;have x:=Plates.OI.map b
 have e:=(((legal_ieval.map (C4 Quota I)).app (C4 a.branch I)).app
  (f.reindex t)).app i
 have g:=(a.legal_br.map s).app e;have v:=a.legal_X.map s;exact((((Hom.legal_comp.map (a.legal_V.map x)).app v).app v).app g).app ((a.legal_ev.map s).app x)
lemma qjw{I:Probe}(c₀:I->Quote)(p:∀i,z.H.Client (c₀ i))(f₀:I->(Arr Quota z.qaN).El)(d₀:∀i,z.H.Filled (c₀ i) (f₀ i))(q:Plot c₀)(f:Plot f₀):Plot (λi=>z.zL4 (p i) (d₀ i)):=by
 have h:=E5 p;have d:=E5 d₀;have s:=Plates.YD.map q;have x:=Plates.OI.map q;have y:=Plates.PI.map q;have A:=z.H.legal_V.map x;have B:=z.H.legal_V.map y;have T:=z.H.legal_X.map s;have E:=C4 Quota I;have F:=E5 λ _:I=>(inferInstance:z.H.G.Small Quota);have P:=((HX.Obj.legal_pow.map A).app E).app F;have w:=(z.H.legal_ev.map s).app y;have H:=(((z.qQR.map q).app h).app f).app d
 have L:=(((z.Og.map y).app s).app
  (E5 λi=>(p i).live.f5)).app
  (E5 λi=>((p i).wide rfl).2.width)
 have U:=(z.yG.map (pL.map s)).app (E5 λi=>(p i).live.mu);have g:=((qkc z.H).map q).app f;have K:=(Dress.legal_copi (I:=Quota) (m:=z.high) (r:=z.pool)).map A;have D:=((((K.app T).app g).app U).app H);have R:=(D.app (E5 λi=>g.legal i)).app (E5 λi=>H.legal i);have j:Plot (λi (_:Quota)=>z.H.V (c₀ i).x):=A4 λ _ t _ _=>A.reindex t;have k:=((((Hom.legal_copi.map E).app F).app T).app j).app g;have n:=(((Dress.legal_neg (m:=z.high) (r:=z.pool)).map P).app T).app k
 have l:=((Hom.legal_neg.map P).app T).app k;have o:=(Dress.legal_copair (m:=z.high) (r:=z.pool)).map P;have y:=(((((o.app T).app B).app l).app w).app (n.app R)).app L
 have u:=qkj (m:=z.high) (r:=z.pool)
  (g:=λi=>z.H.vG (c₀ i) (f₀ i)) y (λ _=>rfl)
 exact u
lemma qQT:lL (@zL4 z):=
 T4 λ _ q a=>A4 λ _ r h _=>A4 λ _ t f b=>
  A4 λ _ u d _=>z.qjw _ (λi=>h (t (u i))) _ d
   (((a.reindex r).reindex t).reindex u) (b.reindex u)
lemma qQX:lL (@zL9 z):=by
 refine T4 λ _ _ a=>A4 λ _ r k b=>A4 λ _ t f₀ c=>
  A4 λI u _ d=> ?_
 have q:=((a.reindex r).reindex t).reindex u;have h:=(b.reindex t).reindex u;have f:=c.reindex u;have s:=Plates.YD.map q;have x:=Plates.OI.map q;have y:=Plates.PI.map q;have p:=pL.map s;have l:=z.H.legal_X.map s;have v:=(Plates.cN z.H.toParams).map q;have V:=z.H.legal_V.map v;have w:=C4 (z.H.V z.H.ports) I;have m:=C4 ((z.H.V 1).pow z.K) I;have E:=C4 Quota I;have F:=E5 λ _:I=>(inferInstance:z.H.G.Small Quota);have A:=((HX.Obj.legal_pow.map (z.H.legal_V.map x)).app E).app F
 have B:=(HX.Obj.legal_prod.map A).app (z.H.legal_V.map y);have T:=(HX.Obj.legal_prod.map l).app V;have g:=z.H.legal_load.map q
 have e:Plot (λi (j:Quota)=>f₀ (u i) j):=A4 λJ r _ h=>
  (((legal_ieval.map (C4 Quota J)).app (C4 z.qaN J)).app (f.reindex r)).app h
 have N:=(((((z.H.legal_emitCols.map E).app F).app s).app x).app y).app e;have J:=Hom.legal_id.map V;have R:=(((((Hom.legal_prod.map B).app l).app V).app V).app N).app J;have W:=((z.H.qPr.map p).app v).app (C4 (z.H.ports:nF ℝ) I);have M:=((((Hom.legal_comp.map g).app T).app w).app W).app R;unfold zL9;refine qkj ?_ _
 refine VE (m:=z.high) (r:=z.pool) g w m M (C4 z.upper.T6 I)
  (C4 z.KL I) ?_
 refine VE (m:=z.high) (r:=z.pool) g T w R W ((z.qQQ.map q).app h) ?_;have L:=(((z.qQT.map q).app h).app f).app d;have U:=(z.yG.map v).app (E5 λi=>z.upper.YA (k (t (u i))));have P:=((Dress.legal_id (m:=z.high) (r:=z.pool)).map V).app U;have Z:=(Dress.qQJ (m:=z.high) (r:=z.pool)).map B;exact((((((Z.app l).app V).app V).app N).app J).app L).app P
private abbrev booking(j:z.Tests):Arr Quota z.qaN:=z.order j
lemma qjL(j:z.Tests):z.M.Filled (z.quote j) (z.booking j):=z.filled j
lemma qjN(j:z.Tests):z.H.Filled (z.quote j) (z.booking j):=
 z.qjX (f:=z.booking j) (z.qjL j)
lemma qi6(j:z.Tests):z.H.Client (z.quote j):=z.OA (z.X2 j)
def VP(j:z.Tests):=z.zL9 (z.qi6 j) (f:=z.booking j) (z.qjN j)
lemma qP5:lL z.VP:=by
 refine T4 λI x h=> ?_
 have c:=(z.qQX.map (z.RJ.map h)).app
  (E5 λi=>z.qi6 (x i))
 have o:lL z.booking:=G4 z.order;exact(c.app (o.map h)).app (E5 λi=>z.qjN (x i))
lemma qka(d:Canvas (m:=z.high) z.pool (z.H.V 1))(a:∀i:z.Guards,z.o6 (z.guard i))(ha:lL a)(b:∀j:z.Tests,z.o6 (z.ask.tube j))(hb:lL b):z.Dressed where
 plain_V:=⟨⟨_,d.1.prop⟩,⟨_,d.2.prop⟩⟩
 plain_den:=⟨λj=>(b j).src.2.val,T4 λ _ _ h=>(hb.map h).1.2,λj=>(b j).src.2.prop⟩
 plain_guard:=⟨λi=>(a i).map.val,T4 λ _ _ h=>(ha.map h).2.2,λi=>(a i).map.prop⟩
 plain_tube:=⟨λj=>(b j).map.val,T4 λ _ _ h=>(hb.map h).2.2,λj=>(b j).map.prop⟩
lemma qv1:z.Dressed:=z.qka (z.l6 z.one) z.Tq z.qQN z.VP z.qP5
lemma zLy:z.ask.Valid z.pool:=z.valid z.qv1
end Desk.Roost
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Rep-> rR
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits.NSA.Pin21 RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Playhouse
lemma qlX(z:Playhouse)(c a):
  (z.cart c a).earn=hcard Quota*c.x+c.y-c.s.mu:=by
 have e:hcard z.Pod=hcard Quota:=by
  have p:=z.pad;(revert p;refine(askSt (aB (aB pS z.p) (EjN 14)) _).use ?_;rintro⟨⟨_,P⟩,h⟩ p);simp[p];exact p
 rw[Advert.earn,<-e,yI,GF];congr 2;(refine(askSt (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) _).use ?_;intro _);simp
end Playhouse
namespace Run
variable(z:Run)
abbrev row:z.Via z.Sock (Knobs.pi λ _:Quota=>z.B0):=
 Knobs.tuple (λi=>z.spool (z.stepIn (z.seat i)))
local instance:z.feed.knobs.Coherent:=
 FQ.Input.instCoherentKnobs z.feed
local instance:z.feed.knobs.Ar Quota:=⟨inferInstance⟩
local instance:(⊤ : Obs z.G).q.Small Quota:=inferInstanceAs (z.G.Small Quota)
lemma zse(i:Quota):
  (Knobs.eval (λ _:Quota=>z.B0) i).comp z.row =
   z.spool (z.stepIn (z.seat i)):=
 Knobs.Coherent.eval_tuple (K:=z.feed.knobs) (W:=λ _:Quota=>z.B0)
  (f:=λj=>z.spool (z.stepIn (z.seat j))) (PW z.B0) (by
   refine T4 λJ j hj=> ?_
   have h:Plot (λi=>z.stepIn (z.seat (j i))):=by
    unfold Playhouse.stepIn
    exact M1 _ _ _
     (X1 _ _ (C4 _ J) ((G4 z.seat).map hj))
   unfold spool
   exact M1 _ _ _ (X1 _ _ (C4 _ J) h))
open NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma qgg{p:FQ.Input}{j:NSA.ShelfModel.Stage}{P:Sample->Frame}{R S T U:p.Reg}{A B C D:∀i,Shape (P i).g}{x:p.Map R S}{y:p.Map S T}{z:p.Map T U}{X:∀i,(A i).Hom (B i)}{Y:∀i,(B i).Hom (C i)}{Z:∀i,(C i).Hom (D i)}(h:rR j p.f P)(a:rR j R.val A)(b:rR j S.val B)(c:rR j T.val C)(d:rR j U.val D)(f:rR j x X)(g:rR j y Y)(k:rR j z Z):
  @Knobs.Arr.comp p.knobs R T U z (@Knobs.Arr.comp p.knobs R S T y x) =
   @Knobs.Arr.comp p.knobs R S U (@Knobs.Arr.comp p.knobs S T U z y) x:=by
 refine((qdj h a c d k (qdj h a b c g f)).eq_iff
  (qdj h a b d (qdj h b c d k g) f)).mpr (Filter.Eventually.of_forall λi=> ?_)
 rfl
lemma qgf{p:FQ.Input}{R S T U:p.Reg}(x:p.Map R S)(y:p.Map S T)(z:p.Map T U):
  @Knobs.Arr.comp p.knobs R T U z (@Knobs.Arr.comp p.knobs R S T y x) =
   @Knobs.Arr.comp p.knobs R S U (@Knobs.Arr.comp p.knobs S T U z y) x:=by
 let h:=pT pS p.f C2;let k:=pT h R.val (Q2 (Y1 W1 here));let l:=pT k S.val (Q2 (Y1 W1 L2));let s:=pT l T.val (Q2 (Y1 W1 C3));let r:=pT s U.val (Q2 (Y1 W1 qh3));let u:=pT r x (Q2 (Y1 (Y1 (Y1 W1 qh4) qh3) C3));let v:=pT u y (Q2 (Y1 (Y1 (Y1 W1 qh5) qh3) C3));let q:=pT v z (Q2 (Y1 (Y1 (Y1 W1 qh6) qh3) C3));obtain⟨j,t,d⟩:=q.ok
 exact qgg d.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.2 d.1.1.1.1.1.2 d.1.1.1.1.2
  d.1.1.1.2 d.1.1.2 d.1.2 d.2
variable[PrismAPI][z.toPlayhouse.OffBook][z.Starry](sale:z.M9){c:Quote}{f:z.cfg.Cart}
include sale
omit [z.Starry] in
lemma Oa(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):
  (z.cart c f).Print (z.xI c f):=
 (z.Na sale z.v hc hf).stamp
lemma zGj(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):
   z.P9 (z.cable (z.xI c f)) z.wheel:=by
 intro a
 rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
 · right
   refine⟨(Knobs.eval (λ _:Quota=>z.B0) (z.H5 j)).comp (Knobs.fst ..),?_⟩;refine((z.zse (z.H5 j)).trans (by rw[Playhouse.Wn])).symm.trans ?_
   let W:=Knobs.pi (K:=z.feed.knobs) (λ _:Quota=>z.B0);let E:=Knobs.eval (K:=z.feed.knobs) (λ _:Quota=>z.B0) (z.H5 j)
   have q:=qgf (p:=z.feed) (R:=z.Sock) (S:=Knobs.prod (K:=z.feed.knobs) W z.B0)
     (T:=W) (U:=z.B0) z.wheel (Knobs.fst (K:=z.feed.knobs) W z.B0) E
   exact(HY (λY:z.Via z.Sock W=>E.comp Y)
     (Knobs.Coherent.fst_pair (K:=z.feed.knobs) z.row z.push).symm).trans q
 by_cases h:j=0
 ·subst j;right;exact⟨Knobs.snd ..,(Knobs.Coherent.snd_pair z.row z.push).symm⟩
 ·left;exact z.Zo (z.CM hc hf) (z.Oa sale hc hf) (Advert.yY _ h)
lemma qma(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):
   z.wC c f<=(Zone.pi λ _:Quota=>z.axis c.x).prod (z.axis c.y):=by
 have u:=z.sheath (z.CM hc hf) (z.Oa sale hc hf);refine dcP.mpr λ _ h=> ?_;rw[wheel,des,Zone.mem_prod,dc9,ddr,Zone.mem_pi (hW:=PW z.B0) (hU:=PW (z.axis c.x))];constructor
 · intro i
   have l:=u (z.stepIn (z.seat i));rw[Advert.BR,Playhouse.kw] at l;rw[<-Pin.act_eval,<-HX.act_comp,z.zse];exact l (dce _ h)
 · have r:=u z.there
   rw[Advert.zY,Playhouse.yI] at r;exact r (dce _ h)
lemma ql9(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):
  z.base.unit*(z.G.res (hcard Quota)*z.G.res c.x+z.G.res c.y-z.G.res c.s.mu) ≤
   (z.wC c f).dim:=by
 have q:=z.Na sale z.v hc hf;rw[Playhouse.qlX] at q;obtain⟨x,y⟩:=hc.wide rfl;have n:z.G.Mod (hcard Quota):=Scale.Small.mod;have a:=z.H8 (z.fC z.v x.1);have b:=z.H8 (z.fC z.v y.1);have m:=z.H8 (z.fC z.v hc.live.mu)
 rw[wC,(z.zGj sale hc hf).dim,<-L3 n a,<-ddt (n.mul a) b,
  <-Scale.res_sub ((n.mul a).add b) m]
 exact z.Bg q (((n.mul a).add b).sub m)
omit [z.Starry] in
lemma qmb(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):
  z.base.height (z.wC c f)<=z.G.res (z.cfg.cashBound c)*z.base.unit:=by
 have m:z.G.Mod (z.cfg.cashBound c):=by
  have e:=(z.CM hc hf).saleCredit;rw[Playhouse.jw] at e;exact e.mono z.cfg.rG.le
 rw[WU]
 have:z.base.G.Light z.base.primes:=z.cfg.g_small
 exact(z.base.Q.ht_isWeight.image_le ..).trans (z.qz7 (z.Na sale z.v hc hf) m)
end Run
end
open RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable[PrismAPI](z:Run)[z.toPlayhouse.OffBook]
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
