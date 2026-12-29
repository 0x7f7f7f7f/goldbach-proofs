import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D054
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):=@discharge j b p I w a
private abbrev zx (w:I) (a:Type v):=@dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:=@rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:=@Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zT (e:Prog.Env G) (F:G→Type v):=Prog.readType G F e
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → Grow85
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq85, AlmostLE → Le85, Much → Much85
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
abbrev Land (I:Type):=∀ c:A.Chip,c.P.Rack I
def earth (I):A.Land I:=fun c=>lanes I c.P.O
def sea (I):A.Land I:=fun c=>lanes I (c.P.crate c.D.k c.D.d)
variable {A} {I:Type} {c:A.Chip}
abbrev Chip.Vec (c:A.Chip) (I:Type):=I→c.P.F
def landLe (X Y:A.Land I):=X≤Y
def landInf (X Y:A.Land I):A.Land I:=X⊓ Y
def landSup (X Y:A.Land I):A.Land I:=X⊔ Y
def landHas (X:A.Land I) (x:c.Vec I):=x∈X c
def vecAdd (x y:c.Vec I):c.Vec I:=x+y
def vecSub (x y:c.Vec I):c.Vec I:=x-y
def vecNeg (x:c.Vec I):c.Vec I:=-x
def vecZero:c.Vec I:=0
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
private abbrev eQ (z:Params) (p:HPrime):=(zu (zu (zu (zu (zu Prog.empty (fun ρ=>StationField) z.k) (fun ρ=>Nat.Primes) p) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.1.2 p₀ ρ.1.2 ρ.2) z.maps)
private theorem rQ (z:Params) (p:HPrime) {b:Stage} {q:Prop}
  (k: ∀ {j s},Models j (eQ z p) s→Need j b q):q:=
 zc (fun _=>zx z.k _ (zs StationField) (fun _ a=>zx p _ (zs Nat.Primes) (fun _ c=>
  zx z.n _ (zs ℕ) (fun _ d=>zx z.bar _ (zs ℝ) (fun _ e=>
  zd z.maps _ (zt (zp (zp (zp zm a) d) e)) (fun r _ f=>
  k (zp (zp (zp (zp (zp zm (zi a r)) (zi c r)) (zi d r)) (zi e r)) f)))))))
variable {I:NSA.Obj.{0}}
abbrev Cell (p:HPrime):=(z.chip p).El
def parcel (p:HPrime) (I:NSA.Obj.{0}):=zT (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (((ρ.1).2) (((((ρ.1).1).1).1).2)) (ρ.2))
abbrev Land (p:HPrime) (I:NSA.Obj.{0}):=(z.parcel p I).El
def vec (c:z.Cell p) (I:NSA.Obj.{0}):=zT (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip ((ρ.2) ((((ρ.1).1).1).2))) c) (fun ρ=>Type) I) (fun ρ=>Atlas.Chip.Vec ((ρ.1).2) (ρ.2))
def sea:z.Land p I:=(zv (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ=>Atlas.sea (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (Params.parcel z p I) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h17=>zb (zf (zp mQ h17) (zt (zp mQ h17)))))))
def earth:z.Land p I:=(zv (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ=>Atlas.earth (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (Params.parcel z p I) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h17=>zb (zf (zp mQ h17) (zt (zp mQ h17)))))))
variable {z} {c:z.Cell p}
instance:LE (z.Land p I):=⟨fun X Y=>(zw (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.landLe ρ.1.2 ρ.2))⟩
instance:Min (z.Land p I):=⟨fun X Y=>(zv (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) (fun ρ=>Atlas.landInf ρ.1.2 ρ.2) (Params.parcel z p I) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h19=>zd X _ (zt (zp mQ h19)) (fun r20 _ h22=>zd Y _ (zt (zp (Models.reidx mQ r20) (zi h19 r20))) (fun r23 _ h25=>zb (zf (zp (zp (zp (Models.reidx (Models.reidx mQ r20) r23) (zi (zi h19 r20) r23)) (zi h22 r23)) h25) (zt (zp (Models.reidx (Models.reidx mQ r20) r23) (zi (zi h19 r20) r23))))))))))⟩
instance:Max (z.Land p I):=⟨fun X Y=>(zv (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) (fun ρ=>Atlas.landSup ρ.1.2 ρ.2) (Params.parcel z p I) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h19=>zd X _ (zt (zp mQ h19)) (fun r20 _ h22=>zd Y _ (zt (zp (Models.reidx mQ r20) (zi h19 r20))) (fun r23 _ h25=>zb (zf (zp (zp (zp (Models.reidx (Models.reidx mQ r20) r23) (zi (zi h19 r20) r23)) (zi h22 r23)) h25) (zt (zp (Models.reidx (Models.reidx mQ r20) r23) (zi (zi h19 r20) r23))))))))))⟩
private abbrev Row85:=Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
 ∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2
private abbrev frame85 (t:Row85):=t.2 t.1.1.1.2
section
variable {j:Stage} {R:Sample→Row85} {S:Sample→Type}
 {X Y:z.Land p I} {U V:∀i,(frame85 (R i)).Land (S i)}
private lemma land85 (a:Models j (eQ z p) R) (b:Rep j I S):
  Rep j (z.parcel p I) (fun i=>(frame85 (R i)).Land (S i)):=
 rep_readType _ _ _ _ (zp a b)
private lemma le85 (a:Models j (eQ z p) R) (b:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
  Tr j (X≤Y) (fun i=>U i≤V i):=
 tr_readProp _ _ _ _ (zp (zp (zp a b) x) y)
private lemma inf85 (a:Models j (eQ z p) R) (b:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
  Rep j (min X Y) (fun i=>U i⊓ V i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp a b) x) y)
private lemma sup85 (a:Models j (eQ z p) R) (b:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
  Rep j (max X Y) (fun i=>U i⊔ V i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp a b) x) y)
end
private lemma three85 (X Y Z:z.Land p I):
  ∃ (j:Stage) (R:Sample→Row85) (S:Sample→Type) (U V W:∀i,(frame85 (R i)).Land (S i)),
  Models j (eQ z p) R∧ Rep j I S∧ Rep j X U∧ Rep j Y V∧ Rep j Z W:=by
 refine rQ z p (b:=.first) ?_
 intro j R a
 apply doneBase
 obtain ⟨r,S,b⟩:=(rep_std j Type).exists_rep I
 have m:=a.reidx r
 obtain ⟨d,U,x⟩:=(land85 m b).exists_rep X
 obtain ⟨e,V,y⟩:=(land85 (m.reidx d) (b.reidx d)).exists_rep Y
 obtain ⟨f,W,w⟩:=(land85 ((m.reidx d).reidx e) ((b.reidx d).reidx e)).exists_rep Z
 exact ⟨_,_,_,_,_,_,((m.reidx d).reidx e).reidx f,((b.reidx d).reidx e).reidx f,
  (x.reidx e).reidx f,y.reidx f,w⟩
instance:Lattice (z.Land p I) where
 sup:=max
 inf:=min
 le_refl:=by
  intro X
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X X X
  apply (le85 a b x x).mpr
  exact Filter.Eventually.of_forall fun i=>le_refl _
 le_trans:=by
  intro X Y Z h k
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y Z
  apply (le85 a b x w).mpr
  filter_upwards [(le85 a b x y).mp h,(le85 a b y w).mp k] with i h k
  exact le_trans h k
 le_antisymm:=by
  intro X Y h k
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y X
  apply (x.eq_iff y).mpr
  filter_upwards [(le85 a b x y).mp h,(le85 a b y x).mp k] with i h k
  exact le_antisymm h k
 inf_le_left:=by
  intro X Y
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y X
  apply (le85 a b (inf85 a b x y) x).mpr
  exact Filter.Eventually.of_forall fun i=>inf_le_left
 inf_le_right:=by
  intro X Y
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y X
  apply (le85 a b (inf85 a b x y) y).mpr
  exact Filter.Eventually.of_forall fun i=>inf_le_right
 le_inf:=by
  intro X Y Z h k
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y Z
  apply (le85 a b x (inf85 a b y w)).mpr
  filter_upwards [(le85 a b x y).mp h,(le85 a b x w).mp k] with i h k
  exact le_inf h k
 le_sup_left:=by
  intro X Y
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y X
  apply (le85 a b x (sup85 a b x y)).mpr
  exact Filter.Eventually.of_forall fun i=>le_sup_left
 le_sup_right:=by
  intro X Y
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y X
  apply (le85 a b y (sup85 a b x y)).mpr
  exact Filter.Eventually.of_forall fun i=>le_sup_right
 sup_le:=by
  intro X Y Z h k
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y Z
  apply (le85 a b (sup85 a b x y) w).mpr
  filter_upwards [(le85 a b x w).mp h,(le85 a b y w).mp k] with i h k
  exact sup_le h k
instance:IsModularLattice (z.Land p I) where
 sup_inf_le_assoc_of_le:=by
  intro X Y Z h
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y Z
  apply (le85 a b (inf85 a b (sup85 a b x y) w) (sup85 a b x (inf85 a b y w))).mpr
  filter_upwards [(le85 a b x w).mp h] with i h
  intro c
  exact IsModularLattice.sup_inf_le_assoc_of_le (V i c) (h c)
instance:Zero (z.vec c I):=⟨(zv (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) c) (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2) (fun ρ=>Atlas.vecZero) (Params.vec z c I) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r17 _ h19=>zx I _ (zs Type) (fun _ h21=>zb (zf (zp (zp (Models.reidx mQ r17) h21) h19) (zt (zp (zp (Models.reidx mQ r17) h19) h21))))))))⟩
instance:Add (z.vec c I):=⟨fun x y=>(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) c) (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2) x) (fun ρ=>Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) y) (fun ρ=>Atlas.Chip.Vec ρ.1.1.2 ρ.1.1.1.2) (fun ρ=>Atlas.vecAdd ρ.1.2 ρ.2) (Params.vec z c I) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r19 _ h21=>zx I _ (zs Type) (fun _ h23=>zd x _ (zt (zp (zp (Models.reidx mQ r19) h21) h23)) (fun r24 _ h26=>zd y _ (zt (zp (zp (Models.reidx (Models.reidx mQ r19) r24) (zi h21 r24)) (zi h23 r24))) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r19) r24) r27) (zi (zi h23 r24) r27)) (zi (zi h21 r24) r27)) (zi h26 r27)) h29) (zt (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r19) r24) r27) (zi (zi h21 r24) r27)) (zi (zi h23 r24) r27)))))))))))⟩
instance:Sub (z.vec c I):=⟨fun x y=>(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) c) (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2) x) (fun ρ=>Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) y) (fun ρ=>Atlas.Chip.Vec ρ.1.1.2 ρ.1.1.1.2) (fun ρ=>Atlas.vecSub ρ.1.2 ρ.2) (Params.vec z c I) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r19 _ h21=>zx I _ (zs Type) (fun _ h23=>zd x _ (zt (zp (zp (Models.reidx mQ r19) h21) h23)) (fun r24 _ h26=>zd y _ (zt (zp (zp (Models.reidx (Models.reidx mQ r19) r24) (zi h21 r24)) (zi h23 r24))) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r19) r24) r27) (zi (zi h23 r24) r27)) (zi (zi h21 r24) r27)) (zi h26 r27)) h29) (zt (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r19) r24) r27) (zi (zi h21 r24) r27)) (zi (zi h23 r24) r27)))))))))))⟩
instance:Neg (z.vec c I):=⟨fun x=>(zv (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) c) (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2) x) (fun ρ=>Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (fun ρ=>Atlas.vecNeg ρ.2) (Params.vec z c I) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r18 _ h20=>zx I _ (zs Type) (fun _ h22=>zd x _ (zt (zp (zp (Models.reidx mQ r18) h20) h22)) (fun r23 _ h25=>zb (zf (zp (zp (zp (Models.reidx (Models.reidx mQ r18) r23) (zi h22 r23)) (zi h20 r23)) h25) (zt (zp (zp (Models.reidx (Models.reidx mQ r18) r23) (zi h20 r23)) (zi h22 r23))))))))))⟩
section
variable {j:Stage} {R:Sample→Row85} {S:Sample→Type} {C:∀i,(frame85 (R i)).Chip}
 {x y:z.vec c I} {u v:∀i,(C i).Vec (S i)}
private lemma cell85 (a:Models j (eQ z p) R):
 Rep j (z.chip p) (fun i=>(frame85 (R i)).Chip):=rep_readType _ _ _ _ a
private lemma vec85 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C):
 Rep j (z.vec c I) (fun i=>(C i).Vec (S i)):=rep_readType _ _ _ _ (zp (zp a d) b)
private lemma nul85 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C):
  Rep j (0:z.vec c I) (fun i=>(0:(C i).Vec (S i))):=
 rep_read _ _ _ _ _ _ _ (zp (zp a b) d)
private lemma add85 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (x0:Rep j x u) (y0:Rep j y v):
  Rep j (x+y) (fun i=>u i+v i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) d) x0) y0)
private lemma sub85 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (x0:Rep j x u) (y0:Rep j y v):
  Rep j (x-y) (fun i=>u i-v i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) d) x0) y0)
private lemma neg85 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (x0:Rep j x u):
  Rep j (-x) (fun i=>-u i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp a b) d) x0)
end
private lemma trio85 (x y w:z.vec c I):
  ∃ (j:Stage) (R:Sample→Row85) (S:Sample→Type) (C:∀i,(frame85 (R i)).Chip)
   (U V W:∀i,(C i).Vec (S i)),Models j (eQ z p) R∧ Rep j I S∧ Rep j c C∧
    Rep j x U∧ Rep j y V∧ Rep j w W:=by
 refine rQ z p (b:=.first) ?_
 intro j R a
 apply doneBase
 obtain ⟨q,C,d⟩:=(cell85 a).exists_rep c
 obtain ⟨r,S,b⟩:=(rep_std q.stage Type).exists_rep I
 have m:=(a.reidx q).reidx r
 have k:=d.reidx r
 have u:=vec85 m b k
 obtain ⟨i,U,x0⟩:=u.exists_rep x
 obtain ⟨e,V,y0⟩:=(u.reidx i).exists_rep y
 obtain ⟨f,W,w0⟩:=((u.reidx i).reidx e).exists_rep w
 exact ⟨_,_,_,_,_,_,_,((m.reidx i).reidx e).reidx f,((b.reidx i).reidx e).reidx f,
  ((k.reidx i).reidx e).reidx f,(x0.reidx e).reidx f,y0.reidx f,w0⟩
instance:AddCommGroup (z.vec c I):={
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 zero_add:=by
  intro x
  obtain ⟨j,R,S,C,U,V,W,a,b,d,u,v,t⟩:=trio85 x x x
  exact ((add85 a b d (nul85 a b d) u).eq_iff (u)).mpr (Filter.Eventually.of_forall fun i=>zero_add _)
,add_zero:=by
  intro x
  obtain ⟨j,R,S,C,U,V,W,a,b,d,u,v,t⟩:=trio85 x x x
  exact ((add85 a b d u (nul85 a b d)).eq_iff (u)).mpr (Filter.Eventually.of_forall fun i=>add_zero _)
,add_assoc:=by
  intro x y w
  obtain ⟨j,R,S,C,U,V,W,a,b,d,u,v,t⟩:=trio85 x y w
  exact ((add85 a b d (add85 a b d u v) t).eq_iff (add85 a b d u (add85 a b d v t))).mpr (Filter.Eventually.of_forall fun i=>add_assoc _ _ _)
,add_comm:=by
  intro x y
  obtain ⟨j,R,S,C,U,V,W,a,b,d,u,v,t⟩:=trio85 x y x
  exact ((add85 a b d u v).eq_iff (add85 a b d v u)).mpr (Filter.Eventually.of_forall fun i=>add_comm _ _)
 neg_add_cancel:=by
  intro x
  obtain ⟨j,R,S,C,U,V,W,a,b,d,u,v,t⟩:=trio85 x x x
  exact ((add85 a b d (neg85 a b d u) u).eq_iff (nul85 a b d)).mpr (Filter.Eventually.of_forall fun i=>neg_add_cancel _)
 sub_eq_add_neg:=by
  intro x y
  obtain ⟨j,R,S,C,U,V,W,a,b,d,u,v,t⟩:=trio85 x y x
  exact ((sub85 a b d u v).eq_iff (add85 a b d u (neg85 a b d v))).mpr (Filter.Eventually.of_forall fun i=>sub_eq_add_neg _ _)
 }
namespace Land
variable {X Y:z.Land p I} {x y:z.vec c I}
def Holds (X:z.Land p I) (x:z.vec c I):=zw (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Chip (((ρ.1).2) (((((ρ.1).1).1).1).2))) c) (fun ρ=>Atlas.Land ((((ρ.1).1).2) ((((((ρ.1).1).1).1).1).2)) ((ρ.1).2)) X) (fun ρ=>Atlas.Chip.Vec ((ρ.1).2) (((ρ.1).1).2)) x) (fun ρ=>Atlas.landHas
 ((ρ.1).2) (ρ.2))
section
variable {j:Stage} {R:Sample→Row85} {S:Sample→Type} {C:∀i,(frame85 (R i)).Chip}
 {u:∀i,(C i).Vec (S i)} {U:∀i,(frame85 (R i)).Land (S i)}
private lemma has85 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (l:Rep j X U) (v:Rep j x u):
  Tr j (Holds X x) (fun i=>u i∈ U i (C i)):=
 tr_readProp _ _ _ _ (zp (zp (zp (zp a b) d) l) v)
end
end Land
end Params
namespace Params.Land
open NSA.ShelfModel Filter
variable [PrismAPI] {z:Params} {p:HPrime} {c:z.Cell p} {I:NSA.Obj.{0}}
 {X Y:z.Land p I} {x y:z.vec c I}
private lemma both85 (X Y:z.Land p I) (x y:z.vec c I):
  ∃ (j:Stage) (R:Sample→Row85) (S:Sample→Type) (C:∀i,(frame85 (R i)).Chip)
   (U V:∀i,(frame85 (R i)).Land (S i)) (u v:∀i,(C i).Vec (S i)),
   Models j (eQ z p) R∧ Rep j I S∧ Rep j c C∧ Rep j X U∧ Rep j Y V∧ Rep j x u∧ Rep j y v:=by
 obtain ⟨j,R,S,C,u,v,_,a,b,d,h,k,_⟩:=trio85 x y x
 obtain ⟨i,U,l⟩:=(land85 a b).exists_rep X
 obtain ⟨r,V,m⟩:=((land85 a b).reidx i).exists_rep Y
 exact ⟨_,_,_,_,_,_,_,_,(a.reidx i).reidx r,(b.reidx i).reidx r,(d.reidx i).reidx r,l.reidx r,m,
  (h.reidx i).reidx r,(k.reidx i).reidx r⟩
lemma le_iff:X≤Y↔ ∀ ⦃c:z.Cell p⦄ ⦃x:z.vec c I⦄,(Params.Land.Holds X x)→(Params.Land.Holds Y x):=by
 obtain ⟨j,R,S,U,V,_,a,b,l,m,_⟩:=three85 X Y X
 refine (le85 a b l m).trans (Iff.symm ?_)
 refine tr_all _ _ (fun c:z.Cell p=>∀ x:z.vec c I,Holds X x→Holds Y x)
  (fun i c=>∀ v:(c:(frame85 (R i)).Chip).Vec (S i),v∈ U i c→ v∈ V i c) (cell85 a) ?_
 intro c r C d
 refine tr_all _ _ (fun x:z.vec c I=>Holds X x→Holds Y x)
  (fun i v=>v∈ U (r i) (C i)→ v∈ V (r i) (C i)) (vec85 (a.reidx r) (b.reidx r) d) ?_
 intro x w u h
 exact tr_arrow _ _ _ _
  (has85 ((a.reidx r).reidx w) ((b.reidx r).reidx w) (d.reidx w) ((l.reidx r).reidx w) h)
  (has85 ((a.reidx r).reidx w) ((b.reidx r).reidx w) (d.reidx w) ((m.reidx r).reidx w) h)
lemma Holds.mono (h:(Params.Land.Holds X x)) (le:X≤Y):(Params.Land.Holds Y x):=le_iff.mp le h
lemma Holds.add (h:(Params.Land.Holds X x)) (k:(Params.Land.Holds X y)):(Params.Land.Holds X (x+y)):=by
 obtain ⟨j,R,S,C,U,_,u,v,a,b,d,l,_,p1,p2⟩:=both85 X X x y
 apply (has85 a b d l (add85 a b d p1 p2)).mpr
 filter_upwards [(has85 a b d l p1).mp h,(has85 a b d l p2).mp k] with i g f
 exact add_mem g f
lemma Holds.sub (h:(Params.Land.Holds X x)) (k:(Params.Land.Holds X y)):(Params.Land.Holds X (x-y)):=by
 obtain ⟨j,R,S,C,U,_,u,v,a,b,d,l,_,p1,p2⟩:=both85 X X x y
 apply (has85 a b d l (sub85 a b d p1 p2)).mpr
 filter_upwards [(has85 a b d l p1).mp h,(has85 a b d l p2).mp k] with i g f
 exact sub_mem g f
@[simp] lemma holds_zero:(Params.Land.Holds X ((0:z.vec c I))):=by
 obtain ⟨j,R,S,C,U,_,u,v,a,b,d,l,_,_,_⟩:=both85 X X (0:z.vec c I) 0
 exact (has85 a b d l (nul85 a b d)).mpr (Filter.Eventually.of_forall fun i=>zero_mem _)
@[simp] lemma holds_inf:(Params.Land.Holds (X⊓ Y) x)↔(Params.Land.Holds X x)∧(Params.Land.Holds Y x):=by
 obtain ⟨j,R,S,C,U,V,u,_,a,b,d,l,m,h,_⟩:=both85 X Y x x
 exact (has85 a b d (inf85 a b l m) h).trans
  (Iff.symm (tr_and _ _ _ _ (has85 a b d l h) (has85 a b d m h)))
lemma holds_sup:(Params.Land.Holds (X⊔ Y) x)↔ ∃ y z,(Params.Land.Holds X y)∧(Params.Land.Holds Y z)∧y+z=x:=by
 obtain ⟨j,R,S,C,U,V,u,_,a,b,d,l,m,h,_⟩:=both85 X Y x x
 have s:Tr j (∃ y w:z.vec c I,Holds X y∧ Holds Y w∧ y+w=x)
   (fun i=>∃ y w:(C i).Vec (S i),y∈U i (C i)∧ w∈V i (C i)∧ y+w=u i):=by
  refine tr_ex _ _ _ _ (vec85 a b d) ?_
  intro y r Y0 e
  refine tr_ex _ _ _ _ ((vec85 a b d).reidx r) ?_
  intro w q W f
  have a':=(a.reidx r).reidx q
  have b':=(b.reidx r).reidx q
  have d':=(d.reidx r).reidx q
  exact tr_and _ _ _ _ (has85 a' b' d' ((l.reidx r).reidx q) (e.reidx q))
   (tr_and _ _ _ _ (has85 a' b' d' ((m.reidx r).reidx q) f)
    ((add85 a' b' d' (e.reidx q) f).eq_iff ((h.reidx r).reidx q)))
 refine (has85 a b d (sup85 a b l m) h).trans (Iff.trans ?_ (Iff.symm s))
 apply Filter.eventually_congr
 exact Filter.Eventually.of_forall fun i=>by
  simp only [exists_and_left]
  exact (@Submodule.mem_sup _ _ _ _ _ (u i) (U i (C i)) (V i (C i)))
lemma sea_earth:(z.sea:z.Land p I)≤z.earth:=by
 refine rQ z p (b:=.first) ?_
 intro j R a
 apply doneBase
 obtain ⟨r,S,b⟩:=(rep_std j Type).exists_rep I
 have m:=a.reidx r
 have h:Rep r.stage (z.sea:z.Land p I) (fun i=>(frame85 (R (r i))).sea (S i)):=
  rep_read _ _ _ _ _ _ _ (zp m b)
 have k:Rep r.stage (z.earth:z.Land p I) (fun i=>(frame85 (R (r i))).earth (S i)):=
  rep_read _ _ _ _ _ _ _ (zp m b)
 exact (le85 m b h k).mpr (Filter.Eventually.of_forall fun _ _=>lanes_mono _ (crate_O ..))
end Params.Land
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
open DeskTheory FMeasure
lemma wt_total (k₀:StationField) (p:Nat.Primes):
  ∑ _v:FinEmb k₀.K p,wt k₀.K=1:=by
 simp [wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
def measure:FMeasure A.Chip:=
 ((count (Finset.univ:Finset (FinEmb k₀.K p))).density (fun _=>wt k₀.K)
  (by simp [wt])).bind fun v=>
  ((count Finset.univ).density (fun i=>(A.g.cell i).b*(A.g.cell i).mu)
   (fun i _=>mul_nonneg (A.g.cell i).pos'.le (A.g.cell i).mu_pos.le)).map (Chip.mk v)
lemma measure_eval (f):A.measure.eval f= ∑ v,wt k₀.K*
  ∑ i,((A.g.cell i).b*(A.g.cell i).mu)*f ⟨v,i⟩:=by
 rfl
lemma measure_vary (f:A.g.Tile→ℝ):
  A.measure.eval (fun c=>f c.i)= ∑ i,((A.g.cell i).b*(A.g.cell i).mu)*f i:=by
 rw [A.measure_eval];dsimp;rw [←Finset.sum_mul,wt_total,one_mul]
lemma mass_est:
  ell p≤A.measure.mass∧A.measure.mass≤(1+A.g.err)*ell p:=by
 rw [←A.measure.eval_one,A.measure_vary (fun _=>1),←A.g.shell_ell]
 simp only [mul_one,Finset.mul_sum]
 exact ⟨Finset.sum_le_sum (fun i _=>A.g.cell_upper i),
  Finset.sum_le_sum (fun i _=>A.g.cell_over i)⟩
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def dust (p:HPrime):=(zv (zu (zu (zu (zu (zu Prog.empty (fun ρ=>Nat.Primes) p) (fun ρ=>StationField) z.k) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.2 p₀ ρ.1.2 ρ.2) z.maps) (fun ρ=>ℝ) (fun ρ=>WPrism.Mesh.err (Atlas.g (ρ.2 ρ.1.1.1.1.2))) (fixed ℝ) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h5=>zx z.n _ (zs ℕ) (fun _ h7=>zx z.bar _ (zs ℝ) (fun _ h9=>zd z.maps _ (zt (zp (zp (zp zm h5) h7) h9)) (fun r10 _ h12=>zx p _ (zs Nat.Primes) (fun _ h14=>zb (zf (zp (zp (zp (zp (zp zm h14) (zi h5 r10)) (zi h7 r10)) (zi h9 r10)) h12) (zs ℝ))))))))))
def cloud (p:HPrime):HMeasure (z.chip p):=(zv (Params.eQ z p) (fun ρ=>FMeasure (Atlas.Chip (ρ.2 ρ.1.1.1.2))) (fun ρ=>Atlas.measure (ρ.2 ρ.1.1.1.2)) (HMeasure (Params.chip z p)) (Params.rQ z p (fun mQ=>zb (zf mQ (zt (zp zm (zt mQ)))))))
open NSA.ShelfModel Filter
section
variable {z} {j:Stage} {K:Sample→StationField} {N:Sample→ℕ} {P:Sample→Nat.Primes} {B:Sample→ℝ}
 {M:∀ i,(q:Nat.Primes)→Atlas (K i) q (N i) (B i)}
private lemma atlas85 (a:Rep j z.k K) (b:Rep j z.n N) (d:Rep j z.bar B):
  Rep j z.atlases (fun i=>(q:Nat.Primes)→Atlas (K i) q (N i) (B i)):=
 rep_readType _ _ _ _ (zp (Pin27.model₂ a b) d)
set_option maxHeartbeats 600000 in
private lemma dust85 (a:Rep j z.k K) (b:Rep j z.n N) (c:Rep j p P) (d:Rep j z.bar B) (e:Rep j z.maps M):
  Rep j (z.dust p) (fun i=>(M i (P i)).g.err):=by
 unfold dust zv
 have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>WPrism.Mesh.err (Atlas.g (ρ.2 ρ.1.1.1.1.2))) (zu (zu (zu (zu (zu Prog.empty (fun ρ=>Nat.Primes) p) (fun ρ=>StationField) z.k) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.2 p₀ ρ.1.2 ρ.2) z.maps) (fixed ℝ) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h5=>zx z.n _ (zs ℕ) (fun _ h7=>zx z.bar _ (zs ℝ) (fun _ h9=>zd z.maps _ (zt (zp (zp (zp zm h5) h7) h9)) (fun r10 _ h12=>zx p _ (zs Nat.Primes) (fun _ h14=>zb (zf (zp (zp (zp (zp (zp zm h14) (zi h5 r10)) (zi h7 r10)) (zi h9 r10)) h12) (zs ℝ))))))))) (fun i=>⟨⟨⟨⟨⟨(),P i⟩,K i⟩,N i⟩,B i⟩,M i⟩) (zp (zp (zp (Pin27.model₂ c a) b) d) e)
 exact q0
private lemma model85 (a:Rep j z.k K) (b:Rep j z.n N) (c:Rep j p P) (d:Rep j z.bar B) (e:Rep j z.maps M):
  Models j (eQ z p) (fun i=>⟨⟨⟨⟨⟨(),K i⟩,P i⟩,N i⟩,B i⟩,M i⟩):=
 zp (zp (zp (Pin27.model₂ a c) b) d) e
end
set_option maxHeartbeats 1000000 in
private lemma samplesFull85 (p:HPrime):
  ∃ (j:Stage) (R:Sample→Row85),Models j (eQ z p) R∧
   Rep j z.k (fun i=>(R i).1.1.1.1.2)∧ Rep j p (fun i=>(R i).1.1.1.2)∧ Rep j z.n (fun i=>(R i).1.1.2)∧
   Rep j z.bar (fun i=>(R i).1.2)∧
   Rep j (z.dust p) (fun i=>(frame85 (R i)).g.err):=by
 obtain ⟨j,K,P,a,c⟩:=pair_rep_hy z.k p
 obtain ⟨r,N,b⟩:=(rep_std j ℕ).exists_rep z.n
 obtain ⟨s,B,d⟩:=(rep_std r.stage ℝ).exists_rep z.bar
 have g:=(a.reidx r).reidx s
 have u:=b.reidx s
 obtain ⟨w,M,e⟩:=(atlas85 (z:=z) g u d).exists_rep z.maps
 have f:=((c.reidx r).reidx s).reidx w
 exact ⟨_,_,model85 (z:=z) (g.reidx w) (u.reidx w) f (d.reidx w) e,
  g.reidx w,f,u.reidx w,d.reidx w,dust85 (z:=z) (g.reidx w) (u.reidx w) f (d.reidx w) e⟩
private lemma samples85 (p:HPrime):
  ∃ (j:Stage) (R:Sample→Row85),Models j (eQ z p) R∧
   Rep j p (fun i=>(R i).1.1.1.2)∧ Rep j z.n (fun i=>(R i).1.1.2)∧
   Rep j z.bar (fun i=>(R i).1.2)∧
   Rep j (z.dust p) (fun i=>(frame85 (R i)).g.err):=by
 obtain ⟨j,R,m,_,r⟩:=z.samplesFull85 p
 exact ⟨j,R,m,r⟩
private lemma log85 {j:Stage} {P:Sample→Nat.Primes} (q:Rep j p P):Rep j p.log (fun i=>ell (P i)):=
 Lift.rep_map Real.log (NSA.phnat (α:=ℝ) (Lift.rep_map (fun a:Nat.Primes=>a.val) q))
private lemma cloud85 {j:Stage} {R:Sample→Row85} (m:Models j (eQ z p) R):
 Rep j (z.cloud p) (fun i=>(frame85 (R i)).measure):=rep_read _ _ _ _ _ _ _ m
open NSA.Pin21 in
omit [PrismAPI] in
lemma inv_large (r:(NSA.fixed ℝ)):
  0< r→(0<hexp (-r)∧hexp (-r)≤ r⁻¹):=by
 refine (Pin21.ask (Pin21.ad Pin21.start r) _).use ?_
 rintro ⟨_,r⟩ h
 exact ⟨Real.exp_pos _,by
  rw [Real.exp_neg];exact inv_anti₀ h (by linarith [Real.add_one_le_exp r])⟩
lemma dust_fine (p:HPrime):
  0<z.dust p∧z.dust p≤hexp (-z.n)∧hexp (-z.n)≤(z.n:(NSA.fixed ℝ))⁻¹:=by
 obtain ⟨j,R,m,_,n,_,d⟩:=z.samples85 p
 refine ⟨(plt (pz j) d).mpr (.of_forall fun i=>(frame85 (R i)).g.err_pos),?_,(inv_large _ z.on_n.1).2⟩
 exact (ple d (Lift.rep_map Real.exp (pn (phnat (α:=ℝ) n)))).mpr
  (.of_forall fun i=>(frame85 (R i)).fine)
omit [PrismAPI] in
private lemma nInv85:z.G.Tiny (z.n:fixed ℝ)⁻¹:=by
 have r:1≤ |(hnatCast z.T:Hy ℝ)| :=by
  simpa only [abs_one] using (Much.abs_lt z.bounds.1).le
 have h:Much z.sharp.v 1 (hnatCast z.n):=
  Grow.trans_much (Grow.of_abs_le (by
   rw [abs_one,abs_pow]
   exact one_le_pow₀ r)) z.on_n.2
 intro k
 apply h
 have u:Grow z.G.v (1*(z.n:fixed ℝ)) ((z.n:fixed ℝ)⁻¹*(z.n:fixed ℝ)):=Grow.mul k (Grow.refl _)
 rw [one_mul,inv_mul_cancel₀ z.on_n.1.ne'] at u
 exact Scale.Mod.mono u z.sharp_ge
open HMeasure
lemma mass_cloud (hp:z.Has p):
  (Eq85 z.G.v (mass (z.cloud p)) p.log):=by
 obtain ⟨j,R,m,q,_,_,d⟩:=z.samples85 p
 have a:=HMeasure.rep_mass (cell85 m) (z.cloud85 m)
 have l:=log85 q
 have h:p.log≤ mass (z.cloud p):=(ple l a).mpr (.of_forall fun i=>(frame85 (R i)).mass_est.1)
 have k:mass (z.cloud p)≤ (1+z.dust p)*p.log:=(ple a (pm (pa (rep_std _ (1:ℝ)) d) l)).mpr
  (.of_forall fun i=>(frame85 (R i)).mass_est.2)
 rw [add_mul,one_mul,add_comm] at k
 have f:=z.dust_fine p
 have e:z.G.Tiny (z.dust p):=Grow.trans_much (Grow.of_abs_le
  ((abs_of_pos f.1).le.trans ((f.2.1.trans f.2.2).trans (le_abs_self _)))) z.nInv85
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (sub_nonneg.mpr h)).le.trans
  ((sub_le_iff_le_add.mpr k).trans (le_abs_self _))))
  (e.mul_mod ((z.on_p p hp).mono (z.ur.trans z.rG).le))
lemma mod_cloud (hp:z.Has p):z.G.ModMass (z.cloud p):=by
 have m:z.G.Tiny (mass (z.cloud p)-p.log):=z.mass_cloud hp
 refine ⟨?_⟩
 simpa only [sub_add_cancel] using m.mod.add ((z.on_p p hp).mono (z.ur.trans z.rG).le)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
namespace Cell
variable {z} (c:z.Cell p)
def lo:=(zv (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>ℝ) (fun ρ=>Band.a (Atlas.Chip.cell ρ.2)) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))))
def freq:=(zv (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>ℝ) (fun ρ=>Band.b (Atlas.Chip.cell ρ.2)) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))))
def tick:=(zv (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>ℝ) (fun ρ=>PrismRaw.μ (WPrism.toPrismRaw (Atlas.Chip.P ρ.2))) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))))
def height (d:(NSA.fixed ℕ)):(NSA.fixed ℝ):=d*c.tick/c.freq/z.n
open NSA.ShelfModel Filter
section
variable {c} {j:Stage} {R:Sample→Row85} {C:∀i,(frame85 (R i)).Chip}
set_option maxHeartbeats 530000 in
private lemma lo85 (m:Models j (eQ z p) R) (a:Rep j c C):Rep j c.lo (fun i=>(C i).cell.a):=by
 unfold lo zv
 have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>Band.a (Atlas.Chip.cell ρ.2)) (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))) (fun i=>⟨R i,C i⟩) (zp m a)
 exact q0
set_option maxHeartbeats 530000 in
private lemma freq85 (m:Models j (eQ z p) R) (a:Rep j c C):Rep j c.freq (fun i=>(C i).cell.b):=by
 unfold freq zv
 have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>Band.b (Atlas.Chip.cell ρ.2)) (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))) (fun i=>⟨R i,C i⟩) (zp m a)
 exact q0
set_option maxHeartbeats 530000 in
private lemma tick85 (m:Models j (eQ z p) R) (a:Rep j c C):Rep j c.tick (fun i=>(C i).P.μ):=by
 unfold tick zv
 exact rep_read _ _ _ _ _ _ _ (zp m a)
end
lemma frequencies:
  1≤ c.lo∧c.lo≤ c.freq∧c.freq=(1+z.dust p)*c.lo:=by
 obtain ⟨j,R,m,_,_,_,d⟩:=z.samples85 p
 obtain ⟨r,C,a⟩:=(cell85 m).exists_rep c
 have l:=lo85 (m.reidx r) a
 have k:=freq85 (m.reidx r) a
 refine ⟨(ple (rep_std _ (1:ℝ)) l).mpr (.of_forall fun i=>(frame85 (R (r i))).g.cell_a _),
  (ple l k).mpr (.of_forall fun i=>(C i).cell.lt.le),?_⟩
 exact (k.eq_iff (pm (pa (rep_std _ (1:ℝ)) (d.reidx r)) l)).mpr
  (.of_forall fun i=>by simpa [Mesh.err] using (frame85 (R (r i))).g.cell_step (C i).i)
lemma tick_bounds:
  0<c.tick∧c.tick≤(z.n:(NSA.fixed ℝ))⁻¹:=by
 obtain ⟨j,R,m,_,n,_,_⟩:=z.samples85 p
 obtain ⟨r,C,a⟩:=(cell85 m).exists_rep c
 have k:=tick85 (m.reidx r) a
 refine ⟨(plt (pz _) k).mpr (.of_forall fun i=>(C i).P.μ_pos),le_trans ?_ (z.dust_fine p).2.2⟩
 exact (ple k (Lift.rep_map Real.exp (pn (phnat (α:=ℝ) (n.reidx r))))).mpr
  (.of_forall fun i=>(frame85 (R (r i))).tiny (C i).v)
private lemma flo85:1≤c.freq:=c.frequencies.1.trans c.frequencies.2.1
private lemma fp85:0<c.freq:=zero_lt_one.trans_le c.flo85
lemma height_nonneg (d):0≤ c.height d:=
 div_nonneg (div_nonneg (mul_nonneg (trop_hnatCast _) c.tick_bounds.1.le) c.fp85.le) z.on_n.1.le
lemma height_mono {d e}:c.height d≤ c.height e↔d≤e:=by
 rw [height,height,div_le_div_iff_of_pos_right z.on_n.1,
  div_le_div_iff_of_pos_right c.fp85,mul_le_mul_iff_left₀ c.tick_bounds.1]
 exact hnatCast_le
lemma height_add (d e):c.height (d+e)=c.height d+c.height e:=by
 rw [height,height,height,hnatCast_add]
 ring
end Cell
open NSA.ShelfModel Filter
abbrev Pulse (p:HPrime):=(NSA.Arr (z.chip p) ((NSA.fixed ℕ)))
def Beats (d:z.Pulse p) (h:(NSA.fixed ℝ)):Prop:=
 ∀ c:z.Cell p,(Eq85 z.G.v (c.height (d c)) h)
def pulse (p) (h:(NSA.fixed ℝ)):z.Pulse p:=
 (zv (zu (Params.eQ z p) (fun ρ=>ℝ) h) (fun ρ=>(Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))→ℕ) (fun ρ=>fun c=>WPrism.Mesh.depth (Atlas.g (ρ.1.2 ρ.1.1.1.1.2)) (Atlas.Chip.P c) (ρ.2*(↑ρ.1.1.1.2:ℝ)) (Atlas.Chip.i c)) (Params.Pulse z p) (Params.rQ z p (fun mQ=>zx h _ (zs ℝ) (fun _ h17=>zb (zf (zp mQ h17) (zt (zp (zp zm (zt mQ)) (zs ℕ))))))))
section
variable {z} {j:Stage} {R:Sample→Row85} {c:z.Cell p} {C:∀i,(frame85 (R i)).Chip}
 {h:fixed ℝ} {H:Sample→ℝ}
private lemma pulse85 (m:Models j (eQ z p) R) (a:Rep j c C) (b:Rep j h H):
  Rep j (z.pulse p h c) (fun i=>(frame85 (R i)).g.depth (C i).P (H i* ((R i).1.1.2:ℝ)) (C i).i):=by
 have v:Rep j (z.pulse p h) (fun i (x:(frame85 (R i)).Chip)=>
   (frame85 (R i)).g.depth x.P (H i* ((R i).1.1.2:ℝ)) x.i):=by
  unfold pulse zv
  exact rep_read _ _ _ _ _ _ _ (zp m b)
 exact rep_ieval (cell85 m) (rep_std _ ℕ) v a
end
lemma pulse_le {c:z.Cell p} {h d}:z.pulse p h c≤d↔h≤ c.height d:=by
 rw [Cell.height,le_div_iff₀ z.on_n.1,le_div_iff₀ c.fp85,mul_comm (h*_)]
 obtain ⟨j,R,m,_,n,_,_⟩:=z.samples85 p
 obtain ⟨r,C,a⟩:=(cell85 m).exists_rep c
 obtain ⟨s,H,b⟩:=(rep_std r.stage ℝ).exists_rep h
 obtain ⟨u,D,x⟩:=(rep_std s.stage ℕ).exists_rep d
 have v:=((m.reidx r).reidx s).reidx u
 have w:=(a.reidx s).reidx u
 have y:=b.reidx u
 have l:=pm (Cell.freq85 v w) (pm y (phnat (α:=ℝ) (((n.reidx r).reidx s).reidx u)))
 have k:=pm (phnat (α:=ℝ) x) (Cell.tick85 v w)
 refine (ple (pulse85 v w y) x).trans (Iff.trans ?_ (Iff.symm (ple l k)))
 exact eventually_congr (.of_forall fun i=>ceilDepth_le)
lemma pulse_est {h} (hh:0≤h) (c:z.Cell p):
  h≤ c.height (z.pulse p h c)∧
  c.height (z.pulse p h c)≤h+c.tick/c.freq/z.n:=by
 refine ⟨z.pulse_le.mp le_rfl,?_⟩
 rw [Cell.height,div_le_iff₀ z.on_n.1,div_le_iff₀ c.fp85,
  (add_mul),div_mul_cancel₀ _ z.on_n.1.ne',add_mul,div_mul_cancel₀ _ c.fp85.ne',mul_comm (h*_)]
 obtain ⟨j,R,m,_,n,_,_⟩:=z.samples85 p
 obtain ⟨r,C,a⟩:=(cell85 m).exists_rep c
 obtain ⟨s,H,b⟩:=(rep_std r.stage ℝ).exists_rep h
 have v:=(m.reidx r).reidx s
 have w:=a.reidx s
 have l:=pm (Cell.freq85 v w) (pm b (phnat (α:=ℝ) ((n.reidx r).reidx s)))
 have k:=Cell.tick85 v w
 apply (ple (pm (phnat (α:=ℝ) (pulse85 v w b)) k) (pa l k)).mpr
 filter_upwards [(ple (pz _) l).mp (mul_nonneg c.fp85.le (mul_nonneg hh z.on_n.1.le))] with i e
 exact ceilDepth_over e
lemma beats_pulse {h} (hh:0≤h) (p):z.Beats (z.pulse p h) h:=by
 intro c
 obtain ⟨l,u⟩:=z.pulse_est hh c
 have e:0≤c.tick/c.freq:=div_nonneg c.tick_bounds.1.le c.fp85.le
 have f:z.G.Tiny c.tick:=Grow.trans_much (Grow.of_abs_le
  ((abs_of_pos c.tick_bounds.1).le.trans (c.tick_bounds.2.trans (le_abs_self _)))) z.nInv85
 have a:z.G.Tiny (c.tick/c.freq):=Grow.trans_much (Grow.of_abs_le
  ((abs_of_nonneg e).le.trans ((div_le_self c.tick_bounds.1.le c.flo85).trans (le_abs_self _)))) f
 rw [add_comm] at u
 refine Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (sub_nonneg.mpr l)).le.trans
  ((sub_le_iff_le_add.mpr u).trans (le_abs_self _)))) ?_
 rw [div_eq_mul_inv]
 exact a.mul_mod z.nInv85.mod
def rhythm (r:(NSA.fixed ℕ)):z.Pulse p:=(zv (zu (Params.eQ z p) (fun ρ=>ℕ) r) (fun ρ=>(Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))→ℕ) (fun ρ=>fun c=>ρ.2*(Atlas.Chip.beat c)) (Params.Pulse z p) (zc (fun _=>zx r _ (zs ℕ) (fun _ h6=>zx z.k _ (zs StationField) (fun _ h8=>zx p _ (zs Nat.Primes) (fun _ h10=>zx z.n _ (zs ℕ) (fun _ h12=>zx z.bar _ (zs ℝ) (fun _ h14=>zd z.maps _ (zt (zp (zp (zp zm h8) h12) h14)) (fun r15 _ h17=>zb (zf (zp (zp (zp (zp (zp (zp zm (zi h8 r15)) (zi h10 r15)) (zi h12 r15)) (zi h14 r15)) h17) (zi h6 r15)) (zt (zp (zp zm (zt (zp (zp (zp (zp (zp zm (zi h8 r15)) (zi h10 r15)) (zi h12 r15)) (zi h14 r15)) h17))) (zs ℕ)))))))))))))
lemma beats_rhythm (r:(NSA.fixed ℕ)) (hr:z.G.Mod (r:(NSA.fixed ℝ))):
  z.Beats (p:=p) (z.rhythm r) (r*(z.bar/4)):=by
 intro c
 have v:z.rhythm r c= r*z.pulse p (z.bar/4) c:=by
  obtain ⟨j,R,m,_,_,d,_⟩:=z.samples85 p
  obtain ⟨u,C,a⟩:=(cell85 m).exists_rep c
  obtain ⟨s,A,b⟩:=(rep_std u.stage ℕ).exists_rep r
  have w:=(m.reidx u).reidx s
  have l:=a.reidx s
  have q:Rep s.stage (z.bar/4) (fun i=>(R (u (s i))).1.2/4):=
   Lift.rep_map₂ (fun x y:ℝ=>x/y) ((d.reidx u).reidx s) (rep_std _ (4:ℝ))
  have t:Rep s.stage (z.rhythm r) (fun i (x:(frame85 (R (u (s i)))).Chip)=>A i*x.beat):=
   rep_read _ _ _ _ _ _ _ (zp w b)
  exact (rep_ieval (cell85 w) (rep_std _ ℕ) t l).unique (pm b (pulse85 w l q))
 rw [v,show c.height (r*z.pulse p (z.bar/4) c)= r*c.height (z.pulse p (z.bar/4) c) by
  rw [Cell.height,Cell.height,hnatCast_mul];ring]
 have e:z.G.Tiny (c.height (z.pulse p (z.bar/4) c)-z.bar/4):=
  z.beats_pulse (div_nonneg z.gaps.2.2.1.le (by norm_num)) p c
 change z.G.Tiny (_-_)
 rw [←mul_sub,mul_comm]
 exact e.mul_mod hr
lemma beats_full (p):z.Beats (p:=p) (z.rhythm 8) (2*z.bar):=by
 convert z.beats_rhythm (p:=p) 8 (by norm_num;simpa using z.G.mod_std 8) using 1
 norm_num;ring
lemma beats_bar (p):z.Beats (p:=p) (z.rhythm 4) z.bar:=by
 convert z.beats_rhythm (p:=p) 4 (by norm_num;simpa using z.G.mod_std 4) using 1
 norm_num;ring
lemma beats_film (p):z.Beats (p:=p) (z.rhythm 2) (z.bar/2):=by
 convert z.beats_rhythm (p:=p) 2 (by norm_num;simpa using z.G.mod_std 2) using 1
 norm_num;ring
def wideMaster:=z.bar^2
def countMaster (p):=z.step p z.wideMaster
def runs (k:(NSA.fixed ℕ)):(NSA.fixed ℝ):=k/(z.n:(NSA.fixed ℝ))
omit [PrismAPI]
lemma runs_step (p) {x} (hx:0≤x):
  x/p.log≤z.runs (z.step p x)∧z.runs (z.step p x)≤x/p.log+1/z.n:=by
 have h:=z.fare_step p x
 rw [max_eq_left hx,z.fare_eq,load] at h
 simp only [hintCast_hnatCast] at h
 rw [div_le_iff₀ p.log_pos,←mul_le_mul_iff_left₀ p.log_pos
  (b:=z.runs (z.step p x)),add_mul,div_mul_cancel₀ _ p.log_pos.ne',
  one_div,←div_eq_inv_mul]
 exact h
lemma run_master (p):
  0≤z.runs (z.countMaster p)∧
  (Eq85 z.G.v (z.runs (z.countMaster p)) (z.wideMaster/p.log)):=by
 unfold countMaster
 obtain ⟨l,r⟩:=z.runs_step p (x:=z.wideMaster) (sq_nonneg _)
 refine ⟨(div_nonneg (sq_nonneg _) p.log_pos.le).trans l,?_⟩
 rw [add_comm,one_div] at r
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (sub_nonneg.mpr l)).le.trans
  ((sub_le_iff_le_add.mpr r).trans (le_abs_self _)))) z.nInv85
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}
def len {I} (X Y:A.Land I) (c:A.Chip):=c.P.len (X c) (Y c)
end Atlas
end
section
open HMeasure
variable {I:Obj} (μ:HMeasure I) {f g:I→(NSA.fixed ℝ)}
def Native (f:I→(NSA.fixed ℝ)):Prop:=
 ∃ f':(NSA.Arr (I) ((NSA.fixed ℝ))),∀ i,f i=f' i
lemma Native.unpack (hf:Native f): ∃ f':(NSA.Arr (I) ((NSA.fixed ℝ))),f=fun i=>f' i:=
 let ⟨_,e⟩:=hf;⟨_,funext e⟩
open NSA.ShelfModel Filter
private lemma bin85 (o:ℝ→ℝ→ℝ) (f g:Arr I (fixed ℝ)) (i:I):
  (arrLift o f g) i=Lift.map₂ o (f i) (g i):=by
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,F,u⟩:=(rep_arr x (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep g
 obtain ⟨l,k,e⟩:=((x.reidx r).reidx t).exists_rep i
 have p:=((x.reidx r).reidx t).reidx l
 have a:=(u.reidx t).reidx l
 have b:=v.reidx l
 exact (rep_ieval p (rep_std _ ℝ) (rep_arrLift p o a b) e).unique
  (Lift.rep_map₂ o (rep_ieval p (rep_std _ ℝ) a e) (rep_ieval p (rep_std _ ℝ) b e))
private lemma con85 (c:fixed ℝ) (i:I):(iconst I c) i=c:=by
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,F,u⟩:=(rep_std j ℝ).exists_rep c
 obtain ⟨l,k,e⟩:=(x.reidx r).exists_rep i
 have p:=(x.reidx r).reidx l
 exact (rep_ieval p (rep_std _ ℝ) (rep_iconst p (rep_std _ ℝ) (u.reidx l)) e).unique (u.reidx l)
lemma eval_monoNative (hf:Native f) (hg:Native g):
  (∀ i,f i≤g i)→heval μ f≤heval μ g:=by
 obtain ⟨f,rfl⟩:=hf.unpack
 obtain ⟨g,rfl⟩:=hg.unpack
 intro w
 rw [heval_eq_eval μ f (fun _ _=>rfl),heval_eq_eval μ g (fun _ _=>rfl)]
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,M,m⟩:=(rep_hMeasure x).exists_rep μ
 obtain ⟨s,F,u⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_arr ((x.reidx r).reidx s) (rep_std _ ℝ)).exists_rep g
 have p:=((x.reidx r).reidx s).reidx t
 have q:=(m.reidx s).reidx t
 have a:=u.reidx t
 have l:∀ᶠ i in _,∀ k,F (t i) k≤B i k:=
  (tr_all _ _ (fun i:I=>f i≤g i) (fun i=>fun k=>F (t i) k≤B i k) p
   (fun _ b _ e=>ple (rep_ieval (p.reidx b) (rep_std _ ℝ) (a.reidx b) e)
    (rep_ieval (p.reidx b) (rep_std _ ℝ) (v.reidx b) e))).mp w
 apply (ple (rep_eval p q a) (rep_eval p q v)).mpr
 filter_upwards [l] with i hi
 exact FMeasure.mono_on _ (fun k _=>hi k)
lemma eval_addNative (hf:Native f) (hg:Native g):
  heval μ (fun i=>f i+g i)=heval μ f+heval μ g:=by
 obtain ⟨f,rfl⟩:=hf.unpack
 obtain ⟨g,rfl⟩:=hg.unpack
 rw [heval_eq_eval μ (f:=fun i=>f i+g i) (arrLift (fun x y:ℝ=>x+y) f g) (fun i _=>bin85 _ f g i),
  heval_eq_eval μ f (fun _ _=>rfl),heval_eq_eval μ g (fun _ _=>rfl)]
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,M,m⟩:=(rep_hMeasure x).exists_rep μ
 obtain ⟨s,F,u⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_arr ((x.reidx r).reidx s) (rep_std _ ℝ)).exists_rep g
 have p:=((x.reidx r).reidx s).reidx t
 have q:=(m.reidx s).reidx t
 have a:=u.reidx t
 refine ((rep_eval p q (rep_arrLift p (fun x y:ℝ=>x+y) a v)).eq_iff
  (pa (rep_eval p q a) (rep_eval p q v))).mpr (Eventually.of_forall fun i=>?_)
 exact FMeasure.eval_add ..
lemma eval_subNative (hf:Native f) (hg:Native g):
  heval μ (fun i=>f i- g i)=heval μ f- heval μ g:=by
 obtain ⟨f,rfl⟩:=hf.unpack
 obtain ⟨g,rfl⟩:=hg.unpack
 rw [heval_eq_eval μ (f:=fun i=>f i-g i) (arrLift (fun x y:ℝ=>x-y) f g) (fun i _=>bin85 _ f g i),
  heval_eq_eval μ f (fun _ _=>rfl),heval_eq_eval μ g (fun _ _=>rfl)]
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,M,m⟩:=(rep_hMeasure x).exists_rep μ
 obtain ⟨s,F,u⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_arr ((x.reidx r).reidx s) (rep_std _ ℝ)).exists_rep g
 have p:=((x.reidx r).reidx s).reidx t
 have q:=(m.reidx s).reidx t
 have a:=u.reidx t
 refine ((rep_eval p q (rep_arrLift p (fun x y:ℝ=>x-y) a v)).eq_iff
  (ps (rep_eval p q a) (rep_eval p q v))).mpr (Eventually.of_forall fun i=>?_)
 exact FMeasure.eval_sub ..
lemma eval_mulNative (c) (hf:Native f):
  heval μ (fun i=>c*f i)=c*heval μ f:=by
 obtain ⟨f,rfl⟩:=hf.unpack
 rw [heval_eq_eval μ (arrLift (fun x y:ℝ=>x*y) (iconst I c) f) (fun i _=>by
  rw [bin85,con85];rfl),heval_eq_eval μ f (fun _ _=>rfl)]
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,M,m⟩:=(rep_hMeasure x).exists_rep μ
 obtain ⟨s,F,u⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_std s.stage ℝ).exists_rep c
 have p:=((x.reidx r).reidx s).reidx t
 have q:=(m.reidx s).reidx t
 have a:=u.reidx t
 refine ((rep_eval p q (rep_arrLift p (fun x y:ℝ=>x*y) (rep_iconst p (rep_std _ ℝ) v) a)).eq_iff
  (pm v (rep_eval p q a))).mpr (Eventually.of_forall fun i=>?_)
 exact FMeasure.eval_mul ..
private theorem bounds85 {A:Type*} (μ:FMeasure A) (f:A→ℝ):
   (μ.mass=0∧μ.eval f=0)∨
   (0<μ.mass∧ ∃ i∈μ.supp,∃ j∈μ.supp,μ.mass*f i≤μ.eval f∧μ.eval f≤μ.mass*f j):=by
 rcases μ.mass_nonneg.eq_or_lt with e | e
 · left
   refine ⟨e.symm,?_⟩
   have h:μ.supp= ∅ :=Finset.not_nonempty_iff_eq_empty.mp (by rw [μ.supp_nonempty_iff,←e];simp)
   simp [μ.eval_eq,h]
 · right
   have h:=μ.supp_nonempty_iff.mpr e
   obtain ⟨i,hi,hmin⟩:=Finset.exists_min_image _ f h
   obtain ⟨j,hj,hmax⟩:=Finset.exists_max_image _ f h
   refine ⟨e,i,hi,j,hj,?_,?_⟩
   · rw [←μ.eval_const]
     exact μ.mono_on hmin
   · rw [←μ.eval_const]
     exact μ.mono_on hmax
private theorem bounds_aux (f:(NSA.Arr (I) ((NSA.fixed ℝ)))):
  (mass μ=0∧heval μ (fun i=>f i)=0)∨
  (0< mass μ∧ ∃ i∈supp μ,∃ j∈supp μ,
   mass μ*f i≤heval μ (fun i=>f i)∧heval μ (fun i=>f i)≤ mass μ*f j):=by
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,M,m⟩:=(rep_hMeasure x).exists_rep μ
 obtain ⟨s,F,u⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep f
 have p:=(x.reidx r).reidx s
 have q:=m.reidx s
 have a:=rep_mass p q
 have d:=rep_eval p q u
 let D i:=M (s i)
 rw [heval_eq_eval μ f (fun _ _=>rfl)]
 let L i:=0<(D i).mass∧ ∃ k∈(D i).supp,∃ l∈(D i).supp,
  (D i).mass*F i k≤(D i).eval (F i)∧ (D i).eval (F i)≤(D i).mass*F i l
 refine (tr_or _ _ _ L (tr_and _ _ _ _ (a.eq_iff (pz _)) (d.eq_iff (pz _))) ?_).mpr
  (Eventually.of_forall fun i=>bounds85 (D i) (F i))
 refine tr_and _ _ _ _ (plt (pz _) a) ?_
 refine tr_ex _ _ _ _ p fun i l _ e=>?_
 have y:=p.reidx l
 have b:=(rep_supp p q).reidx l
 refine tr_and _ _ _ _ (HFinset.rep_mem y b e) ?_
 refine tr_ex _ _ _ _ y fun j n _ w=>?_
 have z:=y.reidx n
 refine tr_and _ _ _ _ (HFinset.rep_mem z (b.reidx n) w) ?_
 have fi:=rep_ieval z (rep_std _ ℝ) ((u.reidx l).reidx n) (e.reidx n)
 have fj:=rep_ieval z (rep_std _ ℝ) ((u.reidx l).reidx n) w
 have A:=(a.reidx l).reidx n
 have V:=(d.reidx l).reidx n
 exact tr_and _ _ _ _ (ple (pm A fi) V) (ple V (pm A fj))
lemma eval_aeqNative {s:(NSA.fixed ℝ)} (hm:(Grow85 s (mass μ) 1))
   (hf:Native f) (hg:Native g) (h: ∀ i∈supp μ,(Eq85 s (f i) (g i))):
   (Eq85 s (heval μ f) (heval μ g)):=by
 have:Native (fun i=>f i- g i):=by
   obtain ⟨f,rfl⟩:=hf.unpack
   obtain ⟨g,rfl⟩:=hg.unpack
   exact ⟨arrLift (fun x y:ℝ=>x-y) f g,fun i=>(bin85 _ f g i).symm⟩
 obtain ⟨r,e⟩:=this
 have b:=bounds_aux μ r
 rw [←funext e,eval_subNative μ hf hg] at b
 rcases b with h0 | ⟨p,i,hi,j,hj,hb⟩
 · rw [sub_eq_zero.mp h0.2]
   exact AlmostEq.refl _
 · change Much85 s (heval μ f- heval μ g) 1
   rcases le_total 0 (heval μ f- heval μ g) with w|w
   · refine Grow.trans_much (Grow.of_abs_le ?_) (Much.mul_bounded (h j hj) hm)
     rw [abs_of_nonneg w,mul_comm (f j- g j)]
     exact hb.2.trans (le_abs_self _)
   · refine Grow.trans_much (Grow.of_abs_le ?_) (Much.mul_bounded (h i hi) hm)
     rw [abs_of_nonpos w,mul_comm (f i- g i)]
     exact (neg_le_neg hb.1).trans (neg_le_abs _)
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {I:NSA.Obj.{0}}
private def rawLen85 (X Y:z.Land p I) (c:z.Cell p):(NSA.fixed ℝ):=
 (zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c) (fun ρ=>ℝ) (fun ρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (fixed ℝ) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zd X _ (zt (zp mQ h20)) (fun r21 _ h23=>zd Y _ (zt (zp (Models.reidx mQ r21) (zi h20 r21))) (fun r24 _ h26=>zd c _ (zt (Models.reidx (Models.reidx mQ r21) r24)) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r21) r24) r27) (zi (zi (zi h20 r21) r24) r27)) (zi (zi h23 r24) r27)) (zi h26 r27)) h29) (zs ℝ)))))))))
def density (X Y:z.Land p I) (c:z.Cell p):(NSA.fixed ℝ):=
 (zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c) (fun ρ=>ℝ) (fun ρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (fixed ℝ) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zd X _ (zt (zp mQ h20)) (fun r21 _ h23=>zd Y _ (zt (zp (Models.reidx mQ r21) (zi h20 r21))) (fun r24 _ h26=>zd c _ (zt (Models.reidx (Models.reidx mQ r21) r24)) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r21) r24) r27) (zi (zi (zi h20 r21) r24) r27)) (zi (zi h23 r24) r27)) (zi h26 r27)) h29) (zs ℝ)))))))))/c.freq/z.area
def vol (X Y:z.Land p I):(NSA.fixed ℝ):=
 heval (z.cloud p) (z.density X Y)
def multiple (I:NSA.Obj.{0}):(NSA.fixed ℝ):=
 hcard I/(hcard z.L:(NSA.fixed ℝ))
omit [PrismAPI] in
lemma multiple_L:z.multiple z.L=1:=by
 exact div_self (zero_lt_one.trans_le z.lge).ne'
open NSA.ShelfModel Filter
private def weights85 (X Y:z.Land p I):Arr (z.chip p) (fixed ℝ):=
 zv (zu (zu (zu (zu (eQ z p) (fun _=>Type) I) (fun t=>(frame85 t.1).Land t.2) X)
  (fun t=>(frame85 t.1.1).Land t.1.2) Y) (fun _=>ℝ) z.area)
  (fun t=>(frame85 t.1.1.1.1).Chip→ℝ)
  (fun t c=>Atlas.len t.1.1.2 t.1.2 c/c.cell.b/t.2) (Arr (z.chip p) (fixed ℝ))
  (rQ z p (fun m=>zx I _ (zs Type) (fun _ i=>zd X _ (zt (zp m i)) (fun r _ a=>
   zd Y _ (zt (zp (m.reidx r) (zi i r))) (fun s _ b=>zx z.area _ (zs ℝ)
    (fun _ d=>zb (zf (zp (zp (zp (zp ((m.reidx r).reidx s) (zi (zi i r) s))
     (zi a s)) b) d) (rep_arr (zt ((m.reidx r).reidx s)) (zs ℝ)))))))))
section
variable {z} {j:Stage} {R:Sample→Row85} {S:Sample→Type} {C:∀i,(frame85 (R i)).Chip}
 {X Y:z.Land p I} {U V:∀i,(frame85 (R i)).Land (S i)} {c:z.Cell p} {A:Sample→ℝ}
private lemma weightsRep85 (m:Models j (eQ z p) R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A):
  Rep j (z.weights85 X Y) (fun i (d:(frame85 (R i)).Chip)=>Atlas.len (U i) (V i) d/d.cell.b/A i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp m b) x) y) u)
private lemma rawRep85 (m:Models j (eQ z p) R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (d:Rep j c C):
  Rep j (z.rawLen85 X Y c) (fun i=>Atlas.len (U i) (V i) (C i)):=
 by
  have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c) (fixed ℝ) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zd X _ (zt (zp mQ h20)) (fun r21 _ h23=>zd Y _ (zt (zp (Models.reidx mQ r21) (zi h20 r21))) (fun r24 _ h26=>zd c _ (zt (Models.reidx (Models.reidx mQ r21) r24)) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r21) r24) r27) (zi (zi (zi h20 r21) r24) r27)) (zi (zi h23 r24) r27)) (zi h26 r27)) h29) (zs ℝ)))))))) (fun i=>⟨⟨⟨⟨R i,S i⟩,U i⟩,V i⟩,C i⟩) (zp (zp (zp (zp m b) x) y) d)
  exact q0
private lemma densityRep85 (m:Models j (eQ z p) R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A) (d:Rep j c C):
  Rep j (z.density X Y c) (fun i=>Atlas.len (U i) (V i) (C i)/(C i).cell.b/A i):=by
 exact pd (pd (rawRep85 m b x y d) (Cell.freq85 m d)) u
end
private lemma apply85 (X Y:z.Land p I) (c:z.Cell p):
  z.weights85 X Y c=z.density X Y c:=by
 obtain ⟨j,R,S,U,V,W,m,b,x,y,_⟩:=three85 X Y Y
 obtain ⟨r,C,d⟩:=(cell85 m).exists_rep c
 obtain ⟨s,A,a⟩:=(rep_std r.stage ℝ).exists_rep z.area
 have w:=(m.reidx r).reidx s
 have e:=(b.reidx r).reidx s
 have g:=(x.reidx r).reidx s
 have k:=(y.reidx r).reidx s
 exact (rep_ieval (cell85 w) (rep_std _ ℝ) (weightsRep85 w e g k a) (d.reidx s)).unique
  (densityRep85 w e g k a (d.reidx s))
lemma density_nonneg (X Y:z.Land p I) (c:z.Cell p):0≤z.density X Y c:=by
 refine div_nonneg (div_nonneg ?_ (Cell.fp85 c).le) (mul_nonneg (mul_nonneg
  (mul_nonneg (zero_le_one.trans z.k.dg_ge) (zero_le_one.trans z.lge)) z.on_n.1.le) z.on_n.1.le)
 obtain ⟨j,R,S,U,V,W,m,b,x,y,_⟩:=three85 X Y Y
 obtain ⟨r,C,d⟩:=(cell85 m).exists_rep c
 have l:=rawRep85 (m.reidx r) (b.reidx r) (x.reidx r) (y.reidx r) d
 exact (ple (pz _) l).mpr (Eventually.of_forall fun i=>(C i).P.len_nonneg ..)
private lemma plotEnv85 {P:Probe} {a:P→HPrime} (h:Plot a):Plot (fun i=>eQ z (a i)):=by
 exact plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (legal_auto (zu empty (fun _=>StationField) z.k) P) h) (legal_auto z.n P))
  (legal_auto z.bar P)) (legal_auto z.maps P)
private lemma legalW85:Legal (@weights85 _ z):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ x=>plot_fun fun P t _ y=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (z.plotEnv85 (((a.reindex r).reindex s).reindex t)) ((b.reindex s).reindex t))
  (x.reindex t)) y) (legal_auto z.area P))
private lemma legalC85:Legal z.chip:=by
 exact legal_fun fun _ _ h=>plot_readType _ _ (z.plotEnv85 h)
lemma legal_density:Legal (@density _ z):=by
 have e:@density _ z=fun {p I} (X Y:z.Land p I) c=>z.weights85 X Y c:=by
  funext p I X Y c
  exact (z.apply85 X Y c).symm
 rw [e]
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ x=>
  plot_fun fun P t _ y=>plot_fun fun Q u _ c=>?_
 have g:=((a.reindex r).reindex s).reindex t
 have w:=(((z.legalW85.map g).app ((b.reindex s).reindex t)).app (x.reindex t)).app y
 exact (((legal_ieval.map (z.legalC85.map (g.reindex u))).app (legal_auto (fixed ℝ) Q)).app
  (w.reindex u)).app c
lemma legal_vol:Legal (@vol _ z):=by
 have e:@vol _ z=fun {p I} (X Y:z.Land p I)=>HMeasure.eval (z.cloud p) (z.weights85 X Y):=by
  funext p I X Y
  exact heval_eq_eval _ _ (fun i _=>z.apply85 X Y i)
 rw [e]
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ x=>plot_fun fun P t _ y=>?_
 have g:=((a.reindex r).reindex s).reindex t
 have w:=(((z.legalW85.map g).app ((b.reindex s).reindex t)).app (x.reindex t)).app y
 have u:Legal z.cloud:=legal_fun fun _ _ h=>plot_read _ _ _ (z.plotEnv85 h)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (z.legalC85.map g)) (u.map g)) w)
private lemma card85 {fld:StationField} {q:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas fld q n b} (c:A.Chip) (J L:Type) [Finite J]:
  Atlas.len (A.sea J) (A.earth J) c/c.cell.b/
    ((Module.finrank ℚ fld.K:ℝ)*(Nat.card L:ℝ)*n*n)=
    ((Nat.card J:ℝ)/(Nat.card L:ℝ))*((A.k:ℝ)/n)*
    (((↑(8*c.beat):ℝ)*c.P.μ/c.cell.b)/n):=by
 rw [Atlas.len,Atlas.sea,Atlas.earth,c.P.len_lanes,c.P.length_crate]
 norm_num [Atlas.Chip.D,Atlas.k,ell]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 field_simp
section
variable {z} {j:Stage} {R:Sample→Row85}
private lemma dg85 (k:Rep j z.k (fun i=>(R i).1.1.1.1.2)):
  Rep j z.k.dg (fun i=>(Module.finrank ℚ (R i).1.1.1.1.2.K:ℝ)):=
 Lift.rep_map (fun a:StationField=>(Module.finrank ℚ a.K:ℝ)) k
private lemma threeMap85 {a:fixed ℕ} {b c:fixed ℝ} {A:Sample→ℕ} {B C:Sample→ℝ}
  (f:ℕ→ℝ→ℝ→ℕ) (u:Rep j a A) (v:Rep j b B) (w:Rep j c C):
  Rep j (Pin27.map₃ f a b c) (fun i=>f (A i) (B i) (C i)):=by
 unfold Pin27.map₃
 exact rep_read _ _ _ _ _ _ _ (zp (Pin27.model₂ u v) w)
private lemma master85 (q:Rep j p (fun i=>(R i).1.1.1.2)) (n:Rep j z.n (fun i=>(R i).1.1.2))
  (b:Rep j z.bar (fun i=>(R i).1.2)):
  Rep j (z.countMaster p) (fun i=>(frame85 (R i)).k):=by
 have wide:Rep j z.wideMaster (fun i=>(R i).1.2^2):=pnp 2 b
 exact threeMap85 (fun n l x=>⌈x*n/l⌉₊) n (log85 q) wide
private lemma rhythmRep85 (w:Models j (eQ z p) R):
  Rep j (z.rhythm 8 (p:=p)) (fun i (x:(frame85 (R i)).Chip)=>8*x.beat):=by
 have e:Rep j (8:fixed ℕ) (fun _=>8):=rep_std _ (8:ℕ)
 exact rep_read _ _ _ _ _ _ _ (zp w e)
end
variable [fin:HFinite I]
set_option maxHeartbeats 460000 in
lemma density_all (c:z.Cell p):
  z.density (I:=I) z.sea z.earth c=
   z.multiple I*z.runs (z.countMaster p)*c.height (z.rhythm 8 c):=by
 obtain ⟨j,R,m,k,q,n,b,_⟩:=z.samplesFull85 p
 have dg:=dg85 (z:=z) (R:=R) k
 have count:=master85 (z:=z) (R:=R) q n b
 obtain ⟨r,S,a⟩:=(rep_std j Type).exists_rep I
 obtain ⟨s,L,l⟩:=(rep_std r.stage Type).exists_rep z.L
 obtain ⟨u,C,d⟩:=(cell85 ((m.reidx r).reidx s)).exists_rep c
 have w:=((m.reidx r).reidx s).reidx u
 have h:=(a.reidx s).reidx u
 have f:=l.reidx u
 let B i:=frame85 (R (r (s (u i))))
 have x:Rep u.stage (z.sea:z.Land p I) (fun i=>(B i).sea (S (s (u i)))):=
  rep_read _ _ _ _ _ _ _ (zp w h)
 have y:Rep u.stage (z.earth:z.Land p I) (fun i=>(B i).earth (S (s (u i)))):=
  rep_read _ _ _ _ _ _ _ (zp w h)
 have a0:=phnat (α:=ℝ) (((n.reidx r).reidx s).reidx u)
 have m0:=phnat (α:=ℝ) (rep_hcard f)
 have l0:=pd (phnat (α:=ℝ) (rep_hcard h)) m0
 have d0:=pm (pm (pm (((dg.reidx r).reidx s).reidx u) m0) a0) a0
 have k0:=pd (phnat (α:=ℝ) (((count.reidx r).reidx s).reidx u)) a0
 have t:=rhythmRep85 w
 have v:=phnat (α:=ℝ) (rep_ieval (cell85 w) (rep_std _ ℕ) t d)
 have v0:=pd (pd (pm v (Cell.tick85 w d)) (Cell.freq85 w d)) a0
 apply ((densityRep85 w h x y d0 d).eq_iff (pm (pm l0 k0) v0)).mpr
 filter_upwards [(rep_finite h).mp fin.out] with i hi
 exact card85 (C i) (S (s (u i))) (L (u i))
omit [HFinite I] in
private lemma native85 (X Y:z.Land p I):Native (z.density X Y):=
 ⟨z.weights85 X Y,fun i=>(z.apply85 X Y i).symm⟩
private lemma constant85 {J:Obj} (a:fixed ℝ):Native (I:=J) (fun _=>a):=
 ⟨iconst J a,fun i=>(con85 a i).symm⟩
private lemma mBar85:z.G.Mod (2*z.bar):=(B35.twoMod z.G).mul (z.on_r.2.mono z.rG.le)
private lemma mWide85:z.G.Mod z.wideMaster:=by
 have b:=z.on_r.2.mono z.rG.le
 rw [wideMaster,sq]
 exact b.mul b
omit [HFinite I] in
set_option maxHeartbeats 600000 in
lemma vol_constant (hp:z.Has p) {X Y:z.Land p I} {a:(NSA.fixed ℝ)}
  (ma:z.G.Mod a) (e: ∀ c,(Eq85 z.G.v (z.density X Y c) a)):
  (Eq85 z.G.v (z.vol X Y) (p.log*a)):=by
 let:=z.mod_cloud hp
 unfold vol
 have h:(Eq85 z.G.v (heval (z.cloud p) (z.density X Y)) (heval (z.cloud p) (fun _=>a))):=
  eval_aeqNative (s:=z.G.v) (f:=z.density X Y) (g:=fun _=>a)
   (z.cloud p) (z.G.mod_mass (z.cloud p)) (z.native85 X Y) (constant85 a) (fun c _=>e c)
 rw [heval_const] at h
 exact AlmostEq.trans h (AlmostEq.mul_right (z.mass_cloud hp) ma)
lemma vol_all (hp:z.Has p) (mi:z.G.Mod (z.multiple I)):
  (Eq85 z.G.v (z.vol (I:=I) (p:=p) z.sea z.earth) ((2*z.bar)*(z.multiple I*z.wideMaster))):=by
 rw [show (2*z.bar)*(z.multiple I*z.wideMaster)=
  p.log*(z.multiple I*(z.wideMaster/p.log)*(2*z.bar)) by
   have:=p.log_pos.ne';field_simp]
 have h:p.log⁻¹≤2:=by
  rw [inv_le_comm₀ p.log_pos (by norm_num),←one_div]
  exact p.log_bounds.1
 have l:z.G.Mod (p.log⁻¹):=Grow.trans (Grow.of_abs_le
  ((abs_of_pos (inv_pos.mpr p.log_pos)).le.trans (h.trans (le_abs_self _)))) (B35.twoMod z.G)
 have d:z.G.Mod (z.multiple I*(z.wideMaster/p.log)):=by
  rw [div_eq_mul_inv]
  exact mi.mul (z.mWide85.mul l)
 refine z.vol_constant hp (d.mul z.mBar85) fun c=>?_
 rw [density_all]
 exact AlmostEq.symm (AlmostEq.mul (AlmostEq.mul_left (AlmostEq.symm (z.run_master p).2) mi) (AlmostEq.symm (z.beats_full p c)) d z.mBar85)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}
def Link {I} (X Y:A.Land I):=∀ c,Linked (X c) (Y c)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {I:NSA.Obj.{0}}
variable {X Y Z:z.Land p I}
def Link (X Y:z.Land p I):=zw (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (((ρ.1).2) (((((ρ.1).1).1).1).2)) (ρ.2)) X) (fun ρ=>Atlas.Land ((((ρ.1).1).2) ((((((ρ.1).1).1).1).1).2))
 ((ρ.1).2)) Y) (fun ρ=>Atlas.Link ((ρ.1).2) (ρ.2))
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
private lemma link85 {z:Params} {p:HPrime} {I:Obj.{0}} {X Y:z.Land p I}
  {j:Stage} {R:Sample→Row85} {S:Sample→Type} {U V:∀i,(frame85 (R i)).Land (S i)}
  (a:Models j (eQ z p) R) (b:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
  Tr j (z.Link X Y) (fun i=>Atlas.Link (U i) (V i)):=
 tr_readProp _ _ _ _ (zp (zp (zp a b) x) y)
lemma vol_nonneg (X Y:z.Land p I):0≤z.vol X Y:=by
 unfold vol
 rw [←heval_zero (z.cloud p)]
 exact eval_monoNative _ (constant85 0) (z.native85 X Y) (z.density_nonneg X Y)
lemma vol_add (link:z.Link X Z) (h:X≤Y) (k:Y≤Z):
  z.vol X Y+z.vol Y Z=z.vol X Z:=by
 unfold vol
 rw [←eval_addNative _ (z.native85 X Y) (z.native85 Y Z)]
 congr 1
 funext c
 have e:z.rawLen85 X Y c+z.rawLen85 Y Z c=z.rawLen85 X Z c:=by
  obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three85 X Y Z
  obtain ⟨r,C,d⟩:=(cell85 a).exists_rep c
  have m:=a.reidx r
  have l:=b.reidx r
  have u:=x.reidx r
  have v:=y.reidx r
  have g:=w.reidx r
  apply ((pa (rawRep85 m l u v d) (rawRep85 m l v g d)).eq_iff (rawRep85 m l u g d)).mpr
  filter_upwards [(link85 m l u g).mp link,(le85 m l u v).mp h,(le85 m l v g).mp k] with i e s t
  exact (C i).P.len_add (e (C i)).1 (s (C i)) (t (C i))
 change z.rawLen85 X Y c/Cell.freq c/z.area+z.rawLen85 Y Z c/Cell.freq c/z.area=z.rawLen85 X Z c/Cell.freq c/z.area
 rw [←add_div,←add_div,e]
lemma vol_inf (X Y:z.Land p I):z.vol (X⊓ Y) Y=z.vol X Y:=by
 unfold vol
 congr 1
 funext c
 have e:z.rawLen85 (X⊓ Y) Y c=z.rawLen85 X Y c:=by
  obtain ⟨j,R,S,U,V,W,a,b,x,y,_⟩:=three85 X Y Y
  obtain ⟨r,C,d⟩:=(cell85 a).exists_rep c
  have m:=a.reidx r
  have l:=b.reidx r
  have u:=x.reidx r
  have v:=y.reidx r
  apply ((rawRep85 m l (inf85 m l u v) v d).eq_iff (rawRep85 m l u v d)).mpr
  refine Eventually.of_forall fun i=>?_
  exact congrArg (fun n:ℕ=>Real.log n*(C i).P.factor) (rix_inf (U (r i) (C i)) (V (r i) (C i)))
 exact congrArg (fun x:fixed ℝ=>x/Cell.freq c/z.area) e
lemma vol_sup (X Y:z.Land p I):z.vol X (X⊔ Y)=z.vol X Y:=by
 unfold vol
 congr 1
 funext c
 have e:z.rawLen85 X (X⊔ Y) c=z.rawLen85 X Y c:=by
  obtain ⟨j,R,S,U,V,W,a,b,x,y,_⟩:=three85 X Y Y
  obtain ⟨r,C,d⟩:=(cell85 a).exists_rep c
  have m:=a.reidx r
  have l:=b.reidx r
  have u:=x.reidx r
  have v:=y.reidx r
  apply ((rawRep85 m l u (sup85 m l u v) d).eq_iff (rawRep85 m l u v d)).mpr
  refine Eventually.of_forall fun i=>?_
  exact congrArg (fun n:ℕ=>Real.log n*(C i).P.factor) (rix_sup (U (r i) (C i)) (V (r i) (C i)))
 exact congrArg (fun x:fixed ℝ=>x/Cell.freq c/z.area) e
lemma vol_zero (h:Y≤X):z.vol X Y=0:=by
 unfold vol
 rw [←heval_zero (z.cloud p)]
 congr 1
 funext c
 have e:z.rawLen85 X Y c=0:=by
  obtain ⟨j,R,S,U,V,W,a,b,x,y,_⟩:=three85 X Y Y
  obtain ⟨r,C,d⟩:=(cell85 a).exists_rep c
  have m:=a.reidx r
  have l:=b.reidx r
  have u:=x.reidx r
  have v:=y.reidx r
  apply ((rawRep85 m l u v d).eq_iff (pz _)).mpr
  filter_upwards [(le85 m l v u).mp h] with i k
  exact (C i).P.len_zero (k (C i))
 change z.rawLen85 X Y c/Cell.freq c/z.area=0
 rw [e,zero_div,zero_div]
variable {z}
set_option maxHeartbeats 520000 in
lemma Link.mono {W:z.Land p I} (h:z.Link W Z) (l:W≤X) (u:Y≤Z):
  z.vol X Y≤z.vol W Z:=by
 unfold vol
 refine eval_monoNative _ (z.native85 X Y) (z.native85 W Z) (fun c=>?_)
 change z.rawLen85 X Y c/Cell.freq c/z.area≤z.rawLen85 W Z c/Cell.freq c/z.area
 refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Cell.fp85 c).le)
  (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans z.k.dg_ge)
   (zero_le_one.trans z.lge)) z.on_n.1.le) z.on_n.1.le)
 obtain ⟨j,R,S,A,B,D,a,b,x,y,w⟩:=three85 X Y W
 obtain ⟨r,E,e⟩:=(land85 a b).exists_rep Z
 obtain ⟨s,C,d⟩:=(cell85 (a.reidx r)).exists_rep c
 have m:=(a.reidx r).reidx s
 have f:=(b.reidx r).reidx s
 have i:=(x.reidx r).reidx s
 have k:=(y.reidx r).reidx s
 have g:=(w.reidx r).reidx s
 have t:=e.reidx s
 apply (ple (rawRep85 m f i k d) (rawRep85 m f g t d)).mpr
 filter_upwards [(link85 m f g t).mp h,(le85 m f g i).mp l,(le85 m f k t).mp u] with n v p q
 exact (C n).P.len_le (v (C n)).1 (p (C n)) (q (C n))
variable [fin:HFinite I]
lemma link_ground (h:z.sea≤X) (l:X≤Y) (k:Y≤X⊔ z.earth):z.Link X Y:=by
 obtain ⟨j,R,S,A,B,D,a,b,x,y,_⟩:=three85 X Y Y
 have d:Rep j (z.sea:z.Land p I) (fun i=>(frame85 (R i)).sea (S i)):=
  rep_read _ _ _ _ _ _ _ (zp a b)
 have e:Rep j (z.earth:z.Land p I) (fun i=>(frame85 (R i)).earth (S i)):=
  rep_read _ _ _ _ _ _ _ (zp a b)
 apply (link85 a b x y).mpr
 filter_upwards [(rep_finite b).mp fin.out,(le85 a b d x).mp h,(le85 a b x y).mp l,
  (le85 a b y (sup85 a b x e)).mp k] with i fi g w r
 intro c
 refine linked_of_le (w c) (rix_ne_zero ?_ le_rfl (r c))
 change rix (A i c) (A i c⊔ _)≠0
 rw [rix_sup]
 exact rix_ne_zero ((c.P.crate_link ..).lanes (S i)).1 (g c) le_rfl
lemma link_rect:z.Link (p:=p) (I:=I) z.sea z.earth:=
 link_ground le_rfl Land.sea_earth le_sup_right
lemma vol_le (h:z.sea≤X) (k:Y≤X⊔ z.earth):
  z.vol X Y≤z.vol (I:=I) (p:=p) z.sea z.earth:=
 ((link_ground h le_sup_left le_rfl).mono le_rfl k).trans <|
  (z.vol_sup ..).le.trans (link_rect.mono h le_rfl)
lemma mod_vol (hp:z.Has p) (mi:z.G.Mod (z.multiple I))
  (h:z.sea≤X) (k:Y≤X⊔ z.earth):z.G.Mod (z.vol X Y):=by
 have e:z.G.Tiny (z.vol (p:=p) (I:=I) z.sea z.earth-(2*z.bar)*(z.multiple I*z.wideMaster)):=
  z.vol_all hp mi
 have b:z.G.Mod (z.vol (p:=p) (I:=I) z.sea z.earth):=by
  simpa only [sub_add_cancel] using e.mod.add (z.mBar85.mul (mi.mul z.mWide85))
 refine Grow.trans (Grow.of_abs_le ?_) b
 exact (abs_of_nonneg (z.vol_nonneg X Y)).le.trans ((vol_le h k).trans (le_abs_self _))
omit [HFinite I] in
lemma vol_trim (l:X≤Y) (k:Y≤X⊔ z.earth):
  z.vol (X⊓ z.earth) (Y⊓ z.earth)=z.vol X Y:=by
 rw [←inf_of_le_left l,inf_assoc,z.vol_inf,←z.vol_sup X,inf_of_le_left l,
  inf_comm Y _,←sup_inf_assoc_of_le _ l,inf_of_le_right k]
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor
variable {S:Scene} {K:Type} [Field K]
inductive Mode:{L:Type}→ [Field L]→
 (K →+* L)→AbsoluteValue L ℝ→Bool→ℝ→Prop where
| cold (σ:Arch K):Mode σ (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
| arch (σ:Arch K) (k:ℝ) (hk:0<k):Mode σ (NormedField.toAbsoluteValue ℂ) false k
| fin {p:Nat.Primes} (σ:FinEmb K p) (k:ℝ) (hk:0<k):
 Mode σ (NormedField.toAbsoluteValue (Cp p)) true k
structure Round (D K:Type) [Field K] where
 X:Type
 [finite:Finite X]
 lay:Layout D X
 tensor:X→K
 nonzero:tensor≠0
 integral:∀ x,IsIntegral ℤ (tensor x)
instance cabLaunchInst1240x1:(fun {t:Sort _} (_:t)=>t) (@Round.finite):= @Round.finite
variable {D:Type}
def Round.cost {L:Type} [Field L] (σ:K →+* L) {v:AbsoluteValue L ℝ}
  {na:Bool} {k:ℝ} (r:Round D K) (x:D→S.Site) (i:State S v na k):ℝ:=
 i.price.real (r.lay.map x) (σ∘ r.tensor)
structure Card (S:Scene) (K:Type) [Field K] where
 D:Type
 [finite:Finite D]
 round:ℕ→Round D K
 site:D→S.Site
 rate:ℝ
 score:ℕ→ℝ
 bill:ℝ
 pos:0< rate
 nonneg:0≤bill
 arch:∀ᶠ t in atTop,∀ (σ:Arch K) (x),
  ‖σ ((round t).tensor x)‖ ≤ Real.exp (t*(bill/rate))
 format: ∃ C,∀ᶠ t in atTop,Real.log (Nat.card (round t).X)≤C*Real.log t
 leg (d:D) (hd:site d∉range S.core):
  ∃ C,∀ᶠ t in atTop,Real.log (Nat.card ((round t).lay.Leg d))≤C
 upper {L:Type} [Field L] (σ:K →+* L) {v:AbsoluteValue L ℝ}
  {na:Bool} {k} (h:Mode σ v na k) (P:Rep S v na k):
  ∃ C,∀ᶠ i in P.f,score i.t+rate*(round i.t).cost σ site i≤C
instance cabLaunchInst1240x2:(fun {t:Sort _} (_:t)=>t) (@Card.finite):= @Card.finite
variable {L:Type} [Field L] {v:AbsoluteValue L ℝ} {na:Bool} {k:ℝ}
def Card.play (c:Card S K) (σ:K →+* L) (i:State S v na k):ℝ:=
 c.score i.t+c.rate*(c.round i.t).cost σ c.site i
structure Menu (S:Scene) (K:Type) [Field K] where
 I:Type
 [finite:Finite I]
 floor:ℝ
 card:I→Card S K
instance cabLaunchInst1240x3:(fun {t:Sort _} (_:t)=>t) (@Menu.finite):= @Menu.finite
namespace Menu
variable (m:Menu S K) (σ:K →+* L)
def action (i:State S v na k):Option m.I→ℝ:=
 fun a=>Option.elim a m.floor (fun a=>(m.card a).play σ i)
def play (i:State S v na k):ℝ:=
 ⨆ a,m.action σ i a
lemma le_play (i:State S v na k) (a):m.action σ i a≤ m.play σ i:=
 le_ciSup (finite_range _).bddAbove _
lemma floor_le (i:State S v na k):m.floor≤ m.play σ i:=
 m.le_play σ i none
lemma card_le (i:State S v na k) (a):(m.card a).play σ i≤ m.play σ i:=
 m.le_play σ i (some a)
lemma play_le (i:State S v na k) {b} (h:m.floor≤b)
  (ha:∀ a,(m.card a).play σ i≤b):
  m.play σ i≤b:=
 ciSup_le (by rintro (_|a);exact h;exact ha _)
def eval (P:Rep S v na k):ℝ:=
 limUnder P.f (m.play σ)
lemma tendsto (P:Rep S v na k) (h:Mode σ v na k):
  Tendsto (m.play σ) P.f (𝓝 (m.eval σ P)):=by
 choose C hC using fun a=>(m.card a).upper σ h P
 obtain ⟨b,hb⟩:=(finite_range C).bddAbove
 have he:∀ᶠ i in P.f,m.play σ i∈Icc m.floor (max m.floor b):=by
  filter_upwards [eventually_all.mpr hC] with i hi
  exact ⟨m.floor_le σ i,m.play_le σ i (le_max_left ..) fun a=>
   (hi a).trans ((hb (mem_range_self _)).trans (le_max_right ..))⟩
 obtain ⟨x,hx,hx'⟩:=isCompact_Icc.ultrafilter_le_nhds
  (P.u.map (m.play σ)) (le_principal_iff.mpr he)
 exact tendsto_nhds_limUnder ⟨x,hx'⟩
lemma bounded (h:Mode σ v na k):Mean.Bounded (m.eval σ:Rep S v na k→ℝ):=by
 obtain ⟨b,hb⟩:=((Rep.range_compact fun P=>m.tendsto σ P h).image continuous_abs).bddAbove
 exact ⟨b,fun P=>hb (mem_image_of_mem _ (mem_range_self P))⟩
end Menu
lemma Mode.zoom {σ:K →+* L} (h:Mode σ v na k) {r:ℝ} (hr:0< r):
  Mode σ v na (k/r):=by
 cases h with
 | cold=>rw [zero_div];exact .cold _
 | arch _ _ hk=>exact .arch _ _ (div_pos hk hr)
 | fin _ _ hk=>exact .fin _ _ (div_pos hk hr)
lemma Round.zoom_cost (x:Round D K) (σ:K →+* L)
  (sites:D→S.Site) (i:State S v na k)
  (r:ℝ) (hr:0< r) (k':ℝ) (e:k'=k/r):
  x.cost σ sites (i.zoom r hr k' e)=r⁻¹*x.cost σ (fun d=>r•sites d) i:=by
 rw [cost,State.zoom_real,cost,← Layout.map_comp];rfl
def Card.pay (r:ℝ) (c:Card S K):Card S K:=
 { c with
   score:=fun t=>c.score t+r*c.bill
   upper:=by
    intro L i σ v na k h P
    obtain ⟨b,hb⟩:=c.upper σ h P
    refine ⟨b+r*c.bill,?_⟩
    filter_upwards [hb] with j hj
    rw [add_right_comm]
    exact add_le_add_left hj _ }
def Menu.pay (r:ℝ) (m:Menu S K):Menu S K:=
 { m with card:=fun a=>(m.card a).pay r }
def Card.scale (r:ℝ) (hr:0< r) (c:Card S K):Card S K:=
 { c with
   site:=fun d=>r•c.site d
   rate:=c.rate/r
   bill:=c.bill/r
   pos:=div_pos c.pos hr
   nonneg:=div_nonneg c.nonneg hr.le
   arch:=by
    simpa only [div_div_div_cancel_right₀ hr.ne'] using c.arch
   leg:=fun d h=>c.leg d (by
    rintro ⟨x,hx⟩
    exact h ⟨_,(hx ▸ Scene.smul_core hr.le x).symm⟩)
   upper:=by
    intro L l σ v na k h P
    obtain ⟨b,hb⟩:=c.upper σ (h.zoom hr) (P.zoom r hr _ rfl)
    rw [Rep.zoom_f,eventually_map] at hb
    refine ⟨b,?_⟩
    simpa only [State.zoom_t,Round.zoom_cost,← mul_assoc,← div_eq_mul_inv]
     using hb }
def Menu.scale (r:ℝ) (hr:0< r) (m:Menu S K):Menu S K:=
 { m with card:=fun a=>(m.card a).scale r hr }
structure Means (S:Scene) (K:Type) [Field K] where
 σ₀:Arch K
 cold:Mean (Cold S)
 hot (v:FinPlace K):Mean (Hot S v.1 1)
 warm (σ:Arch K):Mean (Warm S 1)
def Means.c (M:Means S K) (m:Menu S K):=M.cold.avg (m.eval M.σ₀)
def Means.f (M:Means S K) (m:Menu S K) (v:FinPlace K):=(M.hot v).avg (m.eval v.2)
def Means.a (M:Means S K) (m:Menu S K) (σ:Arch K):=(M.warm σ).avg (m.eval σ)
structure Formula (S:Scene) (K:Type) [Field K] [NumberField K] extends Means S K where
 fin (m:Menu S K) (v:FinPlace K):toMeans.f m v≤toMeans.c m
 arch (m:Menu S K) (σ:Arch K):toMeans.a m σ≤toMeans.c (m.pay 1)
 pf (m:Menu S K) (s:Finset (FinPlace K)):
  ∑ v∈s,(toMeans.c m- toMeans.f m v)≤ ∑ σ,(toMeans.a m σ- toMeans.c m)
 scale (m:Menu S K) (r:ℝ) (hr:0< r):
  toMeans.c (m.scale r hr)=toMeans.c m
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A B C:Type} [Field K] {P:Market S K}
variable [CommSemiring A] [Algebra K A] [CommSemiring B] [Algebra K B]
variable [CommSemiring C] [Algebra K C]
section
variable (g:A→ₐ[K] B)
def on (x:Asset P A):Asset P B:=mint P (x.dev.map g)
private lemma run_on (R) (x:Asset P A):
  run R (on g x)=run (R.map fun l=>l.comp g.toLinearMap) x:=
 calc
  _=run (R.map fun l=>l.comp g.toLinearMap) (mint P x.dev):=by
   rw [on,run_mint,run_mint]
   rfl
  _=_:=by rw [mint_dev]
private lemma on_mint (D):
  on g (mint P D)=mint P (D.map g):=by
 apply asset_ext
 intro R
 rw [run_on,run_mint,run_mint]
 rfl
def issue:Asset P A →+o Asset P B where
 toFun:=on g
 monotone':=fun _ _ h=>asset_le fun R=>by
  rw [run_on,run_on]
  exact run_le_run _ h
 map_zero':=by
  rw [← mint_zero,on_mint,← mint_zero]
  exact mint_eq (.refl _) (fun _ _ _ h=>h) (fun _=>map_one g) (fun _=>rfl)
 map_add' x y:=by
  obtain ⟨D,rfl⟩:=mint_surj P x
  obtain ⟨E,rfl⟩:=mint_surj P y
  rw [← mint_prod,on_mint,on_mint,on_mint,← mint_prod]
  exact mint_eq (.refl _) (fun _ _ _ h=>h) (fun _=>map_mul g ..) (fun _=>rfl)
@[simp] lemma issue_mint (D):
  issue g (mint P D)=mint P (D.map g):=
 on_mint ..
lemma issue_issue (h:B→ₐ[K] C) (x:Asset P A):
  issue h (issue g x)=issue (h.comp g) x:=by
 obtain ⟨D,rfl⟩:=mint_surj P x
 simp only [issue_mint]
 rfl
@[simp] lemma issue_coin (c):
  issue (P:=P) g (coin c)=coin c:=by
 change issue g (mint P _)=mint P _
 rw [issue_mint]
 exact mint_eq (.refl _) (fun _ _ _ h=>h) (fun _=>map_one g) (fun _=>rfl)
lemma charge_issue (L) (x:Asset P A):
  charge L (issue g x)=charge (L.comp g.toLinearMap) x:=by
 obtain ⟨D,rfl⟩:=mint_surj P x
 rw [issue_mint,charge_mint,charge_mint]
 rfl
end
lemma run_scalar (R:Reader S K A) (D:Device S K):
   run R (mint P (D.map (algebraMap K A)))=run (P:=P) R 0+P.worth D:=by
 rw [← mint_zero,run_mint,run_mint,← P.prod]
 refine P.iso (.prodCongr (Equiv.prodPUnit _).symm (.refl _))
   (fun _ _ _ h=>⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
 · intro p
   change (R.val p.1) ((algebraMap K A) (D.val p.2))=_*D.val p.2
   rw [Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,mul_comm]
   rfl
 · simp
lemma scalar_eq (A:Type) [CommSemiring A] [Algebra K A] {D:Device S K}
  {c:ℝ} (h:P.worth D=c):
  mint P (D.map (algebraMap K A))=coin c:=
 asset_ext fun R=>by rw [run_scalar,h,← zero_add (coin c),run_coin]
lemma scalar_le (A:Type) [CommSemiring A] [Algebra K A] {D:Device S K}
  {c:ℝ} (h:P.worth D≤ c):
  mint P (D.map (algebraMap K A))≤ coin c:=
 asset_le fun R=>by
  rw [run_scalar,← zero_add (coin c),run_coin]
  gcongr
structure Stock (x:Asset P A):Prop where
 pos:0≤x
 clone:x+x≤x
variable {x y z:Asset P A}
lemma stock_zero:Stock (0:Asset P A):=⟨le_rfl,(zero_add _).le⟩
lemma Stock.add (hx:Stock x) (hy:Stock y):Stock (x+y):=
 ⟨add_nonneg hx.pos hy.pos,by rw [add_add_add_comm]; exact add_le_add hx.clone hy.clone⟩
lemma Stock.issue (hx:Stock x) (g:A→ₐ[K] B):Stock (issue g x):=
 ⟨by simpa using OrderHomClass.monotone (Aero.issue g) hx.pos,
  by simpa using OrderHomClass.monotone (Aero.issue g) hx.clone⟩
lemma Stock.combine (hx:Stock x) (hy:y≤x) (hz:z≤x):y+z≤x:=
 (add_le_add hy hz).trans hx.clone
lemma Stock.free (hx:Stock x) (hy:Stock y) (hs:y≤x):x+y=x:=
 le_antisymm (hx.combine le_rfl hs) (le_add_of_nonneg_right hy.pos)
variable {I:Type*} {s:Finset I} {f:I→Asset P A}
lemma stock_sum (h: ∀ i∈s,Stock (f i)):Stock (∑ i∈s,f i):=by
 constructor
 · exact Finset.sum_nonneg fun i hi=>(h i hi).pos
 · rw [← Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun i hi=>(h i hi).clone
lemma Stock.gather (hx:Stock x) (h: ∀ i∈s,f i≤x): ∑ i∈s,f i≤x:=by
 induction s using Finset.induction_on with
 | empty=>simpa using hx.pos
 | insert i s hi ih=>
  rw [Finset.sum_insert hi]
  simp only [Finset.forall_mem_insert] at h
  exact hx.combine h.1 (ih h.2)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Blunt
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ} (p:QPrice S v na k)
def value (D:Device S K):EReal:=
 if _:Finite D.X then embedBot (p.val D.loc D.val)+((⨅ x,D.w x):ℝ)
 else ⊥
lemma finite (D:Device S K) [Finite D.X]:
 value p D=embedBot (p.val D.loc D.val)+((⨅ x,D.w x):ℝ):=dite_eq_left (by infer_instance)
lemma infinite (D:Device S K) [Infinite D.X]:
 value p D= ⊥ :=dite_eq_right (fun h=> @not_finite D.X _ h)
lemma priced (D:Device S K) [Finite D.X] (c:ℝ)
   (h:Nonempty D.X→ ∃ x,D.w x=c∧ ∀ y,c≤D.w y):
   value p D=embedBot (p.val D.loc D.val)+c:=by
 rw [finite]
 rcases isEmpty_or_nonempty D.X with hh | hh
 · rw [show D.val=0 from Subsingleton.elim ..,p.val_zero]; simp
 obtain ⟨x,rfl,hx⟩:=h hh
 rw [show (⨅ y,D.w y)=D.w x from
   le_antisymm (ciInf_le (Set.finite_range _).bddBelow x) (le_ciInf hx)]
lemma empty (D:Device S K) [IsEmpty D.X]:value p D= ⊥ :=by
 rw [finite,show D.val=0 from Subsingleton.elim ..,p.val_zero]
 simp
lemma value_prod (D E:Device S K):value p (D.prod E)=value p D+value p E:=by
 cases isEmpty_or_nonempty D.X
 · rw [empty,empty]; simp
 cases isEmpty_or_nonempty E.X
 · rw [empty,empty _ E]; simp
 rcases finite_or_infinite D.X with _ | _
 swap; · rw [infinite,infinite]; simp
 rcases finite_or_infinite E.X with _ | _
 swap; · rw [infinite,infinite _ E]; simp
 obtain ⟨x,hx⟩:=Finite.exists_min D.w
 obtain ⟨y,hy⟩:=Finite.exists_min E.w
 rw [priced p D _ (fun _=>⟨_,rfl,hx⟩),priced p E _ (fun _=>⟨_,rfl,hy⟩),
   priced p _ (D.w x+E.w y)]
 · change embedBot (p.val _ (tmul D.val E.val))+_=_
   rw [p.val_tmul,map_add,EReal.coe_add,add_add_add_comm]
 · exact fun _=>⟨(x,y),rfl,fun _=>add_le_add (hx _) (hy _)⟩
lemma value_bonus (D:Device S K) (c):value p (D.bonus c)=value p D+c:=by
 cases isEmpty_or_nonempty D.X
 · rw [empty,empty]; simp
 rcases finite_or_infinite D.X with _ | _
 swap; · rw [infinite,infinite]; simp
 obtain ⟨x,hx⟩:=Finite.exists_min D.w
 rw [priced p D _ (fun _=>⟨_,rfl,hx⟩),priced p _ (D.w x+c),EReal.coe_add,← add_assoc]
 · exact fun _=>⟨x,rfl,fun _=>add_le_add (hx _) le_rfl⟩
lemma value_read {A:Type} [AddCommMonoid A] [Module K A]
  (R:Reader S K A) [Finite R.X] {X} [Finite X] (L:Layout S X) (f:X→A):
  value p (read R (baseDev L f))=
   embedBot (p.val (R.loc.prod L) (fun y=>R.val y.1 (f y.2)))+
   ((⨅ x,R.w x):ℝ):=by
 apply priced
 rintro ⟨r,x⟩
 have:Nonempty R.X:=⟨r⟩
 obtain ⟨i,hi⟩:=Finite.exists_min R.w
 have b:=(Set.finite_range R.w).bddBelow
 exact ⟨(i,x),by simp; exact le_antisymm (le_ciInf hi) (ciInf_le b _),by simp; exact fun _ _=>ciInf_le b _⟩
end Blunt
open Blunt
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
def plain (p:QPrice S v na k):Market S K where
 v:=v
 na:=na
 k:=k
 q:=p
 worth:=value p
 prod:=value_prod p
 bonus:=value_bonus p
 iso {D E} e h hv hw:=by
  rcases finite_or_infinite D.X with _ | _
  · have:=Finite.of_equiv _ e
    rw [Blunt.finite,Blunt.finite,p.val_equiv e h hv]
    simp_rw [hw,e.iInf_comp]
  · have:=Infinite.of_injective e e.injective
    rw [infinite,infinite]
 base L f:=by
  rw [priced p _ 0 (fun ⟨x⟩=>⟨x,rfl,fun _=>le_rfl⟩),EReal.coe_zero,add_zero]
 kernel:=by
  intro A X Y _ _ _ _ L M f g G hp hc hg R
  cases isEmpty_or_nonempty Y
  · rw [empty]; exact bot_le
  rcases finite_or_infinite R.X with _ | _
  swap; · rw [infinite]; exact bot_le
  let:=Fintype.ofFinite R.X
  rw [value_read,value_read]
  refine add_le_add (embedBot_le.mpr (p.mono_kernel (Layout.Pure.mul
    (Layout.pure_eq (M:=R.loc) (f:=fun a=>a.1.1) (g:=fun a=>a.2.1)
     (by exact fun _ _ _ h=>h.1.1) (by exact fun _ _ _ h=>h.2.1))
    (hp.pull (f:=fun a=>(a.1.2,a.2.2)) (by exact fun _ _ _ h=>⟨h.1.2,h.2.2⟩))) ?_ ?_)) le_rfl
  · intro x
    specialize hc x.2
    simp only [ColumnBound,Fintype.sum_prod_type_right] at*
    split at* <;> simp [*,apply_ite v]
    intro a b; split; exact hc _; exact zero_le_one
  · simp [Fintype.sum_prod_type_right,hg,mul_comm]
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology PF
variable {S:Scene} {L:Type} [Field L] {v:AbsoluteValue L ℝ} {na:Bool} {k:ℝ}
 (m:Mean (Rep S v na k))
def resolve (f:State S v na k→ℝ) (p:Rep S v na k):ℝ:=
 limUnder p.f f
def rate (f:State S v na k→ℝ):ℝ:=m.avg (resolve f)
def Stable (f:State S v na k→ℝ):Prop:=
 ∀ p:Rep S v na k,Tendsto f p.f (𝓝 (resolve f p))
structure Quote (f:State S v na k→ℝ) (a:ℝ):Prop where
 stable:Stable f
 rate:rate m f=a
variable {f g:State S v na k→ℝ} {a b:ℝ}
lemma Stable.bounded (h:Stable f):Mean.Bounded (resolve f):=by
 obtain ⟨c,hc⟩:=((Rep.range_compact h).image continuous_abs).bddAbove
 exact ⟨c,fun p=>hc ⟨_,Set.mem_range_self p,rfl⟩⟩
lemma stable_of_bounded (h:∀ p:Rep S v na k,∃ a b,∀ᶠ i in p.f,f i∈Set.Icc a b):
  Stable f:=by
 intro p
 obtain ⟨a,b,h⟩:=h p
 obtain ⟨c,-,hc⟩:=isCompact_Icc.ultrafilter_le_nhds (p.u.map f) (le_principal_iff.mpr h)
 exact tendsto_nhds_limUnder ⟨c,hc⟩
lemma Stable.quote (h:Stable f):Quote m f (rate m f):=⟨h,rfl⟩
lemma give {r:Rep S v na k→ℝ}
  (h:∀ p,Tendsto f p.f (𝓝 (r p))) (e:m.avg r=a):Quote m f a:=by
 have:resolve f=r:=funext fun p=>(h p).limUnder_eq
 subst r
 exact ⟨h,e⟩
lemma quote (h:∀ p:Rep S v na k,Tendsto f p.f (𝓝 a)):Quote m f a:=
 give m h (m.const _)
lemma quote_const (a:ℝ):Quote m (fun _=>a) a:=quote m fun _=>tendsto_const_nhds
lemma menu_quote {K:Type} [Field K] {σ:K →+* L} (h:Mode σ v na k) (M:Menu S K):
 Quote m (M.play σ) (m.avg (M.eval σ)):=give m (fun p=>M.tendsto σ p h) rfl
lemma step_quote {x y:S.Site} {d:ℝ} (h:Scene.Step x y d):
 Quote m (fun i=>i.price.dist x y) d:=quote m fun p=>p.good.step h
variable {m}
lemma Quote.congr' (hf:Quote m f a) (h:∀ p:Rep S v na k,f=ᶠ[p.f] g):Quote m g a:=
 give m (fun p=>(hf.stable p).congr' (h p)) hf.rate
lemma Quote.congr (hf:Quote m f a) (h:∀ i,f i=g i):Quote m g a:=
 funext h ▸ hf
lemma Quote.add (hf:Quote m f a) (hg:Quote m g b):
  Quote m (fun i=>f i+g i) (a+b):=
 give m (fun p=>(hf.stable p).add (hg.stable p)) (by rw [m.add,←hf.rate,←hg.rate];rfl)
lemma Quote.const_mul (hf:Quote m f a) (b:ℝ):
  Quote m (fun i=>b*f i) (b*a):=
 give m (fun p=>(hf.stable p).const_mul b)
  ((m.const_mul ..).trans (congrArg _ hf.rate))
lemma Quote.mul_const (hf:Quote m f a) (b:ℝ):
 Quote m (fun i=>f i*b) (a*b):=by simpa only [mul_comm _ b] using hf.const_mul b
lemma Quote.neg (hf:Quote m f a):
 Quote m (fun i=> -f i) (-a):=by simpa using hf.const_mul (-1)
lemma Quote.sub (hf:Quote m f a) (hg:Quote m g b):
 Quote m (fun i=>f i- g i) (a- b):=by simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma Quote.div_const (hf:Quote m f a) (b:ℝ):
  Quote m (fun i=>f i/b) (a/b):=by
 simpa only [div_eq_mul_inv] using hf.mul_const b⁻¹
lemma Quote.le' (hf:Quote m f a) (hg:Quote m g b)
  (h:∀ p:Rep S v na k,f≤ᶠ[p.f] g):a≤b:=by
 rw [← hf.rate,← hg.rate]
 exact m.mono hf.stable.bounded hg.stable.bounded fun p=>
  le_of_tendsto_of_tendsto (hf.stable p) (hg.stable p) (h p)
lemma Quote.le (hf:Quote m f a) (hg:Quote m g b) (h:∀ i,f i≤g i):a≤b:=
 hf.le' hg (fun _=> .of_forall h)
lemma Quote.eq (hf:Quote m f a) (hg:Quote m g b) (h:∀ i,f i=g i):a=b:=
 (hf.congr h).rate.symm.trans hg.rate
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {M:Type*} [AddCommMonoid M] {x y z:M}
def Hand (x y:M):Prop:=x+y=x
lemma Hand.eq (h:Hand x y):x+y=x:=h
lemma hand_zero:Hand x 0:=add_zero _
lemma Hand.add (h:Hand x y) (g:Hand x z):Hand x (y+z):=by rw [Hand,← add_assoc,h.eq,g.eq]
lemma Hand.more (h:Hand x y):Hand (x+z) y:=by rw [Hand,add_right_comm,h.eq]
lemma Hand.before (h:Hand x y):Hand (z+x) y:=by rw [add_comm]; exact h.more
lemma Hand.trans (h:Hand x y) (g:Hand y z):Hand x z:=by
 rw [Hand,← h.eq,add_assoc,g.eq]
lemma Hand.map (h:Hand x y) {N F:Type*} [AddCommMonoid N]
  [FunLike F M N] [AddMonoidHomClass F M N] (f:F):Hand (f x) (f y):=by
 rw [Hand,← map_add,h.eq]
lemma hand_sum {I:Type*} {s:Finset I} {f:I→M}
  (h: ∀ i∈s,Hand x (f i)):Hand x (∑ i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>rw [Finset.sum_empty]; exact hand_zero
 | insert i s hi ih=>
  rw [Finset.sum_insert hi]
  rw [Finset.forall_mem_insert] at h
  exact h.1.add (ih h.2)
variable [PartialOrder M] [IsOrderedAddMonoid M]
lemma Hand.take (h:Hand x y) (g:z≤y):x+z≤x:=
 (add_le_add le_rfl g).trans h.eq.le
lemma Hand.pay (h:Hand x y) {c} (g:z≤y+c):x+z≤x+c:=
 (add_le_add le_rfl g).trans (by rw [← add_assoc,h.eq])
lemma Hand.free (h:Hand x y) (hz:0≤z) (g:z≤y):Hand x z:=
 le_antisymm (h.take g) (le_add_of_nonneg_right hz)
lemma Hand.use (h:Hand x y) (hz:0≤x):y≤x:=by
 nth_rw 1 [← h.eq]
 exact le_add_of_nonneg_left hz
variable {S K A:Type} [Field K] {P:Market S K} [CommSemiring A] [Algebra K A]
lemma Stock.hand {x:Asset P A} (hx:Stock x):Hand x x:=
 hx.free hx le_rfl
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A B C:Type} [Field K] {P:Market S K}
variable [CommSemiring A] [Algebra K A] [CommSemiring B] [Algebra K B]
variable [CommSemiring C] [Algebra K C]
variable {X Y:Type} {L:Layout S X} {M:Layout S Y} {f:X→A} {g:Y→A}
def post (P:Market S K) (L:Layout S X) (f:X→A):Asset P A:=
 mint P (baseDev L f)
lemma charge_post [Finite X] (T:A→ₗ[K] K) (L:Layout S X) (f):
  charge T (post P L f)=embedBot (P.q.val L (fun x=>T (f x))):=by
 rw [post,charge_mint]
 exact P.base ..
lemma post_eq (e:X≃ Y) (he:L.Local M e) (hf: ∀ x,f x=g (e x)):
  post P L f=post P M g:=
 mint_eq e he hf fun _=>rfl
@[simp] lemma issue_post (h:A→ₐ[K] B) (L:Layout S X) (f):
  issue h (post P L f)=post P L (fun x=>h (f x)):=
 issue_mint ..
lemma post_zero:post P (Layout.subsingle S Unit) (fun _=>(1:A))=0:=rfl
lemma post_add (L:Layout S X) (M:Layout S Y) (f:X→A) (g):
  post P L f+post P M g=post P (L.prod M) (fun p=>f p.1*g p.2):=by
 unfold post
 rw [← mint_prod]
 exact mint_eq (.refl _) (fun _ _ _ h=>h) (fun _=>rfl) (fun _=>zero_add _)
lemma post_sum {I:Type} [Fintype I] {X:I→Type}
  (L: ∀ i,Layout S (X i)) (f: ∀ i,X i→A):
  ∑ i,post P (L i) (f i)=post P (Layout.pi L) (fun x=> ∏ i,f i (x i)):=by
 unfold post
 rw [← mint_pi]
 exact mint_eq (.refl _) (fun _ _ _ h=>h) (fun _=>rfl) (by simp)
lemma post_eq_coin [Finite X] (f:X→K) {c:ℝ} (hc:P.q.val L f=c):
  post P L (fun x=>algebraMap K A (f x))=coin c:=
 scalar_eq A (D:=baseDev L f) (by rw [P.base,hc]; rfl)
lemma post_le_coin [Finite X] (f:X→K) {c:ℝ} (hc:P.q.val L f≤ c):
  post P L (fun x=>algebraMap K A (f x))≤ coin c:=
 scalar_le A (D:=baseDev L f) (by
  rw [P.base]
  exact embedBot_le.mpr hc)
lemma post_kernel [Fintype X] [Fintype Y] (G:X×Y→K)
  (hp:(L.prod M).Pure G) (hc: ∀ x,ColumnBound P.v P.na 1 (fun y=>G (x,y)))
  (hg: ∀ y,g y= ∑ x,G (x,y)•f x):
  post P M g≤post P L f:=
 asset_le fun R=>by
  rw [post,post,run_mint,run_mint]
  exact P.kernel G hp hc hg R
lemma post_forward [Fintype X] [Finite Y] (G:X×Y→K)
  (hp:(L.prod M).Pure G) (hc: ∀ p,P.v (G p)≤1)
  (hu: ∀ x y z,G (x,y)≠0→G (x,z)≠0→y=z)
  (hg: ∀ y,g y= ∑ x,G (x,y)•f x):
  post P M g≤post P L f:=by
 let:=Fintype.ofFinite Y
 exact post_kernel G hp
  (fun x=>ColumnBound.of_single zero_le_one (fun _=>hc _) (hu x)) hg
lemma post_pull [Finite X] [Finite Y] (h:Y→X)
   (hl:M.Local L h) (hi:Function.Injective h) (hg: ∀ y,g y=f (h y)):
   post P M g≤post P L f:=by
 let:=Fintype.ofFinite X
 refine post_forward _ (Layout.pure_eq (L.local_fst M) (hl.comp (L.local_snd M))) ?_ ?_ ?_
 · intro p; split<;> simp
 · simp only [ne_eq,ite_eq_right_iff,one_ne_zero]
   intro x y z hy hz
   exact hi (by grind)
 · simpa [ite_smul]
lemma post_push [Fintype X] [Finite Y] [DecidableEq Y] (h:X→Y)
   (hl:L.Local M h) (hg: ∀ y,g y= ∑ x,if h x=y then f x else 0):
   post P M g≤post P L f:=by
 refine post_forward _ (Layout.pure_eq (hl.comp (L.local_fst M)) (L.local_snd M)) ?_ ?_ ?_
 · intro p; split<;> simp
 · simp
 · simpa [ite_smul]
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K α β γ:Type} [Field K] {P:Market S K}
abbrev Ledger (P:Market S K) (α:Type):=Asset P (α→K)
def along (f:β→α):(α→K)→ₐ[K] (β→K):=
 AlgHom.pi fun b=>Pi.evalAlgHom _ _ (f b)
def pre (f:β→α):Ledger P α →+o Ledger P β:=
 issue (along f)
@[simp] lemma pre_mint (f:β→α) (D):
  pre f (mint P D)=mint P (D.map (fun g=>g∘ f)):=
 issue_mint ..
@[simp] lemma pre_post (f:β→α) {X} (L:Layout S X) (g):
  pre f (post P L g)=post P L (fun x b=>g x (f b)):=
 issue_post ..
@[simp] lemma pre_coin (f:β→α) (c):
 pre (P:=P) f (coin c)=coin c:=issue_coin ..
@[simp] lemma pre_id (x:Ledger P α):pre id x=x:=by
 obtain ⟨D,rfl⟩:=mint_surj P x
 rw [pre_mint]
 rfl
lemma pre_le_pre (f:β→α) {x y:Ledger P α} (h:x≤y):
 pre f x≤pre f y:=(pre f).monotone' h
lemma pre_pre (f:β→α) (g:γ→β) (x:Ledger P α):
  pre g (pre f x)=pre (f∘ g) x:=by
 obtain ⟨D,rfl⟩:=mint_surj P x
 simp only [pre_mint]; rfl
def combine {X Y I:Type*} [Fintype I] [AddZeroClass X] [Preorder X]
  [AddCommMonoid Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  (f:I→X →+o Y):X →+o Y where
 toFun x:= ∑ i,f i x
 map_zero':=by simp
 map_add':=by intros; simp [Finset.sum_add_distrib]
 monotone':=fun _ _ h=>Finset.sum_le_sum fun i _=>(f i).monotone' h
def repeatBy (I:Type) [Fintype I]:Ledger P α →+o Ledger P (I→α):=
 combine fun i=>pre (· i)
lemma repeatBy_apply (I:Type) [Fintype I] (x:Ledger P α):
 repeatBy I x= ∑ i,pre (· i) x:=rfl
lemma repeatBy_mint (I:Type) [Fintype I] (D:Device S (α→K)):
  repeatBy I (mint P D)=
   mint P (Device.pi (fun i=>D.map fun f x=>f (x i))):=by
 simp [repeatBy_apply,Function.comp_def]
def readAll (α:Type) [Finite α]:(α→K)→ₗ[K] K where
 toFun f:= ∑ᶠ a,f a
 map_add' f g:=by let:=Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
 map_smul' c f:=by let:=Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.mul_sum]
lemma readAll_sum [Fintype α] (f:α→K):readAll α f= ∑ a,f a:=
 finsum_eq_sum_of_fintype _
def cost [Finite α]:Ledger P α→o EReal:=
 charge (readAll α)
lemma cost_mint [Finite α] (D:Device S (α→K)):
  cost (mint P D)=P.worth (D.map (readAll α)):=
 charge_mint ..
lemma cost_mint' [Fintype α] (D:Device S (α→K)):
  cost (mint P D)=P.worth (D.map fun f=> ∑ a,f a):=by
 rw [cost_mint,show ⇑(readAll (K:=K) α)=_ from funext readAll_sum]
lemma cost_post [Fintype α] {X} [Finite X] (L:Layout S X) (f:X→α→K):
  cost (post P L f)=embedBot (P.q.val L (fun x=> ∑ a,f x a)):=by
 rw [post,cost_mint']
 exact P.base ..
lemma cost_ext [Finite α] {x y:Ledger P α}
  (h: ∀ r,cost (r+x)≤ cost (r+y)):x≤y:=by
 let:=Fintype.ofFinite α
 refine asset_le fun R=> ?_
 let D:Device S (α→K):=R.map fun l a=>l (Pi.single a 1)
 have e (z:Ledger P α):cost (mint P D+z)=run R z:=by
  obtain ⟨E,rfl⟩:=mint_surj P z
  rw [← mint_prod,cost_mint',run_mint]
  refine P.iso (.refl _) (fun _ _ _ h=>h) ?_ (fun _=>rfl)
  intro p
  change ∑ a,R.val _ (Pi.single a 1)*E.val _ a=R.val p.1 (E.val p.2)
  have hx: ∑ a,E.val p.2 a•(Pi.single a 1:α→K)=E.val p.2:=by
   ext
   simp [Finset.sum_apply,Pi.single_apply]
  symm
  nth_rw 1 [← hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _=>by rw [map_smul,smul_eq_mul,mul_comm]
 rw [← e,← e]
 exact h _
variable [Finite α] [Finite β]
lemma cost_mono {x y:Ledger P α} (h:x≤y):cost x≤ cost y:=cost.monotone h
@[simp] lemma cost_coin (x:Ledger P α) (c):cost (x+coin c)=cost x+c:=charge_coin ..
@[simp] lemma cost_equiv (x:Ledger P α) (e:β≃ α):
  cost (pre e x)=cost x:=by
 let:=Fintype.ofFinite α
 let:=Fintype.ofFinite β
 obtain ⟨D,rfl⟩:=mint_surj P x
 rw [pre_mint,cost_mint',cost_mint']
 exact P.iso (.refl _) (fun _ _ _ h=>h) (fun i=>e.sum_comp (D.val i)) (fun _=>rfl)
lemma cost_prod (x:Ledger P α) (y:Ledger P β):
  cost (pre Prod.fst x+pre Prod.snd y)=cost x+cost y:=by
 let:=Fintype.ofFinite α
 let:=Fintype.ofFinite β
 obtain ⟨D,rfl⟩:=mint_surj P x
 obtain ⟨E,rfl⟩:=mint_surj P y
 rw [pre_mint,pre_mint,← mint_prod,cost_mint',cost_mint',cost_mint',← P.prod]
 exact P.iso (.refl _) (fun _ _ _ h=>h)
  (by simp [Fintype.sum_prod_type,Finset.sum_mul_sum]) (fun _=>rfl)
lemma Market.worth_pure (P:Market S K):P.worth (Device.pure 1)=0:=by
 change P.worth (baseDev _ _)=_
 rw [P.base,P.q.val_one,map_zero]
private def sell (P:Market S K):Asset P K →+ EReal where
 toFun:=charge LinearMap.id
 map_zero':=by rw [← mint_zero,charge_mint]; exact P.worth_pure
 map_add' x y:=by
  obtain ⟨D,rfl⟩:=mint_surj P x
  obtain ⟨E,rfl⟩:=mint_surj P y
  rw [← mint_prod,charge_mint,charge_mint,charge_mint]
  exact P.prod D E
lemma Market.worth_pi (P:Market S K) {I:Type} [Fintype I] (D:I→Device S K):
  P.worth (Device.pi D)= ∑ i,P.worth (D i):=by
 have e X:P.worth X=sell P (mint P X):=(charge_mint (P:=P) LinearMap.id X).symm
 simp [e]
lemma cost_repeatBy (I:Type) [Fintype I] (x:Ledger P α):
  cost (repeatBy I x)=Fintype.card I•cost x:=by
 let:=Fintype.ofFinite α
 obtain ⟨D,rfl⟩:=mint_surj P x
 rw [repeatBy_mint,cost_mint',cost_mint',← Finset.card_univ,← Finset.sum_const,← P.worth_pi]
 exact P.iso (.refl _) (fun _ _ _ h=>h)
  (by simp [Finset.prod_apply,Fintype.prod_sum]) (fun _=>rfl)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque.Signal
open NSA Growth HX HX.Obj
variable {I:NSA.Obj.{0}} [Testable I] {G:Scale} {κC:HX.Sig G} {C:HX G κC}
variable {V:C.Obj} {x y:I→ V.Flag}
private lemma ds75 (lx:Legal x) (ly:Legal y):
  Legal (fun i=> (x i).d (y i)^ 2):=
 legal_fun fun _ _ h=> (Scale.legal_pow 2).map
  (((Flag.legal_d.app (legal_auto V)).map (lx.map h)).app (ly.map h))
private lemma ts75 (lx:Legal x) (ly:Legal y) (a:G.R):
  Legal (fun i=> (x i).tail (y i) a^ 2):=
 legal_fun fun W _ h=> (Scale.legal_pow 2).map
  ((((Flag.legal_tail.app (legal_auto V)).map (lx.map h)).app (ly.map h)).app (legal_auto a W))
private lemma fl75 (V:C.Obj):Legal (fun _:I=> (0:V.Flag)):=
 B35.uniform (Flag.legal_zero.app (legal_auto V))
variable {f g:I→ G.R}
private lemma plus75 (u:Legal f) (v:Legal g):Legal (fun i=> f i+ g i):=
 legal_fun fun _ _ h=> (Scale.legal_add.map (u.map h)).app (v.map h)
private lemma minus75 (u:Legal f) (v:Legal g):Legal (fun i=> f i- g i):=
 legal_fun fun _ _ h=> (Scale.legal_sub.map (u.map h)).app (v.map h)
private lemma times75 (a:G.R) (u:Legal f):Legal (fun i=> a* f i):=
 legal_fun fun W _ h=> (Scale.legal_mul.map (legal_auto a W)).app (u.map h)
private lemma ct75 (a:G.R):Legal (fun _:I=> a):=B35.uniform (legal_auto a)
private theorem young75 {x y a b:G.R} (p) (h: |x- y| ≤ a+b):
  0≤(x^2+y^2)*(p*p)+(x^2-y^2)*p+(a^2+b^2):=by
 have hh:=pow_le_pow_left₀ (abs_nonneg _) h 2
 rw [sq_abs] at hh
 linarith only [hh,sq_nonneg (p*(x+y)+(x-y)),sq_nonneg (p*(x-y)),sq_nonneg (a-b)]
variable [HFinite I] [Nonempty I] {u v:I→ V.Flag}
set_option maxHeartbeats 800000 in
private lemma variation75 (a d:G.R) (hd:0< d)
  (lx:Legal x) (ly:Legal y) (lu:Legal u) (lv:Legal v):
  ((ravg fun i=> (x i).tail (y i) a^ 2)/ d-
   (ravg fun i=> (u i).tail (v i) a^ 2)/ d)^2≤
  4* ((ravg fun i=> (x i).tail (y i) a^ 2)/ d+
   (ravg fun i=> (u i).tail (v i) a^ 2)/ d)*
  ((ravg fun i=> (x i).d (u i)^ 2)/ d+ (ravg fun i=> (y i).d (v i)^ 2)/ d):=by
 apply sub_nonpos.mp
 apply discrim_le_zero
 intro p
 simp only [← add_div,← sub_div,div_mul_eq_mul_div]
 apply div_nonneg _ hd.le
 have ax:=ts75 lx ly a
 have ay:=ts75 lu lv a
 have bx:=ds75 lx lu
 have by' :=ds75 ly lv
 rw [← ravg_add ax ay, ← ravg_sub ax ay, ← ravg_add bx by',
  mul_comm (ravg _) (p*p),mul_comm (ravg _) p,
  ← ravg_mul (p*p) (plus75 ax ay), ← ravg_mul p (minus75 ax ay),
  ← ravg_add (times75 (p*p) (plus75 ax ay)) (times75 p (minus75 ax ay)),
  ← ravg_add (plus75 (times75 (p*p) (plus75 ax ay)) (times75 p (minus75 ax ay)))
   (plus75 bx by')]
 apply (ravg_const (I:=I) 0).symm.trans_le
 refine ravg_mono (ct75 0) (plus75
  (plus75 (times75 (p*p) (plus75 ax ay)) (times75 p (minus75 ax ay))) (plus75 bx by')) ?_
 intro i
 rw [mul_comm (p*p) (_+_),mul_comm p (_-_)]
 exact young75 p (Arena.Pt.abs_tail_sub (x i).finePt (y i).finePt (u i).finePt (v i).finePt a)
end OAI.NumberTheory.RankCircuits.Bisque.Signal
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
theorem size (z:Archive):z.Z.unit=z.rawDeck.dim:=
 z.main.volumeUnit_X_eq_dim z.main_slots
theorem live (z:Archive):0< z.rawDeck.dim:=by
 rw [← size]
 exact z.Z.pos
abbrev Signal (z:Archive):=Ear z.E→z.rawDeck.Flag
namespace Signal
variable (x y u v:Signal z)
set_option synthInstance.maxSize 2048 in
def rate:=(ravg fun i=>(x i).d (y i)^2)/ z.rawDeck.dim
set_option synthInstance.maxSize 2048 in
def profile (a):=(ravg fun i=>(x i).tail (y i) a^2)/ z.rawDeck.dim
set_option synthInstance.maxSize 2048 in
def silent (z:Archive):Signal z:=fun _=>0
set_option synthInstance.maxSize 2048 in
theorem legal_silent:Legal (silent z):=fl75 z.rawDeck
set_option synthInstance.maxSize 2048 in
theorem rr (lx:Legal x:=by first | assumption | apply legal_auto) (ly:Legal y:=by first | assumption | apply legal_auto):
  0≤rate x y:=by
 apply div_nonneg _ (live _).le
 exact (ravg_const (I:=Ear z.E) 0).symm.trans_le
  (ravg_mono (ct75 0) (ds75 lx ly) fun _=> sq_nonneg _)
set_option synthInstance.maxSize 2048 in
theorem change (a) (lx:Legal x:=by first | assumption | apply legal_auto) (ly:Legal y:=by first | assumption | apply legal_auto)
  (lu:Legal u:=by first | assumption | apply legal_auto) (lv:Legal v:=by first | assumption | apply legal_auto):
  (profile x y a- profile u v a)^2≤
   4*(profile x y a+profile u v a)*(rate x u+rate y v):=by
 exact variation75 a z.rawDeck.dim (live z) lx ly lu lv
private theorem deltaMod (g:Scale) (i:ℕ):g.Mod (Q i)⁻¹:=by
 have h:1<Q i:=by simpa only [abs_one,abs_of_pos (Q_pos i)] using (Q_large i).2.abs_lt
 exact Grow.of_abs_le (by rw [abs_one,abs_of_pos (inv_pos.mpr (Q_pos i))];exact inv_le_one_of_one_le₀ h.le)
private theorem ampMod (i:ℕ) (n:Hy ℕ):(QS i).Mod (Q 0^512/hsqrt (n:Hy ℝ)):=by
 have x:(QS i).Mod (Q 0):=Grow.trans (Grow.of_abs_le (by
   rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
   exact Q_strictMono.monotone (Nat.zero_le _))) (QS_cmp i).2
 rw [div_eq_mul_inv]
 apply (x.pow 512).mul
 have e:=trop_hsqrt (n:Hy ℝ)
 rw [max_eq_left (trop_hnatCast n)] at e
 by_cases b:0<n
 · have p:1≤(n:Hy ℝ):=by simpa only [hnatCast_one,zero_add] using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp b)
   have q:1≤hsqrt (n:Hy ℝ):=by nlinarith [e.1,e.2]
   exact Grow.of_abs_le (by rw [abs_one,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans q))];exact inv_le_one_of_one_le₀ q)
 · have m:=le_antisymm (le_of_not_gt b) ((hnatCast_le (α:=ℝ)).mp (by rw [hnatCast_zero];exact trop_hnatCast n))
   subst n
   have h:hsqrt ((0:Hy ℕ):Hy ℝ)=0:=sq_eq_zero_iff.mp (e.2.trans hnatCast_zero)
   rw [h,inv_zero]
   exact Scale.mod_zero _
private theorem upperScale:(QS 509999999)≤SlackS 600000000:=
 ((QS_cmp _).1.change ((Grow.base_of_le (Grow.trans_much
  (Grow.base_of_le le_rfl) (Q_Slack_gap 600000000)).abs_lt.le).change (SlackS_cmp 600000000).2))
private theorem ampSize (n:Hy ℕ):(SlackS 600000000).Mod (Q 0^512/hsqrt (n:Hy ℝ)):=
 (ampMod _ n).mono upperScale
set_option synthInstance.maxSize 2048 in
def amp:Signal z:=fun i=>(x i).scale alpha (ampSize aepBatch)
theorem legal_amp:Legal (@amp z):=by
 exact legal_fun fun W _ x=> plot_fun fun F r _ i=>
  ((((HX.Obj.Flag.legal_scale.app (legal_auto z.rawDeck)).map ((x.reindex r).app i)).app (legal_auto alpha F)).app
   (plot_proof fun _=> ampSize aepBatch))
set_option synthInstance.maxSize 2048 in
theorem rate_amp (lx:Legal x:=by first | assumption | apply legal_auto) (ly:Legal y:=by first | assumption | apply legal_auto):
  rate (amp x) (amp y)=z.main.G.res' alpha (ampSize aepBatch)^2*rate x y:=by
 rw [rate,rate,← mul_div_assoc]
 congr 1
 rw [←ravg_mul _ (ds75 lx ly)]
 apply congrArg ravg;funext i
 unfold amp
 let s:=stageOf (x i) (y i)
 have u:=Stage.Eval.x s
 have v:=Stage.Eval.y s
 refine Stage.finish s (Stage.eq (Stage.Eval.d (u.scale _ _) (v.scale _ _)) ((Stage.Eval.d u v).mul_l ((Stage.scalar_rep _ _).pow 2))) ?_
 intros; rw [max_eq_left tone.le]; ring
theorem profile_amp (a:(NSA.fixed ℝ)) (m:z.main.G.Mod a)
  (lx:Legal x:=by first | assumption | apply legal_auto) (ly:Legal y:=by first | assumption | apply legal_auto):
  profile (amp x) (amp y) (z.main.G.res' (alpha*a) ((ampSize aepBatch).mul m))=
   z.main.G.res' alpha (ampSize aepBatch)^2*profile x y (z.main.G.res' a m):=by
 rw [profile,profile,← mul_div_assoc]
 congr 1
 rw [←ravg_mul _ (ts75 lx ly (z.main.G.res' a m))]
 apply congrArg ravg;funext i
 unfold amp
 let s:=stageOf (x i) (y i)
 have u:=Stage.Eval.x s
 have v:=Stage.Eval.y s
 refine Stage.finish s (Stage.eq (Stage.Eval.tail (u.scale _ _) (v.scale _ _) (Stage.scalar_rep _ _)) ((Stage.Eval.tail u v (Stage.scalar_rep _ _)).mul_l ((Stage.scalar_rep _ _).pow 2))) ?_
 intros
 rw [max_eq_left tone.le,← mul_pow,mul_max_of_nonneg _ _ tone.le,mul_zero,mul_sub,mul_add]
variable (b:Tooth)
set_option synthInstance.maxSize 2048 in
def chopped:Signal z:=fun i=>(b.chop (x i)).toRaw
theorem legal_chopped:Legal (fun x:Signal z=>chopped x b):=by
 exact legal_fun fun _ _ x=> plot_fun fun _ r _ i=>
  Dust.legal_toRaw.map (b.legal_chop.map ((x.reindex r).app i))
set_option synthInstance.maxSize 2048 in
theorem rate_chop (lx:Legal x:=by first | assumption | apply legal_auto) (ly:Legal y:=by first | assumption | apply legal_auto):
  rate (chopped x b) (chopped y b)≤
   16*(rate x y+z.main.G.res' δ (deltaMod _ 2000000)^2):=by
 rw [rate,rate,div_le_iff₀ (live z),mul_assoc,add_mul,div_mul_cancel₀ _ (live z).ne']
 rw [←ravg_const (I:=Ear z.E) (_*z.rawDeck.dim)]
 have q:=ct75 (I:=Ear z.E) (z.main.G.res' δ (deltaMod _ 2000000)^2*z.rawDeck.dim)
 rw [← ravg_add (ds75 lx ly) q, ← ravg_mul 16 (plus75 (ds75 lx ly) q)]
 refine ravg_mono (ds75 ((legal_chopped b).app lx) ((legal_chopped b).app ly))
  (times75 16 (plus75 (ds75 lx ly) q)) ?_
 exact fun i=>b.change ..
theorem rate_error (lx:Legal x:=by first | assumption | apply legal_auto):
  let t:=z.main.G.res' (-b.radius) (b.mod' z).neg
  rate (chopped x b) x≤
   3*(profile x (silent z) t+profile (silent z) x t+z.main.G.res' δ (deltaMod _ 2000000)^2):=by
 intro t
 rw [rate,profile,profile,← add_div,div_le_iff₀ (live z),mul_assoc,add_mul,
  div_mul_cancel₀ _ (live z).ne']
 rw [←ravg_const (I:=Ear z.E) (_*z.rawDeck.dim)]
 have q:=ct75 (I:=Ear z.E) (z.main.G.res' δ (deltaMod _ 2000000)^2*z.rawDeck.dim)
 have a:=ts75 lx (legal_silent (z:=z)) t
 have c:=ts75 (legal_silent (z:=z)) lx t
 rw [← ravg_add a c, ← ravg_add (plus75 a c) q, ← ravg_mul 3 (plus75 (plus75 a c) q)]
 refine ravg_mono (ds75 ((legal_chopped b).app lx) lx)
  (times75 3 (plus75 (plus75 a c) q)) ?_
 exact fun i=>b.error ..
private theorem invGap75 {i j:ℕ} (h:i< j):(QS i).Tiny (Q j)⁻¹:=by
 intro e
 have b:=Grow.mul e (Grow.refl (g:=(QS i).v) (Q j))
 rw [one_mul,inv_mul_cancel₀ (Q_pos j).ne'] at b
 exact Q_gap h (b.change (QS_cmp i).1)
private theorem rateSmall75 {g G:Scale} (hg:g≤ G) {x y:G.R} {a d:Hy ℝ}
  (ma:g.Mod a) (td:g.Tiny d) (tx:g.Tiny x.val) (hy:0≤ y)
  (h:y≤ 16* (G.res a^ 2* x+ G.res d^ 2)):g.Tiny y.val:=by
 have md:g.Mod d:=td.mod
 have r:g.Tiny (d- (G.res d).val):=
  Scale.Tiny.mono (Scale.res_approx (md.mono hg)) hg
 have t:g.Tiny (G.res d).val:=by
  simpa only [sub_sub_cancel] using td.sub r
 have m:g.Mod (16:Hy ℝ):=by
  convert (B35.twoMod g).pow 4 using 1
  norm_num
 have hh:=Scale.R.val_le.mpr h
 have hy' :=Scale.R.val_le.mpr hy
 rw [Scale.R.val_zero] at hy'
 rw [Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_add,Scale.R.val_mul,
  Scale.R.val_pow,Scale.R.val_pow] at hh
 refine Scale.Tiny.smaller24 ?_ hy' hh
 rw [mul_comm (16:Hy ℝ),mul_comm _ x.val,sq (G.res d).val]
 exact ((tx.mul_mod ((B35.resMod hg ma).pow 2)).add (t.mul_mod t.mod)).mul_mod m
theorem amp_chop (t:XTR.precision.Tiny (rate x y).val)
  (lx:Legal x:=by first | assumption | apply legal_auto) (ly:Legal y:=by first | assumption | apply legal_auto):
  topS.Tiny (rate (chopped (amp x) b) (chopped (amp y) b)).val:=by
 have la:Legal (amp x):=legal_amp.app lx
 have lb:Legal (amp y):=legal_amp.app ly
 have h:=rate_chop (amp x) (amp y) b la lb
 rw [rate_amp x y] at h
 have nn:=rr (chopped (amp x) b) (chopped (amp y) b)
  ((legal_chopped b).app la) ((legal_chopped b).app lb)
 have hg:topS≤ z.main.G:=
  (QS_strictMono (by decide:1260000< 509999999)).le.trans upperScale
 have ht:topS≤ XTR.precision:=
  (QS_strictMono (by decide:1260000< 502900000)).le
 unfold Scale.res' at h
 exact rateSmall75 (a:=alpha) (d:=δ) hg (ampMod 1260000 aepBatch)
  (invGap75 (by decide:1260000< 2000000)) (t.mono ht) nn h
end Signal
end OAI.NumberTheory.RankCircuits.Bisque
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
set_option synthInstance.maxSize 2048 in
lemma image_id {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} (U:X.Sub):
 (Hom.id X).image U=U:=by apply Sub.ext; intro y; simp [Hom.mem_image]
variable {z:Archive} {p:HPrime} {s t:Slot} {x y h:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
abbrev Output.reel (o:Output z) (p:HPrime) (x u:(NSA.fixed ℝ)):=
 (z.main.sec x).red p ((o.K x).cut u)
set_option synthInstance.maxSize 2048 in
abbrev Output.photo (o:Output z) (p:HPrime) (s:Slot) (u:(NSA.fixed ℝ)):=
 z.main.paint s p .canon ((o.Y s).cut u)
set_option synthInstance.maxSize 2048 in
theorem legal_reel:Legal (@Output.reel z):=
 legal_fun fun _ _ o=>plot_fun fun _ r _ p=>plot_fun fun _ t _ x=>plot_fun fun _ l _ u=>by
  have X:=x.reindex l
  have V:=z.main.legal_V.map X
  have F:=(Output.legal_K.map (((o.reindex r).reindex t).reindex l)).app X
  have d:=(((Curve.Bundle.legal_red (W:=z.main.curve)).map V).app (z.main.legal_Vy.map X)).app (z.main.legal_sec.map X)
  exact (d.app ((p.reindex t).reindex l)).app (((Flag.legal_cut.map V).app F).app u)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 920000 in
theorem legal_photo:Legal (@Output.photo z):=
 legal_fun fun _ _ o=>plot_fun fun _ r _ p=>plot_fun fun _ t _ s=>plot_fun fun I l _ u=>by
  have S:=s.reindex l
  have F:=(Output.legal_Y.map (((o.reindex r).reindex t).reindex l)).app S
  have a:=((Flag.legal_cut.map (z.main.legal_X.map S)).app F).app u
  exact (((z.main.legal_paint.map S).app ((p.reindex t).reindex l)).app (legal_auto Mode.canon I)).app a
namespace Dawn
variable [PlaceAPI] {o:Output z} (d:Dawn o) (i:Inspection z p h)
include d i
set_option synthInstance.maxSize 2048 in
theorem reel_mass (rx:Regular x) (u):
  (pinEq (gS.v) ((mass i.r (o.reel p x u)).val) (h*(x*o.density u))):=by
 unfold mass Output.reel
 rw [((z.main.sec x).barModel i.has).leak,
  max_eq_left i.within.1,min_eq_left i.within.2,Scale.R.val_mul]
 exact AlmostEq.trans (AlmostEq.mul_left (d.densityK rx u) i.val.2)
  (AlmostEq.mul_right i.val.1 (rx.2.1.mul (o.density_bound u).2.2))
set_option synthInstance.maxSize 2048 in
theorem photo_mass (hs:s.Good pin) (m:gS.Mod s.mu) (u):
  (pinEq (gS.v) ((mass i.r (o.photo p s u)).val) (h*(s.mu*o.density u))):=by
 unfold mass Output.photo
 rw [(z.main.barModel s i.has .canon).leak,
  max_eq_left i.within.1,min_eq_left i.within.2,Scale.R.val_mul]
 exact AlmostEq.trans (AlmostEq.mul_left (d.densityY hs m u) i.val.2)
  (AlmostEq.mul_right i.val.1 (m.mul (o.density_bound u).2.2))
set_option synthInstance.maxSize 2048 in
theorem ey_le (sx:Sized x) (hs:s.Good pin) (u):
  (HX.LeAt (NSA.Scale.eye (gS) _) (seen i.r ((z.main.ey s p x).image (o.reel p x u))) (seen i.r (o.photo p s u))):=by
 have sp:=z.main.slot_spec_ev (live_pin z hs) i.has (sx.width z) 0
 exact (LeAt.of_le (Seen.mono _ (sp.red_image _))).trans
  (Seen.reduce (z.main.barModel s i.has .canon) i.within.1 i.val.2
   ((d.ev hs sx u).weaken_eye gS_pin.le))
set_option synthInstance.maxSize 2048 in
theorem vy_le (sx:Sized x) (sy:Sized y) (e:(pinLe (z.main.sharp.v) (x) (y))) (u):
  (HX.LeAt (NSA.Scale.eye (gS) _) (seen i.r ((z.main.vy p x y 1).image (o.reel p x u))) (seen i.r (o.reel p y u))):=by
 have ps:=(sx.width z).pass (sy.width z) e
 have sp:=(z.main.sec_arrow ps).spec i.has
 have q:=d.vx sx sy 1
 rw [z.main.scalar_one] at q
 exact (LeAt.of_le (Seen.mono _ (sp.red_image _))).trans
  (Seen.reduce ((z.main.sec y).barModel i.has) i.within.1 i.val.2
   ((q ps u).weaken_eye gS_pin.le))
set_option synthInstance.maxSize 2048 in
theorem cut_ge (sx:Sized x) (sy:Sized y) (e:(pinLe (z.main.sharp.v) (x) (y))) (u):
  (HX.LeAt (NSA.Scale.eye (gS) _) (seen i.r (o.reel p x u)) (seen i.r ((z.main.cut p y x).image (o.reel p y u)))):=by
 have j:=Seen.image (z.main.cut p y x) (d.vy_le i sx sy e u)
 rwa [← Hom.image_comp,z.main.cut_vy i.has (sx.width z) (sy.width z) e,image_id] at j
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable {z:Archive} {p:HPrime} {s t:Slot} {x y h:(NSA.fixed ℝ)}
variable {a b:(NSA.fixed ℝ)}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
namespace Inspection
set_option synthInstance.maxSize 2048 in
lemma recenter (i:Inspection z p h) (rx:Regular x)
  (r:SliceOK p a b) (short:b≤2*a) (w: ¬gS.Tiny (share p a b)):
  ∃ k:(NSA.fixed ℤ),∃ s:Slot,
   s.a=a*p.num^k∧s.b=b*p.num^k∧s.Good pin∧gS.Mod s.mu∧
   x+h*s.b=s.t*p.log∧
   (pinEq (gS.v) (s.mu) (x*share p a b)):=by
 have lt:a<b:=by
  refine lt_of_le_of_ne r.2.1 ?_
  rintro rfl
  have e:hlog 1=0:=by refine (ask sx _).use ?_; exact fun _=>Real.log_one
  exact w (by rw [share,div_self r.1.ne',e,zero_div];exact gS.tiny_zero)
 obtain ⟨k,pos,lo,hi⟩:=slide p r.pos (show 0<pin.v⁻¹ by exact inv_pos.mpr pin.v_pos)
 obtain ⟨s,left,right,t⟩:=slot_exists (mul_pos r.1 pos)
  (mul_lt_mul_of_pos_right lt pos)
  (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right short pos.le)
  (div_pos (add_pos_of_pos_of_nonneg rx.1
   (mul_nonneg i.nonneg (mul_pos r.pos pos).le)) i.log.1)
 rw [← right] at lo hi t
 have scale:share p s.a s.b=share p a b:=by
  rw [share,left,right,mul_div_mul_right _ _ pos.ne']; rfl
 have bill:x+h*s.b=s.t*p.log:=by rw [t,div_mul_cancel₀ _ i.log.1.ne']
 have frac:=slot_share p s
 rw [scale,← bill] at frac
 have sm:gS.Tiny s.b:=Grow.trans_much (Grow.of_abs_le (by
  rw [abs_of_pos s.b_pos,abs_of_pos (inv_pos.mpr pin.v_pos)];exact lo)) (B35.bigInv (Scale.lt_def.mp gS_pin))
 have ib:pin.Mod s.b⁻¹:=by
  apply ((B35.selfMod pin).mul (i.num.mono gS_pin.le)).of_between (inv_pos.mpr s.b_pos).le
  rw [← one_div,div_le_iff₀ s.b_pos]
  rw [← one_div,div_le_iff₀ pin.v_pos] at hi
  exact hi.trans_eq (by ring)
 have ia:pin.Mod s.a⁻¹:=by
  apply ((B35.twoMod pin).mul ib).of_between (inv_pos.mpr s.a_pos).le
  rw [← one_div,div_le_iff₀ s.a_pos,mul_right_comm,← div_eq_mul_inv,one_le_div s.b_pos]
  exact s.b_le
 have pm:=rx.2.1.add (i.depth.mul sm.mod)
 have im:gS.Mod (x+h*s.b)⁻¹:=rx.2.2.of_between
  (inv_pos.mpr (add_pos_of_pos_of_nonneg rx.1 (mul_nonneg i.nonneg s.b_pos.le))).le
  (inv_anti₀ rx.1 (le_add_of_nonneg_right (mul_nonneg i.nonneg s.b_pos.le)))
 have tm:gS.Mod s.t:=by rw [t,div_eq_mul_inv];exact pm.mul i.log.2.2
 have it:gS.Mod s.t⁻¹:=by rw [t,inv_div,div_eq_mul_inv];exact i.log.2.1.mul im
 have mm:gS.Mod s.mu:=by rw [← frac];exact pm.mul (r.share_mod gS)
 have mi:gS.Mod s.mu⁻¹:=by rw [← frac,mul_inv];exact im.mul (Scale.mod_inv_of_nontiny w)
 have ie:gS.Mod s.ell⁻¹:=by
  have h:=tm.mul mi
  rw [Slot.mu,mul_inv,←mul_assoc,mul_inv_cancel₀ s.t_pos.ne',one_mul] at h
  exact h
 refine ⟨k,s,left,right,⟨⟨(sm.mod.of_between s.a_pos.le s.lt.le).mono gS_pin.le,ia,tm.mono gS_pin.le⟩,it.mono gS_pin.le,ie.mono gS_pin.le⟩,mm,bill,?_⟩
 rw [← frac,add_mul,pinEq,add_sub_cancel_left,mul_comm h]
 exact (sm.mul_mod i.depth).mul_mod (r.share_mod gS)
end Inspection
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj
namespace PoolCross
variable {z:Station} {L H:Slot} (c:z.PoolCross L H)
include c
variable {g:Scale}
set_option synthInstance.maxSize 2048 in
theorem depthRatio_tiny (gd:g≤z.d) (e:g.Tiny (HitSide.lo.error L H)):
  (pinEq (z.G.res g.v) (z.depthRatio L H) (1)):=by
 have fg:=gd.trans z.dg35
 have u:=((Foam.Matches.of_res z.G _ (e.mod.mono fg)).iff_much (Foam.Matches.one _)
  (Foam.Matches.of_res _ _ (Scale.le_def.mp fg)) (fun t=>t (Grow.refl _))).mpr e
 exact Grow.trans_much (Grow.weaken c.depthRatio_err) u
omit c in theorem highRatio_mod (gd:g≤z.d) (l:L.Good g) (h:H.Good g):
  g.Mod (z.highRatio L H).val:=by
 unfold highRatio
 rw [Scale.R.val_mul,Scale.R.val_mul]
 have u:=gd.trans z.dg35
 have m:g.Mod (4:z.G.R).val:=by
  rw [show (4:z.G.R)=2*2 by norm_num,Scale.R.val_mul,Scale.R.val_ofNat]
  exact (B35.twoMod _).mul (B35.twoMod _)
 exact (m.mul (B35.resMod u (HitSide.lo.reads_of_good l h).depthFactor_mod)).mul (B35.resMod u (Slot.mu35 h.1))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem dim_pool_range:
  (pinGrow (2) (hitVolume L H) ((z.pool L H).dim.val))∧(pinGrow (2) ((z.pool L H).dim.val) (hitVolume L H)):=by
 have p:0<hitVolume L H:=mul_pos L.nu_pos H.mu_pos
 have m:=Grow.trans_much c.dim_pool_estimate (by
  intro t
  have a:=Grow.mul t (Grow.refl (hitVolume L H)⁻¹)
  rw [mul_inv_cancel₀ p.ne',mul_right_comm,mul_inv_cancel₀ p.ne',one_mul] at a
  exact c.small a:Growth.Much 2 (hitVolume L H*HitSide.lo.error L H) (hitVolume L H))
 refine ⟨?_,by simpa using (Grow.add (Much.grow m) (Grow.refl (hitVolume L H)))⟩
 by_contra n
 have dbl (x:fixed ℝ):Grow 2 (2*x) x:=by simpa only [one_mul] using B35.twice.mul (Grow.refl x)
 have l:=Much.abs_lt (Grow.trans_much (dbl _) m)
 have w:=Much.abs_lt (Grow.trans_much (dbl _) n)
 rw [abs_of_pos p] at l w
 linarith only [(abs_lt.mp l).1,(abs_lt.mp w).2]
set_option synthInstance.maxSize 2048 in
theorem dim_pool_tiny (gd:g≤z.d) (e:g.Tiny (HitSide.lo.error L H)):
  (pinEq (z.G.res g.v) ((z.pool L H).dim/z.G.res (hitVolume L H)) (1)):=by
 have p:0<hitVolume L H:=mul_pos L.nu_pos H.mu_pos
 have u:=gd.trans z.dg35
 have q:=(VF.frac_res_at u (c.vol_regular.1.mono z.dg35) (c.vol_regular.2.mono z.dg35) p (z.pool L H).dim)
 apply (C38.same u).mpr
 rw [Scale.R.val_one]
 refine AlmostEq.trans (AlmostEq.symm q) ?_
 change g.Tiny (_/ hitVolume L H- 1)
 rw [div_eq_mul_inv,← mul_inv_cancel₀ p.ne',←sub_mul]
 have m:=Grow.mul c.dim_pool_estimate (Grow.refl (hitVolume L H)⁻¹)
 rw [mul_right_comm (hitVolume L H),mul_inv_cancel₀ p.ne',one_mul] at m
 exact Grow.trans_much (Grow.weaken m) e
end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable {z:Archive} {p:HPrime} {s t:Slot} {x y h:(NSA.fixed ℝ)}
variable {a b c:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
abbrev Output.spot (o:Output z) (p:HPrime) (y x u:(NSA.fixed ℝ)):=
 (z.main.cut p y x).image (o.reel p y u)
namespace Inspection
set_option synthInstance.maxSize 2048 in
theorem arc_add (i:Inspection z p h) (rx:Regular x)
  (r:SliceOK p a c) (l:a≤b) (u:b≤c):
  z.main.arc p x a c=z.main.arc p x a b+z.main.arc p x b c:=by
 rw [← z.main.arc_step i.has (rx.width z) r.1 l u r.2.2,
  RadialView.slice]
 abel
set_option synthInstance.maxSize 2048 in
theorem arc_full (i:Inspection z p h) (rx:Regular x) (ha:0<a):
  z.main.arc p x a (a*p.num)=Hom.id _:=
 (z.main.arc_on i.has (rx.width z) ha).right
set_option synthInstance.maxSize 2048 in
theorem arc_range_mass (i:Inspection z p h) (rx:Regular x)
  (r:SliceOK p a b):
  mass i.r (z.main.arc p x a b).range=
   i.r*z.main.G.res (x*share p a b):=by
 have f:=z.main.arc_free i.has (rx.width z) r.1 r.2.1 r.2.2
 rw [mass,f.leak_rollIm ((z.main.sec x).barModel i.has).ambient,
   max_eq_left i.within.1,min_eq_left i.within.2]
 rfl
set_option synthInstance.maxSize 2048 in
theorem arc_mass_bound (i:Inspection z p h) (rx:Regular x)
  (r:SliceOK p a b) (U):
  (pinLe (gS.v) ((mass i.r ((z.main.arc p x a b).image U)).val) (h*(x*share p a b))):=by
 have e:=Seen.mass_mono i.r ((z.main.arc p x a b).image_le_range U)
 rw [i.arc_range_mass rx r] at e
 have me:=(rx.2.1.mul (r.share_mod gS)).mono (gS_G z)
 rw [Inspection.r,← Scale.res_mul i.depth_G me] at e
 exact B35.resLe (gS_G z) (i.depth_G.mul me) e
set_option synthInstance.maxSize 2048 in
theorem arc_fit (i:Inspection z p h) (rx:Regular x) (sy:Sized y)
  (e:(pinLe (z.main.sharp.v) (x) (y)))
  (hs:s.Good pin) (bill:x+h*s.b=s.t*p.log) (U):
  mass i.r ((z.main.arc p x s.a s.b).image ((z.main.cut p y x).image U))
   ≤ mass i.r ((z.main.ey s p y).image U):=by
 rw [← Hom.image_comp]
 unfold mass
 rw [Hom.leak_image,Hom.leak_image,Inspection.r,← z.main.ey_prefix_eq
  (live_pin z hs) i.has (sy.width z) (rx.width z) e
  (AlmostEq.symm (z.main.step_sharp i.has rx.1.le)) i.depth_G (AlmostLE.of_le bill.le)]
 exact Sub.leak_anti_right _ ((z.main.ey s p y).preimage_mono le_sup_right)
end Inspection
namespace Dawn
variable [PlaceAPI] {o:Output z} (d:Dawn o) (i:Inspection z p h)
include d i
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
lemma spot_short (rx:Regular x) (sy:Sized y) (e:(pinLe (z.main.sharp.v) (x) (y)))
   (r:SliceOK p a b) (short:b≤2*a) (u):
   (pinLe (gS.v) ((mass i.r ((z.main.arc p x a b).image (o.spot p y x u))).val) (h*(x*o.density u)*share p a b)):=by
 by_cases w:gS.Tiny (share p a b)
 · refine AlmostLE.trans (i.arc_mass_bound rx r _) ?_
   apply AlmostEq.le
   change gS.Tiny (h*(x*share p a b)-h*(x*o.density u)*share p a b)
   rw [←mul_assoc,mul_comm (h*x),mul_comm (h*(x*o.density u))]
   exact (w.mul_mod (i.depth.mul rx.2.1)).sub (w.mul_mod (i.depth.mul (rx.2.1.mul (o.density_bound u).2.2)))
 obtain ⟨k,s,l,r',hs,m,bill,scale⟩:=i.recenter rx r short w
 rw [← z.main.arc_shift i.has (rx.width z) r.1 _ k,← l,← r']
 have hi:=i.arc_fit rx sy e hs bill (o.reel p y u)
 rw [← Scale.R.val_le] at hi
 refine (AlmostLE.of_le hi).trans (AlmostLE.trans (Seen.approx (d.ey_le i sy hs u))
    (AlmostEq.le (AlmostEq.trans (d.photo_mass i hs m u) ?_)))
 rw [show h*(x*_)*share p a b=h*(x*share p a b*o.density u) by ring]
 exact AlmostEq.mul_left (AlmostEq.mul_right scale (o.density_bound u).2.2) i.depth
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 950000 in
lemma spot_upper (rx:Regular x) (sy:Sized y) (e:(pinLe (z.main.sharp.v) (x) (y)))
  (r:SliceOK p a b) (u):
  (pinLe (gS.v) ((mass i.r ((z.main.arc p x a b).image (o.spot p y x u))).val) (h*(x*o.density u)*share p a b)):=
 spiral i.num (gS_G z) (f:=fun a b=>mass i.r ((z.main.arc p x a b).image (o.spot p y x u)))
  (legal_fun fun _ _ a=>plot_fun fun I l _ b=>by
   have X:=legal_auto (z.main.Vy x p) I
   have f:=(((z.main.legal_arc.map (legal_auto p I)).app (legal_auto x I)).app (a.reindex l)).app b
   exact ((legal_mass.map X).app (legal_auto i.r I)).app ((((Hom.legal_image.map X).app X).app f).app (legal_auto _ I)))
  ((i.depth.mul (rx.2.1.mul (o.density_bound u).2.2)).mono (gS_G z))
  (fun a b c r l v=>by
   rw [i.arc_add rx r l v]
   exact (Seen.mass_mono _ (Seen.image_add ..)).trans (Seen.mass_sup ..))
  (fun _ _ r l=>d.spot_short i rx sy e r l u) r
set_option synthInstance.maxSize 2048 in
theorem cut_reel (rx:Regular x) (sy:Sized y) (e:(pinLe (z.main.sharp.v) (x) (y))) (u):
  (HX.EqAt (NSA.Scale.eye (gS) _) (seen i.r ((z.main.cut p y x).image (o.reel p y u))) (seen i.r (o.reel p x u))):=by
 have t:=d.spot_upper i rx sy e (.shell p zero_lt_one) u
 rw [i.arc_full rx zero_lt_one,image_id,SliceOK.share_shell p zero_lt_one,mul_one] at t
 exact (Seen.close (d.cut_ge i rx.sized sy e u) (AlmostLE.trans t (AlmostEq.symm (d.reel_mass i rx u)).le)).symm
set_option synthInstance.maxSize 2048 in
lemma arc_upper (rx:Regular x) (r:SliceOK p a b) (u):
  (pinLe (gS.v) ((mass i.r ((z.main.arc p x a b).image (o.reel p x u))).val) (h*(x*o.density u)*share p a b)):=
 AlmostLE.trans (Seen.approx (Seen.image _ (d.cut_ge i rx.sized rx.sized (AlmostLE.of_le le_rfl) u)))
  (d.spot_upper i rx rx.sized (AlmostLE.of_le le_rfl) r u)
set_option synthInstance.maxSize 2048 in
theorem arc_reel (rx:Regular x) (r:SliceOK p a b) (u):
   (pinEq (gS.v) ((mass i.r ((z.main.arc p x a b).image (o.reel p x u))).val) (h*(x*o.density u)*share p a b))∧
   (HX.LeAt (NSA.Scale.eye (gS) _) (seen i.r ((z.main.arc p x a b).image (o.reel p x u))) (seen i.r (o.reel p x u))):=by
 refine Seen.pack ?_ _ _ ?_ (d.arc_upper i rx r u) (d.arc_upper i rx r.compl u)
 · have e:=Seen.image_add (z.main.arc p x a b) (z.main.arc p x b (a*p.num)) (o.reel p x u)
   rwa [← i.arc_add rx (.shell p r.1) r.2.1 r.2.2,i.arc_full rx r.1,image_id] at e
 · rw [← mul_add,(SliceOK.shell p r.1).add r.pos,SliceOK.share_shell p r.1,mul_one]
   exact (AlmostEq.symm (d.reel_mass i rx u)).le
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 2048 in
private theorem scale_err {G:Scale} {a b A B:G.R} {c d e:(NSA.fixed ℝ)}
   (h:pinGrow (2) (a.val-c*b.val) (d*e))
   (j:pinGrow (2) (A.val-c*B.val) (d*e))
   (k:pinGrow (2) (d) (A.val))
   (pos:A≠0) (pos':B≠0) (le:pinGrow (2) (b) (B))
   (reg:G.Mod e⁻¹) (sm:pinMuch (2) (e) (1)):
   pinGrow (2) (a/A-b/B) (G.res e):=by
 have w:A.val≠0:=by intro j;apply pos;rw [←Scale.res_val A,j,Scale.res_zero]
 have t:B.val≠0:=by intro j;apply pos';rw [←Scale.res_val B,j,Scale.res_zero]
 have u:Grow 2 (b.val/B.val) 1:=by
   change Grow 2 b.val B.val at le
   rw [div_eq_mul_inv]
   simpa only [mul_inv_cancel₀ t] using le.mul (Grow.refl B.val⁻¹)
 have v:=j.mul u
 rw [mul_one] at v
 have n:=Grow.of_abs_le (g:=(2:fixed ℝ)) (abs_neg ((A.val-c*B.val)*(b.val/B.val))).le
 have r:=Grow.mul ((h.add (n.trans v)).trans (k.mul (Grow.refl e))) (Grow.refl A.val⁻¹)
 rw [mul_right_comm A.val e,mul_inv_cancel₀ w,one_mul,←div_eq_mul_inv,←sub_eq_add_neg] at r
 have d:Grow 2 (a/A-b/B).val e:=by
   rw [Scale.R.val_sub,Scale.R.val_div,Scale.R.val_div]
   convert r using 1
   field_simp
   ring
 by_cases z:e=0
 · rw [z] at d
   rw [z,Scale.res_zero]
   change Grow 2 (a/A-b/B).val (0:G.R).val
   rw [Scale.R.val_zero];exact d
 have m:G.Mod e:=Grow.weaken (Much.grow sm)
 apply ((Foam.Matches.of_val G _).iff_grow (Foam.Matches.of_res G _ m) (Foam.Matches.ofNat G 2) ?_).mpr d
 intro y
 have q:=y.mul_mod reg
 rw [mul_inv_cancel₀ z] at q
 exact q (Grow.refl _)
namespace PoolCross
variable {z:Station} {L H:Slot} (c:z.PoolCross L H)
variable {f:Scale}
include c
set_option synthInstance.maxSize 2048 in
theorem high_dim_err
  (fd:f≤z.d) (rd:HitSide.lo.Reads L H f)
  (logs: ∀ p:HPrime,p∈z.hits L H→f.Mod p.log)
  {U} (st:z.Stable H f U):
  pinGrow (2) ((z.poolHigh L H U).dim.val-L.nu*U.dim.val) (
    hitVolume L H*HitSide.lo.error L H):=by
 have a:=c.highRead fd rd logs U (fun _=>st.split) st.scalar
 have v:Legal (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)):=legal_fun fun I i h=>
  ((((z.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h))
 have w:Legal (fun i:z.hitIdx L H=>z.lensHighAt .lo L H (ival i) U):=legal_fun fun I i h=>
  (((((z.legal_lensHighAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto U I))
 rw [z.poolHigh_eq,Sub.dim_pi (fun i=>z.lensHighAt .lo L H (ival i) U) v w]
 rw [z.sum_hitIdx _ _ (fun p=>(z.lensHighAt .lo L H p U).dim) a.legal]
 exact a.total
set_option synthInstance.maxSize 2048 in
theorem high_length_err
   (fd:f≤z.d) (rd:HitSide.lo.Reads L H f)
   (logs: ∀ p:HPrime,p∈z.hits L H→f.Mod p.log)
   {U} (st:z.Stable H f U):
   pinGrow (2) ((z.poolHigh L H U).dim/(z.pool L H).volumeUnit-U.dim/(z.X H).volumeUnit) (
     z.G.res (HitSide.lo.error L H)):=by
 apply scale_err (c.high_dim_err fd rd logs st) _ _ (volumeUnit_pos _).ne' (volumeUnit_pos _).ne'
   (Grow.of_abs_le (by rw [abs_of_nonneg U.dim_nonneg,abs_of_pos (volumeUnit_pos _)];exact U.dim_le.trans (dim_le_volumeUnit _)))
   (c.err_regular.2.mono z.dg35) c.small
 · rw [c.pool_unit,c.high_dim]
   simpa only [CutMap.top,Sub.dim_top] using c.high_dim_err fd rd logs StableFor.top
 · rw [c.pool_unit]; exact c.dim_pool_range.1
set_option synthInstance.maxSize 2048 in
theorem low_length_err (U):
  pinGrow (2) ((z.poolLow L H U).dim/(z.pool L H).volumeUnit-U.dim/(z.X L).volumeUnit) (
   z.G.res (HitSide.lo.error L H)):=by
 exact Grow.trans (Grow.of_abs_le ((c.low_dilation.dim U c.pool_unit).trans (le_abs_self _))) c.depthRatio_err
end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable {z:Archive} {p:HPrime} {s t:Slot} {x y h:(NSA.fixed ℝ)}
namespace Inspection
set_option synthInstance.maxSize 2048 in
theorem ey_arc_mass (i:Inspection z p h) (hs:s.Good gS):
  let x:=s.t*p.log
  let m:=z.main.arc p x s.a s.b
  let f:=z.main.ey s p x
  ∀ U,mass i.r (m.image U)≤ mass i.r (f.image (m.image U)):=by
 intro x m f U
 have ls:=live_pin z (good_pin hs)
 have rx:=i.pay hs
 have src:=i.arc_range_mass rx (slot_slice p s)
 rw [slot_share] at src
 have b:=z.main.barModel s i.has .canon
 have tgt:=b.leak ⊤ i.r
 rw [b.top,max_eq_left i.within.1,min_eq_left i.within.2,Sub.dim_top,
  z.main.dim_X ls] at tgt
 have onto:f.image m.range= ⊤:=by
  have sur:(f.comp m).Surjective:=
   z.main.ey_arc_surj ls i.has (rx.width z) rfl
  rw [← m.image_top,← Hom.image_comp,Hom.image_top,sur.range]
 have e:=Seen.mass_gap_image i.r f (m.image_le_range U)
 rw [onto,src,show mass i.r _=_ from tgt] at e
 exact (sub_le_sub_iff_left _).mp e
end Inspection
namespace Dawn
variable [PlaceAPI] {o:Output z} (d:Dawn o) (i:Inspection z p h)
include d i
set_option synthInstance.maxSize 2048 in
theorem ey_at (hs:s.Good gS) (u):
  (HX.EqAt (NSA.Scale.eye (gS) _) (seen i.r ((z.main.ey s p (s.t*p.log)).image (o.reel p (s.t*p.log) u))) (seen i.r (o.photo p s u))):=by
 have rx:=i.pay hs
 have arc:=d.arc_reel i rx (slot_slice p s) u
 refine Seen.close (d.ey_le i rx.sized (good_pin hs) u) ?_
 refine AlmostLE.trans ?_ (Seen.approx (Seen.image _ arc.2))
 refine AlmostLE.trans ?_ (.of_le (Scale.R.val_le.mpr (i.ey_arc_mass hs _)))
 have m:=d.photo_mass i (good_pin hs) (Slot.mu35 hs.1) u
 rw [← slot_share p s,mul_right_comm _ _ (o.density u),← mul_assoc] at m
 exact AlmostEq.le (AlmostEq.trans m (AlmostEq.symm arc.1))
set_option synthInstance.maxSize 2048 in
theorem ey_reel (hs:s.Good gS) (sx:Sized x)
  (e:(pinLe (z.main.sharp.v) (s.t*p.log) (x))) (u):
  (HX.EqAt (NSA.Scale.eye (gS) _) (seen i.r ((z.main.ey s p x).image (o.reel p x u))) (seen i.r (o.photo p s u))):=by
 refine ⟨d.ey_le i sx (good_pin hs) u,(d.ey_at i hs u).2.trans ?_⟩
 have ry:=i.pay hs
 have j:=Seen.image (z.main.ey s p x) (d.vy_le i ry.sized sx e u)
 have ls:=live_pin z (good_pin hs)
 rwa [← Hom.image_comp,z.main.ey_vy ls i.has ((ry.width z).pass (sx.width z) e),
  z.main.verY_one ls i.has z.main.valid_canon,Hom.id_comp] at j
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
noncomputable section
open OAI.NumberTheory.RankCircuits NSA Growth Real
end
section
open OAI.NumberTheory.RankCircuits.NSA
universe u
set_option maxHeartbeats 900000 in
private theorem p66mean {I:Obj.{u}} (P:HDist I) [HMeasure.SlimSupport (HDist.measure P)]
  {f g h:I→fixed ℝ} (a b c d:fixed ℝ) (lf:Legal f) (lg:Legal g) (lh:Legal h)
  (l:∀ i,a*(b*f i)≤c*(g i-h i-d)):
  a*(b*hexpect P f)≤c*(hexpect P g-hexpect P h-d):=by
 have lb:Legal (fun i=>b*f i):=legalR₂ (I:=I) (f:=fun _=>b) (g:=f) (·*·) (legalK b) lf
 have lm:Legal (fun i=>g i-h i):=legalR₂ (I:=I) (f:=g) (g:=h) (·-·) lg lh
 have ln:Legal (fun i=>g i-h i-d):=legalR₂ (·-·) lm (legalK d)
 have ll:Legal (fun i=>a*(b*f i)):=legalR₂ (·*·) (legalK a) lb
 have lr:Legal (fun i=>c*(g i-h i-d)):=legalR₂ (·*·) (legalK c) ln
 have p:=heval_mono (HDist.measure P) (f:=fun i=>a*(b*f i)) (g:=fun i=>c*(g i-h i-d)) ll lr l
 rw [heval_mul _ a lb,heval_mul _ b lf,heval_mul _ c ln,heval_sub _ lm (legalK d),heval_sub _ lg lh] at p
 have w:heval (HDist.measure P) (fun _=>d)=d:=hexpect_const P d
 rw [w] at p
 exact p
end
end
