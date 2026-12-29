import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D023
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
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
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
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
open ShelfModel
private theorem shK {j:Stage} {F:Sample→Frame} (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (gridAt (F i))):=zt (zv h)
section
variable {j:Stage} {F:Sample→Frame} {a b:z.Reg} {u v:∀ i,Shape (gridAt (F i))}
private theorem homK (h:Rep j z.f F) (ha:Rep j a.val u) (hb:Rep j b.val v):
 Rep j (z.Map a b) (fun i=>Shape.Hom (u i) (v i)):=zt (zp (zp (zv h) ha) hb)
private theorem pairK (h:Rep j z.f F) (ha:Rep j a.val u) (hb:Rep j b.val v):
 Rep j (z.pair a b).val (fun i=>(u i).prod (v i)):=zr (zp (zp (zv h) ha) hb)
end
set_option synthInstance.maxSize 2048 in
private abbrev idCore51 (x:z.Reg):z.Map x x:=
 (Prog.read _ (fun q=>Shape.Hom q.2 q.2) (fun q=>LinearMap.id) (z.ea51 x.1) (z.Map x x) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd x.1 _ (zt (zv b)) (fun c _ d=>zb (zf (zp (zv (zi b c)) d) (zt (zp (zp (zv (zi b c)) d) d))))))))
set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 2048 in
private abbrev compCore51 {A B D:z.Reg} (g:z.Map B D) (f:z.Map A B):z.Map A D:=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.1.2 q.1.1.2) (fun q=>LinearMap.comp q.1.2 q.2) (zu (fun q=>Shape.Hom q.1.1.1.2 q.1.1.2) (zu (fun q=>Shape.Hom q.1.2 q.2) (zu (fun q=>Shape (gridAt q.1.1.2)) (z.eb51 A.1 B.1) D.1) g) f) (z.Map A D) (by
  obtain ⟨j,F,h⟩:=exists_rep_hy z.f
  obtain ⟨r,X,e⟩:=(z.shK h).exists_rep A.val
  obtain ⟨s,Y,u⟩:=(z.shK (zi h r)).exists_rep B.val
  obtain ⟨t,Z,v⟩:=(z.shK (zi (zi h r) s)).exists_rep D.val
  have H:=zi (zi (zi h r) s) t
  have p:=zi (zi e s) t
  have q:=zi u t
  obtain ⟨c,U,l⟩:=(z.homK (a:=B) (b:=D) H q v).exists_rep g
  obtain ⟨d,V,m⟩:=(zi (z.homK (a:=A) (b:=B) H p q) c).exists_rep f
  have out:=z.homK (a:=A) (b:=D) H p v
  exact Prog.fits _ _ _ _ _ _ (zp (zp (zp (zp (zp (zv (zi (zi H c) d))
   (zi (zi p c) d)) (zi (zi q c) d)) (zi (zi v c) d)) (zi l d)) m) (zi (zi out c) d)))
set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 2048 in
private abbrev pairCore51 {A B D:z.Reg} (f:z.Map D A) (g:z.Map D B):z.Map D (z.pair A B):=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.1.2 (Shape.prod q.1.1.1.2 q.1.1.2)) (fun q=>LinearMap.prod q.1.2 q.2) (zu (fun q=>Shape.Hom q.1.1.1.2 q.1.2) (zu (fun q=>Shape.Hom q.1.1.2 q.1.2) (zu (fun q=>Shape (gridAt q.1.1.2)) (z.eb51 D.1 A.1) B.1) f) g) (z.Map D (z.pair A B)) (by
  obtain ⟨j,F,h⟩:=exists_rep_hy z.f
  obtain ⟨r,X,e⟩:=(z.shK h).exists_rep D.val
  obtain ⟨s,Y,u⟩:=(z.shK (zi h r)).exists_rep A.val
  obtain ⟨t,Z,v⟩:=(z.shK (zi (zi h r) s)).exists_rep B.val
  have H:=zi (zi (zi h r) s) t
  have p:=zi (zi e s) t
  have q:=zi u t
  obtain ⟨c,U,l⟩:=(z.homK (a:=D) (b:=A) H p q).exists_rep f
  obtain ⟨d,V,m⟩:=(zi (z.homK (a:=D) (b:=B) H p v) c).exists_rep g
  have out:=z.homK (a:=D) (b:=z.pair A B) H p (z.pairK (a:=A) (b:=B) H q v)
  exact Prog.fits _ _ _ _ _ _ (zp (zp (zp (zp (zp (zv (zi (zi H c) d))
   (zi (zi p c) d)) (zi (zi q c) d)) (zi (zi v c) d)) (zi l d)) m) (zi (zi out c) d)))
set_option maxHeartbeats 360000 in
set_option synthInstance.maxSize 2048 in
private abbrev fstCore51 (A B:z.Reg):z.Map (z.pair A B) A:=
 Prog.read _ (fun q=>Shape.Hom (Shape.prod q.1.2 q.2) q.1.2)
  (fun q=>LinearMap.fst (Gems.Grid.𝕜 (gridAt q.1.1.2)) (Shape.Sig q.1.2) (Shape.Sig q.2))
  (z.eb51 A.1 B.1) (z.Map (z.pair A B) A) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,X,e⟩:=(z.shK h).exists_rep A.val
   obtain ⟨s,Y,v⟩:=(z.shK (zi h r)).exists_rep B.val
   have H:=zi (zi h r) s
   have p:=zi e s
   have t:=z.pairK (a:=A) (b:=B) H p v
   exact Prog.fits _ _ _ _ _ _ (zp (zp (zv H) p) v) (z.homK (a:=(z.pair A B)) (b:=A) H t p))
set_option maxHeartbeats 360000 in
set_option synthInstance.maxSize 2048 in
private abbrev sndCore51 (A B:z.Reg):z.Map (z.pair A B) B:=
 Prog.read _ (fun q=>Shape.Hom (Shape.prod q.1.2 q.2) q.2)
  (fun q=>LinearMap.snd (Gems.Grid.𝕜 (gridAt q.1.1.2)) (Shape.Sig q.1.2) (Shape.Sig q.2))
  (z.eb51 A.1 B.1) (z.Map (z.pair A B) B) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,X,e⟩:=(z.shK h).exists_rep A.val
   obtain ⟨s,Y,v⟩:=(z.shK (zi h r)).exists_rep B.val
   have H:=zi (zi h r) s
   have p:=zi e s
   have t:=z.pairK (a:=A) (b:=B) H p v
   exact Prog.fits _ _ _ _ _ _ (zp (zp (zv H) p) v) (z.homK (a:=(z.pair A B)) (b:=B) H t v))
set_option maxHeartbeats 360000 in
set_option synthInstance.maxSize 2048 in
private abbrev inlCore51 (A B:z.Reg):z.Map A (z.pair A B):=
 Prog.read _ (fun q=>Shape.Hom q.1.2 (Shape.prod q.1.2 q.2))
  (fun q=>LinearMap.inl (Gems.Grid.𝕜 (gridAt q.1.1.2)) (Shape.Sig q.1.2) (Shape.Sig q.2))
  (z.eb51 A.1 B.1) (z.Map A (z.pair A B)) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,X,e⟩:=(z.shK h).exists_rep A.val
   obtain ⟨s,Y,v⟩:=(z.shK (zi h r)).exists_rep B.val
   have H:=zi (zi h r) s
   have p:=zi e s
   have t:=z.pairK (a:=A) (b:=B) H p v
   exact Prog.fits _ _ _ _ _ _ (zp (zp (zv H) p) v) (z.homK (a:=A) (b:=(z.pair A B)) H p t))
set_option maxHeartbeats 360000 in
set_option synthInstance.maxSize 2048 in
private abbrev inrCore51 (A B:z.Reg):z.Map B (z.pair A B):=
 Prog.read _ (fun q=>Shape.Hom q.2 (Shape.prod q.1.2 q.2))
  (fun q=>LinearMap.inr (Gems.Grid.𝕜 (gridAt q.1.1.2)) (Shape.Sig q.1.2) (Shape.Sig q.2))
  (z.eb51 A.1 B.1) (z.Map B (z.pair A B)) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,X,e⟩:=(z.shK h).exists_rep A.val
   obtain ⟨s,Y,v⟩:=(z.shK (zi h r)).exists_rep B.val
   have H:=zi (zi h r) s
   have p:=zi e s
   have t:=z.pairK (a:=A) (b:=B) H p v
   exact Prog.fits _ _ _ _ _ _ (zp (zp (zv H) p) v) (z.homK (a:=B) (b:=(z.pair A B)) H v t))
set_option synthInstance.maxSize 2048 in
abbrev knobs:HX.Knobs where
 Wire:=z.Reg
 Arr a b:=z.Map a b
 ar:=z.G.Small
 prodCore:=z.pair
 idCore:=z.idCore51
 compCore:=z.compCore51
 pairCore:=z.pairCore51
 fstCore:=z.fstCore51
 sndCore:=z.sndCore51
 inlCore:=z.inlCore51
 inrCore:=z.inrCore51
 piCore:=z.many
 tupleCore:=z.tuple
 evalCore:=z.eval
 diagCore:=z.diag
 singleCore:=z.single
 subtotalCore:=z.subtotal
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
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
namespace OAI.NumberTheory.RankCircuits.NSA
open Pin21
private abbrev ix31 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
universe vv31
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
variable {I:Obj} [HIdx I] (x:Arr I (fixed ℝ))
private lemma fill31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
 {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
 Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
private abbrev av31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  first|apply eqV|apply propV
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2
   | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
   | apply constV | apply emptyV | apply pushV | apply dataD | apply typeV | apply vec31 | apply fill31 | apply mapV | apply mapV₂ | rfl):=d
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA NSA.Pin21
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
end OAI.NumberTheory.RankCircuits.Igneous
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env)
private abbrev m31c:=ad start markerCount
private abbrev bed31 (k:fixed ℕ):=ad m31c (berth E k)
variable (k:fixed ℕ)
private lemma pi31:Val start (PortI E) (fun _=>Port E):=constV
private lemma pf31:Val start (idxFin (I:=PortI E)) (a:=fun _=>Fintype (Port E)) (fun _=>inferInstance):=fi25 (pi31 E) _
private lemma pd31:Val start (idxDec (I:=PortI E)) (a:=fun _=>DecidableEq (Port E)) (fun _=>inferInstance):=de25 (pi31 E) _
private lemma ma31:Val m31c Marker (fun x=>Fin x.2):=(im m31c Marker).val
private lemma mf31:Val m31c (idxFin (I:=Marker)) (a:=fun x=>Fintype (Fin x.2)) (fun _=>inferInstance):=fi25 ma31 _
private lemma md31:Val m31c (idxDec (I:=Marker)) (a:=fun x=>DecidableEq (Fin x.2)) (fun _=>inferInstance):=de25 ma31 _
private abbrev pa31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply andV|apply negV|apply impV|apply propV|apply trueV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|exact pf31 _|exact pd31 _|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|apply vec31|apply fill31|rfl):=d
private lemma mark31 {x y:Marker} (h:hval x=hval y):x=y:=by
 revert h
 refine (ask (ad (ad m31c x) y) _).use ?_
 rintro ⟨⟨⟨_,m⟩,x⟩,y⟩
 exact Fin.ext
variable (g:Pilot E)
private abbrev pn31:=ad start g (glImage24 ℝ constV (pf31 E) (pd31 E))
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC SPD MatTrop
open Matrix hiding mul_inv_rev
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env) (k:(fixed ℕ))
private lemma retire (hk:RetireOK k):k≤retireMax:=by
 unfold RetireOK at hk
 rw [←QN_cast] at hk
 revert hk;unfold retireMax;generalize QN 451=q;refine (ask (ad (ad start k) q) _).use ?_;rintro ⟨⟨_,k⟩,q⟩ h;change (k:ℝ)≤q at h;exact_mod_cast h
lemma zone_pool (hk:RetireOK k) (j:Marker) (hj:j∈zone E k):j∈ pool k:=
 (mem_pool ..).mpr (zone_live E k (retire _ hk) _ hj)
lemma last_wick (hk:RetireOK k):last E k=wick k:=by
 apply mark31;rw [hval_wick]
 have e:=last_spec E k (retire _ hk)
 revert e;generalize hval (last E k)=j;generalize markerCount=m
 refine (ask (ad (ad (ad start j) k) m) _).use ?_
 rintro ⟨⟨⟨_,j⟩,k⟩,m⟩ h
 exact (show ∀a b c:ℕ,a+b+1=c→a=c-1-b by intros;omega) j k m h
lemma flipG_entry {I:Obj} [HIdx I] (g:HGL I ℝ) (i j:I):
  hm (flipG g) i j=hm g j i:=by
 refine (askM (ad (ad (ad (ix31 I) g (glImage24 ℝ here2 here1 here)) i ⟨_,prev here2⟩) j ⟨_,prev (prev here2)⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,g⟩,i⟩,j⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 change GL I ℝ at g
 exact congrArg (fun A:Matrix I I ℝ=>A i j) (SPD.val_star g)
lemma fixedOff_hoist (g:Pilot E):FixedOff (zone E k) (hoist E k g):=by
 intro i j h
 rcases h with hi | hj
 · rw [hoist_out E k _ hi,hm_one]
 · rw [←flipG_entry,←hoist_star,hoist_out E k _ hj]
   rw [←hm_one,hm_one_apply,hm_one_apply,eq_comm (a:=i)]
lemma fixedOff_pool (hk:RetireOK k) (g:Pilot E):FixedOff (pool k) (hoist E k g):=
 (fixedOff_hoist E k g).mono (zone_pool E k hk)
lemma turn_iff_flip {I:Obj} [HIdx I] (g:HGL I ℝ):Turn g↔flipG g=g⁻¹:=by
 have e:hm (flipG g)=htrans (hm g):=by apply HMatrix.ext;intro i j;rw[flipG_entry,htrans_apply]
 rw[Turn,←e];exact hm_injective.eq_iff
lemma turn_hoist {g:Pilot E} (h:Turn g):Turn (hoist E k g):=by
 rw [turn_iff_flip,←hoist_star,(turn_iff_flip g).mp h,hoist_inv]
lemma dil_eq_eLine {I:Obj} [HIdx I] (x:(NSA.Arr I ((fixed ℝ)))):
  dil x=eLine ((1/2:(fixed ℝ))•x):=by
 refine (av31 (ad (ix31 I) x (HMatrix.vecImage ℝ here2)) _).use ?_
 rintro ⟨⟨⟨⟨_,I⟩,f⟩,d⟩,x⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 change I→ℝ at x
 change (SPD.diagE (fun i=>x i/2)).gl=(SPD.diagE ((1/2:ℝ)•x)).gl
 congr 2;ext;simp;ring
lemma hoist_dil (x:Lights E):
  hoist E k (dil x)=dil (balance E k x):=by
 rw [dil_eq_eLine,dil_eq_eLine,hoist_eLine,balance_smul]
lemma balance_total (x:Lights E):htotal (balance E k x)=0:=by
 have h:=balance_sum E k x
 revert h;exact (pa31 (ad (bed31 E k) x) _).use fun _ h=>h
abbrev Harbor:=fixed (SPD (Port E))
def arrive (g:Pilot E):Harbor E:=
 (NSA.Lift.map (fun g=>(1:SPD (Port E)).pull (star g)) (cabin E g))
def inlet (g:Pilot E) (x:Lights E):Harbor E:=
 (im (ad (pn31 E g) x (HMatrix.vecImage ℝ constV)) _ ⟨_,constV⟩).pick (fun u=>SPD.flat (star (u.1.2:GL (Port E) ℝ)) u.2)
def cross (x y:Harbor E) (t:(fixed ℝ)):Harbor E:=(NSA.Lift.map₂ (fun η t=>η.1.chord η.2 t) (NSA.Lift.map₂ Prod.mk x y) t)
lemma arrive_dil (g:Pilot E) (x:Lights E):
  arrive E (g*dil x)=inlet E g x:=by
 rw [dil_eq_eLine]
 refine (pa31 (ad (pn31 E g) x) _).use ?_
 rintro ⟨⟨_,g⟩,x⟩
 change GL (Port E) ℝ at g
 change Port E→ℝ at x
 change (1:SPD (Port E)).pull (star (g*(SPD.diagE ((1/2:ℝ)•x)).gl))=SPD.flat (star g) x
 rw [star_mul,star_gl,←flat_zero,flat_shift,add_zero]
lemma inlet_zero (g:Pilot E):inlet E g 0=arrive E g:=by
 refine (pa31 (pn31 E g) _).use ?_;intro;exact flat_zero _
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC SPD MatTrop
open Matrix hiding mul_inv_rev
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env) (k:(fixed ℕ))
lemma exists_pair (x y:Harbor E):
  ∃g d,x=arrive E g∧y=arrive E (g*dil d):=by
 simp_rw [arrive_dil,←inlet_zero]
 choose b d h using (fun x y:SPD (Port E)=>exists_flat_zero x y)
 let c:=ad (ad start x) y
 refine ⟨(im c (Pilot E) (glImage24 ℝ constV (prev (prev (pf31 E))) (prev (prev (pd31 E))))).pick
  (fun u=>star (b u.1.2 u.2)),(im c (Lights E) (HMatrix.vecImage ℝ constV)).pick (fun u=>d u.1.2 u.2),?_⟩
 refine (pa31 c _).use ?_
 rintro ⟨⟨_,x⟩,y⟩
 change SPD (Port E) at x y
 change x=flat (star (star (b x y))) 0∧y=flat (star (star (b x y))) (d x y)
 simpa using h x y
lemma arrive_turn {g f:Pilot E} (h:arrive E g=arrive E f):Turn (g⁻¹*f):=by
 rw [turn_iff_flip]
 revert h
 refine (pa31 (ad (pn31 E g) f (glImage24 ℝ constV (prev (pf31 E)) (prev (pd31 E)))) _).use ?_
 rintro ⟨⟨_,g⟩,f⟩ h
 change GL (Port E) ℝ at g f
 change (1:SPD (Port E)).pull (star g)=(1:SPD (Port E)).pull (star f) at h
 change star (g⁻¹*f)=(g⁻¹*f)⁻¹
 apply_fun SPD.gl at h
 simp only [gl_pull,star_star,gl_one,mul_one] at h
 rw [star_mul,star_inv,mul_inv_rev,inv_inv]
 rw [←mul_right_cancel_iff (a:=star g),inv_mul_cancel_right,
  mul_assoc,h,inv_mul_cancel_left]
lemma arrive_dist (g:Pilot E) (d:Lights E):
  hdist (arrive E g) (arrive E (g*dil d))=hvnorm d:=by
 rw [arrive_dil,←inlet_zero]
 apply (sq_eq_sq₀ (hdist_nonneg ..) (hvnorm_nonneg _)).mp
 rw [hvnorm_sq]
 refine (pa31 (ad (pn31 E g) d) _).use ?_
 rintro ⟨⟨_,g⟩,d⟩
 change GL (Port E) ℝ at g
 change Port E→ℝ at d
 change dist (flat (star g) 0) (flat (star g) d)^2=dotProduct d d
 rw [dist_sq,dsq_flat];simp [dotProduct,sq]
lemma arrive_cross (g:Pilot E) (d:Lights E) (t:(fixed ℝ)):
  cross E (arrive E g) (arrive E (g*dil d)) t=arrive E (g*dil (t•d)):=by
 rw [arrive_dil,arrive_dil,←inlet_zero]
 refine (pa31 (ad (ad (pn31 E g) d) t) _).use ?_
 rintro ⟨⟨⟨_,g⟩,d⟩,t⟩
 change GL (Port E) ℝ at g
 change Port E→ℝ at d
 change ℝ at t
 change chord (flat (star g) 0) (flat (star g) d) t=flat (star g) (t•d)
 rw [chord_flat,smul_zero,zero_add]
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC SPD MatTrop
open Matrix hiding mul_inv_rev
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable (E:Env) (k:(fixed ℕ))
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→m31,AlmostEq→e31,AlmostLE→l31
open scoped Matrix.Norms.Frobenius in
set_option maxHeartbeats 750000 in
lemma fair_of_ns {g:Pilot E} (h:NS (arrive E g)):Fair E g:=by
 have f:NS (hfrob (hm g)^2):=
  h.map' (fun x=>x.mat.trace) (by exact Continuous.matrix_trace SPD.continuous_mat) (by
   refine (pa31 (pn31 E g) _).use ?_
   rintro ⟨_,g⟩
   change GL (Port E) ℝ at g
   change ‖g.val‖^2=((1:SPD (Port E)).pull (star g)).mat.trace
   rw [frob_sq_trace,mat_pull,mat_one,Matrix.mul_one,val_star,transpose_transpose])
 have v:NS (hfrob (hm g⁻¹)^2):=
  h.map' (fun x=>x.gl⁻¹.val.trace) (by
   have k:Continuous fun x:GL (Port E) ℝ=>x⁻¹.val.trace:=by fun_prop
   exact k.comp SPD.continuous_gl) (by
   refine (pa31 (pn31 E g) _).use ?_
   rintro ⟨_,g⟩
   change GL (Port E) ℝ at g
   change ‖g⁻¹.val‖^2=((1:SPD (Port E)).pull (star g)).gl⁻¹.val.trace
   rw [frob_sq_trace,gl_pull,star_star,gl_one,mul_one,mul_inv_rev,
    ←star_inv,Units.val_mul,val_star,trace_mul_comm])
 have sqb {x:fixed ℝ} (p:0≤x) (q:NS (x^2)):Bnd 2 x:=
  Bnd.down (Bnd.plus q.bounded (Grow.refl 1)) p (by nlinarith [sq_nonneg (x-1)])
 obtain ⟨R,b⟩:=(grow_iff_std _).mp (Bnd.plus (sqb (hfrob_nonneg _) f) (sqb (hfrob_nonneg _) v))
 apply ns_of_compact (compact_frame_box R)
 unfold HoldsSet
 revert b
 refine (pa31 (pn31 E g) _).use ?_
 rintro ⟨_,g⟩ b
 change GL (Port E) ℝ at g
 change |‖g.val‖+‖g⁻¹.val‖|≤R at b
 exact ⟨(le_add_of_nonneg_right (norm_nonneg g⁻¹.val)).trans (le_trans (le_abs_self _) b),
  (le_add_of_nonneg_left (norm_nonneg g.val)).trans (le_trans (le_abs_self _) b)⟩
def scout (x:Harbor E):Pilot E:=
 (im (ad start x) _ (glImage24 ℝ constV (prev (pf31 E)) (prev (pd31 E)))).pick
  (fun u=>star ((u.2:SPD (Port E)).exists_pull_one.choose))
lemma scout_spec (x:Harbor E):arrive E (scout E x)=x:=by
 refine (pa31 (ad start x) _).use ?_
 rintro ⟨_,x⟩
 change SPD (Port E) at x
 change (1:SPD (Port E)).pull (star (star x.exists_pull_one.choose))=x
 rw [star_star]
 exact x.exists_pull_one.choose_spec.symm
lemma scout_fair {x:Harbor E} (h:NS x):Fair E (scout E x):=
 fair_of_ns _ (by rwa [scout_spec])
lemma total_light_bound (d:Lights E):
  |htotal d| ≤ std (Fintype.card (Port E):ℝ)*hvnorm d:=by
 refine (pa31 (ad start d (HMatrix.vecImage ℝ constV)) _).use ?_
 rintro ⟨_,d⟩
 change Port E→ℝ at d
 have h:=Grid.entry_le_vnorm d
 change |∑i,d i|≤(Fintype.card (Port E):ℝ)*Grid.vnorm d
 simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
  (Finset.abs_sum_le_sum_abs d Finset.univ).trans (Finset.sum_le_sum fun i _=>h i)
lemma balance_cost (d:Lights E) (h:Growth.Grow (2) (hvnorm d) (1)):
  e31 (Q 99) (hvnorm (balance E k d)^2) (hvnorm d^2):=by
 have:hvnorm (balance E k d)^2=hvnorm d^2+htotal d^2/Q 100:=by
  rw [balance_sq]
  have e:(im (ad start d (HMatrix.vecImage ℝ constV)) (fixed ℝ) ⟨fun _=>ℝ,constV⟩).pick (fun u=>(∑i:Port E,u.2 i:ℝ))=htotal d:=
   (pa31 (ad start d (HMatrix.vecImage ℝ constV)) _).use fun _=>rfl
  rw [e]
 have u:Bnd 2 (htotal d):=(Grow.of_abs_le ((total_light_bound E d).trans (le_abs_self _))).trans
  (Bnd.times (grow_std _) h)
 rw [this]
 unfold e31
 rw [add_sub_cancel_left]
 intro e
 have l:=Grow.mul e (Grow.refl (Q 100))
 rw [one_mul,div_mul_cancel₀ _ (Q_pos _).ne'] at l
 exact Q_gap (by decide:99<100) (l.trans (bsmall (Bnd.power u 2)))
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
def Filament (k:Setup z) (v:(NSA.fixed ℝ)):=0≤v∧v≤k.W.v
variable {v:(NSA.fixed ℝ)} {Z X:k.space.Flag} {C:(NSA.fixed ℝ)}
theorem Filament.width (h:k.Filament v):z.Width v:=
 ⟨h.1,Grow.trans (Grow.of_abs_le (by
   rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
   exact h.2)) k.exp_width.2⟩
def Filament.cutMap (h:k.Filament v):CutMap k.space (z.V v) where
 toFun:=k.source v
 mono:=k.source_mono v
 top:=k.source_top v
 bot:=k.source_bot h.width (h.2.trans k.wle38)
 legal:=k.legal_source.app (legal_auto v)
theorem Filament.cut (h:k.Filament v) (Z t):
 (h.cutMap.map Z).cut t=k.source v (Z.cut t):=rfl
variable [Tight]
theorem Filament.lossMod (h:k.Filament v) {U} (fixed:k.Fixed U) (m:k.f.Mod (k.debt U)):
  k.f.Mod (k.loss v U):=by
 exact B35.bounded k.f.mod_zero ((B35.twoMod k.f).mul m)
  (B35.weaken k.fw38.le (Tight.loss_nonneg fixed h.1 (h.2.trans (by linarith only [k.W.v_pos]))))
  (B35.weaken k.fw38.le (Tight.loss_le fixed h.1 h.2))
theorem Filament.lossTiny (h:k.Filament v) {U} (fixed:k.Fixed U) (m:k.W.Tiny (k.debt U)):
  k.W.Tiny (k.loss v U):=by
 have p:k.W.Tiny (max (0-(k.loss v U).val) 0):=Tight.loss_nonneg fixed h.1 (h.2.trans (by linarith only [k.W.v_pos]))
 have q:k.W.Tiny (max ((k.loss v U).val-2*(k.debt U).val) 0):=Tight.loss_le fixed h.1 h.2
 have r:=m.mul_mod (B35.twoMod k.W)
 rw [mul_comm] at r
 refine Grow.trans_much (Grow.of_abs_le ?_) (p.add (q.add r.abs))
 apply le_trans _ (le_abs_self _)
 apply abs_le.mpr
 constructor<;>linarith only [le_max_left (0-(k.loss v U).val) 0,le_max_right (0-(k.loss v U).val) 0,
  le_max_left ((k.loss v U).val-2*(k.debt U).val) 0,le_max_right ((k.loss v U).val-2*(k.debt U).val) 0,
  abs_nonneg (2*(k.debt U).val),le_abs_self (2*(k.debt U).val)]
theorem Filament.mod_degree (h:k.Filament v) {U} (u:k.Clean C U):
  k.W.Mod ((z.sec v).d (k.source v U)):=by
 have a:=Tight.source_lower u.toRegular h.1 (h.2.trans (by linarith only [k.W.v_pos]))
 have m:=u.mod_height
 rw [mul_div_assoc] at a
 have b:=B35.down (B35.selfMod k.W) h.1 h.2
 exact B35.bounded ((b.mul (m.mono k.fw38.le)).sub ((u.small.mul
  (h.lossMod u.fixed u.mod_debt)).mono k.fw38.le)) k.W.mod_zero a
  (B35.le (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (z.sec_upper (k.source v U))))
def LongSpan (k:Setup z) (v:(NSA.fixed ℝ)):=k.Filament v∧k.W.v≤2*v
namespace LongSpan
variable (h:k.LongSpan v)
include h
omit h [Tight] in
private lemma vol63 {G:Scale} {x:fixed ℝ} (a:G.Mod x) (p:1≤x):
  G.res G.v⁻¹≤ G.res x:=by
 have q:1≤G.v:=one_le_two.trans G.two_le
 have m:G.Mod G.v⁻¹:=B35.down G.mod_one (inv_pos.mpr G.v_pos).le (inv_le_one_of_one_le₀ q)
 exact B35.res m a ((inv_le_one_of_one_le₀ q).trans p)
omit [Tight] in
theorem unit:(z.V v).volumeUnit=z.G.res v:=by
 have d:=z.dim_V h.1.width
 have m:=(B35.down (B35.selfMod k.W) h.1.1 h.1.2).mono k.wg38
 have p:1≤v:=by linarith only [h.2,k.W.two_le]
 exact (Obj.volumeUnit_eq _ ((vol63 m p).trans d.ge)).trans d
omit [Tight] in
private lemma vinv63:k.f.Tiny v⁻¹:=by
 apply B35.bigInv
 intro a
 have a':k.f.Mod v:=a
 exact (Scale.lt_def.mp k.fw38) (B35.down ((B35.twoMod k.f).mul a') k.W.v_pos.le h.2)
omit [Tight] in
private lemma inv63:k.f.Tiny (z.G.res v).val⁻¹:=by
 apply B35.bigInv
 intro a
 have m:=(B35.down (B35.selfMod k.W) h.1.1 h.1.2).mono k.wg38
 have b:k.f.Mod v:=B35.approx ((Scale.Tiny.mono (Scale.res_approx m) (k.ft37.trans k.tg37))) a
 exact (Scale.lt_def.mp k.fw38) (B35.down ((B35.twoMod k.f).mul b) k.W.v_pos.le h.2)
omit [Tight] in
private lemma pos63:0<(z.G.res v).val:=by
 rw [←h.unit]
 exact D37.positive38 (z.V v).volumeUnit_pos
theorem upper {U} (u:k.Fixed U):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) ((k.source v U).dim/(z.V v).volumeUnit) (U.dim/k.space.volumeUnit)):=by
 rw [h.unit,k.unit_space]
 apply (C38.pass (k.ft37.trans k.tg37)).mpr
 have l:=Tight.loss_nonneg u h.1.1 (h.1.2.trans (by linarith only [k.W.v_pos]))
 rw [k.loss_eq h.1.width U,Scale.R.val_sub,Scale.R.val_mul] at l
 have p:=D37.frac (B35.weaken k.fw38.le l) h.inv63.mod h.pos63
 rw [zero_div,sub_div,mul_div_cancel_left₀ _ h.pos63.ne'] at p
 exact B35.move p (by rw [Scale.R.val_div];apply le_of_eq;abel)
theorem dim {U} (u:k.Fixed U) (m:k.f.Mod (k.debt U)):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res k.f.v) ((k.source v U).dim/(z.V v).volumeUnit) (U.dim/k.space.volumeUnit)):=by
 rw [h.unit,k.unit_space]
 apply (C38.same (k.ft37.trans k.tg37)).mpr
 have b:=h.1.lossMod u m
 rw [k.loss_eq h.1.width U,Scale.R.val_sub,Scale.R.val_mul] at b
 have q:=h.inv63.mul_mod b.neg
 rw [neg_sub,mul_comm,←div_eq_mul_inv,sub_div,mul_div_cancel_left₀ _ h.pos63.ne'] at q
 exact q
theorem leak {U V} (u:k.Fixed U) (v':k.Fixed V) (m:k.f.Mod (k.debt V)):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) ((k.source v U).leak (k.source v V)/(z.V v).volumeUnit) (U.leak V/k.space.volumeUnit)):=by
 have l:k.source v U⊔k.source v V≤k.source v (U⊔V):=
  sup_le (k.source_mono v le_sup_left) (k.source_mono v le_sup_right)
 have a:=div_le_div_of_nonneg_right (Sub.dim_mono l) (z.V v).volumeUnit_pos.le
 rw [Sub.leak_eq,Sub.leak_eq,sub_div,sub_div]
 apply (C38.pass (k.ft37.trans k.tg37)).mpr
 have p:=(C38.pass (k.ft37.trans k.tg37)).mp (h.upper (u.sup v'))
 have q:=(C38.same (k.ft37.trans k.tg37)).mp (h.dim v' m)
 rw [Scale.R.val_sub,Scale.R.val_sub]
 exact B35.combine (B35.seq (B35.le (Scale.R.val_le.mpr a)) p) (B35.right le_rfl q)
  (by apply le_of_eq;abel)
theorem degree {U} (u:k.Clean C U):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) (k.globalSec.d U/z.G.res k.len) ((z.sec v).d (k.source v U)/z.G.res v)):=by
 have bound:=h.1
 have pos:0<v:=by linarith only [h.2,k.W.v_pos]
 have f:=k.ft37.trans k.tg37
 have l:=Tight.source_lower u.toRegular h.1.1 (h.1.2.trans (by linarith only [k.W.v_pos]))
 have d:=D37.frac (B35.weaken k.fw38.le l) h.vinv63.mod pos
 rw [mul_div_assoc,sub_div,mul_div_cancel_left₀ _ pos.ne'] at d
 have p:=h.vinv63.mul_mod (u.small.mul (h.1.lossMod u.fixed u.mod_debt))
 rw [mul_comm,←div_eq_mul_inv] at p
 have m:=(B35.down (B35.selfMod k.W) h.1.1 h.1.2).mono k.wg38
 open Foam.Matches in
  apply (((of_val _ _).div (of_res _ _ (k.lm37.mono k.tg37)) (k.fl37.mod.mono f)).iff_ale
   ((of_val _ _).div (of_res _ _ m) (h.vinv63.mod.mono f)) (of_res _ _ (Scale.le_def.mp f))).mpr
 exact B35.seq (B35.bound p (by rw [sub_sub_cancel])) d
theorem tr (u:k.CleanFlag C Z):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res k.f.v) ((h.1.cutMap.map Z).tr/z.G.res v) (Z.ntr)):=by
 rw [←h.unit,←Flag.ntr_eq]
 exact Flag.SameDistribution.ntr
  ⟨k.ft37.trans k.tg37,u.fits.map _,u.fits,fun t=>h.dim (u.cut t).fixed (u.cut t).mod_debt⟩
private theorem overBound (u:k.FixedFlag Z) (b:k.FixedFlag X)
   (m: ∀t,k.f.Mod (k.debt (X.cut t))):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) ((h.1.cutMap.map Z).over (h.1.cutMap.map X)/(z.V v).volumeUnit) (Z.over X/k.space.volumeUnit)):=by
 rw [Flag.over_layer,Flag.over_layer,←Piece.integral_div,←Piece.integral_div]
 apply Piece.Layer.both
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.div_val,Flag.overDensity_val]
 by_cases e:k.f.Mod t
 · right
   exact ⟨h.leak (u.cut t) (b.cut t) (m t),C38.rise (k.ft37.trans k.tg37) e⟩
 · left
   rw [(u.fits.map _).far e,(b.fits.map _).far e,u.fits.far e,b.fits.far e]
   simp
theorem nowe (u:k.FixedFlag Z) (b:k.FixedFlag X)
  (m: ∀t,k.f.Mod (k.debt (X.cut t))) (a:z.G.R) (ma:k.f.Mod a):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) ((h.1.cutMap.map Z).nowe (h.1.cutMap.map X) a) (Z.nowe X a)):=by
 rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,←CutMap.map_shift]
 exact h.overBound ⟨u.fits.shift ma,fun _=>by rw [Flag.cut_shift];exact u.cut _⟩ b m
theorem d_sq (u:k.CleanFlag C Z) (b:k.FixedFlag X)
   (m: ∀t,k.f.Mod (k.debt (X.cut t))):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) ((h.1.cutMap.map Z).d (h.1.cutMap.map X)^2/z.G.res v) (Z.nd X^2)):=by
 rw [←h.unit,←Flag.nd_sq]
 nth_rw 1 [←one_mul ((h.1.cutMap.map Z).nd _^2)]
 rw [←one_mul (Z.nd X^2)]
 apply Flag.nd_sq_le_approx (k.ft37.trans k.tg37) (u.fits.map _) (b.fits.map _) zero_le_one zero_le_one
 · intro t mt _
   rw [one_mul,one_mul]
   exact h.nowe u.fixed b m t mt
 · intro t mt _
   rw [one_mul,one_mul]
   exact h.nowe b u.fixed (fun t=>(u.cut t).mod_debt) t mt
open Square.Curve.Bundle in
theorem height (u:k.CleanFlag C Z):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) (-(z.sec v).dg (h.1.cutMap.map Z)/z.G.res v) (k.height Z)):=by
 unfold Setup.height
 rw [neg_div,neg_div]
 unfold Bundle.dg
 rw [Flag.lift_layer _ _ ((z.sec v).ld38 _),Flag.lift_layer _ _ (k.globalSec.ld38 _),
   ←Piece.integral_div,←Piece.integral_div,←Piece.integral_neg,←Piece.integral_neg]
 apply Piece.Layer.both
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.neg_val,Piece.div_val,Flag.density_val]
 by_cases e:k.f.Mod t
 · right;refine ⟨?_,C38.rise (k.ft37.trans k.tg37) e⟩
   rw [h.1.cut,Flag.cut_zero,Flag.cut_zero]
   split
   · rw [d_top,d_top,k.globalSec_vol,z.sec_vol,sub_zero,sub_zero]
     apply (C38.pass (k.ft37.trans k.tg37)).mpr
     rw [Scale.R.val_neg,Scale.R.val_neg]
     exact B35.move ((C38.pass (k.ft37.trans k.tg37)).mp (h.degree (u.cut t))) (by rw [neg_sub_neg])
   · rw [d_bot,d_bot,sub_zero,sub_zero]
     apply (C38.pass (k.ft37.trans k.tg37)).mpr
     rw [Scale.R.val_neg,Scale.R.val_neg]
     exact B35.move ((C38.pass (k.ft37.trans k.tg37)).mp (h.degree (u.cut t))) (by rw [neg_sub_neg])
 · left
   rw [(u.fits.map _).far e,u.fits.far e]
   simp
end LongSpan
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Chip
open Set Filter Spectrum MeasureTheory Momentum
open NumberField
variable {S:Scene}
def tapBill (F:Frame S) (A:Book F.M) (p:Pair F.M):ℝ:=
 ∫k,max 0 (p.profile k-A.profile k) ∂Λ F.M
def splitBill (F:Frame S) (A:Book F.M) (s:Split F.M):ℝ:=
 ∫k,max 0 (min (s.B.profile k) (s.lo.profile k)-A.profile k) ∂Λ F.M
structure TapGood (F:Frame S) (A:Book F.M) (p:Pair F.M):Prop where
 site:p.site∈A.sites
 low:p.score<A.row.score
def SplitSites (F:Frame S) (A:Book F.M) (s:Split F.M):Prop:=
 s.lo.site∈A.sites∨
  s.B.sites=A.sites∨
  ∃a b c:ℝ,a<b∧b<c∧
   A.sites={Scene.xy b 0}∧
   s.B.sites={Scene.xy b 0,Scene.xy a 0}∧
   s.lo.site=Scene.xy c 0
structure SplitGood (F:Frame S) (A:Book F.M) (s:Split F.M):Prop where
 fits:A.Fits s.B
 low:s.lo.score<A.row.score
 sites:SplitSites F A s
 bounded: ∃C:ℝ,∀k,min (s.B.profile k) (s.lo.profile k)-A.profile k≤C
def AtMost (x:ℕ→ℝ) (b:ℝ):Prop:=
 ∀ε:ℝ,0<ε→ ∀ᶠ n in atTop,x n≤b+ ε
variable {R K α L:Type} [Field K] [NormedField L]
inductive Free (c:Config S K α) (t:Extras S R L α) (n:ℕ):
  Signal R L α→Pair S.Site→Prop
 | weaken {z p}:Has t n z p→Free c t n z p
 | held {p:Pair S.Site} {f:α→L}:
   c.Holds p.site f→(∀a,‖f a‖ ≤Real.exp (-p.score))→Free c t n (ofFun f) p
 | sub {z w p}:Has t n z p→Has t n w p→Free c t n (z-w) p
 | mul {z w x a b}:
   Has t n z ⟨x,a⟩→Has t n w ⟨x,b⟩→Free c t n (z*w) ⟨x,a+b⟩
 | bridge {z x y a b u d}:
   Has t n z ⟨S.core x,a⟩→Has t n z ⟨S.core y,b⟩→
   u∈Ioo (0:ℝ) 1→d<(1-u)*a+u*b→
   Free c t n z ⟨S.core ((1-u)*x+u*y),d⟩
 | root {z x a b} (k:ℕ) (hk:0<k):
   Has t n z ⟨x,b⟩→Has t n (z^k) ⟨x,k*a⟩→Free c t n z ⟨x,a⟩
structure Engine (S:Scene) (R:Type) (v:K →+* L) where
 cost {α:Type} [Finite α] [Nonempty α]
  (c:Config S K α) (t:Extras S R L α):EReal
 prod {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {β:Type} [Finite β] [Nonempty β]
  {d:Config S K β} (hd:d.Good) {w}
  (h:Disjoint (used t) (used w))
  (f g:ℝ) (hf:cost c t=f) (hg:cost d w=g):
  cost (c.prod d) (t.map (Extra.pull Prod.fst)+w.map (Extra.pull Prod.snd))= ↑(f+g)
 pull {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {β:Type} [Finite β] [Nonempty β] (e:β≃α):
  cost (Config.pull e c) (t.map (Extra.pull e))=cost c t
 mono {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {d} (hd:Config.Good d):
  cost c t≤cost (c+d) t
 mono_tap {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  (z p):cost c t≤cost c (t+{.tap z p})
 mono_split {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  (r z s) (hr:r∉used t) (hz:r∉vars z):
  cost c t≤cost c (t+{.split r z s})
 free {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {x:S.Site} {B:Type} {f:α→B} (h:c.Holds x f):
  cost (c+Config.record x f) t=cost c t
 convex {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {d e:Config S K α} (hd:d.Good) (he:e.Good) {w u}
  {x:ℝ} (hx:x∈Icc 0 1)
  (h:Config.Mix x c d e) (h':Mix x t w u)
  (f g:ℝ) (hf:cost c t=f) (hg:cost d w=g):
  cost e u≤ ↑((1-x)*f+x*g)
 move {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {x y:S.Site} {d} (h:Scene.Step x y d) {B:Type} (f:α→B):
  cost (c+Config.record y f) t≤cost (c+Config.record x f) t+ ↑(d*Config.rangeLog f)
 copy {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  (F:Frame S) {s r:Finset F.M} (hs:s.Nonempty) (hr:s⊆r)
  {B:Type} {f:α→B} (h: ∀x∈s,c.Holds (F.site x) f):
  cost (c+ ∑x∈r,Config.record (F.site x) f) t≤
    cost c t+ ↑((gwidth r-gwidth s)*Config.rangeLog f)
 mask_zero {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  (b f x):
  cost (c+Config.mask b f x 0) t=cost (c+Config.record (S.core x) f) t
 bit {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  (z:α→Bool) (b:Band) (x d:ℝ) (hd:0<d):
  cost (c+Config.record (S.core (x+d)) z) t≤
    cost (c+Config.mask b (fun i=>if z i then 1 else 0) x d) t+
     ↑(2*d*Real.log ((2*b.a+b.b)/(b.a+b.b)))
 sensor {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {m:Sensor K α} (hm:0< m.size) (r:R) (hr:r∉used t):
  cost (c+Config.sensor m) t=
    cost c (t+{.split r (reading v m) (fun _=>sensorSplit S hm)})
 free_sensor {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {m:Sensor K α} (hm:0< m.size)
  (z:Signal R L α)
  (h: ∀ᶠ n in atTop,Has t n z (minus S m)∧Has t n (reading v m-z) (plus S m)):
  cost (c+Config.sensor m) t=cost c t
 free_tap {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {z} {p:ℕ→Pair S.Site} (h: ∀ᶠ n in atTop,Free c t n z (p n)):
  cost c (t+{.tap z p})=cost c t
 tap {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  {z} (F:Frame S) (A:ℕ→Book F.M) (p:ℕ→Pair F.M)
  (h: ∀ᶠ n in atTop,TapGood F (A n) (p n)∧HasBook t n z ((A n).map F.site))
  (b:ℝ) (hb:AtMost (fun n=>tapBill F (A n) (p n)) b):
  cost c (t+{.tap z (fun n=>(p n).map F.site)})≤cost c t+b
 split {α:Type} [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Good) {t}
  (r z) (hr:r∉used t) (hz:r∉vars z)
  (F:Frame S) (A:ℕ→Book F.M) (s:ℕ→Split F.M)
  (h: ∀ᶠ n in atTop,SplitGood F (A n) (s n)∧HasBook t n z ((A n).map F.site))
  (hb:AtMost (fun n=>splitBill F (A n) (s n)) 0):
  cost c (t+{.split r z (fun n=>(s n).map F.site)})=cost c t
end OAI.NumberTheory.RankCircuits.Chip
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Chip
variable {S:Scene} {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
def Agree (C:Config.Costs S K) (v:FinEmb K p):Prop:=
 ∀(R:Type) [Infinite R],∃(I:Type 1) (eng:I→Engine S R v) (E:Mean I),
  ∀{α:Type} [Finite α] [Nonempty α] (c:Config S K α),c.Valid→
  ∃f:I→ℝ,(∀i,(eng i).cost c 0=f i)∧
   Mean.Bounded f∧C.cost (.fin ⟨p,v⟩) c=E.avg f
end OAI.NumberTheory.RankCircuits.Chip
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
abbrev Line (X:Type):=ℕ→Pair X
abbrev Shape (X:Type):=ℕ→Split X
abbrev Aux (S:Scene) (L:Type):=ℕ⊕L⊕Shape S.Site
abbrev Row (S:Scene) (L:Type):=ℕ⊕Aux S L
abbrev rows (S:Scene) (L:Type):Set (Row S L):=range Sum.inl
abbrev Sig (S:Scene) (L α:Type) [Field L]:=Signal (Row S L) L α
abbrev Tape (S:Scene) (L α:Type) [Field L]:=Extras S (Row S L) L α
lemma rows_infinite (S:Scene) (L:Type):(rows S L).Infinite:=
 infinite_range_of_injective Sum.inl_injective
variable {α β:Type}
open Cardinal
section
variable [Finite α]
def key:Sig S L α×Shape S.Site ↪ Aux S L:=
 Classical.choice (show #(Sig S L α×Shape S.Site)≤ #(Aux S L) by
  have h:=aleph0_le_mk (Aux S L)
  have hl: #L≤ #(Aux S L):=
    ⟨⟨Sum.inr∘Sum.inl,Sum.inr_injective.comp Sum.inl_injective⟩⟩
  have hs: #(Shape S.Site)≤ #(Aux S L):=
    ⟨⟨Sum.inr∘Sum.inr,Sum.inr_injective.comp Sum.inr_injective⟩⟩
  rw [mk_prod,lift_id,lift_id]
  refine mul_le_of_le h (MvPolynomial.cardinalMk_le_max.trans ?_) hs
  refine sup_le (sup_le ?_ ?_) h
  · rw [mk_arrow,lift_id,lift_id]
    refine (power_le_power_right hl).trans ?_
    cases nonempty_fintype α
    rw [mk_fintype α,power_natCast]
    exact power_nat_le h
  · rw [Row,mk_sum,lift_id,lift_id,mk_nat]
    exact add_le_of_le h h le_rfl)
def name (z:Sig S L α) (s:Shape S.Site):Row S L:= .inr (key (z,s))
lemma not_rows (z:Sig S L α) (s):name z s∉rows S L:=by simp [name,rows]
lemma name_inj {z w:Sig S L α} {s t} (h:name z s=name w t):z=w∧s=t:=
 Prod.mk.inj (key.injective (Sum.inr.inj h))
end
variable {t u:Tape S L α} {z w:Sig S L α} {D:Set (Row S L)}
lemma vars_ofFun (f:α→L):vars (ofFun f:Sig S L α)= ∅:=by
 simp [vars,ofFun]
lemma vars_var [Nonempty α] (r):vars (variableAt r:Sig S L α)={r}:=by
 simp [vars,variableAt,MvPolynomial.vars_X]
lemma vars_sub (hz:vars z⊆D) (hw:vars w⊆D):vars (z-w)⊆D:=
 fun _ h=>(Finset.mem_union.mp (MvPolynomial.vars_sub_subset z h)).elim (fun h=>hz h) (fun h=>hw h)
lemma vars_mul (hz:vars z⊆D) (hw:vars w⊆D):vars (z*w)⊆D:=
 fun _ h=>(Finset.mem_union.mp (MvPolynomial.vars_mul z w h)).elim (fun h=>hz h) (fun h=>hw h)
lemma used_zero:used (0:Tape S L α)= ∅:=by simp [used]
lemma used_single (e:Extra S (Row S L) L α):used {e}=e.vars:=by simp [used]
lemma used_add (t u:Tape S L α):used (t+u)=used t∪used u:=by
 ext;simp [used,or_and_right,exists_or]
lemma has_used [Nonempty α] {n p} (h:Has t n z p):vars z⊆used t:=by
 obtain ⟨e,he,h⟩:=h
 refine subset_trans (b:=e.vars) ?_ (fun _ m=>Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,m⟩⟩)
 cases e with
 | tap=>exact h.1 ▸ subset_rfl
 | split=>
  rcases h with ⟨rfl,-⟩ | ⟨rfl,-⟩
  · simp [vars_var,Extra.vars]
  · exact vars_sub (subset_insert ..) (by simp [vars_var,Extra.vars])
variable {K:Type} [Field K]
lemma free_used [Nonempty α] {c:Config S K α} {n p} (h:Free c t n z p):
  vars z⊆used t:=by
 cases h with
 | weaken h | bridge h | root _ _ h=>exact has_used h
 | held=>simp [vars_ofFun]
 | sub h g=>exact vars_sub (has_used h) (has_used g)
 | mul h g=>exact vars_mul (has_used h) (has_used g)
def Lit (z:Sig S L α) (p:Line S.Site) (t:Tape S L α):=
 ∀ᶠ n in atTop,Has t n z (p n)
variable {p q:Line S.Site}
lemma Lit.mono (h:Lit z p t) (hu:t≤u):Lit z p u:=
 Eventually.mono h fun _ ⟨e,he,h⟩=>⟨e,Multiset.mem_of_le hu he,h⟩
lemma fits_refl {X:Type} (p:Pair X):p.Fits p:=⟨rfl,le_rfl⟩
lemma fits_trans {X:Type} {a b c:Pair X} (h:a.Fits b) (g:b.Fits c):a.Fits c:=
 ⟨h.1.trans g.1,h.2.trans g.2⟩
lemma has_weaken {n a b} (h:Has t n z a) (g:b.Fits a):Has t n z b:=by
 obtain ⟨e,he,h⟩:=h
 refine ⟨e,he,?_⟩
 cases e with
 | tap=>exact ⟨h.1,fits_trans g h.2⟩
 | split=>
  rcases h with ⟨r,p,hp,h⟩ | ⟨r,h⟩
  · exact Or.inl ⟨r,p,hp,fits_trans g h⟩
  · exact Or.inr ⟨r,fits_trans g h⟩
lemma Lit.weaken (h:Lit z p t) (g: ∀ᶠ n in atTop,(q n).Fits (p n)):Lit z q t:=
 Eventually.mp h (g.mono fun _ h g=>has_weaken g h)
lemma lit_mem (h:Extra.tap z p∈t):Lit z p t:=
 Eventually.of_forall fun _=>⟨_,h,rfl,fits_refl _⟩
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α:Type} [Field K] {v:K →+* L}
def Physical (u:Tape S L α):=used u⊆rows S L
structure Base (S:Scene) (K L α:Type) [Field K] [NormedField L] where
 c:Config S K α
 good:c.Good
 tape:Tape S L α
 physical:Physical tape
structure World (S:Scene) (v:K →+* L) (α:Type) extends Base S K L α where
 eng:Engine S (Row S L) v
namespace World
variable [Finite α] (W:World S v α)
structure Ok (u:Tape S L α):Prop where
 seed:W.tape≤u
 keeps:used u∩rows S L⊆used W.tape
 designated {z s}:name z s∈used u→Extra.split (name z s) z s∈u
lemma ok:W.Ok W.tape:=
 ⟨le_rfl,inter_subset_left,fun h=>(not_rows _ _ (W.physical h)).elim⟩
variable [Nonempty α]
def Bound (D:Base S K L α) (t:Tape S L α) (b:ℝ):=
 W.eng.cost D.c (t+D.tape)≤W.eng.cost W.c t+b
def Can (b:ℝ) (P:Tape S L α→Prop):=
 ∀ ⦃D t r⦄,W.Ok t→
  (∀u,t≤u→W.Ok u→P u→W.Bound D u r)→W.Bound D t (r+b)
variable {W} {t u:Tape S L α} {P Q:Tape S L α→Prop}
 {a b:ℝ} {D:Base S K L α}
lemma Can.apply (h:W.Can 0 P) (ht:W.Ok t)
  (g: ∀u,t≤u→W.Ok u→P u→W.Bound D u a):W.Bound D t a:=by
 simpa using h ht g
lemma can_close (h: ∀r>a,W.Can r P):W.Can a P:=by
 intro D t r ht g
 let C:=W.eng.cost W.c t
 have htend:Tendsto (fun x:ℝ=>C+ ↑(r+x)) (𝓝[>] a) (𝓝 (C+ ↑(r+a))):=
  (EReal.continuousAt_add (p:=(C,↑(r+a))) (by simp) (.inr (EReal.coe_ne_top _))).tendsto.comp
   (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))))
 exact ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun x hx=>h x hx ht g)
lemma Can.weaken (h:W.Can a P) (hab:a≤b):W.Can b P:=
 fun _ _ _ ht g=>le_trans (h ht g) (by gcongr)
lemma Can.map (h:W.Can a P) (g: ∀u,P u→Q u):W.Can a Q:=
 fun _ _ _ ht f=>h ht fun u le ok hu=>f u le ok (g u hu)
lemma Can.pair (h:W.Can a P) (g:W.Can b Q) (m:Monotone P):
  W.Can (a+b) (fun u=>P u∧Q u):=by
 intro D t r ht f
 rw [add_comm a,←add_assoc]
 exact h ht fun _ le ok hu=>g ok fun u le' ok' hu'=>f u (le.trans le') ok' ⟨m le' hu,hu'⟩
lemma can_of (h: ∀u,W.Ok u→P u):W.Can 0 P:=by
 intro D t r ht f
 rw [add_zero]
 exact f t le_rfl ht (h t ht)
lemma Bound.step (g:W.Bound D u a)
  (mono:W.eng.cost D.c (t+D.tape)≤W.eng.cost D.c (u+D.tape))
  (inc:W.eng.cost W.c u≤W.eng.cost W.c t+b):
  W.Bound D t (a+b):=by
 rw [Bound,add_comm a b,EReal.coe_add,←add_assoc]
 exact mono.trans (le_trans g (by gcongr))
variable {z w:Sig S L α} {p q:Line S.Site} {s:Shape S.Site}
omit [Nonempty α] in
lemma Ok.tap (ht:W.Ok t) (hz:vars z⊆used t):W.Ok (t+{.tap z p}):=by
 have hu:used (t+{.tap z p})=used t:=by
  rw [used_add,used_single,Extra.vars,union_eq_left.mpr hz]
 exact ⟨ht.seed.trans le_self_add,by rw [hu];exact ht.keeps,
  fun h=>Multiset.mem_add.mpr (.inl (ht.designated (hu ▸ h)))⟩
omit [Nonempty α] in
lemma Ok.split (ht:W.Ok t) (hz:vars z⊆used t):
   W.Ok (t+{.split (name z s) z s}):=by
 have hu:used (t+{.split (name z s) z s})=insert (name z s) (used t):=by
   rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr hz]
 refine ⟨ht.seed.trans le_self_add,?_,?_⟩
 · rw [hu]
   rintro r ⟨(rfl | hr),h⟩
   · exact (not_rows _ _ h).elim
   · exact ht.keeps ⟨hr,h⟩
 · intro w s' h
   rw [hu] at h
   rcases h with h | h
   · obtain ⟨rfl,rfl⟩:=name_inj h
     simp
   · exact Multiset.mem_add.mpr (.inl (ht.designated h))
lemma Can.tap (h:W.Can 0 P)
  (step: ∀u,P u→vars z⊆used u∧
   W.eng.cost W.c (u+{.tap z p})≤W.eng.cost W.c u+b):
  W.Can b (Lit z p):=by
 intro D t r ht f
 refine h.apply ht ?_
 intro u le ok hu
 obtain ⟨hz,g⟩:=step u hu
 refine Bound.step (f _ (le.trans le_self_add) (ok.tap hz) (lit_mem (by simp))) ?_ g
 rw [add_right_comm u _ D.tape]
 exact W.eng.mono_tap D.good z p
def Exposes (W:World S v α) (r) (z:Sig S L α) (s):=
 W.Can 0 (fun t=>Extra.split r z s∈t)
lemma Can.split (h:W.Can 0 P)
   (step: ∀u,P u→vars z⊆used u∧
    ∀r,r∉used u→W.eng.cost W.c (u+{.split r z s})=W.eng.cost W.c u):
   W.Exposes (name z s) z s:=by
 intro D t b ht f
 refine h.apply ht ?_
 intro u le ok hu
 obtain ⟨hz,g⟩:=step u hu
 by_cases hr:name z s∈used u
 · rw [add_zero];exact f u le ok (ok.designated hr)
 refine Bound.step (f _ (le.trans le_self_add) (ok.split (s:=s) hz) (by simp)) ?_ (by simp [g _ hr])
 rw [add_right_comm u _ D.tape]
 apply W.eng.mono_split D.good _ _ _ _ (fun x=>hr (hz x))
 rw [used_add]
 exact not_or.mpr ⟨hr,fun x=>not_rows _ _ (D.physical x)⟩
lemma exposes_mem {r} (h:Extra.split r z s∈W.tape):W.Exposes r z s:=
 can_of fun _ ok=>Multiset.mem_of_le ok.seed h
lemma Can.finish (h:W.Can b P) {d:Config S K α} {t} (gd:d.Good) (pt:Physical t)
  (free: ∀u,W.Ok u→P u→W.eng.cost d (u+t)=W.eng.cost W.c u):
  W.eng.cost d (W.tape+t)≤W.eng.cost W.c W.tape+b:=by
 change W.Bound ⟨d,gd,t,pt⟩ W.tape b
 rw [←zero_add b]
 refine h W.ok ?_
 intro u _ ok hu
 simpa [Bound] using (free u ok hu).le
lemma Can.install_tap (h:W.Can b (Lit z p)) (phys:vars z⊆rows S L):
  W.eng.cost W.c (W.tape+{.tap z p})≤W.eng.cost W.c W.tape+b:=
 h.finish W.good (by rwa [Physical,used_single,Extra.vars]) fun _ _ lit=>
  W.eng.free_tap W.good (Eventually.mono lit fun _=>Free.weaken)
structure Ready (W:World S v α) (z:Sig S L α) (s:Shape S.Site):Prop where
 get: ∃r,W.Exposes r z s
 install:vars z⊆used W.tape→ ∀r∈rows S L,r∉used W.tape→
  W.eng.cost W.c (W.tape+{.split r z s})=W.eng.cost W.c W.tape
lemma Can.ready (h:W.Can 0 P)
   (step: ∀u,P u→vars z⊆used u∧
    ∀r,r∉used u→W.eng.cost W.c (u+{.split r z s})=W.eng.cost W.c u):
   W.Ready z s:=by
 refine ⟨⟨_,h.split step⟩,fun phys r row fresh=>le_antisymm ?_
   (W.eng.mono_split W.good _ _ _ fresh (fun x=>fresh (phys x)))⟩
 rw [←add_zero (W.eng.cost _ W.tape),←EReal.coe_zero]
 apply h.finish W.good
 · rw [Physical,used_single,Extra.vars]
   exact insert_subset row (phys.trans W.physical)
 · exact fun u ok hu=>(step u hu).2 r (fun x=>fresh (ok.keeps ⟨x,row⟩))
def Tap (W:World S v α) (z:Sig S L α) (p:Line S.Site):=
 W.Can 0 (Lit z p)
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α β γ:Type} [Field K] {v:K →+* L} {z w:Sig S L α}
 {t u:Tape S L α} {f:β→α} {g:γ→β}
def copy (f:β→α) (t:Tape S L α):Tape S L β:=t.map (Extra.pull f)
lemma used_mono (h:t≤u):used t⊆used u:=
 iUnion_mono fun _=>iUnion_mono' fun hx=>⟨Multiset.mem_of_le h hx,subset_rfl⟩
lemma used_fin (t:Tape S L α):(used t).Finite:=
 (t.finite_toSet).biUnion fun e _=>by
  cases e with
  | tap z=>exact z.vars.finite_toSet
  | split r z=>exact z.vars.finite_toSet.insert _
lemma sig_id (z:Sig S L α):signalPull id z=z:=MvPolynomial.map_id z
lemma sig_comp (f:β→α) (g:γ→β) (z:Sig S L α):
  signalPull g (signalPull f z)=signalPull (f∘g) z:=by
 rw [signalPull,signalPull,MvPolynomial.map_map]
 rfl
lemma sig_vars (hf:Function.Surjective f) (z:Sig S L α):vars (signalPull f z)=vars z:=by
 rw [vars,vars,signalPull,MvPolynomial.vars_map_of_injective]
 intro a b h
 exact funext fun i=>by obtain ⟨j,rfl⟩:=hf i;exact congrFun h j
lemma sig_leaf (f:β→α) (a:α→L):
 signalPull f (ofFun a:Sig S L α)=ofFun (a∘f):=MvPolynomial.map_C _ _
lemma sig_var (f:β→α) (r:Row S L):
 signalPull f (variableAt r:Sig S L α)=variableAt r:=MvPolynomial.map_X _ _
lemma copy_id (t:Tape S L α):copy id t=t:=by
 unfold copy
 rw [show Extra.pull (S:=S) (R:=Row S L) (L:=L) (id:α→α)=id from
  funext fun e=>by cases e<;> simp [Extra.pull,sig_id],Multiset.map_id]
lemma copy_comp (f:β→α) (g:γ→β) (t:Tape S L α):
  copy g (copy f t)=copy (f∘g) t:=by
 unfold copy
 rw [Multiset.map_map]
 congr 1
 funext e
 cases e<;> simp [Extra.pull,sig_comp]
lemma copy_mono (f:β→α) (h:t≤u):copy f t≤copy f u:=Multiset.map_le_map h
lemma copy_zero (f:β→α):copy f (0:Tape S L α)=0:=by simp [copy]
lemma copy_add (f:β→α) (t u:Tape S L α):
 copy f (t+u)=copy f t+copy f u:=by simp [copy]
lemma copy_single (f:β→α) (e:Extra S (Row S L) L α):
 copy f {e}={e.pull f}:=by simp [copy]
lemma used_copy (hf:Function.Surjective f) (t:Tape S L α):used (copy f t)=used t:=by
 have eq (e:Extra S (Row S L) L α):(e.pull f).vars=e.vars:=by
  cases e<;> simp [Extra.pull,Extra.vars,sig_vars hf]
 ext r;simp [used,copy,eq]
lemma physical_zero:Physical (0:Tape S L α):=by simp [Physical,used_zero]
lemma Physical.copy (p:Physical t) (hf:Function.Surjective f):Physical (copy f t):=by
 rwa [Physical,used_copy hf]
lemma Physical.add (p:Physical t) (q:Physical u):Physical (t+u):=by
 rw [Physical,used_add]
 exact union_subset p q
def World.after (W:World S v α) (p:Physical t):World S v α:=
 ⟨⟨W.c,W.good,W.tape+t,W.physical.add p⟩,W.eng⟩
def Own (t:Tape S L α) (z:Sig S L α):=vars z⊆used t
lemma Own.mono (o:Own t z) (h:t≤u):Own u z:=Subset.trans o (used_mono h)
lemma Own.copy (o:Own t z) (hf:Function.Surjective f):Own (copy f t) (signalPull f z):=by
 rwa [Own,sig_vars hf,used_copy hf]
lemma Own.sub (o:Own t z) (p:Own t w):Own t (z-w):=vars_sub o p
lemma Own.mul (o:Own t z) (p:Own t w):Own t (z*w):=vars_mul o p
lemma Own.add (o:Own t z) (p:Own t w):Own t (z+w):=
 fun _ hr=>union_subset o p (Finset.mem_union.mp (MvPolynomial.vars_add_subset z w hr))
def Apart (t:Tape S L α) (u:Tape S L β):=Disjoint (used t) (used u)
lemma Apart.symm {w:Tape S L β} (h:Apart t w):Apart w t:=Disjoint.symm h
lemma apart_add {w:Tape S L β}:Apart w (t+u)↔Apart w t∧Apart w u:=by
 simp [Apart,used_add]
lemma apart_zero (t:Tape S L α):Apart t (0:Tape S L β):=by simp [Apart,used_zero]
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {p q:Line S.Site} {P:Tape S L α→Prop}
lemma Can.free (h:W.Can 0 P)
  (step: ∀u,P u→ ∀ᶠ n in atTop,Free W.c u n z (p n)):
  W.Tap z p:=
 h.tap fun _ hu=>
  have g:=step _ hu
  ⟨free_used g.exists.choose_spec,by simp [W.eng.free_tap W.good g]⟩
lemma tap_of (h:Lit z p W.tape):W.Tap z p:=
 can_of fun _ ok=>h.mono ok.seed
lemma tap_mem (h:Extra.tap z p∈W.tape):W.Tap z p:=
 tap_of (lit_mem h)
lemma Tap.can (h:W.Tap z p):W.Can 0 (Lit z p):=h
lemma Tap.weaken (h:W.Tap z p) (g: ∀ᶠ n in atTop,(q n).Fits (p n)):W.Tap z q:=
 h.can.map fun _ hu=>hu.weaken g
lemma Tap.both (h:W.Tap z p) (g:W.Tap w q):
  W.Can 0 (fun u=>Lit z p u∧Lit w q u):=by
 simpa using h.can.pair g.can (fun _ _ le hu=>hu.mono le)
lemma tap_held {f:α→L}
  (h: ∀ᶠ n in atTop,W.c.Holds (p n).site f∧ ∀i,‖f i‖ ≤exp (-(p n).score)):
  W.Tap (ofFun f) p:=
 (can_of fun _ _=>trivial).free fun _ _=>h.mono fun _ hn=>Free.held hn.1 hn.2
lemma tap_scalar (W:World S v α) (r:L)
  (h: ∀ᶠ n in atTop,‖r‖ ≤exp (-(p n).score)):
  W.Tap (algebraMap L _ r) p:=by
 have:algebraMap L (Sig S L α) r=ofFun (fun _=>r):=by
  rw [IsScalarTower.algebraMap_apply L (α→L)]
  rfl
 rw [this]
 exact tap_held (h.mono fun _ hn=>⟨fun _ _ _=>rfl,fun _=>hn⟩)
lemma tap_zero (W:World S v α) (p):W.Tap 0 p:=by
 simpa using W.tap_scalar (p:=p) 0 (Eventually.of_forall (by intro;rw [norm_zero];positivity))
lemma Tap.sub (h:W.Tap z p) (g:W.Tap w p):W.Tap (z-w) p:=
 (h.both g).free fun _ hu=>(hu.1.and hu.2).mono fun _ hx=>Free.sub hx.1 hx.2
lemma Tap.neg (h:W.Tap z p):W.Tap (-z) p:=by simpa using (W.tap_zero p).sub h
lemma Tap.add (h:W.Tap z p) (g:W.Tap w p):W.Tap (z+w) p:=by simpa using h.sub g.neg
lemma Tap.mul {x:ℕ→S.Site} {a b:ℕ→ℝ}
  (h:W.Tap z (fun n=>⟨x n,a n⟩)) (g:W.Tap w (fun n=>⟨x n,b n⟩)):
  W.Tap (z*w) (fun n=>⟨x n,a n+b n⟩):=
 (h.both g).free fun _ hu=>(hu.1.and hu.2).mono fun _ hx=>Free.mul hx.1 hx.2
end World
def rod {X:Type} (x:X) (a:ℝ):Line X:=fun _=>⟨x,a⟩
namespace World
variable {x:S.Site} {a b:ℝ}
lemma Tap.lower (h:W.Tap z (rod x a)) (g:b≤a):W.Tap z (rod x b):=
 h.weaken (Eventually.of_forall fun _=>⟨rfl,g⟩)
lemma Tap.mul_rod (h:W.Tap z (rod x a)) (g:W.Tap w (rod x b)):W.Tap (z*w) (rod x (a+b)):=
 Tap.mul (x:=fun _=>x) (a:=fun _=>a) (b:=fun _=>b) h g
lemma Tap.root (h:W.Tap z (rod x b)) (k:ℕ) (hk:0<k)
  (g:W.Tap (z^k) (rod x (k*a))):W.Tap z (rod x a):=
 (h.both g).free fun _ hu=>(hu.1.and hu.2).mono fun _ hx=>Free.root k hk hx.1 hx.2
lemma Tap.bridge {x y:ℝ} {p b:ℕ→ℝ}
  (h:W.Tap z (rod (S.core x) a))
  (g:W.Tap z (fun n=>⟨S.core (p n),b n⟩))
  {d} (hd: ∀ᶠ n in atTop,∃t∈Ioo (0:ℝ) 1,
    y=(1-t)*x+t*p n∧d<(1-t)*a+t*b n):
  W.Tap z (rod (S.core y) d):=by
 refine (h.both g).free fun _ hu=> ?_
 filter_upwards [hu.1,hu.2,hd] with n hx hy ht
 obtain ⟨t,ht,rfl,hb⟩:=ht
 exact Free.bridge hx hy ht hb
variable {r:Row S L} {s:Shape S.Site}
lemma Exposes.lo (h:W.Exposes r z s):
  W.Tap (z-variableAt r) (fun n=>(s n).lo):=
 Can.map h (fun _ hm=>Eventually.of_forall fun _=>⟨_,hm,.inr ⟨rfl,fits_refl _⟩⟩)
lemma Exposes.row (h:W.Exposes r z s) {p}
  (g: ∀ᶠ n in atTop,∃q∈(s n).B.pairs,(p n).Fits q):
  W.Tap (variableAt r) p:=
 Can.map h (fun _ hm=>g.mono fun _ hx=>⟨_,hm,.inl ⟨rfl,hx⟩⟩)
end World
variable {F:Frame S}
def plot (F:Frame S) (p:Line F.M):Line S.Site:=
 fun n=>(p n).map F.site
abbrev Lines (F:Frame S):=Finset (Line F.M)
def design (F:Frame S) (s:Shape F.M):Shape S.Site:=
 fun n=>(s n).map F.site
section Data
variable {X Y:Type}
lemma fits_map {p q:Pair X} (h:p.Fits q) (f:X→Y):
 (p.map f).Fits (q.map f):=⟨congrArg f h.1,h.2⟩
lemma pairs_map (A:Book X) (f:X→Y):
 (A.map f).pairs=A.pairs.image (Pair.map f):=by simp [Book.pairs,Book.map]
def Under (p:Pair X) (s:Finset (Pair X)):Prop:=
 ∃q∈s,p.Fits q
def level (T:Finset (Line X)) (n:ℕ):=T.image (· n)
def Licensed (T:Finset (Line X)) (A:Book X) (n:ℕ):Prop:=
 ∀p∈A.pairs,Under p (level T n)
end Data
structure Recipe (F:Frame S) (T:Lines F) where
 A:ℕ→Book F.M
 s:Shape F.M
 good: ∀ᶠ n in atTop,SplitGood F (A n) (s n)∧Licensed T (A n) n
 bill:AtMost (fun n=>splitBill F (A n) (s n)) 0
namespace World
def Tapped (W:World S v α) (F:Frame S) (z:Sig S L α) (T:Lines F):=
 ∀p∈T,W.Tap z (plot F p)
variable {T:Lines F}
lemma Tapped.insert (h:W.Tapped F z T) {p} (g:W.Tap z (plot F p)):
 W.Tapped F z (insert p T):=by simpa [Tapped,g] using h
lemma Tapped.acquire (h:W.Tapped F z T):
  W.Can 0 (fun t=> ∀ᶠ n in atTop,∀p∈T,Has t n z (plot F p n)):=by
 induction T using Finset.induction_on with
 | empty=>exact can_of fun _ _=>by simp
 | @insert p T _ ih=>
  have g:=(h p (by simp)).can.pair (ih (fun q hq=>h q (by simp [hq])))
   (fun _ _ le hx=>hx.mono le)
  rw [add_zero] at g
  exact g.map fun _ hu=>(hu.1.and hu.2).mono fun n hn=>by simpa using hn
omit [Finite α] [Nonempty α] in
private lemma licensed_has {t:Tape S L α} {n} {A:Book F.M}
  (h:Licensed T A n) (g: ∀p∈T,Has t n z (plot F p n)):
  HasBook t n z (A.map F.site):=by
 intro q hq;rw [pairs_map] at hq
 obtain ⟨q,hq',rfl⟩:=Finset.mem_image.mp hq
 obtain ⟨p,hp,fit⟩:=h q hq'
 obtain ⟨p,hp',rfl⟩:=Finset.mem_image.mp hp
 exact has_weaken (g p hp') (fits_map fit F.site)
omit [Finite α] in
private lemma from_book {t:Tape S L α} {n A}
  (h:HasBook t n z A):vars z⊆used t:=by
 obtain ⟨p,hp⟩:=A.pairs_nonempty
 exact has_used (h p hp)
lemma Tapped.ready (h:W.Tapped F z T) (R:Recipe F T):
  W.Ready z (design F R.s):=by
 refine h.acquire.ready fun u hu=> ?_
 have step:=(R.good.and hu).mono fun n hn=>
  And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
 have sub:=from_book step.exists.choose_spec.2
 exact ⟨sub,fun r hr=>W.eng.split W.good r z hr (fun x=>hr (sub x)) F R.A R.s step R.bill⟩
lemma Tapped.buy (h:W.Tapped F z T) (A:ℕ→Book F.M) (p:Line F.M)
  (g: ∀ᶠ n in atTop,TapGood F (A n) (p n)∧Licensed T (A n) n)
  {b} (hb:AtMost (fun n=>tapBill F (A n) (p n)) b):
  W.Can b (Lit z (plot F p)):=by
 refine h.acquire.tap fun u hu=> ?_
 have step:=(g.and hu).mono fun n hn=>And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
 exact ⟨from_book step.exists.choose_spec.2,W.eng.tap W.good F A p step b hb⟩
variable {r:Row S L} {s:Shape F.M} {p:Line F.M}
lemma Exposes.lo_line (h:W.Exposes r z (design F s))
  (g: ∀ᶠ n in atTop,(p n).Fits (s n).lo):
  W.Tap (z-variableAt r) (plot F p):=
 h.lo.weaken (g.mono fun _ hn=>fits_map hn _)
lemma Exposes.row_line (h:W.Exposes r z (design F s))
  (g: ∀ᶠ n in atTop,Under (p n) (s n).B.pairs):
  W.Tap (variableAt r) (plot F p):=by
 refine h.row ?_
 filter_upwards [g] with n hn
 obtain ⟨q,hq,fit⟩:=hn
 refine ⟨q.map F.site,?_,fits_map fit F.site⟩
 rw [design,Split.map]
 simpa [pairs_map] using Finset.mem_image_of_mem (Pair.map F.site) hq
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable (W)
def yard (x:ℝ):Yard L (Sig S L α) where
 High z a:=W.Tap z (rod (S.core x) a)
 scalar r _ h:=W.tap_scalar r (Eventually.of_forall fun _=>h)
 weaken h g:=h.lower g
 sub h g:=h.sub g
 mul h g:=h.mul_rod g
 root n hn h g:=h.root n hn g
def Eval (x:ℝ) (z:Sig S L α):Prop:=
 ∃a,W.Tap z (rod (S.core x) a)
def A (x:ℝ):Type:=SeparationQuotient (W.yard x).Part
instance (x):NormedCommRing (W.A x):=by unfold A;infer_instance
instance (x):NormedAlgebra L (W.A x):=
 SeparationQuotient.instNormedAlgebra (E:=(W.yard x).Part) L
open SeparationQuotient
def point (x):(W.yard x).Part→ₐ[L] W.A x where
 toFun:=SeparationQuotient.mk
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
 map_one':=rfl
 map_zero':=rfl
 commutes' _:=rfl
lemma point_on (x):Function.Surjective (W.point x):=surjective_mk
lemma norm_point (x q): ‖W.point x q‖ = ‖q‖:=norm_mk q
lemma norm_unit (x): ‖(1:W.A x)‖ ≤1:=by
 rw [←map_one (W.point x),W.norm_point]
 exact (W.yard x).unit
lemma ultra (x) (a b:W.A x): ‖a+b‖ ≤ max ‖a‖ ‖b‖:=by
 obtain ⟨a,rfl⟩:=W.point_on _ a
 obtain ⟨b,rfl⟩:=W.point_on _ b
 rw [←map_add,norm_point,norm_point,norm_point]
 exact (W.yard x).ultra a b
lemma power (x) (a:W.A x) (n:ℕ) (hn:0<n): ‖a^n‖ = ‖a‖^n:=by
 obtain ⟨a,rfl⟩:=W.point_on _ a
 rw [←map_pow,norm_point,norm_point]
 exact (W.yard x).power a n hn
instance (x):IsUltrametricDist (W.A x):=⟨by
 intro a b c
 rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
 simpa using W.ultra x (a-b) (b-c)⟩
def val (x) (z:Sig S L α):W.A x:=
 if h:W.Eval x z then W.point x ⟨z,h⟩ else 0
variable {W} {x a:ℝ}
lemma Eval.val (h:W.Eval x z):W.val x z=W.point x ⟨z,h⟩:=dite_eq_left h
lemma Tap.eval (h:W.Tap z (rod (S.core x) a)):W.Eval x z:=⟨a,h⟩
lemma Tap.norm_le (h:W.Tap z (rod (S.core x) a)): ‖W.val x z‖ ≤exp (-a):=by
 erw [h.eval.val,norm_point];exact (W.yard x).norm_le h
lemma Eval.tap (h:W.Eval x z) (g: ‖W.val x z‖ <exp (-a)):
  W.Tap z (rod (S.core x) a):=by
 erw [h.val,norm_point] at g
 exact (W.yard x).of_lt g
variable (W)
lemma exists_eval (x) (a:W.A x): ∃z,W.Eval x z∧W.val x z=a:=by
 obtain ⟨⟨z,hz⟩,rfl⟩:=W.point_on _ a
 exact ⟨z,hz,dite_eq_left hz⟩
lemma eval_zero (x):W.Eval x 0:=⟨0,W.tap_zero _⟩
lemma val_zero (x):W.val x 0=0:=by
 rw [(W.eval_zero x).val];exact map_zero (W.point x)
lemma eval_scalar (x) (r:L):W.Eval x (algebraMap L _ r):=
 (W.yard x).bounded.algebraMap_mem _
lemma val_scalar (x) (r:L):W.val x (algebraMap L _ r)=algebraMap L _ r:=by
 rw [(W.eval_scalar x r).val];exact (W.point x).commutes r
lemma eval_one (x):W.Eval x 1:=by simpa using W.eval_scalar x 1
lemma val_one (x):W.val x 1=1:=by simpa using W.val_scalar x 1
variable {W}
lemma Eval.add (hz:W.Eval x z) (hw:W.Eval x w):W.Eval x (z+w):=
 (W.yard x).bounded.add_mem hz hw
lemma Eval.val_add (hz:W.Eval x z) (hw:W.Eval x w):
  W.val x (z+w)=W.val x z+W.val x w:=by
 rw [(hz.add hw).val,hz.val,hw.val]
 exact map_add (W.point x) ⟨z,hz⟩ ⟨w,hw⟩
lemma Eval.sub (hz:W.Eval x z) (hw:W.Eval x w):W.Eval x (z-w):=
 (W.yard x).bounded.sub_mem hz hw
lemma Eval.val_sub (hz:W.Eval x z) (hw:W.Eval x w):
  W.val x (z-w)=W.val x z-W.val x w:=by
 rw [(hz.sub hw).val,hz.val,hw.val]
 exact map_sub (W.point x) ⟨z,hz⟩ ⟨w,hw⟩
lemma Eval.mul (hz:W.Eval x z) (hw:W.Eval x w):W.Eval x (z*w):=
 (W.yard x).bounded.mul_mem hz hw
set_option maxHeartbeats 600000 in
lemma Eval.val_mul (hz:W.Eval x z) (hw:W.Eval x w):
  W.val x (z*w)=W.val x z*W.val x w:=by
 rw [(hz.mul hw).val,hz.val,hw.val]
 exact map_mul (W.point x) ⟨z,hz⟩ ⟨w,hw⟩
lemma Eval.neg (hz:W.Eval x z):W.Eval x (-z):=
 (W.yard x).bounded.neg_mem hz
lemma Eval.val_neg (hz:W.Eval x z):W.val x (-z)= -W.val x z:=by
 rw [hz.neg.val,hz.val]
 exact map_neg (W.point x) ⟨z,hz⟩
lemma Eval.smul (hz:W.Eval x z) (r:L):W.Eval x (r•z):=
 (W.yard x).bounded.smul_mem hz r
lemma Eval.val_smul (hz:W.Eval x z) (r:L):W.val x (r•z)=r•W.val x z:=by
 rw [(hz.smul r).val,hz.val]
 exact map_smul (W.point x) r ⟨z,hz⟩
lemma Eval.zero_iff (hz:W.Eval x z):
   W.val x z=0↔ ∀h,W.Tap z (rod (S.core x) h):=
 ⟨fun he _=>hz.tap (by rw [he,norm_zero];positivity),fun g=>
   norm_le_zero_iff.mp (exp_test le_rfl fun a _=>(g a).norm_le)⟩
lemma Eval.bridge {y t:ℝ} (hx:W.Eval x z) (hy:W.Eval y z) (ht:t∈Ioo x y):
  W.Eval t z:=by
 obtain ⟨a,ha⟩:=hx
 obtain ⟨b,hb⟩:=hy
 let r:=(t-x)/(y-x)
 rcases ht with ⟨h1,h2⟩
 exact ⟨(1-r)*a+r*b-1,ha.bridge (p:=fun _=>y) (b:=fun _=>b) hb
  (Eventually.of_forall fun _=>⟨r,⟨by exact div_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2)),by exact (div_lt_one (sub_pos.mpr (h1.trans h2))).mpr (by linarith)⟩,by have h:=sub_pos.mpr (h1.trans h2);unfold r;field_simp;ring,by linarith⟩)⟩
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
structure Fence (F:Frame S) where
 u:F.M
 b:ℝ
 ne:u≠0
theorem Fence.ext {S:Scene} {F:Frame S} {x y:Fence F}
  (h0:x.u=y.u) (h1:x.b=y.b):x=y:=by
 cases x
 cases y
 simp_all
variable {F:Frame S}
namespace Fence
def flip (f:Fence F):Fence F:=⟨-f.u,-f.b,neg_ne_zero.mpr f.ne⟩
@[simp] lemma flip_flip (f:Fence F):f.flip.flip=f:=by simp [flip]
def side (f:Fence F):=half f.u f.b
lemma zero_mem (f:Fence F):0∈f.side↔0<f.b:=by simp [side]
end Fence
def east (F:Frame S) (r:ℝ):Fence F:=⟨F.H,r,F.H_ne_zero⟩
abbrev west (F:Frame S) (r:ℝ):=(east F r).flip
lemma east_side (r) (k:F.M):k∈(east F r).side↔k.fst<r:=by
 simp only [east,Fence.side,mem_half,Frame.inner_H]
lemma west_side (r) (k:F.M):k∈(west F r).side↔r<k.fst:=by
 simp only [west,east,Fence.side,Fence.flip,mem_half,inner_neg_left,Frame.inner_H,neg_lt_neg_iff]
abbrev Gates (F:Frame S):=Finset (Fence F)
def region (s:Gates F):Set F.M:={k | ∀f∈s,k∈f.side}
@[simp] lemma region_empty:region (∅:Gates F)=univ:=by simp [region]
@[simp] lemma region_insert (s:Gates F) (f):
 region (insert f s)=region s∩f.side:=by ext;simp [region,and_comm]
@[simp] lemma region_singleton (f:Fence F):region {f}=f.side:=by simp [region]
def Away (s:Gates F):= ∃f∈s,f.b<0
lemma Away.insert {s:Gates F} (h:Away s) (f):Away (insert f s):=
 let ⟨g,hg,h⟩:=h
 ⟨g,Finset.mem_insert_of_mem hg,h⟩
inductive Path:Set F.M→Gates F→Prop
| start:Path univ ∅
| cut {U s} (h:Path U s) (f:Fence F) (ok:IsCut U f.u f.b):
 Path (U∩f.side) (insert f s)
namespace Path
variable {U:Set F.M} {s:Gates F}
lemma cell (h:Path U s):IsCell U:=by
 cases h with
 | start=>exact .univ
 | cut _ _ ok=>exact ok.left
lemma eq (h:Path U s):region s=U:=by induction h<;> simp [*]
lemma dichotomy (h:Path U s):0∈U∨Away s:=by
 induction h with
 | start=>exact .inl trivial
 | cut _ f ok ih=>
  rcases ih with h|h
  · rcases (ok.allowed h).lt_or_gt with hb|hb
    · exact .inr ⟨f,by simp,hb⟩
    · exact .inl ⟨h,f.zero_mem.mpr hb⟩
  · exact .inr (h.insert _)
lemma single (f:Fence F) (hb:f.b≠0):Path f.side {f}:=by
 simpa using start.cut f ⟨.univ,f.ne,fun _=>hb⟩
lemma append (h:Path U s) (f:Fence F) (hf:U⊆f.side):
  Path U (insert f s):=by
 simpa only [inter_eq_left.mpr hf] using h.cut f
  ⟨h.cell,f.ne,fun h0=>(f.zero_mem.mp (hf h0)).ne'⟩
end Path
lemma fence_disjoint (f:Fence F):Disjoint f.side f.flip.side:=by
 rw [disjoint_left]
 simp only [Fence.side,Fence.flip,mem_half,inner_neg_left,neg_lt_neg_iff]
 exact fun _ h g=>h.not_gt g
lemma path {U:Set F.M} (h:IsCell U): ∃s,Path U s:=by
 induction h with
 | univ=>exact ⟨_,.start⟩
 | empty=>
  let f:=east F 1
  have g:=Path.single f one_ne_zero
  have p:=g.cut f.flip ⟨g.cell,f.flip.ne,fun _=>neg_ne_zero.mpr one_ne_zero⟩
  rw [(fence_disjoint f).inter_eq] at p
  exact ⟨_,p⟩
 | cut h u b hu hb ih=>
  obtain ⟨s,p⟩:=ih
  exact ⟨_,p.cut ⟨u,b,hu⟩ ⟨h,hu,hb⟩⟩
lemma core_xy (F:Frame S) (x:ℝ):
 x•F.H=Scene.xy x 0:=by simp [Frame.H,Scene.up,Scene.xy,←WithLp.toLp_smul]
lemma site_core (F:Frame S) (x:ℝ):F.site (x•F.H)=S.core x:=by
 rw [core_xy];exact F.apt.site_xy_zero _
def axis (F:Frame S) (x a:ℝ):Line F.M:=rod (x•F.H) a
lemma plot_rod (F:Frame S) (v a):plot F (rod v a)=rod (F.site v) a:=rfl
lemma plot_axis (F:Frame S) (x a):plot F (axis F x a)=rod (S.core x) a:=by
 rw [axis,plot_rod,site_core]
namespace Fence
def loc (f:Fence F) (x:ℝ) (n:ℕ):=(n:ℝ)•f.u+x•F.H
def line (f:Fence F) (x a:ℝ):Line F.M:=
 fun n=>⟨f.loc x n,a-n*f.b⟩
lemma line_profile (f:Fence F) (x a n k):
  (f.line x a n).profile k=a+x*k.fst+n*(⟪f.u,k⟫ -f.b):=by
 simp only [line,Pair.profile,loc,inner_add_left,real_inner_smul_left,Frame.inner_H]
 ring
lemma loc_site (f:Fence F) (x n):
  F.site (f.loc x n)=Scene.shift x ((n:ℝ)•F.site f.u):=
 (F.apt.site_shift ..).trans (by rw [F.apt.site_smul (Nat.cast_nonneg _)])
end Fence
lemma east_loc (F:Frame S) (r x n):
 (east F r).loc x n=((n:ℝ)+x)•F.H:=(add_smul ..).symm
lemma west_loc (F:Frame S) (r x n):
  (west F r).loc x n=(-(n:ℝ)+x)•F.H:=by
 simp [Fence.loc,west,Fence.flip,east,add_smul]
namespace World
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α} {x:ℝ} {s:Gates F} {f:Fence F}
def Steep (W:World S v α) (z:Sig S L α) (x:ℝ) (f:Fence F):=
 ∃a,W.Tap z (plot F (f.line x a))
def Keeps (W:World S v α) (z:Sig S L α) (x:ℝ) (s:Gates F):=
 ∀f∈s,W.Steep z x f
def Guard (W:World S v α) (z:Sig S L α) (s:Gates F):=
 ∀f∈s,∃x,W.Steep z x f
lemma Keeps.guard (h:W.Keeps z x s):W.Guard z s:=
 fun _ hf=>⟨x,h _ hf⟩
lemma keeps_empty (W:World S v α) (z x):W.Keeps z x (∅:Gates F):=by simp [Keeps]
lemma keeps_insert:W.Keeps z x (insert f s)↔W.Steep z x f∧W.Keeps z x s:=by simp [Keeps]
lemma keeps_singleton:W.Keeps z x {f}↔W.Steep z x f:=by simp [Keeps]
lemma Keeps.insert (h:W.Keeps z x s) (hf:W.Steep z x f):W.Keeps z x (insert f s):=
 keeps_insert.mpr ⟨hf,h⟩
lemma Guard.insert (h:W.Guard z s) (hf:W.Steep z x f):W.Guard z (insert f s):=by
 intro g hg
 rcases Finset.mem_insert.mp hg with rfl|hg
 · exact ⟨x,hf⟩
 · exact h g hg
lemma Keeps.capture (h:W.Keeps z x s):
  ∃T:Lines F,W.Tapped F z T∧ ∀ ⦃w⦄,W.Tapped F w T→W.Keeps w x s:=by
 induction s using Finset.induction_on with
 | empty=>exact ⟨∅,by simp [Tapped],fun _ _=>keeps_empty _ _ _⟩
 | @insert f s _ ih=>
  obtain ⟨⟨a,ha⟩,g⟩:=keeps_insert.mp h
  obtain ⟨T,hT,q⟩:=ih g
  exact ⟨_,hT.insert ha,fun _ hw=>
   (q (fun _ hp=>hw _ (Finset.mem_insert_of_mem hp))).insert ⟨a,hw _ (by simp)⟩⟩
lemma Tap.steep_lower {a b} (h:W.Tap z (plot F (f.line x a))) (g:b≤a):
  W.Tap z (plot F (f.line x b)):=
 h.weaken (Eventually.of_forall fun _=>⟨rfl,sub_le_sub g le_rfl⟩)
lemma Steep.sub (h:W.Steep z x f) (g:W.Steep w x f):
   W.Steep (z-w) x f:=
 let ⟨a,ha⟩:=h
 let ⟨b,hb⟩:=g
 ⟨min a b,(ha.steep_lower (min_le_left ..)).sub (hb.steep_lower (min_le_right ..))⟩
lemma Steep.neg (h:W.Steep z x f):W.Steep (-z) x f:=
 let ⟨a,ha⟩:=h
 ⟨a,ha.neg⟩
lemma Steep.add (h:W.Steep z x f) (g:W.Steep w x f):W.Steep (z+w) x f:=by
 simpa using h.sub g.neg
lemma Keeps.add (h:W.Keeps z x s) (g:W.Keeps w x s):W.Keeps (z+w) x s:=
 fun _ hf=>(h _ hf).add (g _ hf)
lemma Keeps.sub (h:W.Keeps z x s) (g:W.Keeps w x s):W.Keeps (z-w) x s:=
 fun _ hf=>(h _ hf).sub (g _ hf)
lemma keeps_zero (W:World S v α) (x) (s:Gates F):W.Keeps 0 x s:=
 fun _ _=>⟨0,W.tap_zero _⟩
abbrev fence (f:Fence F) (b:ℝ):Fence F:=⟨f.u,b,f.ne⟩
lemma steep_scalar (W:World S v α) (x) (r:L) {f:Fence F} (hb:0≤f.b):
  W.Steep (algebraMap L _ r) x f:=by
 obtain ⟨a,ha⟩:=exp_bound ‖r‖
 exact ⟨a,W.tap_scalar r (Eventually.of_forall fun n=>ha.trans (Real.exp_le_exp.mpr (by
  change-a≤ -(a-n*f.b)
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb])))⟩
lemma steep_mul {a b} (h:W.Steep z x (fence f a)) (g:W.Steep w x (fence f b))
  (le:a+b≤f.b):W.Steep (z*w) x f:=by
 obtain ⟨c,hc⟩:=h
 obtain ⟨d,hd⟩:=g
 refine ⟨c+d,(Tap.mul (x:=fun n=>F.site (f.loc x n))
  (a:=fun n=>c-n*a) (b:=fun n=>d-n*b) hc hd).weaken ?_⟩
 exact Eventually.of_forall fun n=>⟨rfl,by change c+d-n*f.b≤c-n*a+(d-n*b);linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) n)]⟩
lemma Steep.smul (h:W.Steep z x f) (r:L):W.Steep (r•z) x f:=by
 rw [Algebra.smul_def]
 exact steep_mul (a:=0) (b:=f.b) (W.steep_scalar x r le_rfl) h (by simp)
lemma Keeps.smul (h:W.Keeps z x s) (r:L):W.Keeps (r•z) x s:=
 fun _ hf=>(h _ hf).smul r
def Contact (W:World S v α) (z:Sig S L α) (x:ℝ) (f:Fence F):=
 ∃a:ℕ→ℝ,W.Tap z (plot F (fun n=>⟨f.loc x n,a n⟩))
lemma Steep.contact (h:W.Steep z x f):W.Contact z x f:=
 let ⟨a,ha⟩:=h
 ⟨fun n=>a-n*f.b,ha⟩
lemma Contact.sub (h:W.Contact z x f) (g:W.Contact w x f):W.Contact (z-w) x f:=
 let ⟨a,ha⟩:=h
 let ⟨b,hb⟩:=g
 ⟨fun n=>min (a n) (b n),
   Tap.sub (ha.weaken (Eventually.of_forall fun _=>⟨rfl,min_le_left ..⟩))
    (hb.weaken (Eventually.of_forall fun _=>⟨rfl,min_le_right ..⟩))⟩
variable {r:ℝ}
lemma Steep.right (h:W.Steep z x (east F r)) (hx:W.Eval x z)
  {y} (hy:x<y):W.Eval y z:=by
 obtain ⟨a,ha⟩:=hx
 obtain ⟨b,hb⟩:=h
 have hb':W.Tap z (fun n=>⟨S.core (n+x),b-n*r⟩):=
  hb.weaken (Eventually.of_forall fun n=>
    ⟨by change _=F.site ((east F r).loc x n);rw [east_loc,site_core],le_rfl⟩)
 refine ⟨min a b-(y-x)*r-1,ha.bridge hb' ?_⟩
 filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (y-x))] with n hn
 let t:=(y-x)/n
 have ht:0<t:=by exact div_pos (sub_pos.mpr hy) ((sub_pos.mpr hy).trans hn)
 have hg:t<1:=by exact (div_lt_one ((sub_pos.mpr hy).trans hn)).mpr hn
 have he:t*n=y-x:=by exact div_mul_cancel₀ _ ((sub_pos.mpr hy).trans hn).ne'
 exact ⟨t,⟨ht,hg⟩,by linarith only [he],by linarith only [congrArg (fun z:ℝ=>z*r) he,mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hg.le),mul_le_mul_of_nonneg_left (min_le_right a b) ht.le]⟩
lemma Steep.left (h:W.Steep z x (west F r)) (hx:W.Eval x z)
  {y} (hy:y<x):W.Eval y z:=by
 obtain ⟨a,ha⟩:=hx
 obtain ⟨b,hb⟩:=h
 have hb':W.Tap z (fun n=>⟨S.core (-(n:ℝ)+x),b-n*(-r)⟩):=
  hb.weaken (Eventually.of_forall fun n=>
    ⟨by change _=F.site ((west F r).loc x n);rw [west_loc,site_core],le_rfl⟩)
 refine ⟨min a b-(x-y)*(-r)-1,ha.bridge hb' ?_⟩
 filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x-y))] with n hn
 let t:=(x-y)/n
 have ht:0<t:=by exact div_pos (sub_pos.mpr hy) ((sub_pos.mpr hy).trans hn)
 have hg:t<1:=by exact (div_lt_one ((sub_pos.mpr hy).trans hn)).mpr hn
 have he:t*n=x-y:=by exact div_mul_cancel₀ _ ((sub_pos.mpr hy).trans hn).ne'
 exact ⟨t,⟨ht,hg⟩,by linarith only [he],by linarith only [congrArg (fun z:ℝ=>z*r) he,mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hg.le),mul_le_mul_of_nonneg_left (min_le_right a b) ht.le]⟩
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
namespace Cell
variable (C:Cell) (S:Scene) (t:ℝ)
private theorem stitch (F:ℝ→ℝ) (f:Strip→ℝ→ℝ)
   (hc: ∀q,Continuous (f q))
   (h: ∀u,Set.EqOn (f (C.strip S t u)) F (C.strip S t u).band):
   ∑u,(∫x in (C.strip S t u).band,f (C.strip S t u) x)=
    ∫z in band,F (t+C.x+z):=by
 have hb:C.box t= ⋃ u,(C.strip S t u).band:=
   Set.ext fun _=>by
    rw [Set.mem_iUnion]
    exact ⟨C.strip_cover S t,fun ⟨_,h⟩=>C.strip_sub S t _ h⟩
 have he: ∫z in band,F (t+C.x+z)= ∫x in C.box t,F x:=by
   rw [band,←intervalIntegral.integral_of_le width_pos.le,
    intervalIntegral.integral_comp_add_left,add_zero,
    intervalIntegral.integral_of_le (by linarith [width_pos])]
   rfl
 rw [he,hb,integral_iUnion_fintype (s:=fun u=>(C.strip S t u).band) (fun _=>measurableSet_Ioc)]
 · exact Finset.sum_congr rfl fun u _=>setIntegral_congr_fun measurableSet_Ioc (h u)
 · exact fun u v hv=>Set.disjoint_left.mpr fun _ hu h=>hv (C.strip_sep _ _ _ _ hu h)
 · exact fun u=>(hc _).integrableOn_Ioc.congr_fun (h u) measurableSet_Ioc
private theorem mass_mean (P:Palette) (a:Style):
  ∫x in band,P.f (P.atStyle x a).1=width:=by
 let f (x):=P.f (P.atStyle x a).1
 have hm:Measurable f:=by
  unfold f
  exact P.meas_f.comp ((P.measurable_wrap.comp (measurable_id.add_const _)))
 have hi (b c):IntervalIntegrable f volume b c:=by
  rw [intervalIntegrable_iff,Set.uIoc]
  exact intable_c hm.aestronglyMeasurable 2 (fun x=>by
   unfold f;rw [abs_of_pos (P.f_pos _)];exact P.f_le _)
 have h:Function.Periodic f P.period:=by
  intro x
  dsimp [f,Palette.atStyle,Palette.wrap]
  rw [add_right_comm,toIocMod_add_right]
 have h₁: ∫x,f x ∂P.unif=1:=by
  simpa [f,Palette.atStyle,add_comm a.1,P.int_f] using P.int_rotate a.1 P.f
 rw [P.int_unif] at h₁
 have hp:=P.period_pos
 have h₂: ∫x in (0:ℝ)..P.period,f x=P.period:=by
  have h3:P.period*(P.period⁻¹* ∫x in (0:ℝ)..P.period,f x)=P.period:=by
   rw [h₁,mul_one]
  rw [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at h3
  exact h3
 have h₃:=h.intervalIntegral_add_zsmul_eq (P.n:ℤ) 0 hi
 simpa [band,zsmul_eq_mul,h₂,Tile.nper,intervalIntegral.integral_of_le width_pos.le] using h₃
theorem mass:
   ∑u,(C.strip S t u).mass=C.m*width:=by
 unfold Strip.mass
 rw [stitch _ _ _ (fun x=>C.m*S.P.f (S.P.atStyle (x-(t+C.x)) C.a).1) Strip.f]
 · simp [integral_const_mul,mass_mean]
 · intro;unfold Strip.f;fun_prop
 · exact fun _ _ hx=>(C.profiles _ _ _ hx).1
def factor (h:ℝ):=S.P.moment S.X C.a (fun z=>exp (h*z))
def moment (h:ℝ):=C.m*exp (h*C.x)*C.factor S h
theorem moment_total (h:ℝ):
   ∑u,(C.strip S t u).moment h=exp (h*t)*C.moment S h:=by
 unfold Strip.moment
 rw [C.stitch S t
   (fun x=>C.m*S.P.fb S.X (S.P.atStyle (x-(t+C.x)) C.a)*exp (h*x))
   (fun q x=>q.f x*q.bankAt x*exp (h*x))]
 · rw [moment,factor,Palette.moment,←integral_const_mul,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro z _
   dsimp
   rw [add_sub_cancel_left,mul_add,mul_add,exp_add,exp_add]
   ring
 · intro;unfold Strip.f Strip.bankAt;fun_prop
 · intro u x hx
   obtain ⟨hf,hb,_⟩:=C.profiles S t u hx
   dsimp
   rw [hf,hb,Palette.fb]
   ring
theorem factor_nonneg (h:ℝ):0≤C.factor S h:=
 integral_nonneg fun _=>
  mul_nonneg (mul_nonneg (Palette.f_pos _ _).le (Palette.b_nonneg ..)) (exp_pos _).le
theorem factor_le {h:ℝ} (hh:h≤1):C.factor S h≤bank S.X:=by
 have hp:=bank_nonneg S.X
 rw [factor,Palette.moment,band]
 apply le_trans (le_abs_self _)
 rw [←Real.norm_eq_abs]
 apply le_trans (norm_setIntegral_le_of_norm_le_const
   (C:=8*bank S.X) measure_Ioc_lt_top ?_)
 · rw [Real.volume_real_Ioc_of_le width_pos.le]
   unfold width
   linarith
 · rintro z ⟨hz,hz'⟩
   generalize S.P.atStyle z C.a=a
   have hz2:h*z≤width:=by
    have:=mul_le_mul_of_nonneg_right hh hz.le
    linarith
   have he:exp (h*z)≤2:=exp_two hz2
   have hf1:=S.P.f_le a.1
   have hf0:=S.P.f_pos a.1
   have hb1:=S.P.abs_b S.X a
   have hb0:=S.P.b_nonneg S.X a
   have he0:=exp_pos (h*z)
   rw [abs_of_nonneg hb0] at hb1
   rw [Real.norm_eq_abs,Palette.fb,
    abs_of_nonneg (mul_nonneg (mul_nonneg hf0.le hb0) he0.le)]
   have k:=mul_le_mul (mul_le_mul hf1 hb1 hb0 (by norm_num)) he he0.le
    (by linarith:(0:ℝ)≤2*(bank S.X*2))
   linarith
theorem echo_left (e:Return):
  (C.echo e).moment S (-1/2)=C.moment S (-1/2):=by
 simp only [moment,factor,echo]
 rw [mul_assoc C.m,←exp_add,
   show-e.gap/2+ -1/2*(C.x-e.gap)= -1/2*C.x by ring]
theorem echo_right (e:Return):
  (C.echo e).moment S (1/2)=exp (-e.gap)*C.moment S (1/2):=by
 simp only [moment,factor,echo]
 rw [mul_assoc C.m,←exp_add,
   show-e.gap/2+1/2*(C.x-e.gap)= -e.gap+1/2*C.x by ring,exp_add]
 ring
theorem charge (D:Cell):
  C.m*D.m*S.P.charge S.X (D.x-C.x) (C.a,D.a)=
   C.moment S (-1/2)*D.moment S (1/2)+D.moment S (-1/2)*C.moment S (1/2):=by
 simp only [Palette.charge,moment,factor]
 rw [show (D.x-C.x)/2= -1/2*C.x+1/2*D.x by ring,
   show-(D.x-C.x)/2= -1/2*D.x+1/2*C.x by ring,exp_add,exp_add,
   show (fun z=>exp (-z/2))=(fun z=>exp (-1/2*z)) by ext;congr 1;ring,
   show (fun z=>exp (z/2))=(fun z=>exp (1/2*z)) by ext;congr 1;ring]
 ring
variable (D:Cell)
theorem mem_stripe (q:PPIdx) (x:ℝ):
   x∈stripe C.x D.x q t↔x∈C.box t∧x+shift q∈D.box t:=by
 simp only [stripe,box,Set.mem_Ioc]
 have a1:=le_max_left C.x (D.x-shift q)
 have a2:=le_max_right C.x (D.x-shift q)
 have b1:=min_le_left C.x (D.x-shift q)
 have b2:=min_le_right C.x (D.x-shift q)
 constructor
 · rintro ⟨h1,h2⟩
   exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
 · rintro ⟨⟨h1,h2⟩,h3,h4⟩
   refine ⟨?_,?_⟩
   · have:max C.x (D.x-shift q)<x-t:=max_lt (by linarith) (by linarith)
     linarith
   · have:x-t-width≤ min C.x (D.x-shift q):=le_min (by linarith) (by linarith)
     linarith
variable (d:Recipe) (hd:d.η=jitter S.X)
 {A:Set Nat.Primes} {θ:Nat.Primes→ℝ} (R:Tracks A θ) (χ:Color)
include hd
theorem reward (q:PPIdx) (hq:q.1∈A):
  ∑uv:C.Tiles S×D.Tiles S,
   (C.strip S t uv.1).reward (D.strip S t uv.2) d R χ q=
  C.m*D.m*
   (Window.weight q*S.P.reward S.X R χ q C.x D.x (C.σ*D.σ) t (C.a,D.a)):=by
 let h:=C.σ*D.σ*hue χ q
 let F (z:RailPoint):=
  S.P.payoff S.X h
   (S.P.atStyle (z.1-(t+C.x)) C.a,S.P.atStyle (z.1+shift q-(t+D.x)) D.a)
   z.2.1 (rot (ppAngle θ q) z.2).1
 let b:=stripe C.x D.x q t
 let M (uv:C.Tiles S×D.Tiles S):Set RailPoint:=
  Prod.fst ⁻¹' (C.strip S t uv.1).meet (D.strip S t uv.2) q
 have hb (uv):M uv⊆Prod.fst ⁻¹' b:=
  fun _ ⟨hl,hr⟩=>(mem_stripe ..).mpr ⟨C.strip_sub _ _ _ hl,D.strip_sub _ _ _ hr⟩
 have cover:Prod.fst ⁻¹' b= ⋃ uv,M uv:=Set.ext fun z=>by
  rw [Set.mem_iUnion]
  refine ⟨fun hz=> ?_,fun ⟨_,h⟩=>hb _ h⟩
  obtain ⟨hl,hr⟩:=(mem_stripe ..).mp hz
  obtain ⟨u,hu⟩:=C.strip_cover S t hl
  obtain ⟨v,hv⟩:=D.strip_cover S t hr
  exact ⟨(u,v),hu,hv⟩
 have hm (uv):MeasurableSet (M uv):=
  (measurableSet_Ioc.inter
   (measurableSet_Ioc.preimage (measurable_id.add_const _))).preimage measurable_fst
 have sep:Pairwise (Function.onFun Disjoint M):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨hi,hi'⟩ ⟨hj,hj'⟩
  exact hij (Prod.ext (C.strip_sep _ _ _ _ hi hj) (D.strip_sep _ _ _ _ hi' hj'))
 have hint:IntegrableOn F (Prod.fst ⁻¹' b) (R.rail q.1 hq).μ:=by
  obtain ⟨B,hB⟩:=S.P.payoff_bdd S.X h
  change Integrable F ((R.rail q.1 hq).strip b)
  have:IsFiniteMeasure ((R.rail q.1 hq).strip b):=by unfold b stripe;infer_instance
  have hmF:Measurable F:=by
   have hw:=S.P.measurable_wrap
   exact (S.P.meas_payoff S.X h).fun_comp (f:=fun z:RailPoint=>
    ((S.P.atStyle (z.1-(t+C.x)) C.a,S.P.atStyle (z.1+shift q-(t+D.x)) D.a),
     z.2.1,(rot (ppAngle θ q) z.2).1)) (by fun_prop [Palette.atStyle,rot])
  exact intable_c hmF.aestronglyMeasurable B (fun _=>hB ..)
 unfold Strip.reward
 rw [←Finset.mul_sum,mul_left_comm (C.m*D.m),Palette.reward,Tracks.strip,dite_eq_left hq]
 apply congrArg (Window.weight q* ·)
 change _=_* ∫z in Prod.fst ⁻¹' b,F z ∂(R.rail q.1 hq).μ
 rw [cover,integral_iUnion_fintype hm sep (fun i=>hint.mono_set (hb i)),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro uv _
 rw [Tracks.strip,dite_eq_left hq,Rail.strip,←integral_const_mul]
 apply setIntegral_congr_fun (hm uv)
 rintro z ⟨hl,hr⟩
 obtain ⟨lf,lb,lc⟩:=C.profiles S t _ hl
 obtain ⟨rf,rb,rc⟩:=D.profiles S t _ hr
 simp only [F,Strip.pay,Palette.payoff,Palette.ff,lf,lb,lc,rf,rb,rc,hd,jitWeight]
 rw [show (C.strip S t uv.1).σ*(D.strip S t uv.2).σ*hue χ q=h from rfl,
   ←mul_assoc (C.m*D.m)]
 congr 1
 nlinarith
end Cell
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
structure Picture (I:Type) (A:Set Nat.Primes) where
 S:Scene
 t:ℝ
 d:Recipe
 e:Return
 U:ℝ
 C:I→Cell
 jitter_ok:d.η=jitter S.X
 inside: ∀i,0≤(C i).x∧(C i).x≤U
 apart: ∀i j,i≠j→100< |(C i).x-(C j).x|
 avoid: ∀i j k,i≠j→ ∀a b:ℕ,0<a→0<b→a+b≤8→
  10< |a*(C i).x+b*(C j).x-((a:ℝ)+b)*(C k).x|
 rank:d.rank=true→e.ζ=1∧ ∀i,(C i).σ=1
 span:100*(U+1)<logp e.p
 prime:e.p∈A
theorem Return.large (e:Return):2*logp e.p≤e.gap:=by
 have hk:(1:ℝ)≤e.k:=by exact_mod_cast Nat.succ_le_of_lt e.hk
 unfold Return.gap
 have h:=mul_le_mul_of_nonneg_right hk (logp_pos e.p).le
 nlinarith only [h]
namespace Picture
variable {I:Type} {A:Set Nat.Primes} (P:Picture I A)
def layer (i:I) (h:Bool):Cell:=
 { (if h then (P.C i).echo P.e else P.C i) with a:=(P.C i).a }
def On (i j:I) (h:Bool):Prop:=
 i≠j∧(h=false→(P.C i).x<(P.C j).x)
open Classical
abbrev Page (i:I):=(P.C i).Tiles P.S
abbrev StripIdx:=Σ i,P.Page i
def arc (i j:I) (h:Bool):Finset PPIdx:=
 if P.On i j h then patch A ((P.C j).x-(P.layer i h).x) else ∅
abbrev Edges:=
 Σ (i:I) (j:I) (h:Bool),↥(P.arc i j h)×(P.Page i×P.Page j)
def plan:Layout P.StripIdx P.Edges where
 d:=P.d
 ret:=P.e
 slot j:=(P.layer j.1.1 j.2).strip P.S P.t j.1.2
 step a:=
  let i:=a.1
  let j:=a.2.1
  let h:=a.2.2.1
  let s:=a.2.2.2
  ⟨s.1.1,(⟨i,s.2.1⟩,h),(⟨j,s.2.2⟩,false)⟩
theorem false_layer (i):P.layer i false=P.C i:=rfl
theorem true_layer (i):P.layer i true=(P.C i).echo P.e:=rfl
theorem xpos (i h):(P.layer i h).x=(P.C i).x-(if h then P.e.gap else 0):=by
 cases h
 · simp [false_layer]
 · rfl
private theorem step_inj:Function.Injective P.plan.step:=by
 rintro ⟨i,j,h,⟨p,_⟩,u,v⟩ ⟨i',j',h',⟨p',_⟩,u',v'⟩ h
 cases h
 rfl
private theorem layer_sep (i j:I) (h k:Bool) (x)
  (hi:x∈(P.layer i h).box P.t) (hj:x∈(P.layer j k).box P.t):
  i=j∧h=k:=by
 rw [Cell.box,xpos,Set.mem_Ioc] at hi hj
 have hU:0≤P.U:=(P.inside i).1.trans (P.inside i).2
 have hgap:P.U+width<P.e.gap:=by
  unfold width
  linarith only [P.span,P.e.large,hU]
 have hk:h=k:=by
  cases h<;>cases k
  · rfl
  · simp at hi hj
    exfalso
    linarith only [hi.1,hj.2,(P.inside i).1,(P.inside j).2,hgap]
  · simp at hi hj
    exfalso
    linarith only [hi.2,hj.1,(P.inside i).2,(P.inside j).1,hgap]
  · rfl
 subst k
 refine ⟨?_,rfl⟩
 by_contra hij
 have hd: |(P.C i).x-(P.C j).x| ≤width:=abs_le.mpr
  ⟨by linarith only [hi.2,hj.1],by linarith only [hi.1,hj.2]⟩
 have hw:width<100:=by norm_num [width]
 linarith only [P.apart i j hij,hd,hw]
private theorem pow_size (p:PPIdx):0<ppow p∧ppow p≤2:=by
 unfold ppow;split<;>decide
variable {i j i' j':I} {h k:Bool} {p q:PPIdx}
theorem arc_data (hp:p∈P.arc i j h):
   P.On i j h∧p.1∈A∧
    |(P.C j).x-((P.C i).x-(if h then P.e.gap else 0))-ppow p*logp p.1| ≤1:=by
 unfold arc at hp
 split at hp
 · refine ⟨‹_›,?_⟩
   rw [mem_patch,xpos] at hp
   exact hp
 · simp at hp
private theorem diff_ret (hp:p∈P.arc i j h):p.1≠P.e.p:=by
 intro he
 obtain ⟨ha,-,hb⟩:=P.arc_data hp
 rw [he] at hb
 have hi:=P.inside i
 have hj:=P.inside j
 have span:=P.span
 have hU:0≤P.U:=hi.1.trans hi.2
 have hL:=logp_pos P.e.p
 have size:=pow_size p
 cases h
 · simp at hb
   have hp1:(1:ℝ)≤ppow p:=by exact_mod_cast Nat.succ_le_of_lt size.1
   have hm:=mul_le_mul_of_nonneg_right hp1 hL.le
   linarith only [(abs_le.mp hb).1,hm,span,hU,hi.1,hj.2]
 · simp [Return.gap] at hb
   have hk:1≤P.e.k:=Nat.succ_le_of_lt P.e.hk
   have hple:ppow p≤2*P.e.k:=by omega
   have heq:2*P.e.k=ppow p:=by
    by_contra hn
    have hlt:ppow p+1≤2*P.e.k:=by omega
    have hcast:(ppow p:ℝ)+1≤2*(P.e.k:ℝ):=by exact_mod_cast hlt
    have hm:=mul_le_mul_of_nonneg_right hcast hL.le
    nlinarith only [(abs_le.mp hb).2,hm,span,hU,hi.2,hj.1]
   rw [show (2:ℝ)*P.e.k=ppow p by exact_mod_cast heq] at hb
   have hb':=abs_le.mp hb
   have hsmall: |(P.C i).x-(P.C j).x| ≤1:=abs_le.mpr
    ⟨by linarith only [hb'.2],by linarith only [hb'.1]⟩
   linarith only [hsmall,P.apart i j ha.1]
private theorem cross_return (hp:p∈P.arc i j true) (hq:q∈P.arc i' j' k)
   (e:p.1=q.1):k=true∧ppow p=ppow q:=by
 have h₁:=(P.arc_data hp).2.2
 simp only [↓reduceIte,e] at h₁
 have hi:=P.inside i
 have hj:=P.inside j
 have hi':=P.inside i'
 have hj':=P.inside j'
 have hU:0≤P.U:=hi.1.trans hi.2
 have hL:=logp_pos q.1
 have hp2:(ppow p:ℝ)≤2:=by exact_mod_cast (pow_size p).2
 have hm:=mul_le_mul_of_nonneg_right hp2 hL.le
 have hl:10*(P.U+1)<logp q.1:=by
   linarith only [(abs_le.mp h₁).2,hm,hi.2,hj.1,P.span,P.e.large,hU]
 have h₂:=(P.arc_data hq).2.2
 cases k
 · simp at h₂
   exfalso
   have hq1:(1:ℝ)≤ppow q:=by
     exact_mod_cast Nat.succ_le_of_lt (pow_size q).1
   have hmq:=mul_le_mul_of_nonneg_right hq1 hL.le
   linarith only [(abs_le.mp h₂).1,hmq,hl,hi'.1,hj'.2,hU]
 · simp at h₂
   refine ⟨rfl,?_⟩
   by_contra hn
   rcases lt_or_gt_of_ne hn with hlt|hlt
   · have hcast:(ppow p:ℝ)+1≤ppow q:=by
      exact_mod_cast Nat.succ_le_of_lt hlt
     have hmul:=mul_le_mul_of_nonneg_right hcast hL.le
     nlinarith only [hmul,hl,hi.2,hj.1,hi'.1,hj'.2,
      (abs_le.mp h₁).2,(abs_le.mp h₂).1,hU]
   · have hcast:(ppow q:ℝ)+1≤ppow p:=by
      exact_mod_cast Nat.succ_le_of_lt hlt
     have hmul:=mul_le_mul_of_nonneg_right hcast hL.le
     nlinarith only [hmul,hl,hi.1,hj.2,hi'.2,hj'.1,
      (abs_le.mp h₁).1,(abs_le.mp h₂).2,hU]
private theorem mixed (hp:p∈P.arc i j false) (hq:q∈P.arc i' j' k)
   (e:p.1=q.1):i≠j':=by
 cases k
 swap
 · cases (P.cross_return hq hp e.symm).1
 rintro rfl
 obtain ⟨hp,-,ha⟩:=P.arc_data hp
 obtain ⟨hq,-,hb⟩:=P.arc_data hq
 have hne:i'≠j:=fun he=>
   (hq.2 rfl).not_ge (by rw [he];exact (hp.2 rfl).le)
 rw [e] at ha
 simp at ha hb
 have nh:=pow_size p
 have ng:=pow_size q
 have hsum:ppow p+ppow q≤8:=by omega
 have hg:=P.avoid i' j i hne (ppow p) (ppow q) nh.1 ng.1 hsum
 have hpn:0≤(ppow p:ℝ):=by positivity
 have hqn:0≤(ppow q:ℝ):=by positivity
 have hpu:(ppow p:ℝ)≤2:=by exact_mod_cast nh.2
 have hqu:(ppow q:ℝ)≤2:=by exact_mod_cast ng.2
 have hA₁:=mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hqn
 have hA₂:=mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hqn
 have hB₁:=mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hpn
 have hB₂:=mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hpn
 have hsmall: |(ppow p:ℝ)*(P.C i').x+(ppow q:ℝ)*(P.C j).x-
     ((ppow p:ℝ)+(ppow q:ℝ))*(P.C i).x| ≤4:=abs_le.mpr
   ⟨by nlinarith only [hA₁,hB₂,hpu,hqu],by nlinarith only [hA₂,hB₁,hpu,hqu]⟩
 linarith only [hg,hsmall]
private theorem same_lt (hp:p∈P.arc i j h) (hq:q∈P.arc i' j' k)
   (e:p.1=q.1) (hn:i=i'∨j=j') (hl:ppow p<ppow q):False:=by
 cases h
 swap; · exact hl.ne (P.cross_return hp hq e).2
 cases k
 swap; · exact hl.ne' (P.cross_return hq hp e.symm).2
 have hpz:=pow_size p
 have hqz:=pow_size q
 have h₁:ppow p=1:=by omega
 have h₂:ppow q=2:=by omega
 obtain ⟨-,-,ha⟩:=P.arc_data hp
 obtain ⟨hq,-,hb⟩:=P.arc_data hq
 simp [e,h₁] at ha
 simp [h₂] at hb
 rcases hn with rfl|rfl
 · have hbad:=P.avoid i j' j hq.1 1 1 (by decide) (by decide) (by decide)
   norm_num at hbad
   have hsmall: |(P.C i).x+(P.C j').x-2*(P.C j).x| ≤3:=abs_le.mpr
    ⟨by linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1],
     by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2]⟩
   linarith only [hbad,hsmall]
 · have hbad:=P.avoid i' j i hq.1 1 1 (by decide) (by decide) (by decide)
   norm_num at hbad
   have hsmall: |(P.C i').x+(P.C j).x-2*(P.C i).x| ≤3:=abs_le.mpr
    ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2],
     by linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1]⟩
   linarith only [hbad,hsmall]
private theorem same (hp:p∈P.arc i j h) (hq:q∈P.arc i' j' k)
  (e:p.1=q.1) (hn:i=i'∨j=j'):p=q:=by
 have he:ppow p=ppow q:=
  le_antisymm (not_lt.mp (P.same_lt hq hp e.symm (hn.imp Eq.symm Eq.symm)))
   (not_lt.mp (P.same_lt hp hq e hn))
 refine Prod.ext e ?_
 unfold ppow at he
 cases hp':p.2<;>cases hq':q.2<;> simp [hp',hq'] at*
theorem legal:P.plan.Legal A where
 prime:=P.prime
 pairs i:=(P.C i.1).strip_echo P.S P.t i.2 P.e
 rank h:=by
  obtain ⟨h₁,h₂⟩:=P.rank h
  refine ⟨h₁,?_⟩
  rintro ⟨⟨i,u⟩,(_|_)⟩
  · exact h₂ i
  · change P.e.ζ*(P.C i).σ=1
    rw [h₁,h₂,mul_one]
 separate:=by
  rintro ⟨⟨i,u⟩,h⟩ ⟨⟨j,v⟩,k⟩ x hi hj
  obtain ⟨rfl,rfl⟩:=P.layer_sep i j h k x
    ((P.layer i h).strip_sub P.S P.t u hi) ((P.layer j k).strip_sub P.S P.t v hj)
  cases (P.layer i h).strip_sep P.S P.t u v hi hj
  rfl
 span:=by
  rintro ⟨i,u⟩ ⟨j,v⟩
  change ((P.C i).strip P.S P.t u).x+((P.C i).strip P.S P.t u).ℓ<
    ((P.C j).strip P.S P.t v).x+logp P.e.p
  have hi:=P.inside i
  have hj:=P.inside j
  have hU:0≤P.U:=hi.1.trans hi.2
  have hgap:P.U+width<logp P.e.p:=by
    unfold width
    linarith only [P.span,hU]
  have h₁:=(P.C i).strip_ends P.S P.t u
  have h₂:=(P.C j).strip_ends P.S P.t v
  linarith only [h₁.2,h₂.1,hi.2,hj.1,hgap]
 edges:=by
  rintro ⟨i,j,h,⟨p,hp⟩,u,v⟩
  exact ⟨(P.arc_data hp).2.1,P.diff_ret hp⟩
 injective:=P.step_inj
 route:=by
  rintro ⟨i,j,h,⟨p,hp⟩,u,v⟩ ⟨i',j',k,⟨q,hq⟩,u',v'⟩ e
  constructor
  · intro H
    cases H
    exact P.mixed hp hq e rfl
  · rintro (H|H)
    · cases H;exact P.same hp hq e (.inl rfl)
    · cases H;exact P.same hp hq e (.inr rfl)
end Picture
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
namespace Picture
variable {I:Type} [Fintype I] {A:Set Nat.Primes} (P:Picture I A)
def M:= ∑i,(P.C i).m
def Q:= ∑i,(P.C i).m^2
def z:=exp (-P.e.gap)
def L (i):=(P.C i).moment P.S (-1/2)
def H (i):=(P.C i).moment P.S (1/2)
def area:=(∑i,P.L i)*(∑i,P.H i)
def stake:= ∑i,P.L i*P.H i
theorem sum_slot (f:Strip→ℝ):
  ∑j,f (P.plan.slot j)=
  ∑i,((∑u,f ((P.C i).strip P.S P.t u))+
   ∑u,f (((P.C i).echo P.e).strip P.S P.t u)):=by
 rw [Fintype.sum_prod_type,Fintype.sum_sigma]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [Finset.sum_comm,Fintype.sum_bool,add_comm]
 rfl
theorem mass:P.plan.mass=(1+exp (-P.e.gap/2))*P.M*width:=by
 rw [Layout.mass,P.sum_slot Strip.mass,M,Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i _
 rw [Cell.mass,Cell.mass]
 simp only [Cell.echo]
 ring
theorem cover:P.plan.cover=2*(1+P.z)*P.area:=by
 have left:P.plan.moment (-1/2)=exp (-1/2*P.t)*(2* ∑i,P.L i):=by
  rw [Layout.moment,P.sum_slot (fun q=>q.moment (-1/2)),Finset.mul_sum  _ _ (2:ℝ),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw [Cell.moment_total,Cell.moment_total,Cell.echo_left,L]
  ring
 have right:P.plan.moment (1/2)=exp (1/2*P.t)*((1+P.z)* ∑i,P.H i):=by
  rw [Layout.moment,P.sum_slot (fun q=>q.moment (1/2)),Finset.mul_sum _ _ (1+P.z),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw [Cell.moment_total,Cell.moment_total,Cell.echo_right,H,z]
  ring
 rw [Layout.cover,left,right,mul_mul_mul_comm (exp _) _ (exp _),←exp_add,
   show-1/2*P.t+1/2*P.t=0 by ring,exp_zero,area]
 ring
open Classical
variable {θ} (R:Tracks A θ) (χ:Color)
def cellFee (F G:Cell):=
 F.m*G.m*
  P.S.P.cellScore P.S.X R χ F.x G.x (F.σ*G.σ) P.t (F.a,G.a)+
  (F.moment P.S (-1/2)*G.moment P.S (1/2)+G.moment P.S (-1/2)*F.moment P.S (1/2))
def bill (i j:I):=
 ∑h:Bool,if P.On i j h then P.cellFee R χ (P.layer i h) (P.C j) else 0
theorem reward:
   P.plan.reward R χ= ∑i,∑j,P.bill R χ i j:=by
 rw [Layout.reward,Fintype.sum_sigma]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [Fintype.sum_sigma]
 refine Finset.sum_congr rfl fun j _=> ?_
 rw [Fintype.sum_sigma,bill]
 refine Finset.sum_congr rfl fun h _=> ?_
 rw [Fintype.sum_prod_type]
 let F:=P.layer i h
 let G:=P.C j
 let arcPay (p:PPIdx):=
   F.m*G.m*
     (weight p*P.S.P.reward P.S.X R χ p F.x G.x (F.σ*G.σ) P.t (F.a,G.a))
 refine Eq.trans (b:= ∑p∈P.arc i j h,arcPay p) ?_ ?_
 · rw [←Finset.sum_attach _ arcPay]
   refine Finset.sum_congr (by ext;simp) fun p _=> ?_
   exact Cell.reward F P.S P.t G P.d P.jitter_ok R χ p (P.arc_data p.property).2.1
 · unfold arc
   split
   · unfold arcPay F G
     rw [←Finset.mul_sum,cellFee,Palette.cellScore,←Cell.charge]
     ring
   · simp
def pair (i j:I):=
 (P.C i).m*(P.C j).m*
  P.S.P.sortedScore P.S.X R χ P.e.ζ P.e.gap
   (P.C i).x (P.C j).x ((P.C i).σ*(P.C j).σ) P.t ((P.C i).a,(P.C j).a)
omit [Fintype I] in
private theorem pair_lt {i j} (h:(P.C i).x<(P.C j).x):
  P.pair R χ i j=
   P.bill R χ i j+P.bill R χ j i-(2+P.z)*(P.L i*P.H j+P.L j*P.H i):=by
 have ne:i≠j:=by rintro rfl;exact lt_irrefl _ h
 rw [pair,Palette.sortedScore,if_pos h,Palette.echoScore,bill,bill]
 simp [-one_div,On,ne,ne.symm,h,not_lt_of_ge h.le,false_layer,true_layer,
  cellFee,Cell.echo_left,Cell.echo_right]
 simp only [Cell.echo,L,H,z]
 rw [show P.e.ζ*(P.C i).σ*(P.C j).σ=P.e.ζ*((P.C i).σ*(P.C j).σ) by ring,
   show P.e.ζ*(P.C j).σ*(P.C i).σ=P.e.ζ*((P.C i).σ*(P.C j).σ) by ring]
 ring
omit [Fintype I] in
theorem pair_eq (i j:I):
  (if i=j then 0 else P.pair R χ i j)=
    P.bill R χ i j+P.bill R χ j i-(2+P.z)*(P.L i*P.H j+P.L j*P.H i)
     +(if i=j then 2*(2+P.z)*(P.L i*P.H i) else 0):=by
 split
 next hij=>
  subst j
  simp [bill,On]
  ring
 next hij=>
  rcases lt_or_gt_of_ne
    (show (P.C i).x≠(P.C j).x by
     intro he
     have:=P.apart i j hij
     rw [he,sub_self,abs_zero] at this
     linarith) with h | h
  · rw [P.pair_lt _ _ h,add_zero]
  have e:P.pair R χ i j=P.pair R χ j i:=by
    rw [pair,pair,Palette.sortedScore,Palette.sortedScore,if_neg h.not_gt,if_pos h,
      mul_comm (P.C i).m,mul_comm (P.C i).σ]
    rfl
  rw [e,P.pair_lt _ _ h]
  ring
theorem residual:
  (∑i,∑j,if i=j then 0 else P.pair R χ i j)/2=
   P.plan.reward R χ-P.plan.cover+P.z*P.area+(2+P.z)*P.stake:=by
 simp_rw [P.pair_eq]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
  Finset.mem_univ,↓reduceIte,←Finset.mul_sum,←Finset.sum_mul]
 rw [reward,cover]
 have h:(∑i,∑j,P.bill R χ j i)= ∑i,∑j,P.bill R χ i j:=Finset.sum_comm
 unfold area stake
 rw [h]
 ring
theorem M_nonneg:0≤P.M:=Finset.sum_nonneg fun i _=>(P.C i).pos.le
theorem Q_nonneg:0≤P.Q:=Finset.sum_nonneg fun _ _=>sq_nonneg _
omit [Fintype I] in
theorem z_bound:0≤P.z∧P.z≤1:=
 ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith [P.e.large,logp_pos P.e.p])⟩
omit [Fintype I] in
private theorem cross (i j:I):
  P.L i*P.H j≤bank P.S.X^2*exp (((P.C j).x-(P.C i).x)/2)*
   ((P.C i).m*(P.C j).m):=by
 unfold L H Cell.moment
 rw [show ((P.C j).x-(P.C i).x)/2= -1/2*(P.C i).x+1/2*(P.C j).x by ring,exp_add]
 refine le_trans (b:=(P.C i).m*exp (-1/2*(P.C i).x)*bank P.S.X*
  ((P.C j).m*exp (1/2*(P.C j).x)*bank P.S.X)) ?_ (le_of_eq (by ring))
 have pi:=(P.C i).pos
 have pj:=(P.C j).pos
 have pb:=bank_nonneg P.S.X
 have pf:=(P.C j).factor_nonneg P.S (1/2)
 gcongr<;>exact Cell.factor_le _ _ (by norm_num)
theorem stake_le:P.stake≤bank P.S.X^2*P.Q:=by
 rw [Q,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 simpa only [sub_self,zero_div,exp_zero,mul_one,sq] using P.cross i i
theorem area_le:P.area≤bank P.S.X^2*exp (P.U/2)*P.M^2:=by
 rw [area,sq P.M,M,Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun j _=>(P.cross i j).trans ?_
 have pi:=(P.C i).pos
 have pj:=(P.C j).pos
 have pb:=bank_nonneg P.S.X
 gcongr
 linarith [P.inside i,P.inside j]
theorem count:(Fintype.card I:ℝ)≤ max P.U 0+1:=by
 let n:= ⌊P.U⌋₊+1
 let f (i:I):Fin n:=⟨⌊(P.C i).x⌋₊,Nat.lt_succ_of_le (Nat.floor_le_floor (P.inside i).2)⟩
 have hf:Function.Injective f:=by
  intro i j he
  have h: ⌊(P.C i).x⌋₊ = ⌊(P.C j).x⌋₊:=congrArg Fin.val he
  by_contra hn
  have a1:=Nat.floor_le (P.inside i).1
  have a2:=Nat.lt_floor_add_one (P.C i).x
  have b1:=Nat.floor_le (P.inside j).1
  have b2:=Nat.lt_floor_add_one (P.C j).x
  rw [h] at a1 a2
  have:=P.apart i j hn
  rcases lt_abs.mp this with h' | h'<;>linarith
 have h:=Fintype.card_le_of_injective f hf
 rw [Fintype.card_fin] at h
 have h1:(⌊P.U⌋₊:ℝ)≤ max P.U 0:=
  le_trans (by exact_mod_cast Nat.floor_le_floor (le_max_left P.U 0)) (Nat.floor_le (le_max_right P.U 0))
 have h2:(Fintype.card I:ℝ)≤ ⌊P.U⌋₊ +1:=by exact_mod_cast h
 linarith
end Picture
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
theorem power_exp {X:ℝ} (hx:1≤X) (n:ℕ) {r:ℝ} (hn:n≤r):
  X^n≤exp (r*X):=by
 calc
  _≤exp X^n:=pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp X]) n
  _≤_:=by
   rw [←exp_nat_mul]
   exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by linarith))
theorem jitter_high (X:ℝ):jitter X≤1/exp (100*X):=by
 unfold jitter
 rw [one_div]
 apply inv_anti₀ (exp_pos _)
 have:=Nat.le_ceil (exp (100*X))
 linarith [exp_pos (100*X)]
private theorem jitter_low {X:ℝ} (hx:1≤X):1≤jitter X*exp (110*X):=by
 have h:1≤exp (100*X):=one_le_exp (by linarith)
 have e:=add_one_le_exp (10*X)
 rw [show 110*X=10*X+100*X by ring,exp_add]
 unfold jitter
 have hc:=Nat.ceil_lt_add_one (exp_pos (100*X)).le
 have hc0:(0:ℝ)<2*(⌈exp (100*X)⌉₊:ℝ):=by
  have:=Nat.le_ceil (exp (100*X))
  linarith
 rw [inv_mul_eq_div,le_div_iff₀ hc0,one_mul]
 have h11:11≤exp (10*X):=by linarith
 have h2:11*exp (100*X)≤exp (10*X)*exp (100*X):=
  mul_le_mul_of_nonneg_right h11 (exp_pos _).le
 linarith
namespace Scene
variable (S:Scene)
private theorem period_low:1≤S.P.period*exp (12*S.X):=by
 rw [show 12*S.X=10*S.X+2*S.X by ring,exp_add]
 have h1:=add_one_le_exp (10*S.X)
 have h2:=S.big
 have h3:=S.count
 have h4:=S.P.n_real
 have h5:10*exp (2*S.X)≤exp (10*S.X)*exp (2*S.X):=
  mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
 unfold Palette.period width
 rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
 linarith
private theorem tax_base (N:ℕ) (hN:N≤S.X^13):
  2*N≤jitter S.X*S.P.period*exp (136*S.X):=by
 calc
  _≤exp S.X*exp (13*S.X):=by
   have p:=power_exp S.big 13 (r:=13) (by norm_num)
   have e1:2≤exp S.X:=by linarith [add_one_le_exp S.X,S.big]
   have:=mul_le_mul_of_nonneg_right e1 (exp_pos (13*S.X)).le
   linarith
  _≤(exp S.X*exp (13*S.X))*((jitter S.X*exp (110*S.X))*
    (S.P.period*exp (12*S.X))):=by
   exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (jitter_low S.big) S.period_low)
  _=_:=by
   rw [show 136*S.X=(S.X+13*S.X)+(110*S.X+12*S.X) by ring,exp_add,exp_add,exp_add]
   ring
theorem tax (d:Recipe) (hj:d.η=jitter S.X) (hN:d.N≤S.X^13)
  (q:Strip) (hq:q.ℓ≤S.P.period):
  q.ℓ*q.taxLog d≤S.P.period*(137*S.X):=by
 have hp:=q.pos
 have hw:=S.P.period_pos
 have he:=exp_pos (136*S.X)
 have h:q.taxLog d≤136*S.X+log (S.P.period/q.ℓ):=by
  apply exp_le_exp.mp
  rw [exp_add,exp_log (div_pos hw hp),Strip.taxLog,
   exp_log (div_pos (by linarith [d.casts]) (mul_pos d.jitter hp))]
  rw [div_le_iff₀ (mul_pos d.jitter hp)]
  have h:=S.tax_base _ hN
  rw [←hj] at h
  refine h.trans (le_of_eq ?_)
  first
  | (field_simp;done)
  | (field_simp;ring)
 have hl:=log_le_sub_one_of_pos (show 0<S.P.period/q.ℓ from div_pos hw hp)
 have h3:q.ℓ*(S.P.period/q.ℓ)=S.P.period:=by field_simp
 have h2:q.ℓ*q.taxLog d≤136*S.X*q.ℓ+S.P.period-q.ℓ:=by
  have:=mul_le_mul_of_nonneg_left (show q.taxLog d≤136*S.X+(S.P.period/q.ℓ-1) by linarith) hp.le
  rw [mul_add,mul_sub,h3,mul_one] at this
  linarith
 have hx:=S.big
 nlinarith [mul_le_mul_of_nonneg_left hq (show (0:ℝ)≤136*S.X by linarith),
  mul_le_mul_of_nonneg_left S.big hw.le]
def target (d:Recipe):=if d.rank then 20 else exp (100*S.X)
theorem target_lb (d:Recipe):1≤S.target d:=by
 unfold target
 split
 · norm_num
 · exact one_le_exp (by linarith [S.big])
structure Regime (d:Recipe):Prop where
 hj:d.η=jitter S.X
 rounds:d.N≤S.X^13
 rank:d.rank=true→S.X^12≤d.N∧ ∀a,2*S.X^4≤S.P.c a
namespace Regime
variable {S:Scene} {d:Recipe} (g:Regime S d)
include g
theorem budget_pace:S.X^12≤d.N*S.target d:=by
 unfold target
 split
 next h=>linarith [(g.rank h).1]
 · have:=mul_le_mul_of_nonneg_right d.casts (exp_pos (100*S.X)).le
   linarith [power_exp S.big 12 (r:=100) (by norm_num)]
private theorem tail (q:Strip) (a:ℝ) (hC:S.P.c a≤q.C):
   q.tail≤S.target d/S.X^8:=by
 have hx:=S.big
 have hq:=q.clip
 have hX8:0<S.X^8:=by positivity
 unfold Strip.tail target
 split
 next he=>
   have hc:2*S.X^4≤q.C:=((g.rank he).2 a).trans hC
   have hX4:1≤S.X^4:=one_le_pow₀ hx
   have h:S.X^8≤(1+q.C)^2:=by
     have h4:S.X^8=(S.X^4)^2:=by ring
     rw [h4]
     have h5:(2*S.X^4)^2≤(1+q.C)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
     nlinarith
   rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) hX8]
   nlinarith
 · refine le_trans (b:=1) ?_ ?_
   · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
   · rw [le_div_iff₀ hX8,one_mul]
     exact power_exp S.big 8 (r:=100) (by norm_num)
private theorem fee:d.fee≤S.target d^2/exp (100*S.X):=by
 have hx:=S.big
 have he:1≤exp (100*S.X):=one_le_exp (by linarith)
 have hE:=exp_pos (100*S.X)
 unfold Recipe.fee target
 split
 · rw [g.hj]
   have j1:=jitter_high S.X
   have j0:=jitter_pos S.X
   have:jitter S.X≤1:=j1.trans (by rw [div_le_one hE];exact he)
   calc jitter S.X^2≤jitter S.X:=by nlinarith
    _≤1/exp (100*S.X):=j1
    _≤20^2/exp (100*S.X):=by
     rw [div_le_div_iff₀ hE hE]
     nlinarith
 · rw [le_div_iff₀ hE]
   nlinarith
private theorem coeff (q:Strip) (hb:q.b≤bank S.X*2) (a) (hc:S.P.c a≤q.C):
  q.b*(q.b/d.N+q.tail+ √d.η)≤10^12*(S.target d/S.X^4):=by
 have hx:=S.big
 have ht:=S.target_lb d
 have hX:0<S.X:=by linarith
 have hX8:0<S.X^8:=by positivity
 have hX4:0<S.X^4:=by positivity
 have hN:=d.casts
 have hη: √d.η≤S.target d/S.X^8:=by
  rw [g.hj]
  refine le_trans (b:=1/S.X^8) ?_ (div_le_div_of_nonneg_right ht hX8.le)
  rw [sqrt_le_iff]
  refine ⟨by positivity,(jitter_high _).trans ?_⟩
  rw [div_pow,one_pow,←pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (power_exp hx _ (by norm_num))
 have hN':q.b/d.N≤2*10^5*(S.target d/S.X^8):=by
  have hb':q.b≤2*10^5*S.X^4:=by unfold bank at hb;linarith
  rw [div_le_iff₀ (by linarith)]
  have e1:2*10^5*(S.target d/S.X^8)*d.N=2*10^5*(d.N*S.target d)/S.X^8:=by
   ring
  rw [e1,le_div_iff₀ hX8]
  have e2:q.b*S.X^8≤2*10^5*S.X^4*S.X^8:=
   mul_le_mul_of_nonneg_right hb' hX8.le
  have e3:2*10^5*S.X^4*S.X^8=2*10^5*S.X^12:=by ring
  linarith [g.budget_pace]
 have htl:=g.tail q a hc
 have hT8:0≤S.target d/S.X^8:=div_nonneg (by linarith) hX8.le
 have hbq:=q.bank_one
 have hsum:q.b/d.N+q.tail+ √d.η≤3*10^5*(S.target d/S.X^8):=by linarith
 calc
  _≤(bank S.X*2)*(3*10^5*(S.target d/S.X^8)):=by
   exact mul_le_mul_of_nonneg_left hsum (by linarith) |>.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
  _=6*10^10*(S.target d/S.X^4):=by
   unfold bank
   field_simp
   ring
  _≤_:=by
   have:0≤S.target d/S.X^4:=div_nonneg (by linarith) hX4.le
   linarith
private theorem unit (q:Strip) (hl:q.ℓ≤S.P.period) (hb:q.b≤bank S.X*2)
   (m:ℝ) (hm:q.m≤ m*2) (a) (hc:S.P.c a≤q.C):
   q.cost d≤
    S.P.period*(10^14*d.N*S.X^9*m^2+2*10^12*(S.target d/S.X^4)*m)
     +S.target d^2/exp (100*S.X):=by
 rw [Strip.cost,mul_add S.P.period]
 have hp:=S.P.period_pos
 have hx:=S.big
 have ht:=S.target_lb d
 have hq:=q.weight
 have bm:=q.bank_one
 refine add_le_add ?_ g.fee
 refine add_le_add ?_ ?_
 · suffices h:q.diag d≤S.P.period*(10^14*S.X^9*m^2) by
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
   have pb:=bank_nonneg S.X
   have h0:0≤q.b:=by linarith
   have h1:0≤S.X:=by linarith
   have hm0:0≤ m:=by linarith
   calc
    _=(q.b*q.m)^2*(q.ℓ*q.taxLog d):=by rw [Strip.diag];ring
    _≤(q.b*q.m)^2*(S.P.period*(137*S.X)):=by
     exact mul_le_mul_of_nonneg_left (S.tax d g.hj g.rounds q hl) (sq_nonneg _)
    _≤((bank S.X*2)*(m*2))^2*(S.P.period*(137*S.X)):=by
     apply mul_le_mul_of_nonneg_right _ (by positivity)
     exact pow_le_pow_left₀ (by positivity) (mul_le_mul hb hm hq.le (by positivity)) 2
    _=2192*10^10*(S.P.period*(S.X^9*m^2)):=by unfold bank;ring
    _≤_:=by
     have:0≤S.P.period*(S.X^9*m^2):=by positivity
     nlinarith
 · rw [Strip.lin,mul_assoc (q.ℓ*q.m)]
   have hc0:=g.coeff q hb a hc
   have hX4:0≤S.target d/S.X^4:=div_nonneg (by linarith) (by positivity)
   calc
    _≤(q.ℓ*q.m)*(10^12*(S.target d/S.X^4)):=
      mul_le_mul_of_nonneg_left hc0 (mul_pos q.pos hq).le
    _≤(S.P.period*(m*2))*(10^12*(S.target d/S.X^4)):=
      mul_le_mul_of_nonneg_right (mul_le_mul hl hm hq.le hp.le) (by positivity)
    _=_:=by ring
theorem cell (C:Cell) (t m) (hm:C.m≤ m):
   ∑u,(C.strip S t u).cost d≤
    (10^14*d.N*S.X^9*m^2+2*10^12*(S.target d/S.X^4)*m)
     +exp (3*S.X)*(S.target d^2/exp (100*S.X)):=by
 refine (Finset.sum_le_sum (fun u _=>g.unit (C.strip S t u)
   (C.strip_short ..) (C.strip_bank ..) m (le_trans (C.strip_amp ..) (by linarith))
   C.a.2 (C.strip_C ..))).trans ?_
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add]
 have hn:Fintype.card (C.Tiles S)≤S.P.n+1:=Tile.card
 have hn':(Fintype.card (C.Tiles S):ℝ)≤S.P.n+1:=by exact_mod_cast hn
 have hx:=S.big
 refine add_le_add ?_ ?_
 · rw [←mul_assoc]
   have hm':0≤ m:=by linarith [C.pos]
   have ht:0≤S.target d:=by linarith [S.target_lb d]
   have hx':0<S.X:=by linarith
   have hnp:=Tile.nper S.P
   have hpl:=S.P.period_le
   have hpp:=S.P.period_pos
   have hw:(width:ℝ)=1/10:=rfl
   have k:=mul_le_mul_of_nonneg_right hn' hpp.le
   exact mul_le_of_le_one_left (by positivity) (by nlinarith)
 · apply mul_le_mul_of_nonneg_right _ (by positivity)
   rw [show 3*S.X=S.X+2*S.X by ring,exp_add]
   have h1:(S.P.n:ℝ)≤exp (2*S.X):=S.count
   have h2:2≤exp S.X:=by linarith [add_one_le_exp S.X]
   have h3:1≤exp (2*S.X):=one_le_exp (by linarith)
   nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith:(0:ℝ)≤exp (2*S.X))]
end Regime
end Scene
namespace Picture
variable {I:Type} [Fintype I] {A:Set Nat.Primes} (P:Picture I A)
private theorem fee_count (hu:P.U≤P.S.X^27):
  Fintype.card I*(exp (3*P.S.X)*(P.M^2/exp (100*P.S.X)))≤P.M^2/P.S.X^4:=by
 have hx:=P.S.big
 have hn:(Fintype.card I:ℝ)≤exp (28*P.S.X):=by
  rw [show 28*P.S.X=27*P.S.X+P.S.X by ring,exp_add]
  have c:=P.count
  have p27:=power_exp hx 27 (r:=27) (by norm_num)
  have e1:2≤exp P.S.X:=by linarith [add_one_le_exp P.S.X]
  have e27:1≤exp (27*P.S.X):=one_le_exp (by linarith)
  have hm:max P.U 0≤exp (27*P.S.X):=max_le (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right e1 (by linarith:(0:ℝ)≤exp (27*P.S.X))]
 have he:(Fintype.card I*exp (3*P.S.X))*P.S.X^4≤exp (100*P.S.X):=by
  rw [show 100*P.S.X=(28*P.S.X+3*P.S.X)+69*P.S.X by ring,exp_add,exp_add]
  have h69:P.S.X^4≤exp (69*P.S.X):=power_exp hx _ (by norm_num)
  have k1:=mul_le_mul_of_nonneg_right hn (exp_pos (3*P.S.X)).le
  exact mul_le_mul k1 h69 (by positivity) (by positivity)
 rw [←mul_assoc]
 have hE:=exp_pos (100*P.S.X)
 have hX4:0<P.S.X^4:=pow_pos (by linarith) 4
 rw [mul_div_assoc',div_le_div_iff₀ hE hX4]
 nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg P.M)]
def reserve:ℝ:=P.d.N*P.S.X^9*P.Q+P.M^2/P.S.X^4
theorem reserve_terms:
  0≤P.reserve∧P.d.N*P.S.X^9*P.Q≤P.reserve∧
   P.M^2/P.S.X^4≤P.reserve:=by
 unfold reserve
 have hx0:0≤P.S.X:=by linarith [P.S.big]
 have hq:=P.Q_nonneg
 have a:0≤(P.d.N:ℝ)*P.S.X^9*P.Q:=by positivity
 have b:0≤P.M^2/P.S.X^4:=by positivity
 refine ⟨by linarith,by linarith,by linarith⟩
theorem cost_le (g:P.S.Regime P.d) (hu:P.U≤P.S.X^27)
  (hm:P.M=P.S.target P.d):
  P.plan.cost≤10^15*P.reserve:=by
 change ∑j,(P.plan.slot j).cost P.d≤_
 rw [P.sum_slot (fun q=>q.cost P.d)]
 have he (C:Cell):(C.echo P.e).m≤C.m:=
  mul_le_of_le_one_right C.pos.le (exp_le_one_iff.mpr (by nlinarith [P.e.large,logp_pos P.e.p]))
 refine (Finset.sum_le_sum fun i _=>add_le_add
  (g.cell _ _ _ le_rfl) (g.cell _ _ _ (he _))).trans ?_
 simp only [←hm,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
  Finset.card_univ,nsmul_eq_mul]
 have c:=P.fee_count hu
 have r:=P.reserve_terms
 have u:=P.reserve_terms.2.1
 have v:=P.reserve_terms.2.2
 simp only [M,Q,div_eq_mul_inv] at c u v ⊢
 linarith only [c,u,v,r.1]
end Picture
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open MeasureTheory Set
open scoped ENNReal
theorem normalizer_pos (n:ℕ):0<normalizer n:=
 lt_of_lt_of_le (by positivity) (normalizer_lower n)
variable {ι:Type} [Fintype ι]
theorem dens_pos (ι:Type) [Fintype ι] {r:ℝ} (hr:0<r):0<dens ι r:=
 div_pos (normalizer_pos _) (pow_pos hr _)
theorem angular_ac:angular ι ≪ volume:=withDensity_absolutelyContinuous _ _
theorem angular_lower {s:Set (Slope ι)} (hs:MeasurableSet s) (R:ℝ) (hR:0<R)
  (h: ∀x∈s,radius (dir x)≤R):
  dens ι R*volume.real s≤(angular ι).real s:=by
 rw [←ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,
  ofReal_measureReal (measure_ne_top _ _),angular,withDensity_apply _ hs,
  ENNReal.ofReal_mul (dens_pos _ hR).le]
 calc
  _≤ENNReal.ofReal (dens ι R)*volume s:=by
   gcongr
   exact ENNReal.ofReal_toReal_le
  _= ∫⁻ _ in s,ENNReal.ofReal (dens ι R):=(setLIntegral_const s _).symm
  _≤_:=setLIntegral_mono' hs fun x hx=>
   ENNReal.ofReal_le_ofReal (dens_antitone _
    (zero_lt_one.trans_le (one_le_radius_dir _)) (h x hx))
theorem angular_upper {s:Set (Slope ι)} (hs:MeasurableSet s) (hs':volume s≠ ∞)
  (R:ℝ) (hR:0<R) (h: ∀x∈s,R≤radius (dir x)):
  (angular ι).real s≤dens ι R*volume.real s:=by
 rw [←ENNReal.ofReal_le_ofReal_iff (mul_nonneg (dens_pos _ hR).le measureReal_nonneg),
  ofReal_measureReal (measure_ne_top _ _),angular,withDensity_apply _ hs,
  ENNReal.ofReal_mul (dens_pos _ hR).le,ofReal_measureReal hs',←setLIntegral_const]
 exact setLIntegral_mono' hs fun x hx=>ENNReal.ofReal_le_ofReal (dens_antitone _ hR (h x hx))
theorem Sector.mass_pos (K:Sector ι):0<K.mass:=by
 obtain ⟨x,hx,h⟩:=K.compact.exists_isMaxOn K.nonempty
  (show Continuous (fun x=>radius (dir x)) from continuous_radius.comp continuous_dir).continuousOn
 have r:=zero_lt_one.trans_le (one_le_radius_dir x)
 apply lt_of_lt_of_le _ (angular_lower K.compact.measurableSet _ r (fun y hy=>h hy))
 refine mul_pos (dens_pos _ r) ?_
 exact ENNReal.toReal_pos
  (ne_of_gt ((isOpen_interior.measure_pos volume K.solid).trans_le
   (measure_mono interior_subset))) K.compact.measure_lt_top.ne
theorem Sector.mass_le (K:Sector ι):K.mass≤1:=measureReal_le_one
theorem angular_frontier {s:Set (Slope ι)} (hs:Convex ℝ s):
  angular ι (frontier s)=0:=
 angular_ac (hs.addHaar_frontier _)
theorem normalizer_upper (ι:Type) [Fintype ι]:
  normalizer (dim ι)≤(dim ι:ℝ)^(dim ι+1):=by
 have hd:(1:ℝ)≤dim ι:=by simp [dim]
 have h:=angular_lower (s:=Icc (0:Slope ι) 1) measurableSet_Icc (dim ι)
  (zero_lt_one.trans_le hd) (by
   intro x hx
   refine le_of_sq_le_sq ?_ (zero_le_one.trans hd)
   rw [radius_sq]
   calc
    _≤ ∑_:Option ι,(1:ℝ)^2:=by
     refine Finset.sum_le_sum ?_
     rintro (_|i) _
     · exact le_rfl
     · exact pow_le_pow_left₀ (hx.1 i) (hx.2 i) _
    _=dim ι:=by simp [dim]
    _≤_:=by nlinarith)
 have h':=h.trans measureReal_le_one
 rw [Measure.real,Real.volume_Icc_pi] at h'
 simp only [Pi.one_apply,Pi.zero_apply,sub_zero,ENNReal.ofReal_one,Finset.prod_const_one,
  ENNReal.toReal_one,mul_one,dens] at h'
 exact (div_le_one (pow_pos (zero_lt_one.trans_le hd) _)).mp h'
end OAI.NumberTheory.EllipticRank.Wind
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace Hop
open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum
variable {K:Sector ι} {v:Mom ι} {q c h:ℝ}
def cuff (K:Sector ι) (v:Mom ι) (c h:ℝ):=
 {p | p none∈Icc (c-c*h/2) (c+c*h/2)}∩{p | p-v∈K.cone}
lemma cuff_open:
  interior (cuff K v c h)=
   {p | p none∈Ioo (c-c*h/2) (c+c*h/2)}∩{p | p-v∈interior K.cone}:=by
 rw [cuff,interior_inter]
 change interior ((fun p:Mom ι=>p none) ⁻¹' _)∩
   interior ((Homeomorph.subRight v) ⁻¹' K.cone)=_
 rw [←(isOpenMap_eval none).preimage_interior_eq_interior_preimage
  (continuous_apply none),interior_Icc,←Homeomorph.preimage_interior]
 rfl
lemma cuff_vert {p} (hp:p∈cuff K v c h): |p none-c| ≤c*h/2:=by
 rw [abs_le];constructor<;>linarith only [hp.1.1,hp.1.2]
lemma cuff_cone (hv:v∈K.cone) {p} (hp:p∈cuff K v c h):
 p∈K.cone:=by simpa using Sector.add hp.2 hv
variable {γ:Type} {a:γ}
def spot (K:Sector ι) (v:Mom ι) (c h:ℝ) (a:γ):Spot ι γ:=
 ⟨cuff K v c h,a,fun _=>0,fun _=>0⟩
lemma spot_good (hc:0<c) (hh:h≤1) (hv:v∈K.cone):
   (spot K v c h a).Good:=by
 refine ⟨(K.cone_slice_compact (c+c*h/2)).of_isClosed_subset
   ((isClosed_Icc.preimage (continuous_apply _)).inter
    (K.cone_closed.preimage (continuous_id'.sub continuous_const)))
   (fun p hp=>⟨cuff_cone hv hp,hp.1.2⟩),?_,continuous_const,continuous_const⟩
 have lo:0<c-c*h/2:=by linarith only [hc,mul_le_mul_of_nonneg_left hh hc.le]
 change Cell (interior (cuff K v c h))
 rw [cuff_open]
 apply Cell.inside
 · exact (Cell.away lo).cut (coord none) (c+c*h/2)
    (fun (e:c-c*h/2<0)=>False.elim (lo.asymm e))
 · exact fun hp=>False.elim (lo.asymm hp.1)
lemma angular_interior (K:Sector ι):
  angular ι (interior (K:Set (Slope ι)))=ENNReal.ofReal K.mass:=by
 rw [Sector.mass,ofReal_measureReal (measure_ne_top _ _)]
 exact measure_interior_of_null_frontier (angular_frontier K.convex)
lemma spot_offers {b:ℝ} (hc:0<c) (h0:0<h) (hh:h≤q)
   (hq:q≤1/10) (hb:b≤(1-4*q)*h/c*K.mass):
   (spot K 0 c h a).Offers b:=by
 let L:=Ioo (c-c*h/2) (c+c*h/2)
 let D:=interior (cuff K 0 c h)
 have mD:MeasurableSet D:=isOpen_interior.measurableSet
 have pos {r} (hr:r∈L):0<r:=by linarith only [hc,hr.1,mul_le_mul_of_nonneg_left (hh.trans hq) hc.le]
 change _<Λ (Space ι) (mom ι ⁻¹' D)
 rw [←lintegral_indicator_one (mD.preimage (mom ι).continuous.measurable)]
 change _< ∫⁻ p,D.indicator (fun _=>1) (mom ι p) ∂Λ (Space ι)
 rw [lambda_polar (by fun_prop) (by
   intro p hp
   exact indicator_of_notMem (fun hD=>hp.not_gt
    (pos (by rw [show D=_ from cuff_open] at hD;exact hD.1))) _)]
 let i:=ENNReal.ofReal (((c+c*h/2)^2)⁻¹)
 refine lt_of_lt_of_le (b:= ∫⁻ _ in L,∫⁻ _ in interior
   (K:Set (Slope ι)),i ∂angular ι) ?_ ?_
 · rw [setLIntegral_const,setLIntegral_const,angular_interior,
    Real.volume_Ioo,show c+c*h/2-(c-c*h/2)=c*h by ring]
   unfold i
   have:=K.mass_pos
   rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
   apply lt_of_le_of_lt hb
   rw [show c+c*h/2=c*(1+h/2) by ring]
   field_simp
   have hh':h≤1:=by linarith only [hh,hq]
   have qh:=mul_le_mul_of_nonneg_right hh (show 0≤(1+h/2)^2 by positivity)
   nlinarith only [qh,h0,mul_le_mul_of_nonneg_left hh' h0.le,pow_pos h0 3,sq_nonneg h]
 · refine le_trans ?_ (lintegral_mono_set (show L⊆Ioi 0 from fun _=>pos))
   refine setLIntegral_mono' measurableSet_Ioo fun r hr=>
    le_trans ?_ (setLIntegral_le_lintegral (interior (K:Set (Slope ι))) _)
   refine setLIntegral_mono' isOpen_interior.measurableSet fun x hx=> ?_
   have hx':r•dir x∈D:=by
    unfold D
    rw [cuff_open]
    refine ⟨?_,?_⟩
    · simpa [L] using hr
    · simpa using Sector.smul_interior (pos hr) (by simpa using hx:
       dir x∈interior K.cone)
   rw [indicator_of_mem hx',mul_one]
   exact ENNReal.ofReal_le_ofReal (by have:=pos hr;gcongr;exact hr.2.le)
end Hop
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open Set MeasureTheory
variable {ι:Type}
def rect (c w:ι→ℝ):Set (ι→ℝ):={x | ∀i,|x i-c i| ≤w i/2}
theorem rect_Icc (c w:ι→ℝ):
  rect c w=Icc (fun i=>c i-w i/2) (fun i=>c i+w i/2):=by
 ext x
 simp only [rect,mem_ofPred_eq,mem_Icc,Pi.le_def,←forall_and]
 exact forall_congr' fun i=>by rw [abs_le];constructor<;>rintro ⟨_,_⟩<;>constructor<;>linarith
variable [Fintype ι]
omit [Fintype ι] in
theorem rect_compact (c w:ι→ℝ):IsCompact (rect c w):=by
 rw [rect_Icc];exact isCompact_Icc
theorem rect_interior {x c w:ι→ℝ}:
  x∈interior (rect c w)↔ ∀i,|x i-c i| <w i/2:=by
 rw [rect_Icc,←pi_univ_Icc,interior_pi_set (by simp)]
 simp only [mem_univ_pi,interior_Icc,mem_Ioo,abs_lt]
 exact forall_congr' fun i=>by constructor<;>rintro ⟨_,_⟩<;>constructor<;>linarith
theorem volume_rect (c w:ι→ℝ) (hw: ∀i,0≤w i):
   volume.real (rect c w)= ∏i,w i:=by
 rw [rect_Icc,measureReal_def,Real.volume_Icc_pi_toReal]
 · apply Finset.prod_congr rfl;intros;ring
 · intro i;dsimp;linarith [hw i]
def Sector.ofRect (c w:ι→ℝ) (hw: ∀i,0<w i):Sector ι where
 carrier:=rect c w
 poly:=by rw [rect_Icc];exact .Icc ..
 compact:=rect_compact ..
 solid:=⟨c,rect_interior.mpr fun i=>by simpa using hw i⟩
@[simp] theorem Sector.coe_ofRect (c w:ι→ℝ) (hw):
 (Sector.ofRect c w hw:Set (Slope ι))=rect c w:=rfl
theorem Sector.cone_rect {K:Sector ι} {c w:ι→ℝ} (h:(K:Set (Slope ι))=rect c w)
   {p:Mom ι}:
   p∈K.cone↔0≤p none∧ ∀i,|p (some i)-p none*c i| ≤ p none*w i/2:=by
 constructor
 · rintro ⟨r,hr,x,hx,rfl⟩
   have xm:x∈rect c w:=h ▸ hx
   simp only [Pi.smul_apply,smul_eq_mul,dir_none,dir_some,mul_one]
   exact ⟨hr,fun i=>by
     rw [←mul_sub,abs_mul,abs_of_nonneg hr,mul_div_assoc]
     exact mul_le_mul_of_nonneg_left (xm _) hr⟩
 · rintro ⟨hp,g⟩
   rcases hp.eq_or_lt with hp|hp
   · simp [←hp] at g
     have:p=0:=by ext (_|i);exact hp.symm;exact g i
     simp [this]
   · rw [Sector.cone_iff hp]
     change slope p∈(K:Set (Slope ι))
     rw [h]
     intro i
     rw [←mul_le_mul_iff_right₀ hp,←abs_of_pos hp,←abs_mul,mul_sub]
     simpa [slope,mul_div_cancel₀ _ hp.ne',abs_of_pos hp,←mul_div_assoc] using g i
end OAI.NumberTheory.EllipticRank.Wind
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems Housing Wind
open scoped Classical
structure Shard where
 label:Type
 [fintype:Fintype label]
 [nonempty:Nonempty label]
instance cabLaunchInst0198x1:(fun {t:Sort _} (_:t)=>t) (@Shard.fintype):= @Shard.fintype
instance cabLaunchInst0198x2:(fun {t:Sort _} (_:t)=>t) (@Shard.nonempty):= @Shard.nonempty
def Shard.one:Shard:={label:=Unit}
structure Stage extends Dial where
 stock:Stock d
 fits:Fits toEnv stock
 D:Type
 [fin:Finite D]
 [nonempty:Nonempty D]
 card:(Nat.card D:ℝ)≤ s⁻¹
 ratio:ℝ
 ratio_ge:1≤ratio
 ratio_le:ratio≤I.G
instance cabLaunchInst0198x3:(fun {t:Sort _} (_:t)=>t) (@Stage.fin):= @Stage.fin
instance cabLaunchInst0198x4:(fun {t:Sort _} (_:t)=>t) (@Stage.nonempty):= @Stage.nonempty
namespace Stage
variable (t:Stage)
abbrev Row:=Fin (2*t.N)
instance:Nonempty t.stock.slot:=t.fits.inhabited
abbrev RowLabel (r:Shard):=r.label×t.Row
def offset (i:t.Row):=if i.val % 2=0 then t.half else-t.half
def site (i:t.Row) (c:t.stock.C):Sector (Axis t.d):=
 cellSector t.toEnv ((t.stock.cell c).withH (t.offset i))
def ω (c:t.stock.C):=(∑i:t.Row,(t.site i c).mass)/(2*t.N:ℝ)
def W:=(∑ᶠ a:t.stock.slot×t.D,t.ω (t.stock.color a.1))/t.ratio
theorem width_pos:0<t.width:=zero_lt_one.trans_le t.width_ge
theorem ratio_pos:0<t.ratio:=zero_lt_one.trans_le t.ratio_ge
theorem ω_pos (c):0<t.ω c:=
 div_pos (Finset.sum_pos (fun i _=>Sector.mass_pos _) Finset.univ_nonempty) (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) t.N_large))
theorem W_pos:0<t.W:=by
 unfold W
 let:=Fintype.ofFinite (t.stock.slot×t.D)
 rw [finsum_eq_sum_of_fintype]
 exact div_pos (Finset.sum_pos (fun _ _=>ω_pos ..) Finset.univ_nonempty) t.ratio_pos
abbrev g (r:Shard):Grid where
 C:=t.stock.C
 mass c:=t.ω c*t.width/t.W
 mass_nonneg c:=(div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos).le
 m:=2^t.k
 m_big:=one_lt_pow₀ (by norm_num) (NeZero.ne _)
 Rep:=t.RowLabel r
abbrev R:=ZMod (2^t.k:ℕ)
abbrev S (r:Shard):Shape (t.g r):=
 .of _ fun a:t.stock.slot×t.D=>t.stock.color a.1
@[simp] theorem vol (r:Shard):(t.S r).vol=t.ratio*t.width:=by
 let:=Fintype.ofFinite (t.stock.slot×t.D)
 change (∑ᶠ a:t.stock.slot×t.D,t.ω (t.stock.color a.1)*t.width/t.W)=_
 rw [finsum_eq_sum_of_fintype,←Finset.sum_div,←Finset.sum_mul,←finsum_eq_sum_of_fintype,
  div_eq_iff t.W_pos.ne']
 unfold W
 field_simp [t.ratio_pos.ne']
abbrev adjust {r:Shard} (s:Shard) (a:Shape (t.g r)):Shape (t.g s):=
 { slot:=a.slot,cell:=a.cell,Sig:=a.Sig,coord:=a.coord,mod:=a.mod,coord_smul:=a.coord_smul }
end Stage
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT
variable {G:Grouping A} {s:Spec ι} {B:Block G}
abbrev Square (s:Spec ι) (m n:ℕ):=s.axes→Fin m×Fin n
omit [Fintype ι] in
@[simp] lemma card_square (s:Spec ι) (m n:ℕ):
  Nat.card (Square s m n)=(m*n)^s.axes.card:=by
 simp [Square,Nat.card_eq_fintype_card]
structure Grid (s:Spec ι) (B:Block G) where
 U:ℕ
 V:ℕ
 H:ℕ
 l:ℕ
 m:ℕ
 r:ℝ
 col:Square s H V×Fin l ↪ B.I
 row:Square s (H+U) U×Fin m ↪ B.R
def Block.load (B:Block G):=(B.Ry/B.Rx)^(dim ι+1)/B.t^dim ι
structure Grid.Good (L:Grid s B):Prop where
 spec:s.Valid
 block:B.Valid s 1
 v:s.P≤L.V
 u:(1+B.t)*L.V≤L.U
 r_pos:0<L.r
 r_lt:L.r<1
 trim:1-s.q≤L.r^dim ι
 yield:0<Nat.card B.J→
  (1-200*s.q)*Nat.card B.I≤(L.H*(L.V:ℝ))^s.axes.card*L.l
 size:Nat.card B.J≤ s.q^2*L.l
 rows:0<Nat.card B.J→(1+B.load)*L.l≤L.m
omit [Fintype ι] in
lemma Spec.Valid.cashbox (g:s.Valid):
   0<s.q∧s.q≤1/10^6∧0<s.h∧s.h≤ s.q∧
   0<s.δ∧s.δ≤ s.q*s.h∧1/s.q≤ s.P:=
 ⟨g.q_pos,g.q_le,g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.P_ge⟩
omit [Fintype ι] in
lemma Spec.Valid.P_big (g:s.Valid):10^6≤ s.P:=by
 apply le_trans _ g.P_ge
 rw [le_div_iff₀ g.q_pos]
 linarith only [g.q_le]
omit [Fintype ι] in
lemma Spec.Valid.P_pos (g:s.Valid):0<s.P:=lt_of_lt_of_le (by norm_num) g.P_big
namespace Grid
lemma round {D F X Y q b:ℝ} {J:ℕ}
   (hq:0<q) (hq':q≤1/10^6)
   (hD:0<D) (hF:0<F) (hX:0≤X) (hY:0≤Y)
   (hb:0≤b)
   (hx:J*D≤q^3*X)
   (hy:0<J→(1-50*q)*(1+b)*(X/D)≤Y/F):
   ∃l m:ℕ,D*l≤X∧F*m≤Y∧
    (0<J→(1-200*q)*X≤D*l)∧
    J≤q^2*l∧
    (0<J→(1+b)*l≤ m):=by
 rcases J.eq_zero_or_pos with rfl | hJ
 · exact ⟨0,0,by simp [hX,hY]⟩
 specialize hy hJ
 rw [←le_div_iff₀ hD,mul_div_assoc] at hx
 simp_rw [←div_le_iff₀' hD,←le_div_iff₀' hD,←le_div_iff₀' hF,mul_div_assoc]
 generalize X/D=x,Y/F=y at*
 refine ⟨⌊(1-100*q)*x⌋₊,⌊y⌋₊,?_⟩
 have:1≤q*x:=by
   have j1:(1:ℝ)≤J:=Nat.one_le_cast.mpr hJ
   have x0:0≤x:=nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hx) (by positivity:(0:ℝ)<q^3)
   exact (j1.trans hx).trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hq.le (by linarith) (by decide:(3:ℕ)≠0)) x0)
 have x0:0≤x:=nonneg_of_mul_nonneg_right (zero_le_one.trans this) (by positivity)
 have y0:0≤y:=le_trans (mul_nonneg (mul_nonneg (by linarith:0≤1-50*q) (by positivity)) x0) hy
 have lf:=Nat.floor_le (mul_nonneg (by linarith:0≤1-100*q) x0)
 have ll:=Nat.lt_floor_add_one ((1-100*q)*x)
 have yl:=Nat.lt_floor_add_one y
 have this0:0≤q*x:=zero_le_one.trans this
 simp only [hJ,true_implies]
 refine ⟨?_,?_,?_,?_,?_⟩
 · exact lf.trans (by linarith only [this])
 · exact Nat.floor_le y0
 · linarith only [this,ll]
 · apply hx.trans
   rw [show q^3*x=q^2*(q*x) by ring]
   exact mul_le_mul_of_nonneg_left (by linarith only [ll,this,mul_le_mul_of_nonneg_right hq' x0]) (sq_nonneg _)
 · apply (mul_le_mul_of_nonneg_left lf (by positivity:0≤1+b)).trans
   linarith only [hy,yl,this,mul_nonneg hb this0]
lemma columns {P q D X J:ℝ}
  (hq:0<q) (hP:1≤P) (hbig:1/q≤P)
  (hD:D≤P^100) (hJ:0≤J)
  (h:P^200*J*1≤X):
  J*D≤q^3*X:=by
 rw [mul_one] at h
 calc
  _≤(P*q)^3*(P^100*J):=by
   rw [mul_comm (P^100)]
   refine (mul_le_mul_of_nonneg_left hD hJ).trans ?_
   exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀ hq).mp hbig))
  _=q^3*(P^103*J):=by ring
  _≤q^3*X:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by decide:103≤200)) hJ).trans h)
   (by positivity)
lemma fraction {q T d f:ℝ} {n:ℕ}
  (hq:0<q) (hq':q≤1/10^6)
  (hf:0<f) (hn:n≤12)
  (h:(1-3*q)*f≤T*d):
  (1-50*q)*f^n≤(1-q)*T^n*d^n:=by
 have nstep:1-36*q≤(1-3*q)^n:=by
  rw [sub_eq_add_neg 1 (3*q)]
  exact le_trans (by have k:(n:ℝ)≤12:=(by exact_mod_cast hn);linarith only [mul_le_mul_of_nonneg_right k hq.le]) (one_add_mul_le_pow (by linarith) n)
 rw [mul_assoc,←mul_pow]
 calc
  _≤((1-q)*(1-3*q)^n)*f^n:=mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left nstep (show 0≤1-q by linarith),hq,sq_nonneg q]) (by positivity)
  _≤(1-q)*(T*d)^n:=by
   rw [mul_assoc,←mul_pow]
   have hq1:0≤1-q:=by linarith
   have hq3:0≤1-3*q:=by linarith
   gcongr
lemma rows {q D F X Y b T:ℝ} (hD:0<D) (hF:0<F)
  (hx:0≤X) (hb:0≤b)
  (e:(1-50*q)*F≤(1-q)*T*D)
  (h:(1-q)*X*T*(1+b)≤Y):
  (1-50*q)*(1+b)*(X/D)≤Y/F:=by
 rw [←mul_div_assoc,div_le_div_iff₀ hD hF]
 calc
  _=((1-50*q)*F)*(X*(1+b)):=by ring
  _≤((1-q)*T*D)*(X*(1+b)):=by gcongr
  _=((1-q)*X*T*(1+b))*D:=by ring
  _≤Y*D:=by gcongr
end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
