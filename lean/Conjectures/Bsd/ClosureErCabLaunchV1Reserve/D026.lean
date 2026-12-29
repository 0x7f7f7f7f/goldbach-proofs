import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D025
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D024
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
private lemma fill31 {Γ:Type*} {D:Context Γ} {S:Obj} {s:Γ→Type}
 {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
 Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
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
open Matrix
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev m31c:=ad start markerCount
private lemma ma31:Val m31c Marker (fun x=>Fin x.2):=(im m31c Marker).val
private lemma mf31:Val m31c (idxFin (I:=Marker)) (a:=fun x=>Fintype (Fin x.2)) (fun _=>inferInstance):=fi25 ma31 _
private lemma md31:Val m31c (idxDec (I:=Marker)) (a:=fun x=>DecidableEq (Fin x.2)) (fun _=>inferInstance):=de25 ma31 _
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→m31,AlmostEq→e31,AlmostLE→l31
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open NSA.Pin21
private abbrev ctx31:=Pin25.ad start markerCount
private lemma lv31:Val ctx31 Marker (fun x=>Fin x.2):=⟨fun w=>rep_hfin w.2⟩
namespace Sync
open NSA.Pin21
abbrev outer:=Q 490
abbrev inner:=Q 483
abbrev Heap:=HFin horizonN
structure Regular (k:(fixed ℕ)) (f:ScoreVec→(fixed ℝ)):Prop where
 approx: ∀t:(NSA.Arr Heap ScoreVec),∃g:(NSA.Arr Heap ((fixed ℝ))),
  ∀i,ScoreOK k outer (t i)→(e31 outer (g i) (f (t i)))
 zero:(e31 outer (f 0) 0)
 perm: ∀r:HPerm Marker,(∀i,i∉ pool k→ r i=i)→
  ∀x,ScoreOK k outer x→(e31 outer (f (reshuffle r x)) (f x))
 size: ∀x,ScoreOK k outer x→(Growth.Grow (Q 466) ((f x)^2) (1+voice x))
def Push (k:(fixed ℕ)) (a:(fixed ℝ)) (f:ScoreVec→(fixed ℝ)):Prop:=
 ∀x y,ScoreOK k a x→ScoreOK k a y→Apart x y→voice x+voice y≤a→
  (l31 a (f x+f y) (max (f (x+y)) (f (x-y))))
variable {k:(fixed ℕ)} {a:(fixed ℝ)} {f:ScoreVec→(fixed ℝ)}
private def heap {V:Type} (v:V) (l r:V→V):ℕ→V
 | 0=>v
 | i+1=>(if i % 2=0 then l else r) (heap v l r (i/2))
private lemma tree {V:Type} (v:V) (P:V→Prop) (R:V→V→V→Prop)
   (N:ℕ) (p:0<N) (h: ∀x,P x→ ∃a b,R x a b):
   ∃t:Fin N→V,(∃i,(i.val:ℝ)=0∧t i=v)∧
    ∀i,P (t i)→2*(i.val:ℝ)+2<N→
     ∃j k,((j.val:ℝ)≤2*i.val+2∧(k.val:ℝ)≤2*i.val+2)∧
      R (t i) (t j) (t k):=by
 classical
 let:Nonempty V:=⟨v⟩
 choose! l r H using h
 refine ⟨fun i=>heap v l r i.val,⟨⟨0,p⟩,by simp,by simp [heap]⟩,?_⟩
 rintro ⟨i,_⟩ x b
 have b':2*i+2<N:=by exact_mod_cast b
 refine ⟨⟨2*i+1,by omega⟩,⟨2*i+1+1,b'⟩,⟨?_,?_⟩,?_⟩
 · dsimp;push_cast;linarith
 · dsimp;push_cast;linarith
 dsimp
 rw [heap.eq_2 _ _ _ (2*i),heap.eq_2 _ _ _ (2*i+1),ite_eq_left (by omega),ite_eq_right (by omega),
   show 2*i/2=i from by omega,show (2*i+1)/2=i from by omega]
 exact H _ x
private def toll (x:ScoreVec) (i:Heap) (δ:(fixed ℝ)):(fixed ℝ):=
 δ*(voice x+hval i)
private lemma sv31:Val ctx31 ScoreVec (fun x=>Fin x.2→ℝ):=(HMatrix.vecImage ℝ lv31).val
private lemma sf31:Val ctx31 (IPred ScoreVec) (fun x=>(Fin x.2→ℝ)→Prop):=
 ⟨fun h=>rep_arr (sv31.get h) (rep_std _ Prop)⟩
private abbrev flagC (k:fixed ℕ) (a:fixed ℝ):=ad (ad (ad ctx31 k) a) noteCap
private def flag31 (k:fixed ℕ) (a:fixed ℝ):IPred ScoreVec:=
 (im (flagC k a) (IPred ScoreVec) ⟨_,prev (prev (prev sf31))⟩).pick (fun u x=>
  (Nat.card {i // x i≠0}:ℝ)≤u.1.2∧(∑i,x i)=0∧
   (∀i,¬i.val+u.1.1.2<u.1.1.1.2→x i=0)∧ ∀i,|x i|≤u.2)
private lemma flag_ok (x:ScoreVec):ScoreOK k a x↔x∈flag31 k a:=by
 refine (askM (ad (flagC k a) x (HMatrix.vecImage ℝ (prev (prev (prev lv31))))) _).use ?_
 intro;rfl
private abbrev heap31:=ad ctx31 horizonN
private lemma hf31:Val heap31 Heap (fun u=>Fin u.2):=⟨fun h=>rep_hfin h.2⟩
private lemma tt31:Val heap31 (Arr Heap ScoreVec) (fun u=>Fin u.2→Fin u.1.2→ℝ):=
 ⟨fun h=>rep_arr (hf31.get h) (sv31.get h.1)⟩
set_option maxHeartbeats 1200000 in
private lemma get_peak (t:(NSA.Arr Heap ScoreVec)) (g:(NSA.Arr Heap ((fixed ℝ)))) (δ:(fixed ℝ))
  {i:Heap} (s:ScoreOK k a (t i)):
  ∃i,ScoreOK k a (t i)∧ ∀j,ScoreOK k a (t j)→
    g j-toll (t j) j δ≤g i-toll (t i) i δ:=by
 revert s;simp only[flag_ok]
 generalize flag31 k a=p
 refine (askM (ad (ad (ad (ad (ad heap31 p ⟨_,prev sf31⟩) t ⟨_,prev tt31⟩) g (HMatrix.vecImage ℝ (prev (prev hf31)))) δ) i ⟨_,prev (prev (prev (prev hf31)))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,m⟩,n⟩,p⟩,t⟩,g⟩,δ⟩,i⟩ s
 change Fin n→Fin m→ℝ at t
 change (Fin m→ℝ)→Prop at p
 change Fin n→ℝ at g
 change ℝ at δ
 exact aux (i:=i) (fun j=>p (t j)) (fun j=>g j-δ*(Nat.card {b // t j b≠0}+j.val:ℝ)) s
where
 aux {I:Type} [Fintype I] {i:I} (P:I→Prop) (v:I→ℝ) (h:P i):
   ∃i,P i∧ ∀j,P j→v j≤v i:=
  Set.exists_max_image {i | P i} v (Set.toFinite _) ⟨i,h⟩
private def ripens (k:(fixed ℕ)) (a:(fixed ℝ)) (x:ScoreVec):Prop:=
 ScoreOK k a x∧voice x+voice x≤a
private def splitRel (k:(fixed ℕ)) (x y z:ScoreVec):Prop:=
 ∃r:HPerm Marker,(∀i,i∉ pool k→ r i=i)∧Apart x (reshuffle r x)∧
  y=x+reshuffle r x∧z=x-reshuffle r x
private abbrev askT {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2
   | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
   | apply constV | apply emptyV | apply Pin25.pushW
   | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
   | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
   | apply everyV | apply someV
   | (intro;apply laterV)
   | (dsimp+instances only [im,Sigma.casesOn];rfl) | rfl
  all_goals try rfl
  all_goals try (simp only [Sigma.casesOn];rfl)
  all_goals try rfl):=d
private abbrev Tri31:=Arr ScoreVec (Arr ScoreVec (IPred ScoreVec))
private lemma vr31:Val ctx31 Tri31 (fun u=>(Fin u.2→ℝ)→(Fin u.2→ℝ)→(Fin u.2→ℝ)→Prop):=
 ⟨fun h=>rep_arr (sv31.get h) (rep_arr (sv31.get h) (sf31.get h))⟩
private def rel31 (p:IPred Marker):Tri31:=
 (im (ad ctx31 p ⟨fun t=>Fin t.2→Prop,⟨fun h=>rep_arr (lv31.get h) (rep_std _ Prop)⟩⟩) Tri31 ⟨_,prev vr31⟩).pick (fun u x y z=> ∃r:Equiv.Perm (Fin u.1.2),
  (∀i,¬u.2 i→ r i=i)∧(∀i,x i=0∨x (r.symm i)=0)∧
  (∀i,y i=x i+x (r.symm i))∧ ∀i,z i=x i-x (r.symm i))
set_option maxHeartbeats 1000000 in
private lemma split_ok (x y z:ScoreVec):splitRel k x y z↔z∈rel31 (pool k) x y:=by
 simp only [splitRel,Apart,show ∀x y:ScoreVec,x=y↔ ∀i,x i=y i from fun _ _=>⟨by rintro rfl i;rfl,arr_ext⟩,Arr.add_apply,Arr.sub_apply,reshuffle_apply]
 generalize pool k=p
 refine (askT (ad (ad (ad (ad ctx31 p) x ⟨_,prev sv31⟩) y ⟨_,prev (prev sv31)⟩) z ⟨_,prev (prev (prev sv31))⟩) _).use ?_
 intro;rfl
set_option maxHeartbeats 1600000 in
private lemma castTree (z:ScoreVec) (hk:RetireOK k) (cap:a≤outer):
  ∃t:(NSA.Arr Heap ScoreVec),(∃i,(hval i:(fixed ℝ))=0∧t i=z)∧
    ∀i,ripens k a (t i)→2*(hval i:(fixed ℝ))+2<horizonN→
     ∃j l,((hval j:(fixed ℝ))≤2*hval i+2∧(hval l:(fixed ℝ))≤2*hval i+2)∧
      splitRel k (t i) (t j) (t l):=by
 have e:outer≤ m/2:=by
  apply (le_div_iff₀ (by norm_num:(0:Hy ℝ)<2)).mpr
  exact ((selfB _).times (bsmall (selfB 2))).drop (Q_pos 500) (Q_gap (by decide:490<500)) |>.le.trans (le_self_pow₀ (qlow _) (by decide:1000≠0))
 have h: ∀x,ripens k a x→ ∃y z,splitRel k x y z:=fun x g=>
  let ⟨r,o,u⟩:=exists_apart_reshuffle x hk g.1 (g.2.trans (cap.trans e))
  ⟨_,_,r,o,u,rfl,rfl⟩
 have p:0<horizonN:=horizonN_gt 0
 revert h p
 simp only [ripens,flag_ok,split_ok]
 generalize flag31 k a=q;generalize rel31 (pool k)=r
 refine (askT (ad (ad (ad (ad heap31 r ⟨_,prev vr31⟩) a) q ⟨_,prev (prev (prev sf31))⟩) z ⟨_,prev (prev (prev (prev sv31)))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,m⟩,n⟩,r⟩,a⟩,q⟩,z⟩ h p
 exact tree (V:=Fin m→ℝ) z (fun x=>q x∧(Nat.card {i // x i≠0}:ℝ)+Nat.card {i // x i≠0}≤a) r n p h
private lemma stair {u v x y g:Hy ℝ} (h:l31 g x y) (k:v<u→u-v≤x-y):l31 g u v:=by
 rcases le_or_gt u v with e|e
 · exact AlmostLE.of_le e
 exact (bn (le_max_right ..) (max_le_max (k e) le_rfl)).trans_much h
private lemma cut31 {g b x y:Hy ℝ} (h:l31 g x y) (r:Bnd g b):l31 b x y:=fun v=>h (Grow.change v r)
private lemma scale31 {b δ:Hy ℝ} (d:0<δ) (p:m31 b δ 1):b≤δ⁻¹:=by
 have h:=(Much.mul_bounded p (selfB b)).abs_lt
 rw [abs_one] at h
 rw [←one_div,le_div_iff₀ d,mul_comm];exact (le_abs_self _).trans h.le
private lemma fit31 {b δ v x y:Hy ℝ} (d:0<δ) (bb:Bnd δ⁻¹ b) (p:0≤v)
   (f:Grow b (x^2) (1+v)) (g:Bnd b (y^2)) (h:l31 b y (x-δ*v)):Bnd δ⁻¹ v:=by
 have one:Bnd δ⁻¹ 1:=Grow.refl _
 rcases le_or_gt v 1 with e|e
 · exact one.down p e
 have u:δ*v≤x-y+1:=by
   have a:=Much.abs_lt h
   rw [abs_one] at a
   linarith only [(le_max_left (y-(x-δ*v)) 0).trans ((le_abs_self _).trans a.le)]
 have b2:Grow b ((δ*v)^2) v:=by
   have n:Grow b 1 v:=bn zero_le_one e.le
   have m:=f.trans ((bn (by positivity) (show 1+v≤v+v by linarith only[e])).trans ((Grow.refl v).add (Grow.refl v)))
   have k:Grow b (x^2+y^2+1) v:=(m.add (g.trans n)).add n
   have a:(δ*v)^2≤3*(x^2+y^2+1):=by
    have j:=mul_nonneg d.le p
    nlinarith only [sq_le_sq₀ j (j.trans u) |>.mpr u,sq_nonneg (x+y),sq_nonneg (x-1),sq_nonneg (y+1)]
   exact (bn (sq_nonneg _) a).trans (by simpa only[one_mul] using (show Bnd b 3 by simpa using smallNat b 3).mul k)
 have w:Bnd b (δ^2*v):=by
   obtain ⟨n,a⟩:=b2
   refine ⟨n,?_⟩
   rw [abs_one,mul_one,abs_of_nonneg (mul_nonneg (sq_nonneg _) p)]
   rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg p,mul_pow,sq v,←mul_assoc] at a
   exact le_of_mul_le_mul_right a (zero_lt_one.trans e)
 have r:=((selfB δ⁻¹).power 2).times (w.base bb)
 rwa [←mul_assoc,←mul_pow,inv_mul_cancel₀ d.ne',one_pow,one_mul] at r
private lemma tiny31 {a x:Hy ℝ} (p:0≤x) (e:m31 a x 1):l31 a x 0:=by
 unfold l31
 rwa [sub_zero,max_eq_left p]
set_option maxHeartbeats 950000 in
theorem amplify (hk:RetireOK k) (reg:Regular k f)
  (ha:0≤a) (cap:a≤outer) (h:Push k a f)
  (b:(fixed ℝ)) (hb:Q 466≤b)
  (δ:(fixed ℝ)) (δ0:0≤δ) (small:(m31 b δ 1)) (gap:(m31 (δ⁻¹) 1 a))
  (δne:δ≠0):
  ∀z,ScoreOK k b z→(l31 b (f z) 0):=by
 intro z hz
 obtain ⟨t,⟨n,tn,rfl⟩,tree⟩:=castTree z hk cap
 obtain ⟨g,good⟩:=reg.approx t
 have d:=lt_of_le_of_ne δ0 δne.symm
 have bd:=scale31 d small
 have b0:=(Q_pos 466).le.trans hb
 have da:=((selfB δ⁻¹).drop (ha.lt_of_ne (Much.nonzero gap).symm) gap).le
 have ba:b≤a:=bd.trans da
 have bo:=(selfB outer).down b0 (ba.trans cap)
 have db:=(selfB δ⁻¹).down b0 bd
 have hz':=hz.mono ba
 obtain ⟨i,hx,m⟩:=get_peak t g δ hz'
 have mx j (hj:ScoreOK k a (t j)):
    (l31 outer (f (t j)-toll (t j) j δ) (f (t i)-toll (t i) i δ)):=by
  refine stair (AlmostLE.add (AlmostEq.le (AlmostEq.symm (good j (hj.mono cap)))) (AlmostEq.le (good i (hx.mono cap)))) ?_
  intro;linarith only [m j hj]
 have peak:l31 b (f (t n)) (f (t i)-toll (t i) i δ):=by
  have e:=tiny31 (mul_nonneg δ0 (voice_nonneg (t n))) (Much.mul_bounded small ((selfB b).down (voice_nonneg _) hz.1))
  have w:=AlmostLE.add (cut31 (mx n hz') bo) e
  unfold toll at*
  rw[tn] at w
  simp only[add_zero,sub_add_cancel] at w;exact w
 have room:voice (t i)+voice (t i)≤a∧2*(hval i:(fixed ℝ))+2<horizonN:=by
  let v:=voice (t i)
  let j:Hy ℝ:=hval i
  have q:0≤j:=by exact (ask (ad start (hval i)) _).use fun _=>Nat.cast_nonneg _
  have p:0≤v:=voice_nonneg _
  have r:=(selfB b).down (Q_pos 466).le hb
  have sz:=Grow.change (reg.size _ (hz'.mono cap)) r
  have w:=fit31 d db (add_nonneg p q)
    ((Grow.change (reg.size _ (hx.mono cap)) r).trans
     (bn (add_nonneg zero_le_one p) (add_le_add le_rfl (le_add_of_nonneg_right q))))
    (sz.trans ((Grow.refl 1).add ((selfB b).down (voice_nonneg _) hz.1))) peak
  have l:=w.down p (le_add_of_nonneg_right q)
  refine ⟨((l.plus l).drop (ha.lt_of_ne (Much.nonzero gap).symm) gap).le,?_⟩
  have a':=w.base ((selfB outer).down (inv_pos.mpr d).le (da.trans cap))
  have two:Bnd outer 2:=bsmall (selfB 2)
  exact ((two.times (a'.down q (le_add_of_nonneg_left p))).plus two).drop horizon_inf.1 (Q_below 490)
 obtain ⟨j,l,⟨j',l'⟩,r,off,apart,e1,e2⟩:=tree i ⟨hx,room.1⟩ room.2
 have yy:=hx.reshuffle r off
 have size:voice (t i)+voice (reshuffle r (t i))≤a:=by simpa using room.1
 have capx (k':Heap) (hk':(hval k':(fixed ℝ))≤2*hval i+2)
    (hu:ScoreOK k a (t k')) (le:voice (t k')≤voice (t i)+voice (reshuffle r (t i))):
    (l31 b (f (t k')) (f (t i)+toll (t i) i δ)):=by
  rw [voice_reshuffle] at le
  have du:toll (t k') k' δ≤toll (t i) i δ+toll (t i) i δ+2*δ:=by
    unfold toll
    linarith [mul_le_mul_of_nonneg_left (add_le_add le hk') δ0]
  have e:=tiny31 δ0 small
  refine stair (AlmostLE.add (cut31 (mx k' hu) bo) (AlmostLE.add e e)) ?_
  intro;linarith only [du]
 have s:=h _ _ hx yy apart size
 rw [←e1,←e2] at s
 have v:=cut31 (AlmostEq.le (AlmostEq.symm (reg.perm r off _ (hx.mono cap)))) bo
 have w:=AlmostLE.add peak (AlmostLE.add v (cut31 s ((selfB a).down b0 ba)))
 have p:l31 b (max (f (t j)) (f (t l))) (f (t i)+toll (t i) i δ):=by
  rcases le_total (f (t j)) (f (t l)) with p|p
  · rw[max_eq_right p];exact capx l l' (e2.symm ▸ hx.sub yy apart size) (by rw[e2];exact voice_sub ..)
  rw[max_eq_left p];exact capx j j' (e1.symm ▸ hx.add yy apart size) (by rw[e1];exact voice_add ..)
 refine stair (AlmostLE.add w p) ?_
 intro;linarith only
structure PairTest (k:(fixed ℕ)) (a f:ScoreVec→(fixed ℝ)):Prop where
 regA:Regular k a
 regF:Regular k f
 quadA: ∀x y,ScoreOK k outer x→ScoreOK k outer y→Apart x y→
  voice x+voice y≤outer→
  (l31 outer (2*(a x+a y)) (a (x+y)+a (x-y)))
 quadF: ∀x y,ScoreOK k outer x→ScoreOK k outer y→Apart x y→
  voice x+voice y≤outer→
  (l31 outer (2*f x) (f (x+y)+f (x-y)))
 even: ∀x,ScoreOK k outer x→
  (l31 outer 0 (f x+f (-x)))∧(l31 outer (f x+f (-x)) (4*a x))
private lemma qt31 {i j:ℕ} (h:i<j):m31 (Q i) (Q j)⁻¹ 1:=by
 intro e
 have v:=Grow.mul e (Grow.refl (Q j))
 rw [one_mul,inv_mul_cancel₀ (Q_pos _).ne'] at v
 exact Q_gap h v
theorem pair_tiny (hk:RetireOK k) {A:ScoreVec→(fixed ℝ)}
  (h:PairTest k A f) (z:ScoreVec) (hz:ScoreOK k scoreBudget z):
  (e31 scoreBudget (f z) 0):=by
 have Ap:Push k outer A:=fun x y hx hy d s=>by
  refine stair (h.quadA x y hx hy d s) ?_
  intro h
  linarith only [h,le_max_left (A (x+y)) (A (x-y)),le_max_right (A (x+y)) (A (x-y))]
 have Asmall:=amplify hk h.regA (Q_pos _).le le_rfl Ap inner (Q_strictMono.monotone (by decide))
  (Q 485)⁻¹ (inv_pos.mpr (Q_pos _)).le (qt31 (by decide)) (by rw[inv_inv];exact Q_gap (by decide)) (inv_ne_zero (Q_pos _).ne')
 have cap:inner≤outer:=Q_strictMono.monotone (by decide)
 have r:=qB (by decide:483≤490)
 have Fp:Push k inner f:=by
  intro x y hx hy d s
  have both:=hx.sub hy d s
  have odd:=(h.even _ (both.mono cap)).2
  rw [neg_sub] at odd
  have u:=h.quadF x y (hx.mono cap) (hy.mono cap) d (s.trans cap)
  have v:=h.quadF y x (hy.mono cap) (hx.mono cap) d.symm (by rw [add_comm];exact s.trans cap)
  rw [add_comm y x] at v
  have p:=Asmall _ both
  have q:=AlmostLE.add p p
  refine stair (AlmostLE.add (cut31 (AlmostLE.add (AlmostLE.add u v) odd) r) (AlmostLE.add q q)) ?_
  intro e
  linarith only [e,le_max_left (f (x+y)) (f (x-y))]
 have Fsmall:=amplify hk h.regF (Q_pos _).le cap Fp scoreBudget (Q_strictMono.monotone (by decide))
  (Q 478)⁻¹ (inv_pos.mpr (Q_pos _)).le (qt31 (by decide)) (by rw[inv_inv];exact Q_gap (by decide)) (inv_ne_zero (Q_pos _).ne')
 refine AlmostLE.antisymm (Fsmall z hz) ?_
 have e:=(h.even z (hz.mono (Q_strictMono.monotone (by decide)))).1
 refine stair (AlmostLE.add (cut31 e (qB (by decide:475≤490))) (Fsmall (-z) hz.neg)) ?_
 intro;linarith only
end Sync
end OAI.NumberTheory.RankCircuits.Igneous
end
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
lemma Box.mul {L:Layout S X} {g h} (hg:Box L g) (hh:Box L h):
   Box L (fun x=>g x*h x):=
 ⟨hg.1.mul hh.1,fun x=>by dsimp;exact Nat.mul_le_mul (hg.2 x) (hh.2 x)⟩
namespace Market
def fee (P:Market V S):ℝ:=P.m*P.c+P.μ*log 2
def spread (P:Market V S):ℝ:=2*P.fee/log 2
lemma fee_pos (P:Market V S):0<P.fee:=by
 exact add_pos (mul_pos P.mpos (Nat.cast_pos.mpr P.cpos)) (mul_pos P.μpos log2pos)
lemma spread_pos (P:Market V S):0<P.spread:=by
 exact div_pos (mul_pos (by norm_num) P.fee_pos) log2pos
def Quote (P:Market V S) (M:Layout V A) (u:A→UnitAddCircle) (b:ℝ):Prop:=
 ∀τ,P.Serves M u τ (b+P.μ* τ*log 2)
variable {M:Layout V A} {u v:A→UnitAddCircle} {b c:ℝ}
lemma Quote.mono (h:P.Quote M u b) (e:b≤c):P.Quote M u c:=
 fun τ=>(h τ).mono (add_le_add_left e _)
lemma Quote.adjust (h:P.Quote M u b) (he: ∀a,v a=u a) (e:b≤c):
  P.Quote M v c:=
 (funext he).symm ▸ h.mono e
variable [Fintype V] [Nonempty V]
lemma quote_sum {I:Type} [Fintype I] {u:I→A→UnitAddCircle} {d:ℕ}
  (hd:Fintype.card I≤2^d) (h: ∀i,P.Quote M (u i) b):
  P.Quote M (fun a=> ∑i,u i a) (b+P.fee*d):=
 fun τ=>(Tune.serves_sum hd (fun i=>h i (τ+d))).mono (by unfold fee;push_cast;exact le_of_eq (by ring))
lemma Quote.add (hu:P.Quote M u b) (hv:P.Quote M v c):
  P.Quote M (fun a=>u a+v a) (max b c+P.fee):=by
 let w:Bool→_:=fun b=>if b then u else v
 have h (i:Bool):P.Quote M (w i) (max b c):=by
  cases i
  · exact hv.mono (le_max_right ..)
  · exact hu.mono (le_max_left ..)
 simpa [w] using quote_sum (d:=1) (by simp) h
end Market
namespace Session
variable [Fintype X] [Fintype Y] [Fintype V] [Nonempty V]
 (s:Session P K) {T:X→K} {U:Y→K}
 {L:Layout S X} {N:Layout S Y} {M:Layout V A}
omit [Fintype V] [Nonempty V] in
lemma upper (ht:T≠0) {b:ℝ}
  (h: ∀{A:Type} (M:Layout V A) {g},Box ((M.map P.inc).prod L) g→
   ∀{χ β},Admits s.v χ β→P.Quote M (reply g χ T) (b+s.k* β)):
  s.q L T≤b:=
 by
  refine Good.bound ?_ ht
  intro A M g hg χ β hχ τ
  exact (h M hg hχ τ).mono (by linarith only)
lemma ask (ht:T≠0) {g χ β}
  (hg:Box ((M.map P.inc).prod L) g) (hχ:Admits s.v χ β):
  P.Quote M (reply g χ T) (s.q L T+s.k* β):=
 fun τ=>(s.good L ht M hg hχ τ).mono (by linarith only)
lemma q_iso_le (ht:T≠0) (hu:U≠0)
  (e:Y≃X) (he:N.Local L e) (h: ∀y,T (e y)=U y):
  s.q L T≤ s.q N U:=by
 refine s.upper ht ?_
 intro A M g hg χ β hχ
 have hf:((M.map P.inc).prod N).Local ((M.map P.inc).prod L) (fun a=>(a.1,e a.2)):=
  fun _ _ _ h=>⟨h.1,he _ h.2⟩
 exact (s.ask hu (hg.pull hf) hχ).adjust (by simp only [reply, ←e.sum_comp,h,implies_true]) le_rfl
lemma q_collapse (ht:T≠0) (f:S→S) (hf:f∘P.inc=P.inc):
  s.q L T≤ s.q (L.map f) T:=by
 refine s.upper ht ?_
 intro A M g hg χ β hχ
 refine s.ask ht ⟨?_,hg.2⟩ hχ
 simpa [Layout.map_prod, ←Layout.map_comp,hf] using hg.1.map f
variable (L)
lemma q_add {U:X→K} (ht:T≠0) (hu:U≠0) (ha:T+U≠0):
  s.q L (T+U)≤ max (s.q L T) (s.q L U)+P.fee:=by
 refine s.upper ha ?_
 intro A M g hg χ β hχ
 exact ((s.ask ht hg hχ).add (s.ask hu hg hχ)).adjust
  (by simp [reply,Finset.sum_add_distrib]) (by rw [max_add_add_right];linarith only)
lemma q_smul_le (ht:T≠0) {z:K} (hz:z≠0):
  s.q L (z•T)≤ s.q L T+s.k*log (s.v z):=by
 refine s.upper (smul_ne_zero hz ht) ?_
 intro A M g hg χ β hχ
 exact (s.ask ht hg (hχ.mul (Real.exp_log (s.v.pos hz)).ge)).mono (by linarith only)
lemma q_smul (ht:T≠0) {z:K} (hz:z≠0):
  s.q L (z•T)= s.q L T+s.k*log (s.v z):=by
 have h:=s.q_smul_le L (smul_ne_zero hz ht) (inv_ne_zero hz)
 rw [inv_smul_smul₀ hz,map_inv₀,Real.log_inv] at h
 exact le_antisymm (s.q_smul_le L ht hz) (by linarith only [h])
variable (N)
lemma q_inc_lower (ht:T≠0) (hu:U≠0):
  s.q L T+s.k*s.ht U≤ s.q (L.prod N) (tmul T U):=by
 classical
 obtain ⟨y,hy,e⟩:=(s.ht_spec hu).2
 have h:=s.q_smul L ht hy
 rw [e,Real.log_exp] at h
 rw [←h]
 refine s.upper (smul_ne_zero hy ht) ?_
 intro A M g hg χ β hχ
 let R:=(M.map P.inc).prod (L.prod N)
 have hf:R.Local ((M.map P.inc).prod L) (fun a=>(a.1,a.2.1)):=
  fun _ _ _ e=>⟨e.1,e.2.1⟩
 have hf' :R.Local N (fun a=>a.2.2):=fun _ _ _ e=>e.2.2
 have hf'' :R.Local N (fun _=>y):=fun _ _ _ _=>Layout.refl ..
 refine (s.ask (tmul_ne_zero ht hu) ((hg.pull hf).mul (box_eq hf'' hf')) hχ).adjust ?_ le_rfl
 simp [reply,Fintype.sum_prod_type,mul_ite,ite_smul,mul_comm (U y)]
lemma q_inc_upper (ht:T≠0) (hu:U≠0):
   s.q (L.prod N) (tmul T U)≤ s.q L T+s.k*s.ht U+P.spread*fmt Y:=by
 refine s.upper (tmul_ne_zero ht hu) ?_
 intro A M g hg χ β hχ
 have hf (y:Y):((M.map P.inc).prod L).Local ((M.map P.inc).prod (L.prod N))
    (fun a=>(a.1,a.2,y)):=fun _ _ _ e=>⟨e.1,e.2,Layout.refl ..⟩
 have h:=Market.quote_sum (card_le_bits Y) (fun y=>
   s.ask ht (hg.pull (hf y)) (hχ.mul ((s.ht_spec hu).1 y)))
 apply h.adjust
 · simp [reply,Fintype.sum_prod_type_right,mul_comm]
 · have hh:=mul_le_mul_of_nonneg_left (bits_le Y) P.fee_pos.le
   have hu' :P.fee*bits Y≤P.spread*fmt Y:=by
    unfold Market.spread
    rw [div_mul_eq_mul_div,le_div_iff₀ log2pos]
    linarith only [hh]
   linarith only [hu']
end Session
namespace Market
def tensor (P:Market V S) (K:Type) [Field K]:P.Y→K:=
 fun y=>P.pat y
lemma tensor_ne_zero (P:Market V S) (K:Type) [Field K]:
  P.tensor K≠0:=by
 obtain ⟨y,hy⟩:=P.hits
 exact Function.ne_iff.mpr ⟨y,by simp [tensor,hy]⟩
end Market
lemma Session.q_pattern [Fintype V] [Nonempty V] (s:Session P K) (hk:s.k=0) (n):
  s.q ((P.L.map P.inc).pow n) (tpow (P.tensor K) n)≤P.m*n:=by
 refine Good.bound ?_ (tpow_ne_zero (P.tensor_ne_zero K) n)
 intro A M g hg χ β hχ τ
 have hg' :Box (M.prod (P.L.pow n)) g:=by
  apply Box.descend P
  rwa [Layout.map_prod,Layout.pow,Layout.map_pi]
 refine Tune.Serves.mono (b:=P.m*n) ?_ (by rw [hk,zero_mul,add_zero];exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg P.μpos.le (Nat.cast_nonneg _)) log2pos.le))
 have e y:tpow (P.tensor K) n y=P.word n y•(1:K):=by
  simp [Market.tensor,Pattern.word]
 unfold reply
 simpa only [e,map_nsmul,smul_smul] using P.serves_pattern hg' (χ 1) τ
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
abbrev Stock (E:Type*):=E→₀ ℝ
variable {E F:Type*}
def lot (e:E):Stock E:=Finsupp.single e 1
def bill (p:E→ℝ):Stock E→ₗ[ℝ] ℝ:=Finsupp.linearCombination ℝ p
def ship (f:E→F):Stock E→ₗ[ℝ] Stock F:=
 Finsupp.linearCombination ℝ (fun e=>lot (f e))
lemma lot_nn (e:E):0≤lot e:=Finsupp.single_nonneg.mpr zero_le_one
@[simp] lemma bill_lot (p:E→ℝ) (e):bill p (lot e)= p e:=by
 simp [bill,lot]
@[simp] lemma ship_lot (f:E→F) (e):ship f (lot e)=lot (f e):=by
 rw [ship,lot,Finsupp.linearCombination_single,one_smul]
lemma lot_apply [DecidableEq E] (e i:E):lot e i= if e= i then 1 else 0:=
 Finsupp.single_apply
def On (s:Finset E) (x:Stock E):Prop:= ∀e∉ s,x e=0
variable {s:Finset E} {x y:Stock E}
lemma on_support (x:Stock E):On x.support x:=by simp [On]
lemma On.mono {t:Finset E} (h:On s x) (le:s⊆ t):On t x:=
 fun e he=>h e (fun i=>he (le i))
lemma On.add (h:On s x) (k:On s y):On s (x+y):=
 fun e he=>by simp [h e he,k e he]
lemma On.sub (h:On s x) (k:On s y):On s (x-y):=
 fun e he=>by simp [h e he,k e he]
lemma On.smul (h:On s x) (b:ℝ):On s (b•x):=
 fun e he=>by simp [h e he]
lemma On.expand (h:On s x):x= ∑e∈ s,x e•lot e:=by
 classical
 ext e
 by_cases he:e∈ s
 · simp [lot_apply,he]
 · simp [lot_apply,he,h e he]
lemma On.cost (h:On s x) (p:E→ℝ):
  bill p x= ∑e∈ s,x e*p e:=by
 conv_lhs=>rw [h.expand]
 simp
lemma bill_nn (hx:0≤x) {p:E→ℝ} (hp: ∀e,0≤ p e):
  0≤bill p x:=by
 rw [(on_support x).cost]
 exact Finset.sum_nonneg (fun i _=>mul_nonneg (hx i) (hp i))
lemma ship_nn (f:E→F) (hx:0≤x):0≤ ship f x:=by
 rw [(on_support x).expand,map_sum]
 refine Finset.sum_nonneg (fun e _=> ?_)
 rw [map_smul,ship_lot]
 exact smul_nonneg (hx e) (lot_nn _)
lemma bill_ship (p:F→ℝ) (f:E→F) (x:Stock E):
  bill p (ship f x)=bill (p∘f) x:=by
 rw [(on_support x).expand]
 simp
open Filter Topology
lemma eventually_on (x:Stock E): ∀ᶠ s in atTop,On s x:=
 (eventually_ge_atTop x.support).mono (fun _=>(on_support x).mono)
variable {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]
structure Offers (f:A→Stock E):Prop where
 cont: ∀e,Continuous fun a=>f a e
 fin: ∀ᶠ s in atTop, ∀a,On s (f a)
namespace Offers
variable {f g:A→Stock E}
lemma comp (h:Offers f) {g:B→A} (hg:Continuous g):Offers (fun b=>f (g b)):=
 ⟨fun e=>(h.cont e).comp hg,h.fin.mono (fun _ h _=>h _)⟩
lemma const (x:Stock E):Offers (fun _:A=>x):=
 ⟨fun _=>continuous_const,(eventually_on x).mono (fun _ h _=>h)⟩
lemma smul (h:Offers f) {c:A→ℝ} (hc:Continuous c):
   Offers (fun a=>c a•f a):=
 ⟨fun e=>hc.smul (h.cont e),h.fin.mono (fun _ h _=>(h _).smul _)⟩
lemma add (h:Offers f) (k:Offers g):Offers (fun a=>f a+g a):=
 ⟨fun e=>(h.cont e).add (k.cont e),
   (h.fin.and k.fin).mono (fun _ hk _=>(hk.1 _).add (hk.2 _))⟩
lemma sum {ι:Type*} {f:ι→A→Stock E} {t:Finset ι}
  (h: ∀i∈ t,Offers (f i)):Offers (fun a=> ∑i∈ t,f i a):=by
 classical
 induction t using Finset.induction_on with
 | empty=>simpa only [Finset.sum_empty] using (const _)
 | insert i t hi ih=>
  simp only [Finset.sum_insert hi]
  exact (h i (by simp)).add (ih (fun j hj=>h j (by simp [hj])))
lemma via (h:Offers f) (l:Stock E→ₗ[ℝ] Stock F):
  Offers (fun a=>l (f a)):=by
 obtain ⟨s,hs⟩:=h.fin.exists
 rw [funext (fun a=>(hs a).expand)]
 simp only [map_sum,map_smul]
 exact sum (fun e _=>(const _).smul (h.cont e))
lemma pay (h:Offers f) {p:A→E→ℝ} (hp: ∀e,Continuous (fun a=>p a e)):
  Continuous (fun a=>bill (p a) (f a)):=by
 obtain ⟨s,hs⟩:=h.fin.exists
 rw [funext (fun a=>(hs a).cost (p a))]
 exact continuous_finsetSum _ (fun e _=>(h.cont e).mul (hp e))
end Offers
end OAI.NumberTheory.RankCircuits.PF
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pLe3
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Window MeasureTheory
structure Rib (P:Mesh) (θ:ℝ) where
 wind:P.I→Vane θ
 sin_ne:sin θ≠0
namespace Rib
variable {P:Mesh} {θ:ℝ} (R:Rib P θ)
def dust:Dust P.I P.d θ where
 pos:=P.place
 range:=P.site
 wind:=R.wind
 avg:=P.span
 position f hf:=by rw [←intervalIntegral.integral_of_le P.hd.le];exact P.position f hf
def shell:=(R.dust.exists_blended R.sin_ne).choose
def rail:=R.shell.rail P.hd
def site (n:ℤ) (i:P.I):ℝ:=P.place i+n*P.d
def sample (f:RailPoint→ℝ) (n:ℤ) (i:P.I):ℝ:=
 ∫v,f (site n i,rot (n* θ) v) ∂(R.wind i).μ
variable {G:Scale}
lemma pin
   (a b:ℝ) (hlen:b≤a+P.d)
   (f:RailPoint→ℝ) (hf:Continuous f)
   {C:ℝ} (hc: ∀z,z.1∈ Set.Ioc a b→ |f z| ≤C)
   (A:P.I→G.R) (hA:Legal A) (hn: ∀i,(pLe3 2 0 (A i)))
   (h: ∀n i,site n i∈ Set.Ioo a b→(pLe3 2 (G.ofReal (R.sample f n i)) (A i))):
   (pLe3 2 (G.ofReal (∫z,f z ∂R.rail.strip (Set.Ioc a b))) (reval P.measure A)):=by
 classical
 let F n i:=if site n i∈ Set.Ioo a b then max (R.sample f n i) 0 else 0
 have k n i:0≤ F n i∧F n i≤ max C 0:=by
   unfold F
   split_ifs with hi
   · refine ⟨le_max_right ..,max_le_max (le_of_abs_le ?_) le_rfl⟩
     exact abs_int_le (fun _=>hc _ (Set.Ioo_subset_Ioc_self hi))
   · exact ⟨le_rfl,le_max_right ..⟩
 have u n x y (hx:a≤x) (hy:y≤b) (hs:Set.Ioc x y⊆ stretch P.d n):
     ∫z,f z ∂R.rail.strip (Set.Ioc x y)≤P.span.eval (F n):=by
   refine R.dust.rail_dominates P.hd (R.dust.exists_blended R.sin_ne).choose_spec
     n x y hs _ hf (fun z hz=>hc _ (Set.Ioo_subset_Ioc_self (Set.Ioo_subset_Ioo hx hy hz)))
     _ (k n) ?_
   intro i hi
   have hh:site n i∈ Set.Ioo a b:=Set.Ioo_subset_Ioo hx hy hi
   rw [show F n i=_ from ite_eq_left hh]
   exact le_max_left ..
 obtain ⟨n,ha,hb⟩:=(stretch_unique P.hd a).exists
 let t:=n*P.d+P.d
 change a≤ t at hb
 have q: ∫z,f z ∂R.rail.strip (Set.Ioc a b)≤P.span.eval (F n+F (n+1)):=by
   rw [map_add]
   rcases le_total b t with ht|ht
   · exact (u _ _ _ le_rfl le_rfl (Set.Ioc_subset_Ioc ha.le ht)).trans
      (le_add_of_nonneg_right (P.span.pos _ _ (k _)))
   have i x y (hx:a≤x) (hy:y≤b):
      Integrable f (R.rail.strip (Set.Ioc x y)):=
     Integrable.of_bound hf.aestronglyMeasurable C
      (by
       unfold Rail.strip
       filter_upwards [ae_restrict_mem (measurable_fst measurableSet_Ioc)] with z hz
       exact hc _ (Set.Ioc_subset_Ioc hx hy hz))
   rw [Rail.strip, ←Set.Ioc_union_Ioc_eq_Ioc hb ht,Set.preimage_union,
     Measure.restrict_union ((Set.Ioc_disjoint_Ioc_of_le le_rfl).preimage _)
      (measurable_fst measurableSet_Ioc),
     ←Rail.strip, ←Rail.strip,integral_add_measure (i _ _ le_rfl ht) (i _ _ hb le_rfl)]
   refine add_le_add (u _ _ _ le_rfl ht (Set.Ioc_subset_Ioc ha.le le_rfl))
     (u _ _ _ hb le_rfl ?_)
   simp only [stretch,Int.cast_add,Int.cast_one,add_mul,one_mul]
   exact Set.Ioc_subset_Ioc le_rfl (hlen.trans (by gcongr))
 refine (Growth.AlmostLE.of_le ((St.cast_le _ ..).mpr q)).trans
   (P.span_le_r _ ⟨2*max C 0,fun i=> ?_⟩ _ hA ?_)
 · rw [Pi.add_apply]
   rw [abs_of_nonneg (add_nonneg (k n i).1 (k (n+1) i).1),two_mul]
   exact add_le_add (k n i).2 (k (n+1) i).2
 intro i
 rw [Pi.add_apply]
 unfold F
 split_ifs with h₁ h₂ h₂
 · simp only [Set.mem_Ioo,site,Int.cast_add,Int.cast_one] at h₁ h₂
   exfalso
   linarith [h₁.1,h₂.2]
 · rw [add_zero,St.cast_max,St.cast_zero]
   exact Growth.AlmostLE.max_lub (h _ i h₁) (hn i)
 · rw [zero_add,St.cast_max,St.cast_zero]
   exact Growth.AlmostLE.max_lub (h _ i h₂) (hn i)
 · rw [zero_add,St.cast_zero]
   exact hn i
end Rib
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
def byte (a i:ℕ):=a/2^i % 2
lemma byte_sum {a n:ℕ} (ha:a≤2^n):
  a= ∑i:Fin (n+1),2^i.val*byte a i.val:=by
 induction n generalizing a with
 | zero=>interval_cases a<;> simp [byte]
 | succ n ih=>
  rw [pow_succ] at ha
  have h:=ih (a:=a/2) (by omega)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,byte,pow_succ',pow_zero,Nat.div_one,one_mul,
   mul_assoc, ←Nat.div_div_eq_div_mul, ←Finset.mul_sum]
  unfold byte at h
  rw [←h]
  omega
lemma box_digits [Fintype S] [Nonempty S] [DecidableEq S]
   {L:Layout S X} {g:X→ℕ} {n:ℕ} (hg:L.Pure g) (ha: ∀x,g x≤2^n):
   ∃(d:(S→Fin (n+1))→ℕ) (f:(S→Fin (n+1))→X→ℕ),
     (∀i,Box L (f i))∧
     ∀x,g x= ∑i,d i*f i x:=by
 obtain ⟨G,hG,b,e⟩:=bounded_factors hg ha
 refine ⟨fun i=> ∏s,2^(i s).val,fun i x=> ∏s,byte (G s x) (i s).val, ?_, ?_⟩
 · intro i
   refine ⟨Layout.pure_prod (fun s _=>((hG s).then_apply (fun z=>byte z _)).pure),
     fun x=>Finset.prod_le_one (fun _ _=>by unfold byte;omega)⟩
 intro x
 rw [e,Finset.prod_congr rfl (fun i _=>byte_sum (b i x)),Fintype.prod_sum]
 simp [Finset.prod_mul_distrib]
variable [Fintype V] [Nonempty V]
lemma Market.quote_many {M:Layout V A} {b:ℝ}
  {I:Type} [Fintype I] {u:I→A→UnitAddCircle} {n e:ℕ}
  (hd:Fintype.card I≤(n+1)^e) (h: ∀i,P.Quote M (u i) b):
  P.Quote M (fun a=> ∑i,u i a) (b+P.spread*e*log (n+1)):=by
 have he:fmt I≤e*log (n+1):=by
  rw [←Real.log_pow,fmt,Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hc|hc
  · simpa [hc] using Real.log_nonneg (show (1:ℝ)≤(n+1)^e from one_le_pow₀ (by simp))
  exact Real.log_le_log (by positivity) (by exact_mod_cast hd)
 refine (quote_sum (card_le_bits _) h).mono ?_
 have hl:0<log 2:=Real.log_pos (by norm_num)
 have hle:=mul_le_mul_of_nonneg_left ((bits_le I).trans
  (mul_le_mul_of_nonneg_left he (by norm_num))) P.fee_pos.le
 unfold spread
 apply le_of_mul_le_mul_right _ hl
 field_simp
 <;>linarith only [hle]
namespace Session
variable [Fintype S] [Nonempty S] [Fintype X]
lemma mulL (x y:K):AddMonoidHom.mulLeft x y=x*y:=rfl
lemma ask_many (s:Session P K) {L:Layout S X} {T:X→K}
  (ht:T≠0) {M:Layout V A} {g:A×X→ℕ} {χ β}
  (hg:((M.map P.inc).prod L).Pure g)
  (hχ:Admits s.v χ β)
  {n e:ℕ} (ha: ∀x,g x≤2^(e*n))
  {z:K} (hb: ∀x d,d≤ g x→s.v (d•z)≤1):
  P.Quote M (reply g (χ.comp (AddMonoidHom.mulLeft z)) T)
    (s.q L T+s.k* β+P.spread*(e*Fintype.card S:ℕ)*log (n+1)):=by
 classical
 obtain ⟨d,f,hf,eq⟩:=box_digits hg ha
 have hc:Fintype.card (S→Fin (e*n+1))≤(n+1)^(e*Fintype.card S):=by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  gcongr
  rw [add_comm _ 1,add_comm n 1]
  exact_mod_cast (one_add_mul_le_pow (by omega:(-2:ℤ)≤n) e)
 have H i:
    P.Quote M (reply (f i) (χ.comp (AddMonoidHom.mulLeft (d i•z))) T)
     (s.q L T+s.k* β):=by
  by_cases hz: ∀x,f i x=0
  · exact fun τ=> .inl (fun a=>by simpa [reply,hz] using (err_pos τ).le)
  push Not at hz
  obtain ⟨x,hx⟩:=hz
  have hd:d i≤ g x:=by
    rw [eq]
    exact le_trans (by exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx):d i≤d i*f i x)
     (Finset.single_le_sum (fun j _=>Nat.zero_le (d j*f j x)) (Finset.mem_univ i))
  have hb' :s.v (d i•z)≤exp 0:=by simpa using hb x _ hd
  exact (s.ask ht (hf i) (hχ.mul hb')).mono (by linarith)
 refine (Market.quote_many hc H).adjust ?_ le_rfl
 intro a
 simp only [reply,AddMonoidHom.comp_apply,mulL,smul_mul_assoc,
  map_nsmul,smul_smul,eq,Finset.sum_smul]
 rw [Finset.sum_comm]
 simp only [mul_comm]
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
def goods (S K:Type) [Field K]:Submonoid (Obj K S) where
 carrier:={o | o≠0}
 one_mem' :=one_ne_zero
 mul_mem' :=mul_ne_zero
abbrev Goods (S K:Type) [Field K]:=(goods S K:Type _)
def pack [Finite X] (L:Layout S X) {T:X→K} (h:T≠0):Goods S K:=
 ⟨(Raw.of L T).obj,Raw.obj_ne.mpr h⟩
lemma pack_mul [Finite X] [Finite Y] (L:Layout S X) (N:Layout S Y)
 {T:X→K} {U:Y→K} (h:T≠0) (k:U≠0):
 pack L h*pack N k= pack (L.prod N) (tmul_ne_zero h k):=rfl
lemma pack_pow [Finite X] (L:Layout S X) {T:X→K} (h:T≠0) (n:ℕ):
  pack L h^n= pack (L.pow n) (tpow_ne_zero h n):=by
 apply Subtype.ext
 rw [SubmonoidClass.coe_pow]
 exact (Raw.power_obj (Raw.of L T) n).symm
lemma presentation (g:Goods S K):
  ∃(X:Type) (_:Fintype X) (L:Layout S X) (T:X→K) (h:T≠0),
   g= pack L h:=by
 obtain ⟨r,hr⟩:=Obj.exists_rep g.val
 have:r.obj≠0:=hr.symm ▸ (show g.val≠0 from g.property)
 exact ⟨_,Fintype.ofFinite _,r.lay,r.val,Raw.obj_ne.mp this,Subtype.ext hr.symm⟩
section Descend
variable (f:{X:Type}→ [Fintype X]→Layout S X→(X→K)→ℝ)
def descend (g:Goods S K):ℝ:=
 sInf {v | ∃(X:Type) (_:Fintype X) (L:Layout S X) (T:X→K) (h:T≠0),
  g= pack L h∧v= f L T}
lemma descend_pack
  (hf: ∀{X Y} [Fintype X] [Fintype Y] {L:Layout S X} {N:Layout S Y}
   {T U},T≠0→U≠0→ ∀e:X≃Y,L.Local N e→
   (∀x,T x=U (e x))→f N U≤ f L T)
  [Fintype X] (L:Layout S X) {T:X→K} (ht:T≠0):
  descend f (pack L ht)= f L T:=by
 apply IsLeast.csInf_eq
 refine ⟨⟨_,_,L,T,ht,rfl,rfl⟩, ?_⟩
 rintro _ ⟨Y,_,N,U,hu,eq,rfl⟩
 have hr:(Raw.of N U).obj=(Raw.of L T).obj:=congrArg Subtype.val eq.symm
 obtain ⟨e,he,h⟩:=Raw.iso_of hr (Raw.obj_ne.mpr hu)
 exact hf hu ht e he h
end Descend
def size:Goods S K→ℝ:=descend (fun {X} _ _ _=>fmt X)
lemma size_pack [Finite X] (L:Layout S X) {T:X→K} (ht:T≠0):
  size (pack L ht)= fmt X:=by
 let:=Fintype.ofFinite X
 unfold size
 refine descend_pack _ ?_ L ht
 intro X Y _ _ L N T U _ _ e _ _
 unfold fmt
 rw [Nat.card_congr e]
lemma size_nonneg (a:Goods S K):0≤ size a:=by
 obtain ⟨X,_,L,T,ht,rfl⟩:=presentation a
 rw [size_pack]
 exact fmt_nonneg X
lemma size_mul (a b:Goods S K):size (a*b)= size a+size b:=by
 obtain ⟨X,_,L,T,ht,rfl⟩:=presentation a
 obtain ⟨Y,_,N,U,hu,rfl⟩:=presentation b
 have:=nonempty_tensor ht
 have:=nonempty_tensor hu
 rw [pack_mul,size_pack,size_pack,size_pack]
 simp only [fmt,Fintype.card_prod,Nat.card_eq_fintype_card,Nat.cast_mul]
 rw [Real.log_mul (by positivity) (by positivity)]
def name {S'} (f:S→S'):Goods S K →*Goods S' K:=
 ((Obj.map f).toMonoidHom.comp (goods _ _).subtype).codRestrict (goods _ _)
  (fun g=>mt (Obj.map_eq_zero f _).mp g.property)
lemma name_pack {S'} (f:S→S') [Finite X] (L:Layout S X)
 {T:X→K} (ht:T≠0):name f (pack L ht)= pack (L.map f) ht:=rfl
namespace Session
variable (s:Session P K)
def high:Goods S K→ℝ:=descend (fun _ T=>s.ht T)
lemma ht_le [Finite X] {T:X→K} (ht:T≠0)
  {b:ℝ} (h: ∀x,s.v (T x)≤exp b):
  s.ht T≤b:=by
 obtain ⟨x,_,e⟩:=(s.ht_spec ht).2
 exact Real.exp_le_exp.mp (e ▸ h x)
lemma high_pack [Finite X] (L:Layout S X) {T:X→K} (ht:T≠0):
  s.high (pack L ht)= s.ht T:=by
 let:=Fintype.ofFinite X
 refine descend_pack _ ?_ L ht
 intro X Y _ _ L N T U ht hu e _ h
 refine s.ht_le hu ?_
 rintro y
 obtain ⟨x,rfl⟩:=e.surjective y
 rw [←h]
 exact (s.ht_spec ht).1 x
lemma high_mul (a b:Goods S K):s.high (a*b)= s.high a+s.high b:=by
 obtain ⟨X,_,L,T,ht,rfl⟩:=presentation a
 obtain ⟨Y,_,N,U,hu,rfl⟩:=presentation b
 rw [pack_mul,high_pack,high_pack,high_pack]
 obtain ⟨h1,x,_,hx⟩:=s.ht_spec ht
 obtain ⟨h2,y,_,hy⟩:=s.ht_spec hu
 apply le_antisymm
 · refine s.ht_le (tmul_ne_zero ht hu) (fun a=> ?_)
   rw [tmul_apply,map_mul,Real.exp_add]
   exact mul_le_mul (h1 _) (h2 _) (s.v.nonneg _) (Real.exp_pos _).le
 · have h:=(s.ht_spec (tmul_ne_zero ht hu)).1 (x,y)
   rwa [tmul_apply,map_mul,hx,hy,←Real.exp_add,Real.exp_le_exp] at h
def raw:Goods S K→ℝ:=descend (fun L T=>s.q L T)
variable [Fintype V] [Nonempty V]
lemma raw_pack [Fintype X] (L:Layout S X) {T:X→K} (ht:T≠0):
  s.raw (pack L ht)= s.q L T:=by
 refine descend_pack _ ?_ L ht
 intro X Y _ _ L N T U ht hu e he h
 exact s.q_iso_le hu ht e he (fun x=>(h x).symm)
lemma raw_inc (a b:Goods S K):
   s.k*s.high b≤ s.raw (a*b)-s.raw a∧
   s.raw (a*b)-s.raw a≤ s.k*s.high b+P.spread*size b:=by
 obtain ⟨X,_,L,T,ht,rfl⟩:=presentation a
 obtain ⟨Y,_,N,U,hu,rfl⟩:=presentation b
 rw [pack_mul,raw_pack,raw_pack,high_pack,size_pack]
 constructor
 · linarith only [s.q_inc_lower L N ht hu]
 · linarith only [s.q_inc_upper L N ht hu]
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
variable {V S:Type} {P:Market V S} {E F:Type*} [CommMonoid E] [CommMonoid F]
inductive Rate (P:Market V S):(ℕ→E)→Stock E→Prop
| one:Rate P (fun _=>1) 0
| pow {k:ℕ→ℕ} {r:ℝ} (h:Tendsto (fun n=>P.ρ n*k n) P.ultra (𝓝 r))
 (e:E):Rate P (fun n=>e^k n) (r•lot e)
| mul {a b x y} (ha:Rate P a x) (hb:Rate P b y):
 Rate P (fun n=>a n*b n) (x+y)
namespace Rate
variable {a b:ℕ→E} {x y:Stock E}
lemma prod {ι:Type*} {a:ι→ℕ→E} {x:ι→Stock E} {s:Finset ι}
  (h: ∀i∈ s,Rate P (a i) (x i)):
  Rate P (fun n=> ∏i∈ s,a i n) (∑i∈ s,x i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [Finset.prod_empty,Finset.sum_empty];exact one
 | insert i s hi ih=>
  simp only [Finset.prod_insert hi,Finset.sum_insert hi]
  exact (h i (by simp)).mul (ih (fun j hj=>h j (by simp [hj])))
lemma map (h:Rate P a x) (f:E →*F):
  Rate P (fun n=>f (a n)) (ship f x):=by
 induction h with
 | one=>simp only [map_one,map_zero];exact one
 | pow h e=>
  simp only [map_pow,map_smul,ship_lot]
  exact pow h _
 | mul _ _ ia ib=>simpa only [map_mul,map_add] using ia.mul ib
lemma cost (h:Rate P a x) (p:E→ℝ)
  (hp: ∀a b,p (a*b)= p a+p b):
  Tendsto (fun n=>P.ρ n*p (a n)) P.ultra (𝓝 (bill p x)):=by
 have h0:=hp 1 1
 rw [mul_one] at h0
 have h1:p 1=0:=by linarith only [h0]
 have hk a (k:ℕ):p (a^k)=k*p a:=by
  induction k with
  | zero=>simp [h1]
  | succ k ih=>rw [pow_succ,hp,ih,Nat.cast_succ,add_mul,one_mul]
 induction h with
 | one=>simp [h1]
 | pow h e=>simpa [hk,←mul_assoc] using h.mul_const (p e)
 | mul _ _ ia ib=>simpa only [hp,mul_add,map_add] using ia.add ib
lemma nonneg (h:Rate P a x):0≤x:=by
 induction h with
 | one=>rfl
 | pow h e=>
  exact smul_nonneg (ge_of_tendsto' h (fun n=>mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _))) (lot_nn _)
 | mul _ _ ia ib=>exact add_nonneg ia ib
lemma normal (h:Rate P a x):
  ∀ᶠ s:Finset E in atTop, ∃k:E→ℕ→ℕ,
    (∀e,Tendsto (fun n=>P.ρ n*k e n) P.ultra (𝓝 (x e)))∧
    ∀n,a n= ∏e∈ s,e^k e n:=by
 classical
 induction h with
 | one=>
  exact Eventually.of_forall (fun _=>⟨fun _ _=>0,by simp⟩)
 | @pow k r h e=>
  filter_upwards [eventually_finset_mem_atTop e] with s hs
  refine ⟨fun i n=>if e= i then k n else 0,fun i=> ?_,fun n=> ?_⟩
  · by_cases he:e= i
    · simpa [lot_apply,he] using h
    · simp [lot_apply,he]
  · simp [hs]
 | mul _ _ ia ib=>
  filter_upwards [ia,ib] with s h g
  obtain ⟨k,hk,ek⟩:=h
  obtain ⟨l,hl,el⟩:=g
  refine ⟨fun e n=>k e n+l e n,fun e=> ?_,fun n=> ?_⟩
  · simpa [mul_add] using (hk e).add (hl e)
  · simp [ek,el,pow_add,Finset.prod_mul_distrib]
lemma equalize (h:Rate P a x) (g:Rate P b x):
  ∃c d,Rate P c 0∧Rate P d 0∧ ∀n,a n*c n=b n*d n:=by
 obtain ⟨s,⟨k,hk,ek⟩,l,hl,el⟩:=(h.normal.and g.normal).exists
 have aux {k l:E→ℕ→ℕ}
   (hk: ∀e,Tendsto (fun n=>P.ρ n*k e n) P.ultra (𝓝 (x e)))
   (hl: ∀e,Tendsto (fun n=>P.ρ n*l e n) P.ultra (𝓝 (x e))):
   Rate P (fun n=> ∏e∈ s,e^(l e n-k e n)) 0:=by
  have hdiff e:
     Tendsto (fun n=>P.ρ n*(l e n-k e n:ℕ)) P.ultra (𝓝 0):=by
   have lim:=((hl e).sub (hk e)).max (tendsto_const_nhds (x:=0))
   rw [sub_self,max_self] at lim
   refine lim.congr (fun n=> ?_)
   change max (P.ρ n*(l e n:ℝ)-P.ρ n*(k e n:ℝ)) 0=_
   rcases le_total (k e n) (l e n) with he | he
   · rw [Nat.cast_sub he,mul_sub,max_eq_left]
     exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (P.ρpos n).le)
   · rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero,max_eq_right]
     exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (P.ρpos n).le)
  simpa using prod (s:=s) (fun e _=>pow (hdiff e) e)
 refine ⟨_,_,aux hk hl,aux hl hk,fun n=> ?_⟩
 simp only [ek,el,←Finset.prod_mul_distrib,←pow_add,show ∀i j:ℕ,i+(j-i)= max i j from by omega]
 simp [max_comm]
end Rate
lemma Market.exists_rate (P:Market V S) {r:ℝ} (hr:0≤r):
  ∃k:ℕ→ℕ,Tendsto (fun n=>P.ρ n*k n) P.ultra (𝓝 r):=by
 refine ⟨fun n=> ⌊r/P.ρ n⌋₊, ?_⟩
 have h:=tendsto_const_nhds.sub (a:=r) P.ρsmall
 rw [sub_zero] at h
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  (fun n=>by
   have u:=(div_lt_iff₀ (P.ρpos n)).mp (Nat.lt_floor_add_one (r/P.ρ n))
   linarith only [u])
  (fun n=>by
   rw [mul_comm]
   exact (le_div_iff₀ (P.ρpos n)).mp (Nat.floor_le (div_nonneg hr (P.ρpos n).le)))
lemma Market.realize (P:Market V S) {x:Stock E} (hx:0≤x):
  ∃a,Rate P a x:=by
 choose k hk using fun e=>P.exists_rate (hx e)
 rw [(on_support x).expand]
 exact ⟨_,Rate.prod (fun e _=>Rate.pow (hk e) e)⟩
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Flow (Ctx Test)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S} {I α:Type} [Fintype I]
variable [Laws P]
lemma grouped (x:Desk P α) (v:FinPlace F) (k:ℕ) (s:ℝ)
  (f:α→I→𝓞 K) (cost:ℝ)
  (h: ∀i,Local.AddBound x v k s (fun a=>f a i) cost)
  (t):
  x.ctx.Q (some v) 0 (t+Test.exact s (mods (v.1.val^k) f))≤
   x.ctx.Q (some v) 0 t+Fintype.card I*cost:=by
 classical
 let U (i:I):Test (ports S (some v)) α:=
  Test.exact s fun a=>mods (v.1.val^k) f a i
 have le (b:Finset I):x.ctx.Q (some v) 0 (t+ ∑i∈b,U i)≤
   x.ctx.Q (some v) 0 t+b.card*cost:=by
  induction b using Finset.induction_on with
  | empty=>simp
  | @insert i b hi ih=>
   rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_comm (U i), ←add_assoc]
   refine (h i _).trans ?_
   rename_i hx1 hx2 hx3 hx4 hx5 hx6;letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=Setup.flow P;
let _s1:=Cash.Proof.eps;
let _s2:=Cash.Proof.z;
let _s3:=Desk.ctx x;
let _s4:=Cash.Proof.normAtom cost;
let _s5:=ports S (some v);
let _s6:=some v;
let _s7:=Cash.Proof.azl _s2;
let _s8:=Nat.cast (Finset.card b)*cost;
let _s9:=Flow.ports _s0 _s6;
let _s10:=Cash.Proof.pre cost (nat_lit 1) _s1;
let _s11:=Nat.cast (Finset.card b+OfNat.ofNat (nat_lit 1));
let _s12:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s1;
let _s13:=Nat.cast (Finset.card b);
let _s14:=Cash.Proof.epsL _s10;
let _s15:=Nat.cast (OfNat.ofNat (nat_lit 1));
let _s16:=_s11*cost;
let _s17:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s10;
let _s18:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s10;
let _s19:=Cash.Proof.normAtom _s13;
let _s20:=Cash.Proof.cLeaf _s10 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s21:=Cash.Proof.pre _s13 (nat_lit 1) _s1;
let _s22:=Cash.Proof.pre _s13 (nat_lit 1) _s10;
let _s23:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s21;
let _s24:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s22;
let _s25:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s22;
let _s26:=Cash.Proof.cLeaf _s22 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s27:=Cash.Proof.node _s12 _s23;
let _s28:=Cash.Proof.node _s17 _s24;
let _s29:=Cash.Proof.node _s18 _s25;
let _s30:=Ctx.Q _s3 _s6 (OfNat.ofNat (nat_lit 0)) t;
let _s31:=Cash.Proof.normAtom _s30;
let _s32:=Cash.Proof.pre _s30 (nat_lit 1) _s1;
let _s33:=_s30+_s8;
let _s34:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s32;
let _s35:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s32;
let _s36:=Cash.Proof.cLeaf _s32 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s37:=_s30+_s16;
let _s38:=Cash.Proof.node _s25 _s35;
let _s39:=Cash.Proof.mLeaf _s21 _s10 _s22 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preL _s13 _s1 _s10 _s10 (nat_lit 1) _s14) (Eq.refl true);
let _s40:=Cash.Proof.node _s28 _s34;
let _s41:=Cash.Proof.node _s29 _s35;
let _s42:=Ctx.Q _s3 _s6 (OfNat.ofNat (nat_lit 0)) (t+ ∑x∈b,U x);
let _s43:=Cash.Proof.normAtom _s42;
let _s44:=_s42+cost;
let _s45:=Cash.Proof.pre _s42 (nat_lit 1) _s1;
let _s46:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s45;
let _s47:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s45;
let _s48:=Cash.Proof.node _s18 _s47;
let _s49:=Cash.Proof.node _s34 _s47;
let _s50:=Cash.Proof.node _s35 _s46;
let _s51:=Cash.Proof.node _s25 _s50;
let _s52:=Cash.Proof.node _s24 _s49;
Classical.byContradiction fun (h: ¬_s44≤_s37)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s51 _s52 _s2 (Cash.Proof.certify Cash.Proof.Kind.ge _s42 _s33 _s51 (Cash.Proof.normSub _s33 _s42 _s38 _s46 _s51 (Cash.Proof.normAdd _s30 _s8 _s35 _s25 _s38 _s31 (Cash.Proof.normMul _s13 cost _s23 _s18 _s25 _s19 _s4 _s39) (Cash.Proof.ajs _s35 _s25)) (Cash.Proof.normNeg _s42 _s47 _s46 _s43 (Cash.Proof.cLeaf _s45 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.left1 _s25 _s35 _s46 _s50 _s51 (Cash.Proof.aj _s35 _s46) (Cash.Proof.aj _s25 _s50))) ih) (Cash.Proof.certify Cash.Proof.Kind.gt _s37 _s44 _s52 (Cash.Proof.normSub _s44 _s37 _s48 _s40 _s52 (Cash.Proof.normAdd _s42 cost _s47 _s18 _s48 _s43 _s4 (Cash.Proof.ajs _s47 _s18)) (Cash.Proof.normNeg _s37 _s41 _s40 (Cash.Proof.normAdd _s30 _s16 _s35 _s29 _s41 _s31 (Cash.Proof.normMul _s11 cost _s27 _s18 _s29 (Eq.trans (Cash.Rules.castNatAdd (Finset.card b) (OfNat.ofNat (nat_lit 1))) (Cash.Proof.normAdd _s13 _s15 _s23 _s12 _s27 _s19 (Cash.Proof.normNat (nat_lit 1)) (Cash.Proof.ajs _s23 _s12))) _s4 (Cash.Proof.mulL _s12 _s23 _s18 _s18 _s25 _s29 (Cash.Proof.mLeaf _s1 _s10 _s10 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s14 (Eq.refl true)) _s39 (Cash.Proof.aj _s18 _s25))) (Cash.Proof.ajs _s35 _s29)) (Cash.Proof.both _s29 _s35 _s28 _s34 _s2 _s2 _s2 (Cash.Proof.both _s18 _s25 _s17 _s24 _s2 _s2 _s2 _s20 _s26 _s7) _s36 _s7)) (Cash.Proof.both _s18 _s47 _s28 _s34 _s24 _s49 _s52 (Cash.Proof.right0 _s17 _s24 _s18 _s2 _s24 _s20 (Cash.Proof.azl _s24)) (Cash.Proof.ajs _s47 _s34) (Cash.Proof.aj _s24 _s49))) (Cash.Proof.negLE ℝ _s44 _s37 h)) (Cash.Proof.both _s25 _s50 _s24 _s49 _s2 _s2 _s2 _s26 (Cash.Proof.both _s35 _s46 _s34 _s47 _s2 _s2 _s2 _s36 (Cash.Proof.cLeaf _s45 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) _s7) _s7)))
 rw [←Finset.card_univ]
 refine (x.ctx.Q_mono _ _ ?_).trans (le Finset.univ)
 apply add_le_add le_rfl
 exact Test.exact_le.mpr fun _ _ a=>
  funext fun i=>a.eq (Test.le_sum (T:=U) (Finset.mem_univ i))
lemma grouped0 (x:Desk P α) (v:FinPlace F) (k:ℕ) (s:ℝ)
  (f:α→I→𝓞 K) (cost:ℝ)
  (h: ∀i,Local.AddBound x v k s (fun a=>f a i) cost)
  :x.ctx.Q (some v) 0 (Test.exact s (mods (v.1.val^k) f))≤
   Fintype.card I*cost:=by
 simpa using grouped x v k s f cost h 0
lemma charge (x:Desk P α) (v:FinPlace F) (k:ℕ) {s:ℝ} (hs:0< s)
  (f:α→I→𝓞 K) (hf:Function.Injective f) (cost:ℝ)
  (h: ∀i,Local.AddBound x v k s (fun a=>f a i) (s*cost)):
  x.e≤Config.rangeLog (highs (v.1.val^k) f)+Fintype.card I*cost:=by
 let q:=v.1.val^k
 have h₁:=grouped x v k s f _ h (Test.exact s (highs q f))
 rw [←Ctx.Q_pair,x.ctx.Q_exact_inj (some v) 0 (f:=fun a=>(highs q f a,mods q f a)) (fun _=>hs.le)
  (fun _ _ e=>hf (recover_many (Prod.mk.inj e).2 (Prod.mk.inj e).1))] at h₁
 change (∑_:Unit,(s-0)*x.e)≤_ at h₁
 rw [Fintype.sum_unique,sub_zero] at h₁
 have h₂:=(Flow.Laws.aligned x.ctx (some v) _ hs.le _).trans
  (mul_le_mul_of_nonneg_left (x.H_le (highs q f)) hs.le)
 nlinarith
variable [IsGalois ℚ K] [Rebates P]
lemma one_cap (ι:K →+* F) (m:ℕ) (p:Nat.Primes) (hp: ¬(p.val:ℤ)∣discr K)
  (x:Batch P K) (b:Band) (hb:b.b≤2*b.a) (tag:x.Tagged ι b m)
  (budget:ℝ)
  (high:Config.rangeLog (highs (p.val^m) x.signal)≤
   x.N*(budget-finrank ℚ K*log (p.val^m:ℕ))):
  x.e≤budget-m*b.ell:=by
 have lp:0<log p.val:=log_pos (by rename_i hx1 hx2 hx3 hx4 hx5 hx6 hx7;letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=Cash.Proof.z;
let _s1:=Cash.Proof.eps;
let _s2:=Nat.cast (Subtype.val p);
let _s3:=Cash.Proof.normAtom _s2;
let _s4:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s1;
let _s5:=Nat.cast (OfNat.ofNat (nat_lit 2));
let _s6:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _s1;
let _s7:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s1;
let _s8:=Cash.Proof.pre _s2 (nat_lit 1) _s1;
let _s9:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s8;
let _s10:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s8;
let _s11:=Cash.Proof.node _s6 _s10;
let _s12:=Cash.Proof.node _s7 _s9;
let _s13:=Cash.Proof.node _s4 _s10;
Classical.byContradiction fun (h: ¬OfNat.ofNat (nat_lit 1)<_s2)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s12 _s13 _s0 (Cash.Proof.certify Cash.Proof.Kind.ge _s2 (OfNat.ofNat (nat_lit 1)) _s12 (Cash.Proof.normSub (OfNat.ofNat (nat_lit 1)) _s2 _s7 _s9 _s12 Cash.Proof.normOne (Cash.Proof.normNeg _s2 _s10 _s9 _s3 (Cash.Proof.cLeaf _s8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.aj _s7 _s9)) (Cash.Proof.negLT ℝ (OfNat.ofNat (nat_lit 1)) _s2 h)) (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _s7 _s11 _s13 (Cash.Proof.hpos (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.certify Cash.Proof.Kind.ge _s5 _s2 _s11 (Cash.Proof.normSub _s2 _s5 _s10 _s6 _s11 _s3 (Cash.Proof.normNeg _s5 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _s1) _s6 (Cash.Proof.normNat (nat_lit 2)) (Cash.Proof.cLeaf _s1 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.ajs _s10 _s6)) (Cash.Proof.sendCmp ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (OfNat.ofNat (nat_lit 2)) (Subtype.val p) (Nat.Prime.two_le (Subtype.property p)))) (Cash.Proof.right0 _s6 _s10 _s7 _s4 _s13 (Cash.Proof.aLeaf _s1 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.aj _s4 _s10))) (Cash.Proof.both _s7 _s9 _s4 _s10 _s0 _s0 _s0 (Cash.Proof.cLeaf _s1 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.cLeaf _s8 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.azl _s0)))))
 obtain ⟨s,hs,h⟩:=exists_between (div_pos lp b.pos')
 let v:FinEmb F p:=Classical.ofNonempty
 have c:=charge x.desk ⟨p,v⟩ m hs x.signal x.inj _ (fun i=>
  (Rebates.rebate K p hp v).tag _ b hb m ι _ (tag i) s hs ((lt_div_iff₀ b.pos').mp h))
 rw [Nat.cast_pow,log_pow] at high
 change x.desk.e≤Config.rangeLog (highs (p.val^m) x.signal)+x.N*_ at c
 rw [Batch.e,div_le_iff₀ x.N_pos]
 nlinarith
variable (P)
theorem caps (ι:K →+* F) (m:ℕ): ∃T:ℝ,0≤T∧Caps P ι m T:=by
 obtain ⟨n,h,hn⟩:=Nat.exists_infinite_primes ((discr K).natAbs+1)
 let p:Nat.Primes:=⟨n,hn⟩
 have hp: ¬(p.val:ℤ)∣discr K:=by
   intro d
   have:n≤(discr K).natAbs:=Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero K)
   exact Nat.not_lt_of_ge this h
 obtain ⟨T,hT⟩:=safe_exists (K:=K) (pow_pos p.property.pos m)
 refine ⟨T,hT.nn,?_,?_⟩
 · intro x b hb tag w hw
   have:=x.desk.finite
   have:=x.desk.nonempty
   apply one_cap ι m p hp x b hb tag
   (simp only [Batch.N] at*; nlinarith [hT.box (scale_guard w T) x.signal hw])
 · intro x b hb tag w hw
   have:=x.desk.finite
   have:=x.desk.nonempty
   exact one_cap ι m p hp x b hb tag _ (hT.rms w x.signal hw)
end OAI.NumberTheory.RankCircuits.DES
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pM3
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Window
structure Dial where
 n:(fixed ℕ)
 large:(pM3 2 1 (n:(fixed ℝ)))
 test:Testable (HFin n)
instance (d:Dial):Testable (HFin d.n):=d.test
namespace Dial
variable (D:Dial)
abbrev Arc:=HFin D.n
abbrev mesh (d:ℝ) (hd:0<d):Mesh where
 d:=d
 hd:=hd
 n:=D.n
 inf:=D.large
 test:=D.test
abbrev shell (p:Nat.Primes):=D.mesh (logp p) (logp_pos _)
end Dial
structure Fleet (D:Dial) (S:Set Nat.Primes) (θ:Nat.Primes→ℝ) where
 rib: ∀p∈ S,Rib (D.shell p) (θ p)
def Fleet.tracks {D S θ} (F:Fleet D S θ):Tracks S θ:=
 ⟨fun p hp=>(F.rib p hp).rail⟩
structure Chart (D:Dial) where
 q:Strip
 r:Strip
 p:PPIdx
namespace Chart
variable {D:Dial} (C:Chart D)
abbrev mesh:=D.shell C.p.1
def start:=max C.q.x (C.r.x-shift C.p)
def stop:=min (C.q.x+C.q.ℓ) (C.r.x+C.r.ℓ-shift C.p)
lemma short:C.stop<C.start+C.mesh.d:=by
 change C.stop<C.start+logp C.p.1
 refine lt_of_le_of_lt (min_le_left ..) ?_
 unfold start
 exact add_lt_add_of_le_of_lt (le_max_left ..) (by linarith [C.q.short,half_le_logp C.p.1])
lemma meet:C.q.meet C.r C.p= Set.Ioc C.start C.stop:=by
 ext x
 simp only [Strip.meet,Strip.band,Set.mem_ofPred,Set.mem_Ioc,start,stop]
 simp only [max_lt_iff,le_min_iff,sub_lt_iff_lt_add,le_sub_iff_add_le]
 tauto
def rise (i:D.Arc):(fixed ℤ):=
 (Prog.read _ (fun ρ=>ℤ) (fun ρ=>Int.ceil (((Assembly.Chart.start C)-((↑(Fin.val ρ.2):ℝ)*((Assembly.Mesh.d (Assembly.Chart.mesh C))/(↑ρ.1.2:ℝ))))/(Assembly.Mesh.d (Assembly.Chart.mesh C)))) (Prog.push _ (fun ρ=>Fin ρ.2) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty D.1) i) (fixed ℤ) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ D.1 _ (rep_std _ ℕ) (fun y4 h5=>discharge _ _ _ i _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5)) (fun r6 y7 h8=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r6)) h8) (rep_std _ ℤ)))))))
def lo (i:D.Arc):(fixed ℝ):=C.mesh.left i+(C.rise i:(fixed ℝ))*std C.mesh.d
def hi (i:D.Arc):=C.lo i+std (shift C.p)
def Hit (i:D.Arc):Prop:=C.lo i+C.mesh.ℓ≤ std C.stop
open ShelfModel
set_option maxHeartbeats 1300000 in
private theorem rr57 {j:Stage} {N:Sample→ℕ} {i:D.Arc}
  {A: ∀l,Fin (N l)} (h:Rep j D.n N) (k:Rep j i A):
  Rep j (C.rise i) (fun l=> ⌈(C.start-(A l).val*(C.mesh.d/(N l:ℝ)))/C.mesh.d⌉):=by
 have u:=models_push Unit (fun _=>ℕ) (fixed ℕ) Prog.empty D.n
  (fun _=>()) N (models_empty (j:=j)) h
 have w:=models_push (Sigma fun _:Unit=>ℕ) (fun ρ=>Fin ρ.2)
  D.Arc (Prog.push Unit (fun _=>ℕ) (fixed ℕ) Prog.empty D.n) i
  (fun l=>⟨(),N l⟩) A u k
 unfold rise
 exact rep_read (Sigma (fun ρ:Sigma (fun _:Unit=>ℕ)=>Fin ρ.2))
  (fun _=>ℤ) (fun ρ=>Int.ceil (((Assembly.Chart.start C)-((↑(Fin.val ρ.2):ℝ)*((Assembly.Mesh.d (Assembly.Chart.mesh C))/(↑ρ.1.2:ℝ))))/(Assembly.Mesh.d (Assembly.Chart.mesh C))))
  _ (fixed ℤ) _ (fun l=>⟨⟨(),N l⟩,A l⟩) w
private theorem left57 {j:Stage} {N:Sample→ℕ} {i:D.Arc}
  {A: ∀l,Fin (N l)} (h:Rep j D.n N) (k:Rep j i A):
  Rep j (C.mesh.left i) (fun l=>(A l).val*(C.mesh.d/(N l:ℝ))):=
 pm (phnat (rep_hval h k)) (pd (rep_std _ C.mesh.d) (phnat h))
lemma hit_legal:Legal C.Hit:=by
 obtain ⟨j,N,h⟩:=exists_rep_hy D.n
 let W l:=C.mesh.d/(N l:ℝ)
 let X l (i:Fin (N l)):ℝ:=i.val*W l
 let Z l i:= ⌈(C.start-X l i)/C.mesh.d⌉
 obtain ⟨p,b⟩:=(rep_arr (rep_hfin h) (rep_std j Prop)).exists_represented
  (fun l i=>X l i+(Z l i:ℝ)*C.mesh.d+W l≤C.stop)
 apply IsPredicate.legal
 refine ⟨p,fun i=> ?_⟩
 obtain ⟨r,A,g⟩:=(rep_hfin h).exists_rep i
 have u:=h.reidx r
 have a:=pa (C.left57 u g) (pm (phint (C.rr57 u g)) (rep_std _ C.mesh.d))
 have d:=pd (rep_std _ C.mesh.d) (phnat (α:=ℝ) u)
 exact (ple (pa a d) (rep_std _ C.stop)).trans
  (rep_truth (rep_ieval (rep_hfin u) (rep_std _ Prop) (b.reidx r) g)).symm
lemma lo_bound (i:D.Arc):std C.start≤C.lo i:=by
 obtain ⟨j,N,h⟩:=exists_rep_hy D.n
 obtain ⟨r,A,g⟩:=(rep_hfin h).exists_rep i
 have u:=h.reidx r
 apply (ple (rep_std _ C.start)
  (pa (C.left57 u g) (pm (phint (C.rr57 u g)) (rep_std _ C.mesh.d)))).mpr
 refine .of_forall fun l=> ?_
 rw [←sub_le_iff_le_add', ←div_le_iff₀ C.mesh.hd]
 exact Int.le_ceil _
lemma contain (i:D.Arc) (h:C.Hit i):
  (std C.q.x≤C.lo i∧C.lo i+C.mesh.ℓ≤ std (C.q.x+C.q.ℓ))∧
  (std C.r.x≤C.hi i∧C.hi i+C.mesh.ℓ≤ std (C.r.x+C.r.ℓ)):=by
 have a:=C.lo_bound i
 unfold Hit at h
 unfold hi
 generalize C.lo i=x,C.mesh.ℓ=l at*
 have l₁:std C.q.x≤x:=(std_strictMono.monotone (le_max_left _ _)).trans a
 have l₂:std (C.r.x-shift C.p)≤x:=(std_strictMono.monotone (le_max_right _ _)).trans a
 have u₁:x+l≤ std (C.q.x+C.q.ℓ):=h.trans (std_strictMono.monotone (min_le_left _ _))
 have u₂:x+l≤ std (C.r.x+C.r.ℓ-shift C.p):=h.trans (std_strictMono.monotone (min_le_right _ _))
 rw [std_sub] at l₂ u₂
 exact ⟨⟨l₁,u₁⟩,⟨by linarith only [l₂],by linarith only [u₂]⟩⟩
def x (n:ℤ) (i:D.Arc):=Rib.site (P:=C.mesh) n i
def y (n:ℤ) (i:D.Arc):=C.x n i+shift C.p
theorem interior {n:ℤ} {i:D.Arc}
  (h:C.x n i∈ Set.Ioo C.start C.stop):
  C.Hit i∧C.rise i= std n∧
  HasSt (C.lo i) (C.x n i)∧HasSt (C.hi i) (C.y n i):=by
 let t:=C.mesh.left i+((std n:(fixed ℤ)):(fixed ℝ))*std C.mesh.d
 have hn:HasSt ((std n:(fixed ℤ)):(fixed ℝ)) (n:ℝ):=by
  rw [hintCast_std]
  exact HasSt.of_std _
 have ht:HasSt t (C.x n i):=
  (C.mesh.shadow i).add (hn.mul (HasSt.of_std _))
 rw [Set.mem_Ioo] at h
 have hm:std C.start< t∧t< std C.stop:=
  ⟨lt_of_not_ge (fun e=>((HasSt.of_std _).lt ht).mp h.1 (Growth.AlmostLE.of_le e)),
   lt_of_not_ge (fun e=>(ht.lt (HasSt.of_std _)).mp h.2 (Growth.AlmostLE.of_le e))⟩
 have er:C.rise i= std n:=by
  obtain ⟨j,N,k⟩:=exists_rep_hy D.n
  obtain ⟨r,A,g⟩:=(rep_hfin k).exists_rep i
  have u:=k.reidx r
  have b:=pa (C.left57 u g) (pm (phint (rep_std _ n)) (rep_std _ C.mesh.d))
  apply ((C.rr57 u g).eq_iff (rep_std _ n)).mpr
  filter_upwards [(plt (rep_std _ C.start) b).mp hm.1,
    (plt b (rep_std _ C.stop)).mp hm.2] with l a d
  rw [Int.ceil_eq_iff,lt_div_iff₀ C.mesh.hd,div_le_iff₀ C.mesh.hd]
  constructor<;>linarith only [a,d,C.short]
 have el:C.lo i= t:=by unfold lo;rw [er]
 rw [Hit,hi,el]
 have hz:HasSt C.mesh.ℓ 0:=by
  apply HasSt.of_approx HasSt.zero
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (C.mesh.ℓ-0) 1
  rw [sub_zero]
  exact C.mesh.short.2
 have s:=(ht.add hz).lt (HasSt.of_std C.stop)
 exact ⟨le_of_not_gt (fun e=>s.mp (by simpa using h.2) (Growth.AlmostLE.of_le e.le)),
  er,ht,ht.add (HasSt.of_std _)⟩
private lemma step57 {m n:fixed ℤ} (e:m<n):
  (m:fixed ℝ)+1≤n:=by
 obtain ⟨j,M,N,b,c⟩:=pair_rep_hy m n
 apply (ple (pa (phint b) (po j)) (phint c)).mpr
 filter_upwards [(plt b c).mp e] with i hi
 exact_mod_cast (show M i+1≤N i from hi)
omit C in
theorem arcSep57 {n:fixed ℕ} {i j:HFin n} (h:i≠j):
   (hval i:fixed ℝ)+1≤hval j∨(hval j:fixed ℝ)+1≤hval i:=by
 obtain ⟨_,_,b⟩:=exists_rep_hy n
 obtain ⟨r,A,u⟩:=(rep_hfin b).exists_rep i
 obtain ⟨s,B,v⟩:=(rep_hfin (b.reidx r)).exists_rep j
 have c:=(b.reidx r).reidx s
 have d:=u.reidx s
 have e:=(tr_not _ _ (d.eq_iff v)).mp h
 have p:=phnat (α:=ℝ) (rep_hval c d)
 have q:=phnat (α:=ℝ) (rep_hval c v)
 by_cases z:(hval i:fixed ℝ)+1≤hval j
 · exact .inl z
 right
 apply (ple (pa q (po _)) p).mpr
 filter_upwards [e,(tr_not _ _ (ple (pa p (po _)) q)).mp z] with l hl hz
 rcases lt_or_gt_of_ne hl with a|a
 · exact False.elim (hz (by exact_mod_cast (show (A (s l)).val+1≤(B l).val from a)))
 exact_mod_cast (show (B l).val+1≤(A (s l)).val from a)
lemma lo_separate (i j:D.Arc) (h:i≠j):
   C.lo i+C.mesh.ℓ≤C.lo j∨C.lo j+C.mesh.ℓ≤C.lo i:=by
 have hp:=(C.mesh.short).1
 have bi:=C.mesh.placement i
 have bj:=C.mesh.placement j
 unfold lo
 generalize C.rise i= m,C.rise j=n
 have hd:0< std C.mesh.d:=std_strictMono C.mesh.hd
 rcases lt_trichotomy m n with lt|rfl|lt
 · left
   have k:=step57 lt
   linarith only [bi,bj,mul_le_mul_of_nonneg_right k hd.le]
 · simp only [add_right_comm (_:(fixed ℝ)) ((m:(fixed ℝ))*std C.mesh.d) C.mesh.ℓ,add_le_add_iff_right]
   unfold Mesh.left
   rw [←add_one_mul, ←add_one_mul,mul_le_mul_iff_left₀ hp,mul_le_mul_iff_left₀ hp]
   exact arcSep57 h
 · right
   have k:=step57 lt
   linarith only [bi,bj,mul_le_mul_of_nonneg_right k hd.le]
end Chart
namespace Layout
variable {D:Dial} {I E:Type} (L:Layout I E)
def chart (D:Dial) (e:E):Chart D where
 q:=L.slot (L.step e).low
 r:=L.slot (L.step e).high
 p:=(L.step e).q
variable {S:Set Nat.Primes} (h:L.Legal S)
include h
lemma slot_unique (j j' :I×Bool) (x:(fixed ℝ))
  (a:std (L.slot j).x<x∧x≤ std ((L.slot j).x+(L.slot j).ℓ))
  (b:std (L.slot j').x<x∧x≤ std ((L.slot j').x+(L.slot j').ℓ)):
  j=j' :=by
 obtain ⟨w,X,k⟩:=exists_rep_hy x
 have l:=(plt (rep_std w _) k).mp a.1
 have r:=(ple k (rep_std w _)).mp a.2
 have y:=(plt (rep_std w _) k).mp b.1
 have z:=(ple k (rep_std w _)).mp b.2
 obtain ⟨i,⟨p,q⟩,u,v⟩:=((l.and r).and (y.and z)).exists
 exact h.separate j j' (X i) ⟨p,q⟩ ⟨u,v⟩
lemma low_unique (e e' :E)
   (hp:(L.step e).q.1=(L.step e').q.1)
   (i i' :D.Arc) (ha:(L.chart D e).Hit i) (ha' :(L.chart D e').Hit i')
   (x:(fixed ℝ))
   (h₁:(L.chart D e).lo i<x∧x≤(L.chart D e).lo i+(L.chart D e).mesh.ℓ)
   (h₂:(L.chart D e').lo i'<x∧x≤(L.chart D e').lo i'+(L.chart D e').mesh.ℓ):
   e=e'∧i= i' :=by
 obtain ⟨a,b⟩:=(L.chart D e).contain _ ha
 obtain ⟨a',b'⟩:=(L.chart D e').contain _ ha'
 have l:(L.step e).low=(L.step e').low:=
   L.slot_unique h _ _ x ⟨a.1.trans_lt h₁.1,h₁.2.trans a.2⟩ ⟨a'.1.trans_lt h₂.1,h₂.2.trans a'.2⟩
 have p:=(h.route e e' hp).2 (.inl l)
 have u:(L.step e).high=(L.step e').high:=by
   apply L.slot_unique h _ _ (x+std (shift (L.step e).q))
   · refine ⟨b.1.trans_lt (add_lt_add_left h₁.1 _),le_trans (add_le_add_left h₁.2 _) ?_⟩
     rw [add_right_comm]
     exact b.2
   · rw [p]
     refine ⟨b'.1.trans_lt (add_lt_add_left h₂.1 _),le_trans (add_le_add_left h₂.2 _) ?_⟩
     rw [add_right_comm]
     exact b'.2
 have eq:e=e' :=h.injective (by
   generalize L.step e= s at*
   generalize L.step e'= t at*
   cases s;cases t
   exact Step.mk.injEq .. |>.mpr ⟨p,l,u⟩)
 subst e'
 refine ⟨rfl,?_⟩
 by_contra ne
 rcases (L.chart D e).lo_separate _ _ ne with u|u
 · exact (not_le.mpr h₂.1) (h₁.2.trans u)
 exact (not_le.mpr h₁.1) (h₂.2.trans u)
lemma high_unique (e e' :E)
   (hp:(L.step e).q.1=(L.step e').q.1)
   (i i' :D.Arc) (ha:(L.chart D e).Hit i) (ha' :(L.chart D e').Hit i')
   (x:(fixed ℝ))
   (h₁:(L.chart D e).hi i<x∧x≤(L.chart D e).hi i+(L.chart D e).mesh.ℓ)
   (h₂:(L.chart D e').hi i'<x∧x≤(L.chart D e').hi i'+(L.chart D e').mesh.ℓ):
   e=e'∧i= i' :=by
 have a:=((L.chart D e).contain _ ha).2
 have a' :=((L.chart D e').contain _ ha').2
 have u:(L.step e).high=(L.step e').high:=
   L.slot_unique h _ _ x ⟨a.1.trans_lt h₁.1,h₁.2.trans a.2⟩ ⟨a'.1.trans_lt h₂.1,h₂.2.trans a'.2⟩
 have p:(L.chart D e).p=(L.chart D e').p:=(h.route e e' hp).2 (.inr u)
 unfold Chart.hi at h₁ h₂
 apply L.low_unique h e e' hp _ _ ha ha' (x-std (shift (L.chart D e).p))
 · constructor<;>linarith only [h₁.1,h₁.2]
 · rw [p];constructor<;>linarith only [h₂.1,h₂.2]
end Layout
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open NumberField Spectrum Square
variable [PrismAPI] [IsGalois ℚ K]
def entry (n:ℕ) (s:Stamp) (σ:Gal(K/ℚ)):Entry K:=
 ⟨σ,s.toBand,s.m n⟩
variable (P)
def hue (n:ℕ) (s:Stamp) (σ:Gal(K/ℚ)):Dye P where
 check x f:=x.Tagged (entry n s σ) f
 sub hf hg v F j hj:=(hf v F j hj).sub (hg v F j hj)
 carry h c v F j hj:=
  (c v).tag (F.slab_cell j) ⟨j.a,j.b,subset_rfl⟩ (h v F j hj)
 vanish h:=h.powerTag
 zero:=Sharp.PowerTag.const _ _
 mul hc:=
  ⟨fun h v F j hj=>(World.tag_mul_cancel hc _ _).mp (h v F j hj),
   fun h v F j hj=>(World.tag_mul_cancel hc _ _).mpr (h v F j hj)⟩
lemma hue_mono (n:ℕ) {s t:Stamp} (h:t≤ s) (σ:Gal(K/ℚ)):
  (hue P n s σ).shade.toMark.Stronger (hue P n t σ).shade.toMark:=by
 have le:t.m n≤ s.m n:=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left h.2 (by positivity))
 rintro α x f ⟨d,g,c,hg⟩
 exact ⟨_,_,c,fun v F j hj=>
  Ideal.pow_le_pow_right le (hg v F j (hj.trans_superset h.1))⟩
abbrev SpectrumWire (K L:Type) [Field K] [NumberField K]:=Gal(K/ℚ)→L→K
variable {P} {L:Type}
def palette (shades:Gal(K/ℚ)→L→Shade P):
  Mark P (SpectrumWire K L):=
 Mark.all fun σ=>Mark.all fun i=>
  (shades σ i).toMark.pull {
   toFun v:=v σ i
   map_zero' :=rfl
   map_add' _ _:=rfl }
variable (P) in
def crayon (L:Type) (n:ℕ) (s:Stamp):
  Mark P (SpectrumWire K L):=
 palette fun σ _=>(hue P n s σ).shade
lemma crayon_mono (n:ℕ) {s t:Stamp} (h:t≤ s):
  (crayon P L n s).Stronger (crayon P L n t):=
 fun h' σ i=>hue_mono P n h σ (h' σ i)
def spray:(L→𝓞 K) →+SpectrumWire K L where
 toFun v _ i:=v i
 map_zero' :=rfl
 map_add' _ _:=rfl
lemma spray_iff (n:ℕ) (s:Stamp) (x:Desk P α) (f:α→L→𝓞 K):
  (crayon P L n s).check x (spray∘f)↔
  ∀σ i,x.Tagged (entry n s σ) (fun a=>f a i):=
 forall_congr' fun σ=>forall_congr' fun _=>(hue P n s σ).shade_iff _
variable [Fintype L]
def act (A:Gal(K/ℚ)→Matrix L L K):
  SpectrumWire K L →+SpectrumWire K L where
 toFun v σ:=(A σ).mulVec (v σ)
 map_zero' :=funext fun _=>Matrix.mulVec_zero _
 map_add' _ _:=funext fun _=>Matrix.mulVec_add ..
def maskMap (A:Gal(K/ℚ)→Matrix L L K):
  (L→𝓞 K)×(L→𝓞 K) →+SpectrumWire K L:=
 spray.comp (.snd ..)-(act A).comp (spray.comp (.fst ..))
variable (P) in
def dyeMask (n:ℕ) (s:Stamp) (A:Gal(K/ℚ)→Matrix L L K):
  Mark P ((L→𝓞 K)×(L→𝓞 K)):=
 (crayon P L n s).pull (maskMap A)
omit [PrismAPI] [IsGalois ℚ K] in
lemma act_palette {shades:Gal(K/ℚ)→L→Shade P}
   {A:Gal(K/ℚ)→Matrix L L K}
   (ha: ∀σ i j,A σ i j≠0→shades σ i= shades σ j):
   (palette shades).Stronger ((palette shades).pull (act A)):=by
 intro α x f h σ i
 change (shades σ i).check x (fun a=> ∑j,A σ i j*f a σ j)
 rw [show (fun a=> ∑j,A σ i j*f a σ j)=
     ∑j,fun a=>A σ i j*f a σ j by ext;simp]
 apply Mark.sum
 intro j
 by_cases ne:A σ i j=0
 · simp only [ne,zero_mul];exact (shades σ i).zero
 rw [ha σ i j ne]
 exact (shades σ j).smul (h σ j) _
lemma act_crayon (A:Gal(K/ℚ)→Matrix L L K) (n:ℕ) (s:Stamp):
  (crayon P L n s).Stronger ((crayon P L n s).pull (act A)):=
 act_palette fun _ _ _ _=>rfl
variable {A:Gal(K/ℚ)→Matrix L L K} {n:ℕ} {s:Stamp} {x:Desk P α}
lemma dyeMask_vanish {u v:α→L→𝓞 K} (h:x.Vanish u):
  (dyeMask P n s A).check x (fun a=>(u a,v a))↔
  ∀σ i,x.Tagged (entry n s σ) (fun a=>v a i):=by
 let m:=crayon P L n s
 rw [←spray_iff]
 let f:=act A∘spray∘u
 change m.check x ((spray∘v)-f)↔m.check x (spray∘v)
 have hf:m.check x f:=m.vanish ((h.comp _).comp _)
 exact ⟨fun hg=>by simpa using m.add hg hf,fun hg=>m.sub hg hf⟩
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Flow (Deck Packet Ctx)
section
variable {F:Flow} [Flow.Laws F] {I:Type} [Fintype I]
lemma subarray (c:Ctx F) (f:c.Ω→I→A):
  c.ent f≤ ∑i,c.ent (fun a=>f a i):=by
 classical
 have go (s:Finset I):
   c.ent (fun a (i:s)=>f a i)≤ ∑i∈ s,c.ent (fun a=>f a i):=by
  induction s using Finset.induction_on with
  | empty=>
   rw [Finset.sum_empty]
   exact (c.ent_mono (g:=fun _=>()) (fun _ _ _=>funext (by simp))).trans_eq
     (c.ent_const ())
  | @insert i s hi ih=>
   rw [Finset.sum_insert hi]
   apply le_trans _ (add_le_add le_rfl ih)
   apply le_trans _ (c.ent_pair_le ..)
   refine c.ent_mono fun a b h=>funext ?_
   rintro ⟨j,hj⟩
   rcases Finset.mem_insert.mp hj with rfl|hj
   · exact congrArg Prod.fst h
   · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
 apply le_trans _ (go Finset.univ)
 exact c.ent_mono fun _ _ h=>funext fun i=>congrFun h ⟨i,Finset.mem_univ _⟩
variable [AddCommGroup A]
abbrev column (i:I):(I→A) →+A:=Pi.evalAddMonoidHom _ i
lemma subcolumns (x:Deck F (I→A)):
  x.ent≤ ∑i,(x.map (column i)).ent:=by
 induction x using Deck.induction with
 | _=>
  simp only [Deck.map_mk,Deck.ent_mk]
  exact subarray ..
variable [Nonempty I]
lemma big_column (x:Deck F (I→A)):
  ∃i,x.ent/Nat.card I≤(x.map (column i)).ent:=by
 obtain ⟨i,_,h⟩:=Finset.exists_max_image Finset.univ
  (fun i=>(x.map (column i)).ent) Finset.univ_nonempty
 refine ⟨i,(div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos)).mpr ((subcolumns x).trans ?_)⟩
 simpa using Finset.sum_le_sum h
def Sink (x:Deck F (I→A)) (M:ℕ) (u:ℝ):Prop:=
 ∀(J:Type) [Fintype J],Fintype.card J≤M+1→
  ∀k:J→I,(∑j,x.map (column (k j))).ent≤u
variable {x:Deck F (I→A)} {M m:ℕ} {u:ℝ}
omit [Flow.Laws F] [Fintype I] [Nonempty I] in
lemma Sink.repeat_bound (h:Sink x M u) {q:Deck F A} {i}
  (l:q≤x.map (column i)) (hm:m≤M+1):
  (m•q).ent≤u:=by
 refine (Deck.ent_mono (nsmul_le_nsmul_right l m)).trans ?_
 simpa using h (Fin m) (by simpa) (fun _=>i)
lemma Sink.total (h:Sink x M u):x.ent/Nat.card I≤u:=by
 obtain ⟨i,l⟩:=big_column x
 refine l.trans ?_
 simpa using h.repeat_bound (i:=i) le_rfl (show 1≤M+1 by omega)
lemma Sink.quote (h:Sink x M u) (hm:m≤M) {b:ℝ} (hb:x.Budget b)
  {q:Deck F A} {i} (l:q≤x.map (column i)) (hq:x.ent/Nat.card I≤q.ent):
  Deck.Quote m q (b/Nat.card I) (2*(u-x.ent/Nat.card I)):=by
 have card:(0:ℝ)<Nat.card I:=Nat.cast_pos.mpr Nat.card_pos
 apply Deck.Quote.divide I
 rw [←Nat.card_eq_fintype_card,mul_div_cancel₀ _ card.ne']
 apply Deck.Quote.basic hb
 have t:(q.block I+m•x).ent≤Nat.card I*u:=by
  refine (subcolumns _).trans ?_
  rw [show Nat.card I*u= ∑_:I,u by simp]
  refine Finset.sum_le_sum fun j _=> ?_
  rw [Deck.add_map,Deck.block,Deck.map_eval,Deck.nsmul_map]
  refine (Deck.ent_mono (add_le_add l le_rfl)).trans ?_
  simpa [Fintype.sum_sum_type] using h (Unit⊕Fin m) (by simpa [add_comm 1])
    (Sum.elim (fun _=>i) (fun _=>j))
 rw [Deck.gap,Deck.ent_block,←Nat.card_eq_fintype_card,
  mul_left_comm _ (2:ℝ),mul_sub _ u,mul_div_cancel₀ _ card.ne']
 linarith [(div_le_iff₀' card).mp hq]
end
variable [AddCommGroup A] {r:Mark P A} {R:A→Prop} {M:ℕ} {u:ℝ}
def Envelope (r:Mark P A) (R:A→Prop) (M:ℕ) (u:ℝ):Prop:=
 ∀(J:Type) [Fintype J],Fintype.card J≤M+1→
  ∀{α:Type} (x:Desk P α) (f:J→α→A),
   (∀j,r.check x (f j))→(∀j a,R (f j a))→
   x.H (∑j,f j)≤u
structure Load (r:Mark P A) (R:A→Prop) where
 I:Type
 [finite:Fintype I]
 [nonempty:Nonempty I]
 α:Type
 x:Desk P α
 f:α→I→A
 tag: ∀i,r.check x (fun a=>f a i)
 bound: ∀i a,R (f a i)
namespace Load
instance cabLaunchInst0306x1:(fun {t:Sort _} (_:t)=>t) (@finite):= @finite
instance cabLaunchInst0306x2:(fun {t:Sort _} (_:t)=>t) (@nonempty):= @nonempty
variable (b:Load r R)
def floor:ℝ:=b.x.H b.f/Nat.card b.I
def price:ℝ:=b.x.ht/Nat.card b.I
abbrev deck:=Deck.mk b.x.ctx 0 b.f
variable [Grading P]
lemma sink (e:Envelope r R M u):Sink b.deck M u:=by
 intro J _ h k
 let c (_:J):=b.x.ctx
 let v (j:J) (a:b.α):=b.f a (k j)
 change (∑j,Deck.mk (c j) 0 (v j)).ent≤u
 rw [←Ctx.deck_pi_sum,Deck.ent_mk]
 obtain ⟨y,hy⟩:=Grading.merge (Ctx.pi c)
 rw [←hy.H]
 convert e J h y (fun j a=>v j (a j))
  (fun j=>r.carry (b.tag _) ((hy.carry ⟨j,()⟩).comp (v j)))
  (fun _ _=>b.bound _ _) using 2
 ext
 simp
def i:=(big_column b.deck).choose
def shard:=clasp b.x (fun a=>b.f a b.i)
lemma mark:r.accepts b.shard:=r.carry (b.tag b.i) (clasp.carries _ _)
lemma bounded (a:_):R (b.shard.signal a):=by
 change R (Subtype.val a)
 obtain ⟨w,v,rfl⟩:=a
 exact b.bound _ v
lemma sprig:Sprig b.shard.deck (b.deck.map (column b.i)):=clasp.sprig ..
lemma floor_eq:b.floor=b.deck.ent/Nat.card b.I:=by
 rw [Deck.ent_mk];rfl
lemma bottom:b.floor≤b.shard.deck.ent:=by
 rw [b.sprig.ent,b.floor_eq]
 exact (big_column b.deck).choose_spec
lemma top (e:Envelope r R M u) {n:ℕ} (hn:n≤M+1):
  (n•b.shard.deck).ent≤u:=
 (b.sink e).repeat_bound b.sprig.under.le hn
lemma high (e:Envelope r R M u):b.shard.deck.ent≤u:=by
 simpa using b.top e (show 1≤M+1 by omega)
lemma quote (e:Envelope r R M u) {n:ℕ} (hn:n≤M):
  Deck.Quote n b.shard.deck b.price (2*(u-b.floor)):=by
 rw [b.floor_eq]
 apply (b.sink e).quote hn _ b.sprig.under.le (b.floor_eq ▸ b.bottom)
 convert Deck.budget_mk .. using 1
 exact (Ctx.height_single b.x.bundle).symm
end Load
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.ExtendedRiemannHypothesis
theorem mask_pow [Fintype S] [Fintype X] {L:Layout S X} {m:X→K} (hm:L.Pure m) (n:ℕ):
   ∃(B:Type) (_:Fintype B),Fintype.card B≤(n+1)^Fintype.card X∧
   ∃c:B→K, ∃mask:B→(Fin n→X)→ℕ,
     (∀z,tpow m n z= ∑i,c i*mask i z)∧
     (∀i,Box (L.pow n) (mask i))∧
     (∀i z,mask i z≠0→c i= tpow m n z):=by
 classical
 obtain ⟨r,f,hf,h⟩:=hm.factor Finset.univ (by simp)
 let g (z:Fin n→X) (s:S):= ∏j,f s (z j)
 have hpow (z):tpow m n z=r^n* ∏s,g z s:=by
   rw [tpow_apply]
   simp_rw [h]
   rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
     Finset.prod_comm]
 let B:Type:=Set.range g
 let:=Fintype.ofFinite B
 let hit (z):B:=⟨g z,z,rfl⟩
 let mask (i:B) (z):ℕ:=if i=hit z then 1 else 0
 refine ⟨B,inferInstance, ?_,fun i=>r^n* ∏s,i.val s,mask,fun z=> ?_,
   fun i=> ?_, ?_⟩
 · choose p hp using (fun i:B=>i.property)
   have inj:Function.Injective (fun i=>wordType (p i)):=by
     intro i j e
     obtain ⟨σ,hσ⟩:=perm_of_wordType_eq e
     apply Subtype.ext
     rw [←hp, ←hp]
     funext s
     exact Fintype.prod_equiv σ _ _ fun k=>congrArg (f s) (hσ k).symm
   simpa using Fintype.card_le_of_injective _ inj
 · rw [hpow,Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
     intro i _ hi
     simp [mask,hi])]
   simp [mask,hit]
 · refine ⟨?_,fun z=>by unfold mask;split<;> simp⟩
   let gate (s:S) (z):ℕ:=if i.val s= g z s then 1 else 0
   refine ⟨Finset.univ,1,gate, ?_,fun z=> ?_⟩
   · intro s x y e
     have hxy:g x s= g y s:=Finset.prod_congr rfl fun j _=>hf s _ _ (e j)
     simp [gate,hxy]
   · rw [one_mul]
     unfold mask
     split
     · next he=>subst i;simp [gate,hit]
     · next hne=>
       have hneq: ¬ ∀s,i.val s= g z s:=fun e=>hne (Subtype.ext (funext e))
       obtain ⟨s,hs⟩:=not_forall.mp hneq
       exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm
 · intro i z h
   have:i=hit z:=by simpa [mask] using h
   subst i
   exact (hpow z).symm
namespace Session
variable (s:Session P K) [Fintype X] [Fintype Y] [Fintype Z]
lemma mult_bound {f:Y→K} (h:ColumnBound s.v s.na 1 f)
   {p:Y→ℕ} (hp: ∀y,p y≤1)
   {z:K} (hz: ∀y,p y≠0→z= f y)
   {d:ℕ} (hd:d≤ ∑y,p y):s.v (d•z)≤1:=by
 rw [nsmul_eq_mul,map_mul]
 unfold ColumnBound at h
 split at h
 · next ha=>
     by_cases h0: ∀y,p y=0
     · have:d=0:=by simpa [h0] using hd
       simp [this]
     push Not at h0
     obtain ⟨y,hy⟩:=h0
     rw [hz y hy]
     exact (mul_le_of_le_one_left (s.v.nonneg (f y)) (s.nat ha d)).trans (h y)
 · rw [s.arch (by simp_all only [Bool.not_eq_true])]
   refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (s.v.nonneg z)) ?_
   rw [Nat.cast_sum,Finset.sum_mul]
   refine le_trans (Finset.sum_le_sum (fun y _=> ?_)) h
   by_cases h:p y=0
   · simpa [h] using s.v.nonneg (f y)
   rw [hz y h]
   exact mul_le_of_le_one_left (s.v.nonneg (f y)) (by exact_mod_cast hp y)
variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
 {L:Layout S X} {N:Layout S Y}
lemma q_mask {T:Z×X→K} {U:Z×Y→K} (ht:T≠0) (hu:U≠0)
  {f:X×Y→K} (h: ∀x,ColumnBound s.v s.na 1 (fun y=>f (x,y)))
  (hu' : ∀z y,U (z,y)= ∑x,T (z,x)*f (x,y))
  {I:Type} [Fintype I] (c:I→K) (m:I→X×Y→ℕ)
  (he: ∀a,f a= ∑i,c i*m i a)
  (hm: ∀i,Box (L.prod N) (m i))
  (hc: ∀i a,m i a≠0→c i= f a)
  {n e d:ℕ} (hd:Fintype.card I≤(n+1)^d)
  (ha:Fintype.card Y≤2^(e*n))
  (R:Layout S Z):
  s.q (R.prod N) U≤ s.q (R.prod L) T+
    P.spread*(d+e*Fintype.card S:ℕ)*log (n+1):=by
 refine s.upper hu ?_
 intro A M g hg χ β hχ
 let w i (a:(A×Z×X)×Y):=
  m i (a.1.2.2,a.2)*g (a.1.1,a.1.2.1,a.2)
 have hw i:Box (((M.map P.inc).prod (R.prod L)).prod N) (w i):=
  by
    let D:=((M.map P.inc).prod (R.prod L)).prod N
    unfold w
    exact Box.mul ((hm i).pull (M:=D) (f:=fun a=>(a.1.2.2,a.2))
     (fun _ _ _ e=>⟨e.1.2.2,e.2⟩)) (hg.pull (M:=D) (f:=fun a=>(a.1.1,a.1.2.1,a.2))
     (fun _ _ _ e=>⟨e.1.1,e.1.2.1,e.2⟩))
 have ha' i a:(∑y,w i (a,y))≤2^(e*n):=
  (Finset.sum_le_sum (fun y _=>(hw i).2 (a,y))).trans (by simpa)
 have hb i (a:A×Z×X) d' (hd' :d'≤ ∑y,w i (a,y)):
    s.v (d'•c i)≤1:=
  s.mult_bound (h a.2.2) (fun y=>(hw i).2 (a,y))
    (fun y h=>hc i _ (left_ne_zero_of_mul h)) hd'
 have H:=Market.quote_many hd
  (fun i=>s.ask_many ht (hw i).1.contract hχ (ha' i) (hb i))
 refine H.adjust ?_ (by push_cast;linarith)
 intro a
 simp only [reply,Fintype.sum_prod_type,hu',he,Finset.mul_sum,map_sum,Finset.smul_sum,
  Finset.sum_smul,w,AddMonoidHom.comp_apply,mulL]
 conv_rhs=>rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (fun z _=> ?_)
 rw [Finset.sum_comm]
 conv_rhs=>rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (fun x _=> ?_)
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun y _=> ?_))
 rw [←map_nsmul, ←map_nsmul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul]
 congr 1
 ring
lemma q_exchange {T:X→K} {U:Y→K} (ht:T≠0) (hu:U≠0)
   {f:X×Y→K} (hf:(L.prod N).Pure f)
   (h: ∀x,ColumnBound s.v s.na 1 (fun y=>f (x,y)))
   (hu' : ∀y,U y= ∑x,T x*f (x,y))
   (n:ℕ) (R:Layout S Z) {W:Z→K} (hw:W≠0):
   s.q (R.prod (N.pow n)) (tmul W (tpow U n))≤
     s.q (R.prod (L.pow n)) (tmul W (tpow T n))+
      P.spread*(Fintype.card (X×Y)+bits Y*Fintype.card S:ℕ)*log (n+1):=by
 obtain ⟨I,_,hd,c,m,he,hm,hc⟩:=mask_pow hf n
 let a (p:(Fin n→X)×(Fin n→Y)) (i:Fin n):=(p.1 i,p.2 i)
 have ha:((L.pow n).prod (N.pow n)).Local ((L.prod N).pow n) a:=
   fun _ _ _ e i=>⟨e.1 i,e.2 i⟩
 refine s.q_mask (f:=fun p=>tpow f n (a p)) (tmul_ne_zero hw (tpow_ne_zero ht n))
   (tmul_ne_zero hw (tpow_ne_zero hu n)) ?_ ?_ c _ (fun p=>he (a p))
   (fun i=>(hm i).pull ha) (fun _ _=>hc _ _) hd ?_ R
 · intro x
   unfold ColumnBound at h ⊢
   simp only [tpow_apply,a,map_prod]
   cases hb:s.na
   · simp only [hb,Bool.false_eq_true, ↓reduceIte] at h ⊢
     rw [←Fintype.prod_sum (fun i y=>s.v (f (x i,y)))]
     exact Finset.prod_le_one₀
      (fun _ _=>Finset.sum_nonneg (fun _ _=>s.v.nonneg _))
      (fun _ _=>h _)
   · simp only [hb, ↓reduceIte] at h ⊢
     exact fun y=>Finset.prod_le_one₀ (fun _ _=>s.v.nonneg _) (fun _ _=>h _ _)
 · simp only [tmul_apply,tpow_apply,a,hu',Fintype.prod_sum,Finset.prod_mul_distrib,
     Finset.mul_sum,mul_assoc,implies_true]
 rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
 gcongr
 exact card_le_bits Y
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open Filter Topology
lemma limit_between {I:Type*} {u:Ultrafilter I} {a b f:I→ℝ} {x y:ℝ}
  (ha:Tendsto a u (𝓝 x)) (hb:Tendsto b u (𝓝 y))
  (h: ∀ᶠ i in (u:Filter I),a i≤ f i∧f i≤b i):
  ∃z,Tendsto f u (𝓝 z):=by
 have hk: ∀ᶠ i in (u:Filter I),f i∈ Set.Icc (x-1) (y+1):=by
  filter_upwards [h,ha.eventually (lt_mem_nhds (show x-1<x from by linarith)),
   hb.eventually (gt_mem_nhds (show y<y+1 from by linarith))]
  exact fun i h a b=>⟨a.le.trans h.1,h.2.trans b.le⟩
 obtain ⟨z,_,hz⟩:=(isCompact_Icc (a:=x-1) (b:=y+1)).ultrafilter_le_nhds
  (u.map f) (le_principal_iff.mpr hk)
 exact ⟨z,hz⟩
namespace Session
variable (s:Session P K) {a b:ℕ→Goods S K} {x y:Stock (Goods S K)}
def Q (x:Stock (Goods S K)):ℝ:=
 sInf {r | ∃a,Rate P a x∧Tendsto (fun n=>P.ρ n*s.raw (a n)) P.ultra (𝓝 r)}
variable [Fintype V] [Nonempty V]
private lemma inc_limit (a:ℕ→Goods S K) (h:Rate P b y):
  ∃z,Tendsto (fun n=>P.ρ n*(s.raw (a n*b n)-s.raw (a n))) P.ultra (𝓝 z)∧
    s.k*bill s.high y≤z∧z≤ s.k*bill s.high y+P.spread*bill size y:=by
 have hl:=(h.cost _ s.high_mul).const_mul s.k
 have hu:=hl.add ((h.cost _ size_mul).const_mul P.spread)
 have hz n:let lo:=s.k*(P.ρ n*s.high (b n))
    let f:=P.ρ n*(s.raw (a n*b n)-s.raw (a n))
    lo≤ f∧f≤lo+P.spread*(P.ρ n*size (b n)):=by
  dsimp
  obtain ⟨h₁,h₂⟩:=s.raw_inc (a n) (b n)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (P.ρpos n).le]
  · linarith only [mul_le_mul_of_nonneg_left h₂ (P.ρpos n).le]
 obtain ⟨z,t⟩:=limit_between hl hu (Eventually.of_forall hz)
 exact ⟨z,t,le_of_tendsto_of_tendsto' hl t (fun n=>(hz n).1),
  le_of_tendsto_of_tendsto' t hu (fun n=>(hz n).2)⟩
private lemma same_limit {r r' :ℝ} (ha:Rate P a x) (hb:Rate P b x)
  (ta:Tendsto (fun n=>P.ρ n*s.raw (a n)) P.ultra (𝓝 r))
  (tb:Tendsto (fun n=>P.ρ n*s.raw (b n)) P.ultra (𝓝 r')):
  r=r' :=by
 have aux {a c:ℕ→Goods S K} {r:ℝ} (hc:Rate P c 0)
   (t:Tendsto (fun n=>P.ρ n*s.raw (a n)) P.ultra (𝓝 r)):
   Tendsto (fun n=>P.ρ n*s.raw (a n*c n)) P.ultra (𝓝 r):=by
  obtain ⟨z,hz,h⟩:=s.inc_limit a hc
  simp only [map_zero,mul_zero,add_zero] at h
  simpa only [le_antisymm h.2 h.1,zero_add,mul_sub,sub_add_cancel]
   using hz.add t
 obtain ⟨c,d,hc,hd,e⟩:=ha.equalize hb
 exact tendsto_nhds_unique (aux hc ta) (by simpa only [e] using aux hd tb)
lemma limit (ha:Rate P a x):
  Tendsto (fun n=>P.ρ n*s.raw (a n)) P.ultra (𝓝 (s.Q x)):=by
 obtain ⟨z,hz,_⟩:=s.inc_limit (fun _=>1) ha
 have t:Tendsto (fun n=>P.ρ n*s.raw (a n)) P.ultra (𝓝 z):=by
  simpa [mul_sub] using hz.add (P.ρsmall.mul_const (s.raw 1))
 have e:s.Q x=z:=
  IsLeast.csInf_eq ⟨⟨a,ha,t⟩,fun _ ⟨_,hb,tb⟩=>(s.same_limit ha hb t tb).le⟩
 exact e.symm ▸ t
lemma Q_inc (hx:0≤x) (hy:0≤y):
  s.k*bill s.high y≤ s.Q (x+y)-s.Q x∧
  s.Q (x+y)-s.Q x≤ s.k*bill s.high y+P.spread*bill size y:=by
 obtain ⟨a,ha⟩:=P.realize hx
 obtain ⟨b,hb⟩:=P.realize hy
 obtain ⟨z,hz,h⟩:=s.inc_limit a hb
 have e:=tendsto_nhds_unique ((s.limit (ha.mul hb)).sub (s.limit ha))
  (by simpa only [mul_sub] using hz)
 exact e.symm ▸ h
@[simp] lemma Q_zero:s.Q 0=0:=
 tendsto_nhds_unique (s.limit .one) (by simpa using P.ρsmall.mul_const (s.raw 1))
def modulus (x y:Stock (Goods S K)):ℝ:=
 s.k*bill s.high (x-y)+P.spread*bill size ((x⊔y)-y)
lemma Q_diff (hx:0≤x) (hy:0≤y):
  s.Q x-s.Q y≤ s.modulus x y:=by
 have h:=(s.Q_inc hx (sub_nonneg.mpr (le_sup_left (a:=x) (b:=y)))).1
 have g:=(s.Q_inc hy (sub_nonneg.mpr (le_sup_right (b:=y) (a:=x)))).2
 rw [add_sub_cancel,map_sub] at h g
 rw [modulus,map_sub]
 linarith only [h,g]
end Session
namespace Offers
variable {E A:Type*} [TopologicalSpace A] {f g:A→Stock E}
lemma sub (h:Offers f) (k:Offers g):Offers (fun a=>f a-g a):=by
 simpa [sub_eq_add_neg] using h.add (k.smul (continuous_const (y:= -1)))
lemma max (h:Offers f) (k:Offers g):Offers (fun a=>f a⊔g a):=
 ⟨fun i=>(h.cont i).max (k.cont i),(h.fin.and k.fin).mono
   (fun _ t a i hi=>by simp [t.1 a i hi,t.2 a i hi])⟩
end Offers
namespace Session
variable (s:Session P K) {A:Type*} [TopologicalSpace A]
 {f g:A→Stock (Goods S K)}
lemma cont_modulus (h:Offers f) (k:Offers g):
   Continuous (fun a=>s.modulus (f a) (g a)):=by
 unfold modulus
 apply Continuous.add
 · exact continuous_const.mul ((h.sub k).pay (p:=fun _=>s.high) (fun _=>continuous_const))
 · exact continuous_const.mul (((h.max k).sub k).pay (p:=fun _=>size) (fun _=>continuous_const))
lemma cont [Fintype V] [Nonempty V] (h:Offers f) (hp: ∀a,0≤ f a):
  Continuous (fun a=>s.Q (f a)):=by
 refine continuous_iff_continuousAt.mpr (fun a=>tendsto_sub_nhds_zero_iff.mp ?_)
 have lo:=(s.cont_modulus (Offers.const (f a)) h).tendsto a |>.neg
 have hi:=(s.cont_modulus h (Offers.const (f a))).tendsto a
 have hz:s.modulus (f a) (f a)=0:=by simp [modulus]
 simp only [hz,neg_zero] at lo hi
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  (fun b=>by linarith only [s.Q_diff (hp a) (hp b)])
  (fun b=>s.Q_diff (hp b) (hp a))
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
namespace Mesh
variable (g:Mesh p)
variable {A B:Band}
def dropWeight (B:Band) (i):=(g.cell i).mu/rho p (g.lap B i)
lemma dropWeight_pos (B i):0< g.dropWeight B i:=
 div_pos (g.cell i).mu_pos (rho_pos ..)
open Classical
def lag (B A:Band) (n:ℕ):=
 (g.active B).filter (fun i=>g.At A i (g.lap B i-n))
lemma in_lag {n i}:i∈ g.lag B A n↔i∈ g.active B∧g.At A i (g.lap B i-n):=
 Finset.mem_filter
lemma lag_disjoint (s:Slim p A) {n m} (ne:n≠m):
  Disjoint (g.lag B A n) (g.lag B A m):=by
 refine Finset.disjoint_left.mpr (fun _ h k=> ?_)
 have:=(g.in_lag.mp h).2.unique (g.in_lag.mp k).2 s
 omega
lemma overlap (A:Band) (s:Slim p B) (n:ℕ):
   A.overlapMu B ((p.val:ℝ)^n)-g.err*(2/B.a)≤
    ∑i∈ g.lag B A n,g.dropWeight B i:=by
 let a:=max (rho p n*A.a) B.a
 let b:=min (rho p n*A.b) B.b
 rw [←zpow_natCast]
 change max 0 (a⁻¹-b⁻¹)-_≤_
 rcases lt_or_ge a b with h|h
 · have lo:B.a≤a:=le_max_right ..
   let I:Band:=⟨a,b,B.pos.trans_le lo,h⟩
   have si:Slim p I:=
    (min_le_right ..).trans (s.trans (mul_le_mul_of_nonneg_left lo (prime_pos p).le))
   have r:I⊆B:=Band.subset_iff.mpr ⟨lo,min_le_right ..⟩
   have l:I⊆A.scale (rho p n):=Band.subset_iff.mpr (by
    rw [Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]
    exact ⟨le_max_left ..,min_le_left ..⟩)
   have sub:g.active I⊆ g.lag B A n:=by
    intro i m
    have d:=(lap_at m).mono r
    refine g.in_lag.mpr ⟨d.active,?_⟩
    rw [d.lap s, ←g.at_scale _ _ _ n,sub_add_cancel]
    exact (lap_at m).mono l
   change max 0 I.mu-_≤_
   rw [max_eq_right I.mu_pos.le]
   calc
    _≤ I.mu-2*(g.err/I.a):=by
     rw [show g.err*(2/B.a)=2*(g.err/B.a) by ring]
     exact sub_le_sub_left (by have:=g.err_pos;have:=B.pos;gcongr) _
    _≤ ∑i∈ g.active I,g.dropWeight I i:=sub_le_comm.mp (g.clip_mu si).2
    _≤_:=by
     refine (Finset.sum_le_sum (fun i m=> ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>(g.dropWeight_pos ..).le))
     rw [dropWeight,dropWeight,((lap_at m).mono r).lap s]
 · have bp:0<b:=lt_min (mul_pos (rho_pos ..) A.pos') B.pos'
   rw [max_eq_left (sub_nonpos.mpr (inv_anti₀ bp h))]
   have:=B.pos
   have:=g.err_pos
   exact (sub_nonpos.mpr (by positivity)).trans
    (Finset.sum_nonneg (fun _ _=>(g.dropWeight_pos ..).le))
def catchTiles (B A:Band) (s:Finset ℕ):=s.biUnion (g.lag B A)
lemma in_catch {s i}:i∈ g.catchTiles B A s↔i∈ g.active B∧
  ∃n∈ s,g.At A i (g.lap B i-n):=by
 simp only [catchTiles,Finset.mem_biUnion,g.in_lag];grind
lemma caught (u:Slim p A) (v:Slim p B) (s:Finset ℕ):
  ∑n∈ s,(A.overlapMu B ((p.val:ℝ)^n)-g.err*(2/B.a))≤
   ∑i∈ g.catchTiles B A s,g.dropWeight B i:=by
 rw [catchTiles,Finset.sum_biUnion (fun _ _ _ _ ne=>g.lag_disjoint u ne)]
 exact Finset.sum_le_sum (fun _ _=>g.overlap A v _)
variable {L:Type} [Fintype L]
def hooks (B:Band) (A:L→Band) (s:L→Finset ℕ) (i:g.Tile):=
 Finset.univ.filter (fun j=>i∈ g.catchTiles B (A j) (s j))
lemma hooked {A:L→Band} {s i j} (m:j∈ g.hooks B A s i):
  ∃n∈ s j,g.At (A j) i (g.lap B i-n):=
 (g.in_catch.mp (Finset.mem_filter.mp m).2).2
lemma gathered (A:L→Band) (u: ∀j,Slim p (A j)) (v:Slim p B)
  (s:L→Finset ℕ) (m:L→ℕ):
  (∑j,(m j:ℝ)* ∑n∈ s j,(A j).overlapMu B ((p.val:ℝ)^n))-
   g.err*(∑j,(m j:ℝ)* ∑_n∈ s j,(2/B.a))≤
   ∑i∈ g.active B,g.dropWeight B i* ∑j∈ g.hooks B A s i,(m j:ℝ):=by
 rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
 conv_rhs=>
  simp only [hooks,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
 refine Finset.sum_le_sum (fun j _=> ?_)
 have e:((g.active B).filter (fun i=>i∈ g.catchTiles B (A j) (s j)))=
   g.catchTiles B (A j) (s j):=by
  ext;rw [Finset.mem_filter,g.in_catch];simp
 rw [mul_left_comm g.err, ←mul_sub,Finset.mul_sum (a:=g.err),
  ←Finset.sum_sub_distrib, ←Finset.sum_filter,e, ←Finset.sum_mul]
 exact (mul_le_mul_of_nonneg_left (g.caught (u j) v (s j)) (by positivity)).trans
  (mul_comm ..).le
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Analytic
def FanStep:Prop:=
 MNP→ ∃S T:Scene,
  (∀(A:Type) [Finite A] [Nonempty A],Nonempty (S.Entropy A))∧
  (∀k,Nonempty (S.Ballast T k))∧
  Nonempty (Tripods T)∧T.ModularPrices
def House:Prop:=
 ∀(S:Scene),S.ModularPrices→
  ∀(K:Type) [Field K] [NumberField K] [IsGalois ℚ K],
   ∃P:Setup K S,Laws P∧Harvest P
def RebateStep:Prop:=
 ∀(F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
  (S:Scene) (P:Setup F S),
  Laws P→Harvest P→Rebates P
def AnalyticStep:Prop:=
 ∀(F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
  (S:Scene) (P:Setup F S),
  Laws P→Harvest P→Rebates P→Gaussian P∧Destruction P
def GateStep:Prop:=
 ∃C:ℝ,1≤C∧
  ∀(F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
   (S:Scene),Tripods S→
    ∀P:Setup F S,Laws P→Encoder.Engines P C
def Propagate:Prop:=
 ∀C:ℝ,1≤C→ ∃D:ℝ,1≤D∧
  ∀(F:Type) [Field F] [NumberField F] [IsGalois ℚ F],
   (∃i:F,i^2= -1)→
   ∀(S:Scene) (P:Setup F S),
    Laws P→Harvest P→Gaussian P→Destruction P→
     Encoder.Engines P C→Packets P D∧PNT.Effective
theorem flowering (hf:FanStep) (hh:House) (hr:RebateStep)
  (ha:AnalyticStep) (hg:GateStep) (hp:Propagate)
  (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
  (hi: ∃i:K,i^2= -1)
  (h:MNP):Flourish∧PNT.Effective:=by
 obtain ⟨S,T,e,b,⟨t⟩,p⟩:=hf h
 obtain ⟨C,hC,g⟩:=hg
 obtain ⟨D,hD,d⟩:=hp C hC
 have aux (F:Type) [Field F] [NumberField F] [IsGalois ℚ F] (i: ∃i:F,i^2= -1):
   (∃P:Setup F T,Laws P∧Harvest P∧Packets P D)∧PNT.Effective:=by
  obtain ⟨P,l,r⟩:=hh T p F
  obtain ⟨a,f⟩:=ha F T P l r (hr F T P l r)
  obtain ⟨k,n⟩:=d F i T P l r a f (g F T t P l)
  exact ⟨⟨P,l,r,k⟩,n⟩
 exact ⟨⟨S,T,e,b,D,hD,fun F _ _ _ i=>(aux F i).1⟩,(aux K hi).2⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def deep (H g:ℝ) (L:ℕ):=H*(g+log L)
def span (A H g:ℝ) (L:ℕ):=100*(A*L*deep H g L)
structure Stage (K:Type) [Field K] [NumberField K] where
 A:ℝ
 hA:1≤A
 C:ℝ
 hC:1000000*A*A≤C
 ϖ:𝓞 K
 B:ℝ
 hB:1≤B
 H:ℝ
 high:1000≤H
 highA:A≤H
 highB:B≤H
 highD:dim K≤H
 highRad:HR.rad K≤H
 highTint: ∀σ:Arch K, ‖σ ϖ‖ ≤H
 highN:Fintype.card (Chip (.wide (K:=K)))≤H
 soft:Bool
 m:ℕ
 L:ℕ
 a:ℝ
 scale:Scale m L a
 g:ℝ
 hg:C≤ g
 W:ℝ
 lo:span A H g L≤W
 hi:W≤2*span A H g L
lemma soak {c x y:ℝ} (h:c≤y-x+1):c*exp x≤exp y:=by
 rw [←le_div_iff₀ (exp_pos _), ←exp_sub]
 exact h.trans (add_one_le_exp _)
lemma soak_one {c x:ℝ} (h:c≤0-x+1):c*exp x≤1:=by
 simpa using soak h
lemma ln2_up:log 2≤1:=
 (log_le_iff_le_exp (by norm_num)).mpr (by linarith [add_one_le_exp (1:ℝ)])
lemma ln2_dn:1/2≤log 2:=by
 linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
lemma exp_bits (n:ℕ):exp (n*log 2)=(2:ℝ)^n:=by
 rw [exp_nat_mul,exp_log (by norm_num)]
namespace Stage
variable [NumberField K] (s:Stage K)
def M:=s.A*s.L
def P:=deep s.H s.g s.L
def R:=s.M*s.P
def tokens:=1000*s.H*s.R
lemma largeC:1000000*s.A≤ s.C:=
 (le_mul_of_one_le_right (by linarith [s.hA]) s.hA).trans s.hC
lemma huge:1000000≤ s.g:=by linarith [s.hA,s.largeC,s.hg]
lemma g0:0< s.g:=by linarith [s.huge]
lemma H0:0< s.H:=by linarith [s.high]
lemma C0:0< s.C:=by linarith [s.largeC,s.hA]
lemma A0:0< s.A:=by linarith [s.hA]
lemma a0:0< s.a:=s.scale.freq
lemma lpos:0< s.L:=s.scale.pos.trans_le s.scale.lower
lemma hL:1≤(s.L:ℝ):=by exact_mod_cast s.lpos
lemma mL:(s.m:ℝ)≤ s.L:=by exact_mod_cast s.scale.lower
lemma log0:0≤log s.L:=log_nonneg s.hL
lemma hM:1≤ s.M:=one_le_mul_of_one_le_of_one_le s.hA s.hL
lemma price:s.H*s.g≤ s.P:=
 mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s.log0) s.H0.le
lemma gP:1000*s.g≤ s.P:=
 (mul_le_mul_of_nonneg_right s.high s.g0.le).trans s.price
lemma HP:s.H≤ s.P:=
 (le_mul_of_one_le_right s.H0.le (by linarith [s.huge])).trans s.price
lemma P0:0< s.P:=s.H0.trans_le s.HP
lemma PR:s.P≤ s.R:=le_mul_of_one_le_left s.P0.le s.hM
lemma HR_le:s.H≤ s.R:=s.HP.trans s.PR
lemma highR:1000≤ s.R:=s.high.trans s.HR_le
lemma R0:0< s.R:=s.P0.trans_le s.PR
lemma wide:100*s.R≤ s.W:=s.lo
lemma narrow:s.W≤200*s.R:=
 s.hi.trans_eq (by change 2*(100*s.R)=_;ring)
lemma tokens_bound:s.tokens≤ s.L*exp s.P:=by
 have hh:=s.H0
 have ha:=s.A0
 have hp:=s.P0
 have h₁:4000*s.H≤exp (s.P/4):=by
  apply le_trans _ (add_one_le_exp _)
  have:=(mul_le_mul_of_nonneg_left s.huge hh.le).trans s.price
  linarith
 have h₂:s.A≤exp (s.P/4):=by linarith [s.highA]
 have h₃:s.P/4≤exp (s.P/2):=by linarith [add_one_le_exp (s.P/2)]
 calc
  s.tokens= s.L*((4000*s.H)*s.A*(s.P/4)):=by unfold tokens R M;ring
  _≤ s.L*(exp (s.P/4)*exp (s.P/4)*exp (s.P/2)):=by gcongr
  _=_:=by rw [←exp_add, ←exp_add];ring_nf
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
variable {K:Type} [Field K]
variable {α I J:Type}
open Sharp
namespace Sharp.Batch
structure On (P:Setup F S) (K:Type) [Field K] (I:Type) where
 α:Type
 desk:Desk P α
 signal:α→I→𝓞 K
 inj:Function.Injective signal
abbrev On.batch [Fintype I] [Nonempty I] (x:On P K I):Batch P K:=
 ⟨x.α,x.desk,I,x.signal,x.inj⟩
abbrev unpack (x:Batch P K):On P K x.I:=⟨x.α,x.desk,x.signal,x.inj⟩
structure Out (x:Desk P α) (f:α→I→𝓞 K) (entropy height:ℝ) (y:Batch P K):Prop where
 carries (j:y.I): ∃i:I,x.Carries (fun a=>f a i) y.desk (fun a=>y.signal a j)
 support (a j): ∃a' i,y.signal a j= f a' i
 e:y.e=entropy
 h:y.h≤height
abbrev Copy (x:Batch P K) (y:Batch P K):=Out x.desk x.signal x.e x.h y
variable {x:Desk P α} {f:α→I→𝓞 K}
variable {y:Batch P K} {entropy height:ℝ}
lemma Out.tagged [Spectrum.WAPI] [NumberField K] [IsGalois ℚ K]
  (h:Out x f entropy height y)
  {ι:K →+* F} {b:Band} {m:ℕ}
  (htag: ∀i,PowerTag ι b m x (fun a=>f a i)):y.Tagged ι b m:=by
 intro j
 obtain ⟨i,hi⟩:=h.carries j
 exact (htag i).carry hi
lemma Out.cube [NumberField K] (h:Out x f entropy height y) {w:ℝ}
  (hc: ∀a i (σ:Arch K), |har σ (f a i)| ≤Real.exp w/2):y.Cube w:=by
 intro a j σ
 obtain ⟨a',i,eq⟩:=h.support a j
 rw [eq]
 exact hc a' i σ
variable [Grading P]
def spread [Fintype J] (x:Batch P K) (e:I≃x.I×J):On P K I where
 α:=J→x.α
 desk:=Desk.pi (fun _=>x.desk)
 signal a i:=x.signal (a (e i).2) (e i).1
 inj a b h:=by
  funext j
  apply x.inj
  funext k
  simpa using congrFun h (e.symm (k,j))
lemma copy_spread [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
   (x:Batch P K) (e:I≃x.I×J):
   x.Copy (x.spread e).batch:=by
 have hj:(0:ℝ)< Fintype.card J:=by positivity
 have hn:(x.spread e).batch.N=(Fintype.card J:ℝ)*x.N:=by
   change (Fintype.card I:ℝ)=_
   rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,mul_comm]
   rfl
 constructor
 · intro i
   exact ⟨_,(Desk.carry_pi (fun _=>x.desk) (e i).2).comp (fun a=>x.signal a (e i).1)⟩
 · intro a i
   exact ⟨a (e i).2,(e i).1,rfl⟩
 · rw [Batch.e,Batch.e,hn]
   change (Desk.pi (fun _:J=>x.desk)).e/_=_
   rw [Desk.e_pi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_mul_left _ _ hj.ne']
 · rw [Batch.h,Batch.h,hn]
   apply (div_le_div_of_nonneg_right (Desk.ht_pi (fun _:J=>x.desk))
    (mul_pos hj x.N_pos).le).trans_eq
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_mul_left _ _ hj.ne']
lemma Tagged.harvest [Harvest P] [NumberField K] [IsGalois ℚ K] {x:Batch P K}
  {ι:K →+* F} {b:Band} {m:ℕ}
  (h:x.Tagged ι b m):0≤x.excess b m:=by
 let r:Unit→Entry K:=fun _=>⟨1,b,m⟩
 have sep:Separate r:=fun _ _ ne=>False.elim (ne (Subsingleton.elim _ _))
 have hhar:=Harvest.highSub x.desk ι r sep x.signal (fun _ j=>h j)
 rw [x.desk.H_inj x.inj] at hhar
 simp [DeskTheory.mu,r] at hhar
 unfold excess Batch.e Batch.h
 rw [div_eq_mul_inv (↑m*b.mu),mul_comm (↑m*b.mu), ←mul_div_assoc]
 exact sub_nonneg.mpr (div_le_div_of_nonneg_right hhar x.N_pos.le)
end Sharp.Batch
namespace DeskTheory
variable {x:Desk P α} {f:α→I→𝓞 K}
variable [Fintype I] [Nonempty I]
lemma Desk.image_batch [Grading P] (x:Desk P α) (f:α→I→𝓞 K):
   ∃y:Batch.On P K I,
    Batch.Out x f (x.H f/Fintype.card I) (x.ht/Fintype.card I) y.batch∧
    x.Carries f y.desk y.signal∧ ∀b, ∃a,y.signal b= f a:=by
 obtain ⟨y,hy⟩:=Grading.image x f
 refine ⟨⟨_,y,Subtype.val,Subtype.val_injective⟩, ?_,hy.carry,
   fun ⟨_,a,h⟩=>⟨a,h.symm⟩⟩
 constructor
 · intro i
   exact ⟨i,hy.carry.comp (fun s=>s i)⟩
 · rintro ⟨_,a,h⟩ i
   exact ⟨a,i,congrFun h.symm i⟩
 · rw [←hy.e]
   rfl
 · exact div_le_div_of_nonneg_right hy.ht (show (0:ℝ)≤ Fintype.card I from by positivity)
lemma Reveal.out (s:Reveal x f) (ε:ℝ) (hε:0< ε):
   ∃y:Batch P K,Batch.Out x f (x.H f/Fintype.card I)
    (s.r/Fintype.card I+ ε) y:=by
 have hi:(0:ℝ)< Fintype.card I:=by positivity
 let b:=s.block (ε*Fintype.card I) (mul_pos hε hi)
 have hj:(0:ℝ)< Fintype.card b.I:=by positivity
 let y:Batch P K:={
   α:=_
   desk:=b.y
   I:=b.I×I
   signal:=fun a i=>(a i.1).val i.2
   inj:=fun _ _ h=>funext fun j=>
    Subtype.ext (funext fun i=>congrFun h (j,i))
 }
 have hn:y.N= Fintype.card b.I*(Fintype.card I:ℝ):=by simp [Batch.N,y]
 refine ⟨y, ?_⟩
 constructor
 · intro i
   exact ⟨i.2,(b.carry i.1).comp (fun s=>s i.2)⟩
 · intro a i
   obtain ⟨a',h⟩:=(a i.1).property
   exact ⟨a',i.2,congrFun h.symm i.2⟩
 · rw [Batch.e,hn]
   change b.y.e/_=_
   rw [b.e,mul_div_mul_left _ _ hj.ne']
 · rw [Batch.h,hn]
   apply (div_le_div_of_nonneg_right b.ht (mul_pos hj hi).le).trans_eq
   rw [mul_div_mul_left _ _ hj.ne',add_div,mul_div_cancel_right₀ _ hi.ne']
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
def join [Add A] (X:α→A) (Y:β→A) (p:α× β):=
 X p.1+Y p.2
variable [Laws P] [AddCommGroup A]
def combine (x:Desk P α) (X:α→A) (y:Desk P β) (Y:β→A):=
 (x.pair y).H (join X Y)
namespace combine
open Flow (Deck)
variable (x:Desk P α) (X:α→A) (y:Desk P β) (Y:β→A)
theorem deck:
  combine x X y Y=(Deck.mk x.ctx 0 X+Deck.mk y.ctx 0 Y).ent:=by
 rw [Flow.Deck.add_mk,Flow.Deck.ent_mk]
 exact (x.merge_pair y).H _
theorem comm:combine x X y Y=combine y Y x X:=by rw [deck,deck,add_comm]
theorem left:x.H X≤combine x X y Y:=by
 rw [deck]
 exact ((Flow.Deck.ent_mk ..).ge.trans (Flow.Deck.ent_le_add ..))
theorem right:y.H Y≤combine x X y Y:=comm y Y x X ▸ left ..
theorem ruzsa (z:Desk P γ) (Z:γ→A):
  y.H Y+combine x X z Z≤combine x X y Y+combine y (-Y) z Z:=by
 rw [deck,comm x X y Y,deck,deck]
 change y.ctx.ent Y+_≤_
 rw [←Flow.Deck.ent_mk y.ctx 0]
 exact Flow.Deck.ruzsa ..
variable {x y X Y}
theorem dom_left (h:x.Dom X y Y) (z:Desk P γ) (Z:γ→A):
  combine x X z Z≤combine y Y z Z:=by
 rw [combine,combine,(x.merge_pair z).H,(y.merge_pair z).H]
 exact h.2 z.ctx (fun a b=>a+Z b)
theorem dom_right (h:x.Dom X y Y) (z:Desk P γ) (Z:γ→A):
  combine z Z x X≤combine z Z y Y:=by
 rw [comm,comm z Z]
 exact dom_left h z Z
theorem via_add {z:Desk P γ} {U V:γ→A} (h:z.Vanish (V-U)):
  z.H U≤z.H V:=by
 have e:z.H U≤z.H (fun c=>(V c,(V-U) c)):=by
  apply z.ctx.ent_mono
  intro a b i
  obtain ⟨p,q⟩:=Prod.mk.inj i
  rw [Pi.sub_apply,Pi.sub_apply,p] at q
  simpa using q
 apply (e.trans (z.ctx.ent_pair_le ..)).trans_eq
 change z.H V+z.H (V-U)=_
 rw [h.H_zero,add_zero]
theorem via_right {U:β→A} (h:y.Vanish (Y-U)):
  combine x X y U≤combine x X y Y:=by
 apply via_add
 rw [show join X Y-join X U=(Y-U)∘Prod.snd by
  funext p;simp [join]]
 exact (Holds.snd x y).gone h
end combine
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
def cold (x:Desk P α) (t:Exact α):=x.ctx.Q none 0 t
variable [Laws P]
theorem cold_zero (x:Desk P α):cold x 0=0:=
 x.ctx.Q_zero ..
theorem cold_mono (x:Desk P α):Monotone (cold x):=
 fun _ _=>x.ctx.Q_mono none 0
theorem cold_add (x:Desk P α) (t:Exact α) {d:ℝ} (h:0≤d) (f:α→A):
  cold x (t+Test.exact d f)≤cold x t+d*x.H f:=by
 apply x.ctx.Q_add_le none 0 t le_rfl h
 rw [Test.exact_shift,add_neg_cancel]
 apply le_trans _ Test.snd_le
 exact x.ctx.le_reveals (d:=0) (fun _=>le_rfl) (by simp)
theorem cold_sum (x:Desk P α) (t:Exact α)
  {I:Type} {W:I→Type} {d:I→ℝ} (s:Finset I) (h: ∀i,0≤d i)
  (f: ∀i,α→W i):
  cold x (t+ ∑i∈ s,Test.exact (d i) (f i))≤
  cold x t+ ∑i∈ s,d i*x.H (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>
  rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (Test.exact ..),←add_assoc]
  refine (cold_add x _ (h i) _).trans ?_
  linarith only [ih]
theorem cold_merge {c:Flow.Ctx P.flow} {x:Desk P c.Ω}
  (m:Merge c x) (t:Exact c.Ω):
  cold x t=c.Q none 0 t:=by
 have h:=m.joint c none 0 0 (t.pull Prod.fst)
 erw [Flow.Ctx.Q_prod_fst,Flow.Ctx.Q_prod_fst] at h
 exact h
theorem cold_snd (x:Desk P α) (y:Desk P β) (t:Exact β):
  cold (x.pair y) (t.pull Prod.snd)=cold y t:=by
 rw [cold_merge (x.merge_pair y)]
 rw [x.ctx.zero_prod]
 erw [Flow.Ctx.Q_prod_snd]
 rfl
def postage (d:Arch F→ℝ):=wt F* ∑σ,d σ
def stamp (d:Arch F→ℝ) (f:α→A):Ticket F α:=
 fun σ=>Test.exact (d σ) f
omit [Laws P] in
theorem stamp_budget {x:Desk P α} {f:α→A} (r:Reveal x f)
  (t:Ticket F α) {d:Arch F→ℝ} (h: ∀σ,0≤d σ):
  r.k.liquid t+r.r+postage d*x.H f≤
   x.liquid (t+stamp d f):=by
 rw [postage,mul_assoc,Finset.sum_mul]
 simpa [Flow.Request.rebate] using! r.kernel.budget t d h ⟨∅,0,by simp⟩
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Window MeasureTheory
namespace Chart
variable {D:Dial} (C:Chart D) (d:Recipe) (χ:Color)
def floor {t:ℝ} (V:Vane t) (a:D.Arc) (n:ℤ) (i u:ℝ):=
 C.q.D d*C.r.D d+
  ∫z,C.q.paint d i u (C.x n a) (axis t n z)*
   C.r.paint d (hue χ C.p*i) u (C.y n a) (axis t (n+ppow C.p) z) ∂V.μ
def rate (a:D.Arc) (n:ℤ):=
 C.q.m*C.q.s*(C.r.m*C.r.s)*(logp C.p.1*exp (-C.y n a))
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ}
def token (θ:Nat.Primes→ℝ) (z:RailPoint):=
 Window.weight C.p/d.N^2*
  C.q.pay C.r d (C.q.σ*C.r.σ*hue χ C.p) z.1 (z.1+shift C.p)
   z.2.1 (rot (ppAngle θ C.p) z.2).1
lemma continuous_token:Continuous (C.token d χ θ):=by
 unfold token Strip.pay Strip.f Strip.bankAt Strip.clipAt
 unfold clip rot
 fun_prop
lemma bounded_token: ∃M, ∀z,z.1∈ Set.Ioc C.start C.stop→ |C.token d χ θ z| ≤M:=by
 let h:=C.q.σ*C.r.σ*hue χ C.p
 let g (x:ℝ):=
  let y:=x+shift C.p
  |Window.weight C.p/d.N^2| *(|C.q.f x*C.r.f y| *
   (|C.q.bankAt x*C.r.bankAt y| +
    |h| *(|C.q.clipAt x| * |C.r.clipAt y|)+
    |d.η^2/3| *(|C.q.clipAt x/d.η| * |C.r.clipAt y/d.η|)))
 have hg:Continuous g:=by
  unfold g Strip.f Strip.bankAt Strip.clipAt;fun_prop
 obtain ⟨M,hM⟩:=(isCompact_Icc (a:=C.start) (b:=C.stop)).bddAbove_image hg.continuousOn
 refine ⟨M,fun z hz=>le_trans ?_ (hM ⟨z.1,Set.Ioc_subset_Icc_self hz,rfl⟩)⟩
 dsimp only [token,Strip.pay,g,h]
 rw [abs_mul,abs_mul (C.q.f _*_)]
 apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
 apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
 refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl ?_)) ?_)
 all_goals
  rw [abs_mul,abs_mul (Window.clip ..)]
  gcongr 2<;>apply clip_le_left
variable (F:Fleet D S θ) (hp:C.p.1∈ S)
lemma floor_moments (n:ℤ) (a:D.Arc):
  ∃X Y, ∀i u,(i=1∨i= -1)→
   C.rate a n*C.floor d χ ((F.rib _ hp).wind a) a n i u=
    (F.rib _ hp).sample (C.token d χ θ) n a+i*u*X+(u^2-1/3)*Y:=by
 unfold Rib.sample token
 simp_rw [integral_const_mul,rot_rot,show ppAngle θ C.p+n*θ C.p.1=
   ((↑(n+ppow C.p:ℤ)):ℝ)*θ C.p.1 by simp [ppAngle,add_mul,add_comm]]
 exact C.q.polar_paint d C.r C.p (hue χ C.p) (C.x n a) (C.y n a) rfl
  (axis_measurable (θ C.p.1) n) (axis_measurable (θ C.p.1) (n+ppow C.p))
variable {G:Scale} {J:Obj}
structure Funded (U:Dither G J) (a:D.Arc) (n:ℤ)
  (W:(J→G.R)):Prop where
 legal:Legal W
 paid: ∀j i u,(i=1∨i= -1)→ |u| ≤1→
  U.sign j= G.ofReal i→HasSt (U.u j) u→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal (C.floor d χ ((F.rib _ hp).wind a) a n i u)) (W j)
variable [Testable J]
lemma Funded.yield {U:Dither G J} {a:D.Arc} {n:ℤ}
   {W:(J→G.R)} (h:C.Funded d χ F hp U a n W)
   (r:G.R) (hr:HasSt r (C.rate a n)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal ((F.rib _ hp).sample (C.token d χ θ) n a)) (r*rexpect U.P W):=by
 have hl:=h.legal
 rw [rexpect, ←reval_mul _ _ hl]
 refine U.lower (legal_bin Scale.legal_mul (legalK r) hl) _ _ (C.floor_moments d χ F hp n a)
   (fun j i u hi hu hs ht=> ?_)
 have pos:0<C.rate a n:=by
   have:=C.q.weight;have:=C.r.weight
   have:=C.q.s_pos;have:=C.r.s_pos;have:=logp_pos C.p.1
   unfold rate;positivity
 have r0:0<r:=lt_of_not_ge fun e=>
   (HasSt.zero.lt hr).mp pos (Growth.AlmostLE.of_le e)
 have h₁:=h.paid j i u hi hu hs ht
 generalize C.floor d χ _ _ _ i u=z at*
 refine AlmostLE.trans (y:=r*G.ofReal z) ?_ ?_
 · exact Growth.AlmostEq.le (Growth.AlmostEq.symm (hr.mul (HasSt.ofReal G z)))
 · exact Growth.AlmostLE.mul_left_nonneg h₁ r0.le hr.bdd
lemma harvest (A:D.Arc→G.R) (hA:Legal A) (hn: ∀a,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (0) (A a))
  (h: ∀a n,C.Hit a→C.rise a= std n→HasSt (C.lo a) (C.x n a)→
   HasSt (C.hi a) (C.y n a)→
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal ((F.rib _ hp).sample (C.token d χ θ) n a)) (A a)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal (C.q.reward C.r d F.tracks χ C.p/d.N^2)) (reval C.mesh.measure A):=by
 obtain ⟨M,hM⟩:=C.bounded_token (θ:=θ) d χ
 have k:=(F.rib _ hp).pin _ _ C.short.le (C.token d χ θ) (C.continuous_token d χ)
  hM A hA hn (fun n a ha=>by
   obtain ⟨h₁,h₂,h₃,h₄⟩:=C.interior ha
   exact h _ _ h₁ h₂ h₃ h₄)
 rw [Strip.reward,Tracks.strip,dite_eq_left hp,C.meet,mul_div_right_comm]
 unfold token at k
 rw [integral_const_mul] at k
 exact k
end Chart
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Square Window
namespace Mesh
variable (P:Mesh)
def arc (i:P.I) (x:(fixed ℝ)):=fence (P.left i+x) P.ℓ
def rail (i:P.I) (n:ℤ):=P.arc i ((n:(fixed ℝ))*std P.d)
lemma arc_ell (i x):(P.arc i x).ell=P.ℓ:=fence.ell P.short.1
lemma arc_scale (i x y):(P.arc i x).scale (hexp y)=P.arc i (x+y):=by
 rw [arc,arc,fence.scale P.short.1,add_assoc]
lemma arc_subset (i x):P.arc i x⊆ fence x (std P.d):=
 fence.subset P.short.1 (by nlinarith [P.placement i]) (by nlinarith [P.placement i])
lemma arc_apart (i j x) (ne:i≠j):(P.arc i x).Apart (P.arc j x):=by
 apply fence.apart P.short.1 P.short.1
 have hl:=P.short.1
 rintro t ⟨a,b⟩ ⟨c,d⟩
 unfold left at a b c d
 rcases Chart.arcSep57 ne with u|u<;>
  linarith only [a,b,c,d,mul_le_mul_of_nonneg_right u hl.le]
end Mesh
lemma pp_scale (p:Nat.Primes) (k:ℕ):
  hexp (std (k*logp p))=(p.val:(fixed ℝ))^k:=by
 have e:hexp (std (k*logp p))= std (exp (k*logp p)):=
  (Lift.rep_map exp (rep_std .first (k*logp p))).unique (rep_std _ _)
 rw [e,logp,exp_nat_mul,exp_log (by exact_mod_cast p.property.pos),std_pow,std_natCast]
namespace Chart
variable {D:Dial} (C:Chart D)
def low (a:D.Arc):=fence (C.lo a) C.mesh.ℓ
def high (a:D.Arc):=fence (C.hi a) C.mesh.ℓ
lemma low_ell (a):(C.low a).ell=C.mesh.ℓ:=fence.ell C.mesh.short.1
lemma high_ell (a):(C.high a).ell=C.mesh.ℓ:=fence.ell C.mesh.short.1
lemma scale (a):
  (C.low a).scale ((C.p.1.val:(fixed ℝ))^ppow C.p)=C.high a:=by
 rw [low,←pp_scale,fence.scale C.mesh.short.1]
 rfl
lemma low_subset (ε a) (h:C.Hit a):C.low a⊆(C.q.slot ε).I:=by
 rw [Strip.slot_I]
 have v:=(C.contain a h).1
 rw [std_add] at v
 exact fence.subset C.mesh.short.1 v.1 v.2
lemma high_subset (ε a) (h:C.Hit a):C.high a⊆(C.r.slot ε).I:=by
 rw [Strip.slot_I]
 have v:=(C.contain a h).2
 rw [std_add] at v
 exact fence.subset C.mesh.short.1 v.1 v.2
lemma rail (a n) (hr:C.rise a= std n):
   C.low a=C.mesh.rail a n∧
    C.high a=C.mesh.rail a (n+ppow C.p):=by
 unfold low high Mesh.rail Mesh.arc hi lo
 rw [hr]
 rw [hintCast_std]
 constructor
 · rfl
 · simp only [Int.cast_add,Int.cast_natCast,add_mul,shift,std_mul,std_natCast,add_assoc]
end Chart
namespace Layout
variable {I E:Type} (L:Layout I E) {S} (h:L.Legal S)
include h
variable (D:Dial) (e e' :E)
 (hp:(L.step e).q.1=(L.step e').q.1)
 (a a')
 (ha:(L.chart D e).Hit a)
 (ha' :(L.chart D e').Hit a')
 (ne:(e,a)≠(e',a'))
include hp ha ha' ne in
lemma low_apart:((L.chart D e).low a).Apart ((L.chart D e').low a'):=by
 apply fence.apart (Mesh.short _).1 (Mesh.short _).1
 intro t ht ht'
 have w:=L.low_unique h _ _ hp _ _ ha ha' _ ht ht'
 exact ne (Prod.ext w.1 w.2)
include hp ha ha' ne in
lemma high_apart:((L.chart D e).high a).Apart ((L.chart D e').high a'):=by
 apply fence.apart (Mesh.short _).1 (Mesh.short _).1
 intro t ht ht'
 have w:=L.high_unique h _ _ hp _ _ ha ha' _ ht ht'
 exact ne (Prod.ext w.1 w.2)
end Layout
namespace Strip
variable (q:Strip) (D:Dial)
abbrev mesh:=D.mesh q.ℓ q.pos
def arc (a:D.Arc):=(q.mesh D).arc a (std q.x)
lemma arc_ell (a):(q.arc D a).ell=(q.mesh D).ℓ:=Mesh.arc_ell ..
lemma arc_subset (a ε):q.arc D a⊆(q.slot ε).I:=by
 rw [Strip.slot_I]
 exact (q.mesh D).arc_subset ..
lemma arc_apart (a b) (ne:a≠b):(q.arc D a).Apart (q.arc D b):=
 (q.mesh D).arc_apart a b _ ne
lemma arc_sum:hsum (fun a=>(q.arc D a).ell)= std q.ℓ:=by
 simp_rw [arc_ell,hsum,hsumOn,heval_const]
 have p:=(q.mesh D).npos
 rw [HMeasure.mass_count,HFinset.card_univ,hcard_hFin]
 exact mul_div_cancel₀ _ p.ne'
end Strip
namespace Return.Pair
variable {q q' :Strip} {e:Return} (h:e.Pair q q') (D:Dial)
include h
lemma width:(q'.mesh D).ℓ=(q.mesh D).ℓ:=by
 change std q'.ℓ/_=_
 rw [h.ℓ];rfl
lemma arc (a:D.Arc):
  (q'.arc D a).scale ((e.p.val:(fixed ℝ))^(2*e.k))=q.arc D a:=by
 rw [←pp_scale]
 unfold Strip.arc Mesh.arc Mesh.left
 rw [width h,fence.scale (Mesh.short _).1]
 congr 1
 rw [h.x]
 rw [add_assoc,←std_add]
 congr 2
 rw [Return.gap,Nat.cast_mul,Nat.cast_ofNat,sub_add_cancel]
end Return.Pair
namespace Layout.Legal
variable {I E:Type} {L:Layout I E} {S} (h:L.Legal S)
include h
lemma arc_apart (D:Dial) (j j') (a b) (ne:(j,a)≠(j',b)):
   ((L.slot j).arc D a).Apart ((L.slot j').arc D b):=by
 by_cases eq:j=j'
 · subst j'
   exact Strip.arc_apart _ _ _ _ (by rintro rfl;exact ne rfl)
 have p:=L.stamps_apart h 1 j j' eq
 have s:=HB.subset.mp ((L.slot j).arc_subset D a 1)
 have t:=HB.subset.mp ((L.slot j').arc_subset D b 1)
 unfold Slot.Apart HB.Apart at*
 grind
lemma line [Fintype I]: ∃x:ℝ, ∀i:I,
   x≤(L.slot (i,false)).x∧
    (L.slot (i,false)).x+(L.slot (i,false)).ℓ<x+logp L.ret.p:=by
 cases isEmpty_or_nonempty I
 · exact ⟨0,fun i=>isEmptyElim i⟩
 obtain ⟨j,-,hj⟩:=Finset.exists_min_image Finset.univ
   (fun i=>(L.slot (i,false)).x) Finset.univ_nonempty
 exact ⟨_,fun i=>⟨hj _ (Finset.mem_univ i),h.span i j⟩⟩
end Layout.Legal
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
structure Penalty (E:Type*) where
 s:Finset E
 w:E→ℝ
 pos: ∀i,0<w i
 δ:ℝ
 small:0< δ
namespace Penalty
variable {E:Type*} (p:Penalty E)
structure Ok (z:Stock E):Prop where
 on:On p.s z
 lo:0≤z
 hi: ∀i,z i≤2*p.δ
def cost (z:Stock E):=
 ∑i∈ p.s,p.w i/p.δ*(z i-p.δ)^2
def price (z:Stock E) (i:E):=
 2*(p.w i/p.δ)*(z i-p.δ)
variable {z x:Stock E}
lemma bound (h:p.Ok z) (i:E): |p.price z i| ≤2*p.w i:=by
 have:0≤z i:=h.lo i
 unfold price
 have d:=p.small
 have w:=p.pos i
 have u:0≤2*(p.w i/p.δ):=by positivity
 rw [abs_mul,abs_of_nonneg u]
 have h₀: |z i-p.δ| ≤ p.δ:=by rw [abs_le];constructor<;>linarith only [this,h.hi i]
 exact (mul_le_mul_of_nonneg_left h₀ u).trans (by field_simp<;>norm_num)
lemma mix_ok (hx:p.Ok x) (hz:p.Ok z) {t:ℝ} (h0:0≤ t) (h1:t≤1):
  p.Ok (t•x+(1-t)•z):=by
 refine ⟨(hx.on.smul _).add (hz.on.smul _),add_nonneg (smul_nonneg h0 hx.lo) (smul_nonneg (by exact sub_nonneg.mpr h1) hz.lo),fun i=> ?_⟩
 simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
 linarith only [mul_le_mul_of_nonneg_left (hx.hi i) h0,mul_le_mul_of_nonneg_left (hz.hi i) (sub_nonneg.mpr h1)]
lemma convex {t:ℝ} (h0:0≤ t) (h1:t≤1) (x z:Stock E):
  p.cost (t•x+(1-t)•z)≤ t*p.cost x+(1-t)*p.cost z:=by
 unfold cost
 rw [Finset.mul_sum,Finset.mul_sum, ←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i _
 simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
 have h:0≤(p.w i/p.δ)*t*(1-t)*(x i-z i)^2:=by
  exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (p.pos i).le p.small.le) h0) (sub_nonneg.mpr h1)) (sq_nonneg _)
 linarith only [h]
lemma expense (z:Stock E) (hx:On p.s x) {g:ℝ}
  (hg:bill (p.price z) x< g):
  ∀ᶠ r in 𝓝[>] (0:ℝ),p.cost (z+r•x)< p.cost z+r*g:=by
 let b:=bill (p.price z) x
 let c:= ∑i∈ p.s,p.w i/p.δ*(x i)^2
 have h:Tendsto (fun r:ℝ=>b+r*c) (𝓝[>] 0) (𝓝 b):=by
  have t:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id'.mpr nhdsWithin_le_nhds
  simpa using (t.mul_const c).const_add b
 filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hg)] with r hr hr'
 refine lt_of_eq_of_lt ?_ (add_lt_add_right (mul_lt_mul_of_pos_left hr' hr) (p.cost z))
 unfold cost b c
 simp only [hx.cost,Finset.mul_sum, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun i _=> ?_)
 simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
 unfold price;ring
structure Inside (z:Stock E):Prop extends p.Ok z where
 interior: ∀i∈ p.s,0<z i∧z i<2*p.δ
lemma feasible (hz:p.Inside z) (hx:On p.s x):
  ∀ᶠ r in 𝓝[>] (0:ℝ),p.Ok (z+r•x):=by
 have H: ∀ᶠ r in 𝓝 (0:ℝ), ∀i∈ p.s,(z+r•x) i∈ Set.Icc 0 (2*p.δ):=by
  refine (eventually_all_finset _).mpr (fun i hi=> ?_)
  have t:Tendsto (fun r:ℝ=>(z+r•x) i) (𝓝 0) (𝓝 (z i)):=by
    have u:Continuous (fun r:ℝ=>z i+r*x i):=by fun_prop
    simpa using u.tendsto 0
  exact t.eventually (Icc_mem_nhds (hz.interior i hi).1 (hz.interior i hi).2)
 filter_upwards [H.filter_mono nhdsWithin_le_nhds] with r hr
 have hon:=hz.on.add (hx.smul r)
 have hh i:(z+r•x) i∈ Set.Icc 0 (2*p.δ):=by
  by_cases hi:i∈ p.s
  · exact hr i hi
  rw [hon i hi];exact ⟨le_rfl,by linarith only [p.small]⟩
 exact ⟨hon,fun i=>(hh i).1,fun i=>(hh i).2⟩
lemma reset (hz:p.Ok z) {i} (hi:i∈ p.s):
  let x:=z+(p.δ-z i)•lot i
  p.Ok x∧p.cost z-p.cost x= p.w i/p.δ*(z i-p.δ)^2:=by
 classical
 intro x
 have e:x i= p.δ:=by simp [x,lot_apply]
 have eq j (hj:j≠i):x j=z j:=by simp [x,lot_apply,hj.symm]
 have b j:0≤x j∧x j≤2*p.δ:=by
  obtain rfl|hne:=eq_or_ne j i
  · constructor<;>linarith [p.small]
  rw [eq j hne]
  exact ⟨hz.lo j,hz.hi j⟩
 refine ⟨⟨fun j hj=>(eq j (ne_of_mem_of_not_mem hi hj).symm).trans (hz.on j hj),
  fun j=>(b j).1,fun j=>(b j).2⟩, ?_⟩
 unfold cost
 rw [←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i hi (by
  intro j _ hj;rw [eq j hj,sub_self]),e]
 (first | linarith | positivity | ring_nf<;>linarith)
abbrev Dom:=E→Set.Icc (0:ℝ) (2*p.δ)
instance:Nonempty p.Dom:=⟨fun _=>⟨0,le_rfl,by nlinarith [p.small]⟩⟩
def stock (t:p.Dom):Stock E:=
 ∑i∈ p.s,(t i).val•lot i
lemma offers:Offers p.stock:=
 Offers.sum (fun i _=>(Offers.const _).smul (by fun_prop))
lemma stock_ok (t:p.Dom):p.Ok (p.stock t):=by
 classical
 have e i:p.stock t i= if i∈ p.s then (t i).val else 0:=by
   simp [stock,lot_apply]
 refine ⟨fun i h=>by simp [e,h], ?_, ?_⟩
 · exact Finset.sum_nonneg (fun i _=>smul_nonneg (t i).property.1 (lot_nn i))
 · intro i
   rw [e]
   split
   · exact (t i).property.2
   · linarith [p.small]
lemma exists_stock (h:p.Ok z): ∃t,p.stock t=z:=
 ⟨fun i=>⟨z i,h.lo i,h.hi i⟩,h.on.expand.symm⟩
lemma continuous:Continuous (fun t=>p.cost (p.stock t)):=by
 unfold cost
 apply continuous_finsetSum
 intro i _
 have h:Continuous (fun t=>p.stock t i-p.δ):=(p.offers.cont i).sub continuous_const
 simp only [pow_two]
 exact (continuous_const (y:=p.w i/p.δ)).mul (h.mul h)
end Penalty
end OAI.NumberTheory.RankCircuits.PF
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
variable {P:Type*} [Lattice P] [Zero P] [Kit P]
variable {Q:Type*} [Lattice Q] [Zero Q] [Kit Q]
structure Lax (F:P→Q):Prop where
 zero:F 0=0
 sup (x y):F (x⊔y)= F x⊔F y
 add (x t):F (shift x t)= shift (F x) t
 segment (x y) {t}:UnitSeg t→F (seg x y t)≤ seg (F x) (F y) t
lemma mono_trace:Monotone (tr:P→ℝ):=
 StrictMono.monotone (fun _ _=>tr_strict)
lemma seg_trace (x y:P) {t} (u:UnitSeg t):
  tr (seg x y t)=(1-t)*tr x+t*tr y:=by
 let d:=(1-t)*tr x+t*tr y-tr (seg x y t)
 let k:=(1-t)*D 0 x+t*D 0 y-t*(1-t)*D x y-D 0 (seg x y t)
 have b (c:ℝ):c*d≤k:=by
  have h:=cat x y (shift 0 (c/2)) u
  rw [D_sym,D_sym x (shift ..),D_sym y,D_shift,D_shift,D_shift] at h
  unfold d k
  linear_combination h
 symm
 apply sub_eq_zero.mp
 change d=0
 by_contra n
 have h:=b ((k+1)/d)
 rw [div_mul_cancel₀ _ n] at h
 linarith
lemma seg_left (x y:P) {t} (u:UnitSeg t):
  D (seg x y t) x= t^2*D x y:=by
 have z:UnitSeg 0:=⟨le_rfl,zero_le_one⟩
 have h:=D_seg_left x y z
 have e:seg x y 0=x:=D_zero.mp <| by linarith [D_nn (seg x y 0) x]
 simpa only [e,sub_zero] using D_seg x y u z
lemma half_contraction (z x y:P):
  D (seg z x (1/2)) (seg z y (1/2))≤D x y/4:=by
 have a:=cat z x (seg z y (1/2)) half
 rw [D_sym z (seg ..),D_sym x,seg_left _ _ half] at a
 have b:=cat z y x half
 rw [D_sym y x] at b
 linarith
lemma flat_of_segment {V:Type} [AddCommGroup V] [Module ℝ V] {F:V→P}
   (z:F 0=0)
   (s: ∀x y, ∀{t:ℝ},UnitSeg t→seg (F x) (F y) t= F ((1-t)•x+t•y)):
   Flat F:=by
 have contract (x y c:V):D (F (x+c)) (F (y+c))≤D (F x) (F y):=by
   have h:=half_contraction (F (x+c+c)) (F x) (F (y+y-x))
   have d:=seg_left (F x) (F (y+y-x)) half
   rw [s _ _ half,s _ _ half,
     show (1-1/(2:ℝ))•(x+c+c)+(1/(2:ℝ))•x=x+c by module,
     show (1-1/(2:ℝ))•(x+c+c)+(1/(2:ℝ))•(y+y-x)=y+c by module] at h
   rw [s _ _ half,
     show (1-1/(2:ℝ))•x+(1/(2:ℝ))•(y+y-x)=y by module,D_sym] at d
   linarith
 have move (x y c:V):D (F (x+c)) (F (y+c))=D (F x) (F y):=
   le_antisymm (contract x y c) (by simpa using contract (x+c) (y+c) (-c))
 refine ⟨⟨z,move⟩,fun x t=> ?_⟩
 have short (x:V) {t} (u:UnitSeg t):D (F (t•x)) 0= t^2*D (F x) 0:=by
   have h:=seg_left (F 0) (F x) u
   rwa [s _ _ u,smul_zero,zero_add,z,D_sym 0] at h
 have pos (t:ℝ) (p:0≤ t):D (F (t•x)) 0= t^2*D (F x) 0:=by
   rcases le_total t 1 with u|u
   · exact short x ⟨p,u⟩
   have n:=(zero_lt_one.trans_le u).ne'
   have h:=short (t•x) ⟨inv_nonneg.mpr p,inv_le_one_of_one_le₀ u⟩
   rw [inv_smul_smul₀ n] at h
   rw [h]
   field_simp
 rcases le_total 0 t with p|p
 · exact pos t p
 have h:=move (t•x) 0 (-t•x)
 rw [zero_add,show t•x+ -t•x=0 by module,z,D_sym,pos _ (neg_nonneg.mpr p),neg_sq] at h
 exact h.symm
namespace Lax
variable {F:P→Q} (h:Lax F)
include h
lemma mono:Monotone F:=
 fun _ _ e=>sup_eq_right.mp (by rw [←h.sup,sup_eq_right.mpr e])
lemma tilt:Tilt (fun x=> -tr (F x)) where
 zero:=by rw [h.zero,tr_zero,neg_zero]
 conc x y _ u:=by
  have l:=mono_trace (h.segment x y u)
  rw [seg_trace _ _ u] at l
  linarith
 modular x y:=by
  rw [h.sup]
  have l:tr (F (x⊓y))≤ tr (F x⊓F y):=
   mono_trace (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
  linarith [tr_sort (F x) (F y)]
variable (A:Plane P) (z: ∀v,tr (F (A.base v))=0)
include z
lemma chart:Chart (fun f=>F (A.render f)):=by
 have act:=h.tilt.active_of_aff A (by
   intro v c
   rw [h.add,h.add,tr_shift,tr_shift,z,z]
   linarith)
 apply Chart.of_sort
 · rw [A.render_zero,h.zero]
 · intro _ p c;rw [A.render_shift p,h.add]
 · exact (LL.times act (-1)).congr (by intros;ring)
 · exact fun p q e=>h.mono (A.mono p q e)
 · intro _ _ p q;left;rw [A.render_sup p q,h.sup]
lemma flat:Flat (fun v=>F (A.base v)):=by
 apply flat_of_segment (by rw [A.flat.base,h.zero])
 intro x y t u
 refine (eq_of_trace ?_ ?_).symm
 · rw [←A.flat.seg_eq x y u]
   exact h.segment _ _ u
 · rw [z,seg_trace _ _ u,z,z];ring
lemma shadow: ∃B:Plane Q,
  (∀v,B.base v= F (A.base v))∧
  (∀{f},PL f→B.render f= F (A.render f)):=by
 refine ⟨⟨_,h.flat A z⟩,fun _=>rfl,?_⟩
 intro f p
 symm
 apply (h.chart A z).render _ p
 exact fun v=>congrArg F (A.aim_eq v)
end Lax
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
namespace OAI.NumberTheory.EllipticRank
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
section
open OAI.NumberTheory.RankCircuits.NSA Growth
variable {G H:Scale}
theorem p67large {x y:fixed ℝ} (hm:G.Mod x) (hy:0≤y) (h:pinMuch G.v 1 y):x≤y:=by
 exact (le_abs_self x).trans (by simpa only [abs_of_nonneg hy] using (Much.abs_lt (Grow.trans_much hm h)).le)
theorem p67card (x:fixed ℝ) (h:1≤x) (m:G.Mod x):0<G.res x:=by
 have b:=(Scale.res_le_iff G.mod_one m).mpr (AlmostLE.of_le h)
 rw [Scale.res_one] at b
 exact zero_lt_one.trans_le b
theorem p67le (x:fixed ℝ) (d:G.R) (m:G.Mod x) (h:pinLe G.v d.val x):d≤G.res x:=
 Scale.R.le_iff.mpr (AlmostLE.trans h (AlmostEq.le (Scale.res_approx m)))
theorem p67le' (x:fixed ℝ) (d:G.R) (m:G.Mod x) (h:pinLe G.v x d.val):G.res x≤d:=
 Scale.R.le_iff.mpr (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (Scale.res_approx m))) h)
end
end OAI.NumberTheory.EllipticRank
end
