import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D014
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D015
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B022
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ:Type w₁) where
 data:Env Γ
 holds:(j:Stage)→(Sample→Γ)→Prop
 valid: ∃j s,Models j data s∧holds j s
 move: ∀{j s},holds j s→ ∀r:Reidx j,holds r.stage (fun i=>s (r i))
private abbrev wdBase:CapturePack Unit where
 data:=empty
 holds _ _:=True
 valid:=⟨.first,_,models_empty,trivial⟩
 move _ _:=trivial
private abbrev wdPush {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Type w₂)
  {I:Obj.{w₂}} (x:I)
  (hr: ∀j s,b.holds j s→Rep j I (fun i=>F (s i)):=by
    intro j s h
    casesm*_∧_
    solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]):
  CapturePack (Sigma F) where
 data:=push _ F _ b.data x
 holds j u:=b.holds j (fun i=>(u i).1)∧Rep j x (fun i=>(u i).2)
 valid:=by
  obtain ⟨j,s,m,h⟩:=b.valid
  obtain ⟨r,y,k⟩:=(hr j s h).exists_rep x
  exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
 move h r:=⟨b.move h.1 r,h.2.reidx r⟩
private abbrev wdProof {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Prop)
  {p:Prop} (x:p)
  (hr: ∀j s,b.holds j s→Tr j p (fun i=>F (s i)):=by
    intro j s h
    casesm*_∧_
    solve_by_elim (maxDepth:=32) [tr_readProp,tr_nonempty,tr_not,rep_std,rep_readType,models_push,models_empty,rep_read]):
  CapturePack (Subtype F) where
 data:=assumeProof _ F _ b.data x
 holds j u:=b.holds j (fun i=>(u i).1)
 valid:=by
  obtain ⟨j,s,m,h⟩:=b.valid
  obtain ⟨r,_,k⟩:=reindex_of_eventually ((hr j s h).mp x)
  exact ⟨_,_,models_assumeProof Γ F p b.data x _ k (m.reidx r),b.move h r⟩
 move h r:=b.move h r
private abbrev wdRead {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Type w₂)
 (f: ∀u,F u) {I:Obj.{w₂}}
 (hr: ∀j s,b.holds j s→Rep j I (fun i=>F (s i)):=by
  intro j s h
  casesm*_∧_
  solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]):
 I:=read _ F f b.data I (by
  obtain ⟨j,s,m,h⟩:=b.valid
  exact fits _ _ _ _ _ _ m (hr j s h))
end
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdPoint {p:Prop}
  (s:{q:Sample→Prop // Tr .first p q}:=by
   refine ⟨?_,?r⟩
   case r=>
    solve_by_elim (maxDepth:=48) [tr_eq,tr_and,tr_or,tr_not,tr_arrow,tr_iff,
     tr_fact,tr_all,tr_ex,tr_nonempty,tr_std,tr_readProp,rep_read,rep_readType,
     models_push,models_assumeProof,models_empty,rep_std,Rep.reidx])
  (h: ∀i,s.val i):p:=
 Transfer.finish p _ s.property h
open OAI.NumberTheory.RankCircuits.NSA renaming fixed->fQ,HMatrix->hQ,HGL->gQ,Legal->zQ,IPred->pQ,ProdObj->rQ,HIdx->iQ
namespace OAI.NumberTheory.RankCircuits
noncomputable section
open NSA.ShelfModel
private abbrev r3:=fixed ℝ
private abbrev n3:=fixed ℕ
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much->m31,AlmostEq->e31,AlmostLE->l31
namespace NSA
open Pin21
private abbrev ix31 (I:Obj) [iQ I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
end NSA
section
namespace Igneous
open EC NSA Growth ScaleSeq
open Matrix
open MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev ctxT:=ad start tileCount
private abbrev ctxP (p:pQ Tile):=ad ctxT p
namespace Realizes
private lemma card31:gS.Mod (hcard Col):=
 Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_col.1 card_col.2.le
end Realizes
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [iQ S] {s:Γ->Type}
private lemma fi25 (h:Val C S s) (f:∀t,Fintype (s t)):
  Val C (idxFin (I:=S)) (a:=λ t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (λ i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=iQ S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀t,DecidableEq (s t)):
  Val C (idxDec (I:=S)) (a:=λ t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (λ i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=iQ S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private abbrev rk25:=ad start rack
private lemma bi25:Val rk25 Bit (λ t=>t.2.Bit):=(im rk25 Bit).val
private lemma bf25:Val rk25 (idxFin (I:=Bit)) (a:=λ t=>Fintype t.2.Bit) (λ_=>inferInstance):=fi25 bi25 _
private lemma bd25:Val rk25 (idxDec (I:=Bit)) (a:=λ t=>DecidableEq t.2.Bit) (λ_=>inferInstance):=de25 bi25 _
private lemma mi25:Val rk25 Marker (λ t=>t.2.Marker):=(im rk25 Marker).val
private lemma mf25:Val rk25 (idxFin (I:=Marker)) (a:=λ t=>Fintype t.2.Marker) (λ_=>inferInstance):=fi25 mi25 _
private lemma md25:Val rk25 (idxDec (I:=Marker)) (a:=λ t=>DecidableEq t.2.Marker) (λ_=>inferInstance):=de25 mi25 _
private lemma ci25:Val rk25 Col (λ t=>t.2.Col):=(im rk25 Col).val
private lemma cf25:Val rk25 (idxFin (I:=Col)) (a:=λ t=>Fintype t.2.Col) (λ_=>inferInstance):=fi25 ci25 _
private lemma cd25:Val rk25 (idxDec (I:=Col)) (a:=λ t=>DecidableEq t.2.Col) (λ_=>inferInstance):=de25 ci25 _
private lemma mv31:Val rk25 Move (λ t=>t.2.Move):=(im rk25 Move).val
private lemma tl31:Val rk25 Tile (λ t=>t.2.Tile):=(im rk25 Tile).val
private abbrev ask31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
   |apply pushV|apply emptyV
   |apply here|apply here1|apply here2
   |(solve|repeat' first|apply hereD|exact here|exact tl31|exact mv31|exact bi25|exact bf25|exact bd25|exact mi25|exact mf25|exact md25|exact ci25|exact cf25|exact cd25|apply backV|rfl)
   |apply constV|apply dataD|apply typeV|rfl):=d
private lemma mz31 (a:hQ Marker Marker ℝ):a*(0:hQ Marker Bit ℝ)=0:=by
 refine (ask31 (ad rk25 a (HMatrix.matImage ℝ mi25 mi25)) _).use ?_
 rintro⟨_,a⟩;exact Matrix.mul_zero _
private lemma zm31 (a:hQ Bit Bit ℝ):(0:hQ Marker Bit ℝ)*a=0:=by
 refine (ask31 (ad rk25 a (HMatrix.matImage ℝ bi25 bi25)) _).use ?_
 rintro⟨_,a⟩;exact Matrix.zero_mul _
end Igneous
end
section
section
namespace Igneous
open NSA Growth ScaleSeq
open scoped Rack
private lemma errorTrap {U V:Type} [Finite U] [Finite V] [Nonempty U] [Nonempty V]
  (p:U->Prop) (f:U×V->ℝ) (z:ℝ):
  letI:=Fintype.ofFinite (U×V)
  ∃i j e,(e=0∨(p i.1∧e=|f i-z|))∧
   |(FProb.uniform Finset.univ Finset.univ_nonempty).eval f-z| ≤
    e+(Nat.card {x // ¬p x}:ℝ)/Nat.card U* |f j-z|:=by
 classical
 let:=Fintype.ofFinite U
 let:=Fintype.ofFinite V
 let d x:=|f x-z|
 let e (x:U×V):=if p x.1 then d x else 0
 obtain⟨i,hi⟩:=Finite.exists_max e
 obtain⟨j,hj⟩:=Finite.exists_max d
 refine⟨i,j,e i,by unfold e;split<;>simp_all [d],?_⟩
 have he (x:U×V):
   |f x-z| ≤e i+if ¬p x.1 then d j else 0:=by
  apply le_trans _ (add_le_add_left (hi x) _)
  unfold e
  split
  ·rename_i h;simp[d]
  ·rename_i h;simpa [h] using hj x
 have ft:Fintype.ofFinite (U×V)=(inferInstance:Fintype (U×V)):=Subsingleton.elim ..
 rw[FProb.eval_uniform,ft,Finset.card_univ]
 rw[div_sub' (by positivity),abs_div,abs_of_pos (by positivity:0<(Fintype.card (U×V):ℝ)),
  div_le_iff₀ (by positivity)]
 rw[show (Fintype.card (U×V):ℝ)*z=∑ _:U×V,z by simp,<-Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (λ x _=>he x)).trans_eq ?_)
 rw[Finset.sum_add_distrib,Finset.sum_const,Fintype.sum_prod_type_right]
 simp only [<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_subtype]
 unfold d
 push_cast
 field_simp
variable {I:Obj.{0}} [hf:HFinite I] [hn:Nonempty I] [nt:Nonempty Tile]
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private lemma avb31 (p:pQ Tile):
  Val (ctxP p) (badRatio p) (a:=λ_=>ℝ) (λ t=>(Nat.card {i // ¬t.2 i}:ℝ)/t.1.2):=by
 repeat' first
 |apply here|apply here1|apply here2
 |(solve|repeat' first|apply here|apply backV|apply underV|rfl)
 |apply constV|apply emptyV|apply pushW|apply proofV
 |apply dataW|apply typeV|apply propV|apply eqV|apply andV|apply orV
 |apply unaryV|apply binaryV|apply trueV|apply packV
 |apply iffV|apply negV|apply impV|apply factV|apply inhabitedV
 |apply everyV|apply someV|apply underV|apply backV|(intro;apply laterV)|(intro;apply laterVal)
 |(solve|intro t;first|exact pv25 t.2|exact pv25 t.1.2|exact pv25 t.1.1.2|exact pv25 t.1.1.1.2|exact pv25 t.1.1.1.1.2|infer_instance|(letI h:=t.2;letI g:=t.1.2;infer_instance))
 |(dsimp+instances only [im,Sigma.casesOn];rfl)|rfl
 all_goals try rfl
 all_goals try (simp only[Sigma.casesOn];rfl)
 all_goals try rfl
private lemma abs31 {j:Stage} {x:Hy ℝ} {w:Sample->ℝ} (h:Rep j x w):
  Rep j |x| (λ i=>|w i|):=by
 simp only[abs_eq_max_neg]
 exact Lift.rep_map₂ max h (Lift.rep_map Neg.neg h)
set_option maxHeartbeats 880000 in
private lemma aux31 (p:pQ Tile) (f:Arr (rQ Tile I) r3) (z:r3)
  (j:Stage) (N:Sample->ℕ) (V:Sample->Type) [∀i,Finite (V i)] [∀i,Nonempty (V i)]
  [∀i,Nonempty (Fin (N i))] (P:∀i,Fin (N i)->Prop) (F:∀i,Fin (N i)×V i->ℝ) (Z:Sample->ℝ)
  (u:Rep j Tile (λ i=>Fin (N i))) (v:Rep j I V)
  (hp:Rep j p P) (hf1:Rep j f F) (hz:Rep j z Z)
  (e7:Rep j (badRatio p) (λ i=>(Nat.card {k // ¬P i k}:ℝ)/N i)):
  ∃i j e,(e=0∨(ifst i∈p∧e=|f i-z|))∧
   |heval (HDist.measure (HDist.unif _)) f-z| ≤e+badRatio p* |f j-z|:=by
 classical
 let A i:=Fin (N i)×V i
 have m:Rep j (rQ Tile I) A:=rep_prod u v
 letI ft:∀i,Fintype (A i):=λ i=>Fintype.ofFinite _
 have e:=HDist.rep_uniform m (HFinset.rep_allS m (inferInstance:HFinite (rQ Tile I)).out (λ_=>inferInstance))
  ⟨Classical.ofNonempty,HFinset.mem_univ _⟩ (λ i=>Finset.univ_nonempty)
 let M:=heval (HDist.measure (HDist.unif _)) f
 have l:Rep j M (λ i=>(FProb.uniform (Finset.univ:Finset (A i)) Finset.univ_nonempty).eval (F i)):=by
  unfold M
  rw[heval_arr]
  exact HMeasure.rep_eval m (HDist.rep_measure m e) hf1
 change ∃i j e,(e=0∨(ifst i∈p∧e=|f i-z|))∧|M-z|≤e+badRatio p*|f j-z|
 choose a b t zt using λ i=>errorTrap (P i) (F i) (Z i)
 obtain⟨x,hx⟩:=m.exists_represented a
 obtain⟨y,hy⟩:=m.exists_represented b
 obtain⟨q,hq⟩:=(rep_std j ℝ).exists_represented t
 refine⟨x,y,q,?_⟩
 have e1:=rep_ieval m (rep_std j ℝ) hf1 hx
 have e2:=rep_ieval m (rep_std j ℝ) hf1 hy
 have e3:=rep_ifst u v hx
 have e4:=rep_truth (rep_ieval u (rep_std j Prop) hp e3)
 have e5:=abs31 (Lift.rep_map₂ (λ a b:ℝ=>a-b) e1 hz)
 have e6:=tr_or _ _ _ _ (tr_eq _ _ _ _ _ _ hq (rep_std j (0:ℝ)))
  (tr_and _ _ _ _ e4 (tr_eq _ _ _ _ _ _ hq e5))
 have v1:=abs31 (Lift.rep_map₂ (λ a b:ℝ=>a-b) l hz)
 have v2:=abs31 (Lift.rep_map₂ (λ a b:ℝ=>a-b) e2 hz)
 have e8:=rep_truth (Lift.rep_map₂ (·≤·) v1
  (Lift.rep_map₂ (·+·) hq (Lift.rep_map₂ (·*·) e7 v2)))
 refine (tr_and _ _ _ _ e6 e8).mpr (Filter.Eventually.of_forall λ i=>?_)
 have o:=zt i
 rw[Nat.card_fin] at o
 exact o
set_option maxHeartbeats 1000000 in
private lemma trap (p:pQ Tile) (f:(Arr (((NSA.ProdObj Tile I))) r3)) (z:r3):
  ∃i j e,(e=0∨(ifst i∈p∧e=|f i-z|))∧
   |heval (HDist.measure (HDist.unif _)) f-z| ≤
    e+badRatio p* |f j-z|:=by
 classical
 let c:=ad (ad (ad (ad ctxT I) p) f) z
 obtain⟨j,w,h⟩:=c.ok
 have u:Rep j Tile (λ i=>Fin (w i).1.1.1.1.2):=
  (im ctxT Tile).val.get (s:=λ i=>(w i).1.1.1.1) h.1.1.1.1
 have v:Rep j I (λ i=>(w i).1.1.1.2):=h.1.1.1.2
 obtain⟨r,_,hr⟩:=reindex_of_eventually (((rep_finite v).mp hf.out).and
  (((tr_nonempty _ _ v).mp hn).and ((tr_nonempty _ _ u).mp nt)))
 let W i:=w (r i)
 letI ff:∀i,Finite (W i).1.1.1.2:=λ i=>(hr i).1
 letI ii:∀i,Nonempty (W i).1.1.1.2:=λ i=>(hr i).2.1
 letI tt:∀i,Nonempty (Fin (W i).1.1.1.1.2):=λ i=>(hr i).2.2
 have d:=c.ext h r
 exact aux31 p f z r.stage (λ i=>(W i).1.1.1.1.2) (λ i=>(W i).1.1.1.2)
  (λ i=>(W i).1.1.2) (λ i=>(W i).1.2) (λ i=>(W i).2) (u.reidx r) (v.reidx r)
  d.1.1.2 d.1.2 d.2 ((avb31 p).get (s:=λ i=>⟨(W i).1.1.1.1,(W i).1.1.2⟩) ⟨d.1.1.1.1,d.1.1.2⟩)
set_option maxHeartbeats 650000 in
lemma MostTiles.ravg_approx [Testable ((NSA.ProdObj Tile I))] {P} (h:MostTiles P)
  {a z:r3} (f:((NSA.ProdObj Tile I))->topS.R)
  (ha:topS.Mod a) (hz:topS.Mod z)
  (good:∀i,P (ifst i)->(e31 a ((f i).val) z))
  (lf:zQ f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]):
  (e31 a ((ravg f).val) z):=by
 obtain⟨p,small,on⟩:=h
 obtain⟨v,s⟩:=lf.approxRes
 obtain⟨i,j,e,err,w⟩:=trap p v z
 have lift {x y:Hy ℝ} (u:AlmostEq topS.v x y):AlmostEq a x y:=λ b=>u (b.change ha)
 have m:Much a e 1:=by
  rcases err with t|⟨ip,t⟩
  ·rw[t];exact λ b=>one_ne_zero b.eq_zero
  ·rw[t]
   exact (Grow.of_abs_le (abs_abs _).le).trans_much ((lift (s i)).trans (good i (on _ ip)))
 have d:=reval_approx (f:=f) (g:=v) (HDist.measure (HDist.unif _)) (legal_ieval_const v) s
 have c:topS.Tiny (badRatio p):=λ b=>small (b.change (Bnd.base (QS_cmp _).1 (pu _ _)))
 have q:topS.Mod (v j):=by
  have l:topS.Tiny (v j-(f j).val):=s j
  simpa only[sub_add_cancel] using l.mod.add (f j).mod
 have r:Much a (badRatio p* |v j-z|) 1:=λ b=>c.mul_mod (q.sub hz).abs (b.change ha)
 exact AlmostEq.trans (lift d).symm ((Grow.of_abs_le (w.trans (le_abs_self _))).trans_much (m.add r))
end Igneous
end
end
section
namespace Hearth
open NSA Igneous
namespace Raw
inductive Fuel (k:Rack) where
|one:k.Row->ℝ->Fuel k
|pair:k.Row->ℝ->k.Row->ℝ->Fuel k
variable {k:Rack}
def Fuel.Has:Fuel k->k.Row->ℝ->Prop
|.one r t=>λ i a=>i=r∧a=t
|.pair r t s u=>λ i a=>i=r∧a=t∨i=s∧a=u
def Fuel.OK (cap:ℝ):Fuel k->Prop
|.one _ t=>|t| ≤cap
|.pair r t s u=>r≠s∧|t| ≤cap∧|u| ≤cap
def Fuel.map (f:Fuel k) (g:k.Row->k.Row) (h:k.Row->ℝ->ℝ):Fuel k:=
 match f with
|.one r t=>.one (g r) (h r t)
|.pair r t s u=>.pair (g r) (h r t) (g s) (h s u)
def Fuel.Multiple:Fuel k->Prop
|.one ..=>False|.pair ..=>True
def Fuel.ends:Fuel k->(k.Row× ℝ)×(k.Row× ℝ)
|.one r t=>((r,t),(r,t))
|.pair r t s u=>((r,t),(s,u))
end Raw
def FuelObj:Obj:=(readType _ (λ η=>Raw.Fuel η.2) (push _ (λ_=>Igneous.Rack) _ empty rack))
abbrev Fuel:=FuelObj.El
namespace Fuel
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev rf31:=ad sx rack
variable (f:Fuel) (r:Row) (t:r3) (s:Row) (u:r3)
def one:Fuel:=(im (ad (ad rf31 r) t) _).pick (λ η=>Raw.Fuel.one (k:=η.1.1.2) η.1.2 η.2)
def pair:Fuel:=(im (ad (ad (ad (ad rf31 r) t) s) u) _).pick (λ η=>Raw.Fuel.pair (k:=η.1.1.1.1.2) η.1.1.1.2 η.1.1.2 η.1.2 η.2)
def Has:Prop:=pred (ad (ad (ad rf31 f) r) t) (λ η=>Raw.Fuel.Has η.1.1.2 η.1.2 η.2)
def Uses:Prop:=∃t,f.Has r t
def OK:Prop:=pred (ad (ad rf31 f) clockCap) (λ η=>Raw.Fuel.OK η.2 η.1.2)
lemma cases {motive:Fuel->Prop} (f:Fuel)
  (one:∀r t,motive (.one r t))
  (pair:∀r t s u,motive (.pair r t s u)):
  motive f:=by
 have h:(∃r t,f=.one r t)∨∃r t s u,f=.pair r t s u:=by
  refine (ask (ad rf31 f) _).use ?_
  rintro⟨_,f⟩;cases f<;>simp
 rcases h with ⟨r,t,rfl⟩|⟨r,t,s,u,rfl⟩
 ·exact one ..
 exact pair ..
def shift (a:r3):Fuel:=(im (ad (ad rf31 f) a) _).pick (λ η=>Raw.Fuel.map η.1.2 id (λ_ t=>t+η.2))
def rename (g:(Arr Row Row)):Fuel:=(im (ad (ad rf31 f) g) _).pick (λ η=>Raw.Fuel.map η.1.2 η.2 (λ_ t=>t))
def Multiple:Prop:=pred (ad rf31 f) (λ η=>Raw.Fuel.Multiple η.2)
def firstRow:Row:=(im (ad rf31 f) _).pick (λ η=>(Raw.Fuel.ends η.2).1.1)
def firstTime:r3:=(im (ad rf31 f) _).pick (λ η=>(Raw.Fuel.ends η.2).1.2)
def lastRow:Row:=(im (ad rf31 f) _).pick (λ η=>(Raw.Fuel.ends η.2).2.1)
def lastTime:r3:=(im (ad rf31 f) _).pick (λ η=>(Raw.Fuel.ends η.2).2.2)
@[simp] lemma ok_one:(one r t).OK↔ |t| ≤clockCap:=by
 exact (ask (ad (ad (ad rf31 r) t) clockCap) _).use λ_=>Iff.rfl
@[simp] lemma ok_pair:(pair r t s u).OK↔r≠s∧|t| ≤clockCap∧|u| ≤clockCap:=by
 exact (ask (ad (ad (ad (ad (ad rf31 r) t) s) u) clockCap) _).use λ_=>Iff.rfl
@[simp] lemma has_one (i a):
 (one r t).Has i a↔i=r∧a=t:=by exact (ask (ad (ad (ad (ad rf31 r) t) i) a) _).use λ_=>Iff.rfl
@[simp] lemma has_pair (i a):
 (pair r t s u).Has i a↔i=r∧a=t∨i=s∧a=u:=by exact (ask (ad (ad (ad (ad (ad (ad rf31 r) t) s) u) i) a) _).use λ_=>Iff.rfl
@[simp] lemma uses_one (i):(one r t).Uses i↔i=r:=by simp[Uses]
@[simp] lemma uses_pair (i):(pair r t s u).Uses i↔i=r∨i=s:=by simp[Uses,exists_or]
@[simp] lemma shift_one (a):(one r t).shift a=.one r (t+a):=by exact (ask (ad (ad (ad rf31 r) t) a) _).use λ_=>rfl
@[simp] lemma shift_pair (a):(pair r t s u).shift a=.pair r (t+a) s (u+a):=by exact (ask (ad (ad (ad (ad (ad rf31 r) t) s) u) a) _).use λ_=>rfl
@[simp] lemma rename_one (g):(one r t).rename g=.one (g r) t:=by exact (ask (ad (ad (ad rf31 r) t) g) _).use λ_=>rfl
@[simp] lemma rename_pair (g):(pair r t s u).rename g=.pair (g r) t (g s) u:=by exact (ask (ad (ad (ad (ad (ad rf31 r) t) s) u) g) _).use λ_=>rfl
@[simp] lemma multiple_one:¬(one r t).Multiple:=by exact (ask (ad (ad rf31 r) t) _).use λ_=>id
@[simp] lemma multiple_pair:(pair r t s u).Multiple:=by exact (ask (ad (ad (ad (ad rf31 r) t) s) u) _).use λ_=>True.intro
@[simp] lemma firstRow_one:(one r t).firstRow=r:=by exact (ask (ad (ad rf31 r) t) _).use λ_=>rfl
@[simp] lemma firstRow_pair:(pair r t s u).firstRow=r:=by exact (ask (ad (ad (ad (ad rf31 r) t) s) u) _).use λ_=>rfl
@[simp] lemma firstTime_one:(one r t).firstTime=t:=by exact (ask (ad (ad rf31 r) t) _).use λ_=>rfl
@[simp] lemma firstTime_pair:(pair r t s u).firstTime=t:=by exact (ask (ad (ad (ad (ad rf31 r) t) s) u) _).use λ_=>rfl
@[simp] lemma lastRow_one:(one r t).lastRow=r:=by exact (ask (ad (ad rf31 r) t) _).use λ_=>rfl
@[simp] lemma lastRow_pair:(pair r t s u).lastRow=s:=by exact (ask (ad (ad (ad (ad rf31 r) t) s) u) _).use λ_=>rfl
@[simp] lemma lastTime_one:(one r t).lastTime=t:=by exact (ask (ad (ad rf31 r) t) _).use λ_=>rfl
@[simp] lemma lastTime_pair:(pair r t s u).lastTime=u:=by exact (ask (ad (ad (ad (ad rf31 r) t) s) u) _).use λ_=>rfl
variable {f r t}
lemma Has.uses (h:f.Has r t):f.Uses r:=⟨_,h⟩
lemma OK.cap (h:f.OK) (m:f.Has r t):|t| ≤clockCap:=by
 cases f using Fuel.cases
 ·rw[has_one] at m;rcases m with ⟨rfl,rfl⟩;exact (ok_one ..).mp h
 rw[ok_pair] at h;rw[has_pair] at m
 rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·exact h.2.1
 exact h.2.2
variable (f)
lemma has_first:f.Has f.firstRow f.firstTime:=by
 cases f using Fuel.cases<;>simp
@[simp] lemma shift_zero:f.shift 0=f:=by cases f using Fuel.cases<;>simp
lemma shift_shift (a b):(f.shift a).shift b=f.shift (a+b):=by
 cases f using Fuel.cases<;>simp[add_assoc]
@[simp] lemma uses_shift (a):(f.shift a).Uses r↔f.Uses r:=by
 cases f using Fuel.cases<;>simp
lemma has_shift (a):(f.shift a).Has r (t+a)↔f.Has r t:=by
 cases f using Fuel.cases<;>simp
variable {α:Type*}
open Classical in
def fold (a:Row->r3->α) (b:Row->r3->Row->r3->α):α:=
 if f.Multiple then b f.firstRow f.firstTime f.lastRow f.lastTime else a f.firstRow f.firstTime
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
lemma legal_fold {S:Space} [Law α S]:zQ (fold (α:=α)):=by
 refine legal_fun λ_ _ p=>plot_fun λ_ r _ a=>plot_fun λ_ s _ b=>?_
 have h:=(p.reindex r).reindex s
 have u:zQ firstRow:=by
  refine legal_fun λ_ _ e=>?_
  unfold firstRow Image.pick
  apply plot_read
  apply plot_push _ _ _ e
  exact (legal_all _).plot
 have v:zQ firstTime:=by
  refine legal_fun λ_ _ e=>?_
  unfold firstTime Image.pick
  apply plot_read
  apply plot_push _ _ _ e
  exact (legal_all _).plot
 have w:zQ lastRow:=by
  refine legal_fun λ_ _ e=>?_
  unfold lastRow Image.pick
  apply plot_read
  apply plot_push _ _ _ e
  exact (legal_all _).plot
 have z:zQ lastTime:=by
  refine legal_fun λ_ _ e=>?_
  unfold lastTime Image.pick
  apply plot_read
  apply plot_push _ _ _ e
  exact (legal_all _).plot
 have m:zQ Multiple:=by
  refine legal_fun λ_ _ e=>?_
  unfold Multiple pred
  apply plot_readProp
  apply plot_push _ _ _ e
  exact (legal_all _).plot
 classical
 exact plot_ite (m.map h) ((((b.app (u.map h)).app (v.map h)).app (w.map h)).app (z.map h))
  (((a.reindex s).app (u.map h)).app (v.map h))
variable (r t)
@[simp] lemma fold_one (a b):(one r t).fold (α:=α) a b=a r t:=by simp[fold]
@[simp] lemma fold_pair (a b):(pair r t s u).fold (α:=α) a b=b r t s u:=by simp[fold]
variable [Add α]
def total (g:Row->r3->α):α:=
 f.fold g (λ i a j b=>g i a+g j b)
@[simp] lemma total_one (g):(one r t).total (α:=α) g=g r t:=by simp[total]
@[simp] lemma total_pair (g):(pair r t s u).total (α:=α) g=g r t+g s u:=by simp[total]
lemma total_mono [Preorder α] [AddLeftMono α] [AddRightMono α]
  {g h:Row->r3->α} (hle:∀i a,f.Has i a->g i a≤h i a):
  f.total g≤f.total h:=by
 cases f using Fuel.cases
 ·rw[total_one,total_one]
  apply hle;simp
 rw[total_pair,total_pair]
 exact add_le_add (hle _ _ (by simp)) (hle _ _ (by simp))
lemma total_congr {g h:Row->r3->α} (he:∀i a,f.Has i a->g i a=h i a):
  f.total g=f.total h:=by
 cases f using Fuel.cases
 ·rw[total_one,total_one]
  apply he;simp
 rw[total_pair,total_pair]
 exact congrArg₂ _ (he _ _ (by simp)) (he _ _ (by simp))
lemma total_shift (a) (g:Row->r3->α):
  (f.shift a).total g=f.total (λ i t=>g i (t+a)):=by
 cases f using Fuel.cases<;>simp
end Fuel
end Hearth
end
section
namespace NSA
open Matrix Pin21
variable {I:Obj} [iQ I]
variable (x y:(Arr I r3))
universe vv31
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ->Type vv31}
   {A B E:Type} {op:A->B->E} {x:Arr S (fQ A)} {y:Arr S (fQ B)}
   {f:∀t,s t->A} {g:∀t,s t->B}
   (hs:Val D S s) (hx:Val D x (a:=λ t=>s t->A) f) (hy:Val D y (a:=λ t=>s t->B) g):
   Val D (arrLift op x y) (a:=λ t=>s t->E) (λ t i=>op (f t i) (g t i)):=
 ⟨λ h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
private abbrev av31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
  |apply here|apply hereD|apply here1|apply here1D|apply here2
  |(solve|repeat' first|apply here|apply hereD|apply backV|rfl)
  |apply constV|apply emptyV|apply pushV|apply dataD|apply vec31|apply mapV|apply mapV₂|rfl):=d
def dil:gQ I ℝ:=
 (by refine (im (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) _ (glImage24 ℝ (prev here2) here2 here1)).pick ?_;rintro⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩;letI:=fi;letI:=de;exact (SPD.diagE λ i=>x i/2).gl)
def htotal:r3:=(by refine (im (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) _ ⟨_,constV⟩).pick ?_;rintro⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩;letI:=fi;letI:=de;exact ∑i,x i)
@[simp] lemma htotal_zero:htotal (0:(Arr I r3))=0:=by refine (askM (ix31 I) _).use ?_;rintro⟨⟨⟨_,I⟩,fi⟩,de⟩;letI:=fi;letI:=de;simp
set_option maxHeartbeats 360000 in
lemma htotal_add:htotal (x+y)=htotal x+htotal y:=by refine (av31 (ad (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) y (HMatrix.vecImage ℝ (prev (here2)))) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩,y⟩;letI:=fi;letI:=de;simp[Finset.sum_add_distrib]
set_option maxHeartbeats 360000 in
@[simp] lemma htotal_neg:htotal (-x)=-(htotal x):=by refine (av31 (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩;letI:=fi;letI:=de;simp
set_option maxHeartbeats 360000 in
open Classical in
lemma dil_entry (i j:I):
  hm (dil x) i j=if i=j then hexp (x i/2) else 0:=by
 split<;>rename_i h<;>revert h<;>(refine (askM (ad (ad (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) i ⟨_,prev (here2)⟩) j ⟨_,prev (prev (here2))⟩) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩,i⟩,j⟩;letI:=fi;letI:=de;intro h)
 all_goals change diagonal _ i j=_
 ·change i=j at h;subst j;exact diagonal_apply_eq ..
 ·exact diagonal_apply_ne _ h
set_option maxHeartbeats 360000 in
lemma dil_det:hdet (hm (dil x))=hexp (htotal x/2):=by
 refine (askM (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩;letI:=fi;letI:=de
 change (diagonal _).det=_
 rw[det_diagonal,<-Real.exp_sum,<-Finset.sum_div]
 rfl
set_option maxHeartbeats 360000 in
lemma dil_mulVec (i:I):
  hmvec (hm (dil x)) y i=hexp (x i/2)*y i:=by
 refine (askM (ad (ad (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) y (HMatrix.vecImage ℝ (prev (here2)))) i ⟨_,prev (prev (here2))⟩) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩,y⟩,i⟩;letI:=fi;letI:=de;exact mulVec_diagonal ..
private lemma addD31 {n:Type*} [Fintype n] [DecidableEq n] (x y:n->ℝ):
  (SPD.diagE λ i=>(x i+y i)/2).gl=(SPD.diagE λ i=>x i/2).gl*(SPD.diagE λ i=>y i/2).gl:=by
 rw[<-SPD.gl_diagE_add]
 simp[add_div,Pi.add_def]
set_option maxHeartbeats 950000 in
lemma dil_add:dil (x+y)=dil x*dil y:=by
 refine (av31 (ad (ad (ix31 I) x (HMatrix.vecImage ℝ (here2))) y (HMatrix.vecImage ℝ (prev (here2)))) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩,y⟩;letI:=fi;letI:=de
 exact addD31 x y
@[simp] lemma dil_zero:dil (0:(Arr I r3))=1:=by
 apply mul_left_cancel (a:=dil (0:(Arr I r3)))
 rw[mul_one,<-dil_add,add_zero]
@[simp] lemma dil_neg:dil (-x)=(dil x)⁻¹:=
 eq_inv_of_mul_eq_one_right (by rw[<-dil_add,add_neg_cancel,dil_zero])
lemma dil_off (p:pQ I) (h:∀i,i∉p->x i=0):
  FixedOff p (dil x):=by
 intro i j hij
 rw[dil_entry,hm_one_apply]
 split
 ·subst j
  rw[h i (or_self_iff.mp hij),zero_div]
  refine (askM start _).use ?_;intro;exact Real.exp_zero
 ·rfl
private lemma perm31 {Γ:Type*} {C:Context Γ} {S:Obj.{vv31}} {a:Γ->Type vv31} (h:Val C S a):
 Val C (HPerm S) (λ t=>Equiv.Perm (a t)):=⟨λ g=>rep_equiv (h.get g) (h.get g)⟩
def reorder (r:HPerm I):gQ I ℝ:=
 (by refine (im (ad (ix31 I) r ⟨_,perm31 here2⟩) _ (glImage24 ℝ (prev here2) here2 here1)).pick ?_;rintro⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,r⟩;letI:=fi;letI:=de;change Equiv.Perm I at r;exact permMatrixHom.toHomUnits r)
variable (r:HPerm I)
set_option maxHeartbeats 360000 in
lemma reorder_turn:Turn (reorder r):=by
 unfold Turn
 refine (askM (ad (ix31 I) r ⟨_,perm31 here2⟩) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,r⟩;letI:=fi;letI:=de;change Equiv.Perm I at r
 change (Equiv.Perm.permMatrix ℝ _)ᵀ=_
 exact transpose_permMatrix ..
set_option maxHeartbeats 360000 in
open Classical in
lemma reorder_entry (i j:I):
  hm (reorder r) i j=if i=r j then 1 else 0:=by
 split<;>rename_i h<;>revert h<;>(refine (askM (ad (ad (ad (ix31 I) r ⟨_,perm31 here2⟩) i ⟨_,prev (here2)⟩) j ⟨_,prev (prev (here2))⟩) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,r⟩,i⟩,j⟩;letI:=fi;letI:=de;change Equiv.Perm I at r;intro h)
 all_goals change Equiv.Perm.permMatrix ℝ r.symm i j=_
 ·change i=r j at h;simp[h,r.symm_apply_eq]
 ·change i≠r j at h;simp[h,r.symm_apply_eq]
set_option maxHeartbeats 680000 in
lemma reorder_apply (i:I):
  hmvec (hm (reorder r)) x i=x (r⁻¹ i):=by
 suffices∀j:I,hmvec (hm (reorder r)) x (r j)=x j by
  simpa only[HPerm.apply_inv_self] using this (r⁻¹ i)
 intro j
 refine (askM (ad (ad (ad (ix31 I) r ⟨_,perm31 here2⟩) x (HMatrix.vecImage ℝ (prev (here2)))) j ⟨_,prev (prev (here2))⟩) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,r⟩,x⟩,i⟩;letI:=fi;letI:=de;change Equiv.Perm I at r
 change (Matrix.mulVec (Equiv.Perm.permMatrix ℝ r.symm) x) (r i)=x i
 rw[permMatrix_mulVec];simp
set_option maxHeartbeats 360000 in
open Classical in
lemma reorder_off (p:pQ I) (h:∀i,i∉p->r i=i):
  FixedOff p (reorder r):=by
 intro i j hij
 rw[reorder_entry,hm_one_apply]
 rcases hij with hi|hj
 ·have:i=r j↔i=j:=by
   have hi':=h i hi
   constructor
   ·intro e
    rw[<-hi'] at e
    simpa only[HPerm.inv_apply_self] using congrArg (λ x=>r⁻¹ x) e
   ·rintro rfl;exact hi'.symm
  exact if_congr this rfl rfl
 ·rw[h j hj]
set_option maxHeartbeats 360000 in
lemma reorder_total:htotal (hmvec (hm (reorder r)) x)=htotal x:=by
 refine (askM (ad (ad (ix31 I) r ⟨_,perm31 here2⟩) x (HMatrix.vecImage ℝ (prev (here2)))) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,r⟩,x⟩;letI:=fi;letI:=de;change Equiv.Perm I at r
 change ∑i,(Matrix.mulVec (Equiv.Perm.permMatrix ℝ _) x) i=_
 rw[permMatrix_mulVec]
 exact r.symm.sum_comp x
set_option maxHeartbeats 360000 in
lemma reorder_dil:
  reorder r*dil x=dil (hmvec (hm (reorder r)) x)*reorder r:=by
 refine (askM (ad (ad (ix31 I) r ⟨_,perm31 here2⟩) x (HMatrix.vecImage ℝ (prev (here2)))) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,r⟩,x⟩;letI:=fi;letI:=de;change Equiv.Perm I at r
 apply Units.ext
 change Equiv.Perm.permMatrix ℝ r.symm*diagonal _=
  diagonal (λ i=>Real.exp (((Equiv.Perm.permMatrix ℝ r.symm)*ᵥ x) i/2))*
   Equiv.Perm.permMatrix ℝ r.symm
 ext i j
 rw[mul_diagonal,diagonal_mul,permMatrix_mulVec]
 by_cases h:i=r j<;>simp[h,r.symm_apply_eq]
end NSA
end
section
namespace Igneous
open EC NSA Growth ScaleSeq
open Matrix
open MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private lemma p31:m31 (expJ 10000) framePrecision⁻¹ 1:=by
 intro h
 apply framePrecision_lower.2
 simpa only[one_mul,inv_mul_cancel₀ framePrecision_lower.1.ne'] using
  Grow.mul h (Grow.refl (g:=expJ 10000) framePrecision)
private lemma bm31:gS.Mod (hcard Bit):=
 Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_bit.1 card_bit.2.le
private lemma mm31:gS.Mod (hcard Marker):=
 by rw[card_marker];exact Bnd.power (Bnd.base (qB (by decide:500≤1000000)) (QS_cmp _).2) 1000
def follow (a:gQ Marker ℝ):Move:=
 move (framePerm a) (frameU a) (iconst Tile 0)
section
variable (a:gQ Marker ℝ)
lemma physical_follow (b:Tile):
  physical (follow a) b=
   wide (frame (framePerm a b)*hzg (frameU a b)*(frame b)⁻¹):=by
 have d:moveDelta (follow a) b=0:=by rw[follow,moveDelta_move,iconst_apply]
 rw[physical_blocks,bent,bleed,d,follow,moveBend_move,moveTile_move,wide]
 congr 1
 rw[show hzm (0:hQ Marker Bit ℤ)=0 by apply HMatrix.ext;simp]
 rw[mz31,zm31]
variable {a}
lemma mostTiles_frameGood (det:|hdet (hm a)|=1):
  MostTiles λ b=>b∈frameGood a:=by
 have h:=badRatio_bound _ (frame_volume det)
 exact⟨frameGood a,Grow.trans_much (bn (badRatio_nonneg _) h) p31,λ_ t=>t⟩
lemma frameU_mild (det:|hdet (hm a)|=1) (mild:Mild gS a) (b:Tile):
  Mild gS (hzg (frameU a b)):=by
 have h:=frameU_bounds det b
 rw[hzg_inv] at h
 have u:gS.Mod (Q 501):=Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2
 have v:gS.Mod frameRadius:=u.smaller24 (zero_le_one.trans frameRadius_bound.1) frameRadius_bound.2
 have w:gS.Mod m:=card_marker ▸ mm31
 exact⟨((mild.1.mul (Bnd.power v 2)).add w).smaller24 (hfrob_nonneg _) h.1,
  ((mild.2.mul (Bnd.power v 2)).add w).smaller24 (hfrob_nonneg _) h.2⟩
lemma realizes_follow (det:|hdet (hm a)|=1) (mild:Mild gS a):
  Realizes (follow a) (wide a) where
 mild:=wide_mild mild
 tiles b:=by
  rw[physical_follow]
  exact wide_mild (((frame_mild _).mul (frameU_mild det mild b)).mul (frame_mild _).inv)
 near:=(mostTiles_frameGood det).mono λ b hb=>by
  rw[physical_follow]
  have c:HardNear gS (a*frame b) (frame (framePerm a b)*hzg (frameU a b)):=by
   have q:gS.Tiny framePrecision⁻¹:=λ b=>p31 (b.change (Bnd.base (QS_cmp _).1 (pu _ _)))
   apply Scale.Tiny.smaller24 _ (hfrob_nonneg _) (frameClose det hb).1.1
   rw[mul_comm]
   exact q.mul_mod mild.1
  have near:=c.symm.mul (HardNear.refl _) (frame_mild b).inv (mild.mul (frame_mild b))
  rw[mul_inv_cancel_right] at near
  exact blockGL_near Realizes.card31 near (by rw[sub_self,hfrob_zero];exact gS.tiny_zero) (HardNear.refl 1)
end
def bitShear (d:hQ Marker Bit ℝ):gQ Col ℝ:=
 blockGL 1 d 1
lemma bitShear_mild {d:hQ Marker Bit ℝ} (h:gS.Mod (hfrob d)):
  Mild gS (bitShear d):=
 blockGL_mild Realizes.card31 (mild_one mm31) h (mild_one bm31)
lemma bitShear_inv (d:hQ Marker Bit ℝ):
  (bitShear d)⁻¹=bitShear (-d):=by
 rw[bitShear,blockGL_inv,bitShear]
 simp only [inv_one,hm_one]
 have x:(1:hQ Marker Marker ℝ)*d*(1:hQ Bit Bit ℝ)=d:=by
  refine (ask31 (ad rk25 d (HMatrix.matImage ℝ mi25 bi25)) _).use ?_
  rintro⟨_,d⟩;simp
 rw[x]
variable (d:hQ Marker Bit ℝ)
def paintWish (b:Tile):hQ Marker Bit ℝ:=
 hm (frame b)⁻¹*d*hm bitPlumb
private lemma fr31:Val rk25 (Arr Tile (gQ Marker ℝ)) (λ t=>t.2.Tile->GL t.2.Marker ℝ):=
 ⟨λ h=>rep_arr (tl31.get h) ((glImage24 ℝ mi25 mf25 md25).val.get h)⟩
private lemma dp31:Val rk25 (Arr Tile (hQ Marker Bit ℤ)) (λ t=>t.2.Tile->Matrix t.2.Marker t.2.Bit ℤ):=
 ⟨λ h=>rep_arr (tl31.get h) ((HMatrix.matImage ℤ mi25 bi25).val.get h)⟩
private abbrev sp31:=ad (ad (ad rk25 frame ⟨_,fr31⟩) (hm bitPlumb)
 (HMatrix.matImage ℝ (prev bi25) (prev bi25))) d (HMatrix.matImage ℝ (prev (prev mi25)) (prev (prev bi25)))
def splash:Move:=
 move 1 (iconst Tile 1)
  (Image.pick (C:=sp31 d) ⟨_,prev (prev (prev dp31))⟩
   (λ u b=>(((u.1.1.2 b)⁻¹).val*u.2*u.1.2).map (λ x=>⌊x⌋)))
set_option maxHeartbeats 350000 in
lemma splash_round (b:Tile):
  gS.Mod (hfrob (hzm (moveDelta (splash d) b)-paintWish d b)):=by
 refine hfrob_mod mm31 bm31 λ i j=>?_
 rw[HMatrix.sub_apply,hzm_apply]
 have e:moveDelta (splash d) b i j=hfloor (paintWish d b i j):=by
  rw[splash,moveDelta_move,paintWish]
  refine (ask31 (ad (ad (ad (sp31 d) b ⟨_,prev (prev (prev tl31))⟩)
   i ⟨_,prev (prev (prev (prev mi25)))⟩) j ⟨_,prev (prev (prev (prev (prev bi25))))⟩) _).use ?_
  rintro⟨⟨⟨⟨⟨⟨⟨_,r⟩,f⟩,g⟩,d⟩,b⟩,i⟩,j⟩;rfl
 rw[e]
 have h:=Cash.NSARules.hyper_floor (paintWish d b i j)
 apply Scale.Mod.entry24 gS.mod_one
 rw[abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.1),sub_le_iff_le_add,add_comm]
 exact h.2.le
private lemma up31 {J K:Type} [Fintype J][DecidableEq J][Fintype K][DecidableEq K]
  (d:Matrix J K ℝ) (f:GL J ℝ) (l:GL K ℝ) (x:Matrix J K ℝ):
  f.val*x*(l⁻¹).val-d=f.val*(x-(f⁻¹).val*d*l.val)*(l⁻¹).val:=by
 rw[Matrix.mul_sub,Matrix.sub_mul,<-Matrix.mul_assoc f.val,
  <-Matrix.mul_assoc f.val,Units.mul_inv,Matrix.one_mul,
  Matrix.mul_assoc d,Units.mul_inv,Matrix.mul_one]
set_option maxHeartbeats 850000 in
private lemma unpaint (f:gQ Marker ℝ) (l:gQ Bit ℝ) (x:hQ Marker Bit ℝ):
  hm f*x*hm l⁻¹-d=hm f*(x-hm f⁻¹*d*hm l)*hm l⁻¹:=by
 refine (ask31 (ad (ad (ad (ad rk25 d (HMatrix.matImage ℝ mi25 bi25)) f (glImage24 ℝ (prev mi25) (prev mf25) (prev md25))) l
  (glImage24 ℝ (prev (prev bi25)) (prev (prev bf25)) (prev (prev bd25)))) x (HMatrix.matImage ℝ (prev (prev (prev mi25))) (prev (prev (prev bi25))))) _).use ?_
 rintro⟨⟨⟨⟨⟨_,r⟩,d⟩,f⟩,l⟩,x⟩
 exact up31 d f l x
lemma splash_bleed (b:Tile):
  gS.Tiny (hfrob (bleed (splash d) b-d)):=by
 have t:moveTile (splash d) b=b:=by simp[splash]
 rw[bleed,t,unpaint,<-paintWish]
 apply Scale.Tiny.smaller24 _ (hfrob_nonneg _) (hfrob_mul ..)
 rw[mul_comm]
 exact bitPlumb_inv_tiny.mul_mod ((frame_mild b).1.prod24 (splash_round d b))
lemma physical_splash (b:Tile):
  physical (splash d) b=bitShear (bleed (splash d) b):=by
 have bend:moveBend (splash d) b=1:=by rw[splash,moveBend_move,iconst_apply]
 have cast:hzg (1:gQ Marker ℤ)=1:=by
  have e:=hzg_mul (1:gQ Marker ℤ) 1
  rw[one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)
 have tile:moveTile (splash d) b=b:=by simp[splash]
 rw[physical_blocks,bent,bend,cast,tile,mul_one,mul_inv_cancel,bitShear]
lemma realizes_splash (h:gS.Mod (hfrob d)):
  Realizes (splash d) (bitShear d) where
 mild:=bitShear_mild h
 tiles b:=by
  rw[physical_splash]
  apply bitShear_mild
  rw[<-sub_add_cancel (bleed _ _) d]
  exact ((splash_bleed d b).mod.add h).smaller24 (hfrob_nonneg _) (hfrob_add ..)
 near:=MostTiles.all λ b=>by
  rw[physical_splash]
  exact blockGL_near Realizes.card31 (HardNear.refl _) (splash_bleed d b) (HardNear.refl _)
end Igneous
end
end
end OAI.NumberTheory.RankCircuits
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth HX
open NSA.ShelfModel
open Igneous (pencilWidth pencilWidthN shearBase)
variable (d:Recipe) (q:Strip) (j:ℕ) {G:Scale} {κC:HX.Sig G} {C:HX G κC}
def halfWidth:=δ d q*(2*q.C)
lemma half_pos:0<halfWidth d q:=
 mul_pos (δ_pos d q) (by nlinarith [q.clip])
def ask (ε:(fixed ℝ)):Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun i=>(ρ.2/(↑(Assembly.Recipe.N d):ℝ))*((-2)*((fun i₀=>Prism.eSig d q i₀.2) i))) (Prog.push _ (fun ρ=>ℝ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) ε) (Pas.Paint Prism.lane) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y4 h5=>dischargeFixed _ _ _ ε _ (rep_std _ ℝ) (fun y6 h7=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5))) (rep_std _ Bool)))) (rep_std _ ℝ)))))))))
def murmur (ε:(fixed ℝ)):Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.1.2)×Bool)→ℝ) (fun ρ=>fun i=>(ρ.1.2/(↑(Assembly.Recipe.N d):ℝ))*(((-2)*(Assembly.Recipe.η d))*((fun i₀=>Prism.jitter ρ.2 i₀.1) i))) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℝ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) ε) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j2=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y3 h4=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y5 h6=>dischargeFixed _ _ _ ε _ (rep_std _ ℝ) (fun y7 h8=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) h8) h6) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4))) (rep_std _ Bool)))) (rep_std _ ℝ))))))))))
def lip:Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun i=>(Prism.halfWidth d q)*(abs ((fun i₀=>Prism.jitter ρ.2 i₀.1) i))) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j2=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y3 h4=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y5 h6=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) h6) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4))) (rep_std _ Bool)))) (rep_std _ ℝ)))))))))
section
variable {j:Stage} {n r:Sample→ℕ} (h:Rep j pencilWidthN n) (k:Rep j comb r)
private lemma rows51 (h:Rep j pencilWidthN n):Rep j lane (fun i=>Fin (n i)×Bool):=
 rep_prod (rep_hfin h) (rep_std _ _)
private lemma jit51 (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j jitterU (fun i (x:Fin (n i)×Bool)=>jitter (r i) x.1):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma col51 (h:Rep j pencilWidthN n):
  Rep j (color d q) (fun i (x:Fin (n i)×Bool)=>eSig d q x.2):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private lemma ask51 (h:Rep j pencilWidthN n) {e:Sample→ℝ} {ε:Hy ℝ} (y:Rep j ε e):
  Rep j (ask d q ε) (fun i (x:Fin (n i)×Bool)=>e i/d.N*(-2*eSig d q x.2)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) y)
private lemma mur51 (h:Rep j pencilWidthN n) (k:Rep j comb r) {e:Sample→ℝ} {ε:Hy ℝ} (y:Rep j ε e):
  Rep j (murmur d ε) (fun i (x:Fin (n i)×Bool)=>e i/d.N*(-2*d.η*jitter (r i) x.1)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) y) k)
private lemma lip51 (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j (lip d q) (fun i (x:Fin (n i)×Bool)=>halfWidth d q* |jitter (r i) x.1|):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
end
lemma ask_eq (ε) (i):ask d q ε i= ε/std (d.N:ℝ)*(-2*color d q i):=by
 obtain ⟨j,n,h⟩:=exists_rep_hy pencilWidthN
 obtain ⟨a,e,y⟩:=(rep_std j ℝ).exists_rep ε
 have N:=h.reidx a
 obtain ⟨b,x,w⟩:=(rows51 N).exists_rep i
 have E:=rep_ieval ((rows51 N).reidx b) (rep_std _ ℝ) ((col51 d q N).reidx b) w
 exact (rep_ieval ((rows51 N).reidx b) (rep_std _ ℝ) ((ask51 d q N y).reidx b) w).unique
  (pm (pd (y.reidx b) (rep_std _ (d.N:ℝ))) (pm (pn (rep_std _ (2:ℝ))) E))
lemma murmur_eq (ε) (i):murmur d ε i= ε/std (d.N:ℝ)*(-2*std d.η*jitterU i):=by
 obtain ⟨j,n,r,h,k⟩:=pair_rep_hy pencilWidthN comb
 obtain ⟨a,e,y⟩:=(rep_std j ℝ).exists_rep ε
 have N:=h.reidx a
 have R:=k.reidx a
 obtain ⟨b,x,w⟩:=(rows51 N).exists_rep i
 have E:=rep_ieval ((rows51 N).reidx b) (rep_std _ ℝ) ((jit51 N R).reidx b) w
 exact (rep_ieval ((rows51 N).reidx b) (rep_std _ ℝ) ((mur51 d N R y).reidx b) w).unique
  (pm (pd (y.reidx b) (rep_std _ (d.N:ℝ))) (pm (pm (pn (rep_std _ (2:ℝ))) (rep_std _ d.η)) E))
lemma lip_eq (i):lip d q i= std (halfWidth d q)* |jitterU i| :=by
 obtain ⟨j,n,r,h,k⟩:=pair_rep_hy pencilWidthN comb
 obtain ⟨b,x,w⟩:=(rows51 h).exists_rep i
 have E:=rep_ieval ((rows51 h).reidx b) (rep_std _ ℝ) ((jit51 h k).reidx b) w
 exact (rep_ieval ((rows51 h).reidx b) (rep_std _ ℝ) ((lip51 d q h k).reidx b) w).unique
  (pm (rep_std _ (halfWidth d q)) (pmax E (pn E)))
variable (ε:(fixed ℝ)) {S:Obj.{0}} [HIdx S] [Nonempty S] {X:C.Obj}
variable (b:Board S X) (f:(Arr S lane)) (Y:X.Flag) (Z:Paint S→X.Flag) (P:X.Flag)
def spinVote:X.Flag:=
 let U:=icomp (lip d q) f
 let V:=Z (icomp (ask d q ε) f)
 let W:=Z (icomp (murmur d ε) f)
 let A:=(V⊔Y.shift (-std (halfWidth d q)) (G.mod_std _).neg)⊓Y.shift (std (halfWidth d q)) (G.mod_std _)
 let B:=(W⊔(Y+b.stripe (-U)))⊓(Y+b.stripe U)
 A.seg B (1/2)
def vote:X.Flag:=
 spinVote d q ε b f Y Z+P.scale (std (rampAmt d q j)) (G.mod_std _)
private theorem lcomp51:Legal (fun (S:Obj.{0}) (g:Paint lane) (f:Arr S lane)=>icomp g f):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun I v _ z=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty I) ((x.reindex r).reindex v)) (legal_auto lane I))
  (legal_auto (fixed ℝ) I)) (y.reindex v)) z)
private theorem lask51:Legal (ask d q):=by
 refine legal_fun fun I _ e=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) (legal_auto pencilWidthN I)) e)
private theorem lmur51:Legal (murmur d):=by
 refine legal_fun fun I _ e=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I)
  (legal_auto pencilWidthN I)) e) (legal_auto comb I))
private lemma negcomp51 {T:Obj.{0}} (g:Paint lane) (f:Arr T lane): -icomp g f=icomp (-g) f:=by
 apply arr_ext
 intro i
 rw [Arr.neg_apply,icomp_apply,icomp_apply,Arr.neg_apply]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem legal_spinVote:Legal (@spinVote d q G _ C):=by
 unfold spinVote
 simp only [negcomp51]
 refine legal_fun fun _ _ e=>plot_fun fun _ r _ s=>plot_fun fun _ u _ t=>plot_fun fun _ v _ n=>
  plot_fun fun _ w _ x=>plot_fun fun _ k _ b=>plot_fun fun _ l _ f=>plot_fun fun _ m _ y=>
   plot_fun fun I a _ z=>?_
 have E:=(((((((e.reindex r).reindex u).reindex v).reindex w).reindex k).reindex l).reindex m).reindex a
 have S:=((((((s.reindex u).reindex v).reindex w).reindex k).reindex l).reindex m).reindex a
 have D:=(((((t.reindex v).reindex w).reindex k).reindex l).reindex m).reindex a
 have N:=((((n.reindex w).reindex k).reindex l).reindex m).reindex a
 have X:=(((x.reindex k).reindex l).reindex m).reindex a
 have B:=((b.reindex l).reindex m).reindex a
 have F:=(f.reindex m).reindex a
 have Y:=y.reindex a
 have V:=z.app (((lcomp51.map S).app ((lask51 d q).map E)).app F)
 have W:=z.app (((lcomp51.map S).app ((lmur51 d).map E)).app F)
 have L:=(((Obj.Flag.legal_shift.map X).app Y).app (legal_auto (-std (halfWidth d q)) I)).app
  (plot_proof (fun _=>(G.mod_std (halfWidth d q)).neg))
 have H:=(((Obj.Flag.legal_shift.map X).app Y).app (legal_auto (std (halfWidth d q)) I)).app
  (plot_proof (fun _=>G.mod_std (halfWidth d q)))
 have T:=((((Board.legal_stripe.map S).app D).app N).app X).app B
 have R:=((Obj.Flag.legal_add.map X).app Y).app (T.app (((lcomp51.map S).app (legal_auto (lip d q) I)).app F))
 have Q:=((Obj.Flag.legal_add.map X).app Y).app (T.app (((lcomp51.map S).app (legal_auto (-lip d q) I)).app F))
 have A:=((Obj.Flag.legal_inf.map X).app (((Obj.Flag.legal_sup.map X).app V).app L)).app H
 have U:=((Obj.Flag.legal_inf.map X).app (((Obj.Flag.legal_sup.map X).app W).app Q)).app R
 exact (((Obj.Flag.legal_seg.map X).app A).app U).app (legal_auto (1/2:Hy ℝ) I)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem legal_vote:Legal (@vote d q j G _ C):=by
 refine legal_fun fun _ _ e=>plot_fun fun _ r _ s=>plot_fun fun _ u _ t=>plot_fun fun _ v _ n=>
  plot_fun fun _ w _ x=>plot_fun fun _ k _ b=>plot_fun fun _ l _ f=>plot_fun fun _ m _ y=>
   plot_fun fun _ a _ z=>plot_fun fun I h _ p=>?_
 have E:=((((((((e.reindex r).reindex u).reindex v).reindex w).reindex k).reindex l).reindex m).reindex a).reindex h
 have S:=(((((((s.reindex u).reindex v).reindex w).reindex k).reindex l).reindex m).reindex a).reindex h
 have D:=((((((t.reindex v).reindex w).reindex k).reindex l).reindex m).reindex a).reindex h
 have N:=(((((n.reindex w).reindex k).reindex l).reindex m).reindex a).reindex h
 have X:=((((x.reindex k).reindex l).reindex m).reindex a).reindex h
 have B:=(((b.reindex l).reindex m).reindex a).reindex h
 have F:=((f.reindex m).reindex a).reindex h
 have Y:=(y.reindex a).reindex h
 have V:=(((((((((legal_spinVote d q (C:=C)).map E).app S).app D).app N).app X).app B).app F).app Y).app (z.reindex h)
 have P:=(((Obj.Flag.legal_scale.map X).app p).app (legal_auto (std (rampAmt d q j)) I)).app
  (plot_proof (fun _=>G.mod_std (rampAmt d q j)))
 exact ((Obj.Flag.legal_add.map X).app V).app P
lemma lip_bounds (i):0≤lip d q i∧lip d q i≤ std (halfWidth d q):=by
 rw [lip_eq]
 have h:0≤ std (halfWidth d q):=std_le.mpr (half_pos ..).le
 exact ⟨mul_nonneg h (abs_nonneg _),mul_le_of_le_one_right h (u_abs _)⟩
lemma lip_finite (i):(Grow 2 (lip d q i) 1):=by
 have h:=lip_bounds d q i
 exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg h.1).le.trans (h.2.trans (le_abs_self _)))) (grow_std _)
omit [Nonempty S] in
lemma lip_printable (large:QS 400000< G):
   Printable G (icomp (lip d q) f)∧Printable G (-(icomp (lip d q) f)):=by
 have cap:(comb:(fixed ℝ))*2≤ G.v:=by
   have u:(QS 400000).Mod (comb:Hy ℝ):=(QS_cmp 400000).2
   exact (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much (u.mul (B35.twoMod _))
     (Scale.lt_def.mp large))).le.trans (abs_of_pos G.v_pos).le)
 have small (i:lane): |lip d q i| ≤ G.v:=
   (Much.abs_lt (Grow.trans_much (Grow.weaken (lip_finite d q i)) (Scale.lt_def.mp large))).le.trans
     (abs_of_pos G.v_pos).le
 constructor
 · constructor
   · refine (tones_le _ f ?_).trans cap
     intro i j hu _
     rw [icomp_apply,icomp_apply,lip_eq,lip_eq,hu]
   · intro i
     rw [icomp_apply]
     exact small _
 · have eq (i):(-icomp (lip d q) f) i= -lip d q (f i):=by rw [Arr.neg_apply,icomp_apply]
   constructor
   · refine (tones_le _ f ?_).trans cap
     intro i j hu _
     rw [eq,eq,lip_eq,lip_eq,hu]
   · intro i
     rw [eq]
     rw [abs_neg];exact small _
lemma ask_le (i): |ask d q ε i| ≤2*|ε| :=by
 have h:(1:(fixed ℝ))≤ std (d.N:ℝ):=std_le.mpr d.casts
 have k:|color d q i|=1:=by rcases color_sign d q i with a|a<;> simp [a]
 rw [ask_eq,abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos (zero_lt_two:(0:Hy ℝ)<2),k,mul_one,mul_comm]
 exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (h.trans (le_abs_self _))) zero_le_two
lemma murmur_le (i): |murmur d ε i| ≤2*|ε| :=by
 have h:(1:(fixed ℝ))≤ std (d.N:ℝ):=std_le.mpr d.casts
 have h' : |std d.η| ≤1:=by rw [←std_abs];exact std_le.mpr ((abs_of_pos d.jitter).le.trans (d.small.trans (by norm_num)))
 rw [murmur_eq]
 rw [abs_mul,abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos (zero_lt_two:(0:Hy ℝ)<2)]
 calc
  _≤ |ε| *(2*1*1):=mul_le_mul (div_le_self (abs_nonneg _) (h.trans (le_abs_self _))) (by gcongr;exact u_abs i)
   (by positivity) (abs_nonneg _)
  _=_:=by ring
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE, Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
namespace Book
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj} {T:C.Obj}
namespace Label
open Ticket
set_option synthInstance.maxSize 2048 in
def CRT (a b c:B.Label X):Prop:=
 a.cut ⊤ ≤b.cut ⊤ ⊔c.cut ⊤
set_option synthInstance.maxSize 2048 in
structure Diamond (a b c e:B.Label X) (p:G.R):Prop where
 top:a.Drop b p
 bot:c.Drop e p
 left:c.Arrow a (Hom.id X)
 cheap {U}:a.Cheap U↔c.Cheap U
 right:e.Arrow b (Hom.id X)
 crt:a.CRT b c
private theorem move39 {g a b x y:G.R} (h:pinLE g a b) (e:x-y=a-b):pinLE g x y:=by
 unfold pinLE;rw [e];exact h
namespace Diamond
variable {a b c e:B.Label X} {p:G.R}
set_option synthInstance.maxSize 2048 in
theorem marginal (h:a.Diamond b c e p)
  {P:B.Ticket X} (i:P≤c.cut ⊤):
  (pinEq B.r (P.m (b.cut ⊤)) (P.m (e.cut ⊤))):=by
 have rt:=h.right.cutLE (le_refl ⊤)
 have rb:a.cut ⊤ ≤c.cut ⊤ ⊔b.cut ⊤ :=LE.le.trans h.crt (supLE sub₂ sub₁)
 apply AlmostLE.antisymm (diminish P rt)
 have a₁:=AlmostLE.trans (AlmostEq.le (AlmostEq.symm (split i (b.cut ⊤))))
  (AlmostLE.trans (diminish (c.cut ⊤) (lub (le_refl P) rt)) (AlmostEq.le (split i (e.cut ⊤))))
 have a₂:=AlmostLE.trans (AlmostEq.le (h.bot.price h.bot.solid.top))
  (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (h.top.price h.top.solid.top))) (charge rb le_rfl))
 exact move39 (AlmostLE.add a₁ a₂) (by abel)
set_option synthInstance.maxSize 2048 in
theorem descend (h:a.Diamond b c e p)
  {P:B.Ticket X} (i:P≤c.cut ⊤)
  {U} (u:a.Cheap U) (test:P≤a.cut U⊔b.cut ⊤):
  P≤c.cut U⊔e.cut ⊤ :=by
 have j:P⊔c.cut U≤a.cut U⊔b.cut ⊤ :=
  supLE test ((h.left.cutLE le_rfl).trans sub₁)
 rw [le_iff]
 have t:=AlmostLE.trans (AlmostEq.le (AlmostEq.symm (chain P (c.cut U) (e.cut ⊤))))
  (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (h.marginal (supLE i (c.cut_mono (le_top (a:=U)))))))
  (AlmostLE.trans (charge j le_rfl) (AlmostEq.le (h.top.price u))))
 exact move39 (AlmostLE.trans t (AlmostEq.le (AlmostEq.symm (h.bot.price (h.cheap.mp u))))) (by abel)
set_option synthInstance.maxSize 2048 in
theorem span (h:a.Diamond b c e p) {U} (u:a.Cheap U):
  a.cut U≤c.cut U⊔b.cut ⊤ :=by
 rw [le_iff]
 have t:=AlmostEq.trans (h.top.price u)
  (AlmostEq.trans (AlmostEq.symm (h.bot.price (h.cheap.mp u))) (AlmostEq.symm (h.marginal (c.cut_mono (le_top (a:=U))))))
 exact AlmostLE.trans (AlmostEq.le (split (h.left.cutLE (le_refl U)) (b.cut ⊤)))
  (move39 (AlmostEq.le t) (by abel))
set_option synthInstance.maxSize 2048 in
theorem two (h:a.Diamond b c e p) {U} (u:a.Cheap U) (P:B.Ticket X):
  (pinLE B.r ((a.cut U).m (P⊔b.cut ⊤)+(a.cut U).m (P⊔c.cut ⊤)) ((a.cut U).m (P⊔e.cut ⊤))):=by
 have i:a.cut U≤c.cut U⊔(P⊔b.cut ⊤):=(h.span u).trans (lub le_rfl sub₂)
 have j:c.cut U⊔(P⊔e.cut ⊤)≤P⊔c.cut ⊤ :=
  supLE ((c.cut_mono le_top).trans sub₂) (lub le_rfl (h.bot.arrow.cutLE le_rfl))
 have t:=AlmostLE.trans (diminish (a.cut U) j)
  (AlmostEq.le (split (h.left.cutLE (le_refl U)) (P⊔e.cut ⊤)))
 exact move39 (AlmostLE.add (charge i (lub le_rfl (h.right.cutLE (le_refl ⊤)))) t) (by abel)
end Diamond
set_option synthInstance.maxSize 2048 in
theorem send_add
  {s:B.Label Y} {a b:B.Label X} {g f:(OAI.NumberTheory.RankCircuits.HX.Hom Y X)} {D:Y.Sub} {U:X.Sub}
  (g₀:s.Arrow a g) (diff:s.Arrow b (f-g))
  (bound:g.image D≤U):
  s.send D f≤a.cut U⊔b.cut ⊤ :=by
 refine Factor.le ⟨_,g₀.pair diff, ?_⟩
 change ∀{o} {y:Y.El o},((D).contains y)→
  ((U.prod ⊤).contains (g.pair (f-g) y))∧(Hom.id X).copair (Hom.id X) (g.pair (f-g) y)= f y
 intro o y hy
 simpa using bound (g.mem_image_of_mem hy)
set_option synthInstance.maxSize 2048 in
theorem Diamond.test
  {a b c e:B.Label X} {p} (h:a.Diamond b c e p)
  {s:B.Label Y} {g f} {D:Y.Sub} {U V:X.Sub}
  (eval:s.Arrow c f)
  (g₀:s.Arrow a g) (diff:s.Arrow b (f-g))
  (bound:g.image D≤U)
  (u:a.Cheap U) (v:c.Cheap V)
  (tiny:(pinMuch B.r (B.leak U V) 1)):
  s.send D f≤c.cut V⊔e.cut ⊤ :=
 (h.descend (eval.sendLE le_top) u (send_add g₀ diff bound)).trans
  (supLE (h.bot.close v (h.cheap.mp u) tiny) sub₂)
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
namespace Book
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj} {T:C.Obj}
namespace Label
open Ticket
set_option synthInstance.maxSize 2048 in
theorem sectionLE {a:B.Label X} {b:B.Label Y}
   {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {g} (h:b.Arrow a g) (e:f.comp g=Hom.id _):
   b.cut ⊤ ≤a.send ⊤ f:=by
 refine Factor.le ⟨_,h,?_⟩
 simp only [cut,send]
 intro o x _
 constructor
 · simp
 · rw [←e];simp
set_option synthInstance.maxSize 2048 in
theorem CRT.span {b c d:B.Label X} (t:b.CRT c d)
  {a:B.Label Y} {f:(OAI.NumberTheory.RankCircuits.HX.Hom Y X)}
  (l: ∃g,c.Arrow a g∧f.comp g=Hom.id _)
  (r: ∃g,d.Arrow a g∧f.comp g=Hom.id _):
  b.cut ⊤ ≤a.send ⊤ f:=by
 obtain ⟨_,i,j⟩:=l
 obtain ⟨_,k,s⟩:=r
 exact LE.le.trans t (supLE (sectionLE i j) (sectionLE k s))
set_option synthInstance.maxSize 2048 in
theorem max_prod:(⊤ :X.Sub).prod (⊤ :Y.Sub)= ⊤ :=by apply Sub.ext;intro x;simp
set_option synthInstance.maxSize 2048 in
theorem send_sup {a:B.Label X} {b:B.Label Y} {f:(OAI.NumberTheory.RankCircuits.HX.Hom X T)} {g:(OAI.NumberTheory.RankCircuits.HX.Hom Y T)}:
  (a.prod b).send ⊤ (f.copair g)=a.send ⊤ f⊔b.send ⊤ g:=by
 rw [←max_prod]
 rfl
set_option synthInstance.maxSize 2048 in
theorem Arrow.span_iff {a:B.Label X} {b:B.Label Y} {f} (h:a.Arrow b f)
   (surj:f.Surjective):
   b.cut ⊤ ≤a.send ⊤ f↔(pinLE B.r (a.d f.ker+b.d ⊤) (a.d ⊤)):=by
 have e:B.len f.ker+B.len (⊤ :Y.Sub)=B.len (⊤ :X.Sub):=by
   simpa [surj.range] using B.len_stop_pass f ⊤ ⊥
 have k:(pinEq B.r ((b.cut ⊤).m (a.send ⊤ f)) (b.g ⊤ -(a.g ⊤ -a.g f.ker))):=by
   simpa [entropy_cut,entropy_send] using diff
    (show a.send ⊤ f≤b.cut ⊤ from h.sendLE le_top)
 have z:b.g ⊤ -(a.g ⊤ -a.g f.ker)=a.d f.ker+b.d ⊤ -a.d ⊤ :=by
   unfold g
   rw [←e]
   ring
 rw [z] at k
 rw [le_iff]
 constructor
 · intro j
   exact move39 (AlmostLE.trans (AlmostEq.le (AlmostEq.symm k)) j) (by abel)
 · intro j
   exact AlmostLE.trans (AlmostEq.le k) (move39 j (by abel))
set_option synthInstance.maxSize 2048 in
theorem crt_from_diag {a b c:B.Label X}
  (l:b.Arrow a (Hom.id _)) (r:c.Arrow a (Hom.id _))
  (diag:(pinLE B.r ((b.prod c).d ((Hom.id X).copair (Hom.id X)).ker) (b.d ⊤ +c.d ⊤ -a.d ⊤))):
  a.CRT b c:=by
 unfold CRT
 change a.cut ⊤ ≤b.send ⊤ (Hom.id X)⊔c.send ⊤ (Hom.id X)
 have surj:((Hom.id X).copair (Hom.id X)).Surjective:=by
  intro _ x;exact ⟨x.pair 0,by simp⟩
 rw [←send_sup,(l.copair r).span_iff surj]
 have e:=b.d_prod c ⊤ ⊤
 rw [max_prod] at e
 exact move39 (AlmostLE.add diag (AlmostEq.le (AlmostEq.symm e))) (by abel)
set_option synthInstance.maxSize 2048 in
theorem complex {a:B.Label X} {b:B.Label Y} {c:B.Label Z}
  {f g} (hf:a.Arrow b f) (hg:b.Arrow c g)
  (exactness:f.range= g.ker) (surj:g.Surjective)
  (span:c.cut ⊤ ≤b.send ⊤ g)
  (budget:(pinLE B.r (b.d ⊤) (a.d ⊤ +c.d ⊤)))
  (U:Y.Sub):
  (pinLE B.r (b.d U) (a.d (f.preimage U)+c.d (g.image U))):=by
 have k:=hf.grade ⊤ (U⊓g.ker)
 have p:f.stop ⊤ (U⊓g.ker)= f.preimage U:=by apply Sub.ext;intro x;simp [←exactness]
 have q:f.pass ⊤ (U⊓g.ker)= g.ker:=by
  rw [Hom.pass,Hom.image_top,exactness,sup_eq_left.mpr inf_le_right]
 rw [p,q] at k
 exact move39 (AlmostLE.add (AlmostLE.add k (hg.image U))
  (AlmostLE.trans ((hg.span_iff surj).mp span) budget)) (by abel)
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Dial
variable (d:Dial)
theorem u67H1:1≤d.I.H:=le_trans (by norm_num) d.H_large
theorem u67s1:d.s≤1:=d.s_small.trans (by norm_num)
theorem u67spow {j k:ℕ} (h:j≤k):d.s^k≤d.s^j:=
 pow_le_pow_of_le_one d.s_pos.le d.u67s1 h
theorem u67spow1 {k:ℕ} (h:1≤k):d.s^k≤d.s:=by
 simpa only [pow_one] using d.u67spow h
theorem u67eps_le_s:d.eps≤d.s:=d.eps_s.trans (d.u67spow1 (by decide))
theorem u67eps1:d.eps≤1:=d.u67eps_le_s.trans d.u67s1
theorem u67epspow {j k:ℕ} (h:j≤k):d.eps^k≤d.eps^j:=
 pow_le_pow_of_le_one d.eps_pos.le d.u67eps1 h
theorem u67reduce_power {x:ℝ} (hx:0<x) (hx':x≤1/1000000)
  {j k:ℕ} (h:j<k) {c:ℝ} (hc:c≤1000000):
  c*x^k≤x^j:=by
 have h1:=hx'.trans (by norm_num:(1:ℝ)/1000000≤1)
 have c1:1000000*x≤1:=by linarith only [hx']
 have v:=pow_le_pow_of_le_one hx.le h1 h
 rw [pow_succ] at v
 exact (mul_le_mul hc v (pow_nonneg hx.le _) (by norm_num)).trans
  (by linarith only [mul_le_mul_of_nonneg_right c1 (pow_nonneg hx.le j)])
theorem u67scut {i j:ℕ} (h:i<j) {c:ℝ} (hc:c≤1000000):c*d.s^j≤d.s^i:=
 u67reduce_power d.s_pos d.s_small h hc
theorem u67ecut {i j:ℕ} (h:i<j) {c:ℝ} (hc:c≤1000000):c*d.eps^j≤d.eps^i:=
 u67reduce_power d.eps_pos (d.u67eps_le_s.trans d.s_small) h hc
theorem u67eps_hi {i:ℕ} (h:i≤1000000):d.eps≤d.s^i:=d.eps_s.trans (d.u67spow h)
theorem u67invs:1000000≤d.s⁻¹:=
 d.H_large.trans ((le_self_pow₀ d.u67H1 (by decide:(10000:ℕ)≠0)).trans d.H_s)
theorem u67invs1:1≤d.s⁻¹:=le_trans (by norm_num) d.u67invs
variable (e:Dial)
theorem u67s_shift {i j k:ℕ} (h:i+j≤k):e.s^k*e.s⁻¹^i≤e.s^j:=by
 rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos e.s_pos _),mul_comm,←pow_add]
 exact e.u67spow h
theorem u67up_s {i j:ℕ} (h:i<j) {c:ℝ} (hc:c≤1000000):
  c*e.s⁻¹^i≤e.s⁻¹^j:=by
 apply (mul_le_mul_of_nonneg_right (hc.trans e.u67invs) (pow_nonneg (inv_nonneg.mpr e.s_pos.le) i)).trans
 rw [←pow_succ']
 exact pow_le_pow_right₀ e.u67invs1 h
theorem u67loweps:1000000≤e.eps⁻¹:=e.u67invs.trans (inv_anti₀ e.eps_pos e.u67eps_le_s)
theorem u67loweps1:1≤e.eps⁻¹:=le_trans (by norm_num) e.u67loweps
theorem u67s_lt {k:ℕ} (h:1≤k):e.s^k<1:=
 (e.u67spow1 h).trans_lt (e.s_small.trans_lt (by norm_num))
theorem u67s_half {k:ℕ} (h:1≤k):e.s^k≤1/2:=
 (e.u67spow1 h).trans (e.s_small.trans (by norm_num))
theorem u67eps_half {k:ℕ} (h:1≤k):e.eps^k≤1/2:=
 (pow_le_pow_left₀ e.eps_pos.le e.u67eps_le_s k).trans (e.u67s_half h)
theorem u67s_gap {i j:ℕ} (h:i<j) {c:ℝ} (hc:c≤1000000):
  c≤e.s^i*e.s⁻¹^j:=by
 rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (pow_pos e.s_pos _)]
 exact e.u67scut h hc
theorem u67ssmall_mul {i:ℕ} (h:i<1000000) {c:ℝ} (hc:c≤1000000):
  c*e.eps≤e.s^i:=
 (mul_le_mul_of_nonneg_right hc e.eps_pos.le).trans
  ((mul_le_mul_of_nonneg_left (e.u67eps_hi (i:=i+1) (by omega)) (by norm_num:(0:ℝ)≤1000000)).trans
   (e.u67scut (by omega) le_rfl))
end OAI.NumberTheory.EllipticRank.Gate.Dial
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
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
section
namespace OAI.NumberTheory.RankCircuits.NSA
theorem brief_truthData (b:Budget) (p:Prop):Brief b (truthData p):=
 Brief.standard b _
end OAI.NumberTheory.RankCircuits.NSA
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
variable {b:Budget} {X:Obj.{u}} {Y:Obj.{v}}
namespace Brief
open ShelfModel Filter
set_option maxHeartbeats 1600000 in
theorem pullback (hX:Brief b X) {f:(Arr X Y)} (hf:Brief b f)
    {y:Y} (hy:Brief b y) (h:∃ x,f x=y):
    ∃x,Brief b x∧f x=y:=by
 obtain ⟨w,rfl⟩:=h
 obtain ⟨j,A,B,a,c⟩:=pair_rep_hy X Y
 obtain ⟨r,F,l⟩:=(rep_arr a c).exists_rep f
 obtain ⟨s,W,g⟩:=(a.reidx r).exists_rep w
 have ax:=(a.reidx r).reidx s
 have ay:=(c.reidx r).reidx s
 have af:=l.reidx s
 have ev:=rep_ieval ax ay af g
 have k (i:Sample):∃ x,F (s i) x=F (s i) (W i):=⟨_,rfl⟩
 obtain ⟨x,t⟩:=ax.exists_represented (fun i=>Classical.choose (k i))
 refine ⟨x,?_,((rep_ieval ax ay af t).eq_iff ev).mpr
  (Eventually.of_forall fun i=>Classical.choose_spec (k i))⟩
 let T:=Σ _:Unit,Type u
 let U:=Σ _:T,Type v
 let V:=Σ q:U,q.1.2→q.2
 let Z:=Σ q:V,q.1.2
 have m:=models_push Unit (fun _=>Type u) (fixed (Type u)) Prog.empty X (fun _=>()) _ zm ax
 have n:=models_push T (fun _=>Type v) (fixed (Type v)) _ Y _ _ m ay
 have d:=models_push U (fun q=>q.1.2→q.2) (Arr X Y) _ f _ _ n af
 have e:=models_push V (fun q=>q.1.2) Y _ (f w) _ _ d ev
 have p:=models_assumeProof Z (fun q=>∃ x,q.1.2 x=q.2) (∃x,f x=f w) _ ⟨w,rfl⟩ _ k e
 refine Brief.rebuild _ b X x _ _ ?_ (fun q=>q.1.1.1.1.2) (fun q=>Classical.choose q.2) _ p t
 exact brief_assumeProof _ _ _ _ _ (brief_push _ _ _ _ _
   (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
     (brief_push _ _ _ _ _ brief_empty hX) hy.type) hf) hy)
theorem pick (hX:Brief b X) {p:IPred X} (hp:Brief b p) (h:∃ x,x∈p):
    ∃x,Brief b x∧x∈p:=by
 obtain ⟨w,hw⟩:=h
 obtain ⟨x,hx,e⟩:=hX.pullback hp (standard b True)
  ⟨w,truth_ext (iff_of_true hw ((truth_std True).mpr trivial))⟩
 exact ⟨x,hx,show Truth (p x) by rw [e,truth_std];trivial⟩
theorem of_injective (hX:Brief b X) {f:(Arr X Y)} (hf:Brief b f)
  (hi:Function.Injective f)
  {x:X} (h:Brief b (f x)):Brief b x:=by
 obtain ⟨z,hz,e⟩:=hX.pullback hf h ⟨_,rfl⟩
 rwa [←hi e]
def address' (α:Type u) [Finite α] (x:α):ℕ:=
 (Finite.equivFin α x).val
def address (X:Obj.{u}) [f:HFinite X]:Arr X (fixed ℕ):=
 Prog.read {q:Σ _:Unit,Type u // Finite q.2} (fun q=>q.1.2→ℕ)
 (fun q=>@address' q.1.2 q.2)
 (assumeProof _ (fun q=>Finite q.2) _ (push Unit (fun _=>Type u) (fixed (Type u)) Prog.empty X) f.out)
 (Arr X (fixed ℕ)) (by
  obtain ⟨j,A,a⟩:=exists_rep_hy X
  obtain ⟨r,_,k⟩:=reindex_of_eventually ((rep_finite a).mp f.out)
  have v:=a.reidx r
  exact Prog.fits _ _ _ _ _ _
   (models_assumeProof (Σ _:Unit,Type u) (fun q=>Finite q.2) _ _ f.out (fun i=>⟨(),A (r i)⟩) k (models_push _ _ _ _ _ (fun _=>()) _ zm v))
   (rep_arr v (rep_std _ ℕ)))
theorem baddr (hX:Brief b X) [HFinite X]:Brief b (address X):=
 brief_read _ _ _ _ _ _ (brief_assumeProof _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty hX))
private lemma prep49 {j:Stage} {A:Sample→Type u} [f:HFinite X] (a:Rep j X A)
 (k:∀ i,Finite (A i)):Rep j (address X) (fun i=>@address' (A i) (k i)):=
 zr (models_assumeProof (Σ _:Unit,Type u) (fun q=>Finite q.2) _ _ f.out (fun i=>⟨(),A i⟩) k
  (models_push _ _ _ _ _ (fun _=>()) _ zm a))
theorem address_injective (X:Obj.{u}) [HFinite X]:Function.Injective (address X):=by
 intro x y h
 obtain ⟨j,A,a⟩:=exists_rep_hy X
 obtain ⟨r,F,e⟩:=a.exists_rep x
 obtain ⟨s,G,d⟩:=(a.reidx r).exists_rep y
 have v:=(a.reidx r).reidx s
 obtain ⟨q,_,k⟩:=reindex_of_eventually ((rep_finite v).mp (inferInstance:HFinite X).out)
 have t:=v.reidx q
 have m:=prep49 t k
 have l:=(e.reidx s).reidx q
 have u:=d.reidx q
 have p:=((rep_ieval t (rep_std _ ℕ) m l).eq_iff (rep_ieval t (rep_std _ ℕ) m u)).mp h
 exact (l.eq_iff u).mpr (p.mono fun i eq=>by
  letI:=k i
  exact (Finite.equivFin _).injective (Fin.ext eq))
theorem small (hX:Brief b X) [HFinite X] (h:b.q.Mod (hlog (hcard X))) (x:X):
   Brief b x:=by
 apply hX.of_injective hX.baddr (address_injective X)
 apply of_small
 apply Budget.small_lt h
 obtain ⟨j,A,a⟩:=exists_rep_hy X
 obtain ⟨r,F,e⟩:=a.exists_rep x
 have v:=a.reidx r
 obtain ⟨q,_,k⟩:=reindex_of_eventually ((rep_finite v).mp (inferInstance:HFinite X).out)
 have t:=v.reidx q
 refine (plt (rep_ieval t (rep_std _ ℕ) (prep49 t k) (e.reidx q)) (rep_hcard t)).mpr ?_
 exact Eventually.of_forall fun i=>by
  letI:=k i
  exact (Finite.equivFin _ (F (q i))).isLt
theorem of_sub (hX:Brief b X) {p:IPred X} (hp:Brief b p)
   [HFinite (ISub p)] (h:b.q.Mod (hlog (hcard (ISub p))))
   {x:X} (hx:x∈p):Brief b x:=by
 have l:Brief b (ISub p):=brief_readType _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty hX) hp)
 rw [←ival_isub (p:=p) x hx]
 exact brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty hX) hp) (l.small h (isub x hx)))
end Brief
namespace Budget
def insert (b:Budget) (n:(fixed ℕ)):Budget:=
 ⟨(Lift.map₂ (fun w0 w1=>Nat.pair w0 w1) b.1 n),b.q⟩
open ShelfModel Filter
private lemma seed49 (b:Budget) (n:fixed ℕ):
 Lift.map (fun z:ℕ=>z.unpair.1) (b.insert n).seed=b.seed∧
 Lift.map (fun z:ℕ=>z.unpair.2) (b.insert n).seed=n:=by
 obtain ⟨j,a,c,h,g⟩:=pair_rep_hy b.seed n
 have r:=Lift.rep_map₂ Nat.pair h g
 exact ⟨((Lift.rep_map (fun z:ℕ=>z.unpair.1) r).eq_iff h).mpr (Eventually.of_forall fun i=>by simp),
  ((Lift.rep_map (fun z:ℕ=>z.unpair.2) r).eq_iff g).mpr (Eventually.of_forall fun i=>by simp)⟩
theorem le_insert (b:Budget) (n:(fixed ℕ)):b≤b.insert n:=by
 refine ⟨le_rfl,?_⟩
 rw [←(b.seed49 n).1]
 exact ((b.insert n).has_seed.map (fun z:ℕ=>z.unpair.1)).brief
theorem brief_insert (b:Budget) (n:(fixed ℕ)):Brief (b.insert n) n:=by
 have e:=((b.insert n).has_seed.map (fun z:ℕ=>z.unpair.2)).brief
 simpa only [(b.seed49 n).2] using e
theorem extend (hX:Brief b X) [HFinite X] (x:X):
   ∃c,b≤c∧c.q=b.q∧Brief c x:=by
 let y:=Brief.address X x
 have l:=hX.mono (b.le_insert y)
 exact ⟨b.insert y,b.le_insert y,rfl,l.of_injective l.baddr
  (Brief.address_injective X) (b.brief_insert y)⟩
theorem rescale (b:Budget) {q:Scale} (h:b.q≤q):b≤{ b with q }:=
 ⟨h,(brief_seed {b with q})⟩
end Budget
end OAI.NumberTheory.RankCircuits.NSA
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq
open NSA.Transfer.Prog NSA.ShelfModel NSA.Lift
namespace Igneous
open Ramp
section Any
variable (b:Budget) (i:ℕ)
set_option maxHeartbeats 800000 in
theorem brief_Qbits:Brief b (Qbits i):=
 ((Brief.standard b (2:ℕ)).has.map₂ (fun x y:ℕ=>x^y)
  ((Brief.idx b).has.map (fun x:ℕ=>x^(i+1)))).brief
set_option maxHeartbeats 800000 in
theorem brief_QN:Brief b (QN i):=
 ((Brief.standard b (2:ℕ)).has.map₂ (fun x y:ℕ=>x^y) (brief_Qbits b i).has).brief
set_option maxHeartbeats 800000 in
theorem brief_Q:Brief b (Q i):=
 ((brief_QN b i).has.map (fun x:ℕ=>(x:ℝ))).brief
set_option maxHeartbeats 800000 in
theorem brief_Slackbits:Brief b (Slackbits i):=
 ((brief_Qbits b 510000000).has.map₂ (fun x y:ℕ=>x/y)
  ((Brief.idx b).has.map (fun x:ℕ=>x^i))).brief
set_option maxHeartbeats 800000 in
theorem brief_SlackN:Brief b (SlackN i):=
 ((Brief.standard b (2:ℕ)).has.map₂ (fun x y:ℕ=>x^y) (brief_Slackbits b i).has).brief
set_option maxHeartbeats 800000 in
theorem brief_Slack:Brief b (Slack i):=
 ((brief_SlackN b i).has.map (fun x:ℕ=>(x:ℝ))).brief
set_option maxHeartbeats 800000 in
theorem brief_powerN (e:ℕ):Brief b (powerN i e):=
 ((brief_QN b i).has.map (fun x:ℕ=>x^e)).brief
set_option maxHeartbeats 800000 in
theorem brief_job (E:EC.Env):Brief b (job E):=
 brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty (brief_QN b 200))
set_option maxHeartbeats 800000 in
theorem brief_radioCfg:Brief b radioCfg:=
 by
 refine brief_read _ _ _ _ _ _ ?_
 refine brief_push _ _ _ _ _ ?_ (brief_QN b 50000)
 refine brief_push _ _ _ _ _ ?_ (brief_SlackN b 690000000)
 refine brief_push _ _ _ _ _ ?_ (brief_QN b 1400000)
 refine brief_push _ _ _ _ _ ?_ (brief_QN b 995)
 refine brief_push _ _ _ _ _ ?_ (brief_QN b 1100000)
 refine brief_push _ _ _ _ _ ?_ (brief_QN b 975)
 refine brief_push _ _ _ _ _ ?_ (brief_QN b 890)
 exact brief_empty
private theorem bpair53 {A B C:Type} (f:A→B→C) (x:Hy A) (y:Hy B)
  (a:Brief b x) (c:Brief b y):Brief b (Lift.map₂ f x y):=
 (a.has.map₂ f c.has).brief
set_option maxHeartbeats 450000 in
theorem brief_rack:Brief b rack:=by
 unfold rack
 with_reducible
   refine bpair53 b _ _ _ ?_ ?_
   refine bpair53 b _ _ _ ?_ ?_
   refine bpair53 b _ _ _ ?_ ?_
   refine bpair53 b _ _ _ ?_ ?_
   refine bpair53 b _ _ _ ?_ ?_
   refine bpair53 b _ _ _ ?_ ?_
 · exact brief_QN b 200
 · exact brief_QN b 450
 · exact brief_powerN b 500 1000
 · exact brief_powerN b 500 5
 · exact brief_powerN b 0 1024
 · exact brief_QN b 500
 · exact brief_radioCfg b
end Any
theorem terse_info {I:Obj.{0}} (h:Terse I) [HFinite I]
  (s:(QS 30000).Mod (info I)) (x:I):Terse x:=
 Brief.small h s x
theorem terse_card {I:Obj.{0}} (h:Terse I) [HFinite I]
  (s:(hcard I:(fixed ℝ))≤Q 30000): ∀x:I,Terse x:=by
 apply terse_info h
 have aux:info I≤(hcard I:fixed ℝ):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy (hcard I)
  apply (ple (rep_map Real.log (phnat (α:=ℝ) h)) (phnat (α:=ℝ) h)).mpr
  apply Filter.Eventually.of_forall
  intro t
  cases a t with
  | zero=>simp
  | succ n=>exact Real.log_le_self (by positivity)
 exact B35.down (QS_cmp 30000).2 (info_nonneg I) (aux.trans s)
private lemma thfin53 {n:fixed ℕ} (h:Terse n):Terse (HFin n):=
 brief_readType _ _ _ (brief_push _ _ _ _ _ brief_empty h)
private lemma tprod53 {A B:Obj.{0}} (a:Terse A) (b:Terse B):Terse (ProdObj A B):=
 brief_readType _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty a) b)
private lemma tarr53 {A B:Obj.{0}} (a:Terse A) (b:Terse B):Terse (Arr A B):=
 brief_readType _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty a) b)
private lemma tbool53:Terse (fixed Bool):=Brief.standard terseBudget Bool
private lemma bc53:hcard (fixed Bool)=2:=
 ((rep_hcard (rep_std .first Bool)).eq_iff (rep_std .first (2:ℕ))).mpr
  (.of_forall fun _=>by simp)
private lemma lim53 {x:fixed ℝ} (h:Bnd (Q 501) x):x≤Q 30000:=
 (h.drop (Q_pos _) (Q_gap (by decide))).le
private lemma mod53 {x:fixed ℝ} (h:Bnd (Q 30000) x):(QS 30000).Mod x:=
 Grow.change h (QS_cmp _).2
private lemma tLevel53:Terse Level:=
 thfin53 ((brief_rack terseBudget).has.map Rack.levels).brief
theorem terse_Level: ∀i:Level,Terse i:=by
 apply terse_card tLevel53
 rw [Level,hcard_hFin,levelCount_cast]
 exact lim53 (qB (by decide:200≤501))
private lemma tCopy53:Terse Copy:=
 thfin53 ((brief_rack terseBudget).has.map Rack.copies).brief
theorem terse_Copy: ∀i:Copy,Terse i:=by
 apply terse_card tCopy53
 rw [Copy,hcard_hFin,copyCount_cast]
 exact lim53 (qB (by decide:450≤501))
private lemma tMarker53:Terse Marker:=
 thfin53 ((brief_rack terseBudget).has.map Rack.markers).brief
theorem terse_Marker: ∀i:Marker,Terse i:=by
 apply terse_card tMarker53
 rw [Marker,hcard_hFin,markerCount_cast]
 exact lim53 ((qB (by decide:500≤501)).power 1000)
private lemma tMask53:Terse Mask:=
 thfin53 ((brief_rack terseBudget).has.map Rack.breadth).brief
theorem terse_Mask: ∀i:Mask,Terse i:=by
 apply terse_card tMask53
 rw [Mask,hcard_hFin,maskCount_cast]
 exact lim53 ((qB (by decide:500≤501)).power 5)
private lemma tBatch53:Terse Batch:=
 thfin53 ((brief_rack terseBudget).has.map Rack.batch).brief
theorem terse_Batch: ∀i:Batch,Terse i:=by
 apply terse_card tBatch53
 rw [Batch,hcard_hFin,batchCount_cast]
 exact lim53 (qB (by decide:500≤501))
private lemma tBitSlot53:Terse BitSlot:=
 thfin53 ((brief_rack terseBudget).has.map Rack.slots).brief
theorem terse_BitSlot: ∀i:BitSlot,Terse i:=by
 apply terse_card tBitSlot53
 rw [BitSlot,hcard_hFin,slotCount_cast]
 exact lim53 (((bsmall (selfB 2)).times ((qB (by decide:0≤501)).power 1024)).plus (bsmall (selfB 2)))
private lemma tCol53:Terse Col:=
 brief_readType _ _ _ (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget))
private lemma tRow53:Terse Row:=
 tprod53 tLevel53 (tprod53 tbool53 tCopy53)
private lemma tBit53:Terse Bit:=
 tprod53 tBitSlot53 (tprod53 tMask53 (tprod53 tBatch53 tbool53))
theorem terse_Col: ∀i:Col,Terse i:=
 terse_card tCol53 (col_card_bound.le.trans (Q_strictMono.monotone (by decide)))
theorem terse_Row: ∀i:Row,Terse i:=
 terse_card tRow53 (row_card_bound.le.trans (Q_strictMono.monotone (by decide)))
theorem bit_card_bound:(hcard Bit:(fixed ℝ))≤Q 501:=by
 apply le_trans _ col_card_bound.le
 rw [Bit,hcard_prod,hcard_prod,hcard_prod,bc53,col_card,hnatCast_add]
 simp only [BitSlot,Mask,Batch,hcard_hFin]
 exact le_add_of_nonneg_left (trop_hnatCast _)
theorem terse_Bit: ∀i:Bit,Terse i:=
 terse_card tBit53 (bit_card_bound.trans (Q_strictMono.monotone (by decide)))
theorem terse_Axis: ∀i:Axis,Terse i:=by
 apply terse_card (tprod53 tRow53 tCol53)
 rw [hcard_prod,hnatCast_mul]
 exact lim53 (((qB (by decide:451≤501)).down (trop_hnatCast _) row_card_bound.le).times
  ((selfB _).down (trop_hnatCast _) col_card_bound.le))
theorem terse_Tile: ∀i:Tile,Terse i:=by
 apply terse_info (thfin53 (brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget))))
 rw [info,hcard_hFin]
 exact mod53 ((((qB (by decide:500≤30000)).power 1000).power 4).down tileCount_log.1 tileCount_log.2)
theorem terse_bool: ∀i:fixed Bool,Terse i:=by
 apply terse_card tbool53
 rw [bc53]
 norm_num
 exact (qbig _).le
theorem terse_hide: ∀i:IPred Bit,Terse i:=by
 apply terse_info (tarr53 tBit53 (Brief.standard terseBudget Prop))
 have pc:hcard (fixed Prop)=2:=
  ((rep_hcard (rep_std .first Prop)).eq_iff (rep_std .first (2:ℕ))).mpr
   (.of_forall fun _=>by simp)
 rw [info_array]
 have h:info (fixed Prop)≤1:=by
  rw [info,pc]
  norm_num
  exact hlog_two.2
 exact mod53 (((qB (by decide:501≤30000)).down (trop_hnatCast _) bit_card_bound).times
  ((show Bnd (Q 30000) 1 from Grow.refl _).down (info_nonneg _) h))
variable {E:EC.Env}
theorem terse_Registry: ∀i:Registry E,Terse i:=by
 have u:Terse (masterN E):=brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty (brief_job terseBudget E))
 have a:Terse (GridM E):=brief_readType _ _ _ (brief_push _ _ _ _ _ brief_empty u)
 apply terse_info (tarr53 (tprod53 tRow53 tCol53) a)
 exact mod53 (Grow.trans (Grow.weaken (Much.grow (info_registry E))) (qB (by decide)))
theorem terse_Packet: ∀i:Packet E,Terse i:=by
 have a:Terse (Packet E):=brief_readType _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget)) (brief_job terseBudget E))
 apply terse_info a
 exact mod53 (Grow.trans (Grow.weaken (Much.grow (info_packet_bound E))) (qB (by decide)))
end Igneous
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
structure Spool (h:Hall r) where
 compiler:Compiler h.B
 budget:h.J→(fixed ℝ)
 cap:(fixed ℝ)
 pos (j):0≤budget j
 capped (j):budget j≤cap
 cap_nonneg:0≤cap
 wall {P:Probe} {A:P→ r.sig.Wire}:
  Legal A→
   Rush compiler budget (fun p=>(⊥:Film h (A p)))∧
   Rush compiler budget (fun p=>(⊤:Film h (A p)))
 Script: ∀{x},Film h x→Prop
 bot {x}:Script (⊥:Film h x)
 top {x}:Script (⊤:Film h x)
 image {x y} {U:Film h x} (f:r.sig.Arr x y):Script U→Script (U.image f)
 ker {x y} {U:Film h x} (f:r.sig.Arr x y):Script U→Script (U.ker f)
 prod {x y} {U:Film h x} {V:Film h y}:Script U→Script V→Script (U.prod V)
 pi {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}:
  Legal A→Legal U→(∀i,Script (U i))→Script (Film.pi U)
 lag: ∀{x},Film h x→Film h x
 lag_script {x} {U:Film h x}:Script U→Script (lag U)
 lag_rush {I:NSA.Obj.{3}} {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}:
  Rush compiler budget (fun i=>(⊥:Film h (A i)))→
  Rush compiler (fun j=>budget j+64) U→
   Rush compiler budget (fun i=>lag (U i))
namespace Spool
set_option synthInstance.maxSize 2048 in
structure Stock (s:Spool h) {I:NSA.Obj.{3}} {A:I→ r.sig.Wire}
  (U: ∀i,Film h (A i)):Prop where
 script (i):s.Script (U i)
 rush:Rush s.compiler s.budget U
set_option synthInstance.maxSize 2048 in
def Cheap (s:Spool h) (U:Film h a):Prop:=
 s.Stock (fun _:Probe.solo=>U)
set_option synthInstance.maxSize 2048 in
def Dubs (s:Spool h) (t:Tune r.G r.L) (U:Film h a):Prop:=
 ∃V,s.Cheap V∧V.Same t U
set_option synthInstance.maxSize 2048 in
class Ready (s:Spool h) (t:Tune r.G r.L):Prop where
 lag {x} {U:Film h x}:s.Script U→(s.lag U).Same t U
 joint {P:Probe} {A:P→ r.sig.Wire} {U: ∀p,Film h (A p)}:
  Legal A→Legal U→(∀p,s.Dubs t (U p))→
  ∃V,s.Stock V∧ ∀p,(V p).Same t (U p)
variable {s:Spool h} {I J:NSA.Obj.{3}}
section
variable {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}
set_option synthInstance.maxSize 2048 in
theorem Stock.pull (hU:s.Stock U) (g:J→I) (hg:IsInternal g):
   s.Stock (fun j=>U (g j)):=
 ⟨fun _=>hU.script _,hU.rush.pull g hg⟩
set_option synthInstance.maxSize 2048 in
theorem Stock.split (p p':IPred I) (cp: ∀i,i∈ p'↔i∉ p)
   (l:s.Stock (fun x:ISub p=>U (ival x)))
   (rgt:s.Stock (fun x:ISub p'=>U (ival x))):
   s.Stock U:=
 ⟨fun i=>by
   by_cases hi:i∈ p
   · rw [←ival_isub i hi];exact l.script _
   · rw [←ival_isub i ((cp i).mpr hi)];exact rgt.script _,
   Rush.split p p' cp l.rush rgt.rush⟩
set_option synthInstance.maxSize 2048 in
theorem Stock.legal (hU:s.Stock U) (hA:Legal A):Legal U:=hU.rush.legal hA
set_option synthInstance.maxSize 2048 in
theorem Stock.cheap (hU:s.Stock U) (i:I):s.Cheap (U i):=
 hU.pull _ (isInternal_const ..)
end
set_option synthInstance.maxSize 2048 in
theorem Cheap.script {U:Film h a} (hU:s.Cheap U):s.Script U:=
 Stock.script hU (std PUnit.unit)
set_option synthInstance.maxSize 2048 in
theorem Cheap.stock {U:Film h a} (hU:s.Cheap U):s.Stock (fun _:I=>U):=
 Stock.pull hU (fun _=>std PUnit.unit) (isInternal_const ..)
set_option synthInstance.maxSize 2048 in
theorem Cheap.dubs {U:Film h a} (hU:s.Cheap U):s.Dubs t U:=
 ⟨_,hU,.refl⟩
set_option synthInstance.maxSize 2048 in
theorem Dubs.of_same {U V:Film h a} (hU:s.Dubs t U) (e:U.Same t V):s.Dubs t V:=
 let ⟨_,hu,f⟩:=hU
 ⟨_,hu,f.trans e⟩
variable {P:Probe}
set_option synthInstance.maxSize 2048 in
theorem stock_bot (s:Spool h) {A:P→ r.sig.Wire} (hA:Legal A):
   s.Stock (fun p=>(⊥:Film h (A p))):=
 ⟨fun _=>s.bot,(s.wall hA).1⟩
set_option synthInstance.maxSize 2048 in
theorem cheap_bot (s:Spool h):s.Cheap (⊥:Film h a):=
 s.stock_bot (legal_fun fun _ _ _=>(legal_auto a).plot)
set_option synthInstance.maxSize 2048 in
theorem cheap_top (s:Spool h):s.Cheap (⊤:Film h a):=
 ⟨fun _=>s.top,(s.wall (A:=fun _:Probe.solo=>a) (legal_fun fun _ _ _=>(legal_auto a).plot)).2⟩
variable (g:I→P) (A B:P→ r.sig.Wire)
theorem lag_stock {U: ∀i,Film h (A (g i))}
   {d:h.J→(fixed ℝ)} (run:Rush s.compiler d U)
   (bd: ∀j,d j≤ s.budget j+64)
   (ok: ∀i,s.Script (U i))
   (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]):
   s.Stock (fun i=>s.lag (U i)):=
 ⟨fun i=>s.lag_script (ok i),
   s.lag_rush ((s.wall hA).1.pull g hg) (run.relax bd)⟩
set_option synthInstance.maxSize 2048 in
theorem lag_prod {U: ∀i,Film h (A (g i))} {V: ∀i,Film h (B (g i))}
  (hU:s.Stock U) (hV:s.Stock V)
  (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]) (hB:Legal B:=by solve_by_elim [legal_auto]):
  s.Stock (fun i=>s.lag ((U i).prod (V i))):=
 lag_stock g (fun p=>Knobs.prod (A p) (B p)) (hU.rush.product g A B hV.rush hg hA hB)
  (by intro;linarith) (fun i=>s.prod (hU.script i) (hV.script i)) hg
  (legal_fun fun _ _ w=>(Knobs.Coherent.legal_prod.map (hA.map w)).app (hB.map w))
set_option synthInstance.maxSize 2048 in
theorem lag_io (f: ∀p,r.sig.Arr (A p) (B p)) {U: ∀i,Film h (A (g i))}
   (hU:s.Stock U)
   (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]) (hB:Legal B:=by solve_by_elim [legal_auto])
   (hf:Legal f:=by solve_by_elim [legal_auto]):
   s.Stock (fun i=>s.lag ((U i).image (f (g i))))∧
   s.Stock (fun i=>s.lag ((U i).ker (f (g i)))):=
 let ⟨r₁,r₂⟩:=hU.rush.io g A B f (s.wall hB).1 hg hA hB hf
 ⟨lag_stock g B r₁ (by intro;linarith) (fun i=>s.image _ (hU.script i)) hg hB,
  lag_stock g A r₂ (by intro;linarith) (fun i=>s.ker _ (hU.script i)) hg hA⟩
end Spool
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
section
variable {G L:Scale}
namespace Tune
variable (t:Tune G L)
set_option synthInstance.maxSize 2048 in
def climb (_t:Tune G L) (x:L.R):G.R:=G.res x
set_option synthInstance.maxSize 2048 in
theorem climb_add (x y):t.climb (x+y)= t.climb x+t.climb y:=
 Scale.res_add (x:=x.val) (y:=y.val) (x.mod.mono t.le) (y.mod.mono t.le)
set_option synthInstance.maxSize 2048 in
theorem climb_pos {x} (h:0≤x):0≤ t.climb x:=by
 unfold climb
 rw [←G.res_zero]
 exact (Scale.res_le_iff G.mod_zero (x.mod.mono t.le)).mpr
  (AlmostLE.of_le (show (0:L.R).val≤x.val from Scale.R.val_le.mpr h))
set_option synthInstance.maxSize 2048 in
theorem climb_nonpos {x} (h:x≤0):t.climb x≤0:=by
 unfold climb
 rw [←G.res_zero]
 exact (Scale.res_le_iff (x.mod.mono t.le) G.mod_zero).mpr
  (AlmostLE.of_le (show x.val≤(0:L.R).val from Scale.R.val_le.mpr h))
set_option synthInstance.maxSize 2048 in
theorem climb_fix (x):t.Fix (t.climb x) x:=by simpa [climb] using t.fix_res (a:=x.val) x.mod
set_option synthInstance.maxSize 2048 in
theorem legal_lift_fix {P:Probe} {x:P→L.R} (hx:Legal x):
  ∃X:P→G.R,Legal X∧ ∀i,t.Fix (X i) (x i):=by
 obtain ⟨f,h,rfl⟩:=hx.liftRes
 exact ⟨fun i=>G.res (f i),Scale.legal_res_of_mod (legal_ieval_const f) (fun i=>(h i).mono t.le),fun i=>t.fix_res (h i)⟩
variable {t}
set_option synthInstance.maxSize 2048 in
theorem Span.pinch {A B} (h:t.Span A 0) (p:0≤B) (q:B≤A):t.Span B 0:=by
 have b:=(h.fits.of_le p q).span
 rwa [le_antisymm (b.le h q) (t.zero.le b p)] at b
end Tune
end
variable [h.B.Rolls]
set_option synthInstance.maxSize 2048 in
class Steady (h:Hall r) (t:Tune r.G r.L) [h.B.Rolls]:Prop where
 free (a:r.sig.Wire): ∃D M,(h.box a).Free D M∧t.Fits M∧0≤M
variable [Steady h t]
set_option synthInstance.maxSize 2048 in
theorem roll_near (U:(h.box a).Sub) {X Y x} (e:t.Fix X x) (k:t.Fix Y x):
  LeAt (t.zoom ⊤) (U.roll X) (U.roll Y):=by
 let d:=max (max Y 0-max X 0) 0
 have dp:0≤d:=le_max_right _ _
 have d0:t.Fix d 0:=by simpa using
  ((k.max t.fix0).sub (e.max t.fix0)).max t.fix0
 have step:(U.roll X).roll d≤U.roll Y:=by
  have w:U.roll X=U.roll (max X 0):=by
   rcases le_total X 0 with g|g
   · simp [max_eq_right g,U.roll_nonpos g]
   · rw [max_eq_left g]
  rw [w,Sub.roll_roll _ (le_max_right ..) dp]
  have:max Y 0-max X 0≤d:=le_max_left _ _
  exact U.roll_anti (by linarith [le_max_left Y 0])
 obtain ⟨D,M,u,m,p⟩:=Steady.free (h:=h) (t:=t) a
 refine LeAt.trans ?_ (LeAt.of_le step)
 rw [Sub.leAt_iff_vanish,Sub.leak,inf_eq_right.mpr (Sub.roll_le_self ..)]
 have e0:t.Span (d*M) 0:=by simpa using d0.times m.span
 have b:t.Span ((U.roll X).depth d) 0:=by
  apply e0.pinch (Sub.depth_nonneg ..)
  refine (Sub.depth_mono le_top _).trans ?_
  rw [Sub.depth_top,u.depth,max_eq_left dp]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) p
 exact (b.vanish ⊤).mpr (vanish_top.mpr rfl)
set_option synthInstance.maxSize 2048 in
theorem back_near (U:(h.box a).Sub) {X Y x} (e:t.Fix X x) (k:t.Fix Y x):
  LeAt (t.zoom ⊤) (U.back X) (U.back Y):=
 Sub.roll_leAt.mp ((roll_near (U.back X) k e).trans (Sub.roll_leAt.mpr (LeAt.refl _)))
end OAI.NumberTheory.EllipticRank.Low
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable {s:Spool h} [Sized h t]
open Oracle Filter ShelfModel Transfer
private theorem score54 {I:NSA.Obj} (c:fixed ℝ) (z:Arr I Read) (q:Arr I (fixed ℝ)):
 IsInternal (fun i=>c•(z i-iconst _ (q i))):=by
 obtain ⟨j,_,hi⟩:=exists_rep_hy I
 obtain ⟨s,Z,hz⟩:=(rep_arr hi (Oracle.rep_read j)).exists_rep z
 obtain ⟨d,Q,hq⟩:=(rep_arr (hi.reidx s) (rep_std _ ℝ)).exists_rep q
 obtain ⟨e,C,hc⟩:=(rep_std d.stage ℝ).exists_rep c
 have a:=((hi.reidx s).reidx d).reidx e
 have b:=(hz.reidx d).reidx e
 have f:=hq.reidx e
 have m:=Oracle.rep_read e.stage
 obtain ⟨r,hr⟩:=(rep_arr a m).exists_represented
  (fun i j w=>C i•(Z (d (e i)) j w-Q (e i) j))
 refine ⟨r,funext fun x=>?_⟩
 obtain ⟨l,_,h⟩:=a.exists_rep x
 have W:=rep_std l.stage Oracle.World
 have R:=rep_std l.stage ℝ
 exact (rep_arrLift W (· • ·) (rep_iconst W R (hc.reidx l))
  (rep_arrLift W (· - ·) (rep_ieval (a.reidx l) (Oracle.rep_read _) (b.reidx l) h)
   (rep_iconst W R (rep_ieval (a.reidx l) R (f.reidx l) h)))).unique
  (rep_ieval (a.reidx l) (Oracle.rep_read _) (hr.reidx l) h)
set_option synthInstance.maxSize 2048 in
private theorem twoway {L:Scale} {I:NSA.Obj} {f:I→L.R} (low:Low L)
   (z:I→Read) (hz:IsInternal z)
   (e: ∀i,(Growth.AlmostEq L.v (master.eval (z i)) ((f i).val)))
   (safe: ∀ᶠ ω in master.around,∀i,L.Mod (ω.eval (z i))):
   TwoWay f:=
 ⟨Reward.of_eval low z e (safe.mono (fun _ h i=>low.guarded (h i))) hz,
  Reward.of_eval low (fun i=> -z i)
   (fun i=>by rw [Observer.eval_neg];exact Growth.AlmostEq.neg (e i))
   (safe.mono (fun _ h i=>by rw [Observer.eval_neg];exact low.guarded (h i).neg))
   (IsInternal.comp (fixed_internal Oracle.rep_read Oracle.rep_read (fun x=>-x) (fun x w=>-x w)
    (fun h=>rep_arrLift (rep_std _ Oracle.World) (fun x _=>-x) h h)) hz)⟩
set_option synthInstance.maxSize 2048 in
theorem Tune.norm_approx {G L:Scale} (t:Tune G L)
  {x:(fixed ℝ)} {y:G.R} (e:(Growth.AlmostEq G.v x y.val)):
  (Growth.AlmostEq G.v (x/t.unit.val) ((y/t.unit).val)):=by
 rw [Scale.R.val_div,div_eq_mul_inv,div_eq_mul_inv]
 exact Growth.AlmostEq.mul_right e (show G.Mod t.unit.val⁻¹ from (t.unit⁻¹).mod)
private theorem length_diff {G L:Scale} (t:Tune G L)
   {I:NSA.Obj} {u v w:I→G.R} (low:Low L)
   (r:Readout v (fun i x=>u i≤x∧x≤w i))
   (base:Global u)
   (fits: ∀i,t.Fits (v i-u i))
   (wide: ∀i,t.Fits (w i-u i)):
   TwoWay (fun i=>t.score (v i-u i)):=by
 obtain ⟨q,hq⟩:=base
 obtain ⟨z,hz,a⟩:=r
 refine twoway low (fun i=>t.unit.val⁻¹•(z i-iconst _ (q i)))
   (score54 _ z q) ?_ ?_
 · intro i
   simp only [Observer.eval_smul,Observer.eval_sub,Observer.eval_const]
   rw [mul_comm,←div_eq_mul_inv]
   have e:=(fits i).span
   unfold Tune.Span at e
   have b:=t.norm_approx
     (show (Growth.AlmostEq G.v (master.eval (z i)-q i) ((v i-u i).val)) from Growth.AlmostEq.sub (hz i) (hq i))
   exact Growth.AlmostEq.trans (Scale.Tiny.mono b t.le) e
 · refine a.mono (fun ω h i=> ?_)
   simp only [Observer.eval_smul,Observer.eval_sub,Observer.eval_const]
   rw [mul_comm,←div_eq_mul_inv]
   obtain ⟨m,l,u'⟩:=h i
   have m':=(wide i).of_le (sub_nonneg.mpr l) (by gcongr)
   unfold Tune.Fits at m'
   have b:=t.norm_approx
     (show (Growth.AlmostEq G.v (ω.eval (z i)-q i) ((G.res (ω.eval (z i))-u i).val)) from Growth.AlmostEq.sub (Scale.res_approx m) (hq i))
   exact Growth.AlmostEq.bounded (Scale.Tiny.mono b t.le) m'
theorem Compiler.twoWay (q:Compiler h.B)
  {I:NSA.Obj.{3}} {P:Probe} (g:I→P) (A:P→ r.sig.Wire)
  {U: ∀i,Film h (A (g i))} {d}
  (run:q.Fast d (fun i=>(U i).montage.zone))
  (low:Low r.L) (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]):
  TwoWay (fun i=>(U i).len t):=
 length_diff t low
  (q.window g (fun p=>(h.box (A p)).den) (fun p=>(h.box (A p)).num)
    hg (legal_fun fun _ _ x=>legal_wire.map (h.legal_box.map (hA.map x))) run
    (legal_fun fun _ _ x=>legal_den.map (h.legal_box.map (hA.map x)))
    (legal_fun fun _ _ x=>legal_num.map (h.legal_box.map (hA.map x))) (fun _=>(h.box _).le)
    (fun i=>⟨(U i).montage.lo,(U i).montage.hi⟩))
  ((show Legal (fun p=>(h.box (A p)).den.dim) from
    legal_fun fun _ _ x=>by
     have a:=h.legal_box.map (hA.map x)
     exact (Zone.legal_dim.map (legal_wire.map a)).app (legal_den.map a)).global.pull g hg)
  (fun i=>(U i).fits_dim) (fun i=>Sized.fits (A (g i)))
theorem Spool.Stock.twoWay
  {I:NSA.Obj.{3}} {P:Probe} (g:I→P) (A:P→ r.sig.Wire)
  {U: ∀i,Film h (A (g i))} (hU:s.Stock U)
  (low:Low r.L) (hg:IsInternal g) (hA:Legal A:=by solve_by_elim [legal_auto]):
  TwoWay (fun i=>(U i).len t):=
 s.compiler.twoWay g A (hU.rush.montage g A hg s.cap s.cap_nonneg s.capped hA) low hg hA
end OAI.NumberTheory.EllipticRank.Low
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec,Much → pmc
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
variable {r:Reel}
set_option synthInstance.maxSize 2048 in
def Quick (q:Compiler r.C) (D:(fixed ℝ)) {a} (U:r.C.Zone a):Prop:=
 q.Fast (fun _=>D) (fun _:Probe.solo=>U)
set_option synthInstance.maxSize 2048 in
theorem Quick.fast {q:Compiler r.C} {D} {a} {U:r.C.Zone a} (h:Quick q D U)
  {I:NSA.Obj.{3}}:q.Fast (fun _=>D) (fun _:I=>U):=
 Compiler.Fast.pull h (fun _=>std PUnit.unit) (isInternal_const ..)
structure Shoot (q:Cold r.C) where
 low:Oracle.Low r.L
 thin:Oracle.Thin r.G.v
 n:(fixed ℕ)
 npos:0<n
 long:(Growth.Much r.L.v 1 (n:(fixed ℝ)))
 mod:r.G.Mod n
 short:(Grow 2 (n:(fixed ℝ)) q.A)
 start:(fixed ℝ)
 nonneg:0≤ start
 start_ok:(Grow 2 start q.A)
 num:Quick q.toCompiler start r.tape.num
 den:Quick q.toCompiler start r.tape.den
 unit:r.G.R
 pos:0<unit
 width:r.L.Mod (r.tape.dim/unit).val
set_option synthInstance.maxSize 2048 in
abbrev edgeWall (J:NSA.Obj.{0}) (U:r.C.Zone r.tape.wire)
  (e:U=r.tape.num∨U=r.tape.den):Wall r r.C J where
 get a _:=edge a U
 legal_get:=legal_fun fun _ _ a=>plot_fun fun _ t _ _=>
  (legal_edge.map (a.reindex t)).app (legal_auto U).plot
 image f _:=Zone.image_le_iff.mpr (baseTakes f U e)
 prod a b _:=prod_edge a b U
 pi _ hA:=pi_edge _ hA U
set_option synthInstance.maxSize 2048 in
abbrev bay (a:r.sig.Wire):r.C.Obj:=
 ⟨core a,edge a r.tape.num,edge a r.tape.den,edge_mono a r.tape.le⟩
set_option synthInstance.maxSize 2048 in
theorem legal_bay:Legal (@bay r):=legal_fun fun _ _ a=>
 ⟨legal_core.map a,(legal_edge.map a).app (legal_auto r.tape.num).plot,
   (legal_edge.map a).app (legal_auto r.tape.den).plot⟩
namespace Shoot
variable {q:Cold r.C} (s:Shoot q)
set_option synthInstance.maxSize 2048 in
abbrev J:=HFin s.n
set_option synthInstance.maxSize 2048 in
instance small:r.G.Small s.J:=Scale.small_hFin s.mod
set_option synthInstance.maxSize 2048 in
open ShelfModel Transfer GermKit in
instance:Nonempty s.J:=by
 obtain ⟨j,d,h⟩:=exists_rep_hy s.n
 obtain ⟨r,_,hr⟩:=reindex_of_eventually ((plt (rep_std j (0:ℕ)) h).mp s.npos)
 obtain ⟨i,_⟩:=(rep_hfin (h.reidx r)).exists_represented (fun k=>⟨0,hr k⟩)
 exact ⟨i⟩
def count:r.G.R:=r.G.res s.n
theorem count_pos:0< s.count:=by
 simpa [count,J] using (Scale.small_card_pos r.G s.J)
set_option synthInstance.maxSize 2048 in
abbrev hall:Hall r where
 B:=r.C
 J:=s.J
 n:=edgeWall _ _ (.inl rfl)
 d:=edgeWall _ _ (.inr rfl)
 le a _:=(bay a).le
set_option synthInstance.maxSize 2048 in
def meter:Tune r.G r.L where
 le:=r.le
 unit:=s.count*s.unit
 pos:=mul_pos s.count_pos s.pos
 total:=s.count*s.unit
 total_pos:=mul_pos s.count_pos s.pos
 idx:=s.J
set_option synthInstance.maxSize 2048 in
abbrev tune:Tune r.G r.L where
 le:=r.le
 unit:=s.unit
 pos:=s.pos
 total:=(s.meter.zoom ⊤).unit
 total_pos:=(s.meter.zoom ⊤).pos
 idx:=s.J
theorem meter_span (X:r.G.R) (x:r.L.R):
  s.meter.Span (s.count*X) x↔s.tune.Span X x:=by
 change ((Growth.AlmostEq r.L.v ((s.count*X/(s.count*s.unit)).val) x.val))↔_
 rw [mul_div_mul_left _ _ (ne_of_gt s.count_pos)]
 rfl
set_option synthInstance.maxSize 2048 in
theorem bay_size (a:r.sig.Wire):s.tune.Fits (bay a).dim:=by
 let I:=Cable.J a
 have fit:s.tune.Fits (r.G.res (hcard I)*r.tape.dim):=by
  unfold Tune.Fits
  rw [mul_div_assoc]
  change r.L.Mod (r.G.res (hcard I)*(r.tape.dim/s.unit)).val
  have m:=r.L.small_mod I
  have a:=Scale.res_approx (m.mono r.le)
  exact Scale.Mod.mul (Growth.AlmostEq.bounded (Growth.AlmostEq.symm
   (Scale.Tiny.mono a r.le)) m) s.width
 apply fit.of_le (bay a).dim_nonneg
 have leak (X:r.C.Obj):X.dim=X.num.leak X.den:=by
  rw [Zone.leak,inf_eq_right.mpr X.le];rfl
 rw [leak,leak r.tape]
 refine (Zone.leak_image_le _ _ (plug a)).trans ?_
 rw [Zone.leak_pi (fun _:I=>r.tape.num) (fun _=>r.tape.den)
  (legal_fun fun _ _ _=>(legal_auto r.tape.wire).plot)
  (legal_fun fun _ _ _=>(legal_auto r.tape.num).plot)
  (legal_fun fun _ _ _=>(legal_auto r.tape.den).plot),Scale.sum_const]
set_option synthInstance.maxSize 2048 in
theorem sum_const (X:r.G.R):Scale.sum (fun _:s.hall.J=>X)= s.count*X:=by
 rw [Scale.sum_const]
 change r.G.res (hcard (HFin s.n))*X=r.G.res s.n*X
 rw [hcard_hFin]
set_option synthInstance.maxSize 2048 in
instance:Sized s.hall s.meter where
 fits a:=by
  rw [Hall.box,Obj.dim_pi (s.hall.room a) (s.hall.legal_room.app (legal_auto a))]
  change s.meter.Fits (Scale.sum (fun _=>(bay a).dim))
  rw [s.sum_const]
  exact ((s.meter_span _ _).mpr (s.bay_size a).span).fits
set_option synthInstance.maxSize 2048 in
theorem thin_slice {X:r.G.R} (fit:s.tune.Fits X):s.meter.Span X 0:=by
 change (Growth.AlmostEq r.L.v ((X/(s.count*s.unit)).val) ((0:r.L.R).val))
 rw [mul_comm,←div_div]
 change r.L.Mod (X/s.unit).val at fit
 have p:s.count.val≠0:=ne_of_gt (show (0:r.G.R).val<s.count.val from Scale.R.val_lt.mpr s.count_pos)
 rw [Scale.R.val_zero,Scale.R.val_div]
 change r.L.Tiny ((X/s.unit).val/s.count.val-0)
 rw [sub_zero]
 intro k
 have h:=k.mul (Growth.Grow.refl s.count.val)
 rw [one_mul,div_mul_cancel₀ _ p] at h
 have b:r.L.Mod s.count.val:=Growth.Grow.trans h fit
 exact s.long (Growth.AlmostEq.bounded (Scale.Tiny.mono (Scale.res_approx s.mod) r.le) b)
end Shoot
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable {p:Playbill h t}
variable {U:Film h a} {u:Slide p a}
namespace Slide
set_option synthInstance.maxSize 2048 in
def bot (p:Playbill h t) (a:r.sig.Wire):Slide p a:=p.cast ⊥ p.bot
set_option synthInstance.maxSize 2048 in
theorem legal_bot:Legal (Slide.bot p):=legal_fun fun _ _ w=>
 Plays.plot.mpr ⟨_,Film.legal_bot.map w,fun _=>p.plays ..⟩
set_option synthInstance.maxSize 2048 in
theorem plays_bot:Plays ⊥ (bot p a):=p.plays ..
set_option synthInstance.maxSize 2048 in
def image (u:Slide p a) (f:r.sig.Arr a b):Slide p b:=
 p.cast (u.out.image f) (p.image f u.out_ok)
set_option synthInstance.maxSize 2048 in
def ker (u:Slide p a) (f:r.sig.Arr a b):Slide p a:=
 p.cast (u.out.ker f) (p.ker f u.out_ok)
set_option synthInstance.maxSize 2048 in
def prod (u:Slide p a) (v:Slide p b):Slide p (Knobs.prod a b):=
 p.cast (u.out.prod v.out) (p.prod u.out_ok v.out_ok)
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
theorem plays_image (e:Plays U u) (f:r.sig.Arr a b):
  Plays (U.image f) (image u f):=
 (p.plays ..).of_same ((u.play.same e).image f)
set_option synthInstance.maxSize 2048 in
theorem plays_ker (e:Plays U u) (f:r.sig.Arr a b):
  Plays (U.ker f) (ker u f):=
 (p.plays ..).of_same ((u.play.same e).ker f)
set_option synthInstance.maxSize 2048 in
theorem plays_prod (e:Plays U u) {V:Film h b} {v:Slide p b} (k:Plays V v):
  Plays (U.prod V) (prod u v):=
 (p.plays ..).of_same ((u.play.same e).prod (v.play.same k))
theorem legal_image:
  Legal (fun a b (u:Slide p a) (f:r.sig.Arr a b)=>u.image f):=by
 apply legal_fun;intro p₁ a₁ ha₁;apply plot_fun;intro p₂ r₂ b₂ hb₂;let a₂:=fun t:p₂=>a₁ (r₂ t);have ha₂:=ha₁.reindex r₂;apply plot_fun;intro p₃ r₃ u₃ hu₃;let a₃:=fun t:p₃=>a₂ (r₃ t);have ha₃:=ha₂.reindex r₃;let b₃:=fun t:p₃=>b₂ (r₃ t);have hb₃:=hb₂.reindex r₃;apply plot_fun;intro P r₄ f hf;let a:=fun t:P=>a₃ (r₄ t);have ha:=ha₃.reindex r₄;let b:=fun t:P=>b₃ (r₄ t);have hb:=hb₃.reindex r₄;let u:=fun t:P=>u₃ (r₄ t);have hu:=hu₃.reindex r₄
 obtain ⟨U,hU,e⟩:=Plays.plot.mp hu
 exact Plays.plot.mpr ⟨fun i=>(U i).image (f i),(((Film.legal_image.map ha).app hb).app hU).app hf,fun i=>plays_image (e i) _⟩
theorem legal_ker:
  Legal (fun a b (u:Slide p a) (f:r.sig.Arr a b)=>u.ker f):=by
 apply legal_fun;intro p₁ a₁ ha₁;apply plot_fun;intro p₂ r₂ b₂ hb₂;let a₂:=fun t:p₂=>a₁ (r₂ t);have ha₂:=ha₁.reindex r₂;apply plot_fun;intro p₃ r₃ u₃ hu₃;let a₃:=fun t:p₃=>a₂ (r₃ t);have ha₃:=ha₂.reindex r₃;let b₃:=fun t:p₃=>b₂ (r₃ t);have hb₃:=hb₂.reindex r₃;apply plot_fun;intro P r₄ f hf;let a:=fun t:P=>a₃ (r₄ t);have ha:=ha₃.reindex r₄;let b:=fun t:P=>b₃ (r₄ t);have hb:=hb₃.reindex r₄;let u:=fun t:P=>u₃ (r₄ t);have hu:=hu₃.reindex r₄
 obtain ⟨U,hU,e⟩:=Plays.plot.mp hu
 exact Plays.plot.mpr ⟨fun i=>(U i).ker (f i),(((Film.legal_ker.map ha).app hb).app hU).app hf,fun i=>plays_ker (e i) _⟩
theorem legal_prod:
  Legal (fun a b (u:Slide p a) (v:Slide p b)=>u.prod v):=by
 apply legal_fun;intro p₁ a₁ ha₁;apply plot_fun;intro p₂ r₂ b₂ hb₂;let a₂:=fun t:p₂=>a₁ (r₂ t);have ha₂:=ha₁.reindex r₂;apply plot_fun;intro p₃ r₃ u₃ hu₃;let a₃:=fun t:p₃=>a₂ (r₃ t);have ha₃:=ha₂.reindex r₃;let b₃:=fun t:p₃=>b₂ (r₃ t);have hb₃:=hb₂.reindex r₃;apply plot_fun;intro P r₄ v hv;let a:=fun t:P=>a₃ (r₄ t);have ha:=ha₃.reindex r₄;let b:=fun t:P=>b₃ (r₄ t);have hb:=hb₃.reindex r₄;let u:=fun t:P=>u₃ (r₄ t);have hu:=hu₃.reindex r₄
 obtain ⟨U,hU,e⟩:=Plays.plot.mp hu
 obtain ⟨V,hV,k⟩:=Plays.plot.mp hv
 exact Plays.plot.mpr ⟨fun i=>(U i).prod (V i),(((Film.legal_prod.map ha).app hb).app hU).app hV,fun i=>plays_prod (e i) (k i)⟩
section Pi
variable {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire}
theorem get_pi (u: ∀i,Slide p (A i)):
   ∃v:Slide p (Knobs.pi A),Legal A→ ∀U: ∀i,Film h (A i),
    Legal U→(∀i,Plays (U i) (u i))→Plays (Film.pi U) v:=by
 haveI:=Scale.Small.testable r.L I
 by_cases k:Legal A∧Legal u
 · obtain ⟨hA,hu⟩:=k
   obtain ⟨V,hV,f⟩:=Plays.legal.mp hu
   exact ⟨p.cast _ (p.pi hA hV (fun i=>(f i).ok)),fun _ U hU e=>
    (p.plays ..).of_same (Film.Same.pi hA hV hU (fun i=>(f i).same (e i)))⟩
 · exact ⟨bot ..,fun hA U hU e=>(k ⟨hA,Plays.legal.mpr ⟨U,hU,e⟩⟩).elim⟩
set_option synthInstance.maxSize 2048 in
def pi (u: ∀i,Slide p (A i)):Slide p (Knobs.pi A):=
 (get_pi u).choose
set_option synthInstance.maxSize 2048 in
theorem plays_pi {u: ∀i,Slide p (A i)} {U: ∀i,Film h (A i)} (hA:Legal A)
  (hU:Legal U) (e: ∀i,Plays (U i) (u i)):
  Plays (Film.pi U) (pi u):=
 (get_pi u).choose_spec hA U hU e
theorem legal_pi:Legal (@pi r h t p _):=by
 apply legal_fun;intro p₁ I₁ hI₁;apply plot_fun;intro p₂ r₂ sm₂ _sm₂;let I₂:=fun t:p₂=>I₁ (r₂ t);have hI₂:=hI₁.reindex r₂;apply plot_fun;intro p₃ r₃ A₃ hA₃;let I₃:=fun t:p₃=>I₂ (r₃ t);have hI₃:=hI₂.reindex r₃;let sm₃:=fun t:p₃=>sm₂ (r₃ t);have _sm₃:=_sm₂.reindex r₃;apply plot_fun;intro P r₄ u hu;let I:=fun t:P=>I₃ (r₄ t);have hI:=hI₃.reindex r₄;let sm:=fun t:P=>sm₃ (r₄ t);have _sm:=_sm₃.reindex r₄;let A:=fun t:P=>A₃ (r₄ t);have hA:=hA₃.reindex r₄
 haveI:∀ i:P,Testable (I i):=fun i=>@Scale.Small.testable r.L (I i) (sm i)
 obtain ⟨U,hU,e⟩:=select2 hI.asLegal (fun i j U=>Plays U (u i j))
  (fun _ _ _ hi _ hj=>Plays.legal.mp (legal_fun fun _ _ w=>
   (hu.asLegal.map (hi.map w)).app (hj.map w)))
 have plotU:=plot_iff_legal.mpr hU
 exact Plays.plot.mpr ⟨fun i=>Film.pi (U i),(((Film.legal_pi.map hI).app _sm).app hA).app plotU,
  fun i=>plays_pi (hA.legal i) (plotU.legal i) (e i)⟩
end Pi
end Slide
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable {s:Spool h}
set_option synthInstance.maxSize 2048 in
def Fed (s:Spool h) {I:NSA.Obj.{3}} {A:I→ r.sig.Wire}
  (U: ∀i,Film h (A i)):=
 ∃d,s.compiler.Fast d (fun i=>(U i).montage.zone)
set_option synthInstance.maxSize 2048 in
theorem Fed.pull {I:NSA.Obj.{3}} {A:I→ r.sig.Wire} {U: ∀i,Film h (A i)}
   (hU:Fed s U) {K:NSA.Obj.{3}} (g:K→I) (hg:IsInternal g):
   Fed s (fun k=>U (g k)):=
 let ⟨_,w⟩:=hU
 ⟨_,w.pull g hg⟩
namespace Film
set_option synthInstance.maxSize 2048 in
def gap (U V:Film h a) (t:Tune r.G r.L):=
 (U.len t-(U⊓V).len t)+(V.len t-(V⊓U).len t)
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
theorem le_gap (U V:Film h a):U.Same t V↔U.gap V t≤0:=by
 have m (U V:Film h a):(U⊓V).len t≤U.len t:=
   Film.len_mono (.of_le (by rw [montage_inf];exact inf_le_left))
 rw [Same,EqAt,incl_top,incl_top]
 unfold gap
 constructor
 · rintro ⟨_,_⟩;linarith
 · intro _;constructor<;>linarith [m U V,m V U]
end Film
section
variable {I:NSA.Obj.{3}} {P:Probe} (g:I→P) (A:P→ r.sig.Wire)
 {U V: ∀i,Film h (A (g i))}
set_option synthInstance.maxSize 2048 in
theorem Spool.Stock.fed (hU:s.Stock U) (hg:IsInternal g) (hA:Legal A):Fed s U:=
 ⟨_,hU.rush.montage g A hg _ s.cap_nonneg s.capped hA⟩
set_option synthInstance.maxSize 2048 in
theorem Fed.inf (hU:Fed s U) (hV:Fed s V) (hg:IsInternal g) (hA:Legal A):
  Fed s (fun i=>U i⊓V i):=by
 obtain ⟨d,u⟩:=hU;obtain ⟨e,v⟩:=hV
 simp only [Fed,Film.montage_inf,Sub.zone_inf]
 exact ⟨_,(u.relax (fun i=>le_max_left _ (e i))).inf g (fun p=>(h.box (A p)).wire)
  (v.relax (fun i=>le_max_right _ _)) hg
  (legal_fun fun _ _ w=>legal_wire.map (h.legal_box.map (hA.map w)))⟩
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
theorem Fed.length (hU:Fed s U) (low:Oracle.Low r.L) (hg:IsInternal g)
  (hA:Legal A):
  TwoWay (fun i=>(U i).len t):=
 let ⟨_,u⟩:=hU
 s.compiler.twoWay g A u low hg hA
theorem Fed.penalty (hU:Fed s U) (hV:Fed s V)
  (low:Oracle.Low r.L) (hg:IsInternal g) (hA:Legal A):
  Penalty (fun i=>(U i).gap (V i) t):=by
 simp only [Penalty,Film.gap,neg_add,sub_eq_add_neg,neg_neg]
 exact Reward.add (Reward.add (hU.length g A low hg hA).2
   ((hU.inf g A hV hg hA).length g A low hg hA).1)
  (Reward.add (hV.length g A low hg hA).2
   ((hV.inf g A hU hg hA).length g A low hg hA).1)
end
namespace Spool
set_option synthInstance.maxSize 2048 in
structure Shelf (s:Spool h) {P:Probe} (A:P→ r.sig.Wire) where
 T:NSA.Obj.{3}
 ne:Nonempty T
 give: ∀p,T→Film h (A p)
 stock {I:NSA.Obj.{3}} (g:I→P) (k:I→T):
  IsInternal g→IsInternal k→s.Stock (fun i=>give (g i) (k i))
 cover {I:NSA.Obj.{3}} (g:I→P) {U: ∀i,Film h (A (g i))}:
  IsInternal g→s.Stock U→
  ∃k:I→T,IsInternal k∧ ∀i,give (g i) (k i)= s.lag (U i)
namespace Shelf
variable {P:Probe} {A:P→ r.sig.Wire} (m:Shelf s A)
theorem cheap (p k):s.Cheap (m.give p k):=
 m.stock (fun _=>p) (fun _=>k) (isInternal_const ..) (isInternal_const ..)
set_option synthInstance.maxSize 2048 in
theorem get_lag (p) {V:Film h (A p)} (hV:s.Cheap V):
   ∃k,m.give p k= s.lag V:=
 let ⟨_,_,e⟩:=m.cover (fun _:Probe.solo=>p) (isInternal_const ..) hV
 ⟨_,e (std PUnit.unit)⟩
variable [Sized h t]
include m in
theorem fit (low:Oracle.Low r.L)
  (delay: ∀{x} {V:Film h x},s.Script V→(s.lag V).Same t V)
  (hA:Legal A) {U: ∀p,Film h (A p)}
  (fed:Fed s U)
  (ok: ∀p,s.Dubs t (U p)):
  ∃V: ∀p,Film h (A p),s.Stock V∧ ∀p,(V p).Same t (U p):=by
 have st:=m.stock ifst isnd first_internal second_internal
 obtain ⟨key,w⟩:=Reward.which_max (f:=fun p k=> -(m.give p k).gap (U p) t)
  m.ne ((st.fed ifst A first_internal hA).penalty ifst A
   (fed.pull ifst first_internal) low first_internal hA)
 refine ⟨_,m.stock (fun i=>i) key ⟨iid P,funext fun i=>(iid_apply i).symm⟩ (isInternal_arr key),fun p=> ?_⟩
 obtain ⟨V,hV,e⟩:=ok p
 obtain ⟨k,hk⟩:=m.get_lag p hV
 rw [Film.le_gap]
 refine (neg_le_neg_iff.mp (w p k)).trans ?_
 rw [←Film.le_gap,hk]
 exact (delay hV.script).trans e
end Shelf
end Spool
end OAI.NumberTheory.EllipticRank.Low
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤:Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
set_option synthInstance.maxSize 2048 in
theorem zoomSmall {s:Obs r.L} (t:Tune r.G r.L)
  {I:NSA.Obj} [s.q.Small I]:(t.zoom s).q.Small I:=
 inferInstanceAs (s.q.Small I)
local instance {s:Obs r.L} (v:Tune r.G r.L) {I:NSA.Obj} [s.q.Small I]:(v.zoom s).q.Small I:=zoomSmall v
open Slide
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
def Playbill.theater (p:Playbill h t):HX r.L r.sig where
 Pin:=h.seat t
 Zone:=Slide p
 repr s u:=u.repr s
 length u:=u.length
 act f:=(h.shift f).apply
 act_add:=by intros;simp
 act_id:=by intros;simp
 act_comp:=by intros;simp
 act_add_map:=by intros;dsimp only;rw [Hall.shift_add];simp
 ext:=Slide.by_top
 length_mono u v:=by
  rw [u.play.incl v.play,u.play.size,v.play.size]
  exact Film.len_mono
 detect s u v:=by
  rw [u.play.incl v.play,v.play.incl u.play,u.play.size,v.play.size]
  exact fun k=>Film.detect k s
 botZone:=Slide.bot p
 imageZone:=Slide.image
 cutZone:=Slide.ker
 prodZone:=Slide.prod
 repr_bot a s:=by ext;simp [plays_bot.watch]
 repr_image u f _ y:=by
  simp [(plays_image u.play f).watch,Hom.mem_image,u.play.watch]
 repr_cut u f _ x:=by
  simp [(plays_ker u.play f).watch,u.play.watch]
 repr_prod u v _ z:=by
  simp [(plays_prod u.play v.play).watch,u.play.watch,v.play.watch]
 rank_length u f:=by
  rw [(plays_ker u.play f).size,(plays_image u.play f).size,u.play.size]
  exact Film.rank _ _
 pinSpace s:=(h.B.pinSpace (t.zoom s)).witness
 zoneSpace:=h.filmSpace.witness
 legal_zero s:=legal_fun fun _ _ a=>HX.Obj.legal_zero.map (h.legal_box.map a)
 legal_add s:=legal_fun fun _ _ a=>HX.Obj.legal_add.map (h.legal_box.map a)
 legal_act s:=by
  refine legal_fun fun _ _ a=>plot_fun fun _ d _ b=>plot_fun fun _ e _ f=>?_
  have x:=(a.reindex d).reindex e
  have y:=b.reindex e
  exact ((Hom.legal_apply.map (h.legal_box.map x)).app (h.legal_box.map y)).app
   (((h.legal_shift.map x).app y).app f)
 legal_length:=Slide.legal_length
 legal_botZone:=Slide.legal_bot
 legal_imageZone:=Slide.legal_image
 legal_cutZone:=Slide.legal_ker
 legal_prodZone:=Slide.legal_prod
 lift_image {s I A B u f y} hA hB hu hf hy k:=by
  obtain ⟨U,hU,e⟩:=Plays.legal.mp hu
  obtain ⟨x,hx,d⟩:=Hom.lift_image (fun i=>h.shift (f i)) (fun i=>(U i).montage)
   y (fun i=>by simpa [(plays_image (e i) _).watch] using k i)
   (legal_fun fun _ _ w=>h.legal_box.map (hA.map w))
   (legal_fun fun _ _ w=>h.legal_box.map (hB.map w))
   (legal_fun fun _ _ w=>((h.legal_shift.map (hA.map w)).app (hB.map w)).app (hf.map w))
   (legal_fun fun _ _ w=>(Film.legal_montage.map (hA.map w)).app (hU.map w)) hy
  exact ⟨x,hx,fun i=>⟨((e i).watch _).mpr (d i).1,(d i).2⟩⟩
 tuple:=h.tuple
 piZone:=Slide.pi
 legal_tuple s:=by
  apply legal_fun;intro p₁ I₁ hI₁;apply plot_fun;intro P r₂ sm _sm;let I:=fun t:P=>I₁ (r₂ t);have hI:=hI₁.reindex r₂
  exact ((h.legal_tuple.map hI).app (plot_proof fun j:P=>s.small (I j))).app _sm
 legal_piZone:=Slide.legal_pi
 tuple_eval {s I} _ _ hA _ hx i:=by
  have:=s.small I
  exact h.tuple_get hA hx i
 tuple_ext {s I} _ _ hA:=by
  have:=s.small I
  exact h.joint hA
 repr_pi {s I} _ _ {A} hA {u} hu x:=by
  haveI:=Scale.Small.testable r.L I
  obtain ⟨U,hU,e⟩:=Plays.legal.mp hu
  rw [(plays_pi hA hU e).watch,h.mem_pi hA hU]
  exact forall_congr' fun i=>((e i).watch _).symm
 rplot u:= ∃U,p.Stock U∧ ∀i,Plays (U i) (u i)
end OAI.NumberTheory.EllipticRank.Low
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
namespace Shoot
variable {r:Reel} {q:Cold r.C} (s:Shoot q) {a b:r.sig.Wire}
open Filter ShelfModel Transfer Transfer.Prog GermKit
private def pr54 {n:ℕ} (i:Fin n):Fin n:=⟨if i.val=0 then n-1 else i.val-1,by split<;>omega⟩
private abbrev env54 {n:fixed ℕ} (x:HFin n):=
 push ((_:PUnit.{1})× ℕ) (fun p=>Fin p.2) (HFin n) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n) x
section
variable {n:fixed ℕ} {j:Stage} {a:Sample→ℕ} {x:HFin n} {X:∀ i,Fin (a i)}
private theorem m54 (h:Rep j n a) (u:Rep j x X):Models j (env54 x) (fun i=>⟨⟨PUnit.unit,a i⟩,X i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) u
def prev {n:fixed ℕ} (i:HFin n):HFin n:=
 Prog.read _ (fun p=>Fin p.1.2) (fun p=>pr54 p.2) (env54 i) (HFin n) (by
  obtain ⟨_,_,h⟩:=exists_rep_hy n
  obtain ⟨r,_,u⟩:=(rep_hfin h).exists_rep i
  exact fits _ _ _ _ _ _ (m54 (h.reidx r) u) (rep_hfin (h.reidx r)))
def tick {n:fixed ℕ} (i:HFin n):fixed ℝ:=
 Prog.read _ (fun _=>ℝ) (fun p=>(p.2.val:ℝ)) (env54 i) (fixed ℝ) (by
  obtain ⟨_,_,h⟩:=exists_rep_hy n
  obtain ⟨r,_,u⟩:=(rep_hfin h).exists_rep i
  exact fits _ _ _ _ _ _ (m54 (h.reidx r) u) (rep_std r.stage ℝ))
private theorem rp54 (h:Rep j n a) (u:Rep j x X):Rep j (prev x) (fun i=>pr54 (X i)):=
 rep_read ((p:(_:PUnit.{1})× ℕ)×Fin p.2) (fun p=>Fin p.1.2) (fun p=>pr54 p.2) (env54 x) (HFin n) _ _ (m54 h u)
private theorem rt54 (h:Rep j n a) (u:Rep j x X):Rep j (tick x) (fun i=>((X i).val:ℝ)):=
 rep_read ((p:(_:PUnit.{1})× ℕ)×Fin p.2) (fun _=>ℝ) (fun p=>(p.2.val:ℝ)) (env54 x) (fixed ℝ) _ _ (m54 h u)
theorem bounds (i:HFin n):0≤tick i∧tick i≤n:=by
 obtain ⟨_,_,h⟩:=exists_rep_hy n
 obtain ⟨r,A,u⟩:=(rep_hfin h).exists_rep i
 have y:=rt54 (h.reidx r) u
 exact ⟨(ple (rep_std _ (0:ℝ)) y).mpr (.of_forall fun _=>by positivity),
  (ple y (phnat (h.reidx r))).mpr (.of_forall fun k=>by exact_mod_cast (A k).isLt.le)⟩
theorem tick_prev {i:HFin n} (h:tick i≠0):tick (prev i)+1=tick i:=by
 obtain ⟨_,_,b⟩:=exists_rep_hy n
 obtain ⟨r,A,u⟩:=(rep_hfin b).exists_rep i
 have t:=b.reidx r
 have y:=rt54 t u
 have e:=(tr_not _ _ (y.eq_iff (rep_std _ (0:ℝ)))).mp h
 apply ((Lift.rep_map₂ (·+·) (rt54 t (rp54 t u)) (rep_std _ (1:ℝ))).eq_iff y).mpr
 refine e.mono fun k ne=>?_
 have p:(A k).val≠0:=by exact_mod_cast ne
 simp [pr54,p,Nat.cast_sub (show 1≤(A k).val by omega)]
private theorem bj54 (n:ℕ):Function.Bijective (@pr54 n):=by
 constructor
 · intro i j h
   apply Fin.ext
   have e:=congrArg Fin.val h
   simp only [pr54] at e
   split_ifs at e<;>omega
 · intro j
   refine ⟨⟨if j.val+1=n then 0 else j.val+1,by split<;>omega⟩,?_⟩
   apply Fin.ext
   by_cases h:j.val+1=n
   · simp [pr54,h];omega
   · simp [pr54,h]
theorem prev_bij:Function.Bijective (@prev n):=by
 obtain ⟨_,_,h⟩:=exists_rep_hy n
 have p:=rep_hfin h
 constructor
 · intro i k e
   obtain ⟨r,_,u⟩:=p.exists_rep i
   obtain ⟨s,_,v⟩:=(p.reidx r).exists_rep k
   have w:=(h.reidx r).reidx s
   apply ((u.reidx s).eq_iff v).mpr
   exact (((rp54 w (u.reidx s)).eq_iff (rp54 w v)).mp e).mono fun _ b=>(bj54 _).1 b
 · intro i
   obtain ⟨r,A,u⟩:=p.exists_rep i
   obtain ⟨x,v⟩:=(p.reidx r).exists_represented (fun j=>((bj54 _).2 (A j)).choose)
   exact ⟨x,((rp54 (h.reidx r) v).eq_iff u).mpr (.of_forall fun j=>((bj54 _).2 (A j)).choose_spec)⟩
theorem tick_zero (h:0<n):∃ i:HFin n,∀j,tick j=0↔i=j:=by
 obtain ⟨j,_,u⟩:=exists_rep_hy n
 obtain ⟨r,_,p⟩:=reindex_of_eventually ((plt (rep_std j (0:ℕ)) u).mp h)
 have b:=u.reidx r
 obtain ⟨i,v⟩:=(rep_hfin b).exists_represented (fun k=>⟨0,p k⟩)
 refine ⟨i,fun x=>?_⟩
 obtain ⟨d,Y,z⟩:=(rep_hfin b).exists_rep x
 refine ((rt54 (b.reidx d) z).eq_iff (rep_std _ (0:ℝ))).trans (Iff.trans ?_ ((v.reidx d).eq_iff z).symm)
 exact eventually_congr (.of_forall fun k=>by simp [Fin.ext_iff,eq_comm])
theorem legal_prev:Legal (@prev n):=legal_fun fun W _ u=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto n W)) u)
theorem legal_tick:Legal (@tick n):=legal_fun fun W _ u=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto n W)) u)
end
def budget (j:s.J):=s.start+16+64*tick j
set_option synthInstance.maxSize 2048 in
theorem old {i j:s.J} (h:tick i≤ tick j):s.budget i≤ s.budget j:=by
 unfold budget
 linarith
theorem pos_budget (j):0≤ s.budget j:=by
 unfold budget;linarith [s.nonneg,(bounds j).1]
set_option synthInstance.maxSize 2048 in
theorem legal_budget:Legal s.budget:=legal_fun fun _ _ x=>
 Lift.plot_map₂ (·+·) (legal_auto (s.start+16) _)
  (Lift.plot_map₂ (·*·) (legal_auto (64:fixed ℝ) _) (legal_tick.map x))
set_option synthInstance.maxSize 2048 in
theorem budget_ok (j):(Grow 2 (s.budget j) q.A):=by
 have one:Grow 2 1 q.A:=(Grow.of_abs_le (Growth.Much.abs_lt s.long).le).trans s.short
 have b:Grow 2 (tick j) q.A:=(Grow.of_abs_le (by
  rw [abs_of_nonneg (bounds j).1,abs_of_nonneg (trop_hnatCast _)]
  exact (bounds j).2)).trans s.short
 exact (s.start_ok.add ((grow_std 16).trans one)).add
  (by simpa only [one_mul,std_ofNat] using (grow_std 64).mul b)
theorem edge_fast {U:r.C.Zone r.tape.wire} (hU:Quick q.toCompiler s.start U)
  {P:Probe} {A:P→ r.sig.Wire} (hA:Legal A):
  q.Fast (fun _=>s.start+4+4) (fun p=>edge (A p) U):=
 by
 have idp:IsInternal (fun i:P=>i):=⟨iid P,funext fun x=>(iid_apply x).symm⟩
 have J:Legal (fun p=>Cable.J (A p)):=legal_fun fun _ _ w=>legal_J.map (hA.map w)
 have W:Legal (fun p (_:Cable.J (A p))=>r.tape.wire):=
  legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>(legal_auto _).plot
 have f:=q.toCompiler.fast_pi (fun i:P=>i) _ (fun _ _=>U) (fun _=>s.nonneg)
  (fun _ _ _ _=>hU.fast) idp J W
 exact f.image (fun i:P=>i) _ (fun p=>core (A p)) (fun p=>plug (A p)) idp
  (legal_fun fun T y w=>((Knobs.Coherent.legal_pi.map (J.map w)).app
    (plot_proof fun i:T=>@Sig.arity _ r.K _ ((Cable.small (A (y i))).mono r.le))).app (W.map w))
  (legal_fun fun _ _ w=>legal_core.map (hA.map w))
  (legal_fun fun _ _ w=>legal_plug.map (hA.map w))
theorem wall {P:Probe} {A:P→ r.sig.Wire} (hA:Legal A):
  Rush q.toCompiler s.budget (fun p=>(⊥:Film s.hall (A p)))∧
  Rush q.toCompiler s.budget (fun p=>(⊤:Film s.hall (A p))):=by
 have easy (j):s.start+4+4≤ s.budget j:=by
  unfold budget;linarith [(bounds j).1]
 exact ⟨fun _ g hg _ _=>((s.edge_fast s.den hA).pull g hg).relax (fun _=>easy _),
  fun _ g hg _ _=>((s.edge_fast s.num hA).pull g hg).relax (fun _=>easy _)⟩
open Classical in
set_option synthInstance.maxSize 2048 in
theorem lag_sum {f g:s.hall.J→ r.G.R} (hf:Legal f) (hg:Legal g)
   (law: ∀j,g j= if tick j=0 then 0 else f (prev j)):
   ∃k,Scale.sum g+f k= Scale.sum f:=by
 obtain ⟨i,e⟩:=tick_zero s.npos
 refine ⟨prev i,?_⟩
 have l:Legal (fun j=>if i=j then f (prev i) else 0):=Scale.legal_spike i (f (prev i))
 rw [←Scale.sum_spike i (f (prev i)),←Scale.sum_add hg l]
 refine Scale.sum_bij prev legal_prev prev_bij hf (fun j=> ?_)
 rw [law]
 by_cases h:tick j=0
 · rw [ite_eq_left h,ite_eq_left ((e j).mp h),(e j).mp h,zero_add]
 · rw [ite_eq_right h,ite_eq_right ((e j).not.mp h),add_zero]
end Shoot
end OAI.NumberTheory.EllipticRank.Low
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq Igneous
open Arena Tally
open NSA.Transfer NSA.ShelfModel Filter
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {G:Scale} {A:Arena G}
structure Instrument (E:EC.Env) (V:A.Obj) where
 note:Note E→Loss V
 legal_note:Legal note
 jingle:Note E→V.Aut×G.R
 jingleL:Legal jingle
 jingles (i):note i=Loss.owe (jingle i).1 (jingle i).2
namespace Instrument
variable {E:EC.Env} {V:A.Obj} (D:Instrument E V)
instance:Law (Instrument E V)
  ((internalSpace Dyn.{0}).hom ((Arena.Obj.Iso.space A A).prod (Space.witness (internalSpace Dyn.{0})))):=
 Law.pull jingle
instance:AllLegal (Instrument E V):=⟨fun d=>d.jingleL⟩
theorem legal_jingle:Legal (@jingle G A E V):=legal_fun fun _ _ h=>h
theorem legal_proj:Legal (@note G A E V):=by
 rw [show @note G A E V= fun d i=>Loss.owe (d.jingle i).1 (d.jingle i).2
  from funext fun d=>funext d.jingles]
 refine legal_fun fun _ _ d=>plot_fun fun I r _ i=>?_
 have w:=(d.reindex r).app i
 exact ((Loss.legal_owe.map (legal_auto V I)).app (plot_fst w)).app (plot_snd w)
def loss (μ:Mix G (Note E)):Loss V:=μ.loss D.note D.legal_note
theorem legal_loss:Legal (@loss G A E V):=by
 refine legal_fun fun _ _ d=>plot_fun fun _ r _ m=>?_
 exact ((Mix.legal_loss.map m).app (legal_proj.map (d.reindex r))).app (plot_proof _)
variable {b:(fixed ℝ)}
def band (a:Audible G b) (s:Score E):=D.loss (s.atBand a)
theorem legal_band:Legal (@band G A E V):=by
 refine legal_fun fun _ _ d=>plot_fun fun _ r _ b=>plot_fun fun _ t _ _=>plot_fun fun _ u _ s=>?_
 exact (legal_loss.map (((d.reindex r).reindex t).reindex u)).app ((Score.legal_raw.map s).app
  ((b.reindex t).reindex u))
variable (a:Audible G b)
@[simp] theorem band_zero:D.band a 0=0:=
 Mix.loss_zero D.note D.legal_note
theorem band_add (s t):D.band a (s+t)=D.band a s+D.band a t:=
 Mix.loss_add _ D.legal_note (s.atBand a) (t.atBand a)
theorem band_pedal (s:Score E) (c) (lc mc):
  D.band a (s.pedal c lc mc)= G.res (c b)•D.band a s:=
 Mix.loss_scale _ D.legal_note _ (s.atBand a) (mc a)
theorem band_scale (c) (s:Score E) (mc):
  D.band a (s.scale c mc)= G.res c•D.band a s:=
 Mix.loss_scale _ D.legal_note _ (s.atBand a) (mc.mono a.le)
theorem band_sum {I:NSA.Obj.{0}} [gS.Small I] [G.Small I]
  (s:I→Score E) (h):
  D.band a (Score.sum s h)=Loss.rsum (fun i=>D.band a (s i)):=
 Mix.loss_sum _ D.legal_note (fun i=>(s i).atBand a)
  (legal_fun fun P _ i=>(Score.legal_raw.map (h.map i)).app (legal_auto b P))
theorem band_atom (i):D.band a (.atom i)=D.note i:=Mix.loss_atom _ D.legal_note i
theorem band_sum_apply {I:NSA.Obj.{0}} [gS.Small I] [G.Small I]
  (s:I→Score E) (h) (X:V.Pt):
  D.band a (Score.sum s h) X= Scale.sum (fun i=>D.band a (s i) X):=by
 have l:Legal (fun i=>D.band a (s i)):=legal_fun fun P _ i=>
  (legal_loss.map (legal_auto D P)).app ((Score.legal_raw.map (h.map i)).app (legal_auto b P))
 rw [band_sum,Loss.rsum_apply l]
open Classical
theorem band_dual (u):
  D.band a (dual u)=
   D.note (probeNote u (std false))+D.note (probeNote u (std true)):=by
 rw [dual,band_add,band_atom,band_atom]
theorem band_partChord (u q i):
   D.band a (partChord u q i)=
    if EmitAt E q b (hval i) then D.band a (dual (octave E (hval i)•u))
    else 0:=by
 rw [partChord,band_pedal];split
 · apply Loss.ext;intro X;rw [Loss.smul_apply,Scale.res_one,max_eq_left zero_le_one,one_mul]
 · apply Loss.ext;intro X;rw [Loss.smul_apply,Scale.res_zero,max_self,zero_mul,Loss.zero_apply]
theorem band_chord [G.Small (Rung E)] (u q hq):
  D.band a (chord u q hq)=
   G.res ((4*octaveTotal E q b)⁻¹)•
    Loss.rsum (fun i=>D.band a (partChord u q i)):=by
 rw [chord,band_pedal,band_sum]
theorem band_chord_apply [G.Small (Rung E)] (u q hq) (X):
  D.band a (chord u q hq) X=
   G.res ((4*octaveTotal E q b)⁻¹)*
    Scale.sum (fun i=>D.band a (partChord u q i) X):=by
 have:0≤ G.res ((4*octaveTotal E q b)⁻¹):=by
  rw [←G.res_zero,Scale.res_le_iff G.mod_zero (volume_mod hq a)]
  exact AlmostLE.of_le (inv_nonneg.mpr (mul_nonneg (by norm_num)
   (((sq_nonneg _).trans hq).trans (octaveTotal_ge E ((sq_nonneg _).trans hq) b))))
 have l:Legal (fun i=>D.band a (partChord u q i)):=by
  have e:=(legal_partChord.app (legal_all u)).app (legal_all q)
  exact legal_fun fun P _ i=>(legal_loss.map (legal_auto D P)).app
   ((Score.legal_raw.map (e.map i)).app (legal_auto b P))
 rw [band_chord,Loss.smul_apply,max_eq_left this,Loss.rsum_apply l]
theorem band_pen [G.Small Col] [G.Small Check] (r):
  D.band a (pen E r)=
   G.res (Q 1100)•Loss.rsum (fun i=>Loss.rsum
    (fun j=>D.note (tiltNote (peg E r i) j))):=by
 simp only [pen,band_scale,band_sum,band_atom]
variable {A:Arena topS} {V:A.Obj} (D:Instrument E V)
abbrev dense:=D.band (topAudible 0)
theorem dense_chord (u q hq) (qp:Literal E q):
   D.dense (chord u q hq)=
    topS.res ((4*q)⁻¹)•D.dense (dual u):=by
 rw [dense,band_chord,octaveTotal_dense E qp]
 congr 1
 convert Loss.rsum_spike (rungZero E) (D.dense (dual u)) using 1
 congr 1
 funext i
 rw [band_partChord,qp.emit,
   show hval i=0↔rungZero E= i by
    rw [eq_comm (a:=rungZero E),←val_rungZero E]
    obtain ⟨j,n,hn⟩:=exists_rep_hy (depthN E+1)
    obtain ⟨r,s,hs⟩:=(rep_hfin hn).exists_rep i
    obtain ⟨t,b,hb⟩:=((rep_hfin hn).reidx r).exists_rep (rungZero E)
    have d:=(hn.reidx r).reidx t
    exact Iff.trans ((rep_hval d (hs.reidx t)).eq_iff (rep_hval d hb))
     ((Filter.eventually_congr (Eventually.of_forall fun _=>Fin.ext_iff.symm)).trans
      ((hs.reidx t).eq_iff hb).symm)]
 split
 · subst i
   rw [val_rungZero,octave_zero,show (1:(fixed ℕ))•u=u by
    refine (ask (ad (ad (ad sx rack) (job E)) u) _).use ?_
    rintro ⟨_,u⟩
    exact one_nsmul u]
 · rfl
end Instrument
end OAI.NumberTheory.RankCircuits.Harp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq Igneous
open EC NSA.Transfer NSA.ShelfModel Filter
variable {E:Env}
def SingleRow (r:Row) (i:Note E):Prop:=
 ∃v:Cols,ifst i=oneRow E r v
namespace Score
def Range (s:Score E) (b:(fixed ℝ)) (P:Note E→Prop):Prop:=
 ∀i∈HMeasure.supp (s.raw b),P i
def Uses (s:Score E) (P:Note E→Prop):Prop:=
 ∀b,s.Range b P
namespace Range
variable {b:(fixed ℝ)} {P Q:Note E→Prop} {s t:Score E}
theorem mono (h:s.Range b P) (m: ∀i,P i→Q i):s.Range b Q:=
 fun i hi=>m i (h i hi)
theorem zero:(0:Score E).Range b P:=by
 intro i hi;change _∈HMeasure.supp 0 at hi;rw [HMeasure.supp_zero] at hi
 obtain ⟨_,_,a⟩:=exists_rep_hy (Note E)
 obtain ⟨r,_,k⟩:=a.exists_rep i
 have d:=a.reidx r
 exact False.elim <| ((tr_not _ _ (HFinset.rep_mem d (HFinset.rep_emptySet d) k)).mpr
  (Eventually.of_forall fun _=>Finset.notMem_empty _)) hi
theorem add (h:s.Range b P) (g:t.Range b P):(s+t).Range b P:=by
 intro i hi;change _∈HMeasure.supp (_+_) at hi;rw [HMeasure.supp_add] at hi
 have hu (U W:HFinset (Note E)):i∈U∪W→i∈U∨i∈W:=by
  exact HFinset.mem_union.mp
 exact (hu _ _ hi).elim (h i) (g i)
theorem atom {i} (hi:P i):(atom i).Range b P:=by
 intro j hj;change _∈HMeasure.supp (HMeasure.dirac _) at hj
 rw [HMeasure.supp_dirac,HFinset.mem_singleton] at hj;exact hj.symm ▸ hi
theorem pedal (c) (lc mc) (h:s.Range b P):(s.pedal c lc mc).Range b P:=
 fun i hi=>h i (HMeasure.supp_scale (c b) (s.raw b) hi)
theorem pedal' (c) (lc mc) (h:c b≠0→s.Range b P):(s.pedal c lc mc).Range b P:=by
 by_cases z:c b=0
 · intro i hi
   change _∈HMeasure.supp (HMeasure.scale (c b) (s.raw b)) at hi
   rw [z,HMeasure.mem_supp] at hi
   generalize s.raw b= μ at hi
   exfalso
   obtain ⟨j,X,a⟩:=exists_rep_hy (Note E)
   obtain ⟨r,M,w⟩:=(rep_hMeasure a).exists_rep μ
   obtain ⟨s,K,e⟩:=(a.reidx r).exists_rep i
   have d:=(a.reidx r).reidx s
   have k:=(plt (pz _) (HMeasure.rep_weight d (HMeasure.repScale d (pz _) (w.reidx s)) e)).mp hi
   obtain ⟨q,hq⟩:=k.exists
   change 0< max 0 0*(M (s q)).weight (K q) at hq
   simp at hq
 exact Range.pedal _ _ _ (h z)
theorem scale (c mc) (h:s.Range b P):(s.scale c mc).Range b P:=
 Range.pedal _ _ _ h
theorem sum {I:Obj.{0}} [gS.Small I] (u:I→Score E) (l) (h: ∀i,(u i).Range b P):
  (sum u l).Range b P:=by
 intro k hk
 let:=gS.small_hFinite I
 haveI:=Scale.Small.testable gS I
 obtain ⟨i,hi⟩:=(HMeasure.supp_sum (μ:=fun i=>(u i).raw b)
  (legal_fun fun P _ v=>(legal_raw.map (l.map v)).app (legal_auto b P))).mp hk
 exact h i _ hi
theorem chord (u q hq)
  (h: ∀i:Rung E,EmitAt E q b (hval i)→ ∀z,
   P (probeNote (octave E (hval i)•u) z)):
  (chord u q hq).Range b P:=by
 unfold Harp.chord
 refine Range.pedal _ _ _ (Range.sum _ _ fun i=> ?_)
 unfold partChord
 refine Range.pedal' _ _ _ fun ne=> ?_
 have e:EmitAt E q b (hval i):=by
  by_contra n;exact ne (ite_eq_right n)
 exact Range.add (Range.atom (h i e _)) (Range.atom (h i e _))
theorem pen (r) (h: ∀i l,P (tiltNote (peg E r i) l)):
  (pen E r).Range b P:=
 Range.scale _ _ (Range.sum _ _ fun i=>Range.sum _ _ fun l=>Range.atom (h i l))
end Range
namespace Uses
variable {P Q:Note E→Prop} {s t:Score E}
theorem mono (h:s.Uses P) (m: ∀i,P i→Q i):s.Uses Q:=fun b=>(h b).mono m
theorem zero:(0:Score E).Uses P:=fun _=>Range.zero
theorem add (h:s.Uses P) (g:t.Uses P):(s+t).Uses P:=fun b=>(h b).add (g b)
theorem scale (c mc) (h:s.Uses P):(s.scale c mc).Uses P:=fun b=>(h b).scale _ _
theorem sum {I:Obj.{0}} [gS.Small I] (u:I→Score E) (l) (h: ∀i,(u i).Uses P):
 (sum u l).Uses P:=fun b=>Range.sum _ _ fun i=>h i b
end Uses
end Score
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev he34 (E:Env):=ad (ad sx rack) (job E)
private lemma firstP34 (u:Rod E) (b:Hy Bool):ifst (probeNote u b)=u:=by
 exact (ask (ad (ad (ad (he34 E) tiltLen) u) b) _).use fun _=>rfl
private lemma firstT34 (u:Rod E) (b:Check):ifst (tiltNote u b)=u:=by
 exact (ask (ad (ad (ad (he34 E) tiltLen) u) b) _).use fun _=>rfl
private lemma row34 {E:Env} (R:Rack) (J:EC.Job E) (r:R.Row) (v:R.Cols) (k:ℕ):
  Rack.oneRow (j:=J) r (k•v)=k•Rack.oneRow (j:=J) r v:=by
 funext x
 change Rack.oneRow r (k•v) x=k•Rack.oneRow r v x
 rw [Rack.oneRow_apply,Rack.oneRow_apply]
 simp only [Pi.smul_apply,smul_assoc,Finset.smul_sum]
set_option maxHeartbeats 650000 in
theorem oneRow_nsmul (r v) (k:(fixed ℕ)):
  oneRow E r (k•v)=k•oneRow E r v:=by
 refine (ask (ad (ad (ad (he34 E) r) v) k) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,rk⟩,je⟩,r⟩,v⟩,k⟩
 exact row34 rk je r v k
open Score
variable (E:Env) (r:Row) (t:(fixed ℝ))
theorem uses_stem (s):(stem E r t s).Uses (SingleRow r):=by
 intro b
 unfold stem
 refine Range.chord _ _ _ fun i _ z=>⟨octave E (hval i)•Stencil.vec s, ?_⟩
 rw [firstP34,oneRow_nsmul]
 rfl
theorem uses_axial (x):(axial E r t x).Uses (SingleRow r):=
 uses_stem E r t _
theorem uses_pen:(pen E r).Uses (SingleRow r):=by
 intro b
 refine Range.pen r fun i l=>⟨Stencil.vec (Stencil.axis i), ?_⟩
 change _= Stencil.rod E r (Stencil.axis i)
 rw [firstT34,Stencil.axis_rod]
theorem uses_bank:(bank E r t).Uses (SingleRow r):=
 Uses.sum _ _ fun _=>uses_stem E r t _
theorem uses_j:(j E r t).Uses (SingleRow r):=
 Uses.scale _ _ (Uses.add (Uses.scale _ _ (uses_bank E r t))
  (Uses.sum _ _ fun _=>uses_stem E r t _))
theorem uses_ign:(ign E r t).Uses (SingleRow r):=
 Uses.add (uses_j E r t) (uses_pen E r)
theorem uses_proxy:(proxy E r t).Uses (SingleRow r):=
 Uses.add (Uses.scale _ _ (uses_bank E r t)) (uses_pen E r)
theorem uses_flash (k):(flash E r t k).Uses (SingleRow r):=
 Uses.add (Uses.add (uses_axial E r t _) (Uses.scale _ _ (uses_j E r t))) (uses_pen E r)
end OAI.NumberTheory.RankCircuits.Harp
end
end
end
