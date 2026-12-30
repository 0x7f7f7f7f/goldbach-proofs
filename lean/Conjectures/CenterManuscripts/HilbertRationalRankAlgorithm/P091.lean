import Conjectures.Bsd.ClosureApexGateW28Reserve.AGLock
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P087
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P090
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
variable {s:AlphabetH} {a b:Target s}
variable {I:NSA.Obj}
open Classical
def Key.mk (k:Tag s) (t:(fixed ℝ)) (i:Store s):Key s:=(by refine (im (ad (ad (ad (ad start s) k) t) i) _).pick ?_;exact (λρ=>{ tag:=ρ.1.1.2,time:=ρ.1.2,store:=ρ.2 }))
namespace Expr
def support (x:Expr a):HFinset (keys s):=(by refine (im (ad (ad (ad start s) a) x) _).pick ?_;exact (λρ=>DFinsupp.support ρ.2))
abbrev concreteSumR {J:Type*} {s:Alphabet} {a:s.Target}
  (t:Finset J) (x:J->s.Expr a):s.Expr a :=
 ∑ i∈t,x i
def sum (t:HFinset I) (x:(Arr I (exprs a))):Expr a :=
 (by refine (im (ad (ad (ad (ad (ad start I) s) a) t) x) _).pick ?_;exact (λρ=>concreteSumR (s:=ρ.1.1.1.2) (a:=ρ.1.1.2) ρ.1.2 ρ.2))
@[simp] theorem mem_support {j:Key s} {x:Expr a} :
  j∈x.support↔x.row j.tag j.time j.store≠0:=by
 (refine (ask (ad (ad (ad (ad start s) a) x) j) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,a⟩,x⟩,j⟩);exact DFinsupp.mem_support_toFun x j
@[simp] theorem support_zero:(0:Expr a).support = ⊥ := by (refine (ask (ad (ad start s) a) _).use ?_;rintro ⟨⟨_,s⟩,a⟩);simp
variable (x y:Expr a)
lemma support_neg:(-x).support=x.support:=by (refine (ask (ad (ad (ad start s) a) x) _).use ?_;rintro ⟨⟨⟨_,s⟩,a⟩,x⟩);simp
lemma support_add:(x+y).support<=x.support⊔y.support:=by
 (refine (ask (ad (ad (ad (ad start s) a) x) y) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,a⟩,x⟩,y⟩);exact DFinsupp.support_add
lemma support_map (w:WireMap a b):(w.map x).support<=x.support:=by
 intro j h;apply mem_support.mpr
 rw [mem_support,row_map] at h
 intro e;rw [e,WireMap.mapCoef_zero] at h;exact h rfl
lemma support_cut (U:Region s) :
  ((OAI.NumberTheory.EllipticRank.Engine.Op.act (cut U) x)).support<=x.support:=by
 intro j h
 rw [mem_support,row_cut] at h
 split at h
 · exact mem_support.mpr h
 · exact (h rfl).elim
variable (f:Socket s) (d:(fixed ℝ))
private lemma keyLiftR {i:Key s} (h:i.store∈f.range) :
  ∃ j:Key s,j.rename f d=i:=by
 revert h
 refine (askInter (adB1 (adB1 (adB1 (adB1 start s) f) d) i) _).use ?_
 try dsimp only [askInter,imB1,im]
 rintro ⟨⟨⟨⟨_,s⟩,f⟩,d⟩,i⟩ h
 exact Alphabet.Key.mem_range f d i h
lemma mem_post {i:Key s} :
   i∈((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).support ↔ ∃ j:Key s,j∈x.support/\j.rename f d=i:=by
 have e (j:Key s) :
    j.rename f d∈(Op.act (post f d) x).support↔j∈x.support:=by
   simp only [mem_support,Key.time_rename,Key.store_rename,row_post_at]
   exact iff_of_eq (congrArg (λk:Tag s=>x.row k j.time j.store≠0) (Key.tag_rename f d j))
 constructor
 · intro h
   have r:i.store∈f.range:=by
    by_contra b
    exact (mem_support.mp h) (x.row_post_off _ _ _ f d b)
   obtain ⟨j,rfl⟩:=keyLiftR f d r
   exact ⟨j,(e j).mp h,rfl⟩
 · rintro ⟨j,h,rfl⟩;exact (e j).mpr h
lemma mem_peek {i:Key s} :
  i∈((OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) x)).support↔i.rename f 0∈x.support:=by
 simp only [mem_support,Key.time_rename,Key.store_rename,row_peek,add_zero]
 exact iff_of_eq (congrArg (λk:Tag s=>x.row k i.time (f i.store)≠0) (Key.tag_rename f 0 i).symm)
private lemma keyCardR (u v:HFinset (keys s))
  (hh:∀ i:Key s,i∈u -> ∃ j:Key s,j∈v/\i=j.rename f d) :
  HFinset.card u<=HFinset.card v:=by
 revert hh
 refine (askInter (adB1 (adB1 (adB1 (adB1 (adB1 start s) f) d) u) v) _).use ?_
 try dsimp only [askInter,imB1,im]
 rintro ⟨⟨⟨⟨⟨_,s⟩,f⟩,d⟩,u⟩,v⟩ h
 apply le_trans _ (Finset.card_image_le (f:=Alphabet.Key.rename f d))
 refine Finset.card_le_card λi m=>Finset.mem_image.mpr ?_
 obtain ⟨j,hj,e⟩:=h i m
 exact ⟨j,hj,e.symm⟩
private lemma keyInvCardR (u v:HFinset (keys s))
  (hh:∀ i:Key s,i∈u->i.rename f 0∈v) :
  HFinset.card u<=HFinset.card v:=by
 revert hh
 refine (askInter (adB1 (adB1 (adB1 (adB1 start s) f) u) v) _).use ?_
 try dsimp only [askInter,imB1,im]
 rintro ⟨⟨⟨⟨_,s⟩,f⟩,u⟩,v⟩ h
 exact Finset.card_le_card_of_injOn (Alphabet.Key.rename f 0)
  (λ{i}=>h i) (Alphabet.Key.rename_inj _ _).injOn
lemma card_post :
  HFinset.card ((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).support<=HFinset.card x.support:=by
 refine keyCardR f d _ _ λi m => ?_
 obtain ⟨j,hj,e⟩:=(mem_post x f d).mp m
 exact ⟨j,hj,e.symm⟩
lemma card_peek :
  HFinset.card ((OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) x)).support<=HFinset.card x.support:=by
 exact keyInvCardR f _ _ λ _=>(mem_peek x f).mp
section
variable (S:HFinset I) (z:(Arr I (exprs a)))
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny
private lemma esuppR {Γ:Type*} {C:Context Γ}
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B)
  {a:Target s} {A:∀ t,(B t).Target} (ha:Val C a A)
  {x:Expr a} {X:∀ t,(B t).Expr (A t)} (hx:Val C x X) :
  Val C (support x) (λt=>DFinsupp.support (X t)) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm zk (hs.get h)) (ha.get h)) (hx.get h))⟩
private lemma typeIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
  {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A) :
  Val ctx (exprs a) (λl=>(S l).Expr (A l)) :=
 ⟨λh=>rep_readType _ _ _ _ (zm (zm zk (hs.get h)) (ha.get h))⟩
private lemma ievIR {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {X:NSA.Obj} {Y:Γ->Type _} (hx:Val C X Y)
  {f:Arr I X} {F:∀ t,J t->Y t} (hf:Val C f F)
  {i:I} {j:∀ t,J t} (h:Val C i j) :
  Val C (ieval f i) (a:=Y) (λt=>F t (j t)) :=
 ⟨λg=>rep_ieval (hi.get g) (hx.get g) (hf.get g) (h.get g)⟩
private lemma esumR {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B)
  {a:Target s} {A:∀ t,(B t).Target} (ha:Val C a A)
  {S:HFinset I} {T:∀ t,Finset (J t)} (hp:Val C S T)
  {z:Arr I (exprs a)} {Z:∀ t,J t->(B t).Expr (A t)} (hz:Val C z Z) :
  Val C (sum S z) (λt=>concreteSumR (s:=B t) (a:=A t) (T t) (Z t)) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm (zm zk (hi.get h)) (hs.get h)) (ha.get h)) (hp.get h)) (hz.get h))⟩
private lemma memIR {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {S:HFinset I} {T:∀ t,Finset (J t)} (hS:Val C S T)
  {i:I} {j:∀ t,J t} (h:Val C i j) :
  Rel C (i∈S) (λt=>j t∈T t) :=
 ⟨λg=>HFinset.rep_mem (hi.get g) (hS.get g) (h.get g)⟩
private lemma keysIR {Γ:Type*} {C:Context Γ}
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B) :
  Val C (keys s) (λt=>(B t).Key) :=
 ⟨λh=>rep_readType _ _ _ _ (zm zk (hs.get h))⟩
private lemma fkeysIR {Γ:Type*} {C:Context Γ}
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B) :
  Val C (HFinset (keys s)) (λt=>Finset (B t).Key) :=
 ⟨λh=>rep_hFinset ((keysIR hs).get h)⟩
private lemma spliceIR {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:NSA.Obj} {A:Γ->Type _} {B:Γ->Type _} (hi:Val C I A) (hj:Val C J B)
  {S:HFinset I} {T:∀ t,Finset (A t)} (hp:Val C S T)
  {z:Arr I (HFinset J)} {Z:∀ t,A t->Finset (B t)} (hz:Val C z Z) :
  Val C (splice S z) (λt=>(T t).biUnion (Z t)) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm zk (hi.get h)) (hj.get h)) (hp.get h)) (hz.get h))⟩
lemma support_sum :
  (sum S z).support <= splice S (opack λi=>support (z i)):=by
 (refine (askInter (adB1 (adB1 (adB1 (adB1 (adB1 start s) a) I) S) z) _ ⟨_,by
  apply everyV
  case h=>apply keysIR;exact prev (prev here2)
  intro
  apply impV
  apply memIR
  apply keysIR
  exact prev (prev (prev here2))
  apply esuppR
  exact prev (prev (prev here2))
  exact prev (prev here2)
  apply esumR
  exact prev here2
  exact prev (prev (prev here2))
  exact prev (prev here2)
  exact here2
  exact here1
  exact here
  apply memIR
  apply keysIR
  exact prev (prev (prev here2))
  apply spliceIR
  exact prev here2
  apply keysIR
  exact prev (prev (prev here2))
  exact here2
  apply packInterD
  case hi=>exact prev here2
  apply fkeysIR
  exact prev (prev (prev here2))
  intro
  apply esuppR
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))
  apply ievIR
  exact prev (prev here2)
  apply typeIR
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))
  exact here2
  exact here
  rfl
  rfl
  exact here⟩).use ?_;try dsimp only [askInter,imB1,im];rintro ⟨⟨⟨⟨⟨_,s⟩,a⟩,I⟩,S⟩,z⟩);intro k
 contrapose!
 simp only [DFinsupp.mem_support_toFun,Finset.mem_biUnion,DFinsupp.finsetSum_apply,
  not_exists,not_and,Decidable.not_not]
 intro h
 exact Finset.sum_eq_zero h
end
end Expr
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
private lemma sumPlateArr {Γ:Type*} {C:Context Γ} {I:NSA.Obj} {A:NSA.Obj} {i:Γ->Type _} {a:Γ->Type _}
  (h:Val C I i) (v:Val C A a):Val C (NSA.Arr I A) (λt=>i t->a t) :=
 ⟨λs=>NSA.rep_arr (h.get s) (v.get s)⟩
private lemma sumPlateCoef {Γ:Type*} {C:Context Γ}
  {s:AlphabetH} {S:Γ->Alphabet} (hs:Val C s S)
  {k:Tag s} {K:∀ l,(S l).Tag} (hk:Val C k K)
  {a:Target s} {A:∀ l,(S l).Target} (ha:Val C a A) :
  Val C (coefs k a) (λl=>(S l).Coef (K l) (A l)) :=
 ⟨λh=>Transfer.Prog.rep_readType _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _ Transfer.Prog.models_empty (hs.get h)) (hk.get h)) (ha.get h))⟩
def Coef.sum {k:Tag s} (S:HFinset I) (z:Arr I (coefs k a)):Coef k a :=
 (by
  refine (im (extend (extend (extend (extend (extend (extend start I constV) s constV)
   k (typeV (pushV emptyV here))) a (typeV (pushV emptyV here1))) S (typeV (pushV emptyV (prev here2))))
   z (by apply sumPlateArr;exact prev (prev here2);apply sumPlateCoef;exact prev here2;exact here2;exact here1)) _
   ⟨_,by apply sumPlateCoef;exact prev (prev here2);exact prev here2;exact here2⟩).pick ?_
  intro ρ
  change ρ.1.1.1.1.2.Coef ρ.1.1.1.2 ρ.1.1.2
  exact ∑ i∈ρ.1.2,ρ.2 i)
end
namespace Expr
variable (S:HFinset I) (z:(Arr I (exprs a)))
open NSA.Transfer NSA.Transfer.Prog OAI.NumberTheory.RankCircuits.NSA.Tiny
private lemma tTagIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
  Val ctx (tags s) (λl=>(S l).Tag) :=
 ⟨λh=>rep_readType _ _ _ _ (zm zk (hs.get h))⟩
private lemma tStoreIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
  Val ctx (stores s) (λl=>(S l).Store) :=
 ⟨λh=>rep_readType _ _ _ _ (zm zk (hs.get h))⟩
private lemma tTargetIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
  Val ctx (targets s) (λl=>(S l).Target) :=
 ⟨λh=>rep_readType _ _ _ _ (zm zk (hs.get h))⟩
private lemma tMapsIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
  {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
  {b:Target s} {B:∀ l:Γ,(S l).Target} (hb:Val ctx b B) :
  Val ctx (maps a b) (λl=>(S l).WireMap (A l) (B l)) :=
 ⟨λh=>rep_readType _ _ _ _ (zm (zm (zm zk (hs.get h)) (ha.get h)) (hb.get h))⟩
private lemma csumR {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B)
  {k:Tag s} {K:∀ t,(B t).Tag} (hk:Val C k K)
  {a:Target s} {A:∀ t,(B t).Target} (ha:Val C a A)
  {S:HFinset I} {T:∀ t,Finset (J t)} (hp:Val C S T)
  {z:Arr I (coefs k a)} {Z:∀ t,J t->(B t).Coef (K t) (A t)} (hy:Val C z Z) :
  Val C (Coef.sum S z) (a:=λt=>(B t).Coef (K t) (A t)) (λt => ∑ i∈T t,Z t i) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm (zm (zm zk (hi.get h)) (hs.get h)) (hk.get h)) (ha.get h)) (hp.get h)) (hy.get h))⟩
private lemma rowIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
  {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
  {x:Expr a} {X:∀ l:Γ,(S l).Expr (A l)} (hx:Val ctx x X)
  {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
  {t:fixed ℝ} {T:∀ l:Γ,ℝ} (ht:Val ctx t T)
  {i:Store s} {I:∀ l:Γ,(S l).Store} (hi:Val ctx i I) :
  Val ctx (x.row k t i) (a:=λl=>(S l).Coef (K l) (A l)) (λl=>X l ⟨K l,T l,I l⟩) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm (zm (zm zk (hs.get h)) (ha.get h)) (hx.get h)) (hk.get h)) (ht.get h)) (hi.get h))⟩
private lemma mapIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
  {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
  {b:Target s} {B:∀ l:Γ,(S l).Target} (hb:Val ctx b B)
  {w:WireMap a b} {W:∀ l:Γ,(S l).WireMap (A l) (B l)} (hw:Val ctx w W)
  {x:Expr a} {X:∀ l:Γ,(S l).Expr (A l)} (hx:Val ctx x X) :
  Val ctx (w.map x) (λl=>Alphabet.Expr.map (W l) (X l)) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm (zm zk (hs.get h)) (ha.get h)) (hb.get h)) (hw.get h)) (hx.get h))⟩
private lemma zeroIR {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
  {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
  {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A) :
  Val ctx ((0:Coef k a)) (λl=>(0:(S l).Coef (K l) (A l))) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm zk (hs.get h)) (hk.get h)) (ha.get h))⟩
lemma row_sum (k:Tag s) (t:(fixed ℝ)) (i:Store s) :
  (sum S z).row k t i=Coef.sum S (opack λj=>row (z j) k t i):=by
 refine (ask (extend (extend (extend (extend (extend (extend (extend (extend start s constV) k (tTagIR here)) a (tTargetIR here1)) I constV)
  S (typeV (pushV emptyV here)))
  z (by apply sumPlateArr;exact here1;apply typeIR;exact prev (prev here2);exact here2))
  t constV) i (tStoreIR (prev (prev (prev (prev here2)))))) _ ⟨_,by
  apply eqV
  apply rowIR
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev here2))
  apply esumR
  exact prev (prev here2)
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev here2))
  exact prev here2
  exact here2
  exact prev (prev (prev (prev here2)))
  exact here1
  exact here
  apply csumR
  exact prev (prev here2)
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))
  exact prev here2
  apply packInterD
  case hi=>exact prev (prev here2)
  apply sumPlateCoef
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))
  intro
  apply rowIR
  exact prev (prev (prev (prev (prev (prev here2)))))
  exact prev (prev (prev (prev here2)))
  apply ievIR
  exact prev (prev (prev here2))
  apply typeIR
  exact prev (prev (prev (prev (prev (prev here2)))))
  exact prev (prev (prev (prev here2)))
  exact prev here2
  exact here
  exact prev (prev (prev (prev (prev here2))))
  exact here2
  exact here1
  all_goals rfl⟩).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,I⟩,S⟩,z⟩,t⟩,i⟩
 exact DFinsupp.finsetSum_apply ..
private alias rankMapSumInter:=map_sum
lemma map_sum (w:WireMap a b) :
  w.map (sum S z)=sum S (opack λi=>w.map (z i)):=by
 refine (ask (extend (extend (extend (extend (extend (extend (extend start s constV) b (tTargetIR here)) a (tTargetIR here1))
  w (by apply tMapsIR;exact here2;exact here;exact here1)) I constV)
  S (typeV (pushV emptyV here)))
  z (by apply sumPlateArr;exact here1;apply typeIR;exact prev (prev (prev here2));exact prev here2)) _ ⟨_,by
  apply eqV
  apply mapIR
  exact prev (prev (prev (prev here2)))
  exact prev (prev here2)
  exact prev (prev (prev here2))
  exact prev here2
  apply esumR
  exact here2
  exact prev (prev (prev (prev here2)))
  exact prev (prev here2)
  exact here1
  exact here
  apply esumR
  exact here2
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))
  exact here1
  apply packInterD
  case hi=>exact here2
  apply typeIR
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))
  intro
  apply mapIR
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev here2))
  exact prev (prev (prev (prev here2)))
  exact prev (prev here2)
  apply ievIR
  exact prev here2
  apply typeIR
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev here2))
  exact here1
  exact here
  all_goals rfl⟩).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,s⟩,b⟩,a⟩,w⟩,I⟩,S⟩,z⟩
 exact rankMapSumInter ..
lemma on_sum {U:Region s} (h:∀ i∈S,On (z i) U) :
  (sum S z).On U:=by
 intro k t i m
 have hh:∀ j∈S,row (z j) k t i=0:=λj hj=>h j hj k t i m
 revert hh
 refine (ask (extend (extend (extend (extend (extend (extend (extend (extend start s constV) k (tTagIR here)) a (tTargetIR here1)) I constV)
  S (typeV (pushV emptyV here)))
  z (by apply sumPlateArr;exact here1;apply typeIR;exact prev (prev here2);exact here2))
  t constV) i (tStoreIR (prev (prev (prev (prev here2)))))) _ ⟨_,by
  apply impV
  apply everyV
  case h=>exact prev (prev here2)
  intro
  apply impV
  apply memIR
  exact prev (prev (prev here2))
  exact prev (prev here2)
  exact here
  apply eqV
  apply rowIR
  exact prev (prev (prev (prev (prev (prev here2)))))
  exact prev (prev (prev (prev here2)))
  apply ievIR
  exact prev (prev (prev here2))
  apply typeIR
  exact prev (prev (prev (prev (prev (prev here2)))))
  exact prev (prev (prev (prev here2)))
  exact prev here2
  exact here
  exact prev (prev (prev (prev (prev here2))))
  exact here2
  exact here1
  apply zeroIR
  exact prev (prev (prev (prev (prev (prev here2)))))
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev (prev here2)))
  apply eqV
  apply rowIR
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev here2))
  apply esumR
  exact prev (prev here2)
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev here2))
  exact prev here2
  exact here2
  exact prev (prev (prev (prev here2)))
  exact here1
  exact here
  apply zeroIR
  exact prev (prev (prev (prev (prev here2))))
  exact prev (prev (prev (prev here2)))
  exact prev (prev (prev here2))⟩).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,I⟩,S⟩,z⟩,t⟩,i⟩ h
 change (∑ j∈S,z j) ⟨k,t,i⟩=0
 rw [DFinsupp.finsetSum_apply]
 exact Finset.sum_eq_zero h
end Expr
end Engine
end OAI.NumberTheory.EllipticRank
end
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.XTR.Lab.Ray
open NSA Growth HX.Obj HX Lab
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
lemma tail2_nonneg (X Y:E.Ray) (a):0<=X.tail2 Y a:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),0<=Flag.tail (X.val w) (Y.val w) a^2 from (by exact Stat.le (@stat_zero G κ C E) (@stat_tail2 G κ C E X Y a) (id q0)));intro;exact sq_nonneg _
lemma tail2_add (X Y:E.Ray) (a:(fixed ℝ)) (m:G.Mod a) :
  (X+Y).tail2 X (G.res' a m)=Y.tail2 0 (G.res' a m):=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.tail (X.val w+Y.val w) (X.val w) (Scale.res' G a m)^2=Flag.tail (Y.val w) 0 (Scale.res' G a m)^2 from (by exact Stat.same (@stat_tail2 G κ C E (X+Y) X (Scale.res' G a m)) (@stat_tail2 G κ C E Y 0 (Scale.res' G a m)) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->max (x+y+a - x) 0^2=max (y+a - 0) 0^2 from (by let q1:=stageOf (X.val w) (Y.val w);have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) q1;have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) q1;have q4:=Stage.Eval.tail (Stage.Eval.add q2 q3) q2 (Stage.scalar_rep _ m);have q5 := @Stage.Eval.zero G κ C (E.V w) (X.val w) (Y.val w) q1;have q6:=Stage.eq q4 (Stage.Eval.tail q3 q5 (Stage.scalar_rep _ m));exact Stage.finish _ q6 q0))
 intros;congr 2;ring
lemma tail_diff (X Y Z W:E.Ray) (a) :
  (X.tail2 Y a - Z.tail2 W a)^2 ≤
   (2*(X.tail2 Y a+Z.tail2 W a))*(2*(X.d2 Z+Y.d2 W)):=by
 apply cs_of_quad;intro t
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),2*t*(Flag.tail (X.val w) (Y.val w) a^2 - Flag.tail (Z.val w) (W.val w) a^2)<=t*t*(2*(Flag.tail (X.val w) (Y.val w) a^2+Flag.tail (Z.val w) (W.val w) a^2))+2*(Flag.d (X.val w) (Z.val w)^2+Flag.d (Y.val w) (W.val w)^2) from (by have q2:=Stat.mul (@Stat.add G κ C E _ _ _ _ (@stat_tail2 G κ C E X Y a) (@stat_tail2 G κ C E Z W a)) 2;have q3:=Stat.mul (@Stat.add G κ C E _ _ _ _ (@stat_d2 G κ C E X Z) (@stat_d2 G κ C E Y W)) 2;exact Stat.le (@Stat.mul G κ C E _ _ (@Stat.sub G κ C E _ _ _ _ (@stat_tail2 G κ C E X Y a) (@stat_tail2 G κ C E Z W a)) _) (Stat.add (Stat.mul q2 (t*t)) q3) (id q0)));intro i
 have h : |(X i).tail (Y i) a - (Z i).tail (W i) a| <= (X i).d (Z i)+(Y i).d (W i) :=
  (X i).finePt.abs_tail_sub ..
 generalize (X i).tail (Y i) a=x at *
 generalize (Z i).tail (W i) a=y at *
 generalize (X i).d (Z i)=z at *
 generalize (Y i).d (W i)=w at *
 have k:(x-y)^2<=(z+w)^2:=by
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2
 linarith only [k,sq_nonneg (z-w),sq_nonneg (t*(x+y)-(x-y)),sq_nonneg (t*(x-y))]
lemma Near.tail {p:G.R} {X Y Z W:E.Ray} {a} (x:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Z)) (y:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p Y W))
  (m:(Grow p (Z.tail2 W a) 1)) :
  (AlmostEq p (X.tail2 Y a) (Z.tail2 W a)):=by
 have t:=(Much.add x y).tiny_by (.twoBound _)
 have b:=tail_diff X Y Z W a
 have l:=X.tail2_nonneg Y a
 have r:=Z.tail2_nonneg W a
 generalize X.tail2 Y a=u at *
 generalize Z.tail2 W a=v at *
 generalize 2*(X.d2 Z+Y.d2 W)=k at *
 have g:Grow p u 1:=by
  rcases le_or_gt u (2*v) with e|e
  · exact ((Grow.twoBound _).mulOne m).boundedBy l e
  have z:0<u:=lt_of_le_of_lt (mul_nonneg zero_le_two r) e
  have n:0<=k:=by
   by_contra! a
   exact (not_lt.mpr ((sq_nonneg _).trans b)) (mul_neg_of_pos_of_neg (by positivity) a)
  have w:u<=2*(2*(2*(2*k))):=by
   apply le_of_mul_le_mul_left _ z
   nlinarith only [b,mul_nonneg (sub_nonneg.mpr e.le) n,
    mul_nonneg (sub_nonneg.mpr e.le) (show 0<=3*u-2*v by linarith only [e,z]),mul_nonneg l n]
  have d:=Grow.twoBound p
  exact (d.mulOne (d.mulOne (d.mulOne (d.mulOne t.grow)))).boundedBy l w
 exact tinySq (t.tiny_by ((Grow.twoBound _).mulOne (g.add m))) b
lemma displacement {p:G.R} {X Y Z:E.Ray} (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X (Y+Z)))
  {a:(fixed ℝ)} (b:G.Mod a)
  (m:(Grow p (Z.tail2 0 (G.res a)) 1)) :
  (AlmostEq p (X.tail2 Y (G.res a)) (Z.tail2 0 (G.res a))):=by
 have k:(Y+Z).tail2 Y (G.res a)=Z.tail2 0 (G.res a):=tail2_add Y Z a b
 rw [←k] at m ⊢; exact e.tail (.refl _) m
end OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory
namespace EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {X:C.Obj}
variable {e:(fixed Env)} {S:(Transfer.Prog.readType ((_:PUnit.{1})×Env) (λρ=>Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (λρ=>Env) (fixed Env) Transfer.Prog.empty e))} (a:Action e S X)
variable (I:NSA.Obj.{0}) [G.Small I]
def many:Action e S ((HX.Obj.pi (λ _:I=>X))):={
 scalar s:=Hom.many I (a.scalar s)
 gate t:=Hom.many I (a.gate t)
 legal_scalar:=by
  refine legal_fun λP _ h => ?_
  exact (((((Hom.legal_block P).app (legal_auto I P)).app (plot_proof λ _ => ‹G.Small I›)).app
   (legalK (X:=I.El) X P)).app (legalK (X:=I.El) X P)).app
   (plot_fun λQ w _ _=>((a.legal_scalar).map h).reindex w)
 legal_gate:=by
  refine legal_fun λP _ h => ?_
  exact (((((Hom.legal_block P).app (legal_auto I P)).app (plot_proof λ _ => ‹G.Small I›)).app
   (legalK (X:=I.El) X P)).app (legalK (X:=I.El) X P)).app
   (plot_fun λQ w _ _=>((a.legal_gate).map h).reindex w)
 identity:=by apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp [a.identity]
 mul f g:=by rw [a.mul f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 scalarAdd f g h:=by rw [a.scalarAdd f g h];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 gateAdd f g h:=by rw [a.gateAdd f g h];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 post f g:=by rw [a.post f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 pre f g:=by rw [a.pre f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 missing f g:=by rw [a.missing f g];apply Hom.ext;intro;apply Obj.El.pi_ext;intro;simp
 square f g h i j:=by
  apply Hom.ext;intro x;apply Obj.El.pi_ext;intro k;simpa using Hom.congr (a.square f g h i j) (x.eval k)
}
lemma atKey_many (k):(a.many I).atKey k=Hom.many I (a.atKey k):=by
 cases k <;> rfl
end OAI.NumberTheory.EllipticRank.Housing.Action
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
namespace Image
variable {P} {S:Square D} (I:P.Image S) {X Y:P.Cuts} {T:D.R}
def Domain (Z:S.tape.Cut):=∃ X,P.Bounded X/\I.lift X=Z
open Classical in
def view (s) (Z:S.tape.Cut):(S.slot s).obj.Cut :=
 if h:I.Domain Z then I.slot s h.choose else ⊥
lemma view_lift (s) (hx:P.Bounded X):I.view s (I.lift X)=I.slot s X:=by
 have d:I.Domain (I.lift X):=⟨X,hx,rfl⟩
 rw [view,dite_eq_left d]
 obtain ⟨hy,e⟩:=d.choose_spec
 exact (I.slot_le hy.good hx.good s e.le).antisymm (I.slot_le hx.good hy.good s e.ge)
lemma exists_hist {B:S.tape.Hist} (ha:B.Active) (hb:B.On I.Domain) :
    ∃ H:P.Hist,P.Valid H/\H.instCut I.lift=B:=by
  induction B with
  | nil=>exact ⟨[],P.valid_nil,rfl⟩
  | cons m B ih =>
    obtain ⟨X,hx,e⟩:=hb.head
    obtain ⟨H,k,rfl⟩:=ih ha.tail hb.tail
    let m':=m.map (λ _=>X)
    refine ⟨m' :: H,⟨k.active.cons ha.head,k.bounded.cons hx⟩,?_⟩
    have eq:m'.map I.lift=m:=by
      dsimp only [m'];cases m;simp only [Move.map] at *; congr
    rw [History.instCut_cons,eq]
lemma dense:S.Dense I.Domain I.view where
 adm:=by rintro _ ⟨X,hx,rfl⟩;exact (I.small hx).adm
 bot:=⟨P.lo,P.bounded_lo,I.lift_lo⟩
 top:=⟨P.hi,P.bounded_hi,I.lift_hi⟩
 grade:=by
  rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩ T ht
  obtain ⟨hk,hi⟩:=hx.grade hy ht
  exact ⟨⟨_,hk,I.lift_ker hx.good hy.good ht⟩,⟨_,hi,I.lift_img hx.good hy.good ht⟩⟩
 show_grade:=by
  rintro s _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩ T ht
  obtain ⟨hk,hi⟩:=hx.grade hy ht
  rw [← I.lift_ker hx.good hy.good ht,← I.lift_img hx.good hy.good ht,
   I.view_lift s hk,I.view_lift s hi,I.view_lift s hx,I.view_lift s hy]
  exact I.grade s hx.good hy.good ht
 split:=by
  rintro s _ ⟨X,hx,rfl⟩
  rw [I.view_lift s hx]
  exact I.split s hx.good
 len_branch:=by
  rintro s σ _ ⟨X,hx,rfl⟩
  rw [I.view_lift s hx,I.len_lift hx.good,I.branch s σ hx.good]
 cal_branch:=by
  rintro s σ _ ⟨X,hx,rfl⟩
  rw [I.view_lift s hx]
  exact I.cal s σ hx
 ev_kernel ha hb s w:=by
  obtain ⟨H,k,rfl⟩:=I.exists_hist ha hb
  rw [← I.identify k]
  exact I.kernel k s w
 small:=by rintro _ ⟨X,hx,rfl⟩;exact I.small hx
 hits ha hb w hw:=by
  obtain ⟨H,k,rfl⟩:=I.exists_hist ha hb
  obtain ⟨X,hx,opt,sec⟩:=I.hit k hw
  refine ⟨_,⟨X,hx,rfl⟩,opt,λs => ?_⟩
  rw [I.view_lift s hx,← sec]
  exact I.ev k hx s w
def liftData:P.Lift S where
 lift:=I.lift
 len_lift h:=by
  rw [I.len_lift h]
  exact without_expected_type (P.reads ..).mp h.rank
 lift_lo:=I.lift_lo
 lift_hi:=I.lift_hi
 lift_inf:=I.lift_inf
 lift_sup:=I.lift_sup
 lift_gate:=I.lift_gate
 sp:=I.sp
 deg h B k :=
  ⟨_,without_expected_type (P.reads ..).mp (h.reads B),
   mul_le_mul_of_nonneg_left (I.degree_le k h) P.pos.le⟩
 value k w:=by
  rw [I.value k w]
  exact without_expected_type (P.reads ..).mp (k.reads_hi w)
include I in
lemma finish (fee:∀ f:Fee D,f.Valid S.menu -> ∀ ε:ℝ,0<ε →
  ∀ᶠ n in ultra,P.m*S.fee f<=P.credits f n+ε) :
  ∃ F:FinSum D,F.menu=S.menu/\Nonempty (P.Transfer F) :=
 ⟨I.dense.fold,rfl,⟨⟨I.liftData,λh=>I.dense.fine ⟨_,h,rfl⟩,fee _⟩⟩⟩
end Image
end Pack
end RFS
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace FinSum
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] (S:FinSum D) (B:S.tape.Hist) (s:S.menu)
 (p:Fee.Probe D)
lemma clips_unram {u} (h:Unram D.K u.1) :
 S.clips B s p u=S.bases B s u:=ite_eq_left h
lemma clips_ram {u} (h:¬ Unram D.K u.1) :
 S.clips B s p u=S.shrink s p u:=ite_eq_right h
@[simp] theorem pot_bot:S.pot B s p ⊥ = 0:=by
 rw [pot,prong,S.view_bot,inf_bot_eq,Bundle.price_bot,Bundle.price_bot]
 simp
@[simp] theorem phi_bot (f):S.phi B f ⊥ = 0:=by simp [phi]
namespace Valid
variable {S B}
lemma clips_le (h:S.Valid B):S.clips B s p<=S.bases B s:=by
 intro u
 by_cases hu:Unram D.K u.1
 · rw [S.clips_unram B s p hu]
 · rw [S.clips_ram B s p hu,bases,h.current.bases_ram s hu]
   exact S.shrink_le ..
lemma drop_clips (h:S.Valid B) (w X) :
  (S.shrunk s p w).drop (S.clips B s p) X=S.paid S.view B s X :=
 h.current.drop_eq_paid s w _ _ (S.shrink_fin s p)
  (λ _ hu=>⟨S.shrink_eq s p ((S.slot s).enf_eq hu),S.clips_unram B s p hu⟩)
  (λ _ hu=>S.clips_ram B s p hu) X
lemma price_clipped (h:S.Valid B) (w) {X} (hx:(S.slot s).Good X) :
  (S.shrunk s p w).price X =
   (S.clipped B s p w).price X+S.paid S.view B s X:=by
 rw [← h.drop_clips s p w]
 exact (S.shrunk s p w).price_drop (S.clips B s p)
  (((S.clips_fin B s p).and (S.shrink_fin s p)).mono (λ _ h=>h.1.trans h.2.symm))
  ((S.good_shrunk s p).mpr hx)
lemma pot_top (h:S.Valid B) (k:B.On S.tape.Sp) :
  S.pot B s p ⊤ <= S.extra s p:=by
 have hp:=h.paid_probe_le s p k
 rw [h.current.paid_top] at hp
 rw [pot,prong,S.view_top,inf_top_eq,Cabinet.extra,h.price_clipped s p _ (S.good_probe s p)]
 change (S.chargedWith S.view B s _).mass - _ - _<=((S.slot s).can _).mass - _
 rw [h.current.mass_charged]
 linarith only [hp]
lemma phi_top (h:S.Valid B) (k:B.On S.tape.Sp) (f) :
   S.phi B f ⊤ <= S.fee f:=by
 by_cases v:f.Valid S.menu
 · rw [S.phi_eq_pot B v,S.fee_eq_extra v]
   exact h.pot_top _ _ k
 · rw [phi,dite_eq_right v,S.fee_invalid v]
end Valid
end FinSum
namespace Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
namespace Trial
open WC
lemma lift_gen (T:Trial S) {W t w:ℝ} {X:S.Sections}
   (hm:S.Module X) (hw:w<=W)
   (h:∀ δ:ℝ,0<=δ->T.Lift W (t+δ) (X (w+δ))) :
   T.Lift W t (S.gen X w W):=by
 intro r hr
 have hd:Tendsto (λn:ℕ=>(W-w)/(n+1:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
 obtain ⟨n,hn⟩:=(hd.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
 let δ:=(W-w)/(n+1:ℝ)
 have hδ:0<=δ:=div_nonneg (sub_nonneg.mpr hw) (by positivity)
 change δ<W-t-r at hn
 suffices T.Lift W (t+δ) (S.gen X w W) by exact this r (by linarith)
 have e:W=w+(n+1:ℝ)*δ:=by
   dsimp [δ]
   rw [mul_div_cancel₀ _ (by positivity),add_sub_cancel]
 have hpq:(⟨2,Nat.prime_two⟩:Nat.Primes)≠⟨3,Nat.prime_three⟩:=by decide
 refine Lift.down (Lift.iSup (λi => ?_)) (S.tape.gen_cover hm hpq hδ n e)
 have hi:(i.val:ℝ)<=n:=by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
 exact (h δ hδ).pow_pair _ _ (by positivity)
   (mul_nonneg (sub_nonneg.mpr hi) hδ) (by linarith)
variable (T:Trial S) {W t:ℝ}
lemma lift_pool (ht:0<=t) (hw:t+T.mu<=W) :
   T.Lift W t (T.pool t W):=by
 have:0<=T.mu:=T.test.val.width_pos.le
 refine (T.lift_gen T.sigma_module (by linarith) (λδ _=>T.lift_solutions W (t+δ))).sup
   (T.lift_gen T.zeroes_module hw (λδ hδ => ?_))
 have h:=T.lift_zeroes W (t+T.mu+δ) (by linarith)
 rwa [show t+T.mu+δ-T.mu=t+δ by ring] at h
def cash (W t:ℝ) (s:S.menu) (X:(S.slot s).obj.Cut):ℝ :=
 s.val.a*(T.charged s W).price X - (W-t)*len X
lemma update (ht:0<=t) (hw:t+T.mu<=W) {ε} (hε:0<ε) :
  ∀ᶠ s in T.low W, ∀ X,(T.charged s W).Good X →
   ∃ Z,(T.charged s W).Good Z/\(S.ev s W).map (T.pool t W)<=Z ∧
    T.cash W t s X<=T.cash W t s Z+ε*s.val.width:=by
 filter_upwards [T.lift_pool ht hw _ (sub_lt_self _ (half_pos hε))
  _ (half_pos hε)] with s hs X hx
 obtain ⟨Y,hy,p⟩:=hs
 refine ⟨X⊔Y,hx.sup p.good,hy.trans le_sup_right,?_⟩
 have h:=p.add_le hx
 rw [div_mul_eq_mul_div, <- sub_div,div_le_iff₀' s.val.pos] at h
 have k:len (X⊔Y) - len X <= s.val.width :=
  (sub_le_self _ (len_nonneg _)).trans ((len_mono le_top).trans_eq (S.slot_vol s))
 unfold cash
 linarith only [h,mul_le_mul_of_nonneg_left k hε.le]
end Trial
end Area
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable (z:Input)
variable {z}
namespace Stage
variable {I:Obj.{0}}
lemma Sound.pi [HFinite I] [z.G.Small I] {c:(Arr I (contexts z))} (h:∀ i,Sound (c i)) :
   (pi c).Sound:=by
 let B:(Arr I (fixed (Type))):=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.2 constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here))))) _).pick ?_;exact (λρ i=>(ρ.2 i).I))
 have:∀ i,z.G.Small (B i):=λi=>by
   rw [show B i=idx (c i) from by (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.f constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here))))) i (prev (prev here))) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,cap1⟩,c⟩,i⟩);rfl]
   exact (h i).small
 constructor
 · rw [show (Stage.pi c).idx=ISigma B from by have hf:=(inferInstance:HFinite I).out;(revert hf;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.f constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here))))) _).use ?_;rintro ⟨⟨⟨_,I⟩,F⟩,c⟩ hf);simp only [dif_pos hf]]
   infer_instance
 · intro i
   have he:∀ l, ∃ j k,(Stage.pi c).atSlot l=atSlot (c j) k:=by
    have hf:=(inferInstance:HFinite I).out
    let D:=(Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.f constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here)))))
    let J:Image D (Stage.pi c).idx:=by
      constructor
      (apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl))
    have hl:Val D (Stage.pi c).idx (a:=λ _=>Type)
        (λt=>(stageStd t.1.2 t.2).I):=J.val
    revert hf
    refine (askWire D _ (d := ?_)).use ?_
    · constructor
      apply impV
      · apply finiteAt;exact prev (prev here)
      · apply everyV (C:=D) (a:=λt=>(stageStd t.1.2 t.2).I) (q:=λr=>∃ j k,(stageStd r.1.1.2 r.1.2).slot r.2=(r.1.2 j).slot k) hl
        intro
        apply laterV
        (apply someV;(case h=>(apply backV;exact (prev (prev here));rfl;rfl));(case k=>intro;apply laterV;(apply someV;(case h=>(apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl)));(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl));rfl));rfl
    rintro ⟨⟨⟨_,I⟩,F⟩,c⟩ hf
    exact stageSlot F c hf
   obtain ⟨j,k,e⟩:=he i
   rw [e];exact (h j).awake k
end Stage
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
open ShelfModel Transfer
variable (z:Input) (ω:Oracle.Eye)
def score (r:Oracle.Read):z.G.R:=z.G.res (ω.eval r)
structure Reads (r:Oracle.Read) (x:z.G.R):Prop where
 bounded:Oracle.Bounded r
 approx:(AlmostEq z.G.v (ω.eval r) x.val)
def On (p:Oracle.Worlds->Prop):=∃ t,z.Needs t /\ ∀ w,z.Done t w->p w
variable {z ω} {p:Oracle.Worlds->Prop} {x y:z.G.R} {r s:Oracle.Read}
lemma on_true:On z λ _=>True:=⟨_,z.needs_empty,λ _ _=>trivial⟩
lemma On.eval_ale (hp:On z p) (ω:Oracle.Eye)
  (hr:Oracle.Bounded r) (hs:Oracle.Bounded s)
  (h:∀ w,p w->(AlmostLE z.G.v (r w) (s w))) :
  (AlmostLE z.G.v (ω.eval r) (ω.eval s)):=by
 obtain ⟨t,a,b⟩:=hp
 exact z.eval_on ω a hr hs λw hw=>h w (b w hw)
lemma Reads.ale (hr:Reads z ω r x) (hs:Reads z ω s y) (hp:On z p)
  (h:∀ w,p w->(AlmostLE z.G.v (r w) (s w))):x<=y:=by
 exact Scale.R.le_iff.mpr ((hr.approx.symm.le.trans (hp.eval_ale ω hr.bounded hs.bounded h)).trans hs.approx.le)
lemma Reads.le (hr:Reads z ω r x) (hs:Reads z ω s y) (hp:On z p)
  (h:∀ w,p w -> r w <= s w):x<=y :=
 hr.ale hs hp λw e=>by (apply AlmostLE.of_le;linarith only [h w e])
lemma Reads.aeq (hr:Reads z ω r x) (hs:Reads z ω s y) (hp:On z p)
   (h:∀ w,p w->(AlmostEq z.G.v (r w) (s w))):x=y :=
 (hr.ale hs hp λw e=>by (exact AlmostEq.le (h w e))).antisymm
   (hs.ale hr hp λw e=>by (exact AlmostEq.le (AlmostEq.symm (h w e))))
lemma Reads.eq (hr:Reads z ω r x) (hs:Reads z ω s y) (hp:On z p)
  (h:∀ w,p w -> r w=s w):x=y :=
 hr.aeq hs hp λw e=>by (exact AlmostEq.fromEq (h w e))
lemma Reads.mod (hr:Reads z ω r x):z.G.Mod (ω.eval r):=by (exact AlmostEq.grow (AlmostEq.symm hr.approx) (Scale.R.mod x))
lemma Reads.score_eq (hr:Reads z ω r x):score z ω r=x:=by
 exact Scale.res_eq hr.approx
lemma Reads.add (hr:Reads z ω r x) (hs:Reads z ω s y) :
   Reads z ω (r+s) (x+y) :=
 ⟨hr.bounded.add hs.bounded,
  by rw [Oracle.Observer.eval_add];exact hr.approx.add hs.approx⟩
lemma Reads.sub (hr:Reads z ω r x) (hs:Reads z ω s y) :
   Reads z ω (r-s) (x-y) :=
 ⟨hr.bounded.sub hs.bounded,
  by rw [Oracle.Observer.eval_sub];exact hr.approx.sub hs.approx⟩
lemma Reads.mul (hr:Reads z ω r x) {a} (ha:z.G.Mod a) :
  Reads z ω (a•r) (z.G.res a*x) :=
 ⟨hr.bounded.smul a,by
  rw [Oracle.Observer.eval_smul]
  have e:z.G.res (ω.eval r)=x:=hr.score_eq
  rw [← e, <- Scale.res_mul ha hr.mod]
  (exact Scale.res_approx (Scale.Mod.mul ha (mod hr)))⟩
lemma reads_const {a} (ha:z.G.Mod a) :
  Reads z ω (iconst _ a) (z.G.res a) :=
 ⟨Oracle.bounded_const _,by rw [Oracle.Observer.eval_const];(exact Scale.res_approx ha)⟩
lemma reads_zero :
 Reads z ω (iconst _ 0) 0:=⟨Oracle.bounded_const _,by simp;(exact AlmostEq.fromEq (Eq.refl 0))⟩
lemma reads_score (hr:Oracle.Bounded r) (hm:z.G.Mod (ω.eval r)) :
 Reads z ω r (score z ω r):=⟨hr,by unfold score;(exact Scale.res_approx hm)⟩
lemma Reads.pull (hr:Reads z ω r x) (hs:Oracle.Bounded s) (hp:On z p)
  (h:∀ w,p w->(AlmostEq z.G.v (s w) (r w))):Reads z ω s x:=by
 refine ⟨hs, ?_⟩
 have one:=hp.eval_ale ω hs hr.bounded λw e=>by (exact AlmostEq.le (h w e))
 have:=hp.eval_ale ω hr.bounded hs λw e=>by (exact AlmostEq.le (AlmostEq.symm (h w e)))
 exact (one.antisymm this).trans hr.approx
lemma reads_between (hr:Reads z ω r x) (hs:Reads z ω s y)
  {t} (ht:Oracle.Bounded t) (hp:On z p)
  (h:∀ w,p w -> r w<=t w/\t w <= s w):Reads z ω t (score z ω t):=by
 apply reads_score ht
 have lo:=hp.eval_ale ω hr.bounded ht λw e=>AlmostLE.of_le (h w e).1
 have hi:=hp.eval_ale ω ht hs.bounded λw e=>AlmostLE.of_le (h w e).2
 have a:=(le_max_left _ _).trans (Much.tinyLE lo)
 have b:=(le_max_left _ _).trans (Much.tinyLE hi)
 refine Grow.boundedAbs ((hr.mod.abs.add hs.mod.abs).add z.G.mod_one) (abs_le.mpr ⟨?_,?_⟩)
 · linarith only [a,neg_le_abs (ω.eval r),abs_nonneg (ω.eval s)]
 · linarith only [b,le_abs_self (ω.eval s),abs_nonneg (ω.eval r)]
variable {I:Obj}
lemma reads_blend (μ:HMeasure I) [HMeasure.SlimSupport μ] [z.G.ModMass μ]
   (r:(Arr I Oracle.Read)) {f:I->z.G.R} (h:∀ i,Reads z ω (r i) (f i)) :
   Reads z ω (Oracle.blend μ r) (reval μ f):=by
 constructor
 · have allB:∀ i,Oracle.Bounded (r i):=λi=>(h i).bounded
   let D:=ad (ad (ad start I) r) μ
   have hi:Val D I (a:=λ _=>Type _) (λt=>t.1.1.2):=⟨λg=>g.1.1.2⟩
   have hr:Val D r (a:=λt=>t.1.1.2->Oracle.Reader) (λt=>t.1.2):=⟨λg=>g.1.2⟩
   have hm:Val D μ (a:=λt=>FMeasure t.1.1.2) (λt=>t.2):=⟨λg=>g.2⟩
   have hb:Val D (Oracle.blend μ r) (a:=λ _=>Oracle.Reader)
     (λt=>Oracle.blendStd t.2 t.1.2) :=
    ⟨λg=>Oracle.blend_rep (hi.get g) (hm.get g) (hr.get g)⟩
   have hp:∀ i:I,Val (Pin21.extend D i hi) (r i) (a:=λ _=>Oracle.Reader)
     (λt=>t.1.1.2 t.2):=λ _=>⟨λg =>
    rep_ieval (hi.get g.1) (Oracle.rep_read _) (hr.get g.1) g.2⟩
   revert allB
   refine Claim.use (C:=D) ⟨_,impV (everyV hi (λi=>boundedWire (hp i))) (boundedWire hb)⟩ ?_
   rintro ⟨⟨⟨_,I⟩,r⟩,μ⟩ allB
   choose b hb using allB
   refine ⟨μ.eval b,λw=>abs_le.mpr ⟨?_,μ.mono λi=>(abs_le.mp (hb i w)).2⟩⟩
   rw [← μ.eval_neg]
   exact μ.mono λi=>(abs_le.mp (hb i w)).1
 · rw [Oracle.Observer.eval_blend]
   exact reval_approx μ (g:=λi=>ω.eval (r i)) (λJ=>plot_fun λP _ _ a=>ω.legal_eval.map ((legal_ieval_const r).map a)) λi=>(h i).approx
def sumRead [HFinite I] (r:(Arr I Oracle.Read)) :=
 Oracle.blend (HMeasure.count (HFinset.univ I)) r
open ShelfModel Transfer in
def totalRead {A:Type} (q:A->Oracle.Reader):Oracle.Reader:=by
 classical
 exact if h:Finite A then
  letI:=Fintype.ofFinite A
  λw => ∑ i,q i w
 else 0
open ShelfModel Transfer in
lemma totalReadV {Γ:Type*} {C:Context Γ}
  {A:Obj.{0}} [h:HFinite A] {a:Γ->Type} (ha:Val C A a)
  {q:Arr A Oracle.Read} {Q:∀ t,a t->Oracle.Reader}
  (hq:Val C q (a:=λt=>a t->Oracle.Reader) Q) :
  Val C (sumRead q) (a:=λ _=>Oracle.Reader) (λt=>totalRead (Q t)):=by
 constructor
 intro j s g
 obtain ⟨k,_,he⟩:=reindex_of_eventually ((rep_finite (ha.get g)).mp h.out)
 have hi:=(ha.get g).reidx k
 have H:=Oracle.blend_rep hi (HMeasure.rep_count hi (HFinset.rep_allS hi h.out he)) ((hq.get g).reidx k)
 have e:(λi=>totalRead (Q (s (k i)))) =
   (λi=>Oracle.blendStd (FMeasure.count (letI:=he i;letI:=Fintype.ofFinite (a (s (k i)));Finset.univ)) (Q (s (k i)))):=by
  funext i
  unfold totalRead;rw [dif_pos (he i)]
  rfl
 rw [← e] at H
 exact H.trans (GermKit.pay_reidx (α:=λ _=>Oracle.Reader) k (λi=>totalRead (Q (s i))))
private lemma Reads.ident (hr:Reads z ω r x) (hs:Reads z ω s y)
 (h:∀ w,r w=s w):x=y:=hr.eq hs on_true λw _=>h w
private lemma Reads.bound (hr:Reads z ω r x) (hs:Reads z ω s y)
 (h:∀ w,r w <= s w):x<=y:=hr.le hs on_true λw _=>h w
private lemma reads_span (hr:Reads z ω r x) (hs:Reads z ω s y)
  {t} (ht:Oracle.Bounded t) (h:∀ w,r w<=t w/\t w <= s w):Reads z ω t (score z ω t) :=
 reads_between hr hs ht on_true λw _=>h w
lemma reads_sum [HFinite I] [z.G.Small I]
  (r:(Arr I Oracle.Read)) {f:I->z.G.R} (h:∀ i,Reads z ω (r i) (f i)) :
  Reads z ω (sumRead r) (Scale.sum f) :=
 letI:=Scale.count_slim z.G (HFinset.univ I)
 reads_blend _ r h
lemma plot_reads {P:Probe} {r:P->Oracle.Read} {f:P->z.G.R}
  (hr:Plot r) (h:∀ i,Reads z ω (r i) (f i)):Plot f:=by
 have m i:=(h i).mod
 have:f=λi=>z.G.res' (ω.eval (r i)) (m i):=funext λi=>(h i).score_eq.symm
 rw [this]
 exact (Scale.legal_res'.map (ω.legal_eval.map hr)).app (plot_proof m)
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
def Window (F:Frame) (c:Ctx F.C.tokens.Sym) (w:Oracle.World) :=
 ∃ m:F.toPalette.Menu,Inv.Palette.Prices F.extra m (F.reader.table w) ∧
  m.fits c.toSlotList ∧
  (∀ i, ∃ t∈m.keys,c.slot i = .key t)
lemma Window.db {F:Frame} {c} {w} (h:Window F c w) :
  Db.Local (F.reader.table w) c (F.s.M:ℝ)⁻¹ :=
 let ⟨_,p,e,_⟩:=h
 p.supports c e
variable {z:Input} {c:Stage z}
lemma maxPress (z:Input):Much z.G.v 1 z.M :=
 z.g_size.2.1.trans_grow (Grow.of_nonneg_le z.g_size.1 z.g_size.2.2)
lemma pressBound {a:Hy ℝ} (u:z.G.Mod a):a<=z.M :=
 (z.g_size.2.1.lt_of_mod u z.g_size.1).le.trans z.g_size.2.2
lemma twoPress (z:Input):2<=z.M:=by
 have a:=pressBound (z.G.mod_one.add z.G.mod_one)
 simpa only [one_add_one_eq_two] using a
def window (c:Stage z) (w:Oracle.Worlds):=(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) w constV) ?_;exact (λρ=>Window ρ.1.1.2 ρ.1.2 ρ.2))
lemma Stage.Sound.pure (h:c.Sound) :
  (show Prop from by refine pred (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) ?_;exact (λρ=>∀ (i:ρ.2.I), ∃ t,Inv.Palette.Good ρ.1.2.toPalette t/\ρ.2.slot i=Catalog.Slot.key t)):=by
 have e (i:c.idx):∃ t:Tok z,t.Good/\c.atSlot i=t.slot:=by
  obtain ⟨t,u,v⟩:=h.awake i;exact ⟨t,u.good,v⟩
 let D:=(Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here)))
 have hi:Val D c.idx (a:=λ _=>Type) (λt=>t.2.I):=typeV selfModelB1
 (revert e;refine (ask (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply (everyV (C:=D) (a:=λt=>t.2.I) (q:=λr=>∃ t,Inv.Palette.Good r.1.1.2.toPalette t/\r.1.2.slot r.2=Catalog.Slot.key t) hi);(intro;apply laterV;(apply someV;(case h=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl)));(intro;apply laterV;(apply andV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl);rfl;rfl)));rfl));rfl));(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl))));rintro ⟨⟨_,cap0⟩,c⟩ e);exact e
lemma Stage.Sound.size (h:c.Sound) :
   (show Prop from by refine pred (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) ?_;exact (λρ=>Fintype.card ρ.2.I<=ρ.1.2.s.M/\SlotList.size ρ.2.toSlotList<=ρ.1.2.s.M^5)):=by
 have a:(hcard c.idx:(fixed ℝ))<=z.M :=
   (z.g_size.2.1.lt_of_mod h.small.mod z.g_size.1).le.trans z.g_size.2.2
 have b:z.M<=z.M^5:=le_self_pow₀ ((z.g_size.2.1.lt_of_mod z.G.mod_one z.g_size.1).le.trans z.g_size.2.2) (by decide)
 revert b
 revert a
 refine (askWire (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply leAt;(apply mapV;(apply dataD;apply pushV;apply emptyV;(apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));rfl;rfl));(apply dataD;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);rfl;rfl));(apply impV;(apply leAt;(apply dataD;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);rfl;rfl);(apply mapV;(apply dataD;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);rfl;rfl)));(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl))))
 rintro ⟨⟨_,F⟩,c⟩ a b
 rw [Nat.card_eq_fintype_card] at a
 constructor
 · exact_mod_cast a
 · unfold SlotList.size;exact_mod_cast a.trans b
lemma Stage.Sound.on (h:c.Sound):On z (window c):=by
 unfold On
 have p:=h.pure
 have s:=h.size
 revert s
 revert p
 refine (askWire (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply someV;(case h=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl)));(case k=>intro;apply laterV;(apply andV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl);(apply backV;exact here;rfl;rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl)));rfl)));rfl))))
 rintro ⟨⟨_,F⟩,c⟩ p s
 classical
 choose t g e using p
 let m:F.toPalette.Menu :=
   { keys:=Finset.univ.image t
     card:=Finset.card_image_le.trans (by simpa using s.1)
     good:=λx hx=>by
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
      exact g i }
 have mem i:t i∈m.keys:=Finset.mem_image_of_mem t (Finset.mem_univ i)
 refine ⟨.menu m,trivial,λw hw=>⟨m,hw,⟨s.2,λi => ?_⟩,λi=>⟨_,mem i,e i⟩⟩⟩
 rw [e]
 exact .inl (mem i)
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} (ω:Oracle.Eye)
def Slot.reader (s:Slot z):Oracle.Read :=
 (by refine (im (Pin21.extend (Pin21.extend start z.2 constV) s (typeV (pushV emptyV here))) _).pick ?_;exact (λρ w=>Db.rate (ρ.1.2.reader.table w) ρ.2))
def Slot.rate (s:Slot z):z.G.R:=score z ω s.reader
lemma Slot.bounded (s:Slot z):Oracle.Bounded s.reader:=by
 refine (askWire (Pin21.extend (Pin21.extend start z.f constV) s (typeV (pushV emptyV here))) _ (d := ?_)).use ?_
 · constructor;apply boundedWire;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)
 rintro ⟨⟨_,F⟩,s⟩
 exact F.reader.quote_capped _
variable {t:Tok z}
lemma Tok.rate_margin (w) (h:window (.single t.slot) w) :
   0<=t.slot.reader w/\t.slot.reader w<=t.size:=by
 (revert h;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) t (typeV (pushV emptyV here))) w constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl));(apply andV;(apply leAt;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl)))));rintro ⟨⟨⟨_,F⟩,t⟩,w⟩ h)
 constructor
 · let c:=Gems.Ctx.single F.C.tokens.Sym (.key t)
   let p:=F.reader.table w
   have a:p ⟨c,none,0,0⟩=0:=h.db.zero _
   rw [← a]
   change _<=p ⟨c,none,0,Test.exact 1 id⟩
   apply (F.reader.blanket w).mono
   rw [add_zero];exact Test.fst_le
 · rcases h with ⟨m,p,_,u⟩
   apply p.cap
   obtain ⟨s,hs,e⟩:=u ()
   rwa [Catalog.Slot.key.inj e]
lemma Slot.Awake.reads {s:Slot z} (h:s.Awake) :
  Reads z ω s.reader (s.rate ω):=by
 obtain ⟨t,u,rfl⟩:=h
 exact reads_between reads_zero (reads_const u.size) (Slot.bounded _)
  (Stage.sound_single ⟨t,u,rfl⟩).on (λw hw=>by
   simp only [iconst_apply];exact Tok.rate_margin _ hw)
lemma Tok.Active.awake (h:t.Active):t.slot.Awake:=⟨_,h,rfl⟩
namespace Stage
def rateRead (c:Stage z):Oracle.Read :=
 (by refine (im (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) _).pick ?_;exact (λρ w => ∑ i,Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)))
def rate (c:Stage z):z.G.R:=score z ω c.rateRead
variable {c d:Stage z}
lemma Sound.sum_reads [z.G.Small c.idx] (h:c.Sound) :
  Reads z ω c.rateRead (Scale.sum (λi=>(c.atSlot i).rate ω)):=by
 let r:(Arr c.idx Oracle.Read):=opack λi=>(c.atSlot i).reader
 rw [show c.rateRead=sumRead r from by (refine (askWire (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply totalReadV;(apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply packInterD;(case hi=>(apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl)));(case hj=>(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl));rfl;rfl))));rintro ⟨⟨_,F⟩,c⟩);simp only [totalRead,dif_pos (inferInstance:Finite c.I)];try rw [Subsingleton.elim (Fintype.ofFinite c.I) (inferInstance:Fintype c.I)]]
 refine reads_sum _ λi => ?_
 rw [show r i=(c.atSlot i).reader from by (refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) i (typeV (pushV (pushV emptyV (prev here)) here))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl));(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV);(apply packInterD;(case hi=>(apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl)));(case hj=>(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl)));rintro ⟨⟨⟨_,cap0⟩,c⟩,i⟩);rfl]
 exact (h.awake i).reads ω
lemma Sound.rate_reads (h:c.Sound) :
  Reads z ω c.rateRead (c.rate ω):=by
 have:=h.small
 have r:=h.sum_reads ω
 rwa [← r.score_eq] at r
lemma Sound.rate_prod (hc:c.Sound) (hd:d.Sound) :
  (c.prod d).rate ω=c.rate ω+d.rate ω:=by
 refine ((hc.prod hd).rate_reads ω).ident ((hc.rate_reads ω).add (hd.rate_reads ω)) ?_
 simp only [Arr.add_apply]
 (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) d (typeV (pushV emptyV (prev here)))) _ (d := ?_)).use ?_;(constructor;(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl)));rfl)));rintro ⟨⟨⟨_,cap0⟩,c⟩,d⟩);simp [Gems.Ctx.prod,Fintype.sum_sum_type]
lemma Sound.rate_pi {I:Obj.{0}} [HFinite I] [z.G.Small I]
  {c:(Arr I (contexts z))} (h:∀ i,Sound (c i)) :
  (Stage.pi c).rate ω=Scale.sum (λi=>rate ω (c i)):=by
 let r:=opack λi=>rateRead (c i)
 have hr i:Reads z ω (r i) (rate ω (c i)):=by
  rw [show r i=rateRead (c i) from by (refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.f constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here))))) i (prev (prev here))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV);(apply packInterD;(case hi=>(apply backV;exact (prev (prev here));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl));(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl)));rintro ⟨⟨⟨⟨_,I⟩,cap1⟩,c⟩,i⟩);rfl]
  exact (h i).rate_reads ω
 refine ((Sound.pi h).rate_reads ω).ident (reads_sum r hr) ?_
 have hf:=(inferInstance:HFinite I).out;(revert hf;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.f constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply finiteAt;(apply backV;exact (prev here);rfl;rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply totalReadV;(apply backV;exact (prev (prev here));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev here));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl));rfl;rfl));(apply hereD <;> rfl);rfl;rfl));rfl))));rintro ⟨⟨⟨_,I⟩,F⟩,c⟩ hf);change Finite I at hf
 change ∀ w,(∑ i,Db.rate (F.reader.table w) ((stageStd F c).slot i)) =
  totalRead (λi w => ∑ j,Db.rate (F.reader.table w) ((c i).slot j)) w
 letI:=hf
 letI:=Fintype.ofFinite I
 rw [stageStd_eq F c hf]
 simp [totalRead,hf,Gems.Ctx.pi,Fintype.sum_sigma]
end Stage
end Press
end EllipticRank
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
private lemma span {W:Type} {α:W->Type} {c:Ctx α} {K:Clock}
  {p:Db α K} {err} (h:p.Local c err) (v) (a) :
  |p.fare v (.step c a) - a * ∑ i,p.rate (c.slot i)| <= |a| * err:=by
 let r := ∑ i,p.rate (c.slot i)
 have high (x):p.fare none (.step c x)<=x*r + |x| * err:=by
  obtain ⟨y,n,t⟩:∃ y, |y| <= 1/\x = |x| * y:=by
   rcases le_total 0 x with l|l
   · exact ⟨1,by simp,by simp [abs_of_nonneg l]⟩
   · exact ⟨-1,by simp,by simp [abs_of_nonpos l]⟩
  have u:p.fare none (.step c y)<=y*r+err:=by
   rw [show y*r = ∑ i,y*p.rate (c.slot i) from Finset.mul_sum ..]
   exact h.upper λ _=>n
  conv_lhs=>rw [t,h.fare_step _ _ (abs_nonneg x)]
  refine (mul_le_mul_of_nonneg_left u (abs_nonneg x)).trans ?_
  rw [mul_add, <- mul_assoc, <- t]
 have mix (x y z) (e:z=x+y) :
   p.fare v (.step c z)<=p.fare v (.step c x)+(y*r + |y| * err) :=
  (h.merge (Tape.step_stitch _ _ _ _ e.le)).trans (add_le_add le_rfl (high y))
 have l:=mix a (-a) 0 (by simp)
 have u:=mix 0 a a (by simp)
 have zz:p.fare v (.step c 0)=0:=h.fare_zero _
 rw [abs_neg] at l
 exact abs_le.mpr ⟨by linarith,by linarith⟩
variable {z:Input} {c d:Stage z} {v:Mode z} (ω:Oracle.Eye)
def tapes (c:Stage z) (v:Mode z):Obj.{1} :=
 (by refine obj (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) v (typeV (pushV emptyV (prev here)))) ?_;exact (λρ=>Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)))
abbrev Reel (c:Stage z) (v:Mode z):Type 1:=tapes c v
namespace Reel
def step (c:Stage z) (v:Mode z) (a:(fixed ℝ)):Reel c v:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) _ (d := ?_)).pick ?_;(constructor;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl)));exact (λρ=>Tape.step ρ.1.2 ρ.2))
def reader (x:Reel c v):Oracle.Read :=
 (by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) v (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) (prev here)) here))) _).pick ?_;exact (λρ w=>Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2))
def fare (x:Reel c v):z.G.R:=score z ω x.reader
lemma bounded (x:Reel c v):Oracle.Bounded x.reader:=by
 refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) v (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) (prev here)) here))) _ (d := ?_)).use ?_
 · constructor;apply boundedWire;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)
 rintro ⟨⟨⟨⟨_,F⟩,c⟩,v⟩,x⟩
 exact F.reader.quote_capped _
lemma reads_step (h:c.Sound) (v) {a} (ha:z.G.Mod a) :
  Reads z ω (step c v a).reader (z.G.res a*c.rate ω):=by
 refine ((h.rate_reads ω).mul ha).pull (bounded _) h.on ?_
 intro w hw
 have g :
   |(step c v a).reader w - (a•c.rateRead) w| <= |a| * z.M⁻¹:=by
  rw [Arr.smul_apply,internal_abs,internal_abs]
  (revert hw;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) w constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl));(apply leAt;(apply mapV;(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl))));(apply mapV₂;(apply mapV;(apply backV;exact here;rfl;rfl));(apply mapV;(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl))))));rintro ⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,a⟩,w⟩ hw);exact span hw.db _ _
 have:(AlmostEq z.G.v ((step c v a).reader w - (a•c.rateRead) w) 0):=AlmostEq.ofTiny (((maxPress z).invTiny.tiny_by ha.abs).of_abs_bound g)
 (apply AlmostEq.balance this;linarith only [])
def Clamp (x:Reel c v) (a:(fixed ℝ)):=(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) a constV) ?_;exact (λρ=>Block.Clamp (Tape.block ρ.1.2) ρ.2))
def Clean (x:Reel c v) :=
 (show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) ?_;exact (λρ=>Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t))
structure Good (x:Reel c v):Prop where
 sound:c.Sound
 clean:x.Clean
 clamp:∃ a,z.G.Mod a/\x.Clamp a
variable {x y:Reel c v}
lemma Good.reads (h:x.Good):Reads z ω x.reader (x.fare ω):=by
 obtain ⟨a,u,e⟩:=h.clamp
 refine reads_span (reads_step ω h.sound v u.neg) (reads_step ω h.sound v u)
  (bounded x) ?_
 (revert e;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) a constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply andV;(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply mapV;(apply backV;exact here;rfl;rfl));rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl)));rfl))));rintro ⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,x⟩,a⟩ e)
 exact λw=>⟨(F.reader.blanket w).fare_mono (Tape.clamp_lower e),
  (F.reader.blanket w).fare_mono (Tape.clamp_upper e)⟩
lemma Good.mono (h:x.Good) (k:y.Good) (le:(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) ?_;exact (λρ=>Tape.scene ρ.1.2<=Tape.scene ρ.2))) :
    x.fare ω<=y.fare ω:=by
  refine (h.reads ω).bound (k.reads ω) ?_
  (revert le;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl))));rintro ⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,x⟩,y⟩ le);exact λw=>(F.reader.blanket w).fare_mono le
lemma good_step (h:c.Sound) (v) {a} (ha:z.G.Mod a):(step c v a).Good:=by
 refine ⟨h, ?_, |a|,by (exact Grow.absLeft ha), ?_⟩
 · (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,v⟩,c⟩,a⟩);intro x hx;exact (Test.notMem_zero hx).elim
 · (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,v⟩,c⟩,a⟩);exact ⟨λ _=>le_rfl,λ _ hx=>(Test.notMem_zero hx).elim⟩
lemma fare_step (h:c.Sound) (v) {a} (ha:z.G.Mod a) :
  (step c v a).fare ω=z.G.res a*c.rate ω :=
 (reads_step ω h v ha).score_eq
lemma Reads_fare {a:z.G.R} (r:Reads z ω x.reader a):x.fare ω=a:=r.score_eq
end Reel
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
variable {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {x y z w:I->V.Flag}
def d2 (x y:I->V.Flag):=ravg λi=>e (x i) (y i)
set_option synthInstance.maxSize 2048 in
lemma legal_d2:Legal (@d2 G κ C):=by unfold d2;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_fun λJ_4 r_3 x_4 a=>plot_fun λJ_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof λi=>x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_proof λi=>instHFiniteOfTestable)) (plot_proof λi=>x_3 (ieval r_3 (ieval r_4 i)))) (plot_fun λJ_6 r_5 x_6 a=>Plot.app (Plot.app (Plot.app (legal_e J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))) ‹Plot x_6›))
@[simp] theorem d2_self:d2 x x=0:=by simp [d2]
lemma d2_sym (x y:I->V.Flag):d2 x y=d2 y x:=by
 unfold d2;congr 1;funext;rw [e_comm]
lemma legE (lx:Legal x) (ly:Legal y):Legal (λi=>e (x i) (y i)) :=
 legal_fun λQ _ hi=>((legal_e.map (legal_auto V Q)).app (lx.map hi)).app (ly.map hi)
lemma d2_nn (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _):0<=d2 x y:=by
  unfold d2;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (legE lx ly)) True.intro ?_;intro;exact e_nonneg ..
lemma via (x y z:I->V.Flag)
 (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _) (lz:Legal z:=by exact byPlot _) :
 d2 x z<=2*d2 x y+2*d2 y z:=by unfold d2;refine Sums.pointwise _ _ false (Sums.self _ _ (legE lx lz)) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (legE lx ly))) (Sums.mul_left _ _ (Sums.self _ _ (legE ly lz)))) True.intro ?_;intro;exact e_via ..
lemma compose (x y:I->V.Flag) (p:HPerm I)
  (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _) :
  d2 (λi=>x (p i)) (λi=>y (p i))=d2 x y :=
 ravg_equiv p (λi=>e (x i) (y i)) (legE lx ly)
lemma cost_via (x y:I->V.Flag) (p:HPerm I)
  (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _) :
  cost x p<=4*cost y p+6*d2 x y:=by
 change d2 x (λi=>x (p i))<=4*d2 y (λi=>y (p i))+_
 have xp:Legal (λi=>x (p i)):=legal_fun λQ _ hi=>lx.map ((permAt.map (legal_auto p Q)).app hi)
 have yp:Legal (λi=>y (p i)):=legal_fun λQ _ hi=>ly.map ((permAt.map (legal_auto p Q)).app hi)
 have e:=via y (λi=>y (p i)) (λi=>x (p i)) ly yp xp
 rw [compose y x p ly lx,d2_sym y x] at e
 linarith only [via x y (λi=>x (p i)) lx ly xp,e]
private lemma young {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
   {t a b p q:K} (ht:0<t) (l:a-b<=p+q) (r:b-a<=p+q) :
   |a^2-b^2| <= (a^2+b^2)/t+t*(p^2+q^2):=by
 have h:=sq_le_sq' (show -(p+q)<=a-b by linarith) l
 rw [abs_le]
 constructor <;> field_simp
 · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
    sq_nonneg (t*(a-b)+(a+b)),sq_nonneg (a-b),sq_nonneg (t*(p-q))]
 · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
    sq_nonneg (t*(a-b)-(a+b)),sq_nonneg (a-b),sq_nonneg (t*(p-q))]
lemma via_soft {t:G.R} (ht:0<t) (x y z w:I->V.Flag)
  (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _)
  (lz:Legal z:=by exact byPlot _) (lw:Legal w:=by exact byPlot _) :
  |d2 x y - d2 z w| <= (d2 x y+d2 z w)/t+t*(d2 x z+d2 y w):=by
 have h i : |e (x i) (y i) - e (z i) (w i)| <= (e (x i) (y i)+e (z i) (w i))/t
   + t*(e (x i) (z i)+e (y i) (w i)):=by
  apply young ht
  · linarith only [(x i).d_triangle (z i) (y i),(z i).d_triangle (w i) (y i),(w i).d_comm (y i)]
  · linarith only [(z i).d_triangle (x i) (w i),(x i).d_triangle (y i) (w i),(z i).d_comm (x i)]
 unfold d2;rw [abs_le];constructor
 · refine Sums.pointwise _ _ false (Sums.neg _ (Sums.add _ (Sums.div _ _ (Sums.add _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE lz lw)))) (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ (legE lx lz)) (Sums.self _ _ (legE ly lw)))))) (Sums.sub _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE lz lw))) True.intro ?_;intro i;exact (abs_le.mp (h i)).1
 · refine Sums.pointwise _ _ false (Sums.sub _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE lz lw))) (Sums.add _ (Sums.div _ _ (Sums.add _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE lz lw)))) (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ (legE lx lz)) (Sums.self _ _ (legE ly lw))))) True.intro ?_;intro i;exact (abs_le.mp (h i)).2
set_option synthInstance.maxSize 2048 in
def gap (x y z w:I->V.Flag) :=
 d2 x y+d2 y z+d2 z w+d2 w x - d2 x z - d2 y w
set_option synthInstance.maxSize 2048 in
lemma legal_gap:Legal (@gap G κ C):=by
 refine legal_fun λ _ _ hv=>plot_fun λ _ r _ hi=>plot_fun λ _ s _ ht =>
  plot_fun λ _ t _ hn=>plot_fun λ _ u _ hx=>plot_fun λ _ v _ hy =>
  plot_fun λ _ b _ hz=>plot_fun λ _ c _ hw => ?_
 have x:=((hx.reindex v).reindex b).reindex c
 have y:=(hy.reindex b).reindex c
 have z:=hz.reindex c
 have D:=(((legal_d2.map (((((((hv.reindex r).reindex s).reindex t).reindex u).reindex v).reindex b).reindex c)).app
  ((((((hi.reindex s).reindex t).reindex u).reindex v).reindex b).reindex c)).app (((((ht.reindex t).reindex u).reindex v).reindex b).reindex c)).app ((((hn.reindex u).reindex v).reindex b).reindex c)
 exact (Scale.legal_sub.map ((Scale.legal_sub.map ((Scale.legal_add.map
  ((Scale.legal_add.map ((Scale.legal_add.map ((D.app x).app y)).app ((D.app y).app z))).app
   ((D.app z).app hw))).app ((D.app hw).app x))).app ((D.app x).app z))).app ((D.app y).app hw)
lemma gap_nn (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _)
    (lz:Legal z:=by exact byPlot _) (lw:Legal w:=by exact byPlot _):0<=gap x y z w:=by
  unfold gap d2;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE ly lz))) (Sums.self _ _ (legE lz lw))) (Sums.self _ _ (legE lw lx))) (Sums.self _ _ (legE lx lz))) (Sums.self _ _ (legE ly lw))) True.intro ?_;intro;exact Flag.quadGap_nonneg ..
lemma gap_step (dim:V.dim=1) {ε:G.R} {a b:I->V.Flag}
  (ha:∀ i,(a i).Within 0 1) (hb:∀ i,(b i).Within 0 1)
  (ma:∀ i,(a i).d ((x i).mid (w i))<=ε)
  (mb:∀ i,(b i).d ((y i).mid (z i))<=ε)
  (la:Legal a:=by exact byPlot _) (lb:Legal b:=by exact byPlot _)
  (lx:Legal x:=by exact byPlot _) (ly:Legal y:=by exact byPlot _)
  (lz:Legal z:=by exact byPlot _) (lw:Legal w:=by exact byPlot _) :
  d2 a b<=(d2 x y+d2 w z)/2 - gap x y z w/4+4*ε:=by
 unfold gap d2
 refine Sums.pointwise _ _ false (Sums.self _ _ (legE la lb)) (Sums.add _ (Sums.sub _ (Sums.div _ _ (Sums.add _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE lw lz)))) (Sums.div _ _ (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (legE lx ly)) (Sums.self _ _ (legE ly lz))) (Sums.self _ _ (legE lz lw))) (Sums.self _ _ (legE lw lx))) (Sums.self _ _ (legE lx lz))) (Sums.self _ _ (legE ly lw))))) (Display.probability _ _ _ rfl)) True.intro ?_;intro i
 have k:=perturb dim (ha i) (hb i) (add_le_add (ma i) (mb i))
 have m:=(x i).d_mid_quad (y i) (w i) (z i)
 unfold Flag.quadGap at m
 rw [(z i).d_comm (x i)] at m
 unfold e at *
 rw [(z i).d_comm (w i),(w i).d_comm (x i)]
 linarith only [k,m]
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} {c d:Stage z} {v:Mode z} (ω:Oracle.Eye)
lemma Stage.Sound.pure_all (h:c.Sound) :
  (show Prop from by refine pred (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) ?_;exact (λρ=>SlotList.All ρ.2.toSlotList (Catalog.Slot.All (Inv.Palette.Good ρ.1.2.toPalette)))):=by
 have p:=h.pure
 (revert p;refine (askWire (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) _).use ?_;rintro ⟨⟨_,F⟩,c⟩ p)
 intro i;obtain ⟨t,g,e⟩:=p i;rw [e];exact g
namespace Reel
variable {x:Reel c v} {y:Reel d v}
def prod (x:Reel c v) (y:Reel d v):Reel (c.prod d) v:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) d (typeV (pushV emptyV (prev (prev here))))) x (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev here)) (prev (prev (prev here)))))) _ (d := ?_)).pick ?_;(constructor;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl)));exact (λρ=>Tape.prod ρ.1.2 ρ.2))
lemma Clamp.mono {a b} (h:x.Clamp a) (l:a<=b):x.Clamp b:=by
 (revert l;revert h;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) a constV) b constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl));(apply impV;(apply leAt;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl)))));rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,v⟩,c⟩,x⟩,a⟩,b⟩ h l)
 exact ⟨λi=>(h.1 i).trans l,h.bounded.mono l⟩
lemma Good.clamp_M (h:x.Good):x.Clamp z.M :=
 let ⟨_,u,e⟩:=h.clamp
 e.mono (pressBound u)
lemma Good.prod (h:x.Good) (k:y.Good):(x.prod y).Good:=by
 refine ⟨h.sound.prod k.sound, ?_, ?_⟩
 · have a:=h.clean
   have b:=k.clean
   (revert b;revert a;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) d (typeV (pushV emptyV (prev (prev here))))) x (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev here)) (prev (prev (prev here)))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)))));rintro ⟨⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,d⟩,x⟩,y⟩ a b);exact a.pull.add b.pull
 · obtain ⟨a,u,l⟩:=h.clamp;obtain ⟨b,t,m⟩:=k.clamp
   refine ⟨max a b,u.max t, ?_⟩
   have l':=l.mono (le_max_left a b)
   have m':=m.mono (le_max_right a b)
   (revert m';revert l';refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) d (typeV (pushV emptyV (prev (prev here))))) x (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev here)) (prev (prev (prev here)))))) a constV) b constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl)));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl)));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl))))));rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,d⟩,x⟩,y⟩,a⟩,b⟩ l' m')
   exact l'.prod m'
private lemma sumBoolBound {u v b:ℝ} (g:Bool->ℝ)
  (h : |u - ∑ i,g i| <= b) (e:u=v) : |v - (g true+g false)| <= b:=by
 rwa [e,Fintype.sum_bool] at h
lemma Good.prod_on (h:x.Good) (k:y.Good) :
    On z λw => |(x.prod y).reader w - (x.reader w+y.reader w)| <= z.M⁻¹:=by
  have a:=twoPress z
  unfold On
  have u:=h.clean
  have v':=k.clean
  have b:=h.clamp_M
  have e:=k.clamp_M
  have s:=(h.sound.prod k.sound).size
  have p:=h.sound.pure_all
  have q:=k.sound.pure_all
  simp only [internal_abs]
  (revert a;revert q;revert p;revert s;revert e;revert b;revert v';revert u;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) d (typeV (pushV emptyV (prev (prev here))))) x (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev here)) (prev (prev (prev here)))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev here);rfl;rfl));(apply impV;(apply leAt;apply constV;(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);rfl;rfl));(apply someV;(case h=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl)));(case k=>intro;apply laterV;(apply andV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply hereD <;> rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply hereD <;> rfl);(apply backV;exact here;rfl;rfl));(apply leAt;(apply mapV;(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl))));(apply mapV;(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);rfl;rfl))));rfl)));rfl)))))))))));rintro ⟨⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,d⟩,x⟩,y⟩ u v' b e s p q a)
  let f:=λt:Bool=>if t then x.block else y.block
  have j:Block.Same (.pi f) (x.prod y).block:=by
    rw [← Block.pile_eq,Tape.prod_block];simp [f]
  let t:F.toPalette.Joint :=
    { v:=v
      list := .ofFamily f
      size:=by rw [SlotList.size_ofFamily,Fintype.card_bool];exact_mod_cast a
      total:=j.size.trans_le s.2
      clamp:=fun | true=>b | false=>e
      good:=fun | true=>p | false=>q }
  refine ⟨.add t, ?_,λw hw => ?_⟩
  · exact fun | true=>u | false=>v'
  · let g:=(F.reader.table w).cost v
    change |g (.pi f) - ∑ i,g (f i)| <= _ at hw
    have e:g (.pi f)=g (x.prod y).block:=j.cost (F.reader.blanket w).toInvariant
    exact sumBoolBound (λi=>g (f i)) hw e
end Reel
structure Record (x:Reel c v) (a:z.G.R):Prop where
 good:x.Good
 reads:Reads z ω x.reader a
lemma Reel.Good.record {x:Reel c v} (h:x.Good):Record ω x (x.fare ω) :=
 ⟨h,h.reads ω⟩
lemma Stage.Sound.step (h:c.Sound) (v) {a} (ha:z.G.Mod a) :
  Record ω (.step c v a) (z.G.res a*c.rate ω) :=
 ⟨Reel.good_step h _ ha,Reel.reads_step _ h v ha⟩
lemma Stage.Sound.zero (h:c.Sound) (v) :
 Record ω (.step c v 0) 0:=by simpa using h.step ω v z.G.mod_zero
variable {ω}
namespace Record
variable {x:Reel c v} {y:Reel d v} {a b:z.G.R}
lemma fare (h:Record ω x a):x.fare ω=a:=h.reads.score_eq
lemma prod (h:Record ω x a) (k:Record ω y b) :
  Record ω (x.prod y) (a+b):=by
 refine ⟨h.good.prod k.good,(h.reads.add k.reads).pull (Reel.bounded _)
  (h.good.prod_on k.good) ?_⟩
 intro w e
 rw [Arr.add_apply];exact ((maxPress z).invTiny.of_abs_bound e)
lemma same (h:Record ω x a) (k:Record ω y b) (s:(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) d (typeV (pushV emptyV (prev (prev (prev here)))))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) here) (prev (prev (prev here)))))) ?_;exact (λρ=>Block.Same (Tape.block ρ.1.1.2) (Tape.block ρ.2)))) :
    a=b:=by
  refine (λ(hh:∀ w,x.reader w=y.reader w)=>h.reads.eq k.reads on_true λw _=>hh w) ?_
  (revert s;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) d (typeV (pushV emptyV (prev (prev here))))) x (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev here)) (prev (prev (prev here)))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl))));rintro ⟨⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,d⟩,x⟩,y⟩ s);exact λw=>s.cost (F.reader.blanket w).toInvariant
lemma same_read (h:Record ω x a) (k:Record ω y b)
  (s:∀ w,x.reader w=y.reader w) :
  a=b :=
 h.reads.eq k.reads on_true λw _=>s w
lemma stitch (h:Record ω x a) (k:Record ω y b) {e v'} {p:Reel e v'} {u}
  (l:Record ω p u) (s:∀ w,window c w->x.reader w<=y.reader w+p.reader w) :
  a<=b+u :=
 h.reads.le (k.reads.add l.reads) h.good.sound.on λw g=>by
  rw [Arr.add_apply];exact s w g
lemma mono (h:Record ω x a) {y:Reel c v} (k:Record ω y b)
  (s:(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))) y (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev (prev here))))) ?_;exact (λρ=>Tape.scene ρ.1.2<=Tape.scene ρ.2))):a<=b:=by
 rw [← h.fare, <- k.fare]
 exact h.good.mono _ k.good s
end Record
end Press
namespace Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
structure Shot (X:Type) where
 Dest:Type
 fn:X->Dest
instance {X:Type}:CoeFun (Shot X) (λf=>X->f.Dest):=⟨Shot.fn⟩
variable {z:Input}
def scans (c:Stage z):Obj.{1}:=(by refine obj (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) ?_;exact (λρ=>Shot ρ.2.Ω))
abbrev Scan (c:Stage z):Type 1:=scans c
namespace Scan
variable (ω:Oracle.Eye) {c d:Stage z}
def tap (f:Scan c) (v:Mode z) (a:(fixed ℝ)):Reel c v :=
 (by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) f (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))) _ (d := ?_)).pick ?_;(constructor;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl)));exact (λρ=>Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn))
def one (f:Scan c):=f.tap (cold z) 1
lemma good (f:Scan c) (h:c.Sound) (v) {a} (ha:z.G.Mod a) :
  (f.tap v a).Good:=by
 refine ⟨h, ?_,max a 0,ha.max z.G.mod_zero, ?_⟩
 · (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) f (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,v⟩,c⟩,a⟩,f⟩);exact Qualified.exact
 · (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) f (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,v⟩,c⟩,a⟩,f⟩);apply Ctx.clamp_tap <;> simp
def h (f:Scan c):z.G.R:=f.one.fare ω
lemma recOne (f:Scan c) (hc:c.Sound):Record ω f.one (f.h ω) :=
 (good f hc _ z.G.mod_one).record _
lemma le_rate (f:Scan c) (hc:c.Sound):f.h ω<=c.rate ω:=by
 have r:=hc.step ω (cold z) z.G.mod_one;simp only [Scale.res_one,one_mul] at r
 refine (f.recOne ω hc).mono r ?_
 (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) f (typeV (pushV (pushV emptyV (prev here)) here))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,c⟩,f⟩)
 exact Tape.clamp_upper (Ctx.clamp_tap _ _ _ (by norm_num) le_rfl)
lemma scaled (f:Scan c) (hc:c.Sound) {a} (ha:z.G.Mod a) (l:0<=a) :
  Record ω (f.tap (cold z) a) (z.G.res a*f.h ω):=by
 refine ⟨good _ hc _ ha,?_⟩
 have k:=(good f hc (cold z) ha).record ω
 have e:=k.reads.eq ((f.recOne ω hc).reads.mul ha) hc.on (by
  simp only [Arr.smul_apply]
  (revert l;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) f (typeV (pushV (pushV emptyV (prev here)) here))) a constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply leAt;apply constV;(apply hereD <;> rfl));(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);apply constV;(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl))));rfl))));rintro ⟨⟨⟨⟨_,F⟩,c⟩,f⟩,a⟩ l);exact λw hw=>hw.db.fare_tap _ l _)
 rw [← e];exact k.reads
private lemma shot_lower (F:Frame) (c:Gems.Ctx F.C.tokens.Sym)
   (f:Shot c.Ω) (hf:Function.Injective f.fn) (v:Option F.K.V) (a:ℝ) :
   (Tape.step c (max a 0) (P:=Clock.ports F.K v)).scene ≤
    (Tape.tap c a f.fn (P:=Clock.ports F.K v)).scene:=by
 rcases le_total a 0 with l|l
 · rw [max_eq_right l];exact Tape.zero_le_tap ..
 · rw [max_eq_left l]
   refine (Tape.step_le ..).trans (Test.exact_le.mpr ?_)
   intro x y hxy;exact hf (hxy.eq (Tape.tap_read ..))
lemma step_like (f:Scan c) (hc:c.Sound) (hf:(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) f (typeV (pushV (pushV emptyV (prev here)) here))) ?_;exact (λρ=>Function.Injective ρ.2.fn))) (v)
    {a} (ha:z.G.Mod a) :
    (f.tap v a).fare ω=z.G.res (max a 0)*c.rate ω:=by
  have r:=hc.step ω v (ha.max z.G.mod_zero)
  have s:=(f.good hc v ha).record ω
  refine (s.mono r ?_).antisymm (r.mono s ?_)
  · (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) a constV) f (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))) _ (d := ?_)).use ?_;(constructor;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);apply constV);rfl;rfl)));rintro ⟨⟨⟨⟨⟨_,cap0⟩,v⟩,c⟩,a⟩,f⟩);exact Tape.clamp_upper (Ctx.clamp_tap _ _ _ (le_max_right ..) (le_max_left ..))
  · (revert hf;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) f (typeV (pushV (pushV emptyV (prev here)) here))) v (typeV (pushV emptyV (prev (prev here))))) a constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply mapV₂;(apply hereD <;> rfl);apply constV);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl))));rintro ⟨⟨⟨⟨⟨_,cap0⟩,c⟩,f⟩,v⟩,a⟩ hf)
    exact shot_lower cap0 c f hf v a
lemma cool (f:Scan c) (hc:c.Sound) (v)
  {a} (ha:z.G.Mod a) (l:0<=a) :
  (f.tap v a).fare ω<=z.G.res a*f.h ω:=by
 rw [← zero_add (z.G.res a*_)]
 refine ((good _ hc v ha).record ω).stitch (hc.zero ω v)
  (f.scaled ω hc ha l) ?_
 (refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) f (typeV (pushV (pushV emptyV (prev (prev here))) here))) a constV) _ (d := ?_)).use ?_;(constructor;(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl));(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);apply constV;rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl))));rfl)));rintro ⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,f⟩,a⟩)
 exact λw hw=>hw.db.merge (Tape.tap_stitch ..)
private lemma tap_gap (F:Frame) (v:Option F.K.V)
  (c:Gems.Ctx F.C.tokens.Sym) (f:Shot c.Ω) (a b:ℝ)
  (w:Oracle.World) (hw:Window F c w) :
  (F.reader.table w).fare v (.tap c b f.fn) ≤
   (F.reader.table w).fare v (.tap c a f.fn) +
   (F.reader.table w).fare none (.tap c (b-a) f.fn):=by
 apply hw.db.merge
 rw [Tape.tap_scene c b]
 exact .add
  ((Tape.step_stitch c 0 0 0 (by simp)).up (Tape.zero_le_tap ..) (Tape.zero_le_tap ..))
  (.tap a (b-a) (Tape.tap_read ..) (Tape.tap_read ..) (by linarith))
private lemma gap_reader (f:Scan c) (v:Mode z) (a b:fixed ℝ) :
  ∀ w,window c w->(f.tap v b).reader w ≤
   (f.tap v a).reader w+(f.tap (cold z) (b - a)).reader w:=by
 (refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) v (typeV (pushV emptyV here))) c (typeV (pushV emptyV (prev here)))) f (typeV (pushV (pushV emptyV (prev (prev here))) here))) a constV) b constV) _ (d := ?_)).use ?_;(constructor;(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply hereD <;> rfl));(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply mapV₂;(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl))));rfl)));rintro ⟨⟨⟨⟨⟨⟨_,F⟩,v⟩,c⟩,f⟩,a⟩,b⟩)
 exact tap_gap F v c f a b
lemma gap (f:Scan c) (hc:c.Sound) (v) {a b}
  (ha:z.G.Mod a) (hb:z.G.Mod b) (l:a<=b) :
  z.G.res a*f.h ω - (f.tap v a).fare ω ≤
   z.G.res b*f.h ω - (f.tap v b).fare ω:=by
 have t:=((good f hc v hb).record ω).stitch ((good f hc v ha).record ω)
  (f.scaled ω hc (hb.sub ha) (sub_nonneg.mpr l)) (gap_reader f v a b)
 rw [Scale.res_sub hb ha] at t
 linarith
end Scan
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Square
open NSA Growth HX HX.Obj
namespace Venue
variable {G:Scale} {k:Sig G} {H:HX G k} {I:Type}
 (P:Palette H I) (s:Set I)
 {X Y:H.Obj}
private lemma zdz (U V:X.Sub):P.part s (U⊓V)=P.part s U⊓V:=by
 refine le_antisymm (le_inf (P.part_mono s inf_le_left)
  ((P.part_le s _).trans inf_le_right)) ?_
 intro o x hx
 rw [← P.image_proj,Hom.mem_image]
 obtain ⟨hu,hv⟩:=Sub.mem_inf.mp hx
 exact ⟨x,Sub.mem_inf.mpr ⟨P.part_le _ _ hu,hv⟩,
  P.proj_of _ (P.part_mono _ le_top hu)⟩
private lemma zOH {a} (S:Yard.Stage a X) (h:S.Good) (U:X.Sub) :
  (P.pick s (S.pull U)).dim - (P.pick s (S.pull ⊥)).dim=(P.part s U).dim:=by
 have e:S.proj.image (P.part s (S.proj.preimage U))=P.part s U:=by
  rw [← P.image_proj, <- P.image_proj, <- Hom.image_comp,
   show S.proj.comp (P.proj s _)=(P.proj s _).comp S.proj from
    Hom.ext (λx=>by simp [P.natural_apply]),
   Hom.image_comp,h.image_preimage]
 rw [← e, <- Sub.leak_bot,Hom.leak_image,Sub.leak, <- zdz,
  inf_of_le_right (S.proj.preimage_mono bot_le),P.part_dim,P.part_dim]
 unfold Yard.Stage.pull
 ring
variable [H.Rolls] {B m n:G.R}
private lemma zdC (U:X.Sub) (t:G.R) :
  P.part s (U.roll t)=(P.part s U).roll t:=by
 rw [← P.image_proj, <- P.image_proj,Hom.image_roll]
private lemma half (f:Portal X Y) (v:f.Valid B)
  (h:X.Free (2*B) m) {U:X.Sub} (g:U.Free (2*B) n) :
  2*(P.part s (f.send U)).dim=(P.part s U).dim:=by
 have map:f.Maps f (P.proj s _) (P.proj s _):=by
  rintro _ _ ⟨x,rfl,rfl⟩
  exact ⟨P.proj s _ x,(P.natural_apply s _ _).symm,(P.natural_apply s _ _).symm⟩
 have ker:X.rollKer B=X.rollIm B:=by
  rw [h.ker];congr 1;ring
 have e:P.part s (f.send U)=f.send (P.part s U):=by
  rw [← P.image_proj, <- f.send_cross U,
   <- map.send_image v.injective (f.cross U) inf_le_right,P.image_proj]
  rw [Portal.cross,zdz]
  exact f.send_cross _
 have e':f.cross (P.part s U)=P.part s (f.cross U):=(zdz ..).symm
 have m:(f.cross U)⊓f.lattice.roll B=(f.cross U).roll B:=by
  rw [v.roll_cross h g le_rfl,Portal.cross,inf_assoc]
  rw [inf_of_le_right (Sub.roll_le_self ..)]
 rw [e,f.dim_send v.injective,v.image_ker,Sub.leak,e', <- zdz,m,
  zdC,Sub.dim_roll, <- zdz,Portal.cross,inf_assoc,
  inf_of_le_right (v.ker_le h le_rfl)]
 have r:=Sub.dim_roll (P.part s U) B
 rw [← zdC, <- zdz,ker, <- g.inf_rollIm h] at r
 rw [ker]
 linarith
end Venue
namespace Venue
variable {z:Station} {p:HPrime} {I:Type} [Fintype I] {P:z.H.Palette I}
 {e:(Arr (fixed I) (z.k.fin p))} (hp:z.Has p) (h:z.Seats p I e P)
 {X:z.C.Obj} {X':HPrime->z.H.Obj}
include hp h
private lemma zmr (a:z.yard.Bundle X X') (U:X.Sub) (i:I) :
    (P.part {i} (a.red p U)).dim*Fintype.card I=z.G.res z.roof.double.bar*U.dim:=by
  induction a using Yard.Back.ind with
  | label b =>
    rw [← b.dim_red hp, <- zOH P _ _ (b.good_hot hp), <- (b.good_hot hp).dim (b.label.red _ _),
      b.pull_red hp, <- b.bot hp,sub_mul,h.red,h.red]
lemma room (a:z.curve.Bundle X X') (U:X.Sub) (i:I) :
  ((P.panels.proj i _).image (a.red p U)).dim*Fintype.card I =
   z.G.res z.roof.bar*U.dim:=by
 obtain ⟨c,hc⟩:=Curve.Cover.exists_label a
 rw [hc,Curve.Cover.red_label]
 change ((P.proj {i} _).image _).dim*_=_
 have fr:=c.root.free hp
 have fu:=c.root.free_red hp U
 rw [Roof.res_double] at fr fu
 apply mul_left_cancel₀ (two_ne_zero' _)
 rw [P.image_proj, <- mul_assoc,half P _ _ (c.valid hp) fr fu,zmr hp h,Roof.res_double,
  mul_assoc]
end Venue
end Square
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle SaleRow
namespace SaleRow
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X Y:C.Obj}
lemma zEJ {n} (f:Fin (n+1)->((HX.Hom X Y))) :
    stripe (λi => -f i) = -stripe f:=by
  induction n with
  | zero=>rfl
  | succ _ ih =>
    change (-f 0).copair (stripe (λi => -f i.succ)) = -((f 0).copair (stripe (λi=>f i.succ)))
    rw [ih]
    apply HX.Hom.ext;intro x;simp;abel
end SaleRow
namespace Curve.Bundle
variable {z:Station} {X Y:z.C.Obj} {X' X₀ Y':HPrime->z.H.Obj}
def rack (a:z.curve.Bundle X X') :
    (n:ℕ)->z.curve.Bundle (tuple n X) (λp=>tuple n (X' p))
  | 0=>a
  | n+1=>a.prod (a.rack n)
variable {a:z.curve.Bundle X X'} {a₀:z.curve.Bundle X X₀} {b:z.curve.Bundle Y Y'}
lemma Shrink.rack {f} (h:a.Shrink a₀ f) (n) :
    (a.rack n).Shrink (a₀.rack n) (λp=>block n (f p)):=by
  induction n with
  | zero=>exact h
  | succ _ ih=>exact h.prod ih
lemma zB2 {p n} {f:Fin (n+1)->_} {f':Fin (n+1)->_}
    (h:∀ i,a.Spec b p (f i) (f' i)) :
    (a.rack n).Spec b p (stripe f) (stripe f'):=by
  induction n with
  | zero=>exact h 0
  | succ _ ih=>exact (h 0).copair (ih (λi=>h i.succ))
end Curve.Bundle
namespace Station
inductive Bench (z:Station) :
    {X T:z.C.Obj} -> {X':HPrime->z.H.Obj}->z.curve.Bundle X X'→((HX.Hom T X))->Prop
  | mk {X X'} (c:Cover z.yard X X') (s:c.Straight):Bench z c.label c.base.cold.proj
namespace Bench
variable {z:Station} {X Y T R:z.C.Obj} {X' Y':HPrime->z.H.Obj}
 {a:z.curve.Bundle X X'} {b:z.curve.Bundle Y Y'} {f:(HX.Hom T X)} {g:(HX.Hom R Y)}
 (h:z.Bench a f)
include h
lemma prod (k:z.Bench b g):z.Bench (a.prod b) (f.prod g):=by
 obtain ⟨c,s⟩:=h
 obtain ⟨d,t⟩:=k
 rw [c.prod_label]
 exact .mk _ (s.prod t)
lemma rack (n):z.Bench (a.rack n) (block n f):=by
  induction n with
  | zero=>exact h
  | succ _ ih=>exact h.prod ih
lemma pole_le (k:z.Bench b g) (m:(HX.Hom X Y)) :
  (AlmostLE z.h.v ((a.pole b m+b.vol:z.G.R)) (z.height ((f.prod g).preimage m.graph).zone)):=by
 obtain ⟨_,s⟩:=h
 obtain ⟨_,t⟩:=k
 exact s.pole_le t m _
end Bench
end Station
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Rules
variable{G L:TD}{kx:Sig G}{ky:Sig L}{C:HX G kx}{D:HX L ky}{X Y Z:C.Obj}{x y z:D.Obj}{t:Tune G L}{a:Portal t X x}{b:Portal t Y y}{c:Portal t Z z}{F:(WD X Y)}{f:(WD x y)}{U U':X.Sub}{u u':x.Sub}{V:Y.Sub}
variable{v:y.Sub}
lemma and {A B P Q} (h:Sends t A P) (k:Sends t B Q):
 Sends t (A/\B) (P/\Q):=λp=>⟨h p.1,k p.2⟩
lemma sub_eq (h:a.Matches U u) (k:a.Matches U' u'):
 Sends t (U=U') (u=u'):=h.eq k
lemma sub_le (h:a.Matches U u) (k:a.Matches U' u'):
 Sends t (U<=U') (u<=u'):=h.le k
lemma map_eq {H g} (h:a.Maps b F f) (k:a.Maps b H g):
 Sends t (F=H) (f=g):=h.eq k
lemma span_eq {A B m n} (h:t.Span A m) (k:t.Span B n):
 Sends t (A=B) (m=n):=h.eq k
lemma span_le {A B m n} (h:t.Span A m) (k:t.Span B n):
 Sends t (A<=B) (m<=n):=h.le k
lemma epi(h:a.Maps b F f):Sends t F.Surjective f.Surjective:=h.epi
lemma bij(h:a.Maps b F f):Sends t F.Bijective f.Bijective:=h.bij
lemma kK {W w} {d:Portal t W w}
  {H:(WD Z W)} {g:(WD z w)}
  {P:(WD U.obj Z)} {p:(WD u.obj z)}
  {Q:(WD V.obj W)} {q:(WD v.obj w)}
  (hU:a.Matches U u) (hV:b.Matches V v)
  (h:a.Maps b F f) (k:c.Maps d H g)
  (l:hU.obj.Maps c P p) (r:hV.obj.Maps d Q q):
  Sends t (Mounts F H P Q) (Mounts f g p q):=by
 rintro ⟨s,e⟩
 exact ⟨(h.image hU).le hV s,
  (r.comp (h.subMap hU hV s _)).eq (k.comp l) e⟩
lemma free [C.Rolls] [D.Rolls] (h:a.Gentle) (k:a.Matches U u)
  {B s M m} (d:t.Fix B s) (n:t.Span M m):
  Sends t (U.Free B M) (u.Free s m) :=
 h.free k d n
end Rules
namespace Render
variable{z:Plates false}{r:Scope z.toParams}{b:KitParts r.drop}(f:Render z r b)
lemma S6 {A x} (h:f.tune.Fix A x):
  f.tune.Span (z.unit*A) (b.out.unit*x):=by
 unfold Tune.Span
 rw [← f.unit,WU _ A,mul_div_cancel_right₀ _ f.tune.pos.ne',f.one,FU]
 exact h
lemma fix_B:f.tune.Fix z.B b.out.B:=by
 refine f.tune.fix_res ?_
 exact z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.le.trans r.bigger.le)
lemma middle (x p) {U u} (h:(f.V x).Matches U u):
  (f.Vy x p).Matches (z.onMiddle p U) (b.out.onMiddle p u):=by
 exact(f.slice x p).image ((f.film x p).inc.preimage (f.double x p h))
end EllipticRank.Low.Render
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
section
variable{G L:TD}{kx:Sig G}{ky:Sig L}{C:HX G kx}{D:HX L ky}{X:C.Obj}{x:D.Obj}{t:Tune G L}
lemma so (a:Portal t X x) {P:RadialView X} {p:RadialView x} {l r}
  (h:∀ b,a.Maps a (P b) (p b)) (k:LD p):
  Sends t (P.On l r) (p.On l r) :=
 λe=>⟨k,
  λi j=>((h i).comp (h j)).eq (h _) (e.comp i j),
  (h l).eq (a.zero a) e.left,(h r).eq a.id e.right⟩
open Classical in
lemma zBE (A:Prop) [Decidable A]
  {u v:G.R} {c d:L.R} (h:t.Span u c) (k:t.Span v d):
  t.Span (if A then u else v) (if A then c else d):=by
 split <;> assumption
end
structure Crew (z:Plates true):Prop where
 fly_mask_le {s p m}:
  z.Live s->z.Has p->z.Valid m -> ∀ U f,(z.fly s p m m (z.mask f)).image U<=U
 Y_off {s}:¬ z.Live s -> ∀ p m,z.Y s p m=z.Vy s.mu p
 ht_v (x:(ND ℝ)):z.height (z.v x)=0
 vx_desc {x y A}:z.Pass x y A →
  ∃ h:Descends (z.V x) (z.V y) (z.track A),z.vx x y A=h.hom
 vy₂_desc {p x y A}:z.Has p->z.Pass x y A →
  ∃ h:Descends (z.V₂ x p) (z.V₂ y p) (z.track A),z.vy₂ p x y A=h.hom
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
include F
lemma flies {s p m n A}:
  z.Flies s p m n A↔o.out.Flies s p m n A:=by
 unfold Plates.Flies
 rw[F.permit]
lemma pass {x y A} (h:o.out.Pass x y A):z.Pass x y A :=
 ⟨h.left,h.right,h.ok,h.covers⟩
lemma mod {x} (h:o.out.G.Mod x):z.G.Mod x:=by
 change ρ.L.Mod x at h
 (exact ddY h ρ.le)
end EllipticRank.Low.Render
end
namespace RankCircuits.Square
open NSA Growth HX HX.Obj
namespace SaleRow
variable{G:TD}{κ:Sig G}{C:HX G κ}{X Y W Z:C.Obj}
section
open Knobs
def glue (x y w:κ.Wire):
  κ.Arr (Knobs.prod (Knobs.prod x w) (Knobs.prod y w)) (Knobs.prod (Knobs.prod x y) w) :=
 ((fst x w).prod (fst y w)).pair
  (((snd x w).comp (fst ..))+((snd y w).comp (snd ..)))
private lemma Ss {x y w:κ.Wire} {o}
 (a:C.Pin o x) (b:C.Pin o y) (c d:C.Pin o w):
 C.act (glue x y w) ((a.pair c).pair (b.pair d)) =
  (a.pair b).pair (c+d):=by simp[glue]
end
private lemma pin_eq {o} (f:(WD X Z)) (g:(WD W Z)) (a:C.Pin o X.wire) (c:C.Pin o W.wire):
   (((f.copair g).ker.zone).contains (a.pair c)) ↔
    ∃ h k,f (X.view a h)+g (W.view c k)=0:=by
 constructor
 · intro m
   obtain ⟨h,k⟩:((X.num).contains a)/\((W.num).contains c):=by
    simpa using Zone.mem_prod.mp ((f.copair g).ker.hi m)
   use h,k
   have:(((f.copair g).ker).contains ((X.view a h).pair (W.view c k))):=by
    rwa [El.pair_view,Sub.view_mem]
   simpa [-El.pair_view] using this
 · rintro ⟨h,k,e⟩
   have:(((f.copair g).ker).contains ((X.view a h).pair (W.view c k))):=by
    simpa [-El.pair_view]
   rwa[El.pair_view,Sub.view_mem] at this
private lemma zfu {o} (f:(WD X Z)) (g:(WD Y Z)) (k:(WD W Z))
   (a:C.Pin o X.wire) (b:C.Pin o Y.wire) (c:C.Pin o W.wire):
   ((((f.copair g).copair k).ker.zone).contains ((a.pair b).pair c)) ↔
    ∃ a' b' c',f (X.view a a')+g (Y.view b b')+k (W.view c c')=0:=by
 rw [pin_eq]
 constructor
 · rintro ⟨m,h,e⟩
   obtain ⟨r,s⟩:((X.num).contains a)/\((Y.num).contains b):=by simpa using Zone.mem_prod.mp m
   use r,s,h
   rw [← El.pair_view _ _ r s] at e
   simpa [-El.pair_view] using e
 · rintro ⟨r,s,h,e⟩
   refine ⟨Zone.mem_prod.mpr (by simp [r,s]),h,?_⟩
   rw [← El.pair_view _ _ r s]
   simpa[-El.pair_view]
lemma qFD (f:(WD X Z)) (g:(WD Y Z)) (k:(WD W Z)) (surj:k.Surjective):
   ((f.copair g).copair k).ker.zone =
     ((f.copair k).ker.zone.prod (g.copair k).ker.zone).image
      (glue X.wire Y.wire W.wire):=by
 apply UJ
 · intro o x
   rw [← x.eta, <- x.fst.eta]
   generalize x.fst.fst=a
   generalize x.fst.snd=b
   generalize x.snd=c
   rw [zfu,db6]
   rintro ⟨r,s,t,e⟩
   obtain ⟨d,h,eq⟩:=Obj.exists_view.mp (surj (-f (X.view a r)))
   refine ⟨(a.pair d).pair (b.pair (c - d)),Zone.mem_prod.mpr ?_, ?_⟩
   · rw [dc9,ddr,pin_eq,pin_eq]
     refine ⟨⟨r,h,by rw [eq,add_neg_cancel]⟩,s,W.num.sub_mem t h, ?_⟩
     rw [← Obj.sub_view (h:=t) (k:=h),Hom.apply_sub,eq,sub_neg_eq_add,
      <- ddv,GV _ (f _),← ddv]
     exact e
   · rw [Ss,GV,sub_add_cancel]
 · intro o x m
   obtain ⟨p,u,rfl⟩:=Zone.mem_image.mp m
   rw [← p.eta,← p.fst.eta,← p.snd.eta] at u ⊢
   rw [Zone.mem_prod,dc9,ddr,pin_eq,pin_eq] at u
   obtain ⟨⟨r,t,e⟩,s,h,d⟩:=u
   rw [Ss,zfu]
   use r,s,W.num.add_mem t h
   rw[← Obj.add_view (h:=t) (k:=h),Hom.apply_add,add_add_add_comm,e,d,add_zero]
end SaleRow
section
open SaleRow
namespace Plates
variable{plain:Bool}(z:Plates plain){n:ℕ}{s:Slot}{x y:(ND ℝ)}
lemma QY (A:Fin 1->z.branch):
  z.MMN s x y A=z.MM s x y (A 0) :=
 z.zsh ..
lemma PY (surj:(z.ev s y).Surjective) (A:Fin (n+2)->z.branch):
  z.MMN s x y A =
   ((z.MM s x y (A 0)).prod (z.MMN s x y (λi=>A i.succ))).image
    (glue z.w (cord z.w n) z.w):=by
 rw [← z.zsh]
 exact qFD (z.column s x (A 0)) (stripe (λi=>z.column s x (A i.succ))) _ surj
lemma qbD {t:Slot} {x' y':(ND ℝ)}
   (surj:(z.ev s y).Surjective) (surj':(z.ev t y').Surjective)
   (A:Fin (n+1)->z.branch)
   (h:∀ i,z.MM s x y (A i)=z.MM t x' y' (A i)):
   z.MMN s x y A=z.MMN t x' y' A:=by
 induction n with
 | zero =>
   exact (z.QY A).trans ((h 0).trans (z.QY A).symm)
 | succ _ ih =>
   exact (z.PY surj A).trans (Eq.trans (by rw [h,ih _ (λi=>h i.succ)])
     (z.PY surj' A).symm)
end Plates
end
end OAI.NumberTheory.RankCircuits.Square
end
