import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Sharp_Protocols_IField
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P002
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P015
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P046
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P047
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P052
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P059
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open HX
variable {plain:Bool}
namespace NF
def coherentCore (k:NF) {p:HPrime} {I:NSA.Obj.{0}} (A:Arr (k.fin p) (Arr k.Gal (k.mat I I))):Prop :=
  readProp ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)))×(Type 0)))×(FinEmb ρ.1.1.2.K ρ.1.2→(ρ.1.1.2.K ≃ₐ[ℚ] ρ.1.1.2.K)→Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>∀ (v:FinEmb ρ.1.1.1.2.K ρ.1.1.2) g σ,IsInertia v g→ρ.2 v (g*σ)=ρ.2 v σ) (push _ _ (Arr (fin k p) (Arr (Gal k) (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) I) A)
end NF
end OAI.NumberTheory.RankCircuits.Square
end
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→PE27,AlmostLE→PL27,Much→PM27
namespace OAI.NumberTheory.RankCircuits
open NSA (Hy Arr ProdObj)
noncomputable section
namespace NSA.Pin27
section
open ShelfModel Transfer Transfer.Prog
variable {A B C:Type*} {j:Stage} {x:Hy A} {y:Hy B} {a:Sample→ A} {b:Sample→ B}
def env (x:Hy A):=push Unit (λ _=>A) (fixed A) empty x
def env₂ (x:Hy A) (y:Hy B):=
 push _ (λ _=>B) (fixed B) (env x) y
lemma model (h:Rep j x a):
  Models j (env x) (λ i=>⟨(),a i⟩):=
 models_push _ (λ _=>A) (fixed A) empty x _ a models_empty h
lemma model₂
  (h:Rep j x a) (k:Rep j y b):
  Models j (env₂ x y) (λ i=>⟨⟨(),a i⟩,b i⟩):=
 models_push _ (λ _=>B) (fixed B) (env x) y _ b (model h) k
abbrev map (f:A→ B):=Lift.map f
abbrev map₂ (f:A→ B→ C):=Lift.map₂ f
def typeOf (f:A→ Type*) (x:Hy A):Obj:=
 readType _ (λ p:(Σ _:Unit,A)=>f p.2) (env x)
def pred (f:A→ Prop) (x:Hy A):Prop:=
 readProp _ (λ p:(Σ _:Unit,A)=>f p.2) (env x)
lemma mapRep (f:A→ B) (h:Rep j x a):
  Rep j (map f x) (λ i=>f (a i)):=Lift.rep_map f h
lemma mapRep₂
  (f:A→ B→ C) (h:Rep j x a) (k:Rep j y b):
  Rep j (map₂ f x y) (λ i=>f (a i) (b i)):=Lift.rep_map₂ f h k
lemma predRep (f:A→ Prop) (h:Rep j x a):
  Tr j (pred f x) (λ i=>f (a i)):=
 tr_readProp _ (λ p:(Σ _:Unit,A)=>f p.2) (env x) _ (model h)
end
section
open ShelfModel Transfer Transfer.Prog
variable {A:Type*}
abbrev pred₂ {B:Type*} (p:A→ B→ Prop) (x:Hy A) (y:Hy B):=
 Truth (map₂ p x y)
lemma predRep₂ {B:Type*} {j:Stage} {x:Hy A} {y:Hy B}
  {a:Sample→ A} {b:Sample→ B} (f:A→ B→ Prop) (h:Rep j x a) (k:Rep j y b):
  Tr j (pred₂ f x y) (λ i=>f (a i) (b i)):=rep_truth (mapRep₂ f h k)
variable (F:A→ Type*) (x:Hy A)
abbrev Root (A:Type*):=Σ _:Unit,A
abbrev Ext {A:Type*} (F:A→ Type*):=Σ s:Root A,F s.2
lemma objRep {j:Stage} {a:Sample→ A} (h:Rep j x a):
  Rep j (typeOf F x) (λ i=>F (a i)):=
 rep_readType _ (λ p:Root A=>F p.2) (env x) _ (model h)
def extend (u:typeOf F x):=
 push _ (λ p:Root A=>F p.2) (typeOf F x) (env x) u
variable {F x}
variable {j:Stage} {a:Sample→ A} {u v:typeOf F x} {b c: ∀ i,F (a i)}
lemma extModel (h:Rep j x a) (k:Rep j u b):
  Models j (extend F x u) (λ i=>⟨⟨(),a i⟩,b i⟩):=
 models_push _ (λ p:Root A=>F p.2) (typeOf F x) (env x) u
  (λ i=>⟨(),a i⟩) b (model h) k
variable (F x)
lemma bundle (u:typeOf F x):
  ∃ j,∃ a:Sample→ A,∃ b: ∀ i,F (a i),Rep j x a∧Rep j u b:=by
 have ⟨j,a,h⟩:=exists_rep_hy x
 have ⟨r,b,k⟩:=(objRep F x h).exists_rep u
 exact ⟨_,_,b,h.reidx r,k⟩
lemma bundle₂ (u v:typeOf F x):
  ∃ j,∃ a:Sample→ A,∃ b c: ∀ i,F (a i),Rep j x a∧Rep j u b∧Rep j v c:=by
 have ⟨j,a,b,h,k⟩:=bundle F x u
 have ⟨r,c,l⟩:=(objRep F x h).exists_rep v
 exact ⟨_,_,λ i=>b (r i),c,h.reidx r,k.reidx r,l⟩
end
end NSA.Pin27
namespace NSA.Pin27
open ShelfModel Transfer Transfer.Prog Filter
variable {A B C D:Type*}
section
variable {R S:Type}
lemma fixedArrEq (R S:Type):Arr (fixed R) (fixed S)=fixed (R→ S):=
 Rep.unique (rep_arr (rep_std .first R) (rep_std .first S)) (rep_std .first _)
def fixedArrow (f:Hy (R→ S)):Arr (fixed R) (fixed S):=
 (fixedArrEq R S).symm ▸ f
end
lemma mapStd (f:A→ B) (x:A):map f (std x)=std (f x):=
 Rep.unique (mapRep f (rep_std .first x)) (rep_std .first _)
lemma mapStd₂ (f:A→ B→ C) (x:A) (y:B):
  map₂ f (std x) (std y)=std (f x y):=
 Rep.unique (mapRep₂ f (rep_std .first x) (rep_std .first y)) (rep_std .first _)
lemma pairMap (f:A→ B→ C) (x:Hy A) (y:Hy B):
  map₂ f x y=map (λ p:A×B=>f p.1 p.2) (map₂ Prod.mk x y):=by
 have ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 exact Rep.unique (mapRep₂ f h k)
  (mapRep (λ p:A×B=>f p.1 p.2) (mapRep₂ Prod.mk h k))
lemma reps₃ (x:Hy A) (y:Hy B) (z:Hy C):
  ∃ j,∃ a:Sample→ A,∃ b:Sample→ B,∃ c:Sample→ C,
   Rep j x a∧Rep j y b∧Rep j z c:=by
 have ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 have ⟨r,c,m⟩:=(rep_std j C).exists_rep z
 exact ⟨r.stage,_,_,c,h.reidx r,k.reidx r,m⟩
def env₃ (x:Hy A) (y:Hy B) (z:Hy C):=
 push _ (λ _=>C) (fixed C) (env₂ x y) z
lemma model₃ {j:Stage} {x:Hy A} {y:Hy B} {z:Hy C}
  {a:Sample→ A} {b:Sample→ B} {c:Sample→ C}
  (h:Rep j x a) (k:Rep j y b) (l:Rep j z c):
  Models j (env₃ x y z) (λ i=>⟨⟨⟨(),a i⟩,b i⟩,c i⟩):=
 models_push _ (λ _=>C) (fixed C) (env₂ x y) z _ c (model₂ h k) l
abbrev Env₃ (A B C:Type*):=Σ _:(Σ _:(Σ _:Unit,A),B),C
def map₃ (f:A→ B→ C→ D) (x:Hy A) (y:Hy B) (z:Hy C):Hy D:=
 read _ (λ _=>D) (λ p:Env₃ A B C=>f p.1.1.2 p.1.2 p.2)
  (env₃ x y z) (fixed D) (by
   have ⟨j,a,b,c,ha,hb,hc⟩:=reps₃ x y z
   exact fits _ _ _ _ _ _ (model₃ ha hb hc) (rep_std j D))
set_option maxHeartbeats 1000000 in
lemma mapRep₃ {j:Stage} {x:Hy A} {y:Hy B} {z:Hy C}
  {a:Sample→ A} {b:Sample→ B} {c:Sample→ C}
  (f:A→ B→ C→ D) (h:Rep j x a) (k:Rep j y b) (l:Rep j z c):
  Rep j (map₃ f x y z) (λ i=>f (a i) (b i) (c i)):=
 rep_read _ (λ _=>D) (λ p:Env₃ A B C=>f p.1.1.2 p.1.2 p.2)
  (env₃ x y z) (fixed D) (fits _ _ _ _ _ _ (model₃ h k l) (rep_std j D)) _ (model₃ h k l)
lemma mapStd₃ (f:A→ B→ C→ D) (x:A) (y:B) (z:C):
  map₃ f (std x) (std y) (std z)=std (f x y z):=
 Rep.unique (mapRep₃ f (rep_std .first x) (rep_std .first y) (rep_std .first z)) (rep_std .first _)
lemma tripleMap (f:A→ B→ C→ D) (x:Hy A) (y:Hy B) (z:Hy C):
  map₃ f x y z=map (λ p:A×B×C=>f p.1 p.2.1 p.2.2)
   (map₂ Prod.mk x (map₂ Prod.mk y z)):=by
 have ⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact Rep.unique (mapRep₃ f h k l)
  (mapRep (λ p:A×B×C=>f p.1 p.2.1 p.2.2)
   (mapRep₂ Prod.mk h (mapRep₂ Prod.mk k l)))
lemma reps₄ (x:Hy A) (y:Hy B) (z:Hy C) (w:Hy D):
  ∃ j,∃ a:Sample→ A,∃ b:Sample→ B,∃ c:Sample→ C,∃ d:Sample→ D,
   Rep j x a∧Rep j y b∧Rep j z c∧Rep j w d:=by
 have ⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 have ⟨r,d,m⟩:=(rep_std j D).exists_rep w
 exact ⟨r.stage,_,_,_,d,h.reidx r,k.reidx r,l.reidx r,m⟩
lemma fixedMid (f:A→ B→ C→ D) (x:Hy A) (y:B) (z:Hy C):
  map₃ f x (std y) z=map (λ q:A×C=>f q.1 y q.2) (map₂ Prod.mk x z):=by
 have ⟨j,a,c,h,k⟩:=pair_rep_hy x z
 exact Rep.unique (mapRep₃ f h (rep_std j y) k)
  (mapRep (λ q:A×C=>f q.1 y q.2) (mapRep₂ Prod.mk h k))
lemma project₁ (f:A→ B→ C→ D) (g:D→ A) (x:Hy A) (y:Hy B) (z:Hy C)
  (e:∀ a b c,g (f a b c)=a):map g (map₃ f x y z)=x:=by
 have ⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact ((mapRep g (mapRep₃ f h k l)).eq_iff h).mpr (.of_forall λ _=>e ..)
lemma project₂ (f:A→ B→ C→ D) (g:D→ B) (x:Hy A) (y:Hy B) (z:Hy C)
  (e:∀ a b c,g (f a b c)=b):map g (map₃ f x y z)=y:=by
 have ⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact ((mapRep g (mapRep₃ f h k l)).eq_iff k).mpr (.of_forall λ _=>e ..)
lemma project₃ (f:A→ B→ C→ D) (g:D→ C) (x:Hy A) (y:Hy B) (z:Hy C)
  (e:∀ a b c,g (f a b c)=c):map g (map₃ f x y z)=z:=by
 have ⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact ((mapRep g (mapRep₃ f h k l)).eq_iff l).mpr (.of_forall λ _=>e ..)
lemma rightConst (f:A→ B→ C→ A) (x:Hy A) (y:Hy B) (z:C)
  (e:∀ a b,f a b z=a):map₃ f x y (std z)=x:=by
 have ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 exact ((mapRep₃ f h k (rep_std j z)).eq_iff h).mpr (.of_forall λ _=>e ..)
lemma leftConst (f:A→ B→ C→ B) (x:Hy A) (y:Hy B) (z:C)
  (e:∀ a b,f a b z=b):map₃ f x y (std z)=y:=by
 have ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 exact ((mapRep₃ f h k (rep_std j z)).eq_iff k).mpr (.of_forall λ _=>e ..)
lemma congrArgRep {j:Stage} {x y:Hy A} {a b:Sample→ A}
  (h:Rep j x a) (k:Rep j y b) (e:∀ i,a i=b i):x=y:=
 (h.eq_iff k).mpr (.of_forall e)
end NSA.Pin27
end
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.ShelfModel NSA.Transfer
namespace Square.Plates
lemma matZero28 (w:Params):(0:w.mat)+0=0:=by
 obtain ⟨_,_,_,g,l⟩:=pair_rep_hy w.k w.L
 have e:=NF.rep_matrixZero g l l
 exact ((NF.rep_matrixAdd g l l e e).eq_iff e).mpr (.of_forall fun _=>zero_add _)
end Square.Plates
end OAI.NumberTheory.RankCircuits
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA NSA.Pin27 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Growth HX Classical
namespace FlightRep
abbrev Box (k:StationField) (L:Type) (p:Nat.Primes) :=
  FinEmb k.K p→(k.K ≃ₐ[ℚ] k.K)→Matrix L L k.K
abbrev Book (k:StationField) (L:Type):=Stamp→(p:Nat.Primes)→Gauge→Gauge→Box k L p→Prop
abbrev R:=Σ _:Root StationField,Type
abbrev T:=Σ a:R,Book a.1.2 a.2
abbrev U:=Σ _:(Σ _:(Σ _:(Σ _:T,Stamp),Nat.Primes),Gauge),Gauge
abbrev V (r:U):=Box r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.2
variable {j:Stage} {k:NF} {L:Obj.{0}} {a:Sample→StationField} {b:Sample→Type}
    {p:HPrime} {q:Sample→Nat.Primes}
set_option maxHeartbeats 2000000 in
lemma flight {P:passportsCore k L} {w:∀ i,Book (a i) (b i)}
    {s:Slot} {s':Sample→Stamp} {m:Mode} {m':Sample→Gauge}
    {x:Arr (k.fin p) (Arr k.Gal (k.mat L L))} {y:∀ i,Box (a i) (b i) (q i)}
    (ha:Rep j k a) (hb:Rep j L b) (hw:Rep j P w)
    (hs:Rep j s s') (hq:Rep j p q) (hm:Rep j m m') (hy:Rep j x y) :
    Tr j (Plates.fliesCore k L P s p m m x) (fun i=>w i (s' i) (q i) (m' i) (m' i) (y i)):=by
  have h:=models_push _ (fun r:R=>Book r.1.2 r.2) _ _ P _ w (model₂ ha hb) hw
  have t:=models_push _ (fun _=>Stamp) _ _ s _ s' h hs
  have u:=models_push _ (fun _=>Nat.Primes) _ _ p _ q t hq
  have v:=models_push _ (fun _=>Gauge) _ _ m _ m' u hm
  have z:=models_push _ (fun _=>Gauge) _ _ m _ m' v hm
  have e:=models_push U V _ _ x _ y z hy
  exact tr_readProp _ (fun r:Sigma V=>r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2 r.2) _ _ e
abbrev D:=Σ _:(Σ _:R,Type),Type
abbrev M (r:D):=r.1.1.2 → r.1.2→Matrix r.2 r.2 r.1.1.1.2.K
abbrev N:=Σ r:Sigma M,M r.1
abbrev W:={r:N // Finite r.1.1.2}
def prod (k:StationField) (L:Type) (q:Nat.Primes) (f:Finite L)
    (x y:Box k L q):Box k L q :=
  letI:=Fintype.ofFinite L
  x*y
set_option maxHeartbeats 3000000 in
lemma loc {x y:Arr (k.fin p) (Arr k.Gal (k.mat L L))}
    {u v:∀ i,Box (a i) (b i) (q i)} (ha:Rep j k a) (hb:Rep j L b)
    (hq:Rep j p q) (hu:Rep j x u) (hv:Rep j y v) (f:IsHFinite L) (d:∀ i,Finite (b i)) :
    Rep j (k.locMul (k.fin p) k.Gal L x y f)
      (fun i=>prod (a i) (b i) (q i) (d i) (u i) (v i)):=by
  have g:=NF.rep_Gal ha
  have t:=NF.rep_fin ha hq
  have H:=rep_arr t (rep_arr g (NF.rep_mat ha hb hb))
  have h:=models_push _ (fun _=>Type) _ _ k.Gal _ _ (model₂ ha t) g
  have s:=models_push _ (fun _=>Type) _ _ L _ _ h hb
  have e:=models_push D M _ _ x _ u s hu
  have r:=models_push _ (fun z:Sigma M=>M z.1) _ _ y _ v e hv
  have w:=models_assumeProof N (fun z=>Finite z.1.1.2) _ _ f _ d r
  exact rep_read _ (fun z:W=>M z.val.1.1)
    (fun z=>letI:=z.property;letI:=Fintype.ofFinite z.val.1.1.2;z.val.1.2*z.val.2)
    _ _ (fits _ _ _ _ _ _ w H) _ w
end FlightRep
namespace FlightRep
open NF
variable {j:Stage} {k:NF} {L:NSA.Obj.{0}} {a:Sample→StationField} {b:Sample→Type}
 {p:HPrime} {q:Sample→Nat.Primes}
abbrev Row (k:StationField) (L:Type):=(k.K ≃ₐ[ℚ] k.K)→Matrix L L k.K
section
variable {A B:Arr k.Gal (k.mat L L)} {x y:∀ i,Row (a i) (b i)}
 (h:Rep j k a) (l:Rep j L b)
include h l
lemma addB (u:Rep j A x) (v:Rep j B y):Rep j (brAdd k k.Gal L A B) (fun i=>x i+y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) u) v)
lemma negB (u:Rep j A x):Rep j (brNeg k k.Gal L A) (fun i=> -x i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) u)
lemma scaleB {c:k.K} {d:∀ i,(a i).K} (e:Rep j c d) (u:Rep j A x):
 Rep j (brSMul k k.Gal L c A) (fun i=>d i•x i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) e) u)
set_option maxHeartbeats 2000000 in
lemma mulB (u:Rep j A x) (v:Rep j B y) (f:IsHFinite L) (d:∀ i,Finite (b i)):
 Rep j (brMul k k.Gal L A B f) (fun i=>letI:=d i;letI:=Fintype.ofFinite (b i);x i*y i):=by
 let M (r:Σ _:(Σ _:Root StationField,Type),Type):=r.1.2→Matrix r.2 r.2 r.1.1.2.K
 let N:=Σ r:Sigma M,M r.1
 exact rep_read _ _ _ _ _ _ _ (models_assumeProof N (fun r=>Finite r.1.1.2) _ _ f _ d
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) u) v))
end
section
variable {A B:Arr (k.fin p) (Arr k.Gal (k.mat L L))} {x y:∀ i,Box (a i) (b i) (q i)}
 (h:Rep j k a) (l:Rep j L b) (m:Rep j p q)
include h l m
lemma addL (u:Rep j A x) (v:Rep j B y):Rep j (locAdd k (k.fin p) k.Gal L A B) (fun i=>x i+y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_fin h m)) (rep_Gal h)) l) u) v)
lemma negL (u:Rep j A x):Rep j (locNeg k (k.fin p) k.Gal L A) (fun i=> -x i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_fin h m)) (rep_Gal h)) l) u)
lemma coh (u:Rep j A x):Tr j (coherentCore k A)
 (fun i=>∀ (v:FinEmb (a i).K (q i)) g σ,IsInertia v g→x i v (g*σ)=x i v σ):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h m) l) u)
lemma ol (u:Rep j A x):Tr j (localCore k A)
 (fun r=>∀ (v:FinEmb (a r).K (q r)) (σ:(a r).K ≃ₐ[ℚ] (a r).K) i j,‖v (σ (x r v σ i j))‖≤1):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h m) l) u)
lemma ia {A:k.mat L L} {x:∀ i,Matrix (b i) (b i) (a i).K} (u:Rep j A x):
 Tr j (k.IntegralAt p A) (fun r=>∀ (v:FinEmb (a r).K (q r)) i j,‖v (x r i j)‖≤1):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h m) l) l) u)
end
lemma ram (h:Rep j k a) (m:Rep j p q):
 Tr j (k.Ram p) (fun i=>((q i).val:ℤ)∣NumberField.discr (a i).K):=by
 have u:=tr_readProp _ (fun r:Σ _:Root StationField,Nat.Primes=>(r.2.val:ℤ)∣NumberField.discr r.1.2.K) _ _ (model₂ h m)
 exact u
lemma whole {x:k.K} {d:∀ i,(a i).K} (h:Rep j k a) (u:Rep j x d):
 Tr j (Whole x) (fun i=>IsIntegral ℤ (d i)):=by
 have m:=models_push (Σ _:PUnit.{1},StationField) (fun r=>r.2.K) (K k) _ x _ d
   (models_push PUnit.{1} (fun _=>StationField) (fixed StationField) empty k _ a (models_empty (j:=j)) h) u
 have w:=tr_readProp _ (fun r=>IsIntegral ℤ r.2) _ _ m
 exact w
lemma getB (z:Params) (X Y:z.branch):
 ∃ j,∃ k:Sample→StationField,∃ l:Sample→Type,∃ A B:∀ i,Row (k i) (l i),
 Rep j z.k k∧Rep j z.L l∧Rep j X A∧Rep j Y B∧(∀ i,Finite (l i)):=by
 obtain ⟨s,_,_,g,p⟩:=pair_rep_hy z.k z.L
 have m:=rep_arr (rep_Gal g) (rep_mat g p p)
 obtain ⟨r,_,a⟩:=m.exists_rep X
 obtain ⟨v,_,b⟩:=(m.reidx r).exists_rep Y
 obtain ⟨q,_,w⟩:=reindex_of_eventually ((rep_finite ((p.reidx r).reidx v)).mp z.finite.out)
 exact ⟨_,_,_,_,_,((g.reidx r).reidx v).reidx q,((p.reidx r).reidx v).reidx q,(a.reidx v).reidx q,b.reidx q,w⟩
lemma getL (z:Params) (p:HPrime) (X Y Z:z.localMat p):
 ∃ j,∃ k:Sample→StationField,∃ l:Sample→Type,∃ q:Sample→Nat.Primes,∃ A B C:∀ i,Box (k i) (l i) (q i),
 Rep j z.k k∧Rep j z.L l∧Rep j p q∧Rep j X A∧Rep j Y B∧Rep j Z C∧(∀ i,Finite (l i)):=by
 obtain ⟨s,_,_,_,g,h,m⟩:=reps₃ z.k z.L p
 obtain ⟨r,_,d⟩:=reindex_of_eventually ((rep_finite h).mp z.finite.out)
 have e:=(rep_arr (rep_fin g m) (rep_arr (rep_Gal g) (rep_mat g h h))).reidx r
 obtain ⟨u,_,a⟩:=e.exists_rep X
 obtain ⟨v,_,b⟩:=(e.reidx u).exists_rep Y
 obtain ⟨w,_,c⟩:=((e.reidx u).reidx v).exists_rep Z
 exact ⟨_,_,_,_,_,_,_,(((g.reidx r).reidx u).reidx v).reidx w,(((h.reidx r).reidx u).reidx v).reidx w,
   (((m.reidx r).reidx u).reidx v).reidx w,(a.reidx v).reidx w,b.reidx w,c,fun i=>d (u (v (w i)))⟩
end FlightRep
open NF
namespace FlightRep
variable (z:Params)
lemma okAt (p:HPrime) (A:z.branch):z.OkLocal (z.atPrime p A)↔∀ σ,z.k.IntegralAt p (A σ):=by
 obtain ⟨j,k,L,X,_,a,b,u,_,_⟩:=getB z A A
 obtain ⟨r,Q,m⟩:=(rep_std j Nat.Primes).exists_rep p
 have h:=a.reidx r
 have l:=b.reidx r
 have g:=rep_Gal h
 have t:=rep_mat h l l
 have v:=u.reidx r
 have e:=ol h l m (rep_iconst (rep_fin h m) (rep_arr g t) v)
 refine e.trans (Iff.trans ?_ (tr_all _ _ (fun σ=>z.k.IntegralAt p (A σ))
  (fun i σ=>∀ (w:FinEmb (k (r i)).K (Q i)) d f,‖w (X (r i) σ d f)‖≤1) g (fun _ s _ y=>
   ia (h.reidx s) (l.reidx s) (m.reidx s) (rep_ieval (g.reidx s) (t.reidx s) (v.reidx s) y))).symm)
 constructor
 · intro e
   filter_upwards [e] with i f σ w a b
   have u:=f (w.comp σ.symm.toRingEquiv.toRingHom) σ a b
   change ‖w (σ.symm (σ _))‖≤1 at u
   simpa using u
 · intro e
   filter_upwards [e] with i f w σ a b
   exact f σ (w.comp σ.toRingEquiv.toRingHom) a b
lemma mulAt (p:HPrime) (A B:z.branch):z.atPrime p (A*B)=z.atPrime p A*z.atPrime p B:=by
 obtain ⟨j,_,_,_,_,g,l,u,v,d⟩:=getB z A B
 obtain ⟨r,_,m⟩:=(rep_std j Nat.Primes).exists_rep p
 have a:=g.reidx r
 have b:=l.reidx r
 have f:=rep_fin a m
 have t:=rep_arr (rep_Gal a) (rep_mat a b b)
 let w:=fun i=>d (r i)
 exact (rep_iconst f t (mulB a b (u.reidx r) (v.reidx r) z.finite.out w)).unique
  (loc a b m (rep_iconst f t (u.reidx r)) (rep_iconst f t (v.reidx r)) z.finite.out w)
end FlightRep
namespace FlightRep
set_option maxHeartbeats 5000000 in
lemma words (z:Plates true) :
    ∃ P:z.Passports,∀ s p m (A:z.localMat p),
      Plates.fliesCore z.k z.L P s p m m A ↔
        z.Flies s p m m A ∧ ∃ B,z.Flies s p m m B∧A*B=1:=by
  obtain ⟨j,k,L,a,b⟩:=pair_rep_hy z.k z.L
  obtain ⟨c,_,hc⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
  obtain ⟨r,w,hw⟩:=(rep_passportsCore (a.reidx c) (b.reidx c)).exists_rep z.permit
  let d i:=hc (r i)
  have u:=(a.reidx c).reidx r
  have v:=(b.reidx c).reidx r
  let W (i):Book (k (c (r i))) (L (c (r i))) :=
    fun s p m _ A=>w i s p m m A ∧ ∃ B,w i s p m m B ∧
      prod _ _ p (d i) A B=fun _ _=>1
  obtain ⟨P,hP⟩:=(rep_passportsCore u v).exists_represented W
  refine ⟨P,fun s p m A => ?_⟩
  obtain ⟨l,S,hs⟩:=(rep_std r.stage Stamp).exists_rep s
  obtain ⟨t,Q,hp⟩:=(rep_std l.stage Nat.Primes).exists_rep p
  obtain ⟨o,M,hm⟩:=(rep_std t.stage Gauge).exists_rep m
  let y:=l.comp (t.comp o)
  have K:=u.reidx y
  have J:=v.reidx y
  have F:=NF.rep_fin K (hp.reidx o)
  have G:=NF.rep_Gal K
  have R:=rep_arr F (rep_arr G (NF.rep_mat K J J))
  obtain ⟨z',a',ha⟩:=R.exists_rep A
  let r':=y.comp z'
  have f:=u.reidx r'
  have g:=v.reidx r'
  have hs':=hs.reidx (t.comp (o.comp z'))
  have hp':=hp.reidx (o.comp z')
  have hm':=hm.reidx z'
  have ht:=flight f g (hP.reidx r') hs' hp' hm' ha
  have he:=flight f g (hw.reidx r') hs' hp' hm' ha
  have one:=rep_iconst (F.reidx z') (rep_arr (G.reidx z') (NF.rep_mat f g g))
    (rep_iconst (G.reidx z') (NF.rep_mat f g g) (NF.rep_matrixOne f g))
  apply ht.trans
  symm
  refine tr_and _ _ _ _ he ?_
  refine tr_ex _ _ _ _ (R.reidx z') ?_
  intro B y' b' hB
  have t':=flight (f.reidx y') (g.reidx y') ((hw.reidx r').reidx y')
    (hs'.reidx y') (hp'.reidx y') (hm'.reidx y') hB
  have j':=loc (f.reidx y') (g.reidx y') (hp'.reidx y') (ha.reidx y') hB z.finite.out
    (fun i=>d (r' (y' i)))
  exact tr_and _ _ _ _ t' (j'.eq_iff (one.reidx y'))
end FlightRep
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
section
namespace Square
open NSA Growth
namespace Params
open Classical
variable (z:Params)
open NSA.ShelfModel NSA.Transfer NSA.Pin27 NF
@[simp] lemma scalar_one:z.scalar 1=1:=by
 obtain ⟨j,_,_,u,v⟩:=pair_rep_hy z.k z.L
 exact ((rep_matrixSMul u v v (rep_fieldOne u) (rep_matrixOne u v)).eq_iff (rep_matrixOne u v)).mpr (.of_forall λ _=>one_smul ..)
@[simp] lemma scalar_zero:z.scalar 0=0:=by
 obtain ⟨j,_,_,u,v⟩:=pair_rep_hy z.k z.L
 exact ((rep_matrixSMul u v v (rep_fieldZero u) (rep_matrixOne u v)).eq_iff (rep_matrixZero u v v)).mpr (.of_forall λ _=>zero_smul ..)
lemma scalar_add(x y):z.scalar (x+y)=z.scalar x+z.scalar y:=by
 obtain ⟨j,_,_,_,u,v,w⟩:=bundle₂ StationField.K z.k x y
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=u.reidx r
 have p:=v.reidx r
 have q:=w.reidx r
 have e:=rep_matrixOne h l
 exact ((rep_matrixSMul h l l (rep_fieldAdd h p q) e).eq_iff
   (rep_matrixAdd h l l (rep_matrixSMul h l l p e) (rep_matrixSMul h l l q e))).mpr
   (.of_forall fun i=>add_smul ..)
lemma scalar_neg(x):z.scalar (-x)=-(z.scalar x):=by
 obtain ⟨j,_,_,u,v⟩:=bundle StationField.K z.k x
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=u.reidx r
 have p:=v.reidx r
 have e:=rep_matrixOne h l
 exact ((rep_matrixSMul h l l (rep_fieldNeg h p) e).eq_iff
   (rep_matrixNeg h l l (rep_matrixSMul h l l p e))).mpr (.of_forall fun i=>neg_smul ..)
set_option maxHeartbeats 1800000 in
private lemma sc_mat(x:z.k.K)(A:z.mat):z.scalar x*A=x•A∧A*z.scalar x=x•A:=by
 obtain ⟨j,_,x₀,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨i,L,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have d:=z.finite.out
 obtain ⟨p,_,f⟩:=reindex_of_eventually ((rep_finite l).mp d)
 obtain ⟨o,_,u⟩:=(rep_mat ((r.reidx i).reidx p) (l.reidx p) (l.reidx p)).exists_rep A
 have h:=((r.reidx i).reidx p).reidx o
 have b:=(l.reidx p).reidx o
 have w:=((t.reidx i).reidx p).reidx o
 have e:=rep_matrixSMul h b b w (rep_matrixOne h b)
 have a:=rep_matrixSMul h b b w u
 exact ⟨((rep_mmul h b b b e u d (λ n=>f (o n))).eq_iff a).mpr
   (.of_forall fun n=>by let:=f (o n);let:=Fintype.ofFinite (L (p (o n)));rw[smul_mul_assoc];exact congrArg (x₀ (i (p (o n))) • ·) (Matrix.one_mul _)),
   ((rep_mmul h b b b u e d (fun n=>f (o n))).eq_iff a).mpr
   (.of_forall fun n=>by let:=f (o n);let:=Fintype.ofFinite (L (p (o n)));rw[Matrix.mul_smul];exact congrArg (x₀ (i (p (o n))) • ·) (Matrix.mul_one _))⟩
lemma scalar_mul(x y):z.scalar (x*y)=z.scalar x*z.scalar y:=by
 rw[(sc_mat z x (z.scalar y)).1]
 obtain ⟨j,_,_,_,u,v,w⟩:=bundle₂ StationField.K z.k x y
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=u.reidx r
 have p:=v.reidx r
 have q:=w.reidx r
 have e:=rep_matrixOne h l
 exact ((rep_matrixSMul h l l (rep_fieldMul h p q) e).eq_iff
   (rep_matrixSMul h l l p (rep_matrixSMul h l l q e))).mpr
   (.of_forall fun _=>(smul_smul ..).symm)
lemma scalar_mul_matrix(x A):z.scalar x*A=x•A:=by
 exact (sc_mat z x A).1
lemma matrix_mul_scalar(A x):A*z.scalar x=x•A:=by
 exact (sc_mat z x A).2
lemma scalar_comm(x A):z.scalar x*A=A*z.scalar x:=by
 rw[scalar_mul_matrix,matrix_mul_scalar]
lemma full_scalar{x}(h:x≠0):z.Full (z.scalar x):=by
 have h₀:=h
 obtain ⟨j,_,x₀,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨i,L,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have d:=z.finite.out
 obtain ⟨p,_,f⟩:=reindex_of_eventually ((rep_finite l).mp d)
 have h:=(r.reidx i).reidx p
 have b:=l.reidx p
 have w:=(t.reidx i).reidx p
 have e:=rep_matrixSMul h b b w (rep_matrixOne h b)
 apply (rep_fullCore h b e d f).mpr
 filter_upwards [(tr_not _ _ (w.eq_iff (rep_fieldZero h))).mp h₀] with n hn
 let:=f n
 let:=Fintype.ofFinite (L (p n))
 intro a c k
 rw[Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at k
 exact smul_right_injective _ hn k
open FlightRep
set_option maxHeartbeats 1600000 in
private lemma scb(x:z.k.K)(A:z.branch):z.vert (z.scalar x)*A=x•A∧A*z.vert (z.scalar x)=x•A:=by
 obtain ⟨j,_,L,X,_,h,l,u,_,d⟩:=getB z A A
 obtain ⟨r,_,v⟩:=(rep_K h).exists_rep x
 have a:=h.reidx r
 have b:=l.reidx r
 have y:=u.reidx r
 have e:=rep_iconst (rep_Gal a) (rep_mat a b b) (rep_matrixSMul a b b v (rep_matrixOne a b))
 have t:=scaleB a b v y
 refine ⟨((mulB a b e y z.finite.out (λ i=>d (r i))).eq_iff t).mpr ?_,
  ((mulB a b y e z.finite.out (fun i=>d (r i))).eq_iff t).mpr ?_⟩
 all_goals
  apply Filter.Eventually.of_forall
  intro i
  letI:=d (r i)
  letI:=Fintype.ofFinite (L (r i))
  funext σ
  simp [smul_mul_assoc,Matrix.mul_smul]
lemma vert_scalar_mul(x A):z.vert (z.scalar x)*A=x•A:=(scb z x A).1
lemma scalar_commB(x A):z.vert (z.scalar x)*A=A*z.vert (z.scalar x):=
 (scb z x A).1.trans (scb z x A).2.symm
@[simp] lemma ok_scalar_iff(x):z.OK (z.scalar x)↔NF.Whole x:=by
 refine ⟨?_,z.ok_scalar⟩
 obtain ⟨j,_,_,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨s,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=r.reidx s
 have e:=t.reidx s
 intro u
 apply (whole h e).mpr
 filter_upwards [(tr_nonempty _ _ l).mp z.nonempty,(rep_OK h l l (rep_matrixSMul h l l e (rep_matrixOne h l))).mp u] with i b f
 obtain ⟨a⟩:=b
 simpa using f a a
lemma ht_scalar_eq(x):z.ht (z.scalar x)=NF.home x/z.n:=by
 apply congrArg (·/(z.n:Hy ℝ))
 obtain ⟨j,a,_,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨s,L,h⟩:=(rep_std j (Type 0)).exists_rep z.L
 have p:=r.reidx s
 have u:=t.reidx s
 have e:=rep_ht p h h (rep_matrixSMul p h h u (rep_matrixOne p h))
 apply (e.eq_iff (rep_home p u)).mpr
 filter_upwards [(tr_nonempty _ _ h).mp z.nonempty,(rep_finite h).mp z.finite.out] with i b f
 obtain ⟨v⟩:=b
 let:=@Fintype.ofFinite _ f
 refine le_antisymm ((rowHt_smul ..).trans (by rw[rowHt_one,add_zero])) ?_
 rw[house_le]
 refine ⟨rowHt_nonneg _,λ σ=>?_⟩
 apply le_trans _ (le_rowHt _ σ v)
 rw[Finset.sum_eq_single v]
 · simp
 · intro k _ hk;simp [Ne.symm hk]
 · simp
lemma clearB(A):
 ∃b:z.k.K,b≠0∧NF.Whole b∧z.OkB (b•A)∧
 NF.home b/z.n≤z.priceB A+1/z.n∧
 z.htB (b•A)≤z.priceB A+1/z.n:=by
 obtain ⟨j,k,L,X,_,h,l,u,_,d⟩:=getB z A A
 have pick (i:Sample):∃c:(k i).K,∀σ,Clear (X i σ) c (commonPrice (X i)+1):=by
  letI:=d i
  exact commonPrice_exists (lt_add_one _)
 choose c hc using pick
 obtain ⟨b,v⟩:=(rep_K h).exists_represented c
 have a:=scaleB h l v u
 have g:=rep_Gal h
 have t:=mapRep₂ (· + ·) (rep_total h l l g u) (rep_std j (1:ℝ))
 refine ⟨b,?_,(whole h v).mpr (.of_forall λ i=>(hc i 1).whole),?_,?_,?_⟩
 · exact (tr_not _ _ (v.eq_iff (rep_fieldZero h))).mpr (.of_forall λ i=>(hc i 1).ne)
 · intro σ
   obtain ⟨r,_,e⟩:=g.exists_rep σ
   have m:=rep_mat h l l
   exact (rep_OK (h.reidx r) (l.reidx r) (l.reidx r) (rep_ieval (g.reidx r) (m.reidx r) (a.reidx r) e)).mpr (.of_forall λ i=>(hc (r i) _).integral)
 · unfold priceB
   rw[← add_div]
   exact div_le_div_of_nonneg_right ((predRep₂ (·≤·) (rep_home h v) t).mpr (.of_forall λ i=>(hc i 1).house)) z.on_n.1.le
 · unfold htB priceB
   rw[← add_div]
   refine div_le_div_of_nonneg_right ((predRep₂ (·≤·) (rep_heightAll h l a) t).mpr ?_) z.on_n.1.le
   exact .of_forall λ i=>ciSup_le λ σ=>(hc i σ).row
lemma clear(A):
 ∃b:z.k.K,b≠0∧NF.Whole b∧z.OK (b•A)∧
 NF.home b/z.n≤z.price A+1/z.n∧
 z.ht (b•A)≤z.price A+1/z.n:=by
 have hv (b:z.k.K):b•z.vert A=z.vert (b•A):=by
  rw[← vert_scalar_mul,← vert_mul,scalar_mul_matrix]
 simpa only [hv,priceB_vert,okB_vert,htB_vert] using z.clearB (z.vert A)
lemma clear_scalar(x):
 ∃b:z.k.K,b≠0∧NF.Whole b∧NF.Whole (b*x)∧
 NF.home b/z.n≤z.price (z.scalar x)+1/z.n∧
 NF.home (b*x)/z.n≤z.price (z.scalar x)+1/z.n:=by
 have h (b):b•z.scalar x=z.scalar (b*x):=by rw[scalar_mul,scalar_mul_matrix]
 simpa only [h,ok_scalar_iff,ht_scalar_eq] using z.clear (z.scalar x)
lemma home_nonneg{k:NF}(x:k.K):0≤NF.home x:=by
 obtain ⟨j,_,_,u,v⟩:=bundle StationField.K k x
 exact (predRep₂ (·≤·) (rep_std j (0:ℝ)) (rep_home u v)).mpr
   (.of_forall fun _=>house_nonneg _)
end Params
end Square
end
section
namespace Square
open NSA Growth
open HX
namespace Plates
open Params
variable {plain:Bool}(z:Plates plain)
variable [ColdPage z]
open NSA.ShelfModel NSA.Transfer
lemma br_zero{s}(hs:z.Live s):z.br s 0=0:=by
 have h₀:z.CheapB 0:=by rw[CheapB,priceB_zero];exact z.d.mod_zero
 have h:=z.br_add hs h₀ h₀
 rw[show (0:z.branch)+0=0 by rw[← z.vert_zero,← vert_add];congr 1;exact matZero28 z.toParams] at h
 exact add_left_cancel ((h.symm).trans (add_zero _).symm)
lemma br_neg{s A}(hs:z.Live s)(hA:z.CheapB A):
 z.br s (-A)=-(z.br s A):=by
 rw[eq_neg_iff_add_eq_zero,← z.br_add hs hA.neg hA,
   show -A+A=0 by
    obtain ⟨_,_,_,_,_,g,l,u,_,_⟩:=FlightRep.getB z.toParams A A
    exact ((FlightRep.addB g l (FlightRep.negB g l u) u).eq_iff
      (rep_iconst (NF.rep_Gal g) (NF.rep_mat g l l) (NF.rep_matrixZero g l l))).mpr
      (.of_forall fun _=>neg_add_cancel _),z.br_zero hs]
lemma ver_zero{s}(hs:z.Live s):z.ver s 0=0:=by
 rw[ver,vert_zero,z.br_zero hs]
lemma ver_one{s}(hs:z.Live s):z.ver s 1=Hom.id _:=by
 rw[ver,vert_one,z.br_one hs]
lemma ver_mul{s A B}(hs:z.Live s)(hA:z.Cheap A)(hB:z.Cheap B):
 z.ver s (A*B)=(z.ver s A).comp (z.ver s B):=by
 rw[ver,vert_mul];exact z.br_mul hs (by simpa) (by simpa)
lemma ver_add{s A B}(hs:z.Live s)(hA:z.Cheap A)(hB:z.Cheap B):
 z.ver s (A+B)=z.ver s A+z.ver s B:=by
 rw[ver,vert_add];exact z.br_add hs (by simpa) (by simpa)
lemma ver_neg{s A}(hs:z.Live s)(hA:z.Cheap A):
 z.ver s (-A)=-(z.ver s A):=by
 rw[ver,vert_neg];exact z.br_neg hs (by simpa)
lemma ver_full{s A}(hs:z.Live s)(hA:z.Cheap A)(hf:z.Full A):
 (z.ver s A).Bijective:=
 z.br_full hs (by simpa) (fun σ=>by simpa)
lemma rad_ver{s A}(hs:z.Live s)(hA:z.Cheap A)(a):
 (z.rad s a).comp (z.ver s A)=(z.ver s A).comp (z.rad s a):=
 z.rad_br hs (by simpa) _
lemma res_ver{s t A}(hs:z.Live s)(ht:t≤ s)(hA:z.Cheap A):
 (z.res s t).comp (z.ver s A)=(z.ver t A).comp (z.res s t):=
 z.res_br hs ht (by simpa)
lemma br_smul{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.CheapB A):
 z.br s (b•A)=(z.ver s (z.scalar b)).comp (z.br s A):=by
 rw[← vert_scalar_mul]
 exact z.br_mul hs (by simpa) hA
lemma ver_smul{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.Cheap A):
 z.ver s (b•A)=(z.ver s (z.scalar b)).comp (z.ver s A):=by
 rw[← scalar_mul_matrix]
 exact z.ver_mul hs hb hA
lemma br_scalar_comm{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.CheapB A):
 (z.br s A).comp (z.ver s (z.scalar b))=(z.ver s (z.scalar b)).comp (z.br s A):=by
 have h:z.CheapB (z.vert (z.scalar b)):=by simpa
 rw[ver,← z.br_mul hs hA h,← z.br_mul hs h hA,scalar_commB]
lemma ver_scalar_comm{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.Cheap A):
 (z.ver s A).comp (z.ver s (z.scalar b))=(z.ver s (z.scalar b)).comp (z.ver s A):=
 z.br_scalar_comm hs hb (by simpa)
lemma ver_scalar_bijective{s b}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (h:b≠0):(z.ver s (z.scalar b)).Bijective:=
 z.ver_full hs hb (z.full_scalar h)
end Plates
end Square
end
end OAI.NumberTheory.RankCircuits
end
namespace OAI.NumberTheory.RankCircuits
section
noncomputable section
namespace Square
open NSA Growth
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF FlightRep
namespace FlightRep
variable (z:Params)
lemma addAt (p:HPrime) (A B:z.branch):z.atPrime p (A+B)=z.atPrime p A+z.atPrime p B:=by
 obtain ⟨j,_,_,_,_,g,l,u,v,_⟩:=getB z A B
 obtain ⟨r,_,m⟩:=(rep_std j Nat.Primes).exists_rep p
 have a:=g.reidx r
 have b:=l.reidx r
 have f:=rep_fin a m
 have t:=rep_arr (rep_Gal a) (rep_mat a b b)
 exact (rep_iconst f t (addB a b (u.reidx r) (v.reidx r))).unique
  (addL a b m (rep_iconst f t (u.reidx r)) (rep_iconst f t (v.reidx r)))
lemma negAt (p:HPrime) (A:z.branch):z.atPrime p (-A)= -z.atPrime p A:=by
 obtain ⟨j,_,_,_,_,g,l,u,_,_⟩:=getB z A A
 obtain ⟨r,_,m⟩:=(rep_std j Nat.Primes).exists_rep p
 have a:=g.reidx r
 have b:=l.reidx r
 have f:=rep_fin a m
 have t:=rep_arr (rep_Gal a) (rep_mat a b b)
 exact (rep_iconst f t (negB a b (u.reidx r))).unique (negL a b m (rep_iconst f t (u.reidx r)))
lemma zeroB:(0:z.branch)+0=0:=by
 obtain ⟨_,_,_,h,l⟩:=pair_rep_hy z.k z.L
 have e:=rep_iconst (rep_Gal h) (rep_mat h l l) (rep_matrixZero h l l)
 exact ((addB h l e e).eq_iff e).mpr (.of_forall fun _=>zero_add _)
lemma negBzero (p:HPrime) (A:z.localMat p): -A+A=0:=by
 obtain ⟨_,_,_,_,_,_,_,h,l,m,u,_,_,_⟩:=getL z p A A A
 have g:=rep_Gal h
 have t:=rep_mat h l l
 have e:=rep_iconst (rep_fin h m) (rep_arr g t) (rep_iconst g t (rep_matrixZero h l l))
 exact ((addL h l m (negL h l m u) u).eq_iff e).mpr (.of_forall fun _=>neg_add_cancel _)
end FlightRep
namespace Params
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF FlightRep
variable (z:Params)
lemma okLocal_atPrime {p A}:z.OkLocal (z.atPrime p A)↔
    ∀ σ,z.k.IntegralAt p (A σ):=okAt z p A
lemma okLocal_vertical {p A}:
    z.OkLocal (z.vertical p A)↔z.k.IntegralAt p A:=by
  rw [vertical,okLocal_atPrime]
  simp
lemma OK.integralAt {z A} (h:OK z A) (p):z.k.IntegralAt p A:=by
  obtain ⟨j,_,_,_,g,l,m⟩:=reps₃ z.k z.L p
  obtain ⟨r,_,u⟩:=(rep_mat g l l).exists_rep A
  have a:=g.reidx r
  have b:=l.reidx r
  apply (ia a b (m.reidx r) u).mpr
  filter_upwards [(rep_OK a b b u).mp h] with i e
  exact fun v i j=>finEmb_norm_le_one v ⟨_,e i j⟩
lemma OkB.okLocal {z A} (h:OkB z A) (p):z.OkLocal (z.atPrime p A):=
  (z.okLocal_atPrime).mpr (fun σ=>(h σ).integralAt p)
lemma coherent_vertical (p A):z.Coherent (z.vertical p A):=by
  obtain ⟨j,_,_,_,g,l,m⟩:=reps₃ z.k z.L p
  obtain ⟨r,_,u⟩:=(rep_mat g l l).exists_rep A
  have a:=g.reidx r
  have b:=l.reidx r
  have e:=rep_mat a b b
  have d:=rep_Gal a
  exact (coh a b (m.reidx r) (rep_iconst (rep_fin a (m.reidx r))
    (rep_arr d e) (rep_iconst d e u))).mpr (.of_forall fun _ _ _ _ _=>rfl)
lemma coherent_unram [PlaceAPI] {p} (h:¬ z.k.Ram p) (A:z.localMat p):
    z.Coherent A:=by
  obtain ⟨_,_,_,_,_,_,_,g,l,m,u,_,_,_⟩:=getL z p A A A
  apply (coh g l m u).mpr
  filter_upwards [(tr_not _ _ (ram g m)).mp h] with i e
  intro v t σ j
  rw [(PlaceAPI.unram_iff v).mp e t j,one_mul]
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF
lemma vertical_one (p):z.vertical p 1=1:=rfl
lemma vertical_zero (p):z.vertical p 0=0:=rfl
lemma vertical_add (p A B):
    z.vertical p (A+B)=z.vertical p A+z.vertical p B:=by rw [vertical,vert_add,addAt]
lemma vertical_neg (p A):z.vertical p (-A) = -z.vertical p A:=by rw [vertical,vert_neg,negAt]
lemma vertical_mul (p A B):
    z.vertical p (A*B)=z.vertical p A*z.vertical p B:=by rw [vertical,vert_mul,mulAt]
lemma atPrime_one (p):z.atPrime p 1=1:=rfl
lemma atPrime_zero (p):z.atPrime p 0=0:=rfl
lemma atPrime_add (p A B):
    z.atPrime p (A+B)=z.atPrime p A+z.atPrime p B:=addAt z p A B
lemma atPrime_neg (p A):z.atPrime p (-A) = -z.atPrime p A:=negAt z p A
lemma atPrime_mul (p A B):
    z.atPrime p (A*B)=z.atPrime p A*z.atPrime p B:=mulAt z p A B
lemma one_mulL {p} (A:z.localMat p):1*A=A:=by
  obtain ⟨_,_,L,_,X,_,_,g,l,m,u,_,_,d⟩:=getL z p A A A
  have t:=rep_Gal g
  have o:=rep_iconst (rep_fin g m) (rep_arr t (rep_mat g l l)) (rep_iconst t (rep_mat g l l) (rep_matrixOne g l))
  exact ((loc g l m o u z.finite.out d).eq_iff u).mpr
    (.of_forall fun i=>by letI:=d i;letI:=Fintype.ofFinite (L i);letI:DecidableEq (L i):=Classical.typeDecidableEq _;funext v σ;exact Matrix.one_mul (X i v σ))
lemma mul_oneL {p} (A:z.localMat p):A*1=A:=by
  obtain ⟨_,_,L,_,X,_,_,g,l,m,u,_,_,d⟩:=getL z p A A A
  have t:=rep_Gal g
  have o:=rep_iconst (rep_fin g m) (rep_arr t (rep_mat g l l)) (rep_iconst t (rep_mat g l l) (rep_matrixOne g l))
  exact ((loc g l m u o z.finite.out d).eq_iff u).mpr
    (.of_forall fun i=>by letI:=d i;letI:=Fintype.ofFinite (L i);letI:DecidableEq (L i):=Classical.typeDecidableEq _;funext v σ;exact Matrix.mul_one (X i v σ))
lemma scalar_commL {p} (x) (A:z.localMat p):
    z.vertical p (z.scalar x)*A=A*z.vertical p (z.scalar x):=by
  obtain ⟨_,_,L,_,X,_,_,g,l,m,u,_,_,d⟩:=getL z p A A A
  obtain ⟨r,_,v⟩:=(rep_K g).exists_rep x
  have h:=g.reidx r
  have b:=l.reidx r
  have a:=u.reidx r
  have q:=m.reidx r
  have t:=rep_Gal h
  have e:=rep_mat h b b
  have o:=rep_iconst (rep_fin h q) (rep_arr t e) (rep_iconst t e (rep_matrixSMul h b b v (rep_matrixOne h b)))
  let f:=fun i=>d (r i)
  apply ((loc h b q o a z.finite.out f).eq_iff (loc h b q a o z.finite.out f)).mpr
  apply Filter.Eventually.of_forall
  intro i
  letI:=f i
  letI:=Fintype.ofFinite (L (r i))
  funext v σ
  simp [prod,smul_mul_assoc,Matrix.mul_smul]
lemma powComm {p} (e) (A:z.localMat p):
    z.vertical p (z.powMat p e)*A=A*z.vertical p (z.powMat p e):=
  z.scalar_commL _ _
end Params
namespace Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
lemma fliesV {p A} (h:z.k.IntegralAt p A) (s m):z.FliesV s p m m A:=
  z.flies_coherent ((z.okLocal_vertical).mpr h) (z.coherent_vertical ..) le_rfl le_rfl s
end Plates
section
open Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
lemma Params.OK.flies
    {z:Plates plain} [FlightPage z] {A} (h:z.OK A) (s p m):z.FliesV s p m m A:=
  z.fliesV (h.integralAt p) s m
end
namespace Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
lemma flies_pow (s p m) (e:(NSA.fixed Nat)):z.FliesV s p m m (z.powMat p e):=
  (z.ok_powMat p e).flies s p m
lemma fliesV_iff {s p m A}:
    z.FliesV s p m m A↔z.k.IntegralAt p A:=by
  refine ⟨fun h=>?_,fun h=>z.fliesV h _ _⟩
  have e:=z.flies_ok h
  rwa [sub_self,powMat_zero,vertical_one,one_mulL,okLocal_vertical] at e
lemma sub_refl (s p m):z.Sub s p m m:=
  z.sub_shape le_rfl le_rfl s p
lemma flies_to_sub {s p m n o A} (h:z.Sub s p n o) (j:z.Flies s p m n A):
    z.Flies s p m o A:=by
  rw [← z.one_mulL A];exact z.flies_mul h j
lemma flies_from_sub {s p m n o A} (h:z.Flies s p n o A) (j:z.Sub s p m n):
    z.Flies s p m o A:=by
  rw [← z.mul_oneL A];exact z.flies_mul h j
lemma Sub.trans {z:Plates plain} [FlightPage z] {s p m n o} (h:Sub z s p m n) (j:z.Sub s p n o):
    z.Sub s p m o:=
  z.flies_to_sub j h
lemma flies_twist_neg (s p m e):
    z.FliesV s p (m.twist e) m (z.powMat p (-e)):=by
  have h:=z.flies_twist s p (m.twist e) (-e)
  rwa [← Mode.twist_add,add_neg_cancel,Mode.twist_zero] at h
lemma twist_flies {s p m n A} (h:z.Flies s p m n A) (e):
    z.Flies s p (m.twist e) (n.twist e) A:=by
  have g:=z.flies_mul (z.flies_twist s p n e) (z.flies_mul h (z.flies_twist_neg s p m e))
  have assoc (A B C:z.localMat p):A*(B*C)=A*B*C:=by
    obtain ⟨_,_,L,_,X,Y,Z,g,l,m,u,v,w,d⟩:=getL z.toParams p A B C
    have a:=loc g l m u (loc g l m v w z.finite.out d) z.finite.out d
    have b:=loc g l m (loc g l m u v z.finite.out d) w z.finite.out d
    exact (a.eq_iff b).mpr (.of_forall fun i=>by
      letI:=d i;letI:=Fintype.ofFinite (L i);letI:DecidableEq (L i):=Classical.typeDecidableEq _;funext v σ;exact (Matrix.mul_assoc (X i v σ) (Y i v σ) (Z i v σ)).symm)
  rwa [← z.powComm (-e),assoc,← vertical_mul,← powMat_add,add_neg_cancel,
    powMat_zero,vertical_one,one_mulL] at g
lemma Sub.twist {z:Plates plain} [FlightPage z] {s p m n} (h:Sub z s p m n) (e):
    z.Sub s p (m.twist e) (n.twist e):=
  z.twist_flies h e
lemma fliesB_add {s p m n A B}
    (h:z.FliesB s p m n A) (j:z.FliesB s p m n B):
    z.FliesB s p m n (A+B):=by
  rw [FliesB,atPrime_add]
  exact z.flies_add h j
lemma fliesB_mul {s p m n o A B}
    (h:z.FliesB s p n o A) (j:z.FliesB s p m n B):
    z.FliesB s p m o (A*B):=by
  rw [FliesB,atPrime_mul]
  exact z.flies_mul h j
lemma fliesB_neg {s p m n A} (h:z.FliesB s p m n A):
    z.FliesB s p m n (-A):=by
  rw [FliesB,atPrime_neg]
  exact z.flies_neg h
lemma fliesV_add {s p m n A B}
    (h:z.FliesV s p m n A) (j:z.FliesV s p m n B):
    z.FliesV s p m n (A+B):=by
  rw [FliesV,vertical_add]
  exact z.flies_add h j
lemma fliesV_mul {s p m n o A B}
    (h:z.FliesV s p n o A) (j:z.FliesV s p m n B):
    z.FliesV s p m o (A*B):=by
  rw [FliesV,vertical_mul]
  exact z.flies_mul h j
lemma fliesV_neg {s p m n A} (h:z.FliesV s p m n A):
    z.FliesV s p m n (-A):=by
  rw [FliesV,vertical_neg]
  exact z.flies_neg h
end Plates
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Pin27
private lemma pair_values (s t:Slot):
    let f (i:fixed Bool):=Pin27.map₃ (fun (i:Bool) t s=>if i then t else s) i t s
    Legal f∧f (std false)=s∧f (std true)=t:=by
  refine ⟨?_,?_⟩
  · refine legal_fun fun _ _ a=>?_
    unfold Pin27.map₃ Pin27.env₃ Pin27.env₂ Pin27.env
    apply plot_read
    apply plot_push
    · apply plot_push
      · apply plot_push
        · exact (legal_all _).plot
        · exact a
      · exact (legal_all _).plot
    · exact (legal_all _).plot
  obtain ⟨j,_,_,u,v⟩:=pair_rep_hy t s
  exact ⟨Rep.unique (mapRep₃ (fun (i:Bool) t s=>if i then t else s) (rep_std j false) u v) v,
    Rep.unique (mapRep₃ (fun (i:Bool) t s=>if i then t else s) (rep_std j true) u v) u⟩
private lemma two_cases (i:fixed Bool):i=std false∨i=std true:=by
  obtain ⟨j,r,h⟩:=exists_rep_hy i
  apply (tr_or _ _ _ _ (h.eq_iff (rep_std j false)) (h.eq_iff (rep_std j true))).mpr
  exact Filter.Eventually.of_forall fun k=>by cases r k <;> simp
private lemma bool_empty (x:fixed Bool):x∉(∅:HFinset (fixed Bool)):=by
  intro e
  have h:Legal (fun _:fixed Bool=>(1:(⊥:Scale).R)):=
    legal_fun fun _ _ _=>(legal_all _).plot
  have i:=Scale.single_le_sumOn (s:=∅) h (fun _ _=>zero_le_one) e
  rw [Scale.sumOn_empty h] at i
  exact zero_lt_one.not_ge i
private lemma pair_set:
    HFinset.univ (fixed Bool)=insert (std false) (insert (std true) ∅)∧
    std false∉insert (std true) (∅:HFinset (fixed Bool))∧
    std true∉(∅:HFinset (fixed Bool)):=by
  refine ⟨?_,by simp [bool_empty],bool_empty _⟩
  apply HFinset.ext
  intro i
  rcases two_cases i with rfl|rfl <;> simp
private lemma leg_mu29 {I:NSA.Obj.{0}} {s:I→Slot} (leg:Legal s):
    Legal (fun i=>(s i).mu):=by
  refine legal_fun fun _ _ x=>?_
  have k:=leg.map x
  exact Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t k)
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand k))
private lemma bounded_by29 (z:Params) {g:Scale} (u:Much g.v 1 z.bar):g≤z.G:=by
  have k:Grow g.v g.v 1:=Scale.le_def.mp (le_refl g)
  have m:g≤z.r:=Scale.le_def.mpr
    ((Grow.of_abs_le (k.trans_much u).abs_lt.le).trans z.on_r.2)
  exact m.trans (z.on_h.2.le.trans z.on_G.2.1.le)
private lemma width_mod29 (u:Params) {x:Hy ℝ} (h:u.Width x):u.G.Mod x:=
  h.2.mono (bounded_by29 u u.gaps_d.2)
end Plates
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
variable [ColdPage z]
lemma ev_small {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (x) (s.mu)):
    z.ev s x=z.vx x s.mu 1:=by
  have e:=z.ev_vx hs (hx.pass hs.mu h)
  rw [z.ev_self hs,z.ver_one hs,Hom.id_comp,Hom.id_comp] at e
  exact e.symm
lemma ev_inj_small [SectionPage z] {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (x) (s.mu)):
    (z.ev s x).Injective:=by
  rw [z.ev_small hs hx h]
  exact z.vx_inc_inj (hx.pass hs.mu h)
lemma ev_large {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (s.mu) (x)):
    (z.ev s x).comp (z.vx s.mu x 1)=Hom.id _:=by
  rw [z.ev_vx hs (hs.mu.pass hx h),z.ver_one hs,Hom.id_comp]
  exact z.ev_self hs
lemma ev_surj_large {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (s.mu) (x)):
    (z.ev s x).Surjective:=by
  intro _ a
  exact ⟨_,by simpa using Hom.congr (z.ev_large hs hx h) a⟩
lemma res_eq {s t} (hs:z.Live s) (ht:t≤ s):
    z.res s t=z.ev t s.mu:=by
  rw [← z.res_ev hs ht hs.mu,z.ev_self hs,Hom.comp_id]
lemma res_self {s} (hs:z.Live s):z.res s s=Hom.id _:=
  (z.res_eq hs le_rfl).trans (z.ev_self hs)
lemma res_comp {s t u} (hs:z.Live s) (ht:t≤ s) (hu:u≤t):
    (z.res t u).comp (z.res s t)=z.res s u:=by
  rw [z.res_eq hs ht,z.res_eq hs (hu.trans ht)]
  exact z.res_ev (hs.mono ht) hu hs.mu
lemma res_surj {s t} (hs:z.Live s) (ht:t≤ s):(z.res s t).Surjective:=by
  intro _ a
  have e:=z.res_ev hs ht (hs.mono ht).mu
  rw [z.ev_self (hs.mono ht)] at e
  exact ⟨_,by simpa using Hom.congr e a⟩
variable [SectionPage z]
omit [ColdPage z] in
lemma dim_X_mass {s} (hs:z.Live s):(z.X s).dim=z.unit*z.G.res s.mu:=
  z.dim_V_mass hs.mu
section
variable {x} {I:NSA.Obj.{0}} [z.G.Small I] {s:I→Slot}
variable (hx:z.Width x) (leg:Legal s) (hs:∀ i,z.Live (s i))
variable (apart:∀ i j,i≠j→(s i).Apart (s j))
include hx leg hs apart
lemma ev_pi_inj (h:z.G.res x≤Scale.sum (fun i=>z.G.res (s i).mu)):
    (Hom.pi (fun i=>z.ev (s i) x)).Injective:=by
  rw [Hom.injective_iff_dim_le_rank,Hom.rank,z.ev_pi_dim_mass hx leg hs apart,
    z.dim_V_mass hx,min_eq_left h]
lemma ev_pi_surj (h:Scale.sum (fun i=>z.G.res (s i).mu)≤z.G.res x):
    (Hom.pi (fun i=>z.ev (s i) x)).Surjective:=by
  rw [Hom.surjective_iff_dim_le_rank,Hom.rank,z.ev_pi_dim_mass hx leg hs apart,
    min_eq_right h,HX.Obj.dim_pi (fun i=>z.X (s i)) (legal_fun fun _ _ h=>z.legal_X.map (leg.map h))]
  rw [← Scale.sum_mul (G:=z.G) (I:=I)]
  · exact le_of_eq (congrArg Scale.sum (funext (fun i=>z.dim_X_mass (hs i))))
  exact Scale.legal_res_of_mod (leg_mu29 leg) (fun i=>width_mod29 z.toParams (hs i).mu)
end
omit [SectionPage z] in
lemma ev_pair_dim_mass {s t x} (hs:z.Live s) (ht:z.Live t)
    (hx:z.Width x) (apart:s.Apart t):
    ((z.ev s x).pair (z.ev t x)).rank =
      z.unit*min (z.G.res x) (z.G.res s.mu+z.G.res t.mu):=by
  let F (i:fixed Bool):Slot:=Pin27.map₃ (fun (i:Bool) t s=>if i then t else s) i t s
  obtain ⟨leg,hs',ht'⟩:=pair_values s t
  change F (std false)=s at hs'
  change F (std true)=t at ht'
  have cases':=two_cases
  have live (i):z.Live (F i):=by
    rcases cases' i with rfl|rfl
    · rwa [hs']
    · rwa [ht']
  have ap (i j) (h:i≠j):(F i).Apart (F j):=by
    rcases cases' i with rfl|rfl <;> rcases cases' j with rfl|rfl
    · exact (h rfl).elim
    · rwa [hs',ht']
    · rw [hs',ht'];exact Or.symm apart
    · exact (h rfl).elim
  have d:=z.ev_pi_dim_mass hx leg live ap
  have leg':Legal (fun i=>z.G.res (F i).mu):=
    Scale.legal_res_of_mod (leg_mu29 leg) (fun i=>width_mod29 z.toParams (live i).mu)
  obtain ⟨univ,n1,n2⟩:=pair_set
  have eq {s t:HFinset (fixed Bool)} [z.G.Light s] [z.G.Light t] (e:s=t)
      (f:fixed Bool→z.G.R):Scale.sumOn s f=Scale.sumOn t f:=by subst t;rfl
  rw [Scale.sum,eq univ,
    Scale.sumOn_insert _ n1 leg',Scale.sumOn_insert _ n2 leg',
    Scale.sumOn_empty leg',add_zero,hs',ht'] at d
  let f i:=z.ev (F i) x
  have hA:Legal (fun i=>z.X (F i)):=legal_fun fun _ _ a=>z.legal_X.map (leg.map a)
  have hf:Legal f:=legal_fun fun _ _ a=>(z.legal_ev.map (leg.map a)).app (legal_all x).plot
  have ker:(Hom.pi f).ker=((z.ev s x).pair (z.ev t x)).ker:=by
    apply HX.Obj.Sub.ext;intro a
    rw [Hom.mem_ker,Hom.mem_ker,Hom.pair_apply]
    have h:Hom.pi f a=0↔∀ i,f i a=0:=by
      constructor
      · intro h i
        rw [← Hom.eval_pi (f:=f) hA hf,h];simp
      · intro h
        apply HX.Obj.El.pi_ext;intro i
        rw [Hom.eval_pi (f:=f) hA hf,h];simp
    rw [h]
    simp [HX.Obj.El.ext_iff]
    constructor
    · intro h
      exact ⟨by rw [← hs'];exact h _,by rw [← ht'];exact h _⟩
    · rintro ⟨a,b⟩ i
      rcases cases' i with rfl|rfl
      · rw [← hs'] at a;exact a
      · rw [← ht'] at b;exact b
  rw [← d,Hom.rank]
  apply add_left_cancel (a:=(Hom.pi f).ker.dim)
  rw [Hom.dim_ker_add_range,ker,Hom.dim_ker_add_range]
lemma ev_pair_inj {s t x} (hs:z.Live s) (ht:z.Live t)
    (hx:z.Width x) (apart:s.Apart t)
    (h:PL27 (z.G.v) (x) (s.mu+t.mu)):
    ((z.ev s x).pair (z.ev t x)).Injective:=by
  rw [Hom.injective_iff_dim_le_rank,z.ev_pair_dim_mass hs ht hx apart,z.dim_V_mass hx]
  have e:=(Scale.res_le_iff (width_mod29 z.toParams hx) ((width_mod29 z.toParams hs.mu).add (width_mod29 z.toParams ht.mu))).mpr h
  rw [Scale.res_add (width_mod29 z.toParams hs.mu) (width_mod29 z.toParams ht.mu)] at e
  exact mul_le_mul_of_nonneg_left (le_min le_rfl e) z.unit_nonneg
lemma ev_pair_surj {s t x} (hs:z.Live s) (ht:z.Live t)
    (hx:z.Width x) (apart:s.Apart t)
    (h:PL27 (z.G.v) (s.mu+t.mu) (x)):
    ((z.ev s x).pair (z.ev t x)).Surjective:=by
  rw [Hom.surjective_iff_dim_le_rank,z.ev_pair_dim_mass hs ht hx apart,
    HX.Obj.dim_prod,z.dim_X_mass hs,z.dim_X_mass ht]
  rw [← mul_add]
  have e:=(Scale.res_le_iff ((width_mod29 z.toParams hs.mu).add (width_mod29 z.toParams ht.mu)) (width_mod29 z.toParams hx)).mpr h
  rw [Scale.res_add (width_mod29 z.toParams hs.mu) (width_mod29 z.toParams ht.mu)] at e
  exact mul_le_mul_of_nonneg_left (le_min e le_rfl) z.unit_nonneg
lemma ev_inj {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.G.v) (x) (s.mu)):
    (z.ev s x).Injective:=by
  rcases le_total x s.mu with g|g
  · exact z.ev_inj_small hs hx (AlmostLE.of_le g)
  refine ((z.ev_surj_large hs hx (AlmostLE.of_le g)).bijective ?_).1
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left ((Scale.res_le_iff (width_mod29 z.toParams hx) (width_mod29 z.toParams hs.mu)).mpr h) z.unit_nonneg
lemma ev_surj {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.G.v) (s.mu) (x)):
    (z.ev s x).Surjective:=by
  rcases le_total s.mu x with g|g
  · exact z.ev_surj_large hs hx (AlmostLE.of_le g)
  refine ((z.ev_inj_small hs hx (AlmostLE.of_le g)).bijective ?_).2
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left ((Scale.res_le_iff (width_mod29 z.toParams hs.mu) (width_mod29 z.toParams hx)).mpr h) z.unit_nonneg
end Plates
end Square
end
end
section
noncomputable section
section
open NSA Growth
private lemma ceiling29 (G:Scale) {x y:Hy ℝ}
    (k:|y-x|≤horizonH⁻¹*G.v):
    x≤y+horizonH⁻¹*G.v∧AlmostEq G.v x (y+horizonH⁻¹*G.v):=by
  have n:horizonH≠0:=Much.nonzero G.below
  have t:G.Tiny (horizonH⁻¹*G.v):=by
    intro h
    apply G.below
    have u:=Grow.mul h (Grow.refl horizonH)
    rw [one_mul,mul_right_comm,inv_mul_cancel₀ n,one_mul] at u
    exact u.trans (le_refl G)
  have e:=abs_le.mp k
  refine ⟨by linarith,?_⟩
  have a:G.Tiny (y-x):=Grow.trans_much (Grow.of_abs_le (k.trans (le_abs_self _))) t
  exact (show AlmostEq G.v y x from a).symm.trans (by
    rw [AlmostEq,sub_add_cancel_left];exact t.neg)
private lemma parts29 {A B:Obj.{0}} {x y:A} {a b:B} (h:ipair x a=ipair y b):
    x=y∧a=b:=
  ⟨by simpa only [ifst_ipair] using congrArg ifst h,by simpa only [isnd_ipair] using congrArg isnd h⟩
private lemma ends29 {g x y:Hy ℝ} (h:AlmostEq g x y):
    AlmostEq g x (max x y)∧AlmostEq g x (min x y):=by
  rcases le_total x y with e|e
  · rw [max_eq_right e,min_eq_left e];exact ⟨h,.refl _⟩
  · rw [max_eq_left e,min_eq_right e];exact ⟨.refl _,h⟩
private lemma join29 {g:Scale} {a b c d e:Hy ℝ} (l:g.Tiny a) (r:g.Tiny b)
    (u:a+c=d) (v:d+b=e):AlmostEq g.v c e:=by
  rw [AlmostEq,←v,←u,show c-(a+c+b) = -(a+b) by ring]
  exact (l.add r).neg
end
namespace NSA.Scale
open Growth
variable (G:Scale)
def upper (i:MeshIndex):=G.capMesh i+horizonH⁻¹*G.v
lemma legal_upper:Legal G.upper:=by
  exact legal_fun fun _ _ h=>Lift.plot_map₂ (· + ·) (G.legal_capMesh.map h)
    (legal_all (horizonH⁻¹*G.v)).plot
open ShelfModel Transfer Pin27 Filter
lemma select29 {j:Stage} {A:Sample→Type} {B:Sample→Type}
    {I:Obj.{0}} {J:Obj.{0}} (a:Rep j I A) (b:Rep j J B)
    (P:J→I→Prop) (R:∀ n,B n→A n→Prop)
    (e:∀ (x:J) (y:I) (r:Reidx j) (X:∀ i,B (r i)) (Y:∀ i,A (r i)),
      Rep r.stage x X→Rep r.stage y Y→Tr r.stage (P x y) (fun i=>R (r i) (X i) (Y i)))
    (h:∀ x, ∃ y,P x y):∃ g:Arr J I, ∀ x,P x (g x):=by
  have f:=(tr_all J _ (fun x=>∃ y,P x y) (fun n x=>∃ y,R n x y) b (by
    intro x r X hx
    refine tr_ex I _ _ _ (a.reidx r) ?_
    intro y q Y hy
    exact e x y (r.comp q) _ _ (hx.reidx q) hy)).mp h
  obtain ⟨u,_,s⟩:=reindex_of_eventually f
  choose F hf using s
  obtain ⟨g,t⟩:=(rep_arr (b.reidx u) (a.reidx u)).exists_represented F
  refine ⟨g,?_⟩
  intro x
  obtain ⟨r,X,hx⟩:=(b.reidx u).exists_rep x
  have hg:=rep_ieval ((b.reidx u).reidx r) ((a.reidx u).reidx r) (t.reidx r) hx
  exact (e x (g x) (u.comp r) _ _ hx hg).mpr (Eventually.of_forall fun i=>hf _ _)
set_option maxHeartbeats 1000000 in
lemma choice:
    ∃ f:NSA.Arr (NSA.fixed Real) MeshIndex,∀ x,0≤x→x≤G.v→
      |G.capMesh (f x) - x|≤horizonH⁻¹*G.v:=by
  have h:∀ x,∃ i,0≤x→x≤G.v→|G.capMesh i - x|≤horizonH⁻¹*G.v:=by
    intro x
    by_cases l:0≤x∧x≤G.v
    · have g:=zero_lt_two.trans_le G.two_le
      obtain ⟨i,h⟩:=approx_meshWeight (x:=x/G.v) (div_nonneg l.1 g.le) ((div_le_one g).mpr l.2)
      refine ⟨i,fun _ _=>?_⟩
      rw [capMesh,show meshWeight i*G.v - x=(meshWeight i - x/G.v)*G.v by
        rw [sub_mul,div_mul_cancel₀ _ g.ne'],abs_mul,abs_of_pos g]
      exact mul_le_mul_of_nonneg_right h g.le
    · obtain ⟨i,_⟩:=approx_meshWeight (x:=0) le_rfl zero_le_one
      exact ⟨i,fun a b=>(l ⟨a,b⟩).elim⟩
  obtain ⟨j,N,V,n,v⟩:=pair_rep_hy horizonN G.v
  refine select29 (rep_hfin n) (rep_std j ℝ) _
    (fun i x y=>0≤x→x≤V i→|(y.val:ℝ)/N i*V i-x|≤(N i:ℝ)⁻¹*V i) ?_ h
  intro x y r X Y a b
  have k:=n.reidx r
  have l:=v.reidx r
  have m:=mapRep (Nat.cast:ℕ→ℝ) k
  have e:=mapRep (Nat.cast:ℕ→ℝ) (rep_hval k b)
  have w:=mapRep₂ (· * ·) (mapRep₂ (· / ·) e m) l
  have k:=mapRep₂ (· - ·) w a
  have t:Rep r.stage |G.capMesh y-x| (fun i=>|(Y i).val/(N (r i):ℝ)*V (r i)-X i|):=by
    simp only [abs_eq_max_neg]
    exact mapRep₂ max k (mapRep Neg.neg k)
  exact tr_arrow _ _ _ _ (predRep₂ (·≤·) (rep_std _ (0:ℝ)) a)
   (tr_arrow _ _ _ _ (predRep₂ (·≤·) a l) (predRep₂ (·≤·)
    t (mapRep₂ (· * ·) (mapRep Inv.inv m) l)))
def roundCap:=G.choice.choose
lemma upper_approx {x} (p:0≤x) (m:x≤G.v):
    x≤G.upper (G.roundCap x)∧PE27 (G.v) (x) (G.upper (G.roundCap x)):=by
  unfold upper roundCap
  exact ceiling29 G (G.choice.choose_spec x p m)
end NSA.Scale
namespace Square
open NSA Growth
namespace Params
abbrev SlotCode:=NSA.ProdObj MeshIndex (NSA.ProdObj MeshIndex (NSA.ProdObj MeshIndex MeshIndex))
def slotCode (z:Params) (s:Slot):SlotCode:=
  let r:=z.G.roundCap
  ipair (r s.a) <| ipair (r s.b) <| ipair (r s.mu) (r s.nu)
variable (z:Params)
private lemma dG29:z.d<z.G:=by
  have e:z.d<z.r:=by
    by_contra! l
    exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  exact e.trans (z.on_h.2.trans z.on_G.2.1)
private lemma width29 {x:Hy ℝ} (m:z.d.Mod x):x≤z.G.v:=
  (le_abs_self _).trans ((Grow.trans_much m (Scale.lt_def.mp z.dG29)).abs_lt.le.trans_eq
    (abs_of_nonneg (zero_le_two.trans z.G.two_le)))
private lemma mono29 {g:Scale} {x y:Hy ℝ} (n:0≤x) (l:x≤y) (m:g.Mod y):
    g.Mod x:=(Grow.of_abs_le (by rw [abs_of_nonneg n];exact l.trans (le_abs_self _))).trans m
private lemma slot29 {s:Slot} (h:z.Live s):
    s.a≤z.G.v∧s.b≤z.G.v∧s.mu≤z.G.v∧s.nu≤z.G.v:=by
  have two:z.d.Mod 2:=(HasSt.ofNat (K:=Hy ℝ) 2).bdd.weaken
  exact ⟨z.width29 h.mod.1,z.width29 (mono29 s.b_pos.le s.b_le (two.mul h.mod.1)),
    z.width29 h.mu.2,z.width29 (mono29 s.nu_pos.le s.nu_bounds.2
      (by rw [div_eq_mul_inv];exact h.mu.2.mul h.mod.2.1))⟩
private lemma trim29 {s:Slot} (h:z.Live s) {a b x:Hy ℝ} (n:0≤x)
    (l:x≤ s.t/s.a*(b-a)) (e:AlmostEq z.G.v a b):z.G.Tiny x:=by
  have u:=(h.mod.2.2.mul h.mod.2.1).mono z.dG29.le
  rw [div_eq_mul_inv,mul_comm (_*_) _] at l
  exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg n];exact l.trans (le_abs_self _)))
    (Scale.Tiny.mul_mod e.symm u)
private lemma edge29 {g:Scale} {x y u v:Hy ℝ}
    (a:AlmostEq g.v x u) (b:AlmostEq g.v y v) (e:v≤u) (p:x≤y):
    AlmostEq g.v x y:=by
  have t:g.Tiny ((y-v)+(u-x)):=Scale.Tiny.add b a.symm
  exact Grow.trans_much (Grow.of_abs_le (by
    rw [abs_of_nonpos (sub_nonpos.mpr p)]
    exact le_trans (by linarith) (le_abs_self _))) t
open NSA.ShelfModel NSA.Transfer NSA.Pin27
private def fits29 (v:ℝ) (s:Stamp):Prop:=s.b≤v∧s.a⁻¹≤v∧s.t≤v
private def code29 {n:ℕ} (f:ℝ→Fin n) (s:Stamp):=
 (f s.a,f s.b,f (s.t*s.toBand.ell),f (s.t*(s.a⁻¹-s.b⁻¹)))
section
variable {j:Stage} {s:Slot} {S:Sample→Stamp}
private lemma live29 {v:Sample→ℝ} (a:Rep j z.slotCap v) (b:Rep j s S):
 Tr j (z.Live s) (fun i=>fits29 (v i) (S i)):=by
  have l:=mapRep Stamp.toBand b
  exact tr_and _ _ _ _ (predRep₂ (·≤·) (mapRep Band.b l) a) (tr_and _ _ _ _
    (predRep₂ (·≤·) (mapRep Inv.inv (mapRep Band.a l)) a) (predRep₂ (·≤·) (mapRep Stamp.t b) a))
set_option maxHeartbeats 1000000 in
private lemma sc29 {N:Sample→ℕ} {F:∀ i,ℝ→Fin (N i)} (n:Rep j horizonN N)
    (f:Rep j z.G.roundCap F) (h:Rep j s S):
    Rep j (z.slotCode s) (fun i=>code29 (F i) (S i)):=by
  have l:=mapRep Stamp.toBand h
  have a:=mapRep Band.a l
  have b:=mapRep Band.b l
  have t:=mapRep Stamp.t h
  have u:=mapRep₂ (· * ·) t (mapRep Band.ell l)
  have v:=mapRep₂ (· * ·) t (mapRep₂ (· - ·) (mapRep Inv.inv a) (mapRep Inv.inv b))
  have r:=rep_hfin n
  have g:=rep_std j ℝ
  exact rep_ipair r (rep_prod r (rep_prod r r)) (rep_ieval g r f a)
    (rep_ipair r (rep_prod r r) (rep_ieval g r f b)
     (rep_ipair r r (rep_ieval g r f u) (rep_ieval g r f v)))
end
set_option maxHeartbeats 1500000 in
lemma representatives:
    ∃ f:NSA.Arr SlotCode (fixed Stamp),∀ s,z.Live s→z.Live (f (z.slotCode s))∧
      z.slotCode (f (z.slotCode s))=z.slotCode s:=by
  have d:Slot:=Classical.ofNonempty
  have e:∀ i,∃ t,∀ s,z.Live s→z.slotCode s=i→z.Live t∧z.slotCode t=i:=by
    intro i
    by_cases h:∃ s,z.Live s∧z.slotCode s=i
    · obtain ⟨s,h⟩:=h;exact ⟨s,fun _ _ _=>h⟩
    · exact ⟨d,fun s l e=>(h ⟨s,l,e⟩).elim⟩
  obtain ⟨j,N,V,n,v⟩:=pair_rep_hy horizonN z.slotCap
  obtain ⟨r,F,f⟩:=(rep_arr (rep_std j ℝ) (rep_hfin n)).exists_rep z.G.roundCap
  have a:=n.reidx r
  have b:=v.reidx r
  have m:=rep_hfin a
  have k:=rep_std r.stage Stamp
  have c:=rep_prod m (rep_prod m (rep_prod m m))
  have o:=Scale.select29 k c (fun i t=>∀ s,z.Live s→z.slotCode s=i→z.Live t∧z.slotCode t=i)
    (fun i y t=>∀ s,fits29 (V (r i)) s→code29 (F i) s=y→fits29 (V (r i)) t∧code29 (F i) t=y)
  have g:∃ f:NSA.Arr SlotCode (fixed Stamp),∀ i s,z.Live s→z.slotCode s=i→z.Live (f i)∧z.slotCode (f i)=i:=by
    refine o ?_ e
    intro x y q X Y hx hy
    refine tr_all _ _ _ _ (k.reidx q) ?_
    intro s w U hs
    have l:=(a.reidx q).reidx w
    have d:=(f.reidx q).reidx w
    have v:=(b.reidx q).reidx w
    have i:=hx.reidx w
    exact tr_arrow _ _ _ _ (z.live29 v hs) (tr_arrow _ _ _ _ ((z.sc29 l d hs).eq_iff i)
      (tr_and _ _ _ _ (z.live29 v (hy.reidx w)) ((z.sc29 l d (hy.reidx w)).eq_iff i)))
  obtain ⟨f,hf⟩:=g
  exact ⟨f,fun s k=>hf _ s k rfl⟩
set_option maxHeartbeats 650000 in
lemma near_slot {s t} (hs:z.Live s) (ht:z.Live t) (e:z.slotCode s=z.slotCode t):
    PE27 (z.G.v) (s.a) (t.a)∧PE27 (z.G.v) (s.b) (t.b)∧PE27 (z.G.v) (s.mu) (t.mu)∧PE27 (z.G.v) (s.nu) (t.nu):=by
  have h:z.G.roundCap s.a=z.G.roundCap t.a∧z.G.roundCap s.b=z.G.roundCap t.b∧
      z.G.roundCap s.mu=z.G.roundCap t.mu∧z.G.roundCap s.nu=z.G.roundCap t.nu:=by
    obtain ⟨r,v⟩:=parts29 e
    obtain ⟨q,u⟩:=parts29 v
    exact ⟨r,q,parts29 u⟩
  have get {x y} (e:z.G.roundCap x=z.G.roundCap y) (a:0≤x) (b:x≤z.G.v)
      (c:0≤y) (d:y≤z.G.v):PE27 (z.G.v) (x) (y):=by
    have h:=(z.G.upper_approx a b).2
    rw [e] at h;exact AlmostEq.trans h (AlmostEq.symm (z.G.upper_approx c d).2)
  obtain ⟨a,b,c,d⟩:=z.slot29 hs
  obtain ⟨u,v,w,f⟩:=z.slot29 ht
  exact ⟨get h.1 s.a_pos.le a t.a_pos.le u,get h.2.1 s.b_pos.le b t.b_pos.le v,
    get h.2.2.1 s.mu_pos.le c t.mu_pos.le w,get h.2.2.2 s.nu_pos.le d t.nu_pos.le f⟩
end Params
namespace Plates
open HX Params
variable {p:Bool} (z:Plates p) [ColdPage z] [SectionPage z]
variable {s t:Slot} {x:(NSA.Hy ℝ)}
lemma ker_trim (hx:z.Width x) (hs:z.Live s) (l:t≤ s)
    (h:PE27 (z.G.v) (t.mu) (s.mu)):
    (z.ev t x).ker=(z.ev s x).ker:=by
  have inj:=((z.res_surj hs l).bijective (by
    rw [z.dim_X_mass hs,z.dim_X_mass (hs.mono l),
      show z.G.res t.mu=z.G.res s.mu from (Scale.res_eq_iff ((hs.mono l).mu.2.mono z.dG29.le) (hs.mu.2.mono z.dG29.le)).mpr h])).1
  rw [← z.res_ev hs l hx]
  apply HX.Obj.Sub.ext;intro a
  rw [Hom.mem_ker,Hom.mem_ker,Hom.comp_apply]
  rw [← (z.res s t).apply_zero]
  exact ⟨fun e=>inj e,fun e=>by rw [e]⟩
omit [ColdPage z] in
private lemma ker_empty (hs:z.Live s) (h:PE27 (z.G.v) (s.mu) ((0:(NSA.Hy ℝ)))):
    (z.ev s x).ker=⊤:=by
  have e:(⊤:(z.X s).Sub)=⊥:=by
    rw [← Obj.Sub.dim_eq_zero,Obj.Sub.dim_top,z.dim_X_mass hs,
      show z.G.res s.mu=0 by rw [← z.G.res_zero];exact (Scale.res_eq_iff (hs.mu.2.mono z.dG29.le) z.G.mod_zero).mpr h,mul_zero]
  apply HX.Obj.Sub.ext;intro a
  rw [Hom.mem_ker,← Obj.Sub.mem_bot,← e]
  simp
set_option maxHeartbeats 900000 in
private lemma ker_sorted (hs:z.Live s) (ht:z.Live t) (hx:z.Width x)
    (e:z.slotCode s=z.slotCode t) (k:s.t≤t.t):
    (z.ev s x).ker=(z.ev t x).ker:=by
  obtain ⟨a,b,m,_⟩:=z.near_slot hs ht e
  let l:=max s.a t.a
  let r:=min s.b t.b
  have al:PE27 (z.G.v) (s.a) (l):=(ends29 a).1
  have br:PE27 (z.G.v) (s.b) (r):=(ends29 b).2
  rcases lt_or_ge l r with lt|ge
  · have c:s.Cell l r:=⟨le_max_left ..,lt.le,min_le_left ..⟩
    have d:s.trim l r≤t:=by
      rw [Slot.le_def,HB.subset,s.trim_t]
      change (t.a≤(s.trim l r).a∧(s.trim l r).b≤t.b)∧_
      rw [(c.trim lt).1,(c.trim lt).2]
      exact ⟨⟨le_max_right ..,min_le_right ..⟩,k⟩
    have cl:s.Cell s.a l:=⟨le_rfl,c.1,lt.le.trans c.2.2⟩
    have cr:s.Cell r s.b:=⟨c.1.trans lt.le,c.2.2,le_rfl⟩
    have n:PE27 (z.G.v) ((s.trim l r).mu) (s.mu):=by
      rw [c.trim_mu lt,← s.muOn_full]
      exact join29 (z.trim29 hs (s.muOn_nonneg cl.2.1) cl.mu_le al)
        (z.trim29 hs (s.muOn_nonneg cr.2.1) cr.mu_le (AlmostEq.symm br))
        (s.muOn_add s.a l r) (s.muOn_add s.a r s.b)
    exact (z.ker_trim hx hs (s.trim_le l r) n).symm.trans (z.ker_trim hx ht d (AlmostEq.trans n m))
  · have n:PE27 (z.G.v) (s.mu) ((0:(NSA.Hy ℝ))):=by
      change z.G.Tiny (s.mu-0)
      rw [sub_zero,← s.muOn_full]
      exact z.trim29 hs (s.muOn_nonneg s.lt.le) s.full.mu_le (edge29 al br ge s.lt.le)
    rw [z.ker_empty hs n,z.ker_empty ht (AlmostEq.trans (AlmostEq.symm m) n)]
lemma ker_same_slot (hs:z.Live s) (ht:z.Live t) (hx:z.Width x)
    (e:z.slotCode s=z.slotCode t):
    (z.ev s x).ker=(z.ev t x).ker:=by
  rcases le_total s.t t.t with k|k
  · exact z.ker_sorted hs ht hx e k
  · exact (z.ker_sorted ht hs hx e.symm k).symm
end Plates
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth Params
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
variable [HotPage z]
variable {s:Slot} {p:HPrime} {m n o:Mode}
variable (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m) (hn:z.Valid n)
include hs hp hm
lemma changeY_self:z.changeY s p m m=Hom.id _:=
  z.fly_one hs hp hm
include hn
lemma changeY_fly (ho:z.Valid o) {A} (h:z.Sub s p n o) (j:z.Flies s p m n A):
    (z.changeY s p n o).comp (z.fly s p m n A)=z.fly s p m o A:=by
  rw [changeY,← z.fly_mul hs hp hm hn ho h j,one_mulL]
lemma fly_changeY (ho:z.Valid o) {A} (h:z.Flies s p n o A) (j:z.Sub s p m n):
    (z.fly s p n o A).comp (z.changeY s p m n)=z.fly s p m o A:=by
  rw [changeY,← z.fly_mul hs hp hm hn ho h j,mul_oneL]
lemma changeY_comp (ho:z.Valid o) (h:z.Sub s p m n) (j:z.Sub s p n o):
    (z.changeY s p n o).comp (z.changeY s p m n)=z.changeY s p m o:=
  z.changeY_fly hs hp hm hn ho j h
lemma fly_zero [FlightPage z]:z.fly s p m n 0=0:=by
  have h:=z.flies_zero s p m n
  have e:=z.fly_add hs hp hm hn h h
  rw [show (0:z.localMat p)+0=0 by rw [← z.atPrime_zero,← atPrime_add,FlightRep.zeroB]] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)
lemma fly_neg [FlightPage z] {A} (h:z.Flies s p m n A):
    z.fly s p m n (-A) = -z.fly s p m n A:=by
  rw [eq_neg_iff_add_eq_zero,← z.fly_add hs hp hm hn (z.flies_neg h) h,
    FlightRep.negBzero z.toParams p A,z.fly_zero hs hp hm hn]
omit hn in
lemma brY_one:z.brY s p m m 1=Hom.id _:=by
  rw [brY,atPrime_one];exact z.fly_one hs hp hm
lemma brY_zero [FlightPage z]:z.brY s p m n 0=0:=by
  rw [brY,atPrime_zero];exact z.fly_zero hs hp hm hn
lemma brY_add {A B} (h:z.FliesB s p m n A) (j:z.FliesB s p m n B):
    z.brY s p m n (A+B)=z.brY s p m n A+z.brY s p m n B:=by
  rw [brY,atPrime_add];exact z.fly_add hs hp hm hn h j
lemma brY_neg [FlightPage z] {A} (h:z.FliesB s p m n A):
    z.brY s p m n (-A) = -z.brY s p m n A:=by
  rw [brY,atPrime_neg];exact z.fly_neg hs hp hm hn h
lemma brY_mul (ho:z.Valid o) {A B} (h:z.FliesB s p n o A) (j:z.FliesB s p m n B):
    z.brY s p m o (A*B)=(z.brY s p n o A).comp (z.brY s p m n B):=by
  rw [brY,atPrime_mul];exact z.fly_mul hs hp hm hn ho h j
lemma radY_brY {A} (h:z.FliesB s p m n A) (a):
    (z.radY s p n a).comp (z.brY s p m n A) =
      (z.brY s p m n A).comp (z.radY s p m a):=
  z.radY_fly hs hp hm hn h _
lemma resY_brY {t A} (ht:t≤ s) (h:z.FliesB s p m n A):
    (z.resY s t p n).comp (z.brY s p m n A) =
      (z.brY t p m n A).comp (z.resY s t p m):=
  z.resY_fly hs ht hp hm hn h
omit hn in
lemma verY_one:z.verY s p m m 1=Hom.id _:=by
  rw [verY,vertical_one];exact z.fly_one hs hp hm
lemma verY_zero [FlightPage z]:z.verY s p m n 0=0:=by
  rw [verY,vertical_zero];exact z.fly_zero hs hp hm hn
lemma verY_add {A B} (h:z.FliesV s p m n A) (j:z.FliesV s p m n B):
    z.verY s p m n (A+B)=z.verY s p m n A+z.verY s p m n B:=by
  rw [verY,vertical_add];exact z.fly_add hs hp hm hn h j
lemma verY_neg [FlightPage z] {A} (h:z.FliesV s p m n A):
    z.verY s p m n (-A) = -z.verY s p m n A:=by
  rw [verY,vertical_neg];exact z.fly_neg hs hp hm hn h
lemma verY_mul (ho:z.Valid o) {A B} (h:z.FliesV s p n o A) (j:z.FliesV s p m n B):
    z.verY s p m o (A*B)=(z.verY s p n o A).comp (z.verY s p m n B):=by
  rw [verY,vertical_mul];exact z.fly_mul hs hp hm hn ho h j
lemma radY_verY {A} (h:z.FliesV s p m n A) (a):
    (z.radY s p n a).comp (z.verY s p m n A) =
      (z.verY s p m n A).comp (z.radY s p m a):=
  z.radY_fly hs hp hm hn h _
lemma resY_verY {t A} (ht:t≤ s) (h:z.FliesV s p m n A):
    (z.resY s t p n).comp (z.verY s p m n A) =
      (z.verY t p m n A).comp (z.resY s t p m):=
  z.resY_fly hs ht hp hm hn h
variable [FlightPage z]
lemma powY_fly {A} (h:z.Flies s p m n A) (e):
    (z.powY s p n e).comp (z.fly s p m n A) =
      (z.fly s p m n A).comp (z.powY s p m e):=by
  unfold powY verY
  rw [← z.fly_mul hs hp hm hn hn (z.flies_pow _ _ _ _) h,
    ← z.fly_mul hs hp hm hm hn h (z.flies_pow _ _ _ _),powComm]
omit hn
lemma radY_powY (e a):
    (z.radY s p m a).comp (z.powY s p m e) =
      (z.powY s p m e).comp (z.radY s p m a):=
  z.radY_verY hs hp hm hm (z.flies_pow ..) _
lemma resY_powY {t} (ht:t≤ s) (e):
    (z.resY s t p m).comp (z.powY s p m e) =
      (z.powY t p m e).comp (z.resY s t p m):=
  z.resY_verY hs hp hm hm ht (z.flies_pow ..)
omit [FlightPage z] in
lemma powY_zero:z.powY s p m 0=Hom.id _:=by
  rw [powY,show ((0:(NSA.fixed Nat)):(NSA.fixed Int))=0 by exact hnatCast_zero,powMat_zero]
  exact z.verY_one hs hp hm
lemma powY_add (e d):
    z.powY s p m (e+d)=(z.powY s p m e).comp (z.powY s p m d):=by
  rw [powY,show ((e+d:(NSA.fixed Nat)):(NSA.fixed Int))=e+(d:(NSA.fixed Int)) by exact hnatCast_add _ _,powMat_add]
  exact z.verY_mul hs hp hm hm hm (z.flies_pow ..) (z.flies_pow ..)
lemma verY_twist {e} (hv:z.Valid (m.twist e)):
    (z.verY s p m (m.twist e) (z.powMat p e)).Bijective:=by
  have h:=z.flies_twist s p m e
  have j:=z.flies_twist_neg s p m e
  apply Hom.bijective_of_inverse (z.verY s p (m.twist e) m (z.powMat p (-e)))
  · intro x
    rw [← Hom.comp_apply,← z.verY_mul hs hp hm hv hm j h,← powMat_add,
      neg_add_cancel,powMat_zero,z.verY_one hs hp hm,Hom.id_apply]
  · intro y
    rw [← Hom.comp_apply,← z.verY_mul hs hp hv hm hv h j,← powMat_add,
      (add_neg_cancel),powMat_zero,z.verY_one hs hp hv,Hom.id_apply]
omit [HotPage z] hs hp hm in
lemma sub_twist (s p m) (e:(NSA.fixed Nat)):z.Sub s p (m.twist e) m:=
  z.sub_shape (by simp) (by
    rw [Mode.shift_twist]
    apply le_add_of_nonneg_right
    rw [← show hnatCast 0=(0:Hy ℤ) from hnatCast_zero,hnatCast_le]
    exact zero_le) s p
lemma range_powY {e:(NSA.fixed Nat)} (hv:z.Valid (m.twist e)):
    (z.powY s p m e).range=(z.changeY s p (m.twist e) m).range:=by
  have eq:_=z.powY s p m e:=
    z.changeY_fly hs hp hm hv hm (z.sub_twist ..) (z.flies_twist ..)
  change (z.changeY s p (m.twist e) m).comp
    (z.verY s p m (m.twist e) (z.powMat p e))=_ at eq
  rw [← eq,Hom.range,Hom.image_comp,Hom.image_top,
    (z.verY_twist hs hp hm hv).2.range,Hom.image_top]
lemma dim_powY {e:(NSA.fixed Nat)} (he:z.d.Mod (z.load e)):
    (z.powY s p m e).range.dim=z.unit*(z.B*z.G.res s.mu - z.G.res (z.fare p e*s.nu)):=by
  have hv:=hm.twist he
  rw [z.range_powY hs hp hm hv,z.dim_changeY_mass hs hp hv hm (z.sub_twist ..),
    z.cost_twist_mass hs hp hm he]
  ring
end Plates
end Square
end
end
section
noncomputable section
namespace SQ.Setup
open Growth NSA Square
open NSA.ShelfModel NSA.Transfer NSA.Pin27
set_option maxHeartbeats 240000 in
private lemma ceil_le29 (x y:Hy ℝ) (h:x≤y) (k:0≤y):
    x≤(hnatCast (Pin27.map (fun r:ℝ=>⌈r⌉₊) x):Hy ℝ)∧(hnatCast (Pin27.map (fun r:ℝ=>⌈r⌉₊) x):Hy ℝ)≤y+1:=by
  obtain ⟨j,r,s,u,v⟩:=pair_rep_hy x y
  have e:=mapRep (Nat.cast:ℕ→ℝ) (mapRep (fun a:ℝ=>⌈a⌉₊) u)
  have le:=(predRep₂ (·≤·) u v).mp h
  have nn:=(predRep₂ (·≤·) (rep_std j (0:ℝ)) v).mp k
  constructor
  · apply (predRep₂ (·≤·) u e).mpr
    exact Filter.Eventually.of_forall fun i=>Nat.le_ceil (r i)
  · apply (predRep₂ (·≤·) e (mapRep₂ (· + ·) v (rep_std j (1:ℝ)))).mpr
    filter_upwards [le,nn] with i a b
    have hx:r i≤ s i:=a
    have hy:0≤ s i:=b
    exact (Nat.cast_le.mpr (Nat.ceil_mono hx)).trans (Nat.ceil_lt_add_one hy).le
end SQ.Setup
namespace Square
open NSA Growth
namespace Params
variable (z:Params)
private lemma cast_nat_pos (e:Hy ℕ):0≤((e:Hy ℤ):Hy ℝ):=by
  rw [hintCast_hnatCast,← show hnatCast 0=(0:Hy ℝ) from hnatCast_zero,hnatCast_le]
  exact zero_le
private lemma diff_scale:z.u≤z.G:=by
  have k:Grow z.u.v z.u.v 1:=Scale.le_def.mp (le_refl z.u)
  have m:z.u≤z.r:=Scale.le_def.mpr
    ((Grow.of_abs_le (k.trans_much z.on_u.2).abs_lt.le).trans z.on_r.2)
  exact m.trans (z.on_h.2.le.trans z.on_G.2.1.le)
private lemma tiny_div29 {x:Hy ℝ} (m:z.u.Mod x):z.sharp.Tiny (x/z.n):=by
  have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have b:Much z.sharp.v x (z.n:Hy ℝ):=
    Grow.trans_much (m.mono (z.diff_scale.trans z.sharp_ge)) (k.trans_much z.on_n.2)
  intro w
  apply b
  simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
    Grow.mul w (Grow.refl (z.n:Hy ℝ))
private lemma toll29 {x y u v:Hy ℝ} (m:z.u.Mod u) (n:z.u.Mod v)
    (b:x≤y+1/(z.n:Hy ℝ)*(2*u+3*v)):AlmostLE z.G.v x y:=by
  have k:z.u.Mod (2*u+3*v):=
    ((show z.u.Mod 2 from (HasSt.ofNat (K:=Hy ℝ) 2).bdd.weaken).mul m).add
      ((show z.u.Mod 3 from (HasSt.ofNat (K:=Hy ℝ) 3).bdd.weaken).mul n)
  have q:=(z.tiny_div29 k).mono z.sharp_ge
  refine Grow.trans_much (Grow.of_abs_le ?_) q
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (abs_nonneg _)
  rw [one_div,inv_mul_eq_div] at b
  exact (sub_le_iff_le_add'.mpr b).trans (le_abs_self _)
end Params
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth
namespace Params
variable (z:Params)
open NSA.Pin27 NSA.ShelfModel NSA.Transfer
private lemma ceil_pair29 (x y:Hy ℝ):
    Pin27.map₂ (fun a b:ℝ=>⌈a/b⌉₊) x y =
    Pin27.map (fun a:ℝ=>⌈a⌉₊) (x/y):=by
  obtain ⟨_,_,_,h,k⟩:=pair_rep_hy x y
  exact Rep.unique (mapRep₂ (fun a b:ℝ=>⌈a/b⌉₊) h k)
    (mapRep (fun a:ℝ=>⌈a⌉₊) (mapRep₂ (· / ·) h k))
private lemma bill_ceil (s:Slot) (p:HPrime) :
    z.sepBill s p=2*s.m z.n*Pin27.map₂ (fun a b:ℝ => ⌈a/b⌉₊) (z.k.diff p) p.log:=by
  unfold sepBill
  congr 1
  obtain ⟨j,a,b,h,k⟩:=pair_rep_hy z.k p
  have m:=model₂ h k
  have t:=Transfer.Prog.rep_read _ (fun _=>ℕ)
    (fun ρ:(_:(_:Unit)×StationField)×Nat.Primes => ⌈diffLog ρ.1.2.K ρ.2/Real.log ↑↑ρ.2⌉₊)
    _ (fixed ℕ) (Transfer.Prog.fits _ _ _ _ _ _ m (rep_std j ℕ)) _ m
  have d:=Transfer.Prog.rep_read _ (fun _=>ℝ)
    (fun ρ:(_:(_:Unit)×StationField)×Nat.Primes=>diffLog ρ.1.2.K ρ.2)
    _ (fixed ℝ) (Transfer.Prog.fits _ _ _ _ _ _ m (rep_std j ℝ)) _ m
  have l:=mapRep Real.log (mapRep (fun n:ℕ=>(n:ℝ)) (mapRep (fun q:Nat.Primes=>q.val) k))
  exact t.unique (mapRep₂ (fun x y:ℝ => ⌈x/y⌉₊) d l)
private lemma mdiv (s:Slot):
    s.t≤(s.m z.n:(NSA.Hy ℝ))/z.n∧(s.m z.n:(NSA.Hy ℝ))/z.n≤ s.t+1/z.n:=by
  have hn:0<(z.n:(NSA.Hy ℝ)):=z.on_n.1
  rw [le_div_iff₀ hn,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm s.t]
  exact ⟨(s.m_bounds z.n).1,(s.m_bounds z.n).2.le⟩
lemma sepBill_le (s:Slot) (p:HPrime):
    (0:(NSA.Hy ℝ))≤((z.sepBill s p:(NSA.fixed Int)):(NSA.Hy ℝ))∧
    z.fare p (z.sepBill s p)≤
      2*(s.t+1/z.n)*(z.k.diff p+p.log):=by
  let d:(NSA.fixed Nat):=Pin27.map₂ (fun c l:ℝ=>⌈c/l⌉₊) (z.k.diff p) p.log
  have hd:(d:(NSA.Hy ℝ))≤z.k.diff p/p.log+1:=by
    have h:0≤z.k.diff p/p.log:=div_nonneg (z.k.diff_nonneg p) p.log_pos.le
    unfold d
    rw [ceil_pair29]
    exact (SQ.Setup.ceil_le29 _ _ le_rfl h).2
  have e:((z.sepBill s p:(NSA.fixed Int)):(NSA.Hy ℝ))=2*(s.m z.n:(NSA.Hy ℝ))*d:=by
    rw [bill_ceil]
    rw [hintCast_hnatCast,hnatCast_mul,hnatCast_mul,hnatCast_ofNat]
  constructor
  · exact cast_nat_pos _
  calc
    _=2*((s.m z.n:(NSA.Hy ℝ))/z.n)*((d:(NSA.Hy ℝ))*p.log):=by rw [fare,e];ring
    _≤_:=by
      have d0:0≤(d:(NSA.Hy ℝ)):=by
        rw [← show hnatCast 0=(0:Hy ℝ) from hnatCast_zero,hnatCast_le]
        exact zero_le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (mdiv z s).2 (by norm_num)
      · refine le_trans (mul_le_mul_of_nonneg_right hd p.log_pos.le) ?_
        rw [add_mul,one_mul,div_mul_cancel₀ _ p.log_pos.ne']
      · exact mul_nonneg d0 p.log_pos.le
      · exact mul_nonneg zero_le_two (add_nonneg s.t_pos.le (div_nonneg zero_le_one z.on_n.1.le))
lemma ratioBill_load (s:Slot):
    s.t≤((z.ratioBill s:(NSA.fixed Int)):(NSA.Hy ℝ))/z.n∧
    ((z.ratioBill s:(NSA.fixed Int)):(NSA.Hy ℝ))/z.n≤ s.t+1/z.n:=by
  rw [ratioBill,hintCast_hnatCast]
  exact mdiv z s
def toll (s:Slot) (p:HPrime):=
  z.fare p (z.ratioBill s)+z.fare p (z.sepBill s p)
lemma toll_le {p} (hp:z.Has p) (s:Slot):
    PL27 (z.G.v) (z.toll s p) (s.t*(2*z.k.diff p+3*p.log)):=by
  have b:z.toll s p≤ s.t*(2*z.k.diff p+3*p.log) +
      1/(z.n:(NSA.Hy ℝ))*(2*z.k.diff p+3*p.log):=by
    rw [toll,fare_eq]
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (z.ratioBill_load s).2 p.log_pos.le)
      (z.sepBill_le s p).2) (le_of_eq (by ring))
  exact z.toll29 (z.mod_diff p) (z.log_mod p hp) b
def gapBill (s:Slot) (p:HPrime) (m n:Mode):=
  z.step p (z.toll s p+z.fare p n.shift - z.fare p m.shift)
lemma gapBill_fare (s:Slot) (p:HPrime) (m n:Mode):
    (0:(NSA.Hy ℝ))≤((z.gapBill s p m n:(NSA.fixed Int)):(NSA.Hy ℝ))∧
    z.toll s p+z.fare p n.shift - z.fare p m.shift≤z.fare p (z.gapBill s p m n)∧
    z.fare p (z.gapBill s p m n)≤
      max (z.toll s p+z.fare p n.shift - z.fare p m.shift) 0+p.log/z.n:=
  z.fare_step_trigger p _
end Params
namespace B29
variable {g s:Scale} {a b c d x y:Hy Real}
lemma down (h:g.Mod b) (l:0≤a) (u:a≤b):g.Mod a:=
  Grow.trans (Grow.of_abs_le ((abs_of_nonneg l).le.trans (u.trans (le_abs_self _)))) h
lemma bound (h:g.Tiny c) (u:a-b≤c):AlmostLE g.v a b:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) h
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (u.trans (le_abs_self _)) (abs_nonneg _)
lemma le (h:a≤b):AlmostLE g.v a b:=
  bound g.tiny_zero (sub_nonpos.mpr h)
lemma subeq (h:AlmostEq g.v a b) (m:g.Mod a):g.Mod b:=by
  simpa only [sub_sub_cancel] using m.sub (Scale.Tiny.mod (G:=g) (x:=a-b) h)
lemma far (h:g.Mod a) (u:Much g.v 1 b) (v:0<b):a<b:=
  (le_abs_self a).trans_lt (by simpa only [abs_of_pos v] using (Grow.trans_much h u).abs_lt)
lemma twoMod (g:Scale):g.Mod 2:=by simpa only [one_add_one_eq_two] using g.mod_one.add g.mod_one
lemma ten:Growth.Grow (2:Hy Real) 10 1:=by
  refine ⟨4, ?_⟩
  norm_num
lemma fareUndo (l:1/2≤a) (h:g.Mod (b*a)):g.Mod b:=by
  have L:0<a:=by linarith
  have t:=(h.abs.add h.abs)
  have u: |b| ≤ |b*a| + |b*a| :=by
    rw [abs_mul,abs_of_pos L]
    linarith only [mul_le_mul_of_nonneg_left l (abs_nonneg b)]
  exact Grow.trans (Grow.of_abs_le (u.trans (le_abs_self _))) t
lemma resMod (u:s≤g) (m:s.Mod a):s.Mod (g.res a):=
  subeq (g:=s) (Scale.Tiny.mono (Scale.res_approx (m.mono u)) u) m
lemma resTiny (m:g.Tiny x):g.res x=0:=by
  apply Scale.res_eq
  change g.Tiny (x-(0:g.R).val)
  rw [Scale.R.val_zero,sub_zero]
  exact m
lemma res (h:g.Mod x) (k:g.Mod y) (r:x≤y):g.res x≤g.res y:=
  (Scale.res_le_iff h k).mpr (le r)
end B29
namespace Params
variable (z:Params) {s:Slot} {p:HPrime}
lemma t29 (h:z.Live s):z.d.Mod s.t:=h.mod.2.2
lemma n29:z.d.Mod (1/(z.n:Hy ℝ)):=
 ((z.tiny_div29 z.u.mod_one).mono (z.dG29.le.trans z.sharp_ge)).mod
lemma log29 (hp:z.Has p):z.d.Mod p.log:=(z.log_mod p hp).mono z.gaps_d.1.le
lemma nu29 (h:z.Live s):z.d.Mod s.nu:=by
 apply mono29 s.nu_pos.le s.nu_bounds.2
 rw [div_eq_mul_inv]
 exact h.mu.2.mul h.mod.2.1
lemma fare29 (hp:z.Has p) {e} (h:z.d.Mod (z.load e)):z.d.Mod (z.fare p e):=by
 rw [fare_eq]
 exact h.mul (z.log29 hp)
lemma undo29 (p:HPrime) {e} (h:z.d.Mod (z.fare p e)):z.d.Mod (z.load e):=by
 rw [fare_eq] at h
 exact B29.fareUndo p.log_bounds.1 h
lemma ratio29 (hs:z.Live s):z.d.Mod (z.load (z.ratioBill s)):=
 B29.down ((z.t29 hs).add z.n29) (s.t_pos.le.trans (z.ratioBill_load s).1) (z.ratioBill_load s).2
lemma sep29 (hs:z.Live s) (hp:z.Has p):z.d.Mod (z.load (z.sepBill s p)):=by
 apply z.undo29 p
 refine B29.down (((B29.twoMod z.d).mul ((z.t29 hs).add z.n29)).mul
  (((z.mod_diff p).mono z.gaps_d.1.le).add (z.log29 hp))) ?_ (z.sepBill_le s p).2
 rw [fare_eq]
 exact mul_nonneg (div_nonneg (z.sepBill_le s p).1 z.on_n.1.le) p.log_pos.le
lemma bar29 {x} (h:z.d.Mod x):z.G.res x≤z.B/10:=by
 apply (le_div_iff₀ (by norm_num: (0:z.G.R)<10)).mpr
 have m:z.d.Mod (10:Hy ℝ):=Grow.weaken B29.ten
 have a:=h.mono z.dG29.le
 have b:=m.mono z.dG29.le
 rw [← z.G.res_ofNat 10,← Scale.res_mul a b]
 exact B29.res (a.mul b) (z.on_r.2.mono (z.on_h.2.trans z.on_G.2.1).le)
  (B29.far (h.mul m) z.gaps_d.2 z.gaps.2.2.1).le
end Params
namespace Params
variable (z:Params)
lemma mod_gapBill {s p m n} (hs:z.Live s) (_hp:z.Has p)
    (hm:z.Valid m) (hn:z.Valid n):
    z.d.Mod (z.load (z.gapBill s p m n)):=by
  have t:z.d.Mod (z.toll s p):=(z.fare29 _hp (z.ratio29 hs)).add (z.fare29 _hp (z.sep29 hs _hp))
  have a:=(t.add (z.fare29 _hp hn)).sub (z.fare29 _hp hm)
  apply z.undo29 p
  refine B29.down ((a.max z.d.mod_zero).add (((z.tiny_div29 (z.log_mod p _hp)).mono
   (z.dG29.le.trans z.sharp_ge)).mod)) ?_ (z.gapBill_fare s p m n).2.2
  rw [fare_eq]
  exact mul_nonneg (div_nonneg (z.gapBill_fare s p m n).1 z.on_n.1.le) p.log_pos.le
end Params
namespace Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
lemma sub_toll {s p m n}
    (h:z.toll s p+z.fare p n.shift≤z.fare p m.shift):
    z.Sub s p m n:=by
  rw [toll,← fare_add,← fare_add,fare_mono] at h
  have e:=(z.sub_ratio s p).twist (z.sepBill s p)
  have f:=(e.trans (z.sub_sep s p)).twist n.shift
  refine Sub.trans (z.sub_shape ?_ ?_ s p)
    (Sub.trans f (z.sub_shape (by simp;exact n.shape_min) (by simp) s p))
  · simp;exact m.shape_max
  · simpa
lemma sub_gapBill (s p) (m n:Mode):
    z.Sub s p (m.twist (z.gapBill s p m n)) n:=by
  apply sub_toll
  rw [Mode.shift_twist,fare_add,add_comm (z.fare p m.shift),← sub_le_iff_le_add]
  exact (z.gapBill_fare ..).2.1
end Plates
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
variable [HotPage z] {s:Slot} {p:HPrime} (hs:z.Live s) (hp:z.Has p)
include hs hp
lemma cost_mono {m n} (hm:z.Valid m) (hn:z.Valid n) (h:z.Sub s p m n):
    z.cost s p m≤z.cost s p n:=by
  have d:=(z.changeY s p m n).range.dim_le
  rw [z.dim_changeY_mass hs hp hm hn h,(z.free_Y_mass hs hp hn).dim] at d
  exact sub_nonneg.mp (sub_le_self_iff _ |>.mp d)
variable [FlightPage z]
omit hs hp [HotPage z] in
lemma flies_gapBill (s p m n):
    z.FliesV s p m n (z.powMat p (z.gapBill s p m n)):=
  z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)
variable {m n:Mode} (hm:z.Valid m) (hn:z.Valid n)
include hm hn
omit [FlightPage z] in
lemma range_changeY {e:(NSA.fixed Nat)} (h:z.Sub s p m n)
    (j:z.FliesV s p n m (z.powMat p e)):
    (z.powY s p n e).range≤(z.changeY s p m n).range:=by
  rw [powY,verY,← z.changeY_fly hs hp hn hm hn h j,
    Hom.range,Hom.image_comp]
  exact Hom.image_le_range ..
omit [FlightPage z] in
lemma ker_changeY {e:(NSA.fixed Nat)} (h:z.Sub s p m n)
    (j:z.FliesV s p n m (z.powMat p e)):
    (z.changeY s p m n).ker≤(z.powY s p m e).ker:=by
  rw [powY,verY,← z.fly_changeY hs hp hm hn hm j h]
  intro _ x hx
  rw [Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
omit hs hp hm hn
def changeDepth (s:Slot) (p:HPrime) (m n:Mode):=
  (z.fare p (z.gapBill s p n m)+s.t*p.log)/s.a
include hs hp hm hn
omit [HotPage z] [FlightPage z] in
lemma mod_changeDepth:z.d.Mod (z.changeDepth s p m n):=by
  rw [changeDepth,div_eq_mul_inv]
  exact ((z.fare29 hp (z.mod_gapBill hs hp hn hm)).add ((z.t29 hs).mul (z.log29 hp))).mul hs.mod.2.1
lemma change_suffix (h:z.Sub s p m n):
    (z.Y s p n).rollIm (z.G.res (z.changeDepth s p m n))≤
      (z.changeY s p m n).range:=by
  refine le_trans ?_ (z.range_changeY hs hp hm hn h (z.flies_gapBill ..))
  apply z.le_powY_range hs hp hn ((z.mod_changeDepth hs hp hm hn).mono z.dG29.le)
  rw [changeDepth,div_mul_cancel₀ _ s.a_pos.ne']
  have g:s.t*p.log*n.flag≤ s.t*p.log:=
    mul_le_of_le_one_right (mul_nonneg s.t_pos.le p.log_pos.le) (by unfold Mode.flag;split <;> simp)
  exact B29.le (add_le_add le_rfl g)
lemma change_bar (h:z.Sub s p m n):
    (z.Y s p n).rollIm (z.B/10)≤(z.changeY s p m n).range:=by
  apply le_trans _ (z.change_suffix hs hp hm hn h)
  have aux {x} (hx:z.d.Mod x):z.G.res x≤z.B/10:=z.bar29 hx
  exact HX.Obj.rollIm_anti _ (aux (z.mod_changeDepth hs hp hm hn))
lemma change_ker_suffix (h:z.Sub s p m n):
    (z.changeY s p m n).ker≤
      (z.Y s p m).rollIm (z.B - z.G.res (z.changeDepth s p m n)):=
  Hom.ker_suffix (z.free_Y_mass hs hp hm) (z.free_Y_mass hs hp hn) (z.change_suffix hs hp hm hn h)
end Plates
end Square
end
end
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain) [SectionPage z]
lemma free_V₂_mass {p x} (hp:z.Has p) (hx:z.Width x):
    (z.V₂ x p).Free (2*z.B) (z.unit*z.G.res x):=by
  rw [← z.dim_V_mass hx];exact z.free_V₂_dim hp _
lemma free_Vy_mass {p x} (hp:z.Has p) (hx:z.Width x):
    (z.Vy x p).Free z.B (z.unit*z.G.res x):=by
  rw [← z.dim_V_mass hx];exact z.free_Vy_dim hp _
variable {p:HPrime} (hp:z.Has p)
include hp
lemma vy_crop {x y A} (h:z.Pass x y A):
    z.vy p x y A=(z.vy₂ p x y A).crop (z.B/2) z.B:=by
  obtain ⟨_,e⟩:=z.slice_vy hp h
  refine Hom.crop_ext _ _ (fun a=>?_)
  erw [Hom.crop_proj]
  simpa only [Hom.comp_apply] using! Hom.congr e.symm a
omit hp in
lemma vx_nat_inj {x y} {m:(NSA.fixed Nat)} (hx:z.Width x) (hy:z.Width y) (pos:0 < m)
    (h:PL27 (z.sharp.v) (x+z.logSize m) (y)):
    (z.vx x y (z.natMat m)).Injective:=by
  have nn:0≤z.logSize m:=(z.ht_nonneg _).trans (z.ht_natMat m)
  have e:z.sharp.Tiny (max (x+z.logSize m-y) 0):=h
  have a:=(e.mono (z.dG29.le.trans z.sharp_ge)).mod
  have i:z.Width (z.logSize m):=⟨nn,B29.down (hy.2.add a) nn (by
    linarith only [hx.1,le_max_left (x+z.logSize m-y) 0])⟩
  have j:z.Width (z.logSize m+x):=⟨add_nonneg nn hx.1,i.2.add hx.2⟩
  have k:=z.vx_radix i hx j pos (Growth.AlmostEq.refl _)
    (Growth.AlmostEq.refl _)
  have a:=j.pass hy (by rwa [add_comm])
  have b:z.Pass x (z.logSize m+x) (z.natMat m):=
    ⟨hx,j,z.ok_natMat m,B29.le (by rw [add_comm (z.logSize m)];exact add_le_add le_rfl (z.ht_natMat m))⟩
  have e:1*(z.natMat m)=z.natMat m:=by
    rw [← z.scalar_one,Params.natMat,← z.scalar_mul]
    congr 1
    obtain ⟨_,_,_,g,v⟩:=NSA.Pin27.bundle StationField.K z.k (z.k.nn m)
    exact ((NF.rep_fieldMul g (NF.rep_fieldOne g) v).eq_iff v).mpr (.of_forall fun _=>one_mul _)
  rw [← e,z.vx_mul a b]
  refine (z.vx_inc_inj a).comp ?_
  intro s u v eq
  have:=k.1 (x:=HX.Obj.El.pair 0 u) (x':=HX.Obj.El.pair 0 v) (by simp [eq])
  simpa using congrArg HX.Obj.El.snd this
lemma vy₂_inj {x y A} (h:z.Pass x y A) (hx:(z.vx x y A).Injective):
    (z.vy₂ p x y A).Injective:=by
  have i:(z.v x).whereIn (z.track A) z.den≤z.den:=by
    intro _ a ha
    obtain ⟨u,v⟩:=Zone.mem_whereIn.mp ha
    apply (Obj.view_eq_zero (X:=z.V x) (h:=u)).mp
    apply hx
    rw [z.vx_view h,Hom.apply_zero,Obj.view_eq_zero]
    exact v
  have j:=z.Q.red_mono p i
  rw [z.Q.red_whereIn (z.ht_v x) z.ht_den _ hp] at j
  rw [show z.Q.red p z.den=z.den₂ p from z.red_den p] at j
  rw [Hom.injective_iff]
  intro a
  induction a using Obj.El.ind
  rw [z.vy₂_view hp h,Obj.view_eq_zero,Obj.view_eq_zero]
  exact fun e=>j (Zone.mem_whereIn.mpr ⟨‹_›,e⟩)
lemma vy_inj {x y A} (h:z.Pass x y A) (hx:(z.vx x y A).Injective):
    (z.vy p x y A).Injective:=by
  rw [z.vy_crop hp h]
  exact (z.vy₂_inj hp h hx).crop _ _ (z.free_V₂_dim hp _) (z.free_V₂_dim hp _)
end Plates
end Square
end
end
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower Filter
variable {G:Scale} {κ:Sig G} {H:HX G κ} [H.Rolls] {B:G.R}
variable {C D:Stage} {M:C.Motion} {N:D.Motion}
namespace Heating
open StagePortal.Swing TLink
variable {s:ScoreScale ℕ}
  {P:StagePortal s (fun _=>C) D} (S:P.Swing (fun _=>M) N)
include S in
lemma upgrade [D.Strict] (hc:Heat H B (fun _ U V=>U.leak V) M)
    (m:M.unit=1) (n:N.unit=1)
    (g:G.R) (r:ℝ) (st:HasSt g r)
    (read:∀ a,s.Reads (fun _=>a) (r*a)) :
    Nonempty (Heat H B (fun _ U V=>g*U.leak V) N):=by
  have fits (T:Tower M):ScoreScale.FitsTower s (fun _=>T):=(read _).bound
  choose loc link root using fun X h =>
    S.hasTowerRoot (fits (hc.loc X h)) (fun _=>hc.lat h ⊤)
  let lat {X} (h:Bar B X) U:=(link X h).lat (fun _=>hc.lat h U)
  let map {X Y} (h:Bar B X) (k:Bar B Y) (f:(HX.Hom X Y)) :=
    (link X h).map (link Y k) (fun _=>hc.map h k f)
  have join {X} h U:(link X h).Join (fun _=>hc.lat h U) (lat h U):=by
    apply Bound.join
    rw [Bound,root]
    obtain ⟨a,ha⟩:=((hc.lat h U).ev_le_down (hc.lat h ⊤)).exists
    obtain ⟨b,hb⟩:=((hc.lat h ⊤).ev_down_le (hc.lat h U)).exists
    exact ⟨⟨a, .of_forall (fun _=>ha)⟩,⟨b, .of_forall (fun _=>hb)⟩⟩
  have maps {X Y} h k (f:(HX.Hom X Y)) :
      (link X h).Maps (link Y k) (fun _=>hc.map h k f) (map h k f):=by
    apply Bounded.maps
    apply bounded_of_sends (join h (f.preimage ⊤)).bound (join k ⊤).bound
    exact .of_forall (fun _ z hz=>((hc.preimage h k f brief_top z).mp hz).2)
  exact ⟨{
    loc:=loc
    lat:=lat
    map:=map
    map_id h:=(maps h h _).eq (maps_id _) (.of_forall (fun _=>hc.map_id h))
    map_add h k f g :=
      (maps h k _).eq ((maps h k f).add (maps h k g))
        (.of_forall (fun _=>hc.map_add ..))
    map_comp h k l g f :=
      (maps h l _).eq ((maps k l g).comp (maps h k f))
        (.of_forall (fun _=>hc.map_comp ..))
    inf h U V hu hv:=(join h _).eq ((join h U).inf (join h V))
      (.of_forall (fun _=>hc.inf h hu hv))
    sup h U V hu hv:=(join h _).eq ((join h U).sup (join h V))
      (.of_forall (fun _=>hc.sup h hu hv))
    roll h U d hu hd:=(join h _).eq ((join h U).down d)
      (.of_forall (fun _=>hc.roll h d hu hd))
    image h k f U V hu hv:=(maps h k f).image_sup
      (join h U) (join k V) (join k _) (.of_forall (fun _=>hc.image h k f hu hv))
    preimage h k f V hv z:=by
      rw [(join h _).eq ((join h ⊤).impose (join k V) (maps h k f))
        (.of_forall (fun _=>by apply Tower.Lat.ext;exact hc.preimage h k f hv))]
      exact Iff.rfl
    measure h U V hu hv:=by
      have e:=((join h U).reads_gap (join h V)).unique (read _)
      rw [m,n,one_mul,one_mul] at e
      rw [e]
      exact st.mul (hc.measure h hu hv)
  }⟩
lemma scale (r:ℝ) (hr:0≤r) :
    ∃ s:ScoreScale ℕ,s.Free ∧ ∀ a,s.Reads (fun _=>a) (r*a):=by
  obtain ⟨u,_,pos,lim⟩:=exists_seq_strictAnti_tendsto r
  refine ⟨{ ScoreScale.seq (Ultrafilter.of atTop) with
            wt:=u
            pos:=fun i=>hr.trans_lt (pos i) },Ultrafilter.of_le _,fun a => ?_⟩
  unfold ScoreScale.Reads ScoreScale.total
  simpa [ScoreScale.seq] using
    (lim.mul_const a).mono_left (Ultrafilter.of_le _)
end Heating
lemma exists_heat [StagePortalTheory] (H:HX G κ) [H.Rolls]
    (X:H.Obj) (B g:G.R) (hB:0<B) (h:(Much 2 1 B)) (hg:0<g) (bg:(Grow 2 g 1)) :
    ∃ (D:Stage) (_:D.Full) (_:D.Bounded) (M:D.Motion),
      M.unit=1∧Nonempty (Heat H B (fun _ U V=>g*U.leak V) M):=by
  have:Nonempty H.Obj:=⟨X⟩
  obtain ⟨C,Q,hQ⟩:=Cold.exists_cover H
  obtain ⟨v⟩:=Heating.vessel Q (B:=B) ⟨hB,h⟩
  obtain ⟨hc⟩:=v.has_heat rfl
  have:=hQ.bounded
  have:C.drift.Bounded:=Drift.bounded
  obtain ⟨s,free,read⟩:=Heating.scale (sts g) (by exact (HasSt.zero.le (has_sts bg)).mpr (AlmostLE.of_le hg.le))
  obtain ⟨D,P,N,bd,st,full,n,⟨S⟩⟩ :=
    StagePortalTheory.motion s (fun _=>Drift.motion C) 1 one_pos
  exact ⟨D,full free,bd,N,n,Heating.upgrade S hc rfl n g _ (has_sts bg) read⟩
end OAI.NumberTheory.RFS.RC
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
def seatPoint {J:NSA.Obj} (j:J):IPred J:=(by refine (im (ad (ad start J) j) _).pick ?_;exact (fun ρ x=>x=ρ.2))
namespace Plates
variable {plain:Bool} (z:Plates plain)
structure Seats (p:HPrime) (I:Type) [Fintype I]
    (e:(Arr (fixed I) (z.k.fin p))) (P:Palette z.H I):Prop where
  red {a} (U:z.C.Zone a) (i) :
    (P.pick {i} (z.red₂ p U)).dim*Fintype.card I=(z.red₂ p U).dim
  masks {s m}:z.Live s→z.Valid m → ∀ i,P.proj {i} (z.Y s p m) =
    z.fly s p m m (z.mask (seatPoint (e (std i))))
def Seated:Prop :=
  ∀ (p:HPrime),z.Has p → ∀ (I:Type) [Fintype I] [Nonempty I]
    (e:(Arr (fixed I) (z.k.fin p))),(pred (ad (ad (ad start z.toAmbient.1) p) e) (fun ρ=>Function.Bijective ρ.2)) →
    ∃ P,z.Seats p I e P
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
variable {S:X.Sub} {S':X'.Sub}
structure Ported (r:Trace X X') (s:Trace Y Y')
    (p:(HX.Hom S.obj Y)) (p':(HX.Hom S'.obj Y')):Prop where
  tray:r.down S=S'
  pour:Sends (r.on S S') s p p'
variable {p:(HX.Hom S.obj Y)} {p':(HX.Hom S'.obj Y')}
lemma Ported.mount
    {W W':C.Obj} {w:Trace W W'} {T:Z.Sub} {T':Z'.Sub}
    {q:(HX.Hom T.obj W)} {q':(HX.Hom T'.obj W')}
    (P:Ported r s p p') (Q:Ported t w q q')
    {f g f' g'} (F:Sends r t f f') (G:Sends s w g g')
    (h:Mounts f g p q):Mounts f' g' p' q':=by
  apply Mounts.of_lift
  intro x'
  obtain ⟨x,m⟩:=P.pour.source.lift x'
  obtain ⟨z,i,j⟩:=h.lift x
  have u:=F.sends (on_match.mp m)
  rw [← i] at u
  let z':=T'.inObj _ (Q.tray.le (u.down (T.inc_mem z)))
  refine ⟨z',by simp [z'], ?_⟩
  have v:Match (t.on T T') z z':=on_match.mpr (by simpa [z'])
  have a:=Q.pour.sends v
  rw [j] at a
  exact G.target.eq a (G.sends (P.pour.sends m))
lemma Ported.drip_down (P:Ported r s p p') (h:Frames r L U)
    {D} (l:L≤D) (u:D≤U) :
    drip p' (r.down D)=s.down (drip p D):=by
  have n:=h.on_frames P.tray
  have v:S'.inc.preimage (r.down D)=(r.on S S').down (S.inc.preimage D):=by
    apply Sub.ext;intro x'
    obtain ⟨x,m⟩:=n.lift x'
    rw [Hom.mem_preimage,h.down_iff (on_match.mp m),n.down_iff m,
      sup_eq_left.mpr l,sup_eq_left.mpr (S.inc.preimage_mono l),
      Hom.mem_preimage]
  rw [drip,v,P.pour.image_down n (S.inc.preimage_mono u)]
  rfl
variable [C.Rolls]
lemma Match.roll {x:X.El o} {x'} (m:Match r x x') (d) :
    Match r (x.roll d) (x'.roll d):=by
  rw [Match,← El.pair_roll]
  exact r.roll_mem d m
namespace Frames
variable (h:Frames r L U)
include h
lemma roll_down {d} (u:U⊓X.rollIm d=U.roll d) :
    r.down (X.rollIm d)=X'.rollIm d:=by
  apply Sub.ext;intro x'
  rw [mem_down,mem_rollIm]
  constructor
  · rintro ⟨x,a,m⟩
    obtain ⟨y,b,rfl⟩:=Sub.mem_roll.mp (u.le (Sub.mem_inf.mpr ⟨h.upper m,a⟩))
    obtain ⟨_,n⟩:=h.post b
    exact ⟨_,h.eq (n.roll d) m⟩
  · rintro ⟨y',rfl⟩
    obtain ⟨_,m⟩:=h.lift y'
    exact ⟨_,mem_rollIm.mpr ⟨_,rfl⟩,m.roll d⟩
lemma free {B k m n} (x:X.Free B k) (l:L.Free B m) (u:U.Free B n) :
    X'.Free B (n - m):=by
  refine ⟨x.nonneg,fun d => ?_⟩
  change (X'.rollIm d).dim=_
  rw [← h.roll_down (u.inf_rollIm x d),h.dim_down,
    inf_comm,u.inf_rollIm x,inf_comm,l.inf_rollIm x,
    u.dim_roll,l.dim_roll,mul_sub]
lemma drip_ker {B k n} (w:Wrap p B)
    (x:X.Free (2*B) k) (u:U.Free (2*B) n)
    (e:r.down S=S') :
    (r.on S S').down p.ker=S'.obj.rollIm B:=by
  rw [w.ker]
  exact (h.on_frames e).roll_down (by rw [← w.ker,w.ker_slice x u])
lemma drip_frames {B k n} (w:Wrap p B) (w':Wrap p' B)
    (x:X.Free (2*B) k) (u:U.Free (2*B) n)
    (e:r.down S=S') :
    Frames ((r.on S S').off p p') (drip p L) (drip p U) ∧
      Ported r ((r.on S S').off p p') p p':=by
  have j:=h.on_frames e
  have i:=j.off_frames (by rw [w'.ker,h.drip_ker w x u e]) w'.onto
  exact ⟨i,e,j.toPartial,i.toPartial,fun m=>off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩
end Frames
lemma Ported.wrap {B k n} (P:Ported r s p p') (h:Frames r L U)
    (j:Frames s (drip p L) (drip p U))
    (w:Wrap p B) (x:X.Free (2*B) k) (u:U.Free (2*B) n) :
    Wrap p' B where
  onto:=P.pour.surj (h.on_frames P.tray) j rfl
  swells:=by
    rw [← h.roll_down (u.inf_rollIm x B)]
    exact (down_mono r w.swells).trans P.tray.le
  ker:=(P.pour.ker (h.on_frames P.tray) j inf_le_right).trans (h.drip_ker w x u P.tray)
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
abbrev B (σ:Gal(K/ℚ)):=P.β (j,σ)^m
lemma prod_B : ∏ σ,P.B j m σ=P.X j^m:=by
  rw [P.X_prod, ← Finset.prod_pow]
lemma B_dvd (σ):P.B j m σ ∣ P.X j^m :=
  pow_dvd_pow_of_dvd (P.beta_dvd_X (j,σ)) _
lemma clean_B (σ):P.Clean (P.B j m σ):=(P.clean_beta _).pow _
variable {σ:Gal(K/ℚ)} {s:Finset (Gal(K/ℚ))}
lemma fork_B (h:σ∉s):P.Fork (P.B j m σ) (∏ τ∈s,P.B j m τ) :=
  fork_prod (P.clean_B ..) (fun τ e =>
    (P.fork_beta (fun f:(j,σ)=(j,τ)=>h ((show τ=σ from congrArg Prod.snd f.symm) ▸ e))).powers ..)
lemma combine_B {a b:P.F}
    (e:∀ σ,P.atX (P.B j m σ) a=P.atX (P.B j m σ) b) :
    P.atX (P.X j^m) a=P.atX (P.X j^m) b:=by
  classical
  rw [← P.prod_B]
  generalize (Finset.univ:Finset (Gal(K/ℚ)))=s
  induction s using Finset.induction_on with
  | empty=>rw [Finset.prod_empty,P.atX_one,P.atX_one]
  | insert σ s h ih =>
    rw [Finset.prod_insert h]
    exact (P.fork_B j m h).combine (e _) ih
open Classical
def other (σ:Gal(K/ℚ)):P.T :=
  ∏ τ∈Finset.univ.erase σ,P.B j m τ
def projector (σ:Gal(K/ℚ)):P.F:=P.focusOn (P.B j m σ) (P.other j m σ)
lemma fork_other (σ):P.Fork (P.B j m σ) (P.other j m σ) :=
  P.fork_B _ _ (Finset.notMem_erase _ _)
lemma mul_other (σ):P.B j m σ*P.other j m σ=P.X j^m:=by
  rw [← P.prod_B]
  exact Finset.mul_prod_erase _ _ (Finset.mem_univ _)
def stitch:(Gal(K/ℚ)→P.F) →ₗ[P.F] P.F :=
  ∑ σ,P.projector j m σ•LinearMap.proj σ
lemma stitch_eq (a) :
    P.stitch j m a = ∑ σ,P.projector j m σ*a σ:=by simp [stitch]
lemma stitch_at (a) (σ) :
    P.atX (P.B j m σ) (P.stitch j m a)=P.atX (P.B j m σ) (a σ):=by
  rw [P.stitch_eq,map_sum,Finset.sum_eq_single σ]
  · rw [map_mul,projector,(P.fork_other j m σ).focus.1,one_mul]
  · intro τ _ ne
    have d:P.B j m σ ∣ P.other j m τ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)
    rw [map_mul,projector,P.atX_mono_zero d (P.fork_other j m τ).focus.2,zero_mul]
  · simp
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
variable [Fintype α]
open Classical
namespace Ray
variable (R:Ray P S) {h:ℝ}
def soot (h:ℝ) (w:World S p α) :=
  R.hears h w (fun a=>Pi.single a (1:ℤ))
lemma soot_mem {w:World S p α} {s} :
    s∈R.soot h w↔w.Hit R.label 0 h (P.map ∘ s):=by
  rw [soot,R.heard]
  congr! 1
  funext a
  simp [tone,dotProduct,Pi.single_apply]
def palette (h:ℝ) (w:World S p α):=R.D.dual (R.soot h w)
lemma dual_palette (fit:R.Fits h) (w:World S p α) :
    R.D.dual (R.palette h w)=R.soot h w :=
  R.D.dual_dual (R.hear_floor fit w _)
lemma heard_iff (fit:R.Fits h) {w:World S p α} {x:α→ι→ℤ} {r} :
    r∈R.hears h w x ↔
      ∀ c∈R.palette h w,
        (∑ a,c a•(fun i=>(x a i:P.R))) ⬝ᵥ r∈R.D.ideal:=by
  have eq:P.tone x r=P.map ∘ (fun a=>r ⬝ᵥ fun i=>(x a i:P.R)):=rfl
  rw [R.heard,eq,← R.soot_mem,← R.dual_palette fit,R.D.in_dual]
  congr! 3
  rw [sum_dotProduct];simp_rw [smul_dotProduct, ← dotProduct_comm r]
  rw [dotProduct_comm]
  rfl
lemma hears_iff (fit:R.Fits h) {X:Subspace P ι} (hx:R.D.floor ι≤X)
    (w:World S p α) (x:α→ι→ℤ) :
    R.D.dual X≤R.hears h w x ↔
      ∀ c∈R.palette h w,(∑ a,c a•(fun i=>(x a i:P.R)))∈X:=by
  constructor
  · intro l c m
    rw [← R.D.dual_dual hx]
    exact fun r k=>(R.heard_iff fit).mp (l k) c m
  · intro l r k
    exact (R.heard_iff fit).mpr (fun c m=>dotProduct_comm _ r ▸ k _ (l c m))
end Ray
variable {L:Type}
def ink (P:WPrism ν J) (c:α→P.R) (x:α→L→𝓞 K):L→P.T :=
  ∑ a,c a•(fun i=>Over.ofR _ (x a i))
def blend (P:WPrism ν J) (c:α→P.R) (x:α→L→𝓞 K):L→P.F :=
  P.push (P.ink c x)
variable (P)
lemma ink_coord (b:Module.Basis ι ℤ (𝓞 K)) (c:α→P.R) (x:α→L→𝓞 K) :
    xray b (P.ink c x) = ∑ a,c a•(fun i=>(stave b (x a) i:P.R)):=by
  simp only [ink,map_sum,map_smul]
  congr! 2
  ext;simp [xray_apply,stave]
lemma blend_apply (c:α→P.R) (x:α→L→𝓞 K) (i) :
    P.blend c x i =
      ∑ a,P.ι (Over.ofL K (c a))*P.κ (x a i):=by
  change P.ι (P.ink c x i)=_
  rw [ink,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [P.κ_of, ← map_mul,Pi.smul_apply]
  exact congrArg P.ι (Algebra.smul_def (c a) (Over.ofR P.R (x a i)))
lemma blend_add (c:α→P.R) (x y:α→L→𝓞 K) :
    P.blend c (x+y)=P.blend c x+P.blend c y:=by
  ext;simp [blend_apply,mul_add,Finset.sum_add_distrib]
lemma blend_mul [Fintype L] (c:α→P.R) (A:Matrix L L K)
    (x y:α→L→𝓞 K)
    (e:∀ a,A.mulVec (fun i=>x a i)=fun i=>(y a i:K)) :
    P.blend c y=(A.map P.κ).mulVec (P.blend c x):=by
  ext i
  simp only [blend_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← congrFun (e a) i,Matrix.mulVec,dotProduct,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by rw [map_mul,mul_left_comm])
lemma blend_O (c:α→P.R) (x:α→L→𝓞 K):P.blend c x∈lanes L P.O :=
  P.push_range ▸ (show P.blend c x∈P.push.range from ⟨_,rfl⟩)
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems
lemma Gems.Shape.finite_code (g:Grid) (h:∀ c,0<g.mass c) (x:ℝ) :
    Finite {a:Shape.Code g // a.shape.vol≤x}:=by
  classical
  let:=Fintype.ofFinite g.C
  let m:=(∑ c,(g.mass c)⁻¹)+1
  have hm:0 ≤ m:=add_nonneg (Finset.sum_nonneg fun c _=>inv_nonneg.mpr (h c).le) zero_le_one
  have hm' (c:g.C):1≤g.mass c*m:=by
    rw [← div_le_iff₀' (h c),one_div]
    apply le_add_of_le_of_nonneg _ zero_le_one
    exact Finset.single_le_sum (fun c _=>inv_nonneg.mpr (h c).le) (Finset.mem_univ c)
  obtain ⟨N,hN⟩:=exists_nat_gt (x*m)
  have H (a:Shape.Code g) (ha:a.shape.vol≤x):a.n<N:=by
    have h₁:(a.n:ℝ)≤a.shape.vol*m:=by
      change _≤(∑ᶠ i,g.mass (a.cell i))*m
      rw [finsum_eq_sum_of_fintype,Finset.sum_mul]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hm' (a.cell i))
    exact_mod_cast lt_of_le_of_lt (h₁.trans (mul_le_mul_of_nonneg_right ha hm)) hN
  let p:(Σ i:Fin N,Fin i.val → g.C)→Shape.Code g :=
    fun z=>⟨z.1,z.2⟩
  exact Finite.of_injective (fun a=>(⟨⟨a.val.n,H a.val a.property⟩,a.val.cell⟩ :
    Σ i:Fin N,Fin i.val → g.C)) (fun _ _ e=>Subtype.ext (congrArg p e))
namespace Inv.Roll
open scoped BigOperators
def dyadic (bits:ℕ):Roll where
  Ω:=Fin (2^bits)×Bool
  bit:=Prod.snd
  fair f:=by
    simp [Finset.expect,Fintype.sum_prod_type,NNRat.smul_def]
    field_simp
    ring
@[simp] theorem card_dyadic (bits:ℕ) :
    Fintype.card (dyadic bits).Ω=2^(bits+1):=by
  change Fintype.card (Fin _×Bool)=_
  simp [pow_succ]
end Inv.Roll
namespace Gate
namespace Stage
variable (t:Stage)
abbrev SmallCode:={a:Shape.Code (t.g .one) // a.shape.vol≤t.I.M}
instance:Finite (SmallCode t) :=
  Shape.finite_code _ (fun c=>div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos) _
def Line (U:Type) (roll:Inv.Roll) :=
  Σ (n:Fin (t.I.M+1)) (_:Fin n.val→Option U)
    (src:t.SmallCode) (dst:roll.Ω→t.SmallCode),
     (j:roll.Ω) →
       (src.val.shape.prod (.pi fun _:Fin n.val=>t.Pair .one)).Hom (dst j).val.shape
variable {t} {U:Type} {roll:Inv.Roll}
local instance {R A B:Type} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] [Finite A] [Finite B]:Finite (A →ₗ[R] B) :=
  Finite.of_injective _ DFunLike.coe_injective
set_option synthInstance.maxSize 2048 in
instance [Finite U]:Finite (t.Line U roll):=by unfold Line;infer_instance
abbrev Line.demand (l:t.Line U roll):Demand t U roll where
  src:=l.2.2.1.1.shape
  dst i:=(l.2.2.2.1 i).1.shape
  noise := .ofFamily l.2.1
  test:=l.2.2.2.2
  src_le:=l.2.2.1.2
  dst_le i:=(l.2.2.2.1 i).2
  noise_le:=by
    change Fintype.card (Fin l.1.val)≤_
    simpa using Nat.le_of_lt_succ l.1.isLt
end Stage
namespace Script
variable (t:Script)
def Broad:Prop :=
  ∀ l:t.toStage.Line t.U t.roll, ∃ j:t.J,t.demand j=l.demand
def Eligible (k:t.Key):Prop:=∃ u,k = .mark (.mask u)
private abbrev req (r:Shard) (d:Demand t.toStage t.U t.roll):Inv.Coupon (t.cat r) t.roll where
  src:=t.adjust r d.src
  fog := .pi fun _:d.noise.I=>t.Pair r
  noise:=SlotList.wrap (t.cat r) (d.noise.map fun u=>Key.mark (.mask u))
  dst i:=t.adjust r (d.dst i)
  test:=d.test
  S:=0
open Inv.Palette
lemma broadRich (b:t.Broad) {r:Shard} {x:Cast t r} {m:x.Meets} {E:(x.palette m).Extra}
    (h:∀ j,RichAt E (t.request r j 0)):Rich E t.Eligible:=by
  intro src dst n ks
  dsimp only
  intro hs _ hd hn he
  choose u hu using he
  have:ks=fun i=>Key.mark (.mask (u i)):=funext hu
  subst ks
  intro test
  have hG:(t.I.G:ℝ)≤t.I.M:=by exact (le_self_pow₀ (by linarith [t.G_large]) (by decide:64≠0)).trans t.I.G_le
  have gn:n≤t.I.M:=hn.trans (by exact_mod_cast hG)
  let l:t.toStage.Line t.U t.roll:=⟨⟨n,Nat.lt_succ_of_le gn⟩,u,
    ⟨⟨src.n,src.cell⟩,hs.trans hG⟩,
    (fun i=>⟨⟨(dst i).n,(dst i).cell⟩,(hd i).trans hG⟩),test⟩
  obtain ⟨j,hj⟩:=b l
  change RichAt E (req t r l.demand)
  rw [← hj]
  exact h j
end Script
end Gate
end OAI.NumberTheory.EllipticRank
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ)
section
variable (l:Option ι)
set_option maxRecDepth 16384 in
lemma strike_low {z} (hz:z < -(2*M p)):r.strike n l z = ⊤ := by
  rw [strike,(D.probe_bound l).cut_top (by linarith [M_pos p])]
  exact r.gate_top n
set_option maxRecDepth 16384 in
lemma strike_high {z} (hz:2*M p<z):r.strike n l z = ⊥ := by
  rw [strike,(D.probe_bound l).cut_bot (by linarith [M_pos p])]
  exact r.gate_bot n
end
variable (i:ι)
set_option maxRecDepth 16384 in
def signal:Track r.Tan where
  atZ:=r.strike n (some i)
  anti _ _ h:=r.gate_mono n (antitone_cut _ h)
  finite:=((D.step (some i)).image (r.gate n)).subset
    (by rintro _ ⟨z,rfl⟩;exact ⟨_,⟨z,rfl⟩,rfl⟩)
  low:=(eventually_lt_atBot _).mono fun _=>r.strike_low n _
  high:=(eventually_gt_atTop _).mono fun _=>r.strike_high n _
set_option maxRecDepth 16384 in
lemma signal_box:Boxed p (r.signal n i) where
  lo:=r.strike_low n _
  hi:=r.strike_high n _
set_option maxRecDepth 16384 in
def miss (z:ℝ) (x:r.Tan) :=
  (N ι/ρ p)*r.h x - r.P n (some i) 1 x+z*r.ν (some i) x+r.premium (some i) z
set_option maxRecDepth 16384 in
lemma miss_signal (z):r.miss n i z (r.signal n i z)=0:=by
  change r.miss n i z (r.strike ..)=0
  rw [miss,h_strike]
  linear_combination -r.exercise n (some i) one_pos z
variable [Nonempty ι]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
lemma miss_sorts:Sorts (r.ν (some i)) (r.miss n i) where
  nn z x:=by
    have t:=(r.signed_le n (some i) one_pos z x).trans (r.tail_le n _ one_pos z x)
    have h:=mul_nonneg (div_pos (N_pos ι) (ρ_pos p)).le (r.h_nn x)
    unfold miss
    linarith
  cont x:=(continuous_const.add (continuous_id.mul continuous_const)).add
    (r.premium_continuous _)
  sub z x y:=by
    unfold miss
    linear_combination r.one_sub n i x y+z*(r.ν (some i)).add x y
  slope:=by intros;unfold miss;ring
  low:=(r.signal n i).low.mono fun z h=>h ▸ r.miss_signal n i z
  high:=(r.signal n i).high.mono fun z h=>h ▸ r.miss_signal n i z
set_option maxRecDepth 16384 in
def penalty (z:ℝ) (x:r.Tan):=𝔼 j,r.miss n j z x
set_option maxRecDepth 16384 in
lemma error_signal (X) {t} (ht:0<t) :
    error (r.ν (some i)) X (r.signal n i) ≤
      2*t*(r.ν (some i)) ⊤ + (2/t)*(∫ z,r.miss n i z (X z)):=by
  simpa [miss_signal] using (r.miss_sorts n i).bound X (r.signal n i) ht
omit [Nonempty ι] in
set_option maxRecDepth 16384 in
lemma penalty_out {X} (bx:Boxed p X) {z} (hz:z∉strip p) :
    r.penalty n z (X z)=0:=by
  have h (j):r.miss n j z (X z)=0:=by
    rw [bx.agree (r.signal_box n j) hz,miss_signal]
  simp [penalty,h]
set_option maxRecDepth 16384 in
lemma penalty_eq (z x) :
    r.penalty n z x=(N ι/ρ p)*r.h x - r.voices n 1 x +
      z*r.ν none x+(𝔼 i,r.premium (some i) z):=by
  simp [penalty,miss,voices,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.mul_expect,ν_avg]
set_option maxRecDepth 16384 in
lemma int_penalty (X:Track r.Tan):Integrable fun z=>r.penalty n z (X z):=by
  simp only [penalty,Finset.expect,NNRat.smul_def]
  exact (integrable_finsetSum _ fun i _=>(r.miss_sorts n i).integrable X).const_mul _
set_option maxRecDepth 16384 in
lemma error_mean (X) {t} (ht:0<t) :
    (𝔼 i,error (r.ν (some i)) X (r.signal n i)) ≤
      2*t+(2/t)*(∫ z,r.penalty n z (X z)):=by
  apply (avg_le fun i=>r.error_signal n i X ht).trans_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,ν_avg,ν_total,mul_one]
  simp only [penalty,Finset.expect,NNRat.smul_def]
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>(r.miss_sorts n i).integrable X)]
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
namespace Seg
variable {L:Type*} [Lattice L] (I:Seg L)
set_option maxRecDepth 16384 in
lemma d_mono {f:L→ℝ} (hf:Monotone f) {J:Seg L} (h:J≤I) :
    J.d f≤I.d f:=sub_le_sub (hf h.2) (hf h.1)
set_option maxRecDepth 16384 in
def slice (x:L):=mk (inf_le_inf_left x I.fst_le_snd)
set_option maxRecDepth 16384 in
def graded (x:L):=I.left (I.res_mem x)
set_option maxRecDepth 16384 in
lemma graded_le (x):I.graded x≤I:=I.left_le _
set_option maxRecDepth 16384 in
lemma graded_d (x) {f} (h:Submod f) :
    (I.graded x).d f≤(I.slice x).d f:=by
  have g:=h I.fst (x⊓I.snd)
  rw [inf_left_comm,inf_eq_left.mpr I.fst_le_snd] at g
  change f (I.fst⊔_) - f I.fst≤f (x⊓I.snd) - f (x⊓I.fst)
  linarith
end Seg
namespace Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L} (r:Frame D) (n:ℕ)
set_option maxRecDepth 16384 in
def wall (j:D.Edge):=r.gate n (D.wall j)
set_option maxRecDepth 16384 in
lemma wall_mono:Monotone (r.wall n):=(r.gate_mono n).comp D.wall_mono
set_option maxRecDepth 16384 in
@[simp] lemma wall_zero:r.wall n 0 = ⊥ := by simp [wall]
set_option maxRecDepth 16384 in
@[simp] lemma wall_last:r.wall n (Fin.last _) = ⊤ := by simp [wall]
set_option maxRecDepth 16384 in
@[simp] lemma h_wall (j):r.h (r.wall n j)=0:=r.h_gate ..
set_option maxRecDepth 16384 in
def pane (j:D.Slot):Seg r.Tan:=Seg.mk (r.wall_mono n (show j.castSucc<j.succ from Fin.castSucc_lt_succ).le)
set_option maxRecDepth 16384 in
lemma pane_snd (j:D.Slot) :
    (r.pane n j).snd=r.strike n none (D.score j):=by
  change r.gate n (D.wall j.succ)=_
  rw [D.wall_succ,strike]
set_option maxRecDepth 16384 in
lemma sum_slice (x) (f) :
    ∑ j,((r.pane n j).slice x).d f=f x - f ⊥ := by
  simpa only [wall_zero,wall_last,inf_top_eq,inf_bot_eq] using! sum_rises (fun j=>f (x⊓r.wall n j))
variable {c:ℝ}
set_option maxRecDepth 16384 in
def tails (c z:ℝ) (x:r.Tan):=𝔼 i,r.tail n (some i) c z x
set_option maxRecDepth 16384 in
lemma d_tails (I:Seg r.Tan) (c z) :
    I.d (r.tails n c z)=𝔼 i,I.d (r.tail n (some i) c z):=(Finset.expect_sub_distrib ..).symm
set_option maxRecDepth 16384 in
lemma d_voices (I:Seg r.Tan) (c) :
    I.d (r.voices n c)=𝔼 i,I.d (r.P n (some i) c):=(Finset.expect_sub_distrib ..).symm
set_option maxRecDepth 16384 in
lemma tails_mono (hc:0<c) (z):Monotone (r.tails n c z) :=
  fun _ _ h=>avg_le fun _=>r.tail_mono n _ hc z h
set_option maxRecDepth 16384 in
lemma tails_anti (hc:0<c) {s t:ℝ} (h:s≤t) (I:Seg r.Tan) :
    I.d (r.tails n c t)≤I.d (r.tails n c s):=by
  rw [d_tails,d_tails]
  exact avg_le fun _=>r.tail_anti n _ hc h I
set_option maxRecDepth 16384 in
lemma tails_dominates (hc:0<c) (z) (I:Seg r.Tan) :
    I.d (r.voices n c) - z*I.d (r.ν none)≤I.d (r.tails n c z):=by
  rw [d_tails,d_voices, ← d_avg,Finset.mul_expect, ← Finset.expect_sub_distrib]
  exact avg_le fun _=>r.tail_dominates n _ hc z I
set_option maxRecDepth 16384 in
def ribbon (j:D.Slot) (s:ℝ) :=
  r.E (fun w=>if w.1=j then max (D.X w - s) 0 else 0)
set_option maxRecDepth 16384 in
lemma ribbon_cont (j):Continuous (r.ribbon j):=by
  refine r.E.continuous fun w => ?_
  split
  · exact (continuous_const.sub continuous_id).max continuous_const
  · exact continuous_const
set_option maxRecDepth 16384 in
lemma pane_tail (hc:0<c) (l) (j:D.Slot) (s) :
    (r.pane n j).d (r.tail n l c s) =
      r.ν l ⊤ * D.law l (fun w=>if w.1=j then max (D.X w - s) 0 else 0):=by
  change r.tail n l c s (r.gate n (D.wall j.succ)) -
    r.tail n l c s (r.gate n (D.wall j.castSucc))=_
  rw [r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    ← mul_sub, ← Read.sub]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [← sub_mul,D.stripe_diff,ite_mul,one_mul,zero_mul]
set_option maxRecDepth 16384 in
lemma pane_tails (hc:0<c) (j:D.Slot) (s) :
    (r.pane n j).d (r.tails n c s)=r.ribbon j s:=by
  rw [d_tails,ribbon,E_run]
  exact avg_congr fun _=>r.pane_tail n hc ..
set_option maxRecDepth 16384 in
lemma pane_root_tail (hc:0<c) (j:D.Slot) :
    (r.pane n j).d (r.tail n none c (D.score j))=0:=by
  rw [r.pane_tail n hc,ν_total,one_mul]
  refine (D.law_diag ?_).trans (D.law none).zero
  simp [Input.X]
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
namespace Input
variable (D)
set_option maxRecDepth 16384 in
def localZ (a z:ℝ) (j:D.Slot):=(z - a*θ p*D.score j)/ρ p
set_option maxRecDepth 16384 in
lemma localZ_eq (a z) (j) :
    ρ p*D.localZ a z j=z - a*θ p*D.score j :=
  mul_div_cancel₀ _ (ρ_pos p).ne'
set_option maxRecDepth 16384 in
lemma localZ_mono (z):Monotone (D.localZ 1 z) :=
  fun _ _ h=>div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (D.score_anti.antitone h)
      (mul_pos one_pos (θ_pos p)).le) _) (ρ_pos p).le
set_option maxRecDepth 16384 in
lemma localZ_shift (z j) :
    D.localZ 2 (z+θ p*D.score j) j=D.localZ 1 z j:=by
  unfold localZ
  ring
end Input
namespace Frame
variable (r:Frame D)
set_option maxRecDepth 16384 in
lemma sum_ribbon (a z) :
    ∑ j,ρ p*r.ribbon j (D.localZ a z j)=r.call a z:=by
  unfold ribbon call
  rw [← Finset.mul_sum, ← Read.sum, ← Read.mul]
  refine r.E.congr fun w => ?_
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),mul_max_of_nonneg _ _ (ρ_pos p).le,
    mul_sub,D.localZ_eq,mul_zero,Input.switch,Input.R]
  ring_nf
variable (n:ℕ)
set_option maxRecDepth 16384 in
def cell (c a:ℝ) (j:D.Slot) (z:ℝ) (x:r.Tan) :=
  ((r.pane n j).slice x).d (r.Q n c a z)+ρ p*r.ribbon j (D.localZ a z j)
set_option maxRecDepth 16384 in
lemma sum_cell (c a z x) : ∑ j,r.cell n c a j z x=r.Q n c a z x:=by
  unfold cell
  rw [Finset.sum_add_distrib,sum_slice,Q_bot,sum_ribbon,sub_add_cancel]
set_option maxRecDepth 16384 in
lemma cell_cont (c a j x):Continuous (fun z=>r.cell n c a j z x) :=
  ((r.Q_cont n c a _).sub (r.Q_cont n c a _)).add
    (continuous_const.mul ((r.ribbon_cont j).comp
      ((continuous_id.sub continuous_const).div_const _)))
set_option maxRecDepth 16384 in
lemma d_Q (c a z) (I:Seg r.Tan) :
    I.d (r.Q n c a z) =
      I.d r.h/c - a*θ p*I.d (r.P n none (a*c)) -
      ρ p*I.d (r.voices n c)+z*I.d (r.ν none):=by
  unfold Seg.d Q H
  ring
variable {c a:ℝ}
set_option maxRecDepth 16384 in
lemma cell_nn (hc:0<c) (ha:0<a) (j z x) :
    0≤r.cell n c a j z x:=by
  let I:=(r.pane n j).graded x
  unfold cell
  refine le_trans ?_ (add_le_add_left ((r.pane n j).graded_d x (r.Q_sub n hc ha z)) _)
  have cp:=mul_pos ha hc
  have root:I.d (r.P n none (a*c)) - D.score j*I.d (r.ν none)≤0 :=
    (r.tail_dominates n none cp (D.score j) I).trans
      (((r.pane n j).d_mono (r.tail_mono n none cp _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_root_tail n cp j))
  have ends:I.d (r.voices n c) - D.localZ a z j*I.d (r.ν none) ≤
      r.ribbon j (D.localZ a z j) :=
    (r.tails_dominates n hc _ I).trans
      (((r.pane n j).d_mono (r.tails_mono n hc _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_tails n hc j _))
  have nn:0≤I.d r.h/c :=
    div_nonneg (sub_nonneg.mpr ((r.h_wall n j.castSucc).trans_le (r.h_nn _))) hc.le
  rw [d_Q]
  change 0≤I.d r.h/c - _ - _+_+_
  have:=ρ_pos p
  have:=θ_pos p
  linear_combination nn+(a*θ p)*root+ρ p*ends +
    I.d (r.ν none)*D.localZ_eq a z j
set_option maxRecDepth 16384 in
lemma Q_nn (hc:0<c) (ha:0<a) (z x):0≤r.Q n c a z x :=
  (Finset.sum_nonneg (fun j _=>r.cell_nn n hc ha j z x)).trans_eq (r.sum_cell n c a z x)
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Filter
variable {L:Type*} [Lattice L] [BoundedOrder L] {k:ℕ}
set_option maxRecDepth 16384 in
structure Loom (L:Type*) [Lattice L] [BoundedOrder L] (k:ℕ) where
  wall:Fin (k+1)→L
  mono:Monotone wall
  zero:wall 0 = ⊥
  last:wall (Fin.last _) = ⊤
  shift:Fin k→ℝ
  anti:Antitone shift
namespace Loom
variable (w:Loom L k) (x:Fin k→L)
set_option maxRecDepth 16384 in
def row:Fin (k+1)→L:=Fin.induction ⊥ (fun j a=>a⊔(x j⊓w.wall j.succ))
set_option maxRecDepth 16384 in
lemma row_zero:w.row x 0 = ⊥ := by simp [row]
set_option maxRecDepth 16384 in
lemma row_succ (j:Fin k) :
    w.row x j.succ=w.row x j.castSucc⊔(x j⊓w.wall j.succ):=by simp [row]
set_option maxRecDepth 16384 in
lemma row_le (j):w.row x j≤w.wall j:=by
  induction j using Fin.induction with
  | zero=>rw [row_zero];exact bot_le
  | succ j ih =>
    rw [row_succ]
    exact sup_le (ih.trans (w.mono Fin.castSucc_lt_succ.le)) inf_le_right
set_option maxRecDepth 16384 in
lemma row_ge (j) {a} (h:∀ i,i.succ≤j→a≤x i):a⊓w.wall j≤w.row x j:=by
  cases j using Fin.cases with
  | zero=>simp [row_zero,w.zero]
  | succ j =>
    rw [row_succ]
    exact le_sup_of_le_right (inf_le_inf_right _ (h j le_rfl))
set_option maxRecDepth 16384 in
def weave:=w.row x (Fin.last _)
set_option maxRecDepth 16384 in
lemma weave_mono:Monotone w.weave:=by
  intro x y h
  suffices ∀ j,w.row x j≤w.row y j from this _
  intro j
  induction j using Fin.induction with
  | zero=>simp [row_zero]
  | succ j ih =>
    rw [row_succ,row_succ]
    exact sup_le_sup ih (inf_le_inf_right _ (h j))
set_option maxRecDepth 16384 in
lemma weave_const (a):w.weave (fun _=>a)=a:=by
  apply le_antisymm
  · suffices ∀ j,w.row (fun _=>a) j≤a from this _
    intro j
    induction j using Fin.induction with
    | zero=>simp [row_zero]
    | succ j ih=>rw [row_succ];exact sup_le ih inf_le_left
  · simpa [weave,w.last] using w.row_ge (fun _=>a) (Fin.last _) (fun _ _=>le_refl a)
set_option maxRecDepth 16384 in
lemma inf_row (hx:Antitone x) (j:Fin k) :
    w.row x j.castSucc⊓(x j⊓w.wall j.succ)=x j⊓w.wall j.castSucc :=
  le_antisymm (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (w.row_le _ _)))
    (le_inf (w.row_ge x _ fun _ h=>hx (le_of_lt h))
      (inf_le_inf_left _ (w.mono Fin.castSucc_lt_succ.le)))
set_option maxRecDepth 16384 in
lemma charge (hx:Antitone x) {f} (hf:Submod f) :
    f (w.weave x) - f ⊥ ≤
      ∑ j,(f (x j⊓w.wall j.succ) - f (x j⊓w.wall j.castSucc)):=by
  have tel:=sum_rises (fun j=>f (w.row x j))
  rw [row_zero] at tel
  rw [weave, ← tel]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [row_succ, ← w.inf_row x hx j]
  linear_combination hf (w.row x j.castSucc) (x j⊓w.wall j.succ)
variable (X:Track L)
set_option maxRecDepth 16384 in
def thread (z:ℝ) (j):=X (z + -w.shift j)
set_option maxRecDepth 16384 in
lemma thread_anti (z):Antitone (w.thread X z) :=
  fun _ _ h=>X.anti (add_le_add_right (neg_le_neg (w.anti h)) z)
set_option maxRecDepth 16384 in
def shear:Track L where
  atZ z:=w.weave (w.thread X z)
  anti _ _ h:=w.weave_mono (fun _=>X.anti (add_le_add_left h _))
  finite:=((Set.Finite.pi' fun _=>X.finite).image w.weave).subset (by
    rintro _ ⟨z,rfl⟩;exact ⟨_,fun _=>⟨_,rfl⟩,rfl⟩)
  low:=by
    have h:∀ᶠ z in atBot, ∀ j,w.thread X z j = ⊤ :=
      eventually_all.mpr fun j=>(X.later _).low
    exact h.mono fun _ e=>(congrArg _ (funext e)).trans (w.weave_const _)
  high:=by
    have h:∀ᶠ z in atTop, ∀ j,w.thread X z j = ⊥ :=
      eventually_all.mpr fun j=>(X.later _).high
    exact h.mono fun _ e=>(congrArg _ (funext e)).trans (w.weave_const _)
set_option maxRecDepth 16384 in
lemma shear_atZ (z:ℝ):(w.shear X).atZ z=w.weave (w.thread X z):=rfl
set_option maxRecDepth 16384 in
lemma shear_error (v:Conjectures.Bsd.SeedC03.HeckeWeil.AR.Val L) {t} (t0:0≤t) (h:∀ j, |w.shift j| ≤ t) :
    error v X (w.shear X)≤2*t*(v ⊤ - v ⊥):=by
  apply error_interleave _ _ _ t0
  · intro z
    rw [shear_atZ, ← w.weave_const (X _)]
    apply w.weave_mono
    exact fun j=>X.anti (add_le_add_right ((neg_le_abs _).trans (h j)) z)
  · intro z
    rw [shear_atZ, ← w.weave_const (X _)]
    apply w.weave_mono
    intro j
    exact X.anti (by linarith only [(le_abs_self _).trans (h j)])
end Loom
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
omit [FlagTheory.{u}] in
set_option maxRecDepth 16384 in
lemma exp_second {B:Type*} {u:Filter B} {s:B→ℝ}
    (hs:Tendsto s u (𝓝 0)) (hp:∀ b,0<s b) (x:ℝ) :
    Tendsto (fun b=>(exp (s b*x) - 1 - s b*x)/s b^2) u (𝓝 (x^2/2)):=by
  have h:=(hs.mul_const x).abs
  rw [zero_mul,abs_zero] at h
  have g:=hs.mul_const (|x|^3*(4/(6*3)))
  rw [zero_mul] at g
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _=>dist_nonneg) ?_ g)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have a:=hp b
  have e:=exp_bound hb (by decide:0<3)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_mul,abs_of_pos a] at e
  rw [Real.dist_eq,div_sub' (by positivity),abs_div,
    abs_of_pos (sq_pos_of_pos a),div_le_iff₀ (by positivity)]
  ring_nf at e ⊢
  exact e
namespace Bin
variable (b:Bin D)
set_option maxRecDepth 16384 in
def E:=Read.mixture (fun i=>D.law (some i)) (fun i=>b.m_nn (some i) b.I.snd_mem)
set_option maxRecDepth 16384 in
lemma E_run (f):b.E f=𝔼 i,b.m (some i) b.I.snd*D.law (some i) f :=
  Read.mixture_run ..
set_option maxRecDepth 16384 in
lemma E_const (c):b.E (fun _=>c)=b.I.d b.X.game.b*c:=by
  rw [E_run,Lab.d_b,Finset.expect_mul]
  exact avg_congr fun i=>by rw [D.law_const];rfl
set_option maxRecDepth 16384 in
lemma E_center:b.E (fun w=>D.X w - D.R w)=0:=by
  simp [E_run,Read.sub,D.X_mean,D.R_mean]
set_option maxRecDepth 16384 in
def free (s:ℝ):=b.E (fun w=>exp (s*(D.X w - D.R w)))
end Bin
namespace Frame
variable (r:Frame D)
set_option maxRecDepth 16384 in
lemma lim_E {f:Bin D→D.Ω→ℝ} {g} (h:∀ w,Tendsto (fun b=>f b w) r.u (𝓝 (g w))) :
    Tendsto (fun b=>b.E (f b)) r.u (𝓝 (r.E g)):=by
  simp_rw [Bin.E_run,E_run]
  exact tendsto_avg fun i=>(r.lim_ν (some i) ⊤).mul ((D.law _).limit h)
set_option maxRecDepth 16384 in
def baseline:=r.E (fun w=>(D.X w - D.R w)^2/2)
set_option maxRecDepth 16384 in
lemma baseline_ge:(1 - δ p)/2≤r.baseline:=by
  rw [baseline, ← r.E_const ((1 - δ p)/2),E_run,E_run]
  refine avg_le fun i=>mul_le_mul_of_nonneg_left ?_ (r.ν_nn ..)
  rw [D.law_const,Read.div]
  exact div_le_div_of_nonneg_right (D.variance i) (by norm_num)
set_option maxRecDepth 16384 in
lemma lim_free {c:ℝ} (hc:0<c) :
    Tendsto (fun b=>(b.free (b.t*c) - 1)/(b.t*c)^2) r.u (𝓝 r.baseline):=by
  have err:Tendsto (fun b=>(1 - b.I.d b.X.game.b)/(b.t*c)^2) r.u (𝓝 0):=by
    have t:=((r.lim.pow 2).const_mul (K p)).div_const (c^2)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div] at t
    refine squeeze_zero (fun b=>div_nonneg (sub_nonneg.mpr b.btotal_le) (sq_nonneg _))
      (fun b => ?_) t
    have:=b.pos
    field_simp
    linear_combination b.btotal_ge
  have main:Tendsto (fun b=>b.E (fun w =>
      (exp (b.t*c*(D.X w - D.R w)) - 1 - b.t*c*(D.X w - D.R w))/(b.t*c)^2))
      r.u (𝓝 r.baseline) :=
    r.lim_E (fun w=>exp_second (r.lim_scale c) (fun b=>mul_pos b.pos hc) _)
  rw [← sub_zero r.baseline]
  refine (main.sub err).congr fun b => ?_
  rw [Read.div,Read.sub,Read.sub,Read.mul,Bin.E_center,Bin.E_const,Bin.free]
  ring
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
set_option maxRecDepth 16384 in
private lemma walk {k:ℕ} (g:Fin k→Fin (k+1)→ℝ)
    (anti:∀ j,Antitone (fun i=>g i j)) (lo:∀ i,g i 0≤0)
    (hi:∀ i,0≤g i (Fin.last _)) :
    0 ≤ ∑ i,(g i i.succ - g i i.castSucc):=by
  cases k with
  | zero=>simp
  | succ k =>
    rw [Finset.sum_sub_distrib,sub_nonneg,Fin.sum_univ_succ,Fin.sum_univ_castSucc
      (fun i:Fin (k+1)=>g i i.succ),add_comm _ (∑ _,_)]
    exact add_le_add
      (Finset.sum_le_sum (fun i _=>anti _ Fin.castSucc_lt_succ.le))
      ((lo _).trans (hi _))
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L} (r:Frame D) (n:ℕ) {c:ℝ}
set_option maxRecDepth 16384 in
def tilted (c z:ℝ) (x:r.Tan) :=
  ∑ j:D.Slot,r.cell n c 2 j (z+θ p*D.score j) x
set_option maxRecDepth 16384 in
lemma tilted_lower_scale (hc:0<c) (z x) :
    r.tilted n c z x≤r.Q n c 1 z x:=by
  rw [tilted, ← sum_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  have sub:((r.pane n j).slice x).snd≤r.strike n none (D.score j) :=
    (r.pane_snd n j) ▸ inf_le_right
  rw [cell,cell,D.localZ_shift,d_Q,d_Q,one_mul c]
  have:=θ_pos p
  linear_combination θ p*r.double_on n none hc (D.score j) ((r.pane n j).slice x) sub
set_option maxRecDepth 16384 in
private def gapFn (c s:ℝ) (x y:r.Tan) :=
  (r.tails n (2*c) s y - r.tails n (2*c) s (x⊓y)) +
    (r.voices n c (x⊓y) - r.voices n (2*c) (x⊓y))
set_option maxRecDepth 16384 in
private lemma gapFn_inc (c s x) (I:Seg r.Tan) :
    I.d (r.gapFn n c s x)=(I.d (r.tails n (2*c) s) - (I.slice x).d (r.tails n (2*c) s)) +
      ((I.slice x).d (r.voices n c) - (I.slice x).d (r.voices n (2*c))):=by
  simp only [Seg.d,gapFn,Seg.slice,Seg.mk_snd,Seg.mk_fst]
  ring
set_option maxRecDepth 16384 in
private lemma gapFn_sum (hc:0<c) (z x) :
    0 ≤ ∑ j,(r.pane n j).d (r.gapFn n c (D.localZ 1 z j) x):=by
  have hp:0<2*c:=by positivity
  refine walk (fun j k=>r.gapFn n c (D.localZ 1 z j) x (r.wall n k)) ?_ ?_ ?_
  · intro k i j h
    exact add_le_add_left (r.tails_anti n hp (D.localZ_mono z h)
      (Seg.mk (show x⊓r.wall n k≤_ from inf_le_right))) _
  · intro j
    simp [gapFn]
  · intro j
    exact add_nonneg
      (sub_nonneg.mpr (r.tails_mono n hp _ inf_le_right))
      (sub_nonneg.mpr (r.voices_double n hc _))
set_option maxRecDepth 16384 in
lemma tilted_upper_scale (hc:0<c) (z x) :
    r.tilted n c z x≤2*r.Q n (2*c) 1 z x:=by
  have hp:0<2*c:=by positivity
  have:=ρ_pos p
  rw [tilted, ← sum_cell,Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine (mul_nonneg this.le (r.gapFn_sum n hc z x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [gapFn_inc,r.pane_tails n hp,cell,cell,d_Q,d_Q,one_mul (2*c),D.localZ_shift]
  linear_combination ρ p*r.tails_dominates n hp (D.localZ 1 z j) ((r.pane n j).slice x) +
    ((r.pane n j).slice x).d (r.ν none)*D.localZ_eq 1 z j
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
open Analytic NumberField
lemma propagate [Spectrum.WAPI]:Propagate:=by
  obtain ⟨K,_,_,_,sqrt,lift⟩:=common_field
  have:IsTotallyComplex K:=tc_of_i sqrt
  intro C h
  have pc:=Studio.cutRate_pos C h
  let k:=paint (Studio.cutRate C h)+1
  have pk:1≤k:=by unfold k paint;linarith
  refine ⟨k+8*lint K+k*lint K^6,by linarith [(lint_bound K).1,mul_nonneg (show 0≤k by linarith) (show 0≤lint K^6 by positivity)],?_⟩
  intro F _ _ _ i S P law harvest gauss destruction engines
  have:IsTotallyComplex F:=tc_of_i i
  obtain ⟨ι⟩:=lift i
  have s:Studio P ι C:=⟨h,engines ι⟩
  have f (j:F →+* F):Studio P j C:=⟨h,engines j⟩
  exact ⟨Payload.packets pk le_rfl (s.cut.payload pc le_rfl)
      (fun j=>(f j).cut.payload pc le_rfl),s.calibrate.2⟩
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
