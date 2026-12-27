import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V027
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE27,AlmostLE → PL27,Much → PM27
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
theorem matZero28 (w:Params):(0:w.mat)+0=0:=by
 obtain ⟨_,_,_,g,l⟩:=pair_rep_hy w.k w.L
 have e:=NF.rep_matrixZero g l l
 exact ((NF.rep_matrixAdd g l l e e).eq_iff e).mpr (.of_forall fun _=>zero_add _)
end Square.Plates
namespace Igneous.Freeze
open Square EC
open NSA.Pin21
theorem test28 {E:Env} {p:HPrime} (hp:TestPrime E p):
    NSA.Pin21.pred (ad (ad start (job E)) p) (fun s:Σ _:Pin27.Root (Job E),Nat.Primes=>s.1.2.Test s.2):=by
 obtain ⟨_,_,_,a,b⟩:=pair_rep_hy (job E) p
 exact (NSA.Transfer.Prog.tr_readProp _ (fun s:Σ _:Pin27.Root (Job E),Nat.Primes=>s.1.2.Test s.2) _ _ (Pin27.model₂ a b)).mpr
  ((Pin27.predRep₂ (fun (j:Job E) q=>j.Test q) a b).mp hp)
end Igneous.Freeze
end OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.RankCircuits.NSA.StdPart
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w:K}
private theorem AlmostEq.inv (h:AlmostEq g x y) (hx:Grow g 1 x) (hy:Grow g 1 y) :
    AlmostEq g x⁻¹ y⁻¹:=by
  have e:=(h.symm.mul_right hx.inv_bounded).mul_right hy.inv_bounded
  rw [mul_comm y,mul_assoc,mul_inv_cancel₀ (hy.nonzero one_ne_zero),
    mul_one,mul_inv_cancel₀ (hx.nonzero one_ne_zero),one_mul] at e
  exact e
end OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
class EmbedStd (K:Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  up:ℝ → K
  mono:StrictMono up
  add (a b:ℝ):up (a+b) = up a + up b
  mul (a b:ℝ):up (a*b) = up a * up b
  zero:up 0 = 0
  one:up 1 = 1
instance:EmbedStd (NSA.fixed Real) where
  up:=std
  mono:=std_strictMono
  add:=std_add
  mul:=std_mul
  zero:=rfl
  one:=rfl
instance (g:Scale):EmbedStd g.R where
  up:=g.ofReal
  mono _ _ h:=Scale.R.val_lt.mp (std_strictMono h)
  add a b:=Scale.R.val_eq.mp (std_add a b)
  mul a b:=Scale.R.val_eq.mp (std_mul a b)
  zero:=rfl
  one:=rfl
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
namespace EmbedStd
variable (K) in
abbrev hom:ℝ →+* K where
  toFun:=up
  map_zero':=zero
  map_one':=one
  map_add':=add
  map_mul':=mul
lemma ofNat (n:ℕ) [n.AtLeastTwo]:(up (ofNat(n)):K) = ofNat(n) :=
  map_ofNat (hom K) n
lemma natCast (n:ℕ):(up (↑n):K) = ↑n :=
  map_natCast (hom K) n
lemma intCast (n:ℤ):(up (↑n):K) = ↑n :=
  map_intCast (hom K) n
lemma ratCast (n:ℚ):(up (↑n):K) = ↑n :=
  map_ratCast (hom K) n
lemma neg (a:ℝ):(up (-a):K) = -(up a) :=
  map_neg (hom K) a
lemma inv (a:ℝ):(up (a⁻¹):K) = (up a)⁻¹ :=
  map_inv₀ (hom K) a
lemma abs (a:ℝ):(up (|a|):K) = |(up a)| :=
  by rw [abs_eq_max_neg,abs_eq_max_neg,mono.monotone.map_max,neg]
lemma sub (a b:ℝ):(up (a-b):K) = (up a)-(up b) :=
  map_sub (hom K) a b
lemma div (a b:ℝ):(up (a/b):K) = (up a)/(up b) :=
  map_div₀ (hom K) a b
lemma pow (a:ℝ) (n:ℕ):(up (a^n):K) = (up a)^n :=
  map_pow (hom K) a n
lemma min (a b:ℝ):(up (min a b):K) = min (up a) (up b) :=
  mono.monotone.map_min
lemma max (a b:ℝ):(up (max a b):K) = max (up a) (up b) :=
  mono.monotone.map_max
lemma eq (a b:ℝ):(up a:K) = up b ↔ a = b:=mono.injective.eq_iff
lemma lt (a b:ℝ):(up a:K) < up b ↔ a < b:=mono.lt_iff_lt
lemma le (a b:ℝ):(up a:K) ≤ up b ↔ a ≤ b:=mono.le_iff_le
lemma bounded (a:ℝ):OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((up a:K)) (1):=by
  obtain ⟨n,h⟩:=pow_unbounded_of_one_lt |a| (by norm_num:(1:ℝ)<2)
  refine ⟨n,?_⟩
  have l:=(le (K:=K) ..).mpr h.le
  rw [abs,pow,ofNat] at l
  simpa using l
theorem estimates (a:ℝ) :
    (OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((up a:K)) (1)) ∧ ((up a:K) = 0 ∨ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) ((up a:K))):=by
  refine ⟨bounded a,or_iff_not_imp_left.mpr fun ha => ?_⟩
  have h:=bounded (K:=K) (a⁻¹)
  rw [inv] at h
  simpa [ha] using h.mul (Grow.refl (up a:K))
lemma hyper (a:ℝ):up a = std a:=rfl
lemma residue (g:Scale) (a:ℝ):up a = g.ofReal a:=rfl
lemma gap (a b:ℝ) :
    PE27 (2) ((up a:K)) (up b) ↔ (up a:K) = up b:=by
  refine ⟨fun h => ?_,fun h => h ▸ AlmostEq.refl _⟩
  rcases (estimates (K:=K) (a-b)).2 with e|e
  · rw [sub] at e
    exact sub_eq_zero.mp e
  · rw [sub] at e
    exact (h e).elim
end EmbedStd
namespace St
variable (g:Scale)
lemma cast_zero:g.ofReal (0) = 0 :=
  EmbedStd.zero (K:=g.R)
lemma cast_one:g.ofReal (1) = 1 :=
  EmbedStd.one (K:=g.R)
lemma cast_ofNat (n:ℕ) [n.AtLeastTwo]:g.ofReal (ofNat(n)) = ofNat(n) :=
  EmbedStd.ofNat (K:=g.R) n
lemma cast_natCast (n:ℕ):g.ofReal (↑n) = ↑n :=
  EmbedStd.natCast (K:=g.R) n
lemma cast_intCast (n:ℤ):g.ofReal (↑n) = ↑n :=
  EmbedStd.intCast (K:=g.R) n
lemma cast_ratCast (n:ℚ):g.ofReal (↑n) = ↑n :=
  EmbedStd.ratCast (K:=g.R) n
lemma cast_neg (a:ℝ):g.ofReal (-a) = -(g.ofReal a) :=
  EmbedStd.neg (K:=g.R) a
lemma cast_inv (a:ℝ):g.ofReal (a⁻¹) = (g.ofReal a)⁻¹ :=
  EmbedStd.inv (K:=g.R) a
lemma cast_abs (a:ℝ):g.ofReal (|a|) = |(g.ofReal a)| :=
  EmbedStd.abs (K:=g.R) a
lemma cast_add (a b:ℝ):g.ofReal (a+b) = (g.ofReal a)+(g.ofReal b) :=
  EmbedStd.add (K:=g.R) a b
lemma cast_mul (a b:ℝ):g.ofReal (a*b) = (g.ofReal a)*(g.ofReal b) :=
  EmbedStd.mul (K:=g.R) a b
lemma cast_sub (a b:ℝ):g.ofReal (a-b) = (g.ofReal a)-(g.ofReal b) :=
  EmbedStd.sub (K:=g.R) a b
lemma cast_div (a b:ℝ):g.ofReal (a/b) = (g.ofReal a)/(g.ofReal b) :=
  EmbedStd.div (K:=g.R) a b
lemma cast_pow (a:ℝ) (n:ℕ):g.ofReal (a^n) = (g.ofReal a)^n :=
  EmbedStd.pow (K:=g.R) a n
lemma cast_min (a b:ℝ):g.ofReal (min a b) = min (g.ofReal a) (g.ofReal b) :=
  EmbedStd.min (K:=g.R) a b
lemma cast_max (a b:ℝ):g.ofReal (max a b) = max (g.ofReal a) (g.ofReal b) :=
  EmbedStd.max (K:=g.R) a b
lemma cast_mono:StrictMono g.ofReal:=EmbedStd.mono (K:=g.R)
lemma cast_inj (a b):g.ofReal a = g.ofReal b ↔ a = b:=EmbedStd.eq (K:=g.R) ..
lemma cast_le (a b):g.ofReal a ≤ g.ofReal b ↔ a ≤ b:=EmbedStd.le (K:=g.R) ..
lemma cast_lt (a b):g.ofReal a < g.ofReal b ↔ a < b:=EmbedStd.lt (K:=g.R) ..
theorem estimates (a:ℝ) :
    (OAI.NumberTheory.RankCircuits.Growth.Grow (2) (g.ofReal a) (1)) ∧ (g.ofReal a = 0 ∨ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (g.ofReal a)) :=
  EmbedStd.estimates (K:=g.R) a
end St
open EmbedStd (up)
variable {x y:K} {a b:ℝ}
/- Finite with specified standard part. -/
def HasSt (x:K) (a:ℝ):Prop:=PE27 (2) (x) (up a)
lemma HasSt.bdd (h:HasSt x a):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1):=AlmostEq.bounded h (EmbedStd.bounded a)
lemma bdd_by_real (h:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)):∃ a,|x| ≤ up a:=by
  obtain ⟨n,h⟩:=h
  exact ⟨2^n,by rw [EmbedStd.pow,EmbedStd.ofNat]; simpa using h⟩
lemma tiny_of_le_real (h:∀ a:ℝ,0 < a → |x| ≤ up a):PM27 (2) (x) (1):=by
  rintro ⟨n,hn⟩
  have t:=h (1/2 / 2^n) (by positivity)
  rw [EmbedStd.div,EmbedStd.div,EmbedStd.one,EmbedStd.pow,EmbedStd.ofNat] at t
  have z:=(le_div_iff₀' (by positivity:(0:K)<2^n)).mp t
  have r:(1:K) ≤ 2^n * |x|:=by simpa using hn
  exact (by norm_num:¬(1:K) ≤ 1/2) (r.trans z)
def sts (x:K):ℝ:=sSup {a | up a ≤ x}
lemma has_sts (h:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)):HasSt x (sts x):=by
  let S:Set ℝ:={a | up a ≤ x}
  obtain ⟨a,ha⟩:=bdd_by_real h
  have se:S.Nonempty:=by
    refine ⟨-a,?_⟩
    change up (-a) ≤ _
    rw [EmbedStd.neg]
    exact (abs_le.mp ha).1
  have sb:BddAbove S:=⟨a,fun b hb => (EmbedStd.le ..).mp
    (le_trans (by exact hb) (abs_le.mp ha).2)⟩
  apply tiny_of_le_real
  intro e he
  have bot:up (sts x - e) ≤ x:=by
    obtain ⟨b,bm,bw⟩:=exists_lt_of_lt_csSup se (sub_lt_self (sts x) he)
    exact ((EmbedStd.le ..).mpr bw.le).trans bm
  have top:x ≤ up (sts x + e):=by
    by_contra! q
    exact (lt_add_of_pos_right (sts x) he).not_ge (le_csSup sb q.le)
  rw [EmbedStd.add] at top
  rw [EmbedStd.sub] at bot
  exact abs_le.mpr ⟨by linarith only [bot],by linarith only [top]⟩
namespace HasSt
lemma eq (h:HasSt x a) (k:HasSt y b):a = b ↔ PE27 (2) (x) (y):=by
  rw [← EmbedStd.eq (K:=K),← EmbedStd.gap]
  exact (AlmostEq.congr h k).symm
lemma le (h:HasSt x a) (k:HasSt y b):a ≤ b ↔ PL27 (2) (x) (y):=by
  rw [← EmbedStd.le (K:=K)]
  change _ ↔ AlmostLE 2 x y
  rw [AlmostEq.congr_le h k]
  exact ⟨AlmostLE.of_le,fun e => e.le_of_gap (EmbedStd.gap a b).mp⟩
lemma lt (h:HasSt x a) (k:HasSt y b):a < b ↔ ¬ PL27 (2) (y) (x):=by
  rw [← k.le h,not_le]
lemma unique (h:HasSt x a) (k:HasSt x b):a = b:=(h.eq k).mpr (AlmostEq.refl _)
lemma sts_eq (h:HasSt x a):sts x = a:=(has_sts h.bdd).unique h
lemma of_up (a:ℝ):HasSt (up a:K) a:=AlmostEq.refl _
lemma ofReal (g:Scale) (a:ℝ):HasSt (g.ofReal a) a:=of_up (K:=g.R) _
lemma of_std (a:ℝ):HasSt (std a) a:=of_up (K:=(NSA.fixed Real)) _
lemma of_approx (h:HasSt x a) (k:PE27 (2) (y) (x)):HasSt y a:=AlmostEq.trans k h
lemma zero:HasSt (0:K) (0):=by
  rw [HasSt,EmbedStd.zero]
  exact AlmostEq.refl _
lemma one:HasSt (1:K) (1):=by
  rw [HasSt,EmbedStd.one]
  exact AlmostEq.refl _
lemma ofNat (n:ℕ) [n.AtLeastTwo]:HasSt (ofNat(n):K) (ofNat(n)):=by
  rw [HasSt,EmbedStd.ofNat]
  exact AlmostEq.refl _
lemma natCast (n:ℕ):HasSt (↑n:K) (↑n):=by
  rw [HasSt,EmbedStd.natCast]
  exact AlmostEq.refl _
lemma intCast (n:ℤ):HasSt (↑n:K) (↑n):=by
  rw [HasSt,EmbedStd.intCast]
  exact AlmostEq.refl _
lemma ratCast (n:ℚ):HasSt (↑n:K) (↑n):=by
  rw [HasSt,EmbedStd.ratCast]
  exact AlmostEq.refl _
lemma neg (h:HasSt x a):HasSt (-x) (-a):=by
  rw [HasSt,EmbedStd.neg]
  exact AlmostEq.neg h
lemma abs (h:HasSt x a):HasSt (|x|) (|a|):=by
  rw [HasSt,EmbedStd.abs]
  exact AlmostEq.abs h
lemma add (h:HasSt x a) (k:HasSt y b):HasSt (x+y) (a+b):=by
  rw [HasSt,EmbedStd.add]
  exact AlmostEq.add h k
lemma mul (h:HasSt x a) (k:HasSt y b):HasSt (x*y) (a*b):=by
  rw [HasSt,EmbedStd.mul]
  exact AlmostEq.mul h k h.bdd k.bdd
lemma sub (h:HasSt x a) (k:HasSt y b):HasSt (x-y) (a-b):=by
  rw [HasSt,EmbedStd.sub]
  exact AlmostEq.sub h k
lemma pow (h:HasSt x a) (n:ℕ):HasSt (x^n) (a^n):=by
  rw [HasSt,EmbedStd.pow]
  exact AlmostEq.pow h h.bdd n
lemma min (h:HasSt x a) (k:HasSt y b):HasSt (min x y) (min a b):=by
  rw [HasSt,EmbedStd.min]
  exact AlmostEq.min h k
lemma max (h:HasSt x a) (k:HasSt y b):HasSt (max x y) (max a b):=by
  rw [HasSt,EmbedStd.max]
  exact AlmostEq.max h k
lemma inv (h:HasSt x a) (ha:a ≠ 0):HasSt x⁻¹ a⁻¹:=by
  have h1:Grow 2 1 x:=by
    by_contra e
    apply ha
    apply (h.eq (zero (K:=K))).mpr
    simpa only [PE27,PM27,sub_zero] using e
  have h2:=(EmbedStd.estimates (K:=K) a).2.resolve_left fun e =>
    ha ((EmbedStd.eq (K:=K) a 0).mp (e.trans EmbedStd.zero.symm))
  rw [HasSt,EmbedStd.inv]
  exact AlmostEq.inv h h1 h2
lemma div (h:HasSt x a) (k:HasSt y b) (hb:b ≠ 0):HasSt (x/y) (a/b):=by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv hb)
lemma val {g:Scale} {z:g.R}:HasSt z.val a ↔ HasSt z a:=Iff.rfl
end HasSt
theorem sts_val {g:Scale} (z:g.R):sts z.val = sts z:=rfl
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- Unit OAI.NumberTheory.RankCircuits.NSA.ShadowPart
section
namespace OAI.NumberTheory.RankCircuits.NSA
namespace ShadowPart
open EmbedStd (up)
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
variable {x y:K} {a b:ℝ}
/- Relation using an exact representative. -/
def Sharp (x:K) (a:ℝ):Prop:=x = up a
namespace Sharp
lemma weaken (h:Sharp x a):HasSt x a:=by
  rw [h]
  exact HasSt.of_up a
lemma std_atom (a:ℝ):Sharp (std a) a:=rfl
lemma residue_atom (g:Scale) (a:ℝ):Sharp (g.ofReal a) a:=rfl
variable (K) in
lemma atom (a:ℝ):Sharp (up a:K) a:=rfl
variable (K) in
lemma zero (_:True):Sharp (0:K) (0):=by
  rw [Sharp,EmbedStd.zero]
variable (K) in
lemma one (_:True):Sharp (1:K) (1):=by
  rw [Sharp,EmbedStd.one]
variable (K) in
lemma ofNat (n:ℕ) [n.AtLeastTwo] (_:True):Sharp (ofNat(n):K) (ofNat(n)):=by
  rw [Sharp,EmbedStd.ofNat]
variable (K) in
lemma natCast (n:ℕ):Sharp (↑n:K) (↑n):=by
  rw [Sharp,EmbedStd.natCast]
variable (K) in
lemma intCast (n:ℤ):Sharp (↑n:K) (↑n):=by
  rw [Sharp,EmbedStd.intCast]
variable (K) in
lemma ratCast (n:ℚ):Sharp (↑n:K) (↑n):=by
  rw [Sharp,EmbedStd.ratCast]
lemma neg (h:Sharp x a):Sharp (-x) (-a):=by
  rw [Sharp,EmbedStd.neg,h]
lemma inv (h:Sharp x a):Sharp (x⁻¹) (a⁻¹):=by
  rw [Sharp,EmbedStd.inv,h]
lemma abs (h:Sharp x a):Sharp (|x|) (|a|):=by
  rw [Sharp,EmbedStd.abs,h]
lemma add (h:Sharp x a) (k:Sharp y b):Sharp (x+y) (a+b):=by
  rw [Sharp,EmbedStd.add,h,k]
lemma mul (h:Sharp x a) (k:Sharp y b):Sharp (x*y) (a*b):=by
  rw [Sharp,EmbedStd.mul,h,k]
lemma sub (h:Sharp x a) (k:Sharp y b):Sharp (x-y) (a-b):=by
  rw [Sharp,EmbedStd.sub,h,k]
lemma div (h:Sharp x a) (k:Sharp y b):Sharp (x/y) (a/b):=by
  rw [Sharp,EmbedStd.div,h,k]
lemma pow (h:Sharp x a) (n:ℕ):Sharp (x^n) (a^n):=by
  rw [Sharp,EmbedStd.pow,h]
lemma min (h:Sharp x a) (k:Sharp y b):Sharp (min x y) (min a b):=by
  rw [Sharp,EmbedStd.min,h,k]
lemma max (h:Sharp x a) (k:Sharp y b):Sharp (max x y) (max a b):=by
  rw [Sharp,EmbedStd.max,h,k]
lemma eq (h:Sharp x a) (k:Sharp y b):a = b ↔ x = y:=by rw [h,k,EmbedStd.eq]
lemma le (h:Sharp x a) (k:Sharp y b):a ≤ b ↔ x ≤ y:=by rw [h,k,EmbedStd.le]
lemma lt (h:Sharp x a) (k:Sharp y b):a < b ↔ x < y:=by rw [h,k,EmbedStd.lt]
end Sharp
lemma div (h:HasSt x a) (k:Sharp y b):HasSt (x/y) (a/b):=by
  simp_rw [div_eq_mul_inv]
  exact h.mul k.inv.weaken
lemma imp {p p' q q':Prop} (h:p ↔ p') (k:q ↔ q'):(p → q) ↔ (p' → q') :=
  imp_congr h k
end ShadowPart
end OAI.NumberTheory.RankCircuits.NSA
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Mine
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Mine
open Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z:K}
private theorem below (hx:0 ≤ x) (e:x ≤ y) (hy:Grow 2 y 1):Grow 2 x 1 :=
  (Grow.of_abs_le (by rw [abs_of_nonneg hx]; exact e.trans (le_abs_self _))).trans hy
private theorem budget (h:AlmostLE 2 x y) :
    ∃ u,Much 2 u 1 ∧ x ≤ y+u :=
  ⟨max (x-y) 0,h,by linarith only [le_max_left (x-y) 0]⟩
private theorem approx (h:Much 2 z 1) (e:x ≤ y+z):AlmostLE 2 x y:=by
  refine (Grow.of_abs_le ?_).trans_much h
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_iff_le_add'.mpr e).trans (le_abs_self _)) (abs_nonneg _)
private theorem nearbyBound (hx:0 ≤ x) (h:AlmostLE 2 x y) (m:Grow 2 y 1):Grow 2 x 1:=by
  obtain ⟨u,k,q⟩:=budget h
  exact below hx q (m.add k.grow)
private theorem rootBound (p:0 ≤ x) (m:Grow 2 (x^2) 1):Grow 2 x 1 :=
  below p (by linarith only [sq_nonneg (x-1),p]) (m.add (Grow.refl 1))
private theorem rootSmall (m:Much 2 y 1) (h:x^2 ≤ y):Much 2 x 1:=by
  intro b
  have e:Grow 2 1 (x^2):=by simpa only [one_pow] using b.pow 2
  exact m (e.trans (Grow.of_abs_le (by rw [abs_of_nonneg (sq_nonneg x)]; exact h.trans (le_abs_self _))))
private theorem radiusBound {a b d r s:K}
    (hd:Much 2 d 1) (ha:Grow 2 a 1) (hr:0 ≤ r) (hs:0 ≤ s)
    (e:r^2 = 2*a) (u:s ≤ r+d) (v:|a-b| ≤ (r+s)/2*d):AlmostEq 2 a b:=by
  have mr:=rootBound hr (by rw [e,two_mul]; exact ha.add ha)
  have ms:=below hs u (mr.add hd.grow)
  have m:=below (div_nonneg (add_nonneg hr hs) (by norm_num:(0:K) ≤ 2))
    (by linarith only [hr,hs]) (mr.add ms)
  refine (Grow.of_abs_le ?_).trans_much (hd.mul_bounded m)
  rw [mul_comm d]
  exact v.trans (le_abs_self _)
private theorem squeeze {a b c t u:K}
    (p:0 < t) (q:t < 1) (n:0 ≤ c) (e:c ≤ a+b) :
    t*((u+c^2/2)-b^2/(1-t)/2) ≤ t*u+a^2/2:=by
  have h:=sub_pos.mpr q
  have r:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n e 2) (mul_pos p h).le
  field_simp
  linarith only [r,sq_nonneg ((1-t)*a-t*b)]
private theorem fitLoss {a b c u s:K}
    (e:AlmostLE 2 a b) (k:AlmostEq 2 c u) (r:AlmostLE 2 (b+u/2) s) :
    AlmostLE 2 (a+c/2) s:=by
  obtain ⟨v,p,h⟩:=budget e
  obtain ⟨w,q,l⟩:=budget k.le
  apply AlmostLE.trans _ r
  exact approx (p.add (q.mul_bounded (Grow.of_abs_le
    (show |(1/2:K)| ≤ |1| by norm_num)))) (by linarith only [h,l])
private theorem slope {a b c f t:K}
    (h:AlmostLE 2 (t+t^2*(3/2)) a)
    (k:AlmostLE 2 (a+b/2) (t*f+c/2)) :
    AlmostLE 2 (t^2*3+b-c) (t*(2*(f-1))):=by
  obtain ⟨u,p,r⟩:=budget h
  obtain ⟨v,q,s⟩:=budget k
  exact approx ((p.add q).add (p.add q)) (by linarith only [r,s])
end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Mine
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Mine
theorem d_sq_close {X X':V.Pt} (h:PM27 (2) (X.d X') (1)) (Y:V.Pt) (k:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.d Y) (1)) :
    PE27 (2) (X.d Y ^ 2) (X'.d Y ^ 2):=by
  refine AlmostEq.pow ?_ k _
  refine Grow.trans_much (Grow.of_abs_le ?_) h
  rw [abs_of_nonneg (X.d_nonneg X'),abs_sub_le_iff]
  constructor <;> linarith only [X.d_triangle X' Y,X'.d_triangle X Y,X.d_comm X']
theorem d_sq_close' {X X':V.Pt} (h:PM27 (2) (X.d X') (1)) (Y:V.Pt) (k:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (Y.d X) (1)) :
    PE27 (2) (Y.d X ^ 2) (Y.d X' ^ 2):=by
  rw [Y.d_comm X] at *
  rw [Y.d_comm X']
  exact d_sq_close h Y k
theorem D_close (L:Envelope V) {X X':V.Pt} (h:PM27 (2) (X.d X') (1)) (k:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (L.D X) (1)) :
    PE27 (2) (L.D X) (L.D X'):=by
  exact radiusBound h k (L.radius_props X).1 (L.radius_props X').1 (L.radius_props X).2
    (L.radius_triangle X X') (L.abs_D_sub X X')
/- Rigidity on a segment. -/
theorem near_seg {X Y Z:V.Pt} {t w:ℝ}
    (p:0 ≤ t) (q:t ≤ 1) (h:HasSt (X.d Y ^ 2) w)
    (i:HasSt (X.d Z ^ 2) (t^2*w)) (j:HasSt (Y.d Z ^ 2) ((1-t)^2*w)) :
    PM27 (2) (Z.d (X.seg Y (g.ofReal t))) (1):=by
  have s:(1-t)*(t^2*w) + t*((1-t)^2*w) - t*(1-t)*w = 0:=by ring
  have ts:=HasSt.ofReal g t
  have s:=((((HasSt.one.sub ts).mul i).add (ts.mul j)).sub
    ((ts.mul (HasSt.one.sub ts)).mul h)).eq HasSt.zero |>.mp s
  have p:=(cast_le g 0 t).mpr p
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at p
  have q:=(cast_le g t 1).mpr q
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at q
  rw [Z.d_comm]
  unfold PE27 at s
  rw [sub_zero] at s
  exact rootSmall s (X.d_seg_sq Y Z p q)
variable [A.BoxCompact]
theorem evi_of_equal (L:Loss V) {X Z:V.Pt}
    (h:PL27 (2) (L X + X.d Z ^ 2/2) (L.envelope.D Z))
    (F:V.Pt) (k:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.d F) (1)) :
    PL27 (2) (L.envelope.D Z + X.d F ^ 2/2) (L F + F.d Z ^ 2/2):=by
  have e:PM27 (2) (X.d (L.envelope.P Z)) (1):=by
    rw [X.d_comm]
    obtain ⟨u,m,j⟩:=budget h
    exact rootSmall (m.add m) (by linarith only [j,L.envelope_gap Z X])
  exact fitLoss (AlmostLE.refl _) (d_sq_close e F k) (AlmostLE.of_le (L.envelope_gap Z F))
variable {t:ℝ} {X Y Z:V.Pt} {L:Loss V}
theorem retract (p:0 < t) (q:t < 1)
    (k:HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (h:PL27 (2) (5/2) (L.envelope.D Y)) :
    PL27 (2) (g.ofReal t + g.ofReal t ^ 2 * (3/2)) ((g.ofReal t • L).envelope.D Z):=by
  have e:t + t^2*(3/2) = t*(5/2 - ((1-t)^2*3)/(1-t)/2):=by
    field_simp [sub_ne_zero.mpr q.ne.symm]; ring
  have ts:=HasSt.ofReal g t
  have tw:=HasSt.ofNat (K:=g.R) 2
  have nt:(2:ℝ) ≠ 0:=by norm_num
  have e:=((ts.add ((ts.pow 2).mul ((HasSt.ofNat 3).div tw nt))).eq
    (ts.mul (((HasSt.ofNat 5).div tw nt).sub
      ((k.div (HasSt.one.sub ts) (sub_ne_zero.mpr q.ne.symm)).div tw nt)))).mp e
  have p:=(cast_lt g 0 t).mpr p
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at p
  have q:=(cast_lt g t 1).mpr q
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at q
  rw [Loss.envelope_eq,Loss.smul_apply,max_eq_left p.le]
  generalize (g.ofReal t • L).envelope.P Z = F
  refine AlmostLE.trans (AlmostEq.le e) (AlmostLE.trans ?_
    (AlmostLE.of_le (squeeze (u:=L F) p q (F.d_nonneg Y) (F.d_triangle Z Y))))
  apply AlmostLE.mul_left_nonneg _ p.le ts.bdd
  obtain ⟨u,m,j⟩:=budget h
  exact approx m (by linarith only [j,L.envelope_le Y F])
omit [A.BoxCompact] in
private theorem longer (p:1 ≤ t)
    (i:HasSt (X.d Y ^ 2) 3)
    (j:HasSt (X.d Z ^ 2) (t^2*3))
    (k:HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (F:V.Pt) (f:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.d F) (1)) :
    PL27 (2) (g.ofReal t ^ 2 * 3 + X.d F ^ 2 - Z.d F ^ 2) (g.ofReal t * (3 + X.d F ^ 2 - Y.d F ^ 2)):=by
  let s:=t⁻¹
  have st:s*t = 1:=inv_mul_cancel₀ (by linarith only [p])
  have u:0 ≤ s:=inv_nonneg.mpr (zero_le_one.trans p)
  have v:s ≤ 1:=inv_le_one_of_one_le₀ p
  have n:=near_seg u v j (Z:=Y)
    (by rw [show s^2*(t^2*3) = 3 by rw [←mul_assoc,←mul_pow,st];norm_num]; exact i)
    (by rw [show (1-s)^2*(t^2*3) = (1-t)^2*3 by
         rw [←mul_assoc,←mul_pow,sub_mul,one_mul,st]; ring]; exact k)
  have st:g.ofReal s * g.ofReal t = 1:=by rw [← cast_mul,st,cast_one]
  have p:=(cast_le g 1 t).mpr p
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at p
  have u:=(cast_le g 0 s).mpr u
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at u
  have v:=(cast_le g s 1).mpr v
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at v
  have d:PL27 (2) (Y.d F ^ 2) ((1-g.ofReal s)*X.d F ^ 2 + g.ofReal s*Z.d F ^ 2 -
      g.ofReal s*(1-g.ofReal s)*(g.ofReal t ^ 2 * 3)):=by
    have mb:=rootBound (X.d_nonneg Y) i.bdd
    rw [X.d_comm Y] at mb
    have my:=below (Y.d_nonneg F) (Y.d_triangle X F) (mb.add f)
    refine AlmostLE.trans (AlmostEq.le (d_sq_close n F my)) ?_
    have b:PE27 (2) (X.d Z ^ 2) (g.ofReal t ^ 2 * 3) :=
      (j.eq (((HasSt.ofReal g t).pow 2).mul (.ofNat _))).mp rfl
    refine AlmostLE.trans (AlmostLE.of_le (X.d_seg_sq Z F u v)) ?_
    have st':=HasSt.ofReal g s
    have l:=AlmostEq.mul_left b (st'.mul (HasSt.one.sub st')).bdd
    exact AlmostEq.le (AlmostEq.sub (AlmostEq.refl _) l)
  have neg {a b c:g.R} (h:PL27 (2) (a) (b)):PL27 (2) (c-b) (c-a):=by
    obtain ⟨u,m,j⟩:=budget h
    exact approx m (by linarith only [j])
  apply AlmostLE.trans (AlmostLE.of_le _) (AlmostLE.mul_left_nonneg (neg d) (zero_le_one.trans p) (HasSt.ofReal g t).bdd)
  apply le_of_eq
  linear_combination
    (Z.d F ^ 2 - X.d F ^ 2 - (g.ofReal t ^ 2 - g.ofReal t*(1+g.ofReal s*g.ofReal t))*3)*st
theorem gradient (p:0 < t)
    (i:HasSt (X.d Y ^ 2) 3)
    (j:HasSt (X.d Z ^ 2) (t^2*3))
    (k:HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (h:PL27 (2) (5/2) (L.envelope.D Y))
    (u:PL27 (2) (L X) (1))
    (F:V.Pt) (f:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.d F) (1)) :
    PL27 (2) (g.ofReal t ^ 2 * 3 + X.d F ^ 2 - Z.d F ^ 2) (g.ofReal t * (2*(L F - 1))):=by
  rcases lt_or_ge t 1 with q|q
  · have e:=retract p q k h
    have p:=(cast_lt g 0 t).mpr p
    simp only [cast_zero,cast_one,cast_mul,cast_natCast] at p
    have b:PE27 (2) (X.d Z ^ 2) (g.ofReal t ^ 2 * 3) :=
      (j.eq (((HasSt.ofReal g t).pow 2).mul (.ofNat _))).mp rfl
    have w:=evi_of_equal (X:=X) (Z:=Z) (g.ofReal t • L) (by
      rw [Loss.smul_apply,max_eq_left p.le]
      have l:=AlmostLE.mul_left_nonneg u p.le (HasSt.ofReal g t).bdd
      rw [mul_one] at l
      refine fitLoss l b ?_
      rw [show g.ofReal t ^ 2 * 3 / 2 = g.ofReal t ^ 2 * (3/2) by ring]
      exact e) F f
    rw [Loss.smul_apply,max_eq_left p.le,F.d_comm Z] at w
    exact slope e w
  · refine AlmostLE.trans (longer q i j k F f) ?_
    have p:=(cast_lt g 0 t).mpr p
    simp only [cast_zero,cast_one,cast_mul,cast_natCast] at p
    apply AlmostLE.mul_left_nonneg _ p.le (HasSt.ofReal g t).bdd
    have b:PE27 (2) (X.d Y ^ 2) (3):=(i.eq (.ofNat _)).mp rfl
    have w:=evi_of_equal (X:=X) (Z:=Y) L
      (fitLoss u b (by rw [show (1:g.R)+3/2 = 5/2 by norm_num]; exact h)) F f
    rw [F.d_comm Y] at w
    obtain ⟨c,mc,hc⟩:=budget w
    obtain ⟨d,md,hd⟩:=budget h
    exact approx ((mc.add md).add (mc.add md)) (by linarith only [hc,hd])
end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Binary
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix
open Real (exp)
theorem continuous_shear:Continuous shear:=by
  rw [Units.continuous_iff]
  simp only [Function.comp_def,← shear_neg,val_shear]
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp <;>
    fun_prop
variable (a b c d θ φ:ℝ)
theorem continuous_hv {α:Type*} [TopologicalSpace α] {a b θ:α → ℝ}
    (ha:Continuous a) (hb:Continuous b) (ht:Continuous θ) :
    Continuous fun i => hv (a i) (b i) (θ i) :=
  continuous_flat (continuous_shear.comp ht) (continuous_pi fun j => by
    fin_cases j; exact ha; exact hb)
section
variable (p:SPD (Fin 2))
theorem continuous_logV:Continuous logV :=
  Continuous.log (continuous_mat.matrix_elem 1 1) (fun p => p.posDef.diag_pos.ne')
theorem continuous_logH:Continuous logH :=
  continuous_logdet.sub continuous_logV
theorem continuous_theta:Continuous theta :=
  Continuous.div (continuous_mat.matrix_elem 0 1) (continuous_mat.matrix_elem 1 1) (fun p => p.posDef.diag_pos.ne')
end
open Real (cosh)
private theorem sq_gap {x y:ℝ} (h:cosh x ≤ cosh y) :
    0 ≤ y^2 - x^2 ∧ y^2 - x^2 ≤ 2 * (cosh y - cosh x):=by
  have xy:=Real.cosh_le_cosh.mp h
  refine ⟨sub_nonneg.mpr (sq_le_sq.mpr xy),?_⟩
  let u:=(|y| + |x|)/2
  let v:=(|y| - |x|)/2
  have hu:0 ≤ u:=by unfold u; positivity
  have hv:0 ≤ v:=div_nonneg (sub_nonneg.mpr xy) (by norm_num)
  rw [← sq_abs y,← sq_abs x,← Real.cosh_abs y,← Real.cosh_abs x,
    show |y| = u + v by unfold u v; ring,show |x| = u - v by unfold u v; ring,
    Real.cosh_add,Real.cosh_sub]
  have ht:u*v ≤ Real.sinh u * Real.sinh v :=
    mul_le_mul (Real.self_le_sinh_iff.mpr hu) (Real.self_le_sinh_iff.mpr hv) hv
      (Real.sinh_nonneg_iff.mpr hu)
  linear_combination 4*ht
theorem mat_inv_hv :
    (hv a b θ)⁻¹.mat = !![exp (-a),-exp (-a)*θ;
      -exp (-a)*θ,exp (-b) + exp (-a)*θ^2]:=by
  rw [hv,inv_flat,flat,mat_pull,← shear_neg,val_star,transpose_transpose,mat_diagE]
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply,Fin.sum_univ_two,val_shear]
  fin_cases i <;> fin_cases j <;> simp <;> ring
/- Move horizontal log down by `u` and vertical up by `u` at both endpoints. -/
theorem exists_mid_hv (u:ℝ) (hu:0 ≤ u) :
    ∃ z w,(hv (a-u) (b+u) z).chord (hv (a-u) (b+u) w) (1/2) = hv a b θ:=by
  suffices h:∃ z w,(hv (a-u) (b+u) z).chord (hv (a-u) (b+u) w) (1/2) = hv a b 0 by
    obtain ⟨z,w,e⟩:=h
    exact ⟨z+θ,w+θ,by rw [← pull_shear_hv,← pull_shear_hv,← pull_chord,e,
      pull_shear_hv,zero_add]⟩
  let z:=√((exp (u-b)-exp (-(b+u))) / exp (-(a-u)))
  let p:=hv (a-u) (b+u) z
  have e:p⁻¹.mat 1 1 = exp (u-b):=by
    unfold p; rw [mat_inv_hv]
    change exp (-(b+u)) + exp (-(a-u))*z^2 = _
    have hn:0 ≤ exp (u-b)-exp (-(b+u)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [Real.sq_sqrt (div_nonneg hn (Real.exp_pos _).le),mul_div_cancel₀ _ (Real.exp_pos _).ne']
    ring
  let q:=p.chord (hv a b 0) 2
  have v:q.logV = b+u:=by
    apply Real.exp_injective
    rw [exp_logV]
    unfold q
    rw [chord_two,mat_pull,val_gl,transpose,hv_zero,mat_diagE,
      mul_diagonal,diagonal_mul,e]
    simp only [← Real.exp_add]; congr 1
    change b + (u-b) + b = b+u
    ring
  have h:q.logH = a-u:=by
    rw [logH,v]
    unfold q p
    rw [logdet_chord,logdet_hv,logdet_hv]
    ring
  refine ⟨z,q.theta,?_⟩
  change p.chord _ _ = _
  have r:=q.hv_coords
  rw [h,v] at r
  rw [r]
  simpa [q] using SPD.chord_chord p (hv a b 0) 0 2 (1/2)
end OAI.NumberTheory.RankCircuits.SPD
end
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Arrow
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix
variable {n:Type*} [Fintype n] [DecidableEq n]
open Real (exp)
omit [DecidableEq n] in
theorem vecMulVec_mulVec_real (x y z:n → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x:=by
  ext
  simp [vecMulVec_mulVec,mul_comm]
theorem rotate {x y:n → ℝ} (h:x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ g:GL n ℝ,g.val *ᵥ x = y ∧ (1:SPD n).pull g = 1:=by
  by_cases e:x = y
  · exact ⟨1,by simpa,by simp⟩
  let v:=x - y
  have hv:v ⬝ᵥ v ≠ 0:=mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr e)
  let a:=2 / (v ⬝ᵥ v)
  let M:=1 - a • vecMulVec v v
  have haa:a * (v ⬝ᵥ v) = 2:=div_mul_cancel₀ _ hv
  have hM:M * M = 1:=by
    simp only [M,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul]
    rw [haa,two_smul]; simp
  have hvx:a * (v ⬝ᵥ x) = 1:=by
    have:v ⬝ᵥ v = 2 * (v ⬝ᵥ x):=by
      simp [v,dotProduct_sub,sub_dotProduct,h,dotProduct_comm y x]; ring
    rw [this] at haa
    linarith
  refine ⟨⟨M,M,hM,hM⟩,?_,?_⟩
  · change M *ᵥ x = y
    unfold M
    rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec_real,smul_smul,hvx,one_smul]
    simp [v]
  · have:Mᵀ = M:=by simp [M,transpose_vecMulVec]
    exact SPD.ext (by simp [mat_pull,this,hM])
/- Rotate a frame subject to one vector constraint. -/
theorem pull_of_eval {p q:SPD n} {x y:n → ℝ} (h:p.eval x = q.eval y) :
    ∃ g:GL n ℝ,q.pull g = p ∧ g.val *ᵥ x = y:=by
  obtain ⟨a,rfl⟩:=p.exists_pull_one
  obtain ⟨b,rfl⟩:=q.exists_pull_one
  simp only [eval_pull,eval_one] at h
  obtain ⟨k,d,e⟩:=rotate h
  refine ⟨b⁻¹ * (k * a),?_,?_⟩
  · rw [pull_pull,mul_inv_cancel_left,← pull_pull,e]
  · rw [Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec,d,mulVec_mulVec,
      Units.inv_mul,one_mulVec]
variable (p:SPD n)
theorem exists_frame_axis {x:n → ℝ} (hx:x ≠ 0) :
    ∃ (g:GL n ℝ) (i:n) (a:ℝ),p = flat g 0 ∧ a ≠ 0 ∧
      g.val *ᵥ x = Pi.single i a:=by
  obtain ⟨i,_⟩:=Function.ne_iff.mp hx
  have hp:=p.eval_pos hx
  obtain ⟨g,e,d⟩:=pull_of_eval (show p.eval x =
      (1:SPD n).eval (Pi.single i √(p.eval x)) by simp [← sq,hp.le])
  exact ⟨g,i,_,by simp [flat_zero,e],by positivity,d⟩
omit [DecidableEq n] in
def arrowMat (x:n → ℝ) (t:ℝ):Matrix n n ℝ :=
  p.mat + ((exp t - 1) / p.eval x) • vecMulVec (p.mat *ᵥ x) (p.mat *ᵥ x)
theorem arrowMat_pull (g:GL n ℝ) (x:n → ℝ) (t:ℝ) :
    (p.pull g).arrowMat x t = g.valᵀ * p.arrowMat (g.val *ᵥ x) t * g.val:=by
  simp only [arrowMat,mat_pull,eval_pull,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_vecMulVec,vecMulVec_mul,← mulVec_mulVec,← mulVec_transpose]
theorem arrowMat_diagE (u:n → ℝ) (i:n) {a:ℝ} (ha:a ≠ 0) (t:ℝ) :
    (diagE u).arrowMat (Pi.single i a) t = (diagE (u + Pi.single i t)).mat:=by
  have hv:(diagE u).mat *ᵥ Pi.single i a = Pi.single i (exp (u i) * a):=by
    ext j
    simp only [mat_diagE,mulVec_diagonal]
    by_cases e:j = i <;> simp [e]
  rw [arrowMat,eval,hv]
  ext j k
  by_cases ej:j = i <;> by_cases ek:k = i <;>
    simp [vecMulVec,ej,ek,mat_diagE,diagonal_apply]
  · rw [Real.exp_add]; field_simp; ring
  · simp [Ne.symm ek]
theorem arrowMat_flat (g:GL n ℝ) (u:n → ℝ) {x:n → ℝ} {i:n} {a:ℝ} (ha:a ≠ 0)
    (e:g.val *ᵥ x = Pi.single i a) (t:ℝ) :
    (flat g u).arrowMat x t = (flat g (u + Pi.single i t)).mat:=by
  rw [flat,arrowMat_pull,e,arrowMat_diagE _ _ ha]
  rfl
omit [DecidableEq n] in
theorem posDef_arrowMat (x:n → ℝ) (t:ℝ):(p.arrowMat x t).PosDef:=by
    classical
    by_cases z:x = 0
    · simpa [z,arrowMat] using p.posDef
    obtain ⟨g,i,a,h,ha,e⟩:=p.exists_frame_axis z
    rw [h,arrowMat_flat g _ ha e]
    exact posDef _
section
omit [DecidableEq n]
/- Flow increasing log-size along `x` by `t`,holding fixed its orthogonal complement. -/
def arrow (x:n → ℝ) (t:ℝ):SPD n :=
  ⟨p.arrowMat x t,p.posDef_arrowMat x t⟩
theorem mat_arrow (x:n → ℝ) (t:ℝ) :
    (p.arrow x t).mat =
      p.mat + ((exp t - 1) / p.eval x) • vecMulVec (p.mat *ᵥ x) (p.mat *ᵥ x):=rfl
@[simp] theorem arrow_zero (x:n → ℝ):p.arrow x 0 = p :=
  SPD.ext (by simp [mat_arrow])
@[simp] theorem arrow_zero_left (t:ℝ):p.arrow 0 t = p :=
  SPD.ext (by simp [mat_arrow])
theorem eval_arrow (x y:n → ℝ) (t:ℝ) :
    (p.arrow x t).eval y =
      p.eval y + (exp t - 1) / p.eval x * (y ⬝ᵥ p.mat *ᵥ x)^2:=by
  rw [eval,mat_arrow,add_mulVec,dotProduct_add,smul_mulVec,vecMulVec_mulVec_real,
    dotProduct_smul,dotProduct_smul,dotProduct_comm _ y]
  simp [eval,sq]
theorem mulVec_arrow_self (x:n → ℝ) (t:ℝ) :
    (p.arrow x t).mat *ᵥ x = exp t • p.mat *ᵥ x:=by
  by_cases z:x = 0
  · simp [z]
  rw [mat_arrow,add_mulVec,smul_mulVec,vecMulVec_mulVec_real,smul_smul,
    dotProduct_comm,← eval,div_mul_cancel₀ _ (p.eval_pos z).ne']
  rw [sub_smul,one_smul]; abel
theorem eval_arrow_self (x:n → ℝ) (t:ℝ) :
    (p.arrow x t).eval x = exp t * p.eval x:=by
  rw [eval,mulVec_arrow_self,dotProduct_smul]; rfl
theorem arrow_smul {c:ℝ} (hc:c ≠ 0) (x:n → ℝ) (t:ℝ) :
    p.arrow (c • x) t = p.arrow x t:=by
  apply SPD.ext_eval
  intro y
  rw [eval_arrow,eval_arrow,eval_smul,mulVec_smul,dotProduct_smul,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
theorem arrow_scale (x:n → ℝ) (s t:ℝ) :
    (p.scale s).arrow x t = (p.arrow x t).scale s:=by
  apply SPD.ext_eval
  intro y
  rw [eval_arrow,eval_scale,eval_scale,eval_scale,eval_arrow,mat_scale,smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
end
theorem arrow_pull (g:GL n ℝ) (x:n → ℝ) (t:ℝ) :
    (p.pull g).arrow x t = (p.arrow (g.val *ᵥ x) t).pull g :=
  SPD.ext (arrowMat_pull ..)
theorem arrow_diagE (u:n → ℝ) (i:n) (t:ℝ) :
    (diagE u).arrow (Pi.single i 1) t = diagE (u + Pi.single i t) :=
  SPD.ext (arrowMat_diagE _ _ one_ne_zero _)
theorem arrow_flat (g:GL n ℝ) (u:n → ℝ) {x:n → ℝ} {i:n} {a:ℝ} (ha:a ≠ 0)
    (e:g.val *ᵥ x = Pi.single i a) (t:ℝ) :
    (flat g u).arrow x t = flat g (u + Pi.single i t) :=
  SPD.ext (arrowMat_flat _ _ ha e _)
omit [DecidableEq n] in
theorem arrow_add (x:n → ℝ) (s t:ℝ) :
    p.arrow x (s+t) = (p.arrow x s).arrow x t:=by
  classical
  by_cases z:x = 0
  · simp [z]
  obtain ⟨g,i,a,rfl,ha,e⟩:=p.exists_frame_axis z
  simp [arrow_flat g _ ha e,Pi.single_add]
theorem chord_arrow (x:n → ℝ) (s t u:ℝ) :
    (p.arrow x s).chord (p.arrow x t) u = p.arrow x ((1-u)*s+u*t):=by
  by_cases z:x = 0
  · simp [z]
  obtain ⟨g,i,a,rfl,ha,e⟩:=p.exists_frame_axis z
  simp only [arrow_flat g _ ha e,chord_flat,zero_add]
  congr 1
  ext; simp [Pi.single_apply]; split <;> simp
theorem chord_arrow_right (x:n → ℝ) (s t:ℝ) :
    p.chord (p.arrow x s) t = p.arrow x (t*s):=by
  simpa using p.chord_arrow x 0 s t
variable {x:n → ℝ}
theorem logdet_arrow (hx:x ≠ 0) (t:ℝ) :
    (SPD.logdet (p.arrow x t)) = (SPD.logdet p) + t:=by
  obtain ⟨g,i,a,rfl,ha,e⟩:=p.exists_frame_axis hx
  simp [arrow_flat _ _ ha e,logdet_flat]
theorem dsq_arrow (hx:x ≠ 0) (s t:ℝ) :
    (p.arrow x s).dsq (p.arrow x t) = (t-s)^2:=by
  obtain ⟨g,i,a,rfl,ha,e⟩:=p.exists_frame_axis hx
  rw [arrow_flat _ _ ha e,arrow_flat _ _ ha e,dsq_flat,Finset.sum_eq_single i] <;> simp
  intro j hj; simp [hj]
theorem dsq_arrow_right (hx:x ≠ 0) (t:ℝ) :
    p.dsq (p.arrow x t) = t^2:=by simpa using p.dsq_arrow hx 0 t
theorem dist_arrow (hx:x ≠ 0) (s t:ℝ) :
    dist (p.arrow x s) (p.arrow x t) = |t-s|:=by
  rw [dist_eq,dsq_arrow p hx,Real.sqrt_sq_eq_abs]
theorem dist_arrow_right (hx:x ≠ 0) (t:ℝ) :
    dist p (p.arrow x t) = |t|:=by simpa using p.dist_arrow hx 0 t
open Filter Topology
private theorem joint27 {A B C I:Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (F:A→B→C) (h:Continuous fun z:A×B=>F z.1 z.2) {l:Filter I}
    {u:I→A} {v:I→B} {a:A} {b:B} (p:Tendsto u l (𝓝 a)) (q:Tendsto v l (𝓝 b)):
    Tendsto (fun i=>F (u i) (v i)) l (𝓝 (F a b)):=
  (h.tendsto (a,b)).comp (p.prodMk_nhds q)
theorem tendsto_arrow {α:Type*} {l:Filter α} {f:α → SPD n} {p:SPD n} {v:α → n → ℝ}
    {t:α → ℝ} {s:ℝ} (hx:x ≠ 0) (hf:Tendsto f l (𝓝 p)) (hv:Tendsto v l (𝓝 x))
    (ht:Tendsto t l (𝓝 s)) :
    Tendsto (fun a => (f a).arrow (v a) (t a)) l (𝓝 (p.arrow x s)):=by
  rw [← tendsto_mat_iff]
  simp only [mat_arrow]
  have he:=joint27 (fun (r:SPD n) y=>r.eval y)
    (continuous_eval continuous_fst continuous_snd) hf hv
  have hm:=tendsto_mat_iff.mpr hf
  have hw:=joint27 (fun (M:Matrix n n ℝ) y=>M *ᵥ y)
    (continuous_fst.matrix_mulVec continuous_snd) hm hv
  have hc:=joint27 (fun y z:n→ℝ=>vecMulVec y z)
    (continuous_fst.matrix_vecMulVec continuous_snd) hw hw
  have ht':Tendsto (fun i=>exp (t i)) l (𝓝 (exp s)):=ht.rexp
  exact hm.add (((ht'.sub_const 1).div he (p.eval_pos hx).ne').smul hc)
theorem continuous_arrow_const {α:Type*} [TopologicalSpace α]
    {f:α → SPD n} {t:α → ℝ} (x:n → ℝ)
    (hf:Continuous f) (ht:Continuous t) :
    Continuous fun i => (f i).arrow x (t i):=by
  by_cases z:x = 0
  · simp [z,hf]
  exact continuous_iff_continuousAt.mpr fun i =>
    tendsto_arrow z (hf.tendsto i) tendsto_const_nhds (ht.tendsto i)
end OAI.NumberTheory.RankCircuits.SPD
end
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Order
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix
variable {n:Type*} [Fintype n] [DecidableEq n]
open Real (exp)
variable (p q:SPD n)
section
omit [DecidableEq n]
instance:PartialOrder (SPD n) where
  le p q:=∀ x,p.eval x ≤ q.eval x
  le_refl _ _:=le_rfl
  le_trans _ _ _ h k x:=le_trans (h x) (k x)
  le_antisymm _ _ h k:=SPD.ext_eval fun x => le_antisymm (h x) (k x)
theorem le_iff_eval:p ≤ q ↔ ∀ x,p.eval x ≤ q.eval x:=Iff.rfl
theorem le_iff_posSemidef:p ≤ q ↔ (q.mat - p.mat).PosSemidef:=by
  rw [le_iff_eval,posSemidef_iff_dotProduct_mulVec]
  rw [and_iff_right (q.posDef.isHermitian.sub p.posDef.isHermitian)]
  simp [sub_mulVec,dotProduct_sub,eval]
theorem scale_mono {p q:SPD n} {s t:ℝ} (h:p ≤ q) (le:s ≤ t) :
    p.scale s ≤ q.scale t:=by
  intro x
  simpa only [eval_scale] using
    mul_le_mul (Real.exp_le_exp.mpr le) (h x) (p.eval_nonneg _) (Real.exp_pos _).le
end
theorem pull_mono (g:GL n ℝ) {p q:SPD n} (h:p ≤ q):p.pull g ≤ q.pull g:=by
  intro x
  rw [eval_pull,eval_pull]; exact h _
theorem pull_le_pull_iff (g:GL n ℝ):p.pull g ≤ q.pull g ↔ p ≤ q :=
  ⟨fun h => by simpa using pull_mono g⁻¹ h,pull_mono g⟩
theorem diagE_le_diagE_iff (u v:n → ℝ):diagE u ≤ diagE v ↔ u ≤ v:=by
  constructor
  · intro h i
    simpa [mat_diagE] using h (Pi.single i 1)
  · intro h x
    rw [eval_diagE,eval_diagE]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h i)) (sq_nonneg _)
theorem flat_le_flat_iff (g:GL n ℝ) (u v:n → ℝ) :
    flat g u ≤ flat g v ↔ u ≤ v:=by
  rw [flat,flat,pull_le_pull_iff,diagE_le_diagE_iff]
theorem inv_le_inv_iff:p⁻¹ ≤ q⁻¹ ↔ q ≤ p:=by
  obtain ⟨g,a,b,rfl,rfl⟩:=exists_flat p q
  rw [inv_flat,inv_flat,flat_le_flat_iff,flat_le_flat_iff,neg_le_neg_iff]
theorem chord_mono {p q:SPD n} (h:p ≤ q):Monotone (p.chord q):=by
  obtain ⟨g,b,rfl,rfl⟩:=exists_flat_zero p q
  rw [flat_le_flat_iff] at h
  intro s t st
  simpa only [chord_flat,flat_le_flat_iff,smul_zero,zero_add] using
    (show s • b ≤ t • b from fun i => mul_le_mul_of_nonneg_right st (h i))
theorem logdet_mono {p q:SPD n} (h:p ≤ q):(SPD.logdet p) ≤ (SPD.logdet q):=by
  obtain ⟨g,a,b,rfl,rfl⟩:=exists_flat p q
  rw [flat_le_flat_iff] at h
  rw [logdet_flat,logdet_flat,add_le_add_iff_left]
  exact Finset.sum_le_sum fun i _ => h i
theorem le_scale_dist:p ≤ q.scale (dist p q):=by
  intro x
  rw [eval_scale,dist_comm]
  exact eval_le ..
theorem dsq_le_of_scale {p q:SPD n} {r:ℝ} (h:p ≤ q.scale r) (k:q ≤ p.scale r) :
    p.dsq q ≤ Fintype.card n * r^2:=by
  obtain ⟨g,b,rfl,rfl⟩:=exists_flat_zero p q
  rw [scale_flat,flat_le_flat_iff] at h k
  rw [dsq_flat,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  specialize h i
  specialize k i
  simp at *
  exact sq_le_sq' (by linarith) k
omit [DecidableEq n] in
theorem eval_add_le (x y:n → ℝ) {a:ℝ} (ha:0 < a) :
    p.eval (x+y) ≤ (1+a) * p.eval x + (1+a⁻¹) * p.eval y:=by
  have h:=p.eval_nonneg (-a • x + y)
  rw [eval_add,eval_smul,smul_dotProduct,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ha
  rw [eval_add,mul_add a ((1+a)*_),← mul_assoc a (1+a⁻¹),mul_add a 1,mul_inv_cancel₀ ha.ne']
  linear_combination h
omit [DecidableEq n] in
theorem eval_cauchy (x y:n → ℝ) :
    (x ⬝ᵥ p.mat *ᵥ y)^2 ≤ p.eval x * p.eval y:=by
  by_cases hx:x = 0
  · simp [hx]
  let z:=x ⬝ᵥ p.mat *ᵥ y
  have h:=p.eval_nonneg ((-z) • x + p.eval x • y)
  rw [eval_add,eval_smul,eval_smul,smul_dotProduct,mulVec_smul,dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  unfold z at h
  apply le_of_mul_le_mul_left _ (p.eval_pos hx)
  linear_combination h
omit [DecidableEq n] in
theorem entry_sq_le (i j:n):p.mat i j ^ 2 ≤ p.mat i i * p.mat j j:=by
  classical
  simpa using p.eval_cauchy (Pi.single i 1) (Pi.single j 1)
theorem eval_dual (x y:n → ℝ) :
    (x ⬝ᵥ y)^2 ≤ p.eval x * p⁻¹.eval y:=by
  have e:p.mat *ᵥ (p⁻¹.mat *ᵥ y) = y:=by
    rw [← val_gl,← val_gl,gl_inv,mulVec_mulVec,Units.mul_inv,one_mulVec]
  have h:=p.eval_cauchy x (p⁻¹.mat *ᵥ y)
  unfold eval at h
  rwa [e,dotProduct_comm (_ *ᵥ _) y] at h
end OAI.NumberTheory.RankCircuits.SPD
end
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Double
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix
variable {n:Type*} [Fintype n] [DecidableEq n]
open Real (exp)
/- ## Difference Gram representation -/
theorem gram_difference {p q:SPD n} (h:p ≤ q) :
    ∃ X:Matrix n n ℝ,q.mat = p.mat + Xᵀ * X:=by
  obtain ⟨g,a,b,rfl,rfl⟩:=exists_flat p q
  rw [flat_le_flat_iff] at h
  let D:=diagonal fun i => √(exp (b i) - exp (a i))
  have e:(diagE b).mat = (diagE a).mat + Dᵀ * D:=by
    rw [mat_diagE,mat_diagE,diagonal_transpose,diagonal_mul_diagonal,
      diagonal_add]
    congr 1
    ext i
    have z:0 ≤ exp (b i) - exp (a i):=sub_nonneg.mpr (Real.exp_le_exp.mpr (h i))
    simp [Real.mul_self_sqrt z]
  refine ⟨D * g.val,?_⟩
  simp [flat,mat_pull,e,mul_add,add_mul,mul_assoc]
variable {m:Type*} [Fintype m] [DecidableEq m]
theorem gram_difference_embed (e:n ↪ m) {p q:SPD n} (h:p ≤ q) :
    ∃ X:Matrix m n ℝ,q.mat = p.mat + Xᵀ * X:=by
  obtain ⟨Y,d⟩:=gram_difference h
  let P:Matrix m n ℝ:=Matrix.of fun i j => if i = e j then 1 else 0
  have pe:Pᵀ * P = 1:=by
    ext
    simp [P,Matrix.mul_apply,Matrix.one_apply,Function.swap]; simp [eq_comm,Function.swap]
  refine ⟨P * Y,?_⟩
  rw [d,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,pe,Matrix.one_mul]
@[simp] theorem inv_one:(1:SPD n)⁻¹ = 1:=SPD.gl_injective (by simp)
/- ## Midpoint manufacturing -/
theorem first_pull_block (E:SPD (n ⊕ m)) (a:GL n ℝ) (b:GL m ℝ) :
    (E.pull (glBlock a b)).first = E.first.pull a:=by
  obtain ⟨p,q,D,rfl⟩:=E.exists_upper
  rw [pull_upper_block,first_upper,first_upper]
theorem first_pull_upper (E:SPD (n ⊕ m)) (C:Matrix n m ℝ) :
    (E.pull (upperGL C)).first = E.first:=by
  obtain ⟨p,q,D,rfl⟩:=E.exists_upper
  rw [pull_upper_upper,first_upper,first_upper]
private theorem exists_double_block (e:n ↪ m) {p T:SPD n} (h:p ≤ T) (q:SPD m) :
    ∃ x y:SPD (n ⊕ m),x.first = T ∧ y.first = T ∧ x.chord y (1/2) = p.block q:=by
  let E:=p.block q
  let r:=T.pull p.gl⁻¹
  have hr:T⁻¹ ≤ r:=by
    have w:=pull_mono p.gl⁻¹ h
    have:p.pull p.gl⁻¹ = p⁻¹:=SPD.gl_injective (by simp [gl_pull,star_inv])
    rw [this] at w
    exact ((inv_le_inv_iff _ _).mpr h).trans w
  obtain ⟨X,H⟩:=gram_difference_embed e hr
  let x:=T.upper 1 Xᵀ
  have u:x⁻¹.first = r:=by
    apply SPD.ext_eval
    intro v
    unfold x
    rw [eval_first,eval_upper_inv,transpose_transpose,zero_sub,eval_neg,inv_one,
      eval_one,eval,eval,H,add_mulVec,dotProduct_add,← mulVec_mulVec]
    rw [dotProduct_mulVec _ Xᵀ,vecMul_transpose]
  refine ⟨x,x.chord E 2,first_upper ..,?_,?_⟩
  · rw [chord_two,show E.gl = _ from gl_block p q,first_pull_block,u]
    exact inv_pull_cancel ..
  · simpa using SPD.chord_chord x E 0 2 (1/2)
/- Any majorant of the leading block can occur as the leading block of
*both* endpoints of a chord centered at the original,given enough spare dimension. -/
theorem exists_double (e:n ↪ m) {E:SPD (n ⊕ m)} {T:SPD n} (h:E.first ≤ T) :
    ∃ x y:SPD (n ⊕ m),x.first = T ∧ y.first = T ∧ x.chord y (1/2) = E:=by
  obtain ⟨p,q,D,rfl⟩:=E.exists_upper
  rw [first_upper] at h
  obtain ⟨x,y,hx,hy,d⟩:=exists_double_block e h q
  exact ⟨x.pull (upperGL D),y.pull (upperGL D),(first_pull_upper ..).trans hx,
    (first_pull_upper ..).trans hy,by rw [← pull_chord,d]; rfl⟩
omit [DecidableEq n] [DecidableEq m] in
theorem blocks_apply {k l:Type*} {R:Type*} [NonUnitalNonAssocSemiring R]
    (A:Matrix k n R) (B:Matrix k m R) (C:Matrix l n R) (D:Matrix l m R)
    (x:n → R) (y:m → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y):=by rw [fromBlocks_mulVec]; rfl
theorem exists_frame_first {E:SPD (n ⊕ m)} {a:GL n ℝ}
    (ha:E.first = (1:SPD n).pull a) :
    ∃ g:GL (n ⊕ m) ℝ,E = (1:SPD (n ⊕ m)).pull g ∧
      ∀ x,g.val *ᵥ Sum.elim x 0 = Sum.elim (a.val *ᵥ x) 0:=by
  obtain ⟨p,q,D,rfl⟩:=E.exists_upper
  rw [first_upper] at ha
  obtain ⟨b,rfl⟩:=q.exists_pull_one
  refine ⟨glBlock a b * upperGL D,?_,?_⟩
  · rw [ha,upper,← pull_block,block_one,pull_pull]
  · simp [val_glBlock,val_upperGL,← mulVec_mulVec,blocks_apply]
/- ## Further block formulas -/
variable (p:SPD n) (q:SPD m)
@[simp] theorem first_block:(p.block q).first = p:=SPD.ext rfl
@[simp] theorem second_block:(p.block q).second = q:=SPD.ext rfl
theorem scale_block (t:ℝ):(p.block q).scale t = (p.scale t).block (q.scale t):=by
  apply SPD.ext
  ext (_|_) (_|_) <;> simp [mat_scale,mat_block]
theorem arrow_block (x:n → ℝ) (t:ℝ) :
    (p.block q).arrow (Sum.elim x 0) t = (p.arrow x t).block q:=by
  apply SPD.ext
  ext (_|_) (_|_) <;>
    simp [mat_arrow,eval_block,mat_block,vecMulVec,blocks_apply]
theorem continuous_block {α:Type*} [TopologicalSpace α]
    {p:α → SPD n} {q:α → SPD m} (hp:Continuous p) (hq:Continuous q) :
    Continuous fun x => (p x).block (q x):=by
  rw [← continuous_mat_iff]
  simp only [mat_block]
  exact (continuous_mat.comp hp).matrix_fromBlocks continuous_const continuous_const (continuous_mat.comp hq)
theorem continuous_restrict (e:m ↪ n) :
    Continuous fun p:SPD n => p.restrict e:=by
  rw [← continuous_mat_iff]
  simp only [mat_restrict]
  exact continuous_mat.matrix_submatrix e e
theorem continuous_first:Continuous (first (n:=n) (m:=m)) :=
  continuous_restrict _
theorem continuous_second:Continuous (second (n:=n) (m:=m)) :=
  continuous_restrict _
theorem continuous_relabel (e:n ≃ m) :
    Continuous fun p:SPD n => p.relabel e:=continuous_restrict _
end OAI.NumberTheory.RankCircuits.SPD
end
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Horo
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix
variable {n:Type*} [Fintype n] [DecidableEq n]
open Real (exp)
/- A convex function doesn't increase along a ray where it's bounded above. -/
theorem ray_le {f:ℝ → ℝ}
    (hc:∀ s,0 ≤ s → ∀ t ∈ Set.Icc (0:ℝ) 1,f (t*s) ≤ (1-t) * f 0 + t * f s)
    (K:ℝ) (hb:∀ s,0 ≤ s → f s ≤ K) {r:ℝ} (hr:0 ≤ r):f r ≤ f 0:=by
  by_contra! bad
  have hK:=hb r hr
  let t:=(f r - f 0) / (K - f 0 + 1)
  have p:0 < K - f 0 + 1:=by linarith
  have t0:0 < t:=div_pos (sub_pos.mpr bad) p
  have t1:t ≤ 1:=(div_le_one p).mpr (by linarith)
  have s0:=div_nonneg hr t0.le
  have h:=hc _ s0 t ⟨t0.le,t1⟩
  rw [mul_div_cancel₀ _ t0.ne'] at h
  have e:t * (K - f 0 + 1) = f r - f 0:=div_mul_cancel₀ _ p.ne'
  linarith only [e,t0,h,mul_le_mul_of_nonneg_left (hb _ s0) t0.le]
omit [DecidableEq n] in
theorem exists_expand {p q:SPD n} {x:n → ℝ} (hx:x ≠ 0) (h:q.eval x < p.eval x) :
    ∃ s ≥ 0,q ≤ (p.arrow x (-s)).scale s:=by
  classical
  let a:=(p.eval x - q.eval x) / q.eval x
  have ha:0 < a:=div_pos (sub_pos.mpr h) (q.eval_pos hx)
  have ax:(1+a) * q.eval x = p.eval x:=by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (q.eval_pos hx).ne']; ring
  let s:=dist p q + a⁻¹
  refine ⟨s,by unfold s; positivity,?_⟩
  intro y
  let b:=(y ⬝ᵥ p.mat *ᵥ x) / p.eval x
  let z:=y - b • x
  have hz:z ⬝ᵥ p.mat *ᵥ x = 0:=by
    unfold z b
    rw [sub_dotProduct,smul_dotProduct,← eval,smul_eq_mul,
      div_mul_cancel₀ _ (p.eval_pos hx).ne',sub_self]
  let r:=(p.arrow x (-s)).scale s
  have rz:z ⬝ᵥ r.mat *ᵥ x = 0:=by
    simp [r,mat_scale,smul_mulVec,mulVec_arrow_self,dotProduct_smul,hz]
  have ey:y = b • x + z:=by unfold z; abel
  rw [ey]
  refine (q.eval_add_le _ _ ha).trans ?_
  change _ ≤ r.eval _
  rw [eval_add,smul_dotProduct,r.dot_swap,rz,smul_zero,mul_zero,add_zero]
  apply add_le_add
  · apply le_of_eq
    rw [eval_smul,eval_smul,mul_left_comm,ax]
    unfold r
    rw [eval_scale,eval_arrow_self,← mul_assoc (exp s),← Real.exp_add]
    simp
  · unfold r
    rw [eval_scale,eval_arrow,hz]
    simp
    apply (mul_le_mul_of_nonneg_left (p.eval_le q z) (by positivity:0 ≤ 1+a⁻¹)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (p.eval_nonneg _)
    rw [mul_comm,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp a⁻¹]) (Real.exp_pos _).le
open Filter Topology
/- Comparison on horoballs,in particular equality on horospheres. -/
theorem horo_le {f:SPD n → ℝ} {x:n → ℝ}
    (hc:∀ p q:SPD n,∀ t ∈ Set.Icc (0:ℝ) 1,f (p.chord q t) ≤ (1-t) * f p + t * f q)
    (hb:∀ R,∃ K,∀ p:SPD n,p.eval x ≤ R → f p ≤ K)
    {q p:SPD n} (h:q.eval x ≤ p.eval x):f q ≤ f p:=by
  have ray {q p:SPD n} (hz:∀ s,0 ≤ s → (p.chord q s).eval x ≤ p.eval x):f q ≤ f p:=by
    obtain ⟨K,hK⟩:=hb (p.eval x)
    simpa only [chord_one,chord_zero] using ray_le (f:=fun s => f (p.chord q s))
      (fun s _ t ht => by
        simpa only [SPD.chord_chord,mul_zero,zero_add] using hc (p.chord q 0) (p.chord q s) t ht)
      K (fun s hs => hK _ (hz s hs)) zero_le_one
  by_cases hx:x = 0
  · exact ray (by simp [hx])
  have mono:Monotone f:=by
    intro q p le
    apply ray
    intro s hs
    rw [chord_comm]
    have m:=chord_mono le (show 1-s ≤ 1 by linarith)
    rw [chord_one] at m
    exact m x
  have cont:Continuous fun t:ℝ => (1-t)*f p + t*f (p.scale 1):=by fun_prop
  suffices f q ≤ (1-0)*f p + 0*f (p.scale 1) by simpa
  apply ge_of_tendsto (cont.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have bound:=hc (p.scale 0) (p.scale 1) t ⟨ht.1.le,ht.2⟩
  rw [chord_scale,chord_self,mul_zero,mul_one,zero_add,scale_zero] at bound
  refine le_trans ?_ bound
  have lt:q.eval x < (p.scale t).eval x:=by
    rw [eval_scale]
    exact lt_of_le_of_lt h (lt_mul_of_one_lt_left (p.eval_pos hx) (Real.one_lt_exp_iff.mpr ht.1))
  obtain ⟨s,_,le⟩:=exists_expand hx lt
  refine (mono le).trans (ray ?_)
  generalize p.scale t = r
  intro u _
  conv_lhs => arg 1; arg 1; rw [← r.scale_zero]
  rw [chord_scale,chord_arrow_right,eval_scale,eval_arrow_self,← mul_assoc,← Real.exp_add]
  simp
end OAI.NumberTheory.RankCircuits.SPD
end
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Chamber
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Real (exp)
open Filter Topology
variable {n:Type*} [Fintype n] [DecidableEq n]
structure Chamber (n:Type*) where
  row:SPD (Fin 2)
  c:SPD n
structure Panel (n:Type*) where
  a:ℝ
  b:ℝ
  c:SPD n
theorem Chamber.ext {ι:Type*} {p q:Chamber ι} (h:p.row = q.row) (k:p.c = q.c):p = q:=by
  cases p
  cases q
  cases h
  cases k
  rfl
theorem Panel.ext {ι:Type*} {p q:Panel ι} (h:p.a = q.a) (j:p.b = q.b) (k:p.c = q.c):p = q:=by
  cases p
  cases q
  cases h
  cases j
  cases k
  rfl
namespace Chamber
variable (p q:Chamber n)
instance:Zero (Chamber n):=⟨1,1⟩
omit [Fintype n] in
@[simp] theorem row_zero:(0:Chamber n).row = 1:=rfl
omit [Fintype n] in
@[simp] theorem c_zero:(0:Chamber n).c = 1:=rfl
def dsq:ℝ:=p.row.dsq q.row + p.c.dsq q.c / 2
def chord (t:ℝ):Chamber n:=⟨p.row.chord q.row t,p.c.chord q.c t⟩
def double:SPD ((Fin 2 ⊕ Fin 2) ⊕ n):=(p.row.block p.row).block p.c
theorem dsq_double:p.double.dsq q.double = 2 * p.dsq q:=by
  simp [double,dsq,SPD.dsq_block]; ring
@[simp] theorem dsq_self:p.dsq p = 0:=by simp [dsq]
theorem dsq_nonneg:0 ≤ p.dsq q:=add_nonneg (SPD.dsq_nonneg ..)
  (div_nonneg (SPD.dsq_nonneg ..) (by norm_num))
theorem double_injective:Function.Injective (double (n:=n)):=by
  intro p q h
  exact Chamber.ext (congr(($h).first.first)) (congr(($h).second))
instance:MetricSpace (Chamber n) where
  dist p q:=dist p.double q.double / √2
  dist_self p:=by simp
  dist_comm p q:=by rw [dist_comm]
  dist_triangle p q r:=by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) (by positivity)
  eq_of_dist_eq_zero:=by
    simp; exact fun h => double_injective h
theorem dist_sq:dist p q ^ 2 = p.dsq q:=by
  change (dist p.double q.double / √2)^2 = _
  rw [div_pow,SPD.dist_sq,dsq_double]
  norm_num
theorem dist_eq:dist p q = √(p.dsq q):=by rw [← dist_sq,Real.sqrt_sq dist_nonneg]
theorem dist_row:dist p.row q.row ≤ dist p q:=by
  rw [dist_eq,SPD.dist_eq]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (div_nonneg (SPD.dsq_nonneg ..) (by norm_num)))
theorem dist_c:dist p.c q.c ≤ 2 * dist p q:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [SPD.dist_sq,mul_pow,dist_sq,dsq]
  linarith [p.row.dsq_nonneg q.row,p.c.dsq_nonneg q.c]
theorem continuous_row:Continuous (row (n:=n)) :=
  (show LipschitzWith 1 _ from LipschitzWith.of_dist_le_mul fun p q => by
    simpa using dist_row p q).continuous
theorem continuous_c:Continuous (c (n:=n)) :=
  (show LipschitzWith 2 _ from LipschitzWith.of_dist_le_mul fun p q => by
    simpa using dist_c p q).continuous
variable {α:Type*} [TopologicalSpace α]
theorem continuous_mk {r:α → SPD (Fin 2)} {c:α → SPD n}
    (hr:Continuous r) (hc:Continuous c) :
    Continuous fun x => mk (r x) (c x):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h:Continuous fun y => dist (mk (r y) (c y)) (mk (r x) (c x)):=by
    simp only [dist_eq,dsq,← SPD.dist_sq]; fun_prop
  simpa using h.tendsto x
instance:ProperSpace (Chamber n) where
  isCompact_closedBall p R:=by
    refine (((isCompact_closedBall p.row R).prod (isCompact_closedBall p.c (2*R))).image
      (continuous_mk continuous_fst continuous_snd)).of_isClosed_subset
        Metric.isClosed_closedBall ?_
    intro q h
    rw [Metric.mem_closedBall] at h
    exact ⟨(q.row,q.c),⟨(q.dist_row p).trans h,(q.dist_c p).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))⟩,rfl⟩
theorem row_chord (t:ℝ):(p.chord q t).row = p.row.chord q.row t:=rfl
theorem c_chord (t:ℝ):(p.chord q t).c = p.c.chord q.c t:=rfl
@[simp] theorem chord_zero:p.chord q 0 = p:=by simp [chord]
@[simp] theorem chord_one:p.chord q 1 = q:=by simp [chord]
@[simp] theorem chord_self (t:ℝ):p.chord p t = p:=by simp [chord]
theorem chord_chord (s t u:ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t):=by
  simp [chord,SPD.chord_chord]
theorem chord_comm (t:ℝ):p.chord q t = q.chord p (1-t) :=
  Chamber.ext (SPD.chord_comm ..) (SPD.chord_comm ..)
theorem dsq_chord (s t:ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q:=by
  simp only [dsq,chord,SPD.dsq_chord]; ring
@[simp] theorem dsq_eq_zero:p.dsq q = 0 ↔ p = q:=by simp [← dist_sq]
theorem dsq_comm:p.dsq q = q.dsq p:=by rw [← dist_sq,← dist_sq,dist_comm]
theorem dsq_chord_right (t:ℝ):p.dsq (p.chord q t) = t^2 * p.dsq q:=by
  simpa using p.dsq_chord q 0 t
theorem dist_chord (s t:ℝ):dist (p.chord q s) (p.chord q t) = |t-s| * dist p q:=by
  rw [dist_eq,dsq_chord,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,← dist_eq]
theorem continuous_dsq {p q:α → Chamber n}
    (hp:Continuous p) (hq:Continuous q):Continuous fun x => (p x).dsq (q x):=by
  simp only [← dist_sq]; fun_prop
theorem continuous_chord {p q:α → Chamber n} {t:α → ℝ}
    (hp:Continuous p) (hq:Continuous q) (ht:Continuous t) :
    Continuous fun x => (p x).chord (q x) (t x):=
  continuous_mk (SPD.continuous_chord (continuous_row.comp hp) (continuous_row.comp hq) ht)
    (SPD.continuous_chord (continuous_c.comp hp) (continuous_c.comp hq) ht)
def panel:Panel n:=⟨p.row.logH,p.row.logV,p.c⟩
end Chamber
namespace Panel
variable (p q:Panel n)
section
omit [Fintype n]
instance:Zero (Panel n):=⟨0,0,1⟩
@[simp] theorem a_zero:(0:Panel n).a = 0:=rfl
@[simp] theorem b_zero:(0:Panel n).b = 0:=rfl
@[simp] theorem c_zero:(0:Panel n).c = 1:=rfl
end
def dsq:ℝ:=(q.a-p.a)^2 + (q.b-p.b)^2 + p.c.dsq q.c / 2
def chord (t:ℝ):Panel n :=
  ⟨(1-t)*p.a+t*q.a,(1-t)*p.b+t*q.b,p.c.chord q.c t⟩
section
omit [Fintype n] [DecidableEq n]
def chamber (θ:ℝ):Chamber n:=⟨SPD.hv p.a p.b θ,p.c⟩
@[simp] theorem panel_chamber (θ:ℝ):(p.chamber θ).panel = p:=by
  simp [chamber,Chamber.panel]
theorem chamber_panel (x:Chamber n):x.panel.chamber x.row.theta = x:=by
  simp [chamber,Chamber.panel,SPD.hv_coords]
@[simp] theorem theta_chamber (θ:ℝ):(p.chamber θ).row.theta = θ:=SPD.theta_hv ..
theorem chamber_injective (θ:ℝ):Function.Injective fun p:Panel n => p.chamber θ :=
  (Function.LeftInverse.injective (g:=Chamber.panel) (fun _ => panel_chamber ..))
end
omit [Fintype n] in
@[simp] theorem chamber_origin:(0:Panel n).chamber 0 = 0 :=
  Chamber.ext SPD.hv_origin rfl
theorem dsq_chamber (θ:ℝ):(p.chamber θ).dsq (q.chamber θ) = p.dsq q:=by
  simp [dsq,Chamber.dsq,chamber,SPD.dsq_hv]
theorem chamber_chord (t θ:ℝ) :
    (p.chord q t).chamber θ = (p.chamber θ).chord (q.chamber θ) t:=by
  simp [chord,chamber,Chamber.chord,SPD.chord_hv]
instance:MetricSpace (Panel n):=.induced _ (chamber_injective 0) inferInstance
theorem dist_sq:dist p q ^ 2 = p.dsq q:=by
  simpa [dsq_chamber] using! (p.chamber 0).dist_sq (q.chamber 0)
theorem dist_eq:dist p q = √(p.dsq q):=by rw [← dist_sq,Real.sqrt_sq dist_nonneg]
theorem dist_chamber (θ:ℝ):dist (p.chamber θ) (q.chamber θ) = dist p q:=by
  rw [Chamber.dist_eq,dist_eq,dsq_chamber]
theorem dsq_panel (x y:Chamber n):x.panel.dsq y.panel ≤ x.dsq y :=
  (add_le_add) (SPD.coord_le_dsq ..) le_rfl
theorem dist_panel (x y:Chamber n):dist x.panel y.panel ≤ dist x y:=by
  rw [dist_eq,Chamber.dist_eq]
  exact Real.sqrt_le_sqrt (dsq_panel ..)
theorem continuous_panel:Continuous (Chamber.panel (n:=n)) :=
  (show LipschitzWith 1 _ from LipschitzWith.of_dist_le_mul fun x y => by
    simpa using dist_panel x y).continuous
instance:ProperSpace (Panel n) where
  isCompact_closedBall p R:=by
    refine ((isCompact_closedBall (p.chamber 0) R).image continuous_panel).of_isClosed_subset
      Metric.isClosed_closedBall ?_
    exact fun q h => ⟨q.chamber 0,h,panel_chamber ..⟩
theorem isometry_chamber (θ:ℝ):Isometry fun p:Panel n => p.chamber θ :=
  Isometry.of_dist_eq (fun p q => dist_chamber p q θ)
theorem continuous_a:Continuous (a (n:=n)):=by
  have h:=SPD.continuous_logH.comp (Chamber.continuous_row.comp
    (isometry_chamber (n:=n) 0).continuous)
  simpa [Function.comp_def,chamber] using h
theorem continuous_b:Continuous (b (n:=n)):=by
  have h:=SPD.continuous_logV.comp (Chamber.continuous_row.comp
    (isometry_chamber (n:=n) 0).continuous)
  simpa [Function.comp_def,chamber] using h
theorem continuous_c:Continuous (c (n:=n)) :=
  Chamber.continuous_c.comp (isometry_chamber 0).continuous
variable {α:Type*} [TopologicalSpace α]
theorem continuous_mk {a b:α → ℝ} {c:α → SPD n}
    (ha:Continuous a) (hb:Continuous b) (hc:Continuous c) :
    Continuous fun x => mk (a x) (b x) (c x):=by
  rw [(isometry_chamber 0).isEmbedding.continuous_iff]
  simp only [Function.comp_def,chamber]
  exact Chamber.continuous_mk (SPD.continuous_hv ha hb continuous_const) hc
theorem continuous_chamber {p:α → Panel n} {θ:α → ℝ}
    (hp:Continuous p) (ht:Continuous θ) :
    Continuous fun x => (p x).chamber (θ x):=
  Chamber.continuous_mk (SPD.continuous_hv (continuous_a.comp hp) (continuous_b.comp hp) ht) (continuous_c.comp hp)
@[simp] theorem dsq_self:p.dsq p = 0:=by simp [← dist_sq]
theorem dsq_nonneg:0 ≤ p.dsq q:=by rw [← dist_sq]; positivity
theorem dsq_chord (s t:ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q:=by
  rw [← dsq_chamber _ _ 0,chamber_chord,chamber_chord,Chamber.dsq_chord,dsq_chamber]
@[simp] theorem chord_zero:p.chord q 0 = p:=by simp [chord]
@[simp] theorem chord_one:p.chord q 1 = q:=by simp [chord]
@[simp] theorem chord_self (t:ℝ):p.chord p t = p:=by
  apply chamber_injective 0; simp [chamber_chord]
theorem chord_chord (s t u:ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t):=by
  apply chamber_injective 0; simp [chamber_chord,Chamber.chord_chord]
theorem chord_comm (t:ℝ):p.chord q t = q.chord p (1-t):=by
  apply chamber_injective 0
  dsimp only
  rw [chamber_chord,chamber_chord,Chamber.chord_comm]
@[simp] theorem dsq_eq_zero:p.dsq q = 0 ↔ p = q:=by simp [← dist_sq]
theorem dsq_comm:p.dsq q = q.dsq p:=by rw [← dist_sq,← dist_sq,dist_comm]
theorem dsq_chord_right (t:ℝ):p.dsq (p.chord q t) = t^2 * p.dsq q:=by
  simpa using p.dsq_chord q 0 t
theorem dist_chord (s t:ℝ):dist (p.chord q s) (p.chord q t) = |t-s| * dist p q:=by
  rw [dist_eq,dsq_chord,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,← dist_eq]
theorem continuous_dsq {p q:α → Panel n}
    (hp:Continuous p) (hq:Continuous q):Continuous fun x => (p x).dsq (q x):=by
  simp only [← dist_sq]; fun_prop
theorem continuous_chord {p q:α → Panel n} {t:α → ℝ}
    (hp:Continuous p) (hq:Continuous q) (ht:Continuous t) :
    Continuous fun x => (p x).chord (q x) (t x):=by
  have e:Continuous fun x=>1-t x:=continuous_const.sub ht
  exact continuous_mk ((e.mul (continuous_a.comp hp)).add (ht.mul (continuous_a.comp hq)))
    ((e.mul (continuous_b.comp hp)).add (ht.mul (continuous_b.comp hq)))
    (SPD.continuous_chord (continuous_c.comp hp) (continuous_c.comp hq) ht)
/- Interchange clocks. -/
def swap:Panel n:=⟨p.b,p.a,p.c⟩
omit [Fintype n] [DecidableEq n] in
@[simp] theorem swap_swap:p.swap.swap = p:=rfl
omit [Fintype n] in
@[simp] theorem swap_zero:(0:Panel n).swap = 0:=rfl
theorem swap_chord (t:ℝ):(p.chord q t).swap = p.swap.chord q.swap t:=rfl
theorem dsq_swap:p.swap.dsq q.swap = p.dsq q:=by simp [swap,dsq,add_comm]
theorem continuous_swap:Continuous (swap (n:=n)):=continuous_mk continuous_b continuous_a continuous_c
theorem abs_a_sub_le:|p.a - q.a| ≤ dist p q:=by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [sq_abs,dist_sq,dsq_comm,dsq]
  linarith [q.c.dsq_nonneg p.c,sq_nonneg (p.b-q.b)]
theorem abs_b_sub_le:|p.b - q.b| ≤ dist p q:=by
  simpa only [dist_eq,dsq_swap] using! p.swap.abs_a_sub_le q.swap
theorem dist_c:dist p.c q.c ≤ 2 * dist p q:=(p.chamber 0).dist_c (q.chamber 0)
/- ## Vertical prices and their gradient flow lines -/
def price (x:n → ℝ):ℝ:=exp p.b * p.c.eval x
/- Gradient line of log price at nonzero x. -/
def flow (x:n → ℝ) (t:ℝ):Panel n:=⟨p.a,p.b+t,p.c.arrow x (2*t)⟩
section
omit [DecidableEq n]
theorem price_nonneg (x:n → ℝ):0 ≤ p.price x :=
  mul_nonneg (Real.exp_pos _).le (p.c.eval_nonneg _)
theorem price_pos {x:n → ℝ} (hx:x ≠ 0):0 < p.price x :=
  mul_pos (Real.exp_pos _) (p.c.eval_pos hx)
@[simp] theorem price_zero:p.price 0 = 0:=by simp [price]
theorem price_smul (x:n → ℝ) (t:ℝ) :
    p.price (t • x) = t^2 * p.price x:=by simp [price,SPD.eval_smul,mul_left_comm]
@[simp] theorem flow_zero (x:n → ℝ):p.flow x 0 = p:=by simp [flow]
theorem flow_add (x:n → ℝ) (s t:ℝ):p.flow x (s+t) = (p.flow x s).flow x t:=by
  simp [flow,mul_add,SPD.arrow_add,add_assoc]
theorem price_flow (x:n → ℝ) (t:ℝ) :
    (p.flow x t).price x = exp (3*t) * p.price x:=by
  simp only [flow,price,SPD.eval_arrow_self,← mul_assoc,← Real.exp_add]; ring_nf
end
theorem dsq_flow {x:n → ℝ} (hx:x ≠ 0) (s t:ℝ) :
    (p.flow x s).dsq (p.flow x t) = 3 * (t-s)^2:=by
  simp [flow,dsq,SPD.dsq_arrow p.c hx]; ring
theorem chord_flow (x:n → ℝ) (s t u:ℝ) :
    (p.flow x s).chord (p.flow x t) u = p.flow x ((1-u)*s+u*t):=by
  simp only [flow,chord,SPD.chord_arrow]; ring_nf
theorem continuous_price {p:α → Panel n} {x:α → n → ℝ}
    (hp:Continuous p) (hx:Continuous x):Continuous fun i => (p i).price (x i):=by
  exact (continuous_b.comp hp).rexp.mul (SPD.continuous_eval (continuous_c.comp hp) hx)
theorem continuous_flow_const {p:α → Panel n} {t:α → ℝ} (x:n → ℝ)
    (hp:Continuous p) (ht:Continuous t):Continuous fun i => (p i).flow x (t i):=by
  exact continuous_mk (continuous_a.comp hp) ((continuous_b.comp hp).add ht)
    (SPD.continuous_arrow_const x (continuous_c.comp hp) (continuous_const.mul ht))
theorem horo_le {f:Panel n → ℝ} {x:n → ℝ}
    (hc:∀ p q:Panel n,∀ t ∈ Set.Icc (0:ℝ) 1,f (p.chord q t) ≤ (1-t) * f p + t * f q)
    (hb:∀ R,∃ K,∀ p:Panel n,p.price x ≤ R → f p ≤ K)
    {q p:Panel n} (h:q.price x ≤ p.price x):f q ≤ f p:=by
  let r:Panel n:=⟨p.a,p.b,q.c.scale (q.b-p.b)⟩
  apply le_trans (b:=f r)
  · obtain ⟨K,hK⟩:=hb (q.price x)
    suffices f (r.chord q 1) ≤ f (r.chord q 0) by simpa
    apply SPD.ray_le (f:=fun s => f (r.chord q s)) (K:=K) _ _ zero_le_one
    · intro s _ t ht
      simpa only [chord_chord,mul_zero,zero_add] using hc (r.chord q 0) (r.chord q s) t ht
    · intro s _
      apply hK
      have e:=q.c.chord_scale q.c (q.b-p.b) 0 s
      rw [SPD.scale_zero,SPD.chord_self] at e
      simp only [price,chord,r,e,SPD.eval_scale,← mul_assoc,← Real.exp_add]
      apply le_of_eq; ring_nf
  · apply SPD.horo_le (x:=x) (f:=fun c => f ⟨p.a,p.b,c⟩)
      (q:=r.c) (p:=p.c)
    · intro c d t ht
      have h':=hc ⟨p.a,p.b,c⟩ ⟨p.a,p.b,d⟩ t ht
      simpa [chord,← add_mul] using h'
    · intro R
      obtain ⟨K,hK⟩:=hb (exp p.b * R)
      exact ⟨K,fun c hc => hK _ (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)⟩
    · apply le_of_mul_le_mul_left _ (Real.exp_pos p.b)
      simpa only [r,SPD.eval_scale,← mul_assoc,← Real.exp_add,add_sub_cancel,price] using h
end Panel
end OAI.NumberTheory.RankCircuits
end
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Geode
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St
variable {g:Scale} {A:Arena g} {V:A.Obj}
variable {n:Type} [Fintype n] [DecidableEq n]
def Mirror (Y:Panel n → V.Pt) :=
  ∀ p q,HasSt ((Y p).d (Y q) ^ 2) (p.dsq q)
def BelowPrice (Y:Panel n → V.Pt) (x:n → ℝ) (J:Loss V) :=
  ∀ p,PL27 (2) (J (Y p)) (g.ofReal (p.price x))
/- Model support. -/
def SupportLine (X Z:V.Pt) (P t:g.R) (J:Loss V) :=
  ∀ F:V.Pt,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.d F) (1) →
    PL27 (2) (P * (1 + (X.d F ^ 2 + 3*t^2 - Z.d F ^ 2)/(2*t))) (J F)
structure Calibrated (Y:Panel n → V.Pt) (x:n → ℝ) (J:Loss V):Prop where
  matches_price:∀ p,HasSt (J (Y p)) (p.price x)
  supports (p) {t:ℝ}:0 < t →
    SupportLine (Y p) (Y (p.flow x t)) (g.ofReal (p.price x)) (g.ofReal t) J
namespace Mine
variable [A.BoxCompact]
def Burst (X:V.Pt) (P:ℝ) (J:Loss V) :=
  PL27 (2) (5/2) ((g.ofReal (Real.exp 3 / P) • J).envelope.D X)
variable {Y:Panel n → V.Pt} {x:n → ℝ} {J:Loss V}
private theorem support_of_burst (m:Mirror Y) (hx:x ≠ 0)
    (u:BelowPrice Y x J) (h:∀ p,Burst (Y p) (p.price x) J)
    (p) {t:ℝ} (ht:0 < t) :
    SupportLine (Y p) (Y (p.flow x t)) (g.ofReal (p.price x)) (g.ofReal t) J:=by
  have b:=h (p.flow x 1)
  unfold Burst at b
  rw [p.price_flow,mul_one,← div_div,div_self (Real.exp_pos _).ne',one_div,
    cast_inv] at b
  have hz:=p.price_pos hx
  have hz:=(cast_lt g 0 (p.price x)).mpr hz
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at hz
  have k:=inv_pos.mpr hz
  have uu:PL27 (2) (((g.ofReal (p.price x))⁻¹ • J) (Y p)) (1):=by
    rw [Loss.smul_apply,max_eq_left k.le]
    refine AlmostLE.trans (AlmostLE.mul_left_nonneg (u p) k.le
      ((HasSt.ofReal g (p.price x)).inv (p.price_pos hx).ne').bdd) ?_
    exact AlmostLE.of_le (inv_mul_cancel₀ hz.ne').le
  have d (s t):=m (p.flow x s) (p.flow x t)
  simp only [Panel.dsq_flow _ hx,mul_comm (3:ℝ)] at d
  intro F f
  have g':=gradient ht (by simpa using d 0 1) (by simpa using d 0 t) (d t 1) b uu F f
  rw [Loss.smul_apply,max_eq_left k.le] at g'
  have ht:=(cast_lt g 0 t).mpr ht
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at ht
  rw [div_eq_mul_inv,mul_comm 3,add_comm (_ ^ 2)]
  refine AlmostLE.trans (AlmostLE.mul_left_nonneg
    (AlmostLE.add (AlmostLE.refl 1) (AlmostLE.mul_right_nonneg g' ?_ ?_)) hz.le
    (HasSt.ofReal g (p.price x)).bdd) ?_
  · positivity
  · exact (((HasSt.ofNat 2).mul (HasSt.ofReal g t)).inv
      (mul_ne_zero (by norm_num) (by intro he; rw [he,cast_zero] at ht; exact lt_irrefl _ ht))).bdd
  · exact AlmostLE.of_le (le_of_eq (by field_simp; ring))
theorem calibrated_of_burst (m:Mirror Y) (hx:x ≠ 0)
    (u:BelowPrice Y x J) (h:∀ p,Burst (Y p) (p.price x) J) :
    Calibrated Y x J where
  supports p:=support_of_burst m hx u h p
  matches_price p:=by
    apply AlmostLE.antisymm (u p)
    have d:HasSt ((Y (p.flow x 1)).d (Y p) ^ 2) 3:=by
      have e:=m (p.flow x 1) (p.flow x 0)
      rw [p.dsq_flow hx] at e
      simpa using e
    have e:=support_of_burst m hx u h p (t:=1) zero_lt_one (Y p) (by rw [Pt.d_self]; exact Grow.zero _)
    rw [Pt.d_self,cast_one] at e
    refine AlmostLE.trans ?_ e
    have b:PL27 (2) (1) (1 + (0^2 + 3*1^2 - (Y (p.flow x 1)).d (Y p) ^ 2)/(2*1)):=by
      obtain ⟨c,mc,hc⟩:=budget (AlmostEq.le ((d.eq (.ofNat _)).mp rfl))
      exact approx (mc.mul_bounded (Grow.of_abs_le
        (show |(1/2:g.R)| ≤ |1| by norm_num))) (by linarith only [hc])
    have hz:=p.price_nonneg x
    have hz:=(cast_le g 0 (p.price x)).mpr hz
    simp only [cast_zero,cast_one,cast_mul,cast_natCast] at hz
    simpa using AlmostLE.mul_left_nonneg b hz (HasSt.ofReal g (p.price x)).bdd
omit [A.BoxCompact] in
theorem near_chord (m:Mirror Y) (p q) {t:ℝ} (i:0 ≤ t) (j:t ≤ 1) :
    PM27 (2) ((Y (p.chord q t)).d ((Y p).seg (Y q) (g.ofReal t))) (1):=by
  apply near_seg i j (m p q)
  · simpa [Panel.dsq_chord_right] using m p (p.chord q t)
  · have h:=m q (p.chord q t)
    rw [p.chord_comm,Panel.dsq_chord_right,Panel.dsq_comm,← p.chord_comm] at h
    exact h
omit [A.BoxCompact] in
private theorem envelope_horo (m:Mirror Y) (L:Envelope V) {a:ℝ} (ha:0 ≤ a)
    (h:∀ p,PL27 (2) (L.D (Y p)) (g.ofReal a * g.ofReal (p.price x)))
    {p q} (k:p.price x ≤ q.price x) :
    PL27 (2) (L.D (Y p)) (L.D (Y q)):=by
  have b (p):HasSt (L.D (Y p)) (sts (L.D (Y p))):=has_sts (nearbyBound
    (L.D.nonneg _) (h p) ((HasSt.ofReal g a).mul (HasSt.ofReal g (p.price x))).bdd)
  refine ((b p).le (b q)).mp (Panel.horo_le (f:=fun p => sts (L.D (Y p))) ?_ ?_ k)
  · rintro p q t ⟨i,j⟩
    have ts:=HasSt.ofReal g t
    apply ((b (p.chord q t)).le (((HasSt.one.sub ts).mul (b p)).add (ts.mul (b q)))).mpr
    refine AlmostLE.trans (AlmostEq.le (D_close L (near_chord m p q i j) (b _).bdd)) ?_
    have i:=(cast_le g 0 t).mpr i
    simp only [cast_zero,cast_one,cast_mul,cast_natCast] at i
    have j:=(cast_le g t 1).mpr j
    simp only [cast_zero,cast_one,cast_mul,cast_natCast] at j
    exact AlmostLE.of_le (L.D.convex _ _ i j)
  · intro R
    refine ⟨a*R,fun p hp => le_trans ?_ (mul_le_mul_of_nonneg_left hp ha)⟩
    apply ((b p).le ((HasSt.ofReal g a).mul (HasSt.ofReal g (p.price x)))).mpr
    exact h p
omit [DecidableEq n] in
theorem envelope_price (u:BelowPrice Y x J) {a:ℝ} (ha:0 ≤ a) (p) :
    PL27 (2) ((g.ofReal a • J).envelope.D (Y p)) (g.ofReal a * g.ofReal (p.price x)):=by
  refine (AlmostLE.of_le (Loss.envelope_le_self ..)).trans ?_
  have ha:=(cast_le g 0 a).mpr ha
  simp only [cast_zero,cast_one,cast_mul,cast_natCast] at ha
  rw [Loss.smul_apply,max_eq_left ha]
  exact AlmostLE.mul_left_nonneg (u p) ha (HasSt.ofReal g a).bdd
theorem horo (m:Mirror Y) (u:BelowPrice Y x J)
    {a:ℝ} (ha:0 ≤ a) {p q} (k:p.price x ≤ q.price x) :
    PL27 (2) ((g.ofReal a • J).envelope.D (Y p)) ((g.ofReal a • J).envelope.D (Y q)) :=
  envelope_horo m _ ha (envelope_price u ha) k
end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
-- Unit OAI.NumberTheory.RankCircuits.NSA.Near
/-
# Near-standard points
`Near x a` expresses convergence of internal `x:Hy A` to a standard `a:A`.
`NS x` expresses existence of such a point. Both are stable under continuous
functions. Compactness implies near-standardness; metric formulations in terms
of infinitesimal distance,and NS iff bounded distance in proper spaces.
Utilities for OAI.NumberTheory.RankCircuits.
-/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Filter Topology
variable {A B C:Type*}
def hmap (f:A → B) (x:Hy A):Hy B:=Pin27.map f x
def hpair (x:Hy A) (y:Hy B):Hy (A × B):=Pin27.map₂ Prod.mk x y
def hmap₂ (f:A → B → C) (x:Hy A) (y:Hy B):Hy C:=Pin27.map₂ f x y
def hdist [Dist A] (x y:Hy A):(NSA.fixed Real):=Pin27.map₂ dist x y
/- Membership in the enlargement of a standard set. -/
def HoldsSet (S:Set A) (x:Hy A):Prop:=Pin27.pred (fun a => a ∈ S) x
open ShelfModel
theorem holdsSetRep {j:Stage} {x:Hy A} {a:Sample → A} (h:Rep j x a) (S:Set A) :
    HoldsSet S x ↔ ∀ᶠ i in base j,a i ∈ S :=
  Pin27.predRep (fun z => z ∈ S) h
theorem holdsSet_std (S:Set A) (a:A):HoldsSet S (std a) ↔ a ∈ S:=by
  exact (holdsSetRep (rep_std .first a) S).trans eventually_const
def hyperFilter (x:Hy A):Filter A where
  sets:={S | HoldsSet S x}
  univ_sets:=by
    change HoldsSet Set.univ x
    obtain ⟨j,a,ha⟩:=exists_rep_hy x
    exact (holdsSetRep ha _).mpr (.of_forall fun _ => Set.mem_univ _)
  sets_of_superset:=by
    intro S T h k
    change HoldsSet S x at h
    change HoldsSet T x
    obtain ⟨j,a,ha⟩:=exists_rep_hy x
    exact (holdsSetRep ha _).mpr (((holdsSetRep ha _).mp h).mono fun _ e => k e)
  inter_sets:=by
    intro S T h k
    change HoldsSet S x at h
    change HoldsSet T x at k
    change HoldsSet (S ∩ T) x
    obtain ⟨j,a,ha⟩:=exists_rep_hy x
    exact (holdsSetRep ha _).mpr (((holdsSetRep ha _).mp h).and ((holdsSetRep ha _).mp k))
theorem mem_hyperFilter {x:Hy A} {S:Set A}:S ∈ hyperFilter x ↔ HoldsSet S x:=.rfl
instance (x:Hy A):(hyperFilter x).NeBot:=by
  constructor
  rw [Ne,← empty_mem_iff_bot,mem_hyperFilter]
  obtain ⟨j,a,ha⟩:=exists_rep_hy x
  rw [holdsSetRep ha]
  simp
  exact uf.neBot'.ne
def hyperUltrafilter (x:Hy A):Ultrafilter A where
  toFilter:=hyperFilter x
  neBot':=inferInstance
  le_of_le:=by
    intro g hg le S hS
    by_contra h
    have hc:Sᶜ ∈ hyperFilter x:=by
      rw [mem_hyperFilter] at h ⊢
      obtain ⟨j,a,ha⟩:=exists_rep_hy x
      rw [holdsSetRep ha] at h ⊢
      exact (Transfer.tr_not _ _ (holdsSetRep ha S)).mp (fun t => h ((holdsSetRep ha _).mp t))
    exact Filter.empty_notMem g (by simpa using inter_mem hS (le hc))
theorem hyperFilter_map (f:A → B) (x:Hy A) :
    hyperFilter (hmap f x) = (hyperFilter x).map f:=by
  ext S
  rw [mem_map,mem_hyperFilter,mem_hyperFilter]
  obtain ⟨j,a,ha⟩:=exists_rep_hy x
  exact (holdsSetRep (Pin27.mapRep f ha) S).trans (holdsSetRep ha (f ⁻¹' S)).symm
section Topology
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
def Near (x:Hy A) (a:A):Prop:=hyperFilter x ≤ 𝓝 a
def NS (x:Hy A):Prop:=∃ a:A,Near x a
variable {x:Hy A} {a:A} {y:Hy B} {b:B}
theorem near_std (a:A):Near (std a) a :=
  fun _ h => (holdsSet_std ..).mpr (mem_of_mem_nhds h)
theorem ns_std (a:A):NS (std a):=⟨a,near_std a⟩
theorem Near.mem (h:Near x a) {S:Set A} (hS:S ∈ 𝓝 a):HoldsSet S x:=h hS
theorem Near.tendsto (h:Near x a):Tendsto id (hyperFilter x) (𝓝 a) :=
  tendsto_id'.mpr h
theorem Near.ns (h:Near x a):NS x:=⟨a,h⟩
theorem Near.unique [T2Space A] (h:Near x a) {b:A} (k:Near x b):a = b :=
  tendsto_nhds_unique h.tendsto k.tendsto
theorem Near.mem_of_closed (h:Near x a) {S:Set A} (hc:IsClosed S) (hx:HoldsSet S x) :
    a ∈ S:=hc.mem_of_tendsto h.tendsto hx
theorem Near.map (h:Near x a) {f:A → B} (hf:ContinuousAt f a) :
    Near (hmap f x) (f a):=by
  rw [Near,hyperFilter_map]
  exact hf.tendsto.mono_left h
theorem NS.map (h:NS x) {f:A → B} (hf:Continuous f):NS (hmap f x) :=
  (h.choose_spec.map hf.continuousAt).ns
theorem Near.pair (h:Near x a) (k:Near y b):Near (hpair x y) (a,b):=by
  rw [Near,nhds_prod_eq]
  intro S hS
  obtain ⟨U,hU,V,hV,le⟩:=mem_prod_iff.mp hS
  rw [mem_hyperFilter]
  have hx:=h.mem hU
  have hy:=k.mem hV
  obtain ⟨j,u,v,hu,hv⟩:=pair_rep_hy x y
  apply (holdsSetRep (Pin27.mapRep₂ Prod.mk hu hv) _).mpr
  exact (((holdsSetRep hu _).mp hx).and ((holdsSetRep hv _).mp hy)).mono fun _ e => le ⟨e.1,e.2⟩
theorem NS.pair (h:NS x) (k:NS y):NS (hpair x y) :=
  (h.choose_spec.pair k.choose_spec).ns
theorem Near.map' (h:Near x a) (f:A → B) (hf:ContinuousAt f a)
    (e:y = hmap f x):Near y (f a):=e.symm ▸ h.map hf
theorem NS.map' (h:NS x) (f:A → B) (hf:Continuous f)
    (e:y = hmap f x):NS y:=e.symm ▸ h.map hf
theorem Near.map₂ (h:Near x a) (k:Near y b) {f:A → B → C}
    (hf:ContinuousAt (fun z:A × B => f z.1 z.2) (a,b)) :
    Near (hmap₂ f x y) (f a b) :=
  (h.pair k).map' _ hf (Pin27.pairMap f x y)
theorem NS.map₂ (h:NS x) (k:NS y) {f:A → B → C}
    (hf:Continuous (fun z:A × B => f z.1 z.2)):NS (hmap₂ f x y) :=
  (h.choose_spec.map₂ k.choose_spec hf.continuousAt).ns
theorem near_of_compact {K:Set A} (hK:IsCompact K) (hx:HoldsSet K x) :
    ∃ a ∈ K,Near x a :=
  (isCompact_iff_ultrafilter_le_nhds.mp hK) (hyperUltrafilter x) (le_principal_iff.mpr hx)
theorem ns_of_compact {K:Set A} (hK:IsCompact K) (hx:HoldsSet K x):NS x :=
  (near_of_compact hK hx).choose_spec.2.ns
theorem ns_of_compactSpace [CompactSpace A] (x:Hy A):NS x :=
  ns_of_compact isCompact_univ (mem_hyperFilter.mp (univ_mem (f:=hyperFilter x)))
end Topology
section Metric
variable [PseudoMetricSpace A] {x:Hy A} {a:A}
private theorem lifted_dist_pos (x y:Hy A):0 ≤ hdist x y:=by
  obtain ⟨j,u,v,h,k⟩:=pair_rep_hy x y
  exact (Pin27.predRep₂ (· ≤ ·) (rep_std j (0:ℝ))
    (Pin27.mapRep₂ dist h k)).mpr (.of_forall fun _ => dist_nonneg)
private theorem lifted_dist_real (r s:(NSA.fixed Real)):hdist r s = |r - s|:=by
  rw [internal_abs]
  obtain ⟨j,u,v,h,k⟩:=pair_rep_hy r s
  have e:=Pin27.mapRep₂ dist h k
  simp only [Real.dist_eq] at e
  exact Rep.unique e (Pin27.mapRep abs (Pin27.mapRep₂ (· - ·) h k))
theorem grow_iff_std (r:(NSA.fixed Real)):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (r) (1) ↔ ∃ t:ℝ,|r| ≤ std t:=by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨max 2 |(2:ℝ)| ^ m,?_⟩
    simpa [std_pow,std_ofNat] using h
  · rintro ⟨t,h⟩
    exact (Grow.of_abs_le (h.trans (le_abs_self _))).trans (grow_std t)
theorem much_iff_std (r:(NSA.fixed Real)):PM27 (2) (r) (1) ↔ ∀ ε:ℝ,0 < ε → |r| < std ε:=by
  constructor
  · intro h ε hε
    have ep:0 < std ε:=by simpa using (std_lt.mpr hε)
    by_contra! e
    have f:Grow 2 1 (std ε):=(trop_std ε).2.resolve_left ep.ne'
    exact h (f.trans (Grow.of_abs_le (by rw [abs_of_pos ep]; exact e)))
  · rintro h ⟨m,hm⟩
    have k:=h ((2 ^ m)⁻¹) (by positivity)
    norm_num [std_inv,std_pow,std_ofNat] at k hm
    exact not_lt_of_ge hm ((lt_inv_mul_iff₀ (by positivity)).mp (by simpa using k))
theorem near_iff_hdist:Near x a ↔ PM27 (2) (hdist x (std a)) (1):=by
  rw [Near,Metric.nhds_basis_ball.ge_iff,much_iff_std]
  refine forall_congr' fun ε => imp_congr_right fun _ => ?_
  rw [mem_hyperFilter]
  rw [abs_of_nonneg (lifted_dist_pos _ _)]
  obtain ⟨j,u,h⟩:=exists_rep_hy x
  rw [holdsSetRep h]
  exact Iff.symm (Pin27.predRep₂ (· < ·) (Pin27.mapRep₂ dist h (rep_std j a))
    (rep_std j ε))
theorem Near.hdist (h:Near x a):PM27 (2) (hdist x (std a)) (1):=near_iff_hdist.mp h
theorem near_real {r:(NSA.fixed Real)} {z:ℝ}:Near r z ↔ PE27 (2) (r) (std z):=by
  rw [near_iff_hdist,lifted_dist_real]
  constructor
  · exact fun h => Grow.trans_much (Grow.of_abs_le (by rw [abs_abs])) h
  · exact fun h => Grow.trans_much (Grow.of_abs_le (by rw [abs_abs])) h
theorem Near.almost {r:(NSA.fixed Real)} {z:ℝ} (h:Near r z):PE27 (2) (r) (std z):=near_real.mp h
theorem NS.bounded {r:(NSA.fixed Real)} (h:NS r):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (r) (1):=by
  obtain ⟨z,h⟩:=h
  rw [near_real] at h
  exact AlmostEq.bounded h (grow_std z)
theorem Near.dist {y:Hy A} {b:A} (h:Near x a) (k:Near y b) :
    Near (NSA.hdist x y) (dist a b) :=
  (h.pair k).map' (fun z => Dist.dist z.1 z.2) (by fun_prop) (Pin27.pairMap Dist.dist x y)
theorem NS.hdist {y:Hy A} (h:NS x) (k:NS y):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (hdist x y) (1) :=
  (h.choose_spec.dist k.choose_spec).ns.bounded
theorem ns_iff_hdist [ProperSpace A] (a:A):NS x ↔ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (hdist x (std a)) (1):=by
  refine ⟨fun h => h.hdist (ns_std a),fun h => ?_⟩
  obtain ⟨R,hR⟩:=(grow_iff_std _).mp h
  apply ns_of_compact (isCompact_closedBall a R)
  obtain ⟨j,u,hx⟩:=exists_rep_hy x
  refine (holdsSetRep hx _).mpr ?_
  apply (Pin27.predRep₂ (· ≤ ·) (Pin27.mapRep₂ dist hx (rep_std j a))
    (rep_std j R)).mp
  exact (le_abs_self _).trans hR
theorem ns_real {r:(NSA.fixed Real)}:NS r ↔ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (r) (1):=by
  refine ⟨NS.bounded,fun h => (ns_iff_hdist 0).mpr ?_⟩
  rw [lifted_dist_real,std_zero,sub_zero]
  exact (Grow.of_abs_le (by rw [abs_abs])).trans h
end Metric
section
variable [PseudoMetricSpace A]
@[simp] theorem hdist_self (x:Hy A):hdist x x = 0:=by
  obtain ⟨j,u,h⟩:=exists_rep_hy x
  have e:=Pin27.mapRep₂ dist h h
  simp only [dist_self] at e
  exact Rep.unique e (rep_std j 0)
@[simp] theorem hdist_std (x y:A):hdist (std x) (std y) = std (dist x y):=by
  exact Pin27.mapStd₂ dist x y
theorem hdist_nonneg (x y:Hy A):0 ≤ hdist x y:=by
  exact lifted_dist_pos x y
theorem hdist_comm (x y:Hy A):hdist x y = hdist y x:=by
  obtain ⟨j,u,v,h,k⟩:=pair_rep_hy x y
  have e:=Pin27.mapRep₂ dist h k
  rw [show (fun i => dist (u i) (v i)) = (fun i => dist (v i) (u i))
    from funext fun i => dist_comm ..] at e
  exact Rep.unique e (Pin27.mapRep₂ dist k h)
theorem hdist_triangle (x y z:Hy A):hdist x z ≤ hdist x y + hdist y z:=by
  obtain ⟨j,u,v,w,h,k,l⟩:=Pin27.reps₃ x y z
  exact (Pin27.predRep₂ (· ≤ ·) (Pin27.mapRep₂ dist h l)
    (Pin27.mapRep₂ (· + ·) (Pin27.mapRep₂ dist h k)
      (Pin27.mapRep₂ dist k l))).mpr (.of_forall fun _ => dist_triangle ..)
theorem Near.congr {x y:Hy A} {a:A} (h:Near x a) (k:PM27 (2) (NSA.hdist x y) (1)) :
    Near y a:=by
  rw [hdist_comm] at k
  rw [near_iff_hdist] at h ⊢
  have:=hdist_triangle y x (std a)
  refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add k h)
  rw [abs_of_nonneg (hdist_nonneg ..)]
  exact this.trans (le_abs_self _)
end
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.Drop
/-
# Dropping precision
-/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {h g:Scale} {A:Arena h} {B:Arena g} {V:A.Obj} {W:B.Obj}
variable {x y:V.Pt} {a:h.R} {b:g.R}
/- Correspondence of residue values,fine to coarse. -/
set_option synthInstance.maxSize 2048 in
def Tracks (a:h.R) (b:g.R):=g.Tiny (a.val - b.val)
set_option synthInstance.maxSize 2048 in
theorem Tracks.eq (t:Tracks a b):g.res a.val = b:=Scale.res_eq t
set_option synthInstance.maxSize 2048 in
theorem Tracks.mod (t:Tracks a b):g.Mod a.val:=by
  have m:g.Mod (a.val - b.val):=Scale.Tiny.mod t
  simpa only [sub_add_cancel] using m.add b.mod
set_option synthInstance.maxSize 2048 in
theorem tracks (m:g.Mod a.val):Tracks a (g.res a.val):=Scale.res_approx m
namespace Tracks
private theorem from_res (m:g.Mod a.val) (e:g.res a.val = b):Tracks a b:=by
  rw [← e]
  exact tracks m
private theorem zero:Tracks (0:h.R) (0:g.R) :=
  from_res g.mod_zero g.res_zero
private theorem one:Tracks (1:h.R) (1:g.R) :=
  from_res g.mod_one g.res_one
private theorem neg (p:Tracks a b):Tracks (-a) (-b) :=
  from_res p.mod.neg (by rw [Scale.R.val_neg,Scale.res_neg,p.eq])
variable {c:h.R} {d:g.R}
private theorem add (p:Tracks a b) (q:Tracks c d):Tracks (a+c) (b+d) :=
  from_res (p.mod.add q.mod) (by rw [Scale.R.val_add,Scale.res_add p.mod q.mod,p.eq,q.eq])
private theorem sub (p:Tracks a b) (q:Tracks c d):Tracks (a-c) (b-d) :=
  from_res (p.mod.sub q.mod) (by rw [Scale.R.val_sub,Scale.res_sub p.mod q.mod,p.eq,q.eq])
private theorem min (p:Tracks a b) (q:Tracks c d):Tracks (min a c) (min b d) :=
  from_res (p.mod.min q.mod) (by rw [Scale.R.val_min,Scale.res_min p.mod q.mod,p.eq,q.eq])
private theorem max (p:Tracks a b) (q:Tracks c d):Tracks (max a c) (max b d) :=
  from_res (p.mod.max q.mod) (by rw [Scale.R.val_max,Scale.res_max p.mod q.mod,p.eq,q.eq])
private theorem mul (p:Tracks a b) (q:Tracks c d):Tracks (a*c) (b*d) :=
  from_res (p.mod.mul q.mod) (by rw [Scale.R.val_mul,Scale.res_mul p.mod q.mod,p.eq,q.eq])
private theorem two:Tracks (2:h.R) (2:g.R):=by
  simpa only [one_add_one_eq_two] using (one (h:=h) (g:=g)).add one
private theorem eq_zero (p:Tracks a b):b = 0 ↔ g.Tiny a.val:=by
  rw [← p.eq,← g.res_zero,Scale.res_eq_iff p.mod g.mod_zero]
  change g.Tiny (a.val - 0) ↔ _
  rw [sub_zero]
private theorem sqrt_mod {a:(NSA.fixed Real)} (p:g.Mod a):g.Mod (hsqrt a):=by
  obtain ⟨hp,hq⟩:=trop_hsqrt a
  have hu:hsqrt a ≤ Max.max a 0 + 1:=by
    linarith only [hq,hp,sq_nonneg (hsqrt a - 1)]
  obtain ⟨n,w⟩:=Scale.mod_iff.mp ((p.max g.mod_zero).add g.mod_one)
  refine Scale.mod_iff.mpr ⟨n,?_⟩
  rw [abs_of_nonneg hp]
  exact hu.trans ((le_abs_self _).trans w)
end Tracks
namespace Pt
private theorem const_mono743 {u v:h.R} (e:u ≤ v):V.const u ≤ V.const v:=by
  rw [← zero_shift,← zero_shift]
  exact shift_mono le_rfl e
set_option synthInstance.maxSize 2048 in
def Fits (x:V.Pt) (g:Scale):=∃ a,g.Mod a.val ∧ x.box a
set_option synthInstance.maxSize 2048 in
theorem box.fits (p:x.box a) (m:g.Mod a.val):x.Fits g:=⟨a,m,p⟩
set_option synthInstance.maxSize 2048 in
theorem Fits.up {g':Scale} (p:x.Fits g) (l:g ≤ g'):x.Fits g' :=
  let ⟨_,m,q⟩:=p; ⟨_,m.mono l,q⟩
set_option synthInstance.maxSize 2048 in
theorem Fits.bound (p:x.Fits g):∃ a,0 ≤ a ∧ g.Mod a.val ∧ x.box a :=
  let ⟨_,m,q⟩:=p; ⟨_,le_max_left ..,g.mod_zero.max m,q.mono (le_max_right ..)⟩
set_option synthInstance.maxSize 2048 in
theorem fits_const (V:A.Obj) (m:g.Mod a.val):(V.const a).Fits g :=
  ⟨|a|,m.abs,⟨const_mono743 (neg_abs_le a),const_mono743 (le_abs_self a)⟩⟩
set_option synthInstance.maxSize 2048 in
@[simp] theorem fits_zero:(0:V.Pt).Fits g:=fits_const _ (g.mod_zero)
set_option synthInstance.maxSize 2048 in
theorem fits_clip (x:V.Pt) (m:g.Mod a.val):(x.clip a).Fits g :=
  ⟨|a|,m.abs,by
    unfold clip box
    exact ⟨le_inf ((const_mono743 (neg_le_neg (le_abs_self a))).trans le_sup_right)
      (const_mono743 (neg_abs_le a)),inf_le_right.trans (const_mono743 (le_abs_self a))⟩⟩
set_option synthInstance.maxSize 2048 in
@[simp] theorem fits_same (x:V.Pt):x.Fits h :=
  let ⟨_,_,p⟩:=x.exists_box; ⟨_,Scale.R.mod _,p⟩
namespace Fits
set_option synthInstance.maxSize 2048 in
theorem both (p:x.Fits g) (q:y.Fits g) :
    ∃ a,0 ≤ a ∧ g.Mod a.val ∧ x.box a ∧ y.box a :=
  let ⟨_,n,m,r⟩:=p.bound; let ⟨_,k,s⟩:=q
  ⟨_,n.trans (le_max_left ..),m.max k,r.mono (le_max_left ..),s.mono (le_max_right ..)⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem add (p:x.Fits g) (q:y.Fits g):(x + y).Fits g :=
  let ⟨a,m,r⟩:=p; let ⟨b,k,s⟩:=q; ⟨a+b,by rw [Scale.R.val_add];exact m.add k,r.add s⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem smul (p:x.Fits g) (m:g.Mod a.val):(a • x).Fits g :=
  let ⟨b,k,r⟩:=p; ⟨max a 0*b,by rw [Scale.R.val_mul,Scale.R.val_max,Scale.R.val_zero];exact (m.max g.mod_zero).mul k,r.smul a⟩
set_option synthInstance.maxSize 2048 in
theorem shift (p:x.Fits g) (m:g.Mod a.val):(x.shift a).Fits g:=p.add (fits_const _ m)
set_option synthInstance.maxSize 2048 in
theorem seg (p:x.Fits g) (q:y.Fits g) (t):(x.seg y t).Fits g :=
  let ⟨_,_,m,r,s⟩:=p.both q; ⟨_,m,r.seg s _⟩
set_option synthInstance.maxSize 2048 in
theorem sup (p:x.Fits g) (q:y.Fits g):(x ⊔ y).Fits g :=
  let ⟨_,_,m,r,s⟩:=p.both q; ⟨_,m,r.1.trans le_sup_left,sup_le r.2 s.2⟩
set_option synthInstance.maxSize 2048 in
theorem inf (p:x.Fits g) (q:y.Fits g):(x ⊓ y).Fits g :=
  let ⟨_,_,m,r,s⟩:=p.both q; ⟨_,m,le_inf r.1 s.1,inf_le_left.trans r.2⟩
end Fits
end Pt
namespace Obj
/- Drop of precision,e.g. high precision point to its low precision image. -/
set_option synthInstance.maxSize 2048 in
structure Drop (V:A.Obj) (W:B.Obj) where
  /- May be junk off Fits! -/
  map:V.Pt → W.Pt
  legal:Legal (fun (x:V.Pt) (_:x.Fits g) => map x)
  le:g ≤ h
  pair {x y:V.Pt}:x.Fits g → y.Fits g → Tracks (x.pair y) ((map x).pair (map y))
  const {a:h.R} {b:g.R}:Tracks a b → map (V.const a) = W.const b
  add {x y:V.Pt}:x.Fits g → y.Fits g → map (x+y) = map x + map y
  sup {x y:V.Pt}:x.Fits g → y.Fits g → map (x ⊔ y) = map x ⊔ map y
  inf {x y:V.Pt}:x.Fits g → y.Fits g → map (x ⊓ y) = map x ⊓ map y
  smul {x:V.Pt} {a:h.R} {b:g.R}:x.Fits g → Tracks a b → map (a • x) = b • map x
namespace Drop
variable (D:V.Drop W)
set_option synthInstance.maxSize 2048 in
instance:CoeFun (V.Drop W) (fun _ => V.Pt → W.Pt):=⟨map⟩
set_option synthInstance.maxSize 2048 in
def map' (x:V.Pt) (_:x.Fits g):=D x
set_option synthInstance.maxSize 2048 in
instance:Law (V.Drop W) (A.ptSpace.hom ((trivialSpace Unit).hom B.ptSpace)) :=
  Law.pull map'
set_option synthInstance.maxSize 2048 in
instance:AllLegal (V.Drop W):=⟨fun d => d.legal⟩
set_option synthInstance.maxSize 2048 in
theorem legal_map':Legal (@map' _ _ A B):=by
  refine legal_fun fun scopeI0 origI0 hypI0 => ?_
  refine plot_fun fun scopeI1 viaI1 origI1 hypI1 => ?_
  refine plot_fun fun I viaI2 d ld => ?_
  let v:=fun i₀:I => origI0 (viaI1 (viaI2 i₀))
  have lv:Plot v:=((hypI0.reindex viaI1).reindex viaI2)
  let w:=fun i₀:I => origI1 (viaI2 i₀)
  have lw:Plot w:=(hypI1.reindex viaI2); exact ld
set_option synthInstance.maxSize 2048 in
@[simp] theorem zero:D 0 = 0:=D.const (Tracks.zero)
set_option synthInstance.maxSize 2048 in
theorem shift (p:x.Fits g) (t:Tracks a b):D (x.shift a) = (D x).shift b:=by
  rw [Pt.shift,D.add p (Pt.fits_const _ t.mod),D.const t]; rfl
set_option synthInstance.maxSize 2048 in
theorem clip (p:x.Fits g) (t:Tracks a b):D (x.clip a) = (D x).clip b:=by
  have k:Tracks (-a) (-b):=t.neg
  rw [Pt.clip,D.inf (p.sup (Pt.fits_const _ k.mod)) (Pt.fits_const _ t.mod),
    D.sup p (Pt.fits_const _ k.mod),D.const k,D.const t]; rfl
set_option synthInstance.maxSize 2048 in
theorem seg (p:x.Fits g) (q:y.Fits g) (t:Tracks a b) :
    D (x.seg y a) = (D x).seg (D y) b:=by
  have k:Tracks (min (max a 0) 1) (min (max b 0) 1):=(t.max Tracks.zero).min Tracks.one
  have r:Tracks (1-min (max a 0) 1) (1-min (max b 0) 1):=Tracks.one.sub k
  rw [Pt.seg,D.add (p.smul r.mod) (q.smul k.mod),D.smul p r,D.smul q k]; rfl
set_option synthInstance.maxSize 2048 in
theorem tr (p:x.Fits g):Tracks x.tr (D x).tr:=by
  have k:Tracks (1:h.R) (1:g.R):=Tracks.one
  rw [Pt.tr,Pt.tr,← D.const k]
  exact D.pair p (Pt.fits_const _ k.mod)
set_option synthInstance.maxSize 2048 in
include D in
theorem mass:Tracks V.mass W.mass:=by
  have k:Tracks (1:h.R) (1:g.R):=Tracks.one
  simpa [D.const k] using D.tr (Pt.fits_const _ k.mod)
set_option synthInstance.maxSize 2048 in
theorem d (p:x.Fits g) (q:y.Fits g):Tracks (x.d y) ((D x).d (D y)):=by
  unfold Pt.d
  have s (z:h.R) (w:g.R) (t:Tracks z w):Tracks z.sqrt w.sqrt:=by
    exact Tracks.from_res (by rw [Scale.R.val_sqrt]; exact Tracks.sqrt_mod t.mod)
      (by rw [Scale.R.val_sqrt,Scale.res_sqrt t.mod,t.eq])
  apply s
  exact ((D.pair p p).add (D.pair q q)).sub (Tracks.two.mul (D.pair p q))
set_option synthInstance.maxSize 2048 in
theorem norm (p:x.Fits g):Tracks x.norm (D x).norm:=by
  rw [Pt.norm,Pt.norm,← D.zero]
  exact D.d p Pt.fits_zero
set_option synthInstance.maxSize 2048 in
theorem owe (p:x.Fits g) (q:y.Fits g) (t:Tracks a b) :
    Tracks (x.owe y a) ((D x).owe (D y) b):=by
  rw [Pt.owe,Pt.owe,← D.shift p t,← D.sup (p.shift t.mod) q]
  exact (D.tr ((p.shift t.mod).sup q)).sub (D.tr q)
set_option synthInstance.maxSize 2048 in
theorem tail (p:x.Fits g) (q:y.Fits g) (t:Tracks a b) :
    Tracks (x.tail y a) ((D x).tail (D y) b):=by
  rw [Pt.tail,Pt.tail,← D.shift p t,← D.sup (p.shift t.mod) q]
  exact D.d ((p.shift t.mod).sup q) q
set_option synthInstance.maxSize 2048 in
theorem owe_zero (p:x.Fits g) (q:y.Fits g) :
    Tracks (x.owe y 0) ((D x).owe (D y) 0):=D.owe p q (Tracks.zero)
set_option synthInstance.maxSize 2048 in
theorem d₁ (p:x.Fits g) (q:y.Fits g):Tracks (x.d₁ y) ((D x).d₁ (D y)):=by
  unfold Pt.d₁; exact (D.owe_zero p q).add (D.owe_zero q p)
set_option synthInstance.maxSize 2048 in
theorem le_iff (p:x.Fits g) (q:y.Fits g) :
    D x ≤ D y ↔ g.Tiny (x.owe y 0).val:=by
  rw [← show (D x).owe (D y) 0 = 0 ↔ D x ≤ D y by simp]
  exact (D.owe_zero p q).eq_zero
set_option synthInstance.maxSize 2048 in
theorem eq_iff (p:x.Fits g) (q:y.Fits g):D x = D y ↔ g.Tiny (x.d y).val:=by
  rw [← Pt.d_eq_zero]; exact (D.d p q).eq_zero
set_option synthInstance.maxSize 2048 in
theorem mono (p:x.Fits g) (q:y.Fits g) (l:x ≤ y):D x ≤ D y:=by
  rw [← sup_eq_right,← D.sup p q,sup_eq_right.mpr l]
set_option synthInstance.maxSize 2048 in
theorem box (t:Tracks a b) (k:x.box a):(D x).box b:=by
  have r:Tracks (-a) (-b):=t.neg
  rw [Pt.box,← D.const r,← D.const t]
  exact ⟨D.mono (Pt.fits_const _ r.mod) (k.fits t.mod) k.1,
    D.mono (k.fits t.mod) (Pt.fits_const _ t.mod) k.2⟩
end Drop
end Obj
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.MeanValue
namespace OAI.NumberTheory.RankCircuits
open NSA
section
noncomputable section
namespace NSA.Scale
variable {g:Scale}
theorem covered_Icc {I:Obj} (a b:I → g.R) (la:Legal a) (lb:Legal b)
    (h:∀ i,a i ≤ b i) :
    Covered (fun i => Set.Icc (a i) (b i)):=by
  refine Covered.of_token MeshIndex inferInstance (fun i j => ⟨_,probeMesh_bounds (h i) j⟩)
    (by
      refine legal_fun fun I i hi => ?_
      refine plot_fun fun J r j hj => ?_
      have ha:=la.plot.app (hi.reindex r)
      have hb:=lb.plot.app (hi.reindex r)
      exact ((Scale.legal_probeMesh.plot.app ha).app hb).app hj) ?_
  rintro i ⟨x,l,u⟩
  obtain ⟨j,e⟩:=probeMesh_surject l u
  exact ⟨j,Subtype.ext e⟩
/- Mean value principle via lower left slope. -/
theorem mean_value {a b:g.R} (hab:a ≤ b) (f:g.R → g.R) (hf:Legal f)
    (h:∀ x,a < x → x ≤ b → ∀ δ,0 < δ →
      ∃ y,a ≤ y ∧ y < x ∧ f x ≤ f y + δ*(x-y)):f b ≤ f a:=by
  rcases hab.eq_or_lt with e|e
  · rw [e]
  by_contra! g₁
  let δ:=(f b - f a)/(b-a) / 4
  have pos:0 < δ:=div_pos (div_pos (sub_pos.mpr g₁) (sub_pos.mpr e)) (by norm_num)
  let v x:=f x - 2*δ*x
  have vb:v a < v b:=by
    have eq:δ * (b-a) = (f b - f a)/4:=by
      unfold δ
      field_simp [sub_ne_zero.mpr e.ne']
    unfold v
    linarith only [eq,g₁]
  obtain ⟨x,hx,kx,w⟩:=Legal.max_interval (f:=v) (by
    refine legal_fun fun I u hu => ?_
    exact (legal_sub.plot.app (hf.plot.app hu)).app
      ((legal_mul.plot.app (legal_all (2*δ)).plot).app hu)) hab
  have ux:v a < v x:=vb.trans_le (w b hab le_rfl)
  have px:=lt_of_le_of_ne hx (fun eq => ux.ne (congrArg v eq))
  obtain ⟨y,hy,p,q⟩:=h x px kx δ pos
  have:v y ≤ v x:=w y hy (p.le.trans kx)
  unfold v at this
  linarith only [q,this,mul_pos pos (sub_pos.mpr p)]
/- A convenient squared-increment variant. -/
theorem mean_value_sq {a b:g.R} (hab:a ≤ b) (f:g.R → g.R) (hf:Legal f)
    (c:g.R) (h:∀ x y,a ≤ x → x ≤ y → y ≤ b → f y ≤ f x + c * (y-x)^2) :
    f b ≤ f a:=by
  refine mean_value hab f hf ?_
  intro y e k δ d
  let x:=max a (y-δ/(|c|+1))
  have u:a ≤ x:=le_max_left ..
  have hp:0 < |c|+1:=add_pos_of_nonneg_of_pos (abs_nonneg c) zero_lt_one
  have v:x < y:=max_lt e (sub_lt_self _ (div_pos d hp))
  have z:y-x ≤ δ/(|c|+1):=sub_le_comm.mp (le_max_right ..)
  refine ⟨x,u,v,(h _ _ u v.le k).trans ?_⟩
  have r:=(le_div_iff₀' hp).mp z
  have s:c*(y-x) ≤ δ:=by
    apply le_trans _ r
    exact mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
      (sub_nonneg.mpr v.le)
  rw [sq,← mul_assoc]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right s (sub_nonneg.mpr v.le))
end NSA.Scale
namespace Arena.Pt
variable {g:Scale} {A:Arena g} {V:A.Obj} (X Y:V.Pt)
theorem tail_sq_lower (a b:g.R) :
    X.tail Y a ^ 2 + 2 * (b-a) * X.owe Y a ≤ X.tail Y b ^ 2:=by
  let j:=X.joint Y
  apply j.stat_le (j.stat_add (j.stat_tail a j.rep_X j.rep_Y)
    (j.stat_mul (2*(b-a)) (j.stat_owe a j.rep_X j.rep_Y))) (j.stat_tail b j.rep_X j.rep_Y)
  apply j.of_all
  intro x y
  let z:=x-y+a
  let w:=x-y+b
  change max z 0 ^ 2 + 2 * (b-a) * max z 0 ≤ max w 0 ^ 2
  have e:b-a = w-z:=by unfold w z; ring
  rw [e]
  rcases le_total z 0 with hz|hz
  · rw [max_eq_right hz]; simpa using sq_nonneg (max w 0)
  rw [max_eq_left hz]
  rcases le_total w 0 with hw|hw
  · rw [max_eq_right hw]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hw hz,sq_nonneg z]
  rw [max_eq_left hw]
  linarith only [sq_nonneg (w-z)]
theorem tail_sq_upper (a b:g.R) :
    X.tail Y b ^ 2 ≤ X.tail Y a ^ 2 + 2 * (b-a) * X.owe Y a + (b-a)^2 * V.mass:=by
  let j:=X.joint Y
  apply j.stat_le (j.stat_tail b j.rep_X j.rep_Y)
    (j.stat_add (j.stat_add (j.stat_tail a j.rep_X j.rep_Y)
      (j.stat_mul (2*(b-a)) (j.stat_owe a j.rep_X j.rep_Y)))
      (j.stat_mul ((b-a)^2) j.stat_mass))
  apply j.of_all
  intro x y
  let z:=x-y+a
  let w:=x-y+b
  change max w 0 ^ 2 ≤ max z 0 ^ 2 + 2 * (b-a) * max z 0 + (b-a)^2 * 1
  have e:b-a = w-z:=by unfold w z; ring
  rw [e]
  rcases le_total z 0 with hz|hz
  · rw [max_eq_right hz]
    rcases le_total w 0 with hw|hw
    · rw [max_eq_right hw]; simpa using sq_nonneg (w-z)
    rw [max_eq_left hw]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hz hw,sq_nonneg z]
  rw [max_eq_left hz]
  rcases le_total w 0 with hw|hw
  · rw [max_eq_right hw]; linarith only [sq_nonneg w]
  rw [max_eq_left hw]; exact le_of_eq (by ring)
variable {B:Arena g} {U:B.Obj} (Z W:U.Pt)
/- If the owe of one pair dominates on a window,so does the
change in squared tail across the window. -/
theorem tail_change_le {a b:g.R} (hab:a ≤ b)
    (h:∀ t,a ≤ t → t ≤ b → X.owe Y t ≤ Z.owe W t) :
    X.tail Y b ^ 2 - X.tail Y a ^ 2 ≤ Z.tail W b ^ 2 - Z.tail W a ^ 2:=by
  have:=Scale.mean_value_sq hab (fun t => X.tail Y t ^ 2 - Z.tail W t ^ 2)
    (by
      refine legal_fun fun I u hu => ?_
      have lx:=((legal_tail.app (legal_all V)).app (legal_all X)).app (legal_all Y)
      have lz:=((legal_tail.app (legal_all U)).app (legal_all Z)).app (legal_all W)
      exact (Scale.legal_sub.plot.app ((Scale.legal_pow 2).plot.app (lx.plot.app hu))).app
        ((Scale.legal_pow 2).plot.app (lz.plot.app hu))) V.mass (by
      intro x y p q r
      have m:=mul_le_mul_of_nonneg_left (h x p (q.trans r)) (sub_nonneg.mpr q)
      linarith only [m,X.tail_sq_upper Y x y,Z.tail_sq_lower W x y])
  linarith only [this]
theorem tail_le_of_owe_le (b:g.R) (h:∀ t,t ≤ b → X.owe Y t ≤ Z.owe W t) :
    X.tail Y b ≤ Z.tail W b:=by
  obtain ⟨r,_,hr⟩:=X.exists_box
  obtain ⟨s,_,hs⟩:=Y.exists_box
  let a:=min b (-r-s)
  have u:=tail_change_le X Y Z W (show a ≤ b from min_le_left ..)
    (fun _ _ e => h _ e)
  have e:X.tail Y a = 0:=hr.tail_zero hs (by linarith only [show a ≤ -r-s from min_le_right ..])
  rw [e] at u
  refine le_of_sq_le_sq ?_ (Z.tail_nonneg W b)
  linarith only [u,sq_nonneg (Z.tail W a)]
theorem d_le_of_owe_le
    (h:∀ t,t ≤ 0 → X.owe Y t ≤ Z.owe W t)
    (k:∀ t,t ≤ 0 → Y.owe X t ≤ W.owe Z t) :
    X.d Y ≤ Z.d W:=by
  have u:=X.tail_sum Y 0
  have v:=Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at u v
  refine le_of_sq_le_sq ?_ (Z.d_nonneg W)
  have r:=pow_le_pow_left₀ (X.tail_nonneg Y 0) (tail_le_of_owe_le X Y Z W 0 h) 2
  have s:=pow_le_pow_left₀ (Y.tail_nonneg X 0) (tail_le_of_owe_le Y X W Z 0 k) 2
  linarith only [u,v,r,s]
end Arena.Pt
end
end
end OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.RankCircuits.Pas.Cockpit.Pilot
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA NSA.Pin27 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Growth HX Classical
set_option maxHeartbeats 3000000 in
private theorem readyFamily (z:Params) :
    Legal (fun A:z.branch => z.priceB A ≤ z.d.v ∧ ∀ σ,z.Full (A σ)):=by
  obtain ⟨j,k,L,n,d,a,b,c,e⟩:=reps₄ z.k z.L z.n z.d.v
  have f:=z.finite.out
  obtain ⟨r,_,h⟩:=reindex_of_eventually ((rep_finite b).mp f)
  let J i:=L (r i)
  let K i:=(k (r i)).K
  let g:=NF.rep_Gal (a.reidx r)
  let m:=NF.rep_mat (a.reidx r) (b.reidx r) (b.reidx r)
  let B:=rep_arr g m
  let D i:=(k (r i)).K ≃ₐ[ℚ] (k (r i)).K
  let p (i) (A:D i → Matrix (J i) (J i) (k (r i)).K) :=
    letI:Finite (J i):=h i
    letI:=Fintype.ofFinite (J i)
    commonPrice A / (n (r i):ℝ) ≤ d (r i) ∧ ∀ σ,Function.Injective (A σ).mulVec
  obtain ⟨q,hq⟩:=(rep_arr B (rep_std r.stage Prop)).exists_represented p
  refine IsPredicate.legal ⟨q,fun A => ?_⟩
  obtain ⟨s,v,hv⟩:=B.exists_rep A
  have R:=(a.reidx r).reidx s
  have S:=(b.reidx r).reidx s
  have t:=NF.rep_total R S S (g.reidx s) hv
  have u:=predRep₂ (· ≤ ·) (mapRep₂ (· / ·) t
    (mapRep (Nat.cast:Nat → ℝ) ((c.reidx r).reidx s))) ((e.reidx r).reidx s)
  have w:=tr_all _ _ (fun σ => z.Full (A σ))
    (fun i σ => letI:Finite (J (s i)):=h (s i)
                letI:=Fintype.ofFinite (J (s i))
                Function.Injective (v i σ).mulVec)
    (g.reidx s) (fun _ y _ hy =>
      NF.rep_fullCore (R.reidx y) (S.reidx y)
        (rep_ieval ((g.reidx s).reidx y) ((m.reidx s).reidx y) (hv.reidx y) hy)
        f (fun i => h (s (y i))))
  exact (tr_and _ _ _ _ u w).trans (rep_truth
    (rep_ieval (B.reidx s) (rep_std s.stage Prop) (hq.reidx s) hv)).symm
namespace FlightRep
abbrev Box (k:StationField) (L:Type) (p:Nat.Primes) :=
  FinEmb k.K p → (k.K ≃ₐ[ℚ] k.K) → Matrix L L k.K
abbrev Book (k:StationField) (L:Type):=Stamp → (p:Nat.Primes) → Gauge → Gauge → Box k L p → Prop
abbrev R:=Σ _:Root StationField,Type
abbrev T:=Σ a:R,Book a.1.2 a.2
abbrev U:=Σ _:(Σ _:(Σ _:(Σ _:T,Stamp),Nat.Primes),Gauge),Gauge
abbrev V (r:U):=Box r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.2
variable {j:Stage} {k:NF} {L:Obj.{0}} {a:Sample → StationField} {b:Sample → Type}
    {p:HPrime} {q:Sample → Nat.Primes}
set_option maxHeartbeats 2000000 in
theorem flight {P:passportsCore k L} {w:∀ i,Book (a i) (b i)}
    {s:Slot} {s':Sample → Stamp} {m:Mode} {m':Sample → Gauge}
    {x:Arr (k.fin p) (Arr k.Gal (k.mat L L))} {y:∀ i,Box (a i) (b i) (q i)}
    (ha:Rep j k a) (hb:Rep j L b) (hw:Rep j P w)
    (hs:Rep j s s') (hq:Rep j p q) (hm:Rep j m m') (hy:Rep j x y) :
    Tr j (Plates.fliesCore k L P s p m m x) (fun i => w i (s' i) (q i) (m' i) (m' i) (y i)):=by
  have h:=models_push _ (fun r:R => Book r.1.2 r.2) _ _ P _ w (model₂ ha hb) hw
  have t:=models_push _ (fun _ => Stamp) _ _ s _ s' h hs
  have u:=models_push _ (fun _ => Nat.Primes) _ _ p _ q t hq
  have v:=models_push _ (fun _ => Gauge) _ _ m _ m' u hm
  have z:=models_push _ (fun _ => Gauge) _ _ m _ m' v hm
  have e:=models_push U V _ _ x _ y z hy
  exact tr_readProp _ (fun r:Sigma V => r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2 r.2) _ _ e
abbrev D:=Σ _:(Σ _:R,Type),Type
abbrev M (r:D):=r.1.1.2 → r.1.2 → Matrix r.2 r.2 r.1.1.1.2.K
abbrev N:=Σ r:Sigma M,M r.1
abbrev W:={r:N // Finite r.1.1.2}
def prod (k:StationField) (L:Type) (q:Nat.Primes) (f:Finite L)
    (x y:Box k L q):Box k L q :=
  letI:=Fintype.ofFinite L
  x * y
set_option maxHeartbeats 3000000 in
theorem loc {x y:Arr (k.fin p) (Arr k.Gal (k.mat L L))}
    {u v:∀ i,Box (a i) (b i) (q i)} (ha:Rep j k a) (hb:Rep j L b)
    (hq:Rep j p q) (hu:Rep j x u) (hv:Rep j y v) (f:IsHFinite L) (d:∀ i,Finite (b i)) :
    Rep j (k.locMul (k.fin p) k.Gal L x y f)
      (fun i => prod (a i) (b i) (q i) (d i) (u i) (v i)):=by
  have g:=NF.rep_Gal ha
  have t:=NF.rep_fin ha hq
  have H:=rep_arr t (rep_arr g (NF.rep_mat ha hb hb))
  have h:=models_push _ (fun _ => Type) _ _ k.Gal _ _ (model₂ ha t) g
  have s:=models_push _ (fun _ => Type) _ _ L _ _ h hb
  have e:=models_push D M _ _ x _ u s hu
  have r:=models_push _ (fun z:Sigma M => M z.1) _ _ y _ v e hv
  have w:=models_assumeProof N (fun z => Finite z.1.1.2) _ _ f _ d r
  exact rep_read _ (fun z:W => M z.val.1.1)
    (fun z => letI:=z.property; letI:=Fintype.ofFinite z.val.1.1.2; z.val.1.2 * z.val.2)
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
theorem addB (u:Rep j A x) (v:Rep j B y):Rep j (brAdd k k.Gal L A B) (fun i=>x i+y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) u) v)
theorem negB (u:Rep j A x):Rep j (brNeg k k.Gal L A) (fun i=> -x i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) u)
theorem scaleB {c:k.K} {d:∀ i,(a i).K} (e:Rep j c d) (u:Rep j A x):
 Rep j (brSMul k k.Gal L c A) (fun i=>d i • x i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_Gal h)) l) e) u)
set_option maxHeartbeats 2000000 in
theorem mulB (u:Rep j A x) (v:Rep j B y) (f:IsHFinite L) (d:∀ i,Finite (b i)):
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
theorem addL (u:Rep j A x) (v:Rep j B y):Rep j (locAdd k (k.fin p) k.Gal L A B) (fun i=>x i+y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_fin h m)) (rep_Gal h)) l) u) v)
theorem negL (u:Rep j A x):Rep j (locNeg k (k.fin p) k.Gal L A) (fun i=> -x i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_fin h m)) (rep_Gal h)) l) u)
theorem coh (u:Rep j A x):Tr j (coherentCore k A)
 (fun i=>∀ (v:FinEmb (a i).K (q i)) g σ,IsInertia v g→x i v (g*σ)=x i v σ):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h m) l) u)
theorem ol (u:Rep j A x):Tr j (localCore k A)
 (fun r=>∀ (v:FinEmb (a r).K (q r)) (σ:(a r).K ≃ₐ[ℚ] (a r).K) i j,‖v (σ (x r v σ i j))‖≤1):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h m) l) u)
theorem ia {A:k.mat L L} {x:∀ i,Matrix (b i) (b i) (a i).K} (u:Rep j A x):
 Tr j (k.IntegralAt p A) (fun r=>∀ (v:FinEmb (a r).K (q r)) i j,‖v (x r i j)‖≤1):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h m) l) l) u)
end
theorem ram (h:Rep j k a) (m:Rep j p q):
 Tr j (k.Ram p) (fun i=>((q i).val:ℤ)∣NumberField.discr (a i).K):=by
 have u:=tr_readProp _ (fun r:Σ _:Root StationField,Nat.Primes=>(r.2.val:ℤ)∣NumberField.discr r.1.2.K) _ _ (model₂ h m)
 exact u
theorem whole {x:k.K} {d:∀ i,(a i).K} (h:Rep j k a) (u:Rep j x d):
 Tr j (Whole x) (fun i=>IsIntegral ℤ (d i)):=by
 have m:=models_push (Σ _:PUnit.{1},StationField) (fun r=>r.2.K) (K k) _ x _ d
   (models_push PUnit.{1} (fun _=>StationField) (fixed StationField) empty k _ a (models_empty (j:=j)) h) u
 have w:=tr_readProp _ (fun r=>IsIntegral ℤ r.2) _ _ m
 exact w
theorem getB (z:Params) (X Y:z.branch):
 ∃ j,∃ k:Sample→StationField,∃ l:Sample→Type,∃ A B:∀ i,Row (k i) (l i),
 Rep j z.k k∧Rep j z.L l∧Rep j X A∧Rep j Y B∧(∀ i,Finite (l i)):=by
 obtain ⟨s,_,_,g,p⟩:=pair_rep_hy z.k z.L
 have m:=rep_arr (rep_Gal g) (rep_mat g p p)
 obtain ⟨r,_,a⟩:=m.exists_rep X
 obtain ⟨v,_,b⟩:=(m.reidx r).exists_rep Y
 obtain ⟨q,_,w⟩:=reindex_of_eventually ((rep_finite ((p.reidx r).reidx v)).mp z.finite.out)
 exact ⟨_,_,_,_,_,((g.reidx r).reidx v).reidx q,((p.reidx r).reidx v).reidx q,(a.reidx v).reidx q,b.reidx q,w⟩
theorem getL (z:Params) (p:HPrime) (X Y Z:z.localMat p):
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
theorem okAt (p:HPrime) (A:z.branch):z.OkLocal (z.atPrime p A)↔∀ σ,z.k.IntegralAt p (A σ):=by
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
theorem mulAt (p:HPrime) (A B:z.branch):z.atPrime p (A*B)=z.atPrime p A*z.atPrime p B:=by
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
set_option synthInstance.maxSize 2048 in
theorem words (z:Plates true) :
    ∃ P:z.Passports,∀ s p m (A:z.localMat p),
      Plates.fliesCore z.k z.L P s p m m A ↔
        z.Flies s p m m A ∧ ∃ B,z.Flies s p m m B ∧ A * B = 1:=by
  obtain ⟨j,k,L,a,b⟩:=pair_rep_hy z.k z.L
  obtain ⟨c,_,hc⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
  obtain ⟨r,w,hw⟩:=(rep_passportsCore (a.reidx c) (b.reidx c)).exists_rep z.permit
  let d i:=hc (r i)
  have u:=(a.reidx c).reidx r
  have v:=(b.reidx c).reidx r
  let W (i):Book (k (c (r i))) (L (c (r i))) :=
    fun s p m _ A => w i s p m m A ∧ ∃ B,w i s p m m B ∧
      prod _ _ p (d i) A B = fun _ _ => 1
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
    (fun i => d (r' (y' i)))
  exact tr_and _ _ _ _ t' (j'.eq_iff (one.reidx y'))
end FlightRep
end OAI.NumberTheory.RankCircuits.Square
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Classical
variable (z:Station)
set_option synthInstance.maxSize 2048 in
def ReadyPilot (A:z.branch):Prop :=
  z.priceB A ≤ z.d.v ∧ (∀ σ,z.Full (A σ))
set_option synthInstance.maxSize 2048 in
def PilotMode (m:Mode):Prop :=
  |z.load m.shift| ≤ z.d.v
set_option synthInstance.maxSize 2048 in
lemma PilotMode.valid {z:Station} {m} (h:z.PilotMode m):z.Valid m:=by
  exact Scale.mod_iff.mpr ⟨1,by rw [pow_one]; exact h⟩
set_option synthInstance.maxSize 2048 in
lemma ReadyPilot.cheap {z:Station} {A} (h:z.ReadyPilot A):z.CheapB A:=by
  exact Scale.mod_iff.mpr ⟨1,by rw [pow_one,abs_of_nonneg (z.priceB_nonneg A)]; exact h.1⟩
section
set_option synthInstance.maxSize 2048 in
def pilot (s:Slot) (A:z.branch):(z.X s).Aut :=
  if h:z.Live s ∧ z.ReadyPilot A then ⟨z.br s A,z.br_full h.1 h.2.cheap h.2.2⟩ else 1
set_option synthInstance.maxSize 2048 in
theorem legal_readyPilot:Legal z.ReadyPilot:=by
  exact readyFamily z.toParams
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 500000 in
private theorem plotLiveP743 {I:Probe} {s:I → Slot} (h:Plot s) :
    Plot (fun i => z.Live (s i)):=by
  have hle {x:I → Hy ℝ} (hx:Plot x):Plot (fun i => x i ≤ z.slotCap) :=
    legal_truth.map (Lift.plot_map₂ (· ≤ ·) hx (legal_all z.slotCap).plot)
  have r:=Lift.plot_map Stamp.toBand h
  exact (legal_and.map (hle (Lift.plot_map Band.b r))).app
    ((legal_and.map (hle (Lift.plot_map Inv.inv (Lift.plot_map Band.a r)))).app (hle (Lift.plot_map Stamp.t h)))
set_option synthInstance.maxSize 2048 in
theorem legal_pilot:Legal z.pilot:=by
  unfold pilot
  refine legal_fun fun I s hs => plot_fun fun J r A hA => ?_
  have h:=hs.reindex r
  have hc:=(legal_and.map (plotLiveP743 z h)).app (z.legal_readyPilot.map hA)
  have ht:=(z.legal_br.map h).app hA
  have he:=HX.Obj.Iso.legal_one.map (z.legal_X.map h)
  refine plot_dite hc ?_ ?_
  · exact plot_fun fun _ u _ _ => ht.reindex u
  · exact plot_fun fun _ u _ _ => he.reindex u
set_option synthInstance.maxSize 2048 in
lemma pilot_hom {s:Slot} {A:z.branch} (hs:z.Live s) (hA:z.ReadyPilot A) :
    (z.pilot s A).hom = z.br s A:=by rw [pilot,dite_eq_left ⟨hs,hA⟩]
end
set_option synthInstance.maxSize 2048 in
def ReadyPilotY (s:Slot) (p:HPrime) (m:Mode) (A:z.localMat p):Prop :=
  z.Flies s p m m A ∧ ∃ B,z.Flies s p m m B ∧ A * B = 1
set_option synthInstance.maxSize 2048 in
private def checkWord (P:z.Passports) (s:Slot) (p:HPrime) (m n:Mode)
    (A:z.localMat p):Prop :=
  ({z.toPlates with printing:={z.printing with permit:=P}}:Plates true).Flies s p m n A
set_option synthInstance.maxSize 2048 in
theorem legal_readyPilotY:Legal z.ReadyPilotY:=by
  obtain ⟨P,h⟩:=FlightRep.words z.toPlates
  rw [show z.ReadyPilotY = (fun s p m A => checkWord z P s p m m A) by
        funext s p m A; exact propext (h s p m A).symm]
  refine legal_fun fun scopeI0 origI0 hypI0 => ?_
  refine plot_fun fun scopeI1 viaI1 origI1 hypI1 => ?_
  refine plot_fun fun scopeI2 viaI2 origI2 hypI2 => ?_
  refine plot_fun fun I viaI3 A hA => ?_
  let s:=fun i₀:I => origI0 (viaI1 (viaI2 (viaI3 i₀)))
  have hs:Plot s:=(((hypI0.reindex viaI1).reindex viaI2).reindex viaI3)
  let p:=fun i₀:I => origI1 (viaI2 (viaI3 i₀))
  have hp:Plot p:=((hypI1.reindex viaI2).reindex viaI3)
  let m:=fun i₀:I => origI2 (viaI3 i₀)
  have hm:Plot m:=(hypI2.reindex viaI3)
  unfold checkWord Plates.Flies Plates.fliesCore
  apply Transfer.Prog.plot_readProp
  repeat' first
    | assumption
    | exact (legal_all _).plot
    | apply Transfer.Prog.plot_push
set_option synthInstance.maxSize 2048 in
lemma fly_bijective_of_readyPilotY {s:Slot} {p:HPrime} {m:Mode} {A:z.localMat p}
    (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m) (hA:z.ReadyPilotY s p m A) :
    (z.fly s p m m A).Bijective:=by
  obtain ⟨ha,B,hb,e⟩:=hA
  refine Hom.Surjective.bijective ?_ le_rfl
  intro u y
  exact ⟨z.fly s p m m B y,by
    rw [← Hom.comp_apply,← z.fly_mul hs hp hm hm hm ha hb,e,z.fly_one hs hp hm,Hom.id_apply]⟩
set_option synthInstance.maxSize 2048 in
def pilotY (s:Slot) (p:HPrime) (m:Mode) (A:z.localMat p):(z.Y s p m).Aut :=
  if h:z.Live s ∧ z.Has p ∧ z.PilotMode m ∧ z.ReadyPilotY s p m A then
    ⟨z.fly s p m m A,z.fly_bijective_of_readyPilotY h.1 h.2.1 h.2.2.1.valid h.2.2.2⟩
  else 1
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 500000 in
private theorem plotModeP743 {I:Probe} {m:I → Mode} (h:Plot m) :
    Plot (fun i => z.PilotMode (m i)):=by
  have t:=Lift.plot_map Gauge.shift h
  have l:=Lift.plot_map₂ (· / ·) (Lift.plot_map (Int.cast:ℤ → ℝ) t)
    (legal_all (hnatCast z.n:Hy ℝ)).plot
  exact legal_truth.map (Lift.plot_map₂ (· ≤ ·) (NSA.legal_abs.map l) (legal_all z.d.v).plot)
set_option synthInstance.maxSize 2048 in
theorem legal_pilotY:Legal z.pilotY:=by
  unfold pilotY
  refine legal_fun fun scopeI0 origI0 hypI0 => ?_
  refine plot_fun fun scopeI1 viaI1 origI1 hypI1 => ?_
  refine plot_fun fun scopeI2 viaI2 origI2 hypI2 => ?_
  refine plot_fun fun I viaI3 A hA => ?_
  let s:=fun i₀:I => origI0 (viaI1 (viaI2 (viaI3 i₀)))
  have hs:Plot s:=(((hypI0.reindex viaI1).reindex viaI2).reindex viaI3)
  let p:=fun i₀:I => origI1 (viaI2 (viaI3 i₀))
  have hp:Plot p:=((hypI1.reindex viaI2).reindex viaI3)
  let m:=fun i₀:I => origI2 (viaI3 i₀)
  have hm:Plot m:=(hypI2.reindex viaI3)
  have hh:Plot (fun i => z.Has (p i)):=by
    have he:(fun i => z.Has (p i)) = (fun i => p i ∈ HFinset.pred z.primes) :=
      funext fun _ => propext HFinset.mem_pred.symm
    rw [he]
    exact legal_truth.map ((legal_ieval_const (HFinset.pred z.primes)).map hp)
  have hw:=(((z.legal_readyPilotY.map hs).app hp).app hm).app hA
  have hd:=(legal_and.map (plotModeP743 z hm)).app hw
  have hc:=(legal_and.map (plotLiveP743 z hs)).app ((legal_and.map hh).app hd)
  have ht:=((((z.legal_fly.map hs).app hp).app hm).app hm).app hA
  have he:=HX.Obj.Iso.legal_one.map (((z.legal_Y.map hs).app hp).app hm)
  refine plot_dite hc ?_ ?_
  · exact plot_fun fun _ u _ _ => ht.reindex u
  · exact plot_fun fun _ u _ _ => he.reindex u
set_option synthInstance.maxSize 2048 in
lemma pilotY_hom {s:Slot} {p:HPrime} {m:Mode} {A:z.localMat p}
    (hs:z.Live s) (hp:z.Has p) (hm:z.PilotMode m) (hA:z.ReadyPilotY s p m A) :
    (z.pilotY s p m A).hom = z.fly s p m m A:=by rw [pilotY,dite_eq_left ⟨hs,hp,hm,hA⟩]
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
