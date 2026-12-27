import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V029
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE27, AlmostLE → PL27, Much → PM27
namespace OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.RankCircuits.Lens.Stability
section
noncomputable section
namespace Square
open NSA HX Growth
variable (z:Station) {X:z.C.Obj}
/- Stability under vertical scalar multiplication at moderate price. -/
def ScalarStableFor (v:z.mat→HX.Hom X X) (g:Scale) (U:X.Sub):=
  ∀ c:z.k.K,g.Mod (z.price (z.scalar c))→HX.LeAt (Scale.eye g _) ((v (z.scalar c)).image U) U
/- Stable: split radially and stable under vertical scalars. -/
structure StableFor (P:RadialView X) (v:z.mat→HX.Hom X X)
    (g:Scale) (U:X.Sub):Prop where
  split:P.Split g U
  scalar:ScalarStableFor z v g U
section
/- Stability under vertical scalar multiplication at moderate price. -/
abbrev Station.ScalarStable (s:Slot):=ScalarStableFor z (z.ver s)
/- Stable: split radially and stable under vertical scalars. -/
abbrev Station.Stable (s:Slot):=StableFor z (z.rad s) (z.ver s)
end
variable {z} {Y:z.C.Obj}
variable {v:z.mat→HX.Hom X X} {w:z.mat→HX.Hom Y Y} {g h:Scale}
variable {U V:X.Sub} {T:Y.Sub}
namespace ScalarStableFor
theorem dot (s:ScalarStableFor z v g U)
    {c:z.k.K} (hc:g.Mod (z.price (z.scalar c)))
    {x:X.El (g.eye z.G)} (hx:(U).contains x):(U).contains (v (z.scalar c) x):=
  s c hc ((v _).mem_image_of_mem hx)
theorem mk (s:∀ c:z.k.K,g.Mod (z.price (z.scalar c))→
    ∀ x:X.El (g.eye z.G),(U).contains x→(U).contains (v (z.scalar c) x)):
    ScalarStableFor z v g U:=by
  intro c hc x hx
  obtain ⟨_,hu,rfl⟩:=Hom.mem_image.mp hx
  exact s c hc _ hu
theorem bot:ScalarStableFor z v g ⊥:=by
  intro c hc;rw [Hom.image_bot];exact .of_le le_rfl
theorem top:ScalarStableFor z v g ⊤:=
  fun _ _=>.of_le le_top
theorem weaken (s:ScalarStableFor z v g U) (e:h≤g):
    ScalarStableFor z v h U:=
  fun c m=>(s c (m.mono e)).weaken_eye e
theorem congr (s:ScalarStableFor z v g U) (e:HX.EqAt (Scale.eye g _) U V):
    ScalarStableFor z v g V:=
  mk fun _ hc _ hx=>e.1 (s.dot hc (e.2 hx))
theorem inf (s:ScalarStableFor z v g U) (t:ScalarStableFor z v g V):
    ScalarStableFor z v g (U ⊓ V):=by
  refine mk ?_
  intro c hc x;rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]
  exact fun hx=>⟨s.dot hc hx.1,t.dot hc hx.2⟩
theorem sup (s:ScalarStableFor z v g U) (t:ScalarStableFor z v g V):
    ScalarStableFor z v g (U ⊔ V):=by
  refine mk ?_
  intro c hc x;rw [Obj.Sub.mem_sup,Obj.Sub.mem_sup]
  rintro ⟨_,hx,_,hy,rfl⟩
  exact ⟨_,s.dot hc hx,_,t.dot hc hy,(Hom.apply_add ..).symm⟩
theorem image (s:ScalarStableFor z v g U) {f:HX.Hom X Y}
    (comm:∀ c:z.k.K,g.Mod (z.price (z.scalar c))→
      (w (z.scalar c)).comp f=f.comp (v (z.scalar c))):
    ScalarStableFor z w g (f.image U):=by
  refine mk ?_
  intro c hc x;rw [Hom.mem_image,Hom.mem_image]
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,s.dot hc hu,by simpa using Hom.congr (comm c hc).symm u⟩
theorem preimage (s:ScalarStableFor z w g T) {f:HX.Hom X Y}
    (comm:∀ c:z.k.K,g.Mod (z.price (z.scalar c))→
      (w (z.scalar c)).comp f=f.comp (v (z.scalar c))):
    ScalarStableFor z v g (f.preimage T):=by
  refine mk ?_
  intro c hc x
  rw [Hom.mem_preimage,Hom.mem_preimage,← Hom.comp_apply,← comm c hc,Hom.comp_apply]
  exact s.dot hc
theorem prod (s:ScalarStableFor z v g U) (t:ScalarStableFor z w g T):
    ScalarStableFor z (fun A=>(v A).prod (w A)) g (U.prod T):=by
  refine mk ?_
  intro c hc x;simp
  exact fun hx hy=>⟨s.dot hc hx,t.dot hc hy⟩
end ScalarStableFor
namespace StableFor
variable {P:RadialView X} {Q:RadialView Y}
theorem bot:StableFor z P v g ⊥:=⟨.bot,.bot⟩
theorem top:StableFor z P v g ⊤:=⟨.top,.top⟩
theorem weaken (s:StableFor z P v g U) (e:h≤g):StableFor z P v h U:=
  ⟨s.split.weaken e,s.scalar.weaken e⟩
theorem congr (s:StableFor z P v g U) (e:HX.EqAt (Scale.eye g _) U V):StableFor z P v g V:=
  ⟨s.split.congr e,s.scalar.congr e⟩
theorem inf (s:StableFor z P v g U) (t:StableFor z P v g V):
    StableFor z P v g (U ⊓ V):=
  ⟨s.split.inf t.split,s.scalar.inf t.scalar⟩
theorem sup (s:StableFor z P v g U) (t:StableFor z P v g V):
    StableFor z P v g (U ⊔ V):=
  ⟨s.split.sup t.split,s.scalar.sup t.scalar⟩
theorem prod (s:StableFor z P v g U) (t:StableFor z Q w g T):
    StableFor z (P.prod Q) (fun A=>(v A).prod (w A)) g (U.prod T):=
  ⟨s.split.prod t.split,s.scalar.prod t.scalar⟩
theorem image (s:StableFor z P v g U) {f:HX.Hom X Y}
    (radial:∀ x,(Q x).comp f=f.comp (P x))
    (comm:∀ c:z.k.K,g.Mod (z.price (z.scalar c))→
      (w (z.scalar c)).comp f=f.comp (v (z.scalar c))):
    StableFor z Q w g (f.image U):=
  ⟨s.split.image radial,s.scalar.image comm⟩
theorem preimage (s:StableFor z Q w g T) {f:HX.Hom X Y}
    (radial:∀ x,(Q x).comp f=f.comp (P x))
    (comm:∀ c:z.k.K,g.Mod (z.price (z.scalar c))→
      (w (z.scalar c)).comp f=f.comp (v (z.scalar c))):
    StableFor z P v g (f.preimage T):=
  ⟨s.split.preimage radial,s.scalar.preimage comm⟩
end StableFor
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Permit
section
noncomputable section
namespace Square
open NSA Growth
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF FlightRep
namespace FlightRep
variable (z:Params)
theorem addAt (p:HPrime) (A B:z.branch):z.atPrime p (A+B)=z.atPrime p A+z.atPrime p B:=by
 obtain ⟨j,_,_,_,_,g,l,u,v,_⟩:=getB z A B
 obtain ⟨r,_,m⟩:=(rep_std j Nat.Primes).exists_rep p
 have a:=g.reidx r
 have b:=l.reidx r
 have f:=rep_fin a m
 have t:=rep_arr (rep_Gal a) (rep_mat a b b)
 exact (rep_iconst f t (addB a b (u.reidx r) (v.reidx r))).unique
  (addL a b m (rep_iconst f t (u.reidx r)) (rep_iconst f t (v.reidx r)))
theorem negAt (p:HPrime) (A:z.branch):z.atPrime p (-A)= -z.atPrime p A:=by
 obtain ⟨j,_,_,_,_,g,l,u,_,_⟩:=getB z A A
 obtain ⟨r,_,m⟩:=(rep_std j Nat.Primes).exists_rep p
 have a:=g.reidx r
 have b:=l.reidx r
 have f:=rep_fin a m
 have t:=rep_arr (rep_Gal a) (rep_mat a b b)
 exact (rep_iconst f t (negB a b (u.reidx r))).unique (negL a b m (rep_iconst f t (u.reidx r)))
theorem zeroB:(0:z.branch)+0=0:=by
 obtain ⟨_,_,_,h,l⟩:=pair_rep_hy z.k z.L
 have e:=rep_iconst (rep_Gal h) (rep_mat h l l) (rep_matrixZero h l l)
 exact ((addB h l e e).eq_iff e).mpr (.of_forall fun _=>zero_add _)
theorem negBzero (p:HPrime) (A:z.localMat p): -A+A=0:=by
 obtain ⟨_,_,_,_,_,_,_,h,l,m,u,_,_,_⟩:=getL z p A A A
 have g:=rep_Gal h
 have t:=rep_mat h l l
 have e:=rep_iconst (rep_fin h m) (rep_arr g t) (rep_iconst g t (rep_matrixZero h l l))
 exact ((addL h l m (negL h l m u) u).eq_iff e).mpr (.of_forall fun _=>neg_add_cancel _)
end FlightRep
namespace Params
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF FlightRep
variable (z:Params)
theorem okLocal_atPrime {p A}:z.OkLocal (z.atPrime p A)↔
    ∀ σ,z.k.IntegralAt p (A σ):=okAt z p A
theorem okLocal_vertical {p A}:
    z.OkLocal (z.vertical p A)↔z.k.IntegralAt p A:=by
  rw [vertical,okLocal_atPrime]
  simp
theorem OK.integralAt {z A} (h:OK z A) (p):z.k.IntegralAt p A:=by
  obtain ⟨j,_,_,_,g,l,m⟩:=reps₃ z.k z.L p
  obtain ⟨r,_,u⟩:=(rep_mat g l l).exists_rep A
  have a:=g.reidx r
  have b:=l.reidx r
  apply (ia a b (m.reidx r) u).mpr
  filter_upwards [(rep_OK a b b u).mp h] with i e
  exact fun v i j=>finEmb_norm_le_one v ⟨_,e i j⟩
theorem OkB.okLocal {z A} (h:OkB z A) (p):z.OkLocal (z.atPrime p A):=
  (z.okLocal_atPrime).mpr (fun σ=>(h σ).integralAt p)
theorem coherent_vertical (p A):z.Coherent (z.vertical p A):=by
  obtain ⟨j,_,_,_,g,l,m⟩:=reps₃ z.k z.L p
  obtain ⟨r,_,u⟩:=(rep_mat g l l).exists_rep A
  have a:=g.reidx r
  have b:=l.reidx r
  have e:=rep_mat a b b
  have d:=rep_Gal a
  exact (coh a b (m.reidx r) (rep_iconst (rep_fin a (m.reidx r))
    (rep_arr d e) (rep_iconst d e u))).mpr (.of_forall fun _ _ _ _ _=>rfl)
theorem coherent_unram [PlaceAPI] {p} (h:¬ z.k.Ram p) (A:z.localMat p):
    z.Coherent A:=by
  obtain ⟨_,_,_,_,_,_,_,g,l,m,u,_,_,_⟩:=getL z p A A A
  apply (coh g l m u).mpr
  filter_upwards [(tr_not _ _ (ram g m)).mp h] with i e
  intro v t σ j
  rw [(PlaceAPI.unram_iff v).mp e t j,one_mul]
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF
theorem vertical_one (p):z.vertical p 1=1:=rfl
theorem vertical_zero (p):z.vertical p 0=0:=rfl
theorem vertical_add (p A B):
    z.vertical p (A+B)=z.vertical p A + z.vertical p B:=by rw [vertical,vert_add,addAt]
theorem vertical_neg (p A):z.vertical p (-A) = -z.vertical p A:=by rw [vertical,vert_neg,negAt]
theorem vertical_mul (p A B):
    z.vertical p (A*B)=z.vertical p A * z.vertical p B:=by rw [vertical,vert_mul,mulAt]
theorem atPrime_one (p):z.atPrime p 1=1:=rfl
theorem atPrime_zero (p):z.atPrime p 0=0:=rfl
theorem atPrime_add (p A B):
    z.atPrime p (A+B)=z.atPrime p A + z.atPrime p B:=addAt z p A B
theorem atPrime_neg (p A):z.atPrime p (-A) = -z.atPrime p A:=negAt z p A
theorem atPrime_mul (p A B):
    z.atPrime p (A*B)=z.atPrime p A * z.atPrime p B:=mulAt z p A B
theorem one_mulL {p} (A:z.localMat p):1*A=A:=by
  obtain ⟨_,_,L,_,X,_,_,g,l,m,u,_,_,d⟩:=getL z p A A A
  have t:=rep_Gal g
  have o:=rep_iconst (rep_fin g m) (rep_arr t (rep_mat g l l)) (rep_iconst t (rep_mat g l l) (rep_matrixOne g l))
  exact ((loc g l m o u z.finite.out d).eq_iff u).mpr
    (.of_forall fun i=>by letI:=d i;letI:=Fintype.ofFinite (L i);letI:DecidableEq (L i):=Classical.typeDecidableEq _;funext v σ;exact Matrix.one_mul (X i v σ))
theorem mul_oneL {p} (A:z.localMat p):A*1=A:=by
  obtain ⟨_,_,L,_,X,_,_,g,l,m,u,_,_,d⟩:=getL z p A A A
  have t:=rep_Gal g
  have o:=rep_iconst (rep_fin g m) (rep_arr t (rep_mat g l l)) (rep_iconst t (rep_mat g l l) (rep_matrixOne g l))
  exact ((loc g l m u o z.finite.out d).eq_iff u).mpr
    (.of_forall fun i=>by letI:=d i;letI:=Fintype.ofFinite (L i);letI:DecidableEq (L i):=Classical.typeDecidableEq _;funext v σ;exact Matrix.mul_one (X i v σ))
theorem scalar_commL {p} (x) (A:z.localMat p):
    z.vertical p (z.scalar x) * A=A * z.vertical p (z.scalar x):=by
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
theorem powComm {p} (e) (A:z.localMat p):
    z.vertical p (z.powMat p e) * A=A * z.vertical p (z.powMat p e):=
  z.scalar_commL _ _
end Params
namespace Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
theorem fliesV {p A} (h:z.k.IntegralAt p A) (s m):z.FliesV s p m m A:=
  z.flies_coherent ((z.okLocal_vertical).mpr h) (z.coherent_vertical ..) le_rfl le_rfl s
end Plates
section
open Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
theorem Params.OK.flies
    {z:Plates plain} [FlightPage z] {A} (h:z.OK A) (s p m):z.FliesV s p m m A:=
  z.fliesV (h.integralAt p) s m
end
namespace Plates
open Params Classical
variable {plain:Bool} (z:Plates plain) [FlightPage z]
theorem flies_pow (s p m) (e:(NSA.fixed Nat)):z.FliesV s p m m (z.powMat p e):=
  (z.ok_powMat p e).flies s p m
theorem fliesV_iff {s p m A}:
    z.FliesV s p m m A↔z.k.IntegralAt p A:=by
  refine ⟨fun h=>?_,fun h=>z.fliesV h _ _⟩
  have e:=z.flies_ok h
  rwa [sub_self,powMat_zero,vertical_one,one_mulL,okLocal_vertical] at e
theorem sub_refl (s p m):z.Sub s p m m:=
  z.sub_shape le_rfl le_rfl s p
theorem flies_to_sub {s p m n o A} (h:z.Sub s p n o) (j:z.Flies s p m n A):
    z.Flies s p m o A:=by
  rw [← z.one_mulL A];exact z.flies_mul h j
theorem flies_from_sub {s p m n o A} (h:z.Flies s p n o A) (j:z.Sub s p m n):
    z.Flies s p m o A:=by
  rw [← z.mul_oneL A];exact z.flies_mul h j
theorem Sub.trans {z:Plates plain} [FlightPage z] {s p m n o} (h:Sub z s p m n) (j:z.Sub s p n o):
    z.Sub s p m o:=
  z.flies_to_sub j h
theorem flies_twist_neg (s p m e):
    z.FliesV s p (m.twist e) m (z.powMat p (-e)):=by
  have h:=z.flies_twist s p (m.twist e) (-e)
  rwa [← Mode.twist_add,add_neg_cancel,Mode.twist_zero] at h
theorem twist_flies {s p m n A} (h:z.Flies s p m n A) (e):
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
theorem Sub.twist {z:Plates plain} [FlightPage z] {s p m n} (h:Sub z s p m n) (e):
    z.Sub s p (m.twist e) (n.twist e):=
  z.twist_flies h e
theorem fliesB_add {s p m n A B}
    (h:z.FliesB s p m n A) (j:z.FliesB s p m n B):
    z.FliesB s p m n (A+B):=by
  rw [FliesB,atPrime_add]
  exact z.flies_add h j
theorem fliesB_mul {s p m n o A B}
    (h:z.FliesB s p n o A) (j:z.FliesB s p m n B):
    z.FliesB s p m o (A*B):=by
  rw [FliesB,atPrime_mul]
  exact z.flies_mul h j
theorem fliesB_neg {s p m n A} (h:z.FliesB s p m n A):
    z.FliesB s p m n (-A):=by
  rw [FliesB,atPrime_neg]
  exact z.flies_neg h
theorem fliesV_add {s p m n A B}
    (h:z.FliesV s p m n A) (j:z.FliesV s p m n B):
    z.FliesV s p m n (A+B):=by
  rw [FliesV,vertical_add]
  exact z.flies_add h j
theorem fliesV_mul {s p m n o A B}
    (h:z.FliesV s p n o A) (j:z.FliesV s p m n B):
    z.FliesV s p m o (A*B):=by
  rw [FliesV,vertical_mul]
  exact z.flies_mul h j
theorem fliesV_neg {s p m n A} (h:z.FliesV s p m n A):
    z.FliesV s p m n (-A):=by
  rw [FliesV,vertical_neg]
  exact z.flies_neg h
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Other
section
noncomputable section
namespace Square.Station
open NSA
open scoped Classical
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NF
variable (z:Station) {p q:HPrime}
set_option maxHeartbeats 2400000 in
private theorem p29 (z:Params) (hne:p ≠ q) (e):z.k.IntegralAt q (z.powMat p e):=by
  obtain ⟨j,K,L,P,Q,g,l,a,b⟩:=reps₄ z.k z.L p q
  obtain ⟨r,E,u⟩:=(rep_std j ℤ).exists_rep e
  have k:=g.reidx r
  have m:=l.reidx r
  have w:Rep r.stage (z.k.primePow p e) (fun i=>((P (r i)).val:(K (r i)).K)^E i):=
    rep_read ((_ : ((_ : ((_ : PUnit.{1}) × StationField)) × Nat.Primes)) × ℤ)
     (fun t=>t.1.1.2.K) (fun t=>(t.1.2.val:t.1.1.2.K)^t.2) _ _ _ _
     (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty k) (a.reidx r)) u)
  apply (FlightRep.ia k m (b.reidx r) (rep_matrixSMul k m m w (rep_matrixOne k m))).mpr
  filter_upwards [(tr_not _ _ ((a.reidx r).eq_iff (b.reidx r))).mp hne] with t hne
  let p:=P (r t)
  let q:=Q (r t)
  have h:‖(p.val:Cp q)‖=1:=
    cp_norm_nat_unit.mpr <| fun hd=>Ne.symm hne (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hd))
  intro v i j
  by_cases hi:i=j
  · simp [hi];rw [show ‖((P (r t)).val:Cp (Q (r t)))‖=1 from h,one_zpow]
  · simp [hi]
theorem integralAt_powMat_other (hne:p ≠ q) (e):
    z.k.IntegralAt q (z.powMat p e):=by
  exact p29 z.toParams hne e
end Square.Station
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Setup
section
noncomputable section
namespace SQ
open Growth NSA Square
open scoped Classical
/- Data shared across setups. A ratio-prime trio. -/
structure Fixture (z:Station) where
  p₀:HPrime
  p₁:HPrime
  p₂:HPrime
  has₀:z.Has p₀
  has₁:z.Has p₁
  has₂:z.Has p₂
  ne₀:p₀ ≠ z.q
  ne₁:p₁ ≠ z.q
  ne₂:p₂ ≠ z.q
  ne₀₁:p₀ ≠ p₁
  ne₀₂:p₀ ≠ p₂
  ne₁₂:p₁ ≠ p₂
  num₀:Growth.Grow (2) (p₀.num) (1)
  num₁:Growth.Grow (2) (p₁.num) (1)
  num₂:Growth.Grow (2) (p₂.num) (1)
  small:Growth.Grow (2) (z.q.num) (1)
  ram (p:HPrime):z.k.Ram p→Growth.Grow (2) (p.num) (1)
  diff (p:HPrime):p ≠ z.q→Growth.Grow (2) (z.k.diff p) (1)
  effective:PNT.Effective
/- SQ setup.
* Ω strong invariance
* R remote frequency
* J global rigidity
* T global length
* W expansion width
* f transfer
* g sweep end precision
-/
structure Setup (z:Station) extends Fixture z where
  g:Scale
  f:Scale
  W:Scale
  T:Scale
  J:Scale
  R:Scale
  Ω:Scale
  gaps:⊥ < g∧g < f∧f < W∧W < T∧T < J∧J < R∧R < Ω∧Ω < z.u
  logR:g.Mod (hlog R.v)
  logn:g.Mod (hlog z.n)
  logdg:g.Mod (hlog z.k.dg)
  cover (p:HPrime):R.v≤p.num^2→p.num≤R.v^2→z.Has p
namespace Setup
variable {z:Station} (k:Setup z)
private theorem gap_v {a:Scale} (e:⊥ < a):Much 2 1 a.v:=by
  rwa [Scale.lt_def,Scale.v_bot] at e
theorem gaps_T:
    (PM27 (2) (1) (k.T.v))∧⊥ < k.T∧k.T < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v (((a.trans b).trans c).trans d),(((a.trans b).trans c).trans d),(((e.trans f).trans g).trans h)⟩
theorem gaps_f:
    (PM27 (2) (1) (k.f.v))∧⊥ < k.f∧k.f < k.T∧k.T < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v (a.trans b),(a.trans b),(c.trans d),(((e.trans f).trans g).trans h)⟩
theorem gaps_R:
    (PM27 (2) (1) (k.R.v))∧⊥ < k.T∧k.T < k.R∧k.R < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v (((((a.trans b).trans c).trans d).trans e).trans f),(((a.trans b).trans c).trans d),(e.trans f),(g.trans h)⟩
theorem gaps_g:
    (PM27 (2) (1) (k.g.v))∧⊥ < k.g∧k.g < k.f∧k.f < k.T∧k.T < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v a,a,b,(c.trans d),(((e.trans f).trans g).trans h)⟩
theorem gaps_W:
    (PM27 (2) (1) (k.W.v))∧⊥ < k.f∧k.f < k.W∧k.W < k.T∧k.T < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v ((a.trans b).trans c),(a.trans b),c,d,(((e.trans f).trans g).trans h)⟩
theorem gaps_J:
    (PM27 (2) (1) (k.J.v))∧⊥ < k.T∧k.T < k.J∧k.J < k.R∧k.R < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v ((((a.trans b).trans c).trans d).trans e),(((a.trans b).trans c).trans d),e,f,(g.trans h)⟩
theorem gaps_Ω:
    (PM27 (2) (1) (k.Ω.v))∧⊥ < k.T∧k.T < k.R∧k.R < k.Ω∧k.Ω < z.u:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=k.gaps
  exact ⟨gap_v ((((((a.trans b).trans c).trans d).trans e).trans f).trans g),(((a.trans b).trans c).trans d),(e.trans f),g,h⟩
end Setup
end SQ
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Geometry
section
noncomputable section
namespace SQ.Setup
open Growth NSA Square
open scoped Classical
variable {z:Station} (k:Setup z)
open NSA.ShelfModel NSA.Transfer NSA.Pin27
set_option maxHeartbeats 240000 in
private theorem ceil_le29 (x y:Hy ℝ) (h:x≤y) (k:0≤y):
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
    have hx:r i≤s i:=a
    have hy:0≤s i:=b
    exact (Nat.cast_le.mpr (Nat.ceil_mono hx)).trans (Nat.ceil_lt_add_one hy).le
def m:(NSA.fixed Nat):=Pin27.map (fun x:ℝ=>⌈x⌉₊) (k.T.v / k.W.v)
theorem m_bounds:
    k.T.v / k.W.v≤(k.m:(NSA.Hy ℝ))∧(k.m:(NSA.Hy ℝ))≤k.T.v / k.W.v + 1:=by
  have h:0≤k.T.v/k.W.v:=div_nonneg (zero_lt_two.trans_le k.T.two_le).le (zero_lt_two.trans_le k.W.two_le).le
  exact ceil_le29 _ _ le_rfl h
def span:(NSA.Hy ℝ):=k.m * k.W.v
theorem span_bounds:
    k.T.v≤k.span∧k.span≤k.T.v + k.W.v:=by
  unfold span
  have:0 < k.W.v:=zero_lt_two.trans_le k.W.two_le
  constructor
  · exact (div_le_iff₀ this).mp k.m_bounds.1
  · calc
      _≤(k.T.v / k.W.v + 1) * k.W.v:=
        mul_le_mul_of_nonneg_right k.m_bounds.2 this.le
      _=_:=by rw [add_mul,div_mul_cancel₀ _ this.ne',one_mul]
def band:HB:=
  HB.mk k.R.v (k.R.v + k.R.v/k.J.v) (zero_lt_two.trans_le k.R.two_le)
    (lt_add_of_pos_right _ (div_pos (zero_lt_two.trans_le k.R.two_le) (zero_lt_two.trans_le k.J.two_le)))
theorem band_a:k.band.a=k.R.v:=HB.a_mk ..
theorem band_b:k.band.b=k.R.v+k.R.v/k.J.v:=HB.b_mk ..
open NSA.Pin27 NSA.ShelfModel NSA.Transfer
private theorem hb_bounds (I:HB):
    1-I.a/I.b≤I.ell∧I.ell≤I.b/I.a - 1:=by
  obtain ⟨j,r,h⟩:=exists_rep_hy I
  have u:=mapRep Band.a h
  have v:=mapRep Band.b h
  have w:=mapRep Band.ell h
  have o:=rep_std j (1:ℝ)
  constructor
  · apply (predRep₂ (·≤·) (mapRep₂ (· - ·) o (mapRep₂ (· / ·) u v)) w).mpr
    exact .of_forall fun i=>by
      have e:=div_pos (r i).pos' (r i).pos
      simpa only [Band.ell,inv_div] using Real.one_sub_inv_le_log_of_pos e
  · apply (predRep₂ (·≤·) w (mapRep₂ (· - ·) (mapRep₂ (· / ·) v u) o)).mpr
    exact .of_forall fun i=>Real.log_le_sub_one_of_pos (div_pos (r i).pos' (r i).pos)
theorem band_ell:
    1/(2*k.J.v)≤k.band.ell∧k.band.ell≤1/k.J.v:=by
  have h:=hb_bounds k.band
  rw [band_a,band_b] at h
  have hJ:1≤k.J.v:=one_le_two.trans k.J.two_le
  have hR:0 < k.R.v:=zero_lt_two.trans_le k.R.two_le
  have jp:0 < k.J.v:=zero_lt_two.trans_le k.J.two_le
  constructor
  · refine le_trans ?_ h.1
    rw [show 1-k.R.v/(k.R.v+k.R.v/k.J.v)=1/(k.J.v+1) by field_simp;ring]
    gcongr <;> linarith only [hJ]
  · refine le_trans h.2 (le_of_eq ?_)
    field_simp
    ring
/- Global slot,short relative width ≍1/J at remote frequency R. -/
def B:Slot:=Slot.mk k.band (k.span/k.band.ell)
  (div_pos ((zero_lt_two.trans_le k.T.two_le).trans_le k.span_bounds.1) k.band.ell_pos)
  (by
    rw [band_b,band_a,two_mul]
    exact add_le_add_right (div_le_self (zero_lt_two.trans_le k.R.two_le).le
      (one_le_two.trans k.J.two_le)) _)
theorem B_I:k.B.I=k.band:=Slot.I_mk ..
theorem B_t:k.B.t=k.span/k.band.ell:=Slot.t_mk ..
theorem B_a:k.B.I.a=k.R.v:=by rw [B_I,band_a]
theorem B_b:k.B.I.b=k.R.v + k.R.v/k.J.v:=by rw [B_I,band_b]
theorem B_ell:k.B.I.ell=k.band.ell:=by rw [B_I]
theorem B_mu:k.B.mu=k.span:=by
  unfold Slot.mu Slot.ell
  rw [B_t,B_I,div_mul_cancel₀ _ k.band.ell_pos.ne']
private theorem hb_mod {g:Scale} {u v:Hy ℝ} (h:0≤u) (e:u≤v) (m:g.Mod v):g.Mod u:=
  (Grow.of_abs_le (by rw [abs_of_nonneg h];exact e.trans (le_abs_self _))).trans m
set_option maxHeartbeats 400000 in
private theorem geom_good {s:Slot} {J R T W:Scale} {x:Hy ℝ}
    (a:s.a=R.v) (e:1/(2*J.v)≤s.ell∧s.ell≤1/J.v)
    (t:s.t=x/s.ell) (b:T.v≤x∧x≤T.v+W.v)
    (u:W < T) (v:T < R) (j:J < R):s.Good R:=by
  have mr:R.Mod R.v:=Scale.le_def.mp le_rfl
  have mj:R.Mod J.v:=Scale.le_def.mp j.le
  have mx:R.Mod x:=hb_mod ((zero_lt_two.trans_le T.two_le).le.trans b.1)
    b.2 ((Scale.le_def.mp v.le:R.Mod T.v).add (Scale.le_def.mp (u.trans v).le))
  have mi {y:Hy ℝ} (h:1≤y):R.Mod y⁻¹:=
    hb_mod (inv_nonneg.mpr (zero_le_one.trans h)) (inv_le_one_of_one_le₀ h) R.mod_one
  have ep:0 < s.ell:=s.I.ell_pos
  have me:R.Mod s.ell:=hb_mod ep.le
    (e.2.trans (div_le_self zero_le_one (one_le_two.trans J.two_le))) R.mod_one
  have ei:R.Mod s.ell⁻¹:=by
    have h:=one_div_le_one_div_of_le (div_pos zero_lt_one (mul_pos zero_lt_two (zero_lt_two.trans_le J.two_le))) e.1
    rw [one_div_one_div,one_div] at h
    rw [two_mul] at h
    exact hb_mod (inv_nonneg.mpr ep.le) h (mj.add mj)
  unfold Slot.Good Slot.Mod
  rw [a,t,div_eq_mul_inv,mul_inv,inv_inv]
  exact ⟨⟨mr,mi (one_le_two.trans R.two_le),mx.mul ei⟩,
    (mi ((one_le_two.trans T.two_le).trans b.1)).mul me,ei⟩
theorem good_B:k.B.Good k.R:=by
  exact geom_good k.B_a (by rw [Slot.ell,B_ell];exact k.band_ell)
    (by rw [Slot.ell,B_ell];exact k.B_t) k.span_bounds
    k.gaps_W.2.2.2.1 k.gaps_R.2.2.1 k.gaps_J.2.2.2.1
theorem live_B:z.Live k.B:=by
  have m:=k.good_B.1
  have r:=k.gaps_R.2.2.2.le
  exact z.live ⟨m.1.mono r,m.2.1.mono r,m.2.2.mono r⟩
def Remote (p:HPrime):Prop:=
  k.R.v≤p.num^2∧p.num≤k.R.v^2
variable {p:HPrime}
theorem remote_bounds:k.Remote p→k.R.v≤p.num^2∧p.num≤k.R.v^2:=
  id
def remote:HFinset hPrimes:=
  HFinset.filter (Pin27.fixedArrow (Pin27.map
    (fun (r:ℝ) (p:Nat.Primes)=>r≤(p.val:ℝ)^2∧p.val≤r^2) k.R.v)) z.primes
variable {k}
theorem Remote.has (h:k.Remote p):z.Has p:=k.cover p h.1 h.2
private theorem fixArr29 {R S:Type} {j:Stage} {f:Hy (R→S)} {F:Sample→R→S} (h:Rep j f F):
    Rep j (Pin27.fixedArrow f) F:=by
  have a {X Y:NSA.Obj} {x:X} (e:X=Y) (w:Rep j x F):Rep j (e ▸ x:Y) F:=by cases e;exact w
  exact a (Pin27.fixedArrEq R S).symm h
theorem mem_remote:p ∈ k.remote↔k.Remote p:=by
  have:p ∈ k.remote↔z.Has p∧k.Remote p:=by
    unfold remote
    rw [HFinset.mem_filter]
    refine and_congr_right fun _=>?_
    obtain ⟨j,R,P,h,u⟩:=pair_rep_hy k.R.v p
    have a:=mapRep (fun (r:ℝ) (p:Nat.Primes)=>r≤(p.val:ℝ)^2∧p.val≤r^2) h
    have b:=mapRep (Nat.cast:ℕ→ℝ) (mapRep (fun p:Nat.Primes=>p.val) u)
    have d:=rep_std j (2:ℕ)
    have w:=rep_truth (rep_ieval (rep_std j Nat.Primes) (rep_std j Prop) (fixArr29 a) u)
    exact w.trans (tr_and _ _ _ _ (predRep₂ (·≤·) h (mapRep₂ (fun (x:ℝ) (n:ℕ)=>x^n) b d))
     (predRep₂ (·≤·) b (mapRep₂ (fun (x:ℝ) (n:ℕ)=>x^n) h d))).symm
  rw [this,and_iff_right_of_imp Remote.has]
theorem Remote.not_small (h:k.Remote p):¬ Growth.Grow (2) (p.num) (1):=by
  intro b
  have u:=b.pow 2
  rw [one_pow] at u
  apply k.gaps_R.1
  exact (Grow.of_abs_le (by
    rw [abs_of_nonneg (zero_lt_two.trans_le k.R.two_le).le]
    exact h.1.trans (le_abs_self _))).trans u
theorem Remote.unram (h:k.Remote p):¬ z.k.Ram p:=
  fun hr=>h.not_small (k.ram p hr)
private theorem remote_log {x y:Hy ℝ} (p:0 < x) (q:x≤y^2):
    hlog x≤2 * hlog y:=by
  obtain ⟨j,a,b,h,k⟩:=pair_rep_hy x y
  have r:=mapRep₂ (fun (u:ℝ) (n:ℕ)=>u^n) k (rep_std j (2:ℕ))
  have v:=(predRep₂ (·≤·) h r).mp q
  apply (predRep₂ (·≤·) (mapRep Real.log h)
    (mapRep₂ (· * ·) (rep_std j (2:ℝ)) (mapRep Real.log k))).mpr
  filter_upwards [(predRep₂ (· < ·) (rep_std j (0:ℝ)) h).mp p,v] with i d e
  have u:Real.log (a i)≤Real.log (b i ^ 2):=Real.log_le_log d e
  simpa only [Real.log_pow,Nat.cast_ofNat] using u
theorem Remote.log (h:k.Remote p):p.log≤2 * hlog k.R.v:=by
  exact remote_log p.num_pos h.2
variable (k)
private theorem card_bound (s:Finset Nat.Primes) {x:ℝ} (hx:0≤x)
    (h:∀ p ∈ s,(p.val:ℝ)≤x):
    (s.card:ℝ)≤x + 1:=by
  have b:s.card≤(Finset.range (⌊x⌋₊+1)).card:=
    Finset.card_le_card_of_injOn Subtype.val
      (fun p hp=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h p hp))))
      Subtype.val_injective.injOn
  rw [Finset.card_range] at b
  have b':(s.card:ℝ)≤(⌊x⌋₊:ℝ) + 1:=by exact_mod_cast b
  exact le_trans b' (by gcongr;exact Nat.floor_le hx)
theorem prime_count_bound (s:HFinset hPrimes) {x:(NSA.Hy ℝ)} (hx:0≤x)
    (h:∀ p ∈ s,HPrime.num p≤x):
    (HFinset.card s:(NSA.Hy ℝ))≤x + 1:=by
  obtain ⟨j,X,g⟩:=exists_rep_hy x
  obtain ⟨r,S,u⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep s
  have b:=g.reidx r
  have f:=rep_std r.stage Nat.Primes
  have a:=(tr_all _ _ (fun p:HPrime=>p ∈ s→p.num≤x)
    (fun i (p:Nat.Primes)=>p ∈ S i→(p.val:ℝ)≤X (r i)) f (fun _ t _ l=>
      tr_arrow _ _ _ _ (HFinset.rep_mem (f.reidx t) (u.reidx t) l)
        (predRep₂ (·≤·) (mapRep (Nat.cast:ℕ→ℝ) (mapRep (fun p:Nat.Primes=>p.val) l)) (b.reidx t)))).mp h
  apply (predRep₂ (·≤·) (mapRep (Nat.cast:ℕ→ℝ) (HFinset.rep_card f u))
    (mapRep₂ (· + ·) b (rep_std r.stage (1:ℝ)))).mpr
  filter_upwards [(predRep₂ (·≤·) (rep_std _ (0:ℝ)) b).mp hx,a] with i l h
  exact card_bound _ l h
theorem remote_card:
    (HFinset.card k.remote:(NSA.Hy ℝ))≤k.R.v^2 + 1:=by
  have h:∀ p ∈ k.remote,HPrime.num p≤k.R.v^2:=fun _ hp=>(mem_remote.mp hp).2
  exact prime_count_bound _ (sq_nonneg _) h
instance:k.R.Light k.remote:=by
  have n:0≤(HFinset.card k.remote:(NSA.Hy ℝ)):=by
    rw [← show hnatCast 0=(0:Hy ℝ) from hnatCast_zero,hnatCast_le]
    exact zero_le
  constructor
  exact hb_mod n k.remote_card (((show k.R.Mod k.R.v from Scale.le_def.mp le_rfl).pow 2).add k.R.mod_one)
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Routing
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
section
variable {plain:Bool} (z:Plates plain) [SectionPage z]
theorem vx_descent {x y A} (h:z.Pass x y A):
    Descends (z.V x) (z.V y) (z.track A):=
  (z.vx_desc h).choose
theorem vx_view {x y A} (h:z.Pass x y A) {s} {a:z.C.Pin s z.w} (ha:((z.V x).num).contains a):
    z.vx x y A ((z.V x).view a ha) =
      (z.V y).view (z.C.act (z.track A) a) ((z.vx_descent h).num ha):=by
  rw [(z.vx_desc h).choose_spec,Descends.hom_view]
theorem vx_one {x} (hx:z.Width x):z.vx x x 1=Hom.id _:=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view hx.diag,Hom.id_apply,Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _
theorem vx_mul {x y w A B} (h:z.Pass y w A) (j:z.Pass x y B):
    z.vx x w (A*B)=(z.vx y w A).comp (z.vx x y B):=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view (h.mul j),Hom.comp_apply,z.vx_view j,z.vx_view h,Obj.view_eq,
    z.track_mul h.ok j.ok,act_comp,sub_self]
  exact Zone.zero_mem _
theorem vx_add {x y A B} (h:z.Pass x y A) (j:z.Pass x y B):
    z.vx x y (A+B)=z.vx x y A + z.vx x y B:=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view (h.add j),Hom.add_apply,z.vx_view h,z.vx_view j,Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok,act_add_map,sub_self]
  exact Zone.zero_mem _
theorem vx_neg {x y A} (h:z.Pass x y A):
    z.vx x y (-A) = -(z.vx x y A):=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view h.neg,Hom.neg_apply,z.vx_view h,Obj.neg_view,
    Obj.view_eq,z.track_neg h.ok,act_neg_map,sub_self]
  exact Zone.zero_mem _
theorem vx_zero {x y} (h:z.Pass x y 0):
    z.vx x y 0=0:=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vx_view h,Hom.zero_apply,Obj.view_eq_zero,z.track_zero,act_zero_map]
  exact Zone.zero_mem _
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Pin27
private theorem pair_values (s t:Slot):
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
private theorem two_cases (i:fixed Bool):i=std false∨i=std true:=by
  obtain ⟨j,r,h⟩:=exists_rep_hy i
  apply (tr_or _ _ _ _ (h.eq_iff (rep_std j false)) (h.eq_iff (rep_std j true))).mpr
  exact Filter.Eventually.of_forall fun k=>by cases r k <;> simp
private theorem bool_empty (x:fixed Bool):x ∉ (∅:HFinset (fixed Bool)):=by
  intro e
  have h:Legal (fun _:fixed Bool=>(1:(⊥:Scale).R)):=
    legal_fun fun _ _ _=>(legal_all _).plot
  have i:=Scale.single_le_sumOn (s:=∅) h (fun _ _=>zero_le_one) e
  rw [Scale.sumOn_empty h] at i
  exact zero_lt_one.not_ge i
private theorem pair_set:
    HFinset.univ (fixed Bool)=insert (std false) (insert (std true) ∅)∧
    std false ∉ insert (std true) (∅:HFinset (fixed Bool))∧
    std true ∉ (∅:HFinset (fixed Bool)):=by
  refine ⟨?_,by simp [bool_empty],bool_empty _⟩
  apply HFinset.ext
  intro i
  rcases two_cases i with rfl|rfl <;> simp
private theorem leg_mu29 {I:NSA.Obj.{0}} {s:I→Slot} (leg:Legal s):
    Legal (fun i=>(s i).mu):=by
  refine legal_fun fun _ _ x=>?_
  have k:=leg.map x
  exact Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t k)
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand k))
private theorem bounded_by29 (z:Params) {g:Scale} (u:Much g.v 1 z.bar):g≤z.G:=by
  have k:Grow g.v g.v 1:=Scale.le_def.mp (le_refl g)
  have m:g≤z.r:=Scale.le_def.mpr
    ((Grow.of_abs_le (k.trans_much u).abs_lt.le).trans z.on_r.2)
  exact m.trans (z.on_h.2.le.trans z.on_G.2.1.le)
private theorem width_mod29 (u:Params) {x:Hy ℝ} (h:u.Width x):u.G.Mod x:=
  h.2.mono (bounded_by29 u u.gaps_d.2)
theorem v_mono {x y} (hx:z.Width x) (hy:z.Width y) (h:PL27 (z.G.v) (x) (y)):
    z.v x≤z.v y:=by
  rcases le_total x y with i|i
  · intro s a ha
    simpa only [z.track_one,act_id] using (z.vx_descent (hx.pass hy (AlmostLE.of_le i))).num ha
  have r:z.v y≤z.v x:=by
    intro s a ha
    simpa only [z.track_one,act_id] using (z.vx_descent (hy.pass hx (AlmostLE.of_le i))).num ha
  apply le_of_eq;symm
  refine Zone.eq_of_le_of_dim_ge r ?_
  rw [← sub_le_sub_iff_right z.den.dim]
  change (z.V x).dim≤(z.V y).dim
  rw [z.dim_V_mass hx,z.dim_V_mass hy]
  exact mul_le_mul_of_nonneg_left ((Scale.res_le_iff (width_mod29 z.toParams hx) (width_mod29 z.toParams hy)).mpr h) z.unit_nonneg
theorem v_eq {x y} (hx:z.Width x) (hy:z.Width y) (h:PE27 (z.G.v) (x) (y)):
    z.v x=z.v y:=
  le_antisymm (z.v_mono hx hy (AlmostEq.le h)) (z.v_mono hy hx (AlmostEq.le (AlmostEq.symm h)))
theorem vx_inc_inj {x y} (h:z.Pass x y 1):(z.vx x y 1).Injective:=by
  intro _ a b e
  induction a using Obj.El.ind;induction b using Obj.El.ind
  rw [z.vx_view h,z.vx_view h,Obj.view_eq,z.track_one,act_id,act_id] at e
  exact Obj.view_eq.mpr e
variable {p:HPrime} (hp:z.Has p)
include hp
theorem vy₂_descent {x y A} (h:z.Pass x y A):
    Descends (z.V₂ x p) (z.V₂ y p) (z.track A):=
  (z.vy₂_desc hp h).choose
theorem vy₂_view {x y A} (h:z.Pass x y A) {s} {a:z.H.Pin s z.w} (ha:((z.V₂ x p).num).contains a):
    z.vy₂ p x y A ((z.V₂ x p).view a ha) =
      (z.V₂ y p).view (z.H.act (z.track A) a) ((z.vy₂_descent hp h).num ha):=by
  rw [(z.vy₂_desc hp h).choose_spec,Descends.hom_view]
theorem vy₂_one {x} (hx:z.Width x):z.vy₂ p x x 1=Hom.id _:=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vy₂_view hp hx.diag,Hom.id_apply,Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _
theorem vy₂_mul {x y w A B} (h:z.Pass y w A) (j:z.Pass x y B):
    z.vy₂ p x w (A*B)=(z.vy₂ p y w A).comp (z.vy₂ p x y B):=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vy₂_view hp (h.mul j),Hom.comp_apply,z.vy₂_view hp j,z.vy₂_view hp h,Obj.view_eq,
    z.track_mul h.ok j.ok,act_comp,sub_self]
  exact Zone.zero_mem _
theorem vy₂_add {x y A B} (h:z.Pass x y A) (j:z.Pass x y B):
    z.vy₂ p x y (A+B)=z.vy₂ p x y A + z.vy₂ p x y B:=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vy₂_view hp (h.add j),Hom.add_apply,z.vy₂_view hp h,z.vy₂_view hp j,Obj.add_view,
    Obj.view_eq,z.track_add h.ok j.ok,act_add_map,sub_self]
  exact Zone.zero_mem _
theorem vy₂_neg {x y A} (h:z.Pass x y A):
    z.vy₂ p x y (-A) = -(z.vy₂ p x y A):=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vy₂_view hp h.neg,Hom.neg_apply,z.vy₂_view hp h,Obj.neg_view,
    Obj.view_eq,z.track_neg h.ok,act_neg_map,sub_self]
  exact Zone.zero_mem _
theorem vy₂_zero {x y} (h:z.Pass x y 0):
    z.vy₂ p x y 0=0:=by
  apply Hom.ext;intro a;induction a using Obj.El.ind
  rw [z.vy₂_view hp h,Hom.zero_apply,Obj.view_eq_zero,z.track_zero,act_zero_map]
  exact Zone.zero_mem _
end
variable (z:Plates true) [SectionPage z]
theorem dim_v_mass {x} (h:z.Width x):
    (z.v x).dim=z.unit * z.G.res x:=
  (Zone.dim_obj _).symm.trans (z.dim_V_mass h)
theorem vx_wire {x y A} (h:z.Pass x y A):
    ∃ e:(z.v x).image (z.track A)≤(z.v y),
      z.vx x y A=(z.v x).map (z.v y) (z.track A) e:=
  ⟨(z.vx_descent h).num_image,(z.vx_desc h).choose_spec⟩
theorem vx_val {x y A} (h:z.Pass x y A)
    {s} (a:(z.v x).obj.El s):
    (z.v y).val (z.vx x y A a)=z.C.act (z.track A) ((z.v x).val a):=by
  obtain ⟨_,eq⟩:=z.vx_wire h
  rw [eq];exact Zone.val_map ..
variable {p:HPrime} (hp:z.Has p)
include hp
theorem vy₂_wire {x y A} (h:z.Pass x y A):
    ∃ e:(z.red₂ p (z.v x)).image (z.track A)≤(z.red₂ p (z.v y)),
      z.vy₂ p x y A=(z.red₂ p (z.v x)).map (z.red₂ p (z.v y)) (z.track A) e:=
  ⟨(z.vy₂_descent hp h).num_image,(z.vy₂_desc hp h).choose_spec⟩
theorem vy₂_val {x y A} (h:z.Pass x y A)
    {s} (a:(z.red₂ p (z.v x)).obj.El s):
    (z.red₂ p (z.v y)).val (z.vy₂ p x y A a)=z.H.act (z.track A) ((z.red₂ p (z.v x)).val a):=by
  obtain ⟨_,eq⟩:=z.vy₂_wire hp h
  rw [eq];exact Zone.val_map ..
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Eval
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
variable [ColdPage z]
theorem ev_small {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (x) (s.mu)):
    z.ev s x=z.vx x s.mu 1:=by
  have e:=z.ev_vx hs (hx.pass hs.mu h)
  rw [z.ev_self hs,z.ver_one hs,Hom.id_comp,Hom.id_comp] at e
  exact e.symm
theorem ev_inj_small [SectionPage z] {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (x) (s.mu)):
    (z.ev s x).Injective:=by
  rw [z.ev_small hs hx h]
  exact z.vx_inc_inj (hx.pass hs.mu h)
theorem ev_large {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (s.mu) (x)):
    (z.ev s x).comp (z.vx s.mu x 1)=Hom.id _:=by
  rw [z.ev_vx hs (hs.mu.pass hx h),z.ver_one hs,Hom.id_comp]
  exact z.ev_self hs
theorem ev_surj_large {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.sharp.v) (s.mu) (x)):
    (z.ev s x).Surjective:=by
  intro _ a
  exact ⟨_,by simpa using Hom.congr (z.ev_large hs hx h) a⟩
theorem res_eq {s t} (hs:z.Live s) (ht:t≤s):
    z.res s t=z.ev t s.mu:=by
  rw [← z.res_ev hs ht hs.mu,z.ev_self hs,Hom.comp_id]
theorem res_self {s} (hs:z.Live s):z.res s s=Hom.id _:=
  (z.res_eq hs le_rfl).trans (z.ev_self hs)
theorem res_comp {s t u} (hs:z.Live s) (ht:t≤s) (hu:u≤t):
    (z.res t u).comp (z.res s t)=z.res s u:=by
  rw [z.res_eq hs ht,z.res_eq hs (hu.trans ht)]
  exact z.res_ev (hs.mono ht) hu hs.mu
theorem res_surj {s t} (hs:z.Live s) (ht:t≤s):(z.res s t).Surjective:=by
  intro _ a
  have e:=z.res_ev hs ht (hs.mono ht).mu
  rw [z.ev_self (hs.mono ht)] at e
  exact ⟨_,by simpa using Hom.congr e a⟩
variable [SectionPage z]
omit [ColdPage z] in
theorem dim_X_mass {s} (hs:z.Live s):(z.X s).dim=z.unit * z.G.res s.mu:=
  z.dim_V_mass hs.mu
section
variable {x} {I:NSA.Obj.{0}} [z.G.Small I] {s:I→Slot}
variable (hx:z.Width x) (leg:Legal s) (hs:∀ i,z.Live (s i))
variable (apart:∀ i j,i ≠ j→(s i).Apart (s j))
include hx leg hs apart
theorem ev_pi_inj (h:z.G.res x≤Scale.sum (fun i=>z.G.res (s i).mu)):
    (Hom.pi (fun i=>z.ev (s i) x)).Injective:=by
  rw [Hom.injective_iff_dim_le_rank,Hom.rank,z.ev_pi_dim_mass hx leg hs apart,
    z.dim_V_mass hx,min_eq_left h]
theorem ev_pi_surj (h:Scale.sum (fun i=>z.G.res (s i).mu)≤z.G.res x):
    (Hom.pi (fun i=>z.ev (s i) x)).Surjective:=by
  rw [Hom.surjective_iff_dim_le_rank,Hom.rank,z.ev_pi_dim_mass hx leg hs apart,
    min_eq_right h,HX.Obj.dim_pi (fun i=>z.X (s i)) (legal_fun fun _ _ h=>z.legal_X.map (leg.map h))]
  rw [← Scale.sum_mul (G:=z.G) (I:=I)]
  · exact le_of_eq (congrArg Scale.sum (funext (fun i=>z.dim_X_mass (hs i))))
  exact Scale.legal_res_of_mod (leg_mu29 leg) (fun i=>width_mod29 z.toParams (hs i).mu)
end
omit [SectionPage z] in
theorem ev_pair_dim_mass {s t x} (hs:z.Live s) (ht:z.Live t)
    (hx:z.Width x) (apart:s.Apart t):
    ((z.ev s x).pair (z.ev t x)).rank =
      z.unit * min (z.G.res x) (z.G.res s.mu + z.G.res t.mu):=by
  let F (i:fixed Bool):Slot:=Pin27.map₃ (fun (i:Bool) t s=>if i then t else s) i t s
  obtain ⟨leg,hs',ht'⟩:=pair_values s t
  change F (std false)=s at hs'
  change F (std true)=t at ht'
  have cases':=two_cases
  have live (i):z.Live (F i):=by
    rcases cases' i with rfl|rfl
    · rwa [hs']
    · rwa [ht']
  have ap (i j) (h:i ≠ j):(F i).Apart (F j):=by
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
theorem ev_pair_inj {s t x} (hs:z.Live s) (ht:z.Live t)
    (hx:z.Width x) (apart:s.Apart t)
    (h:PL27 (z.G.v) (x) (s.mu + t.mu)):
    ((z.ev s x).pair (z.ev t x)).Injective:=by
  rw [Hom.injective_iff_dim_le_rank,z.ev_pair_dim_mass hs ht hx apart,z.dim_V_mass hx]
  have e:=(Scale.res_le_iff (width_mod29 z.toParams hx) ((width_mod29 z.toParams hs.mu).add (width_mod29 z.toParams ht.mu))).mpr h
  rw [Scale.res_add (width_mod29 z.toParams hs.mu) (width_mod29 z.toParams ht.mu)] at e
  exact mul_le_mul_of_nonneg_left (le_min le_rfl e) z.unit_nonneg
theorem ev_pair_surj {s t x} (hs:z.Live s) (ht:z.Live t)
    (hx:z.Width x) (apart:s.Apart t)
    (h:PL27 (z.G.v) (s.mu + t.mu) (x)):
    ((z.ev s x).pair (z.ev t x)).Surjective:=by
  rw [Hom.surjective_iff_dim_le_rank,z.ev_pair_dim_mass hs ht hx apart,
    HX.Obj.dim_prod,z.dim_X_mass hs,z.dim_X_mass ht]
  rw [← mul_add]
  have e:=(Scale.res_le_iff ((width_mod29 z.toParams hs.mu).add (width_mod29 z.toParams ht.mu)) (width_mod29 z.toParams hx)).mpr h
  rw [Scale.res_add (width_mod29 z.toParams hs.mu) (width_mod29 z.toParams ht.mu)] at e
  exact mul_le_mul_of_nonneg_left (le_min e le_rfl) z.unit_nonneg
theorem ev_inj {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.G.v) (x) (s.mu)):
    (z.ev s x).Injective:=by
  rcases le_total x s.mu with g|g
  · exact z.ev_inj_small hs hx (AlmostLE.of_le g)
  refine ((z.ev_surj_large hs hx (AlmostLE.of_le g)).bijective ?_).1
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left ((Scale.res_le_iff (width_mod29 z.toParams hx) (width_mod29 z.toParams hs.mu)).mpr h) z.unit_nonneg
theorem ev_surj {s x} (hs:z.Live s) (hx:z.Width x) (h:PL27 (z.G.v) (s.mu) (x)):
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
-- Unit OAI.NumberTheory.EllipticRank.Down.SlotCode
section
noncomputable section
section
open NSA Growth
private theorem ceiling29 (G:Scale) {x y:Hy ℝ}
    (k:|y-x|≤horizonH⁻¹*G.v):
    x≤y+horizonH⁻¹*G.v∧AlmostEq G.v x (y+horizonH⁻¹*G.v):=by
  have n:horizonH ≠ 0:=Much.nonzero G.below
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
private theorem parts29 {A B:Obj.{0}} {x y:A} {a b:B} (h:ipair x a=ipair y b):
    x=y∧a=b:=
  ⟨by simpa only [ifst_ipair] using congrArg ifst h,by simpa only [isnd_ipair] using congrArg isnd h⟩
private theorem ends29 {g x y:Hy ℝ} (h:AlmostEq g x y):
    AlmostEq g x (max x y)∧AlmostEq g x (min x y):=by
  rcases le_total x y with e|e
  · rw [max_eq_right e,min_eq_left e];exact ⟨h,.refl _⟩
  · rw [max_eq_left e,min_eq_right e];exact ⟨.refl _,h⟩
private theorem join29 {g:Scale} {a b c d e:Hy ℝ} (l:g.Tiny a) (r:g.Tiny b)
    (u:a+c=d) (v:d+b=e):AlmostEq g.v c e:=by
  rw [AlmostEq,←v,←u,show c-(a+c+b) = -(a+b) by ring]
  exact (l.add r).neg
end
namespace NSA.Scale
open Growth
variable (G:Scale)
/- Mesh for ceilings of nonnegative quantities. -/
def upper (i:MeshIndex):=G.capMesh i + horizonH⁻¹ * G.v
theorem legal_upper:Legal G.upper:=by
  exact legal_fun fun _ _ h=>Lift.plot_map₂ (· + ·) (G.legal_capMesh.map h)
    (legal_all (horizonH⁻¹ * G.v)).plot
open ShelfModel Transfer Pin27 Filter
theorem select29 {j : Stage} {A : Sample → Type} {B : Sample → Type}
    {I : Obj.{0}} {J : Obj.{0}} (a : Rep j I A) (b : Rep j J B)
    (P : J → I → Prop) (R : ∀ n, B n → A n → Prop)
    (e : ∀ (x : J) (y : I) (r : Reidx j) (X : ∀ i, B (r i)) (Y : ∀ i, A (r i)),
      Rep r.stage x X → Rep r.stage y Y → Tr r.stage (P x y) (fun i => R (r i) (X i) (Y i)))
    (h : ∀ x, ∃ y, P x y) : ∃ g : Arr J I, ∀ x, P x (g x) := by
  have f := (tr_all J _ (fun x => ∃ y, P x y) (fun n x => ∃ y, R n x y) b (by
    intro x r X hx
    refine tr_ex I _ _ _ (a.reidx r) ?_
    intro y q Y hy
    exact e x y (r.comp q) _ _ (hx.reidx q) hy)).mp h
  obtain ⟨u,_,s⟩ := reindex_of_eventually f
  choose F hf using s
  obtain ⟨g,t⟩ := (rep_arr (b.reidx u) (a.reidx u)).exists_represented F
  refine ⟨g,?_⟩
  intro x
  obtain ⟨r,X,hx⟩ := (b.reidx u).exists_rep x
  have hg := rep_ieval ((b.reidx u).reidx r) ((a.reidx u).reidx r) (t.reidx r) hx
  exact (e x (g x) (u.comp r) _ _ hx hg).mpr (Eventually.of_forall fun i => hf _ _)
set_option maxHeartbeats 1000000 in
theorem choice:
    ∃ f:NSA.Arr (NSA.fixed Real) MeshIndex,∀ x,0≤x→x≤G.v→
      |G.capMesh (f x) - x|≤horizonH⁻¹ * G.v:=by
  have h:∀ x,∃ i,0≤x→x≤G.v→|G.capMesh i - x|≤horizonH⁻¹ * G.v:=by
    intro x
    by_cases l:0≤x∧x≤G.v
    · have g:=zero_lt_two.trans_le G.two_le
      obtain ⟨i,h⟩:=approx_meshWeight (x:=x / G.v) (div_nonneg l.1 g.le) ((div_le_one g).mpr l.2)
      refine ⟨i,fun _ _=>?_⟩
      rw [capMesh,show meshWeight i * G.v - x=(meshWeight i - x/G.v) * G.v by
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
private theorem dG29:z.d < z.G:=by
  have e:z.d < z.r:=by
    by_contra! l
    exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  exact e.trans (z.on_h.2.trans z.on_G.2.1)
private theorem width29 {x:Hy ℝ} (m:z.d.Mod x):x≤z.G.v:=
  (le_abs_self _).trans ((Grow.trans_much m (Scale.lt_def.mp z.dG29)).abs_lt.le.trans_eq
    (abs_of_nonneg (zero_le_two.trans z.G.two_le)))
private theorem mono29 {g:Scale} {x y:Hy ℝ} (n:0≤x) (l:x≤y) (m:g.Mod y):
    g.Mod x:=(Grow.of_abs_le (by rw [abs_of_nonneg n];exact l.trans (le_abs_self _))).trans m
private theorem slot29 {s:Slot} (h:z.Live s):
    s.a≤z.G.v∧s.b≤z.G.v∧s.mu≤z.G.v∧s.nu≤z.G.v:=by
  have two:z.d.Mod 2:=(HasSt.ofNat (K:=Hy ℝ) 2).bdd.weaken
  exact ⟨z.width29 h.mod.1,z.width29 (mono29 s.b_pos.le s.b_le (two.mul h.mod.1)),
    z.width29 h.mu.2,z.width29 (mono29 s.nu_pos.le s.nu_bounds.2
      (by rw [div_eq_mul_inv];exact h.mu.2.mul h.mod.2.1))⟩
private theorem trim29 {s:Slot} (h:z.Live s) {a b x:Hy ℝ} (n:0≤x)
    (l:x≤s.t/s.a*(b-a)) (e:AlmostEq z.G.v a b):z.G.Tiny x:=by
  have u:=(h.mod.2.2.mul h.mod.2.1).mono z.dG29.le
  rw [div_eq_mul_inv,mul_comm (_ * _) _] at l
  exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg n];exact l.trans (le_abs_self _)))
    (Scale.Tiny.mul_mod e.symm u)
private theorem edge29 {g:Scale} {x y u v:Hy ℝ}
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
private theorem live29 {v:Sample→ℝ} (a:Rep j z.slotCap v) (b:Rep j s S):
 Tr j (z.Live s) (fun i=>fits29 (v i) (S i)):=by
  have l:=mapRep Stamp.toBand b
  exact tr_and _ _ _ _ (predRep₂ (·≤·) (mapRep Band.b l) a) (tr_and _ _ _ _
    (predRep₂ (·≤·) (mapRep Inv.inv (mapRep Band.a l)) a) (predRep₂ (·≤·) (mapRep Stamp.t b) a))
set_option maxHeartbeats 1000000 in
private theorem sc29 {N:Sample→ℕ} {F:∀ i,ℝ→Fin (N i)} (n:Rep j horizonN N)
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
lemma ker_trim (hx:z.Width x) (hs:z.Live s) (l:t≤s)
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
-- Unit OAI.NumberTheory.RankCircuits.HX.BarSaturation
section
noncomputable section
namespace HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U:X.Sub} {V:Y.Sub} {B m n k:G.R}
namespace Hom
/- Suffix index identity for a homomorphism: an image sufficiently close
to surjective forces the kernel sufficiently close to zero when source
and target depths agree. -/
theorem suffix_index (f:HX.Hom X Y) (t:G.R):
    f.ker.leak (X.rollIm t)=(Y.rollKer t).leak f.range + X.depth t - Y.depth t:=by
  have r:=f.dim_ker_add_range
  have s:=f.dim_inf_ker_add_image (X.rollIm t)
  rw [image_rollIm,Sub.dim_roll,inf_comm f.range] at s
  rw [Y.depth_ker,depth,Sub.leak,Sub.leak,inf_comm f.ker]
  linarith only [r,s]
variable {c:G.R} {f:HX.Hom X Y}
theorem ker_suffix (x:X.Free B k) (y:Y.Free B k) (h:Y.rollIm c≤f.range):
    f.ker≤X.rollIm (B-c):=by
  rw [← Sub.leak_eq_zero,suffix_index,← y.im,Sub.leak_eq_zero.mpr h,x.depth,y.depth]
  ring
theorem proj_rollIm (U:X.Sub) (t:G.R):
    U.proj.image (X.rollIm t)=U.quo.rollIm t:=by
  rw [image_rollIm,U.proj_surjective.range];rfl
/- Under a suffix bound,the full preimage of a compatible free target
subbar differs from source subbar only in final suffix. -/
theorem preimage_suffix (x:X.Free B k) (y:Y.Free B k) (u:U.Free B m) (v:V.Free B m)
    (h:Y.rollIm c≤f.range) (e:f.image U≤V):
    f.preimage V≤U ⊔ X.rollIm (B-c):=by
  have hq:V.quo.rollIm c≤(f.quoMap U V e).range:=by
    rw [← proj_rollIm]
    intro s z hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    obtain ⟨t,rfl⟩:=mem_range.mp (h hw)
    exact mem_range.mpr ⟨_,quoMap_proj f U V e t⟩
  have eq:U.proj.preimage (U.quo.rollIm (B-c))=U ⊔ X.rollIm (B-c):=by
    rw [← proj_rollIm,preimage_image,U.proj_ker]
  rw [← eq]
  intro s z hz
  rw [mem_preimage] at hz ⊢
  apply ker_suffix (u.quo x) (v.quo y) hq
  rwa [mem_ker,quoMap_proj,V.proj_eq_zero]
/- Suffix saturation. A map of free bars of the same size and mass-density
fills an end suffix of positive length in target. If it carries one free
subbar into a second of the same size and mass-density,its image there
cannot be any larger than the carried image. -/
theorem saturation (x:X.Free B k) (y:Y.Free B k) (u:U.Free B m) (v:V.Free B m)
    (cb:c < B) (h:Y.rollIm c≤f.range) (e:f.image U≤V):
    f.image U=V ⊓ f.range:=by
  apply le_antisymm (le_inf e (image_le_range ..))
  apply Sub.le_of_full_roll (B:=B) _ (sub_pos.mpr cb)
  · intro s z hz
    obtain ⟨vz,mz⟩:=Sub.mem_inf.mp hz
    obtain ⟨a,rfl⟩:=mem_range.mp mz
    obtain ⟨b,hb,w,hw,rfl⟩:=Sub.mem_sup.mp (preimage_suffix x y u v h e (mem_preimage.mpr vz))
    rw [apply_add] at vz ⊢
    have vw:(V).contains (f w):=by
      simpa using V.sub_mem vz (e (f.mem_image_of_mem hb))
    refine Sub.mem_sup.mpr ⟨f w,?_,_,f.mem_image_of_mem hb,add_comm ..⟩
    have g:(V.roll (B-c)).contains (f w):=by
      rw [← v.inf_rollIm y];exact Sub.mem_inf.mpr ⟨vw,f.apply_mem_rollIm hw⟩
    obtain ⟨t,vt,et⟩:=Sub.mem_roll.mp g
    refine Sub.mem_roll.mpr ⟨_,Sub.mem_inf.mpr ⟨vt,?_⟩,et⟩
    obtain ⟨r,rfl⟩:=mem_rollIm.mp hw
    have e':(Y.rollKer (B-c)).contains (t - f r):=by simp [et]
    rw [← y.im] at e'
    simpa using f.range.add_mem (h e') (f.apply_mem_range r)
  · exact le_trans (Sub.roll_le_rollIm ..) (by rw [y.kill];exact bot_le)
theorem saturated_preimage (x:X.Free B k) (y:Y.Free B k) (u:U.Free B m) (v:V.Free B m)
    (cb:c < B) (h:Y.rollIm c≤f.range) (e:f.image U≤V):
    f.preimage V=f.ker ⊔ U:=by
  rw [← preimage_image,saturation x y u v cb h e]
  apply HX.Obj.Sub.ext;intro a;simp
/- **Tiling** the projection length through two stages of fee.
The downstream kernel f is controlled down to time c;upstream quotient
kills the final suffix of length c. -/
theorem tiling (x:X.Free B k) (y:Y.Free B k) (u:U.Free B m) (v:V.Free B m)
    (h:Y.rollIm c≤f.range) (e:f.image U≤V)
    {Q:X.Sub} (q:X.rollIm (B-c)≤Q):
    V.leak (f.image Q)=V.leak f.range + U.leak Q:=by
  have eq:f.preimage V ⊔ Q=U ⊔ Q:=
    le_antisymm (sup_le ((preimage_suffix x y u v h e).trans
      (sup_le_sup le_rfl q)) le_sup_right) (sup_le_sup (image_le.mp e) le_rfl)
  rw [← inf_eq_right.mpr (image_le_range f Q),Sub.leak_inf,
    inf_comm,← image_preimage,leak_image,preimage_image,
    sup_eq_right.mpr ((ker_suffix x y h).trans q)]
  congr 1
  rw [Sub.leak_eq,eq,← Sub.leak_eq]
end Hom
end HX
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Fly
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
theorem changeY_self:z.changeY s p m m=Hom.id _:=
  z.fly_one hs hp hm
include hn
theorem changeY_fly (ho:z.Valid o) {A} (h:z.Sub s p n o) (j:z.Flies s p m n A):
    (z.changeY s p n o).comp (z.fly s p m n A)=z.fly s p m o A:=by
  rw [changeY,← z.fly_mul hs hp hm hn ho h j,one_mulL]
theorem fly_changeY (ho:z.Valid o) {A} (h:z.Flies s p n o A) (j:z.Sub s p m n):
    (z.fly s p n o A).comp (z.changeY s p m n)=z.fly s p m o A:=by
  rw [changeY,← z.fly_mul hs hp hm hn ho h j,mul_oneL]
theorem changeY_comp (ho:z.Valid o) (h:z.Sub s p m n) (j:z.Sub s p n o):
    (z.changeY s p n o).comp (z.changeY s p m n)=z.changeY s p m o:=
  z.changeY_fly hs hp hm hn ho j h
theorem fly_zero [FlightPage z]:z.fly s p m n 0=0:=by
  have h:=z.flies_zero s p m n
  have e:=z.fly_add hs hp hm hn h h
  rw [show (0:z.localMat p)+0=0 by rw [← z.atPrime_zero,← atPrime_add,FlightRep.zeroB]] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)
theorem fly_neg [FlightPage z] {A} (h:z.Flies s p m n A):
    z.fly s p m n (-A) = -z.fly s p m n A:=by
  rw [eq_neg_iff_add_eq_zero,← z.fly_add hs hp hm hn (z.flies_neg h) h,
    FlightRep.negBzero z.toParams p A,z.fly_zero hs hp hm hn]
omit hn in
theorem brY_one:z.brY s p m m 1=Hom.id _:=by
  rw [brY,atPrime_one];exact z.fly_one hs hp hm
theorem brY_zero [FlightPage z]:z.brY s p m n 0=0:=by
  rw [brY,atPrime_zero];exact z.fly_zero hs hp hm hn
theorem brY_add {A B} (h:z.FliesB s p m n A) (j:z.FliesB s p m n B):
    z.brY s p m n (A+B)=z.brY s p m n A + z.brY s p m n B:=by
  rw [brY,atPrime_add];exact z.fly_add hs hp hm hn h j
theorem brY_neg [FlightPage z] {A} (h:z.FliesB s p m n A):
    z.brY s p m n (-A) = -z.brY s p m n A:=by
  rw [brY,atPrime_neg];exact z.fly_neg hs hp hm hn h
theorem brY_mul (ho:z.Valid o) {A B} (h:z.FliesB s p n o A) (j:z.FliesB s p m n B):
    z.brY s p m o (A*B)=(z.brY s p n o A).comp (z.brY s p m n B):=by
  rw [brY,atPrime_mul];exact z.fly_mul hs hp hm hn ho h j
theorem radY_brY {A} (h:z.FliesB s p m n A) (a):
    (z.radY s p n a).comp (z.brY s p m n A) =
      (z.brY s p m n A).comp (z.radY s p m a):=
  z.radY_fly hs hp hm hn h _
theorem resY_brY {t A} (ht:t≤s) (h:z.FliesB s p m n A):
    (z.resY s t p n).comp (z.brY s p m n A) =
      (z.brY t p m n A).comp (z.resY s t p m):=
  z.resY_fly hs ht hp hm hn h
omit hn in
theorem verY_one:z.verY s p m m 1=Hom.id _:=by
  rw [verY,vertical_one];exact z.fly_one hs hp hm
theorem verY_zero [FlightPage z]:z.verY s p m n 0=0:=by
  rw [verY,vertical_zero];exact z.fly_zero hs hp hm hn
theorem verY_add {A B} (h:z.FliesV s p m n A) (j:z.FliesV s p m n B):
    z.verY s p m n (A+B)=z.verY s p m n A + z.verY s p m n B:=by
  rw [verY,vertical_add];exact z.fly_add hs hp hm hn h j
theorem verY_neg [FlightPage z] {A} (h:z.FliesV s p m n A):
    z.verY s p m n (-A) = -z.verY s p m n A:=by
  rw [verY,vertical_neg];exact z.fly_neg hs hp hm hn h
theorem verY_mul (ho:z.Valid o) {A B} (h:z.FliesV s p n o A) (j:z.FliesV s p m n B):
    z.verY s p m o (A*B)=(z.verY s p n o A).comp (z.verY s p m n B):=by
  rw [verY,vertical_mul];exact z.fly_mul hs hp hm hn ho h j
theorem radY_verY {A} (h:z.FliesV s p m n A) (a):
    (z.radY s p n a).comp (z.verY s p m n A) =
      (z.verY s p m n A).comp (z.radY s p m a):=
  z.radY_fly hs hp hm hn h _
theorem resY_verY {t A} (ht:t≤s) (h:z.FliesV s p m n A):
    (z.resY s t p n).comp (z.verY s p m n A) =
      (z.verY t p m n A).comp (z.resY s t p m):=
  z.resY_fly hs ht hp hm hn h
variable [FlightPage z]
theorem powY_fly {A} (h:z.Flies s p m n A) (e):
    (z.powY s p n e).comp (z.fly s p m n A) =
      (z.fly s p m n A).comp (z.powY s p m e):=by
  unfold powY verY
  rw [← z.fly_mul hs hp hm hn hn (z.flies_pow _ _ _ _) h,
    ← z.fly_mul hs hp hm hm hn h (z.flies_pow _ _ _ _),powComm]
omit hn
theorem radY_powY (e a):
    (z.radY s p m a).comp (z.powY s p m e) =
      (z.powY s p m e).comp (z.radY s p m a):=
  z.radY_verY hs hp hm hm (z.flies_pow ..) _
theorem resY_powY {t} (ht:t≤s) (e):
    (z.resY s t p m).comp (z.powY s p m e) =
      (z.powY t p m e).comp (z.resY s t p m):=
  z.resY_verY hs hp hm hm ht (z.flies_pow ..)
omit [FlightPage z] in
theorem powY_zero:z.powY s p m 0=Hom.id _:=by
  rw [powY,show ((0:(NSA.fixed Nat)):(NSA.fixed Int))=0 by exact hnatCast_zero,powMat_zero]
  exact z.verY_one hs hp hm
theorem powY_add (e d):
    z.powY s p m (e+d)=(z.powY s p m e).comp (z.powY s p m d):=by
  rw [powY,show ((e+d:(NSA.fixed Nat)):(NSA.fixed Int))=e+(d:(NSA.fixed Int)) by exact hnatCast_add _ _,powMat_add]
  exact z.verY_mul hs hp hm hm hm (z.flies_pow ..) (z.flies_pow ..)
theorem verY_twist {e} (hv:z.Valid (m.twist e)):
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
theorem sub_twist (s p m) (e:(NSA.fixed Nat)):z.Sub s p (m.twist e) m:=
  z.sub_shape (by simp) (by
    rw [Mode.shift_twist]
    apply le_add_of_nonneg_right
    rw [← show hnatCast 0=(0:Hy ℤ) from hnatCast_zero,hnatCast_le]
    exact zero_le) s p
theorem range_powY {e:(NSA.fixed Nat)} (hv:z.Valid (m.twist e)):
    (z.powY s p m e).range=(z.changeY s p (m.twist e) m).range:=by
  have eq:_=z.powY s p m e:=
    z.changeY_fly hs hp hm hv hm (z.sub_twist ..) (z.flies_twist ..)
  change (z.changeY s p (m.twist e) m).comp
    (z.verY s p m (m.twist e) (z.powMat p e))=_ at eq
  rw [← eq,Hom.range,Hom.image_comp,Hom.image_top,
    (z.verY_twist hs hp hm hv).2.range,Hom.image_top]
theorem dim_powY {e:(NSA.fixed Nat)} (he:z.d.Mod (z.load e)):
    (z.powY s p m e).range.dim=z.unit * (z.B * z.G.res s.mu - z.G.res (z.fare p e * s.nu)):=by
  have hv:=hm.twist he
  rw [z.range_powY hs hp hm hv,z.dim_changeY_mass hs hp hv hm (z.sub_twist ..),
    z.cost_twist_mass hs hp hm he]
  ring
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Diff
section
noncomputable section
namespace Square
open NSA Growth
namespace NF
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 600000 in
theorem repD29 {j:Stage} {k:NF} {p:HPrime} {K:Sample→StationField} {P:Sample→Nat.Primes}
  (h:Rep j k K) (m:Rep j p P):Rep j (k.diff p) (fun i=>diffLog (K i).K (P i)):=
 by
  have w:=model₂ h m
  have a:=rep_read _ (fun _=>ℝ) (fun x:Σ _:Root StationField,Nat.Primes=>diffLog x.1.2.K x.2)
    _ (fixed Real) (fits _ _ _ _ _ _ w (rep_std j Real)) _ w
  exact a
set_option maxHeartbeats 1600000 in
theorem repS29 {j:Stage} {k:NF} {s:HFinset hPrimes} {K:Sample→StationField}
    {S:Sample→Finset Nat.Primes} (h:Rep j k K) (u:Rep j s S):
    Rep j (hsumOn s (fun p=>k.diff p)) (fun i=>(FMeasure.count (S i)).eval (diffLog (K i).K)):=
  rep_heval (rep_std j Nat.Primes) (HMeasure.rep_count (rep_std j Nat.Primes) u)
    _ (fun i=>diffLog (K i).K) (fun _ r _ v=>repD29 (h.reidx r) v)
variable (k:NF)
theorem diff_nonneg (p):0≤k.diff p:=by
  obtain ⟨j,_,_,h,m⟩:=pair_rep_hy k p
  exact (predRep₂ (·≤·) (rep_std j (0:ℝ)) (repD29 h m)).mpr
    (.of_forall fun _=>diffLog_nonneg _ _)
theorem diff_zero {p} (h:¬ k.Ram p):k.diff p=0:=by
  obtain ⟨j,_,_,g,m⟩:=pair_rep_hy k p
  exact ((repD29 g m).eq_iff (rep_std j (0:ℝ))).mpr
   (((tr_not _ _ (FlightRep.ram g m)).mp h).mono fun _ l=>Unram.diffLog_eq l)
end NF
namespace Params
open NSA.Pin27 NSA.ShelfModel NSA.Transfer
variable (z:Params)
theorem sum_diff:hsumOn z.primes (fun p=>z.k.diff p)=z.k.rd:=by
  have h:=z.fits.ram
  obtain ⟨j,K,g⟩:=exists_rep_hy z.k
  obtain ⟨r,S,u⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
  have b:=g.reidx r
  have f:=rep_std r.stage Nat.Primes
  apply ((NF.repS29 b u).eq_iff (mapRep (fun k:StationField=>rdLog k.K) b)).mpr
  filter_upwards [(tr_all _ _ (fun p=>z.k.Ram p→p∈z.primes)
   (fun i (p:Nat.Primes)=>(p.val:ℤ)∣NumberField.discr (K (r i)).K→p∈S i) f (fun _ t _ l=>
    tr_arrow _ _ _ _ (FlightRep.ram (b.reidx t) l) (HFinset.rep_mem (f.reidx t) (u.reidx t) l))).mp h] with i h
  rw [FMeasure.eval_count]
  exact (rdLog_sum _ (fun p hp hr=>hp (h p hr))).symm
theorem diff_le (p):z.k.diff p≤z.k.rd:=by
  by_cases h:z.k.Ram p
  · have hp:=z.fits.ram p h
    rw [← sum_diff]
    obtain ⟨j,_,_,g,m⟩:=pair_rep_hy z.k p
    obtain ⟨r,_,u⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
    apply (predRep₂ (·≤·) (NF.repD29 (g.reidx r) (m.reidx r)) (NF.repS29 (g.reidx r) u)).mpr
    filter_upwards [(HFinset.rep_mem (rep_std _ Nat.Primes) u (m.reidx r)).mp hp] with i hp
    rw [FMeasure.eval_count]
    exact Finset.single_le_sum (fun p _=>diffLog_nonneg _ p) hp
  · rw [z.k.diff_zero h];exact z.k.rd_nonneg
theorem mod_rd:z.u.Mod z.k.rd:=z.fits.rd
theorem mod_diff (p):z.u.Mod (z.k.diff p):=by
  refine Grow.trans (Grow.of_abs_le ?_) z.mod_rd
  rw [abs_of_nonneg (z.k.diff_nonneg p)]
  exact (z.diff_le p).trans (le_abs_self _)
private theorem diff_scale:z.u≤z.G:=by
  have k:Grow z.u.v z.u.v 1:=Scale.le_def.mp (le_refl z.u)
  have m:z.u≤z.r:=Scale.le_def.mpr
    ((Grow.of_abs_le (k.trans_much z.on_u.2).abs_lt.le).trans z.on_r.2)
  exact m.trans (z.on_h.2.le.trans z.on_G.2.1.le)
private theorem leg_diff (z:Params):Legal (fun p=>z.k.diff p):=by
  refine legal_fun fun _ _ h=>?_
  unfold NF.diff
  apply Transfer.Prog.plot_read
  apply Transfer.Prog.plot_push
  · exact (legal_all _).plot
  · exact h
theorem sum_res_diff:
    Scale.sumOn z.primes (fun p=>z.G.res (z.k.diff p))=z.G.res z.k.rd:=by
  rw [Scale.sumOn_res _ (g:=fun p=>z.k.diff p) (leg_diff z) (fun p _=>(z.mod_diff p).mono z.diff_scale),sum_diff]
end Params
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Fare
section
noncomputable section
namespace Square
open NSA Growth
namespace Params
variable (z:Params)
private theorem cast_nat_pos (e:Hy ℕ):0≤((e:Hy ℤ):Hy ℝ):=by
  rw [hintCast_hnatCast,← show hnatCast 0=(0:Hy ℝ) from hnatCast_zero,hnatCast_le]
  exact zero_le
/- Smallest nonnegative step count with fare at least x -/
def step (p:HPrime) (x:(NSA.Hy ℝ)):(NSA.fixed Nat):=
  Pin27.map₃ (fun (n:ℕ) (l x:ℝ)=>⌈x*n/l⌉₊) z.n p.log x
theorem fare_mono (p:HPrime) (e d:(NSA.fixed Int)):
    z.fare p e≤z.fare p d↔e≤d:=by
  unfold fare
  rw [div_le_div_iff_of_pos_right z.on_n.1,mul_le_mul_iff_left₀ p.log_pos,hintCast_le]
theorem fare_nonneg (p:HPrime) (e:(NSA.fixed Nat)):0≤z.fare p e:=by
  exact div_nonneg (mul_nonneg (cast_nat_pos e) p.log_pos.le) z.on_n.1.le
open NSA.Transfer NSA.Pin27 NSA.ShelfModel
open SQ.Setup
set_option maxHeartbeats 240000 in
private theorem step_ceil (n:Hy ℕ) (l x:Hy ℝ):
    map₃ (fun (n:ℕ) (l x:ℝ)=>⌈x*n/l⌉₊) n l x =
      map (fun y:ℝ=>⌈y⌉₊) (x*(n:Hy ℝ)/l):=by
  obtain ⟨j,_,_,_,a,b,c⟩:=reps₃ n l x
  exact Rep.unique (mapRep₃ (fun (n:ℕ) (l x:ℝ)=>⌈x*n/l⌉₊) a b c)
    (mapRep (fun y:ℝ=>⌈y⌉₊) (mapRep₂ (· / ·)
      (mapRep₂ (· * ·) c (mapRep (Nat.cast:ℕ→ℝ) a)) b))
private theorem estimate29 (n:Hy ℕ) (l x:Hy ℝ) (hn:0 < (n:Hy ℝ)) (g:0 < l):
    let a:=map₃ (fun (n:ℕ) (l x:ℝ)=>⌈x*n/l⌉₊) n l x
    x≤((a:Hy ℤ):Hy ℝ)*l/n∧((a:Hy ℤ):Hy ℝ)*l/n≤max x 0 + l/n:=by
  dsimp only
  rw [step_ceil,hintCast_hnatCast,le_div_iff₀ hn,← div_le_iff₀ g,div_le_iff₀ hn,add_mul,
    div_mul_cancel₀ _ hn.ne',← le_div_iff₀ g,add_div,div_self g.ne']
  exact ceil_le29 _ _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le) g.le)
    (div_nonneg (mul_nonneg (le_max_right _ _) hn.le) g.le)
theorem fare_step (p:HPrime) (x):
    x≤z.fare p (z.step p x)∧z.fare p (z.step p x)≤max x 0 + p.log/z.n:=by
  exact estimate29 z.n p.log x z.on_n.1 p.log_pos
private theorem tiny_div29 {x:Hy ℝ} (m:z.u.Mod x):z.sharp.Tiny (x/z.n):=by
  have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have b:Much z.sharp.v x (z.n:Hy ℝ):=
    Grow.trans_much (m.mono (z.diff_scale.trans z.sharp_ge)) (k.trans_much z.on_n.2)
  intro w
  apply b
  simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
    Grow.mul w (Grow.refl (z.n:Hy ℝ))
private theorem step29 {p:HPrime} (hp:z.Has p) {x y:Hy ℝ} (hx:0≤x)
    (h:x≤y∧y≤max x 0 + p.log/z.n):AlmostEq z.sharp.v y x:=by
  have k:=h.2
  rw [max_eq_left hx] at k
  exact Grow.trans_much (Grow.of_abs_le (by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact (sub_le_iff_le_add'.mpr k).trans (le_abs_self _))) (z.tiny_div29 (z.log_mod p hp))
private theorem toll29 {x y u v:Hy ℝ} (m:z.u.Mod u) (n:z.u.Mod v)
    (b:x≤y + 1/(z.n:Hy ℝ) * (2*u + 3*v)):AlmostLE z.G.v x y:=by
  have k:z.u.Mod (2*u+3*v):=
    ((show z.u.Mod 2 from (HasSt.ofNat (K:=Hy ℝ) 2).bdd.weaken).mul m).add
      ((show z.u.Mod 3 from (HasSt.ofNat (K:=Hy ℝ) 3).bdd.weaken).mul n)
  have q:=(z.tiny_div29 k).mono z.sharp_ge
  refine Grow.trans_much (Grow.of_abs_le ?_) q
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (abs_nonneg _)
  rw [one_div,inv_mul_eq_div] at b
  exact (sub_le_iff_le_add'.mpr b).trans (le_abs_self _)
private theorem coal29 {x y:Hy ℝ} (m:z.u.Mod x) (n:z.u.Mod y):
    z.u.Mod (if x=0 then 0 else 2*(x+y)):=by
  split
  · exact z.u.mod_zero
  · exact (show z.u.Mod 2 from (HasSt.ofNat (K:=Hy ℝ) 2).bdd.weaken).mul (m.add n)
theorem fare_step_trigger (p:HPrime) (x):
    (0:(NSA.Hy ℝ))≤((z.step p x:(NSA.fixed Int)):(NSA.Hy ℝ))∧
    x≤z.fare p (z.step p x)∧z.fare p (z.step p x)≤max x 0 + p.log/z.n:=
  ⟨cast_nat_pos _,z.fare_step p x⟩
theorem step_sharp {p} (hp:z.Has p) {x} (hx:0≤x):
    PE27 (z.sharp.v) (z.fare p (z.step p x)) (x):=z.step29 hp hx (z.fare_step p x)
theorem step_approx {p} (hp:z.Has p) {x} (hx:0≤x):
    PE27 (z.G.v) (z.fare p (z.step p x)) (x):=Scale.Tiny.mono (z.step_sharp hp hx) z.sharp_ge
end Params
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Gap
section
noncomputable section
namespace Square
open NSA Growth
namespace Params
variable (z:Params)
open NSA.Pin27 NSA.ShelfModel NSA.Transfer
private theorem ceil_pair29 (x y:Hy ℝ):
    Pin27.map₂ (fun a b:ℝ=>⌈a/b⌉₊) x y =
    Pin27.map (fun a:ℝ=>⌈a⌉₊) (x/y):=by
  obtain ⟨_,_,_,h,k⟩:=pair_rep_hy x y
  exact Rep.unique (mapRep₂ (fun a b:ℝ=>⌈a/b⌉₊) h k)
    (mapRep (fun a:ℝ=>⌈a⌉₊) (mapRep₂ (· / ·) h k))
private theorem hc29 (x y:Hy ℝ):hnceil (x/y)=Pin27.map₂ (fun a b:ℝ=>⌈a/b⌉₊) x y:=by
  rw [ceil_pair29]
  obtain ⟨j,_,u⟩:=exists_rep_hy (x/y)
  have h:=model u
  have t:=Transfer.Prog.rep_read _ (fun _=>ℕ) (fun a:Root ℝ=>⌈a.2⌉₊) _ (fixed ℕ)
    (Transfer.Prog.fits _ _ _ _ _ _ h (rep_std j ℕ)) _ h
  exact t.unique (mapRep (fun a:ℝ=>⌈a⌉₊) u)
private theorem mdiv (s:Slot):
    s.t≤(s.m z.n:(NSA.Hy ℝ)) / z.n∧(s.m z.n:(NSA.Hy ℝ)) / z.n≤s.t + 1/z.n:=by
  have hn:0 < (z.n:(NSA.Hy ℝ)):=z.on_n.1
  rw [le_div_iff₀ hn,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm s.t]
  exact ⟨(s.m_bounds z.n).1,(s.m_bounds z.n).2.le⟩
theorem sepBill_le (s:Slot) (p:HPrime):
    (0:(NSA.Hy ℝ))≤((z.sepBill s p:(NSA.fixed Int)):(NSA.Hy ℝ))∧
    z.fare p (z.sepBill s p)≤
      2 * (s.t + 1/z.n) * (z.k.diff p + p.log):=by
  let d:(NSA.fixed Nat):=Pin27.map₂ (fun c l:ℝ=>⌈c/l⌉₊) (z.k.diff p) p.log
  have hd:(d:(NSA.Hy ℝ))≤z.k.diff p / p.log + 1:=by
    have h:0≤z.k.diff p / p.log:=div_nonneg (z.k.diff_nonneg p) p.log_pos.le
    unfold d
    rw [ceil_pair29]
    exact (SQ.Setup.ceil_le29 _ _ le_rfl h).2
  have e:((z.sepBill s p:(NSA.fixed Int)):(NSA.Hy ℝ))=2 * (s.m z.n:(NSA.Hy ℝ)) * d:=by
    rw [sepBill,hc29]
    rw [hintCast_hnatCast,hnatCast_mul,hnatCast_mul,hnatCast_ofNat]
  constructor
  · exact cast_nat_pos _
  calc
    _=2 * ((s.m z.n:(NSA.Hy ℝ)) / z.n) * ((d:(NSA.Hy ℝ)) * p.log):=by rw [fare,e];ring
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
theorem ratioBill_load (s:Slot):
    s.t≤((z.ratioBill s:(NSA.fixed Int)):(NSA.Hy ℝ)) / z.n∧
    ((z.ratioBill s:(NSA.fixed Int)):(NSA.Hy ℝ)) / z.n≤s.t + 1/z.n:=by
  rw [ratioBill,hintCast_hnatCast]
  exact mdiv z s
/- Sufficient shift gap from any mode into any mode. -/
def toll (s:Slot) (p:HPrime):=
  z.fare p (z.ratioBill s) + z.fare p (z.sepBill s p)
theorem toll_le {p} (hp:z.Has p) (s:Slot):
    PL27 (z.G.v) (z.toll s p) (s.t * (2 * z.k.diff p + 3 * p.log)):=by
  have b:z.toll s p≤s.t * (2 * z.k.diff p + 3 * p.log) +
      1/(z.n:(NSA.Hy ℝ)) * (2 * z.k.diff p + 3 * p.log):=by
    rw [toll,fare_eq]
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (z.ratioBill_load s).2 p.log_pos.le)
      (z.sepBill_le s p).2) (le_of_eq (by ring))
  exact z.toll29 (z.mod_diff p) (z.log_mod p hp) b
/- Number of turns for a mode gap. -/
def gapBill (s:Slot) (p:HPrime) (m n:Mode):=
  z.step p (z.toll s p + z.fare p n.shift - z.fare p m.shift)
theorem gapBill_fare (s:Slot) (p:HPrime) (m n:Mode):
    (0:(NSA.Hy ℝ))≤((z.gapBill s p m n:(NSA.fixed Int)):(NSA.Hy ℝ))∧
    z.toll s p + z.fare p n.shift - z.fare p m.shift≤z.fare p (z.gapBill s p m n)∧
    z.fare p (z.gapBill s p m n)≤
      max (z.toll s p + z.fare p n.shift - z.fare p m.shift) 0 + p.log / z.n:=
  z.fare_step_trigger p _
end Params
namespace B29
variable {g s:Scale} {a b c d x y:Hy Real}
theorem down (h:g.Mod b) (l:0≤a) (u:a≤b):g.Mod a:=
  Grow.trans (Grow.of_abs_le ((abs_of_nonneg l).le.trans (u.trans (le_abs_self _)))) h
theorem bound (h:g.Tiny c) (u:a-b≤c):AlmostLE g.v a b:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) h
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (u.trans (le_abs_self _)) (abs_nonneg _)
theorem le (h:a≤b):AlmostLE g.v a b:=
  bound g.tiny_zero (sub_nonpos.mpr h)
theorem subeq (h:AlmostEq g.v a b) (m:g.Mod a):g.Mod b:=by
  simpa only [sub_sub_cancel] using m.sub (Scale.Tiny.mod (G:=g) (x:=a-b) h)
theorem far (h:g.Mod a) (u:Much g.v 1 b) (v:0<b):a<b:=
  (le_abs_self a).trans_lt (by simpa only [abs_of_pos v] using (Grow.trans_much h u).abs_lt)
theorem twoMod (g:Scale):g.Mod 2:=by simpa only [one_add_one_eq_two] using g.mod_one.add g.mod_one
theorem ten:Growth.Grow (2:Hy Real) 10 1:=by
  refine ⟨4, ?_⟩
  norm_num
theorem fareUndo (l:1/2≤a) (h:g.Mod (b*a)):g.Mod b:=by
  have L:0<a:=by linarith
  have t:=(h.abs.add h.abs)
  have u: |b| ≤ |b*a| + |b*a| :=by
    rw [abs_mul,abs_of_pos L]
    linarith only [mul_le_mul_of_nonneg_left l (abs_nonneg b)]
  exact Grow.trans (Grow.of_abs_le (u.trans (le_abs_self _))) t
theorem resMod (u:s≤g) (m:s.Mod a):s.Mod (g.res a):=
  subeq (g:=s) (Scale.Tiny.mono (Scale.res_approx (m.mono u)) u) m
theorem resTiny (m:g.Tiny x):g.res x=0:=by
  apply Scale.res_eq
  change g.Tiny (x-(0:g.R).val)
  rw [Scale.R.val_zero,sub_zero]
  exact m
theorem res (h:g.Mod x) (k:g.Mod y) (r:x≤y):g.res x≤g.res y:=
  (Scale.res_le_iff h k).mpr (le r)
end B29
namespace Params
variable (z:Params) {s:Slot} {p:HPrime}
theorem t29 (h:z.Live s):z.d.Mod s.t:=h.mod.2.2
theorem n29:z.d.Mod (1/(z.n:Hy ℝ)):=
 ((z.tiny_div29 z.u.mod_one).mono (z.dG29.le.trans z.sharp_ge)).mod
theorem log29 (hp:z.Has p):z.d.Mod p.log:=(z.log_mod p hp).mono z.gaps_d.1.le
theorem nu29 (h:z.Live s):z.d.Mod s.nu:=by
 apply mono29 s.nu_pos.le s.nu_bounds.2
 rw [div_eq_mul_inv]
 exact h.mu.2.mul h.mod.2.1
theorem fare29 (hp:z.Has p) {e} (h:z.d.Mod (z.load e)):z.d.Mod (z.fare p e):=by
 rw [fare_eq]
 exact h.mul (z.log29 hp)
theorem undo29 (p:HPrime) {e} (h:z.d.Mod (z.fare p e)):z.d.Mod (z.load e):=by
 rw [fare_eq] at h
 exact B29.fareUndo p.log_bounds.1 h
theorem ratio29 (hs:z.Live s):z.d.Mod (z.load (z.ratioBill s)):=
 B29.down ((z.t29 hs).add z.n29) (s.t_pos.le.trans (z.ratioBill_load s).1) (z.ratioBill_load s).2
theorem sep29 (hs:z.Live s) (hp:z.Has p):z.d.Mod (z.load (z.sepBill s p)):=by
 apply z.undo29 p
 refine B29.down (((B29.twoMod z.d).mul ((z.t29 hs).add z.n29)).mul
  (((z.mod_diff p).mono z.gaps_d.1.le).add (z.log29 hp))) ?_ (z.sepBill_le s p).2
 rw [fare_eq]
 exact mul_nonneg (div_nonneg (z.sepBill_le s p).1 z.on_n.1.le) p.log_pos.le
theorem bar29 {x} (h:z.d.Mod x):z.G.res x≤z.B/10:=by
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
theorem mod_gapBill {s p m n} (hs:z.Live s) (_hp:z.Has p)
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
theorem sub_toll {s p m n}
    (h:z.toll s p + z.fare p n.shift≤z.fare p m.shift):
    z.Sub s p m n:=by
  rw [toll,← fare_add,← fare_add,fare_mono] at h
  have e:=(z.sub_ratio s p).twist (z.sepBill s p)
  have f:=(e.trans (z.sub_sep s p)).twist n.shift
  refine Sub.trans (z.sub_shape ?_ ?_ s p)
    (Sub.trans f (z.sub_shape (by simp;exact n.shape_min) (by simp) s p))
  · simp;exact m.shape_max
  · simpa
theorem sub_gapBill (s p) (m n:Mode):
    z.Sub s p (m.twist (z.gapBill s p m n)) n:=by
  apply sub_toll
  rw [Mode.shift_twist,fare_add,add_comm (z.fare p m.shift),← sub_le_iff_le_add]
  exact (z.gapBill_fare ..).2.1
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Rates
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain)
variable [HotPage z] {s:Slot} {p:HPrime} (hs:z.Live s) (hp:z.Has p)
include hs hp
theorem cost_mono {m n} (hm:z.Valid m) (hn:z.Valid n) (h:z.Sub s p m n):
    z.cost s p m≤z.cost s p n:=by
  have d:=(z.changeY s p m n).range.dim_le
  rw [z.dim_changeY_mass hs hp hm hn h,(z.free_Y_mass hs hp hn).dim] at d
  exact sub_nonneg.mp (sub_le_self_iff _ |>.mp d)
variable [FlightPage z]
omit hs hp [HotPage z] in
theorem flies_gapBill (s p m n):
    z.FliesV s p m n (z.powMat p (z.gapBill s p m n)):=
  z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)
variable {m n:Mode} (hm:z.Valid m) (hn:z.Valid n)
include hm hn
omit [FlightPage z] in
theorem range_changeY {e:(NSA.fixed Nat)} (h:z.Sub s p m n)
    (j:z.FliesV s p n m (z.powMat p e)):
    (z.powY s p n e).range≤(z.changeY s p m n).range:=by
  rw [powY,verY,← z.changeY_fly hs hp hn hm hn h j,
    Hom.range,Hom.image_comp]
  exact Hom.image_le_range ..
omit [FlightPage z] in
theorem ker_changeY {e:(NSA.fixed Nat)} (h:z.Sub s p m n)
    (j:z.FliesV s p n m (z.powMat p e)):
    (z.changeY s p m n).ker≤(z.powY s p m e).ker:=by
  rw [powY,verY,← z.fly_changeY hs hp hm hn hm j h]
  intro _ x hx
  rw [Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
omit hs hp hm hn
def changeDepth (s:Slot) (p:HPrime) (m n:Mode):=
  (z.fare p (z.gapBill s p n m) + s.t * p.log) / s.a
include hs hp hm hn
omit [HotPage z] [FlightPage z] in
theorem mod_changeDepth:z.d.Mod (z.changeDepth s p m n):=by
  rw [changeDepth,div_eq_mul_inv]
  exact ((z.fare29 hp (z.mod_gapBill hs hp hn hm)).add ((z.t29 hs).mul (z.log29 hp))).mul hs.mod.2.1
theorem change_suffix (h:z.Sub s p m n):
    (z.Y s p n).rollIm (z.G.res (z.changeDepth s p m n))≤
      (z.changeY s p m n).range:=by
  refine le_trans ?_ (z.range_changeY hs hp hm hn h (z.flies_gapBill ..))
  apply z.le_powY_range hs hp hn ((z.mod_changeDepth hs hp hm hn).mono z.dG29.le)
  rw [changeDepth,div_mul_cancel₀ _ s.a_pos.ne']
  have g:s.t * p.log * n.flag≤s.t * p.log:=
    mul_le_of_le_one_right (mul_nonneg s.t_pos.le p.log_pos.le) (by unfold Mode.flag;split <;> simp)
  exact B29.le (add_le_add le_rfl g)
theorem change_bar (h:z.Sub s p m n):
    (z.Y s p n).rollIm (z.B/10)≤(z.changeY s p m n).range:=by
  apply le_trans _ (z.change_suffix hs hp hm hn h)
  have aux {x} (hx:z.d.Mod x):z.G.res x≤z.B / 10:=z.bar29 hx
  exact HX.Obj.rollIm_anti _ (aux (z.mod_changeDepth hs hp hm hn))
theorem change_ker_suffix (h:z.Sub s p m n):
    (z.changeY s p m n).ker≤
      (z.Y s p m).rollIm (z.B - z.G.res (z.changeDepth s p m n)):=
  Hom.ker_suffix (z.free_Y_mass hs hp hm) (z.free_Y_mass hs hp hn) (z.change_suffix hs hp hm hn h)
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Cinders
section
noncomputable section
namespace Square
open NSA Growth HX
namespace Params
variable (z:Params)
def coal (p:HPrime):(NSA.Hy ℝ):=
  Pin27.map₂ (fun x y:ℝ=>if x=0 then 0 else 2*(x+y)) (z.k.diff p) p.log
open NSA.Pin27 NSA.ShelfModel NSA.Transfer
open scoped Classical
private theorem coal_eq (x y:Hy ℝ):
    Pin27.map₂ (fun a b:ℝ=>if a=0 then 0 else 2*(a+b)) x y =
    if x=0 then 0 else 2*(x+y):=by
  obtain ⟨j,a,b,h,k⟩:=pair_rep_hy x y
  have t:=mapRep₂ (fun a b:ℝ=>if a=0 then 0 else 2*(a+b)) h k
  have o:=rep_std j (0:ℝ)
  split
  · next e=>
    apply (t.eq_iff o).mpr
    exact ((h.eq_iff o).mp e).mono fun i p=>ite_eq_left p
  · next e=>
    have v:=mapRep₂ (· * ·) (rep_std j (2:ℝ)) (mapRep₂ (· + ·) h k)
    apply (t.eq_iff v).mpr
    exact ((tr_not _ _ (h.eq_iff o)).mp e).mono fun i p=>ite_eq_right p
private theorem logLegal29:Legal HPrime.log:=by
  refine legal_fun fun _ _ h=>?_
  exact Lift.plot_map Real.log (Lift.plot_map (Nat.cast:ℕ→ℝ)
    (Lift.plot_map (fun p:Nat.Primes=>p.val) h))
private theorem legalCoal29:Legal z.coal:=
  legal_fun fun _ _ h=>Lift.plot_map₂ (fun x y:ℝ=>if x=0 then 0 else 2*(x+y))
    ((leg_diff z).map h) (logLegal29.map h)
private theorem slotMod29 {s:Slot} (h:z.Live s):z.G.Mod (s.t*s.nu):=by
  have l:z.d.Mod s.nu:=by
    apply mono29 s.nu_pos.le s.nu_bounds.2
    rw [div_eq_mul_inv]
    exact h.mu.2.mul h.mod.2.1
  exact (h.mod.2.2.mul l).mono z.dG29.le
theorem coal_bounds (p:HPrime):
    0≤z.coal p∧z.coal p≤2 * (z.k.diff p + p.log):=by
  have a:=z.k.diff_nonneg p
  have b:=p.log_pos
  rw [coal,coal_eq]
  have v:=mul_nonneg zero_le_two (add_nonneg a b.le)
  split
  · exact ⟨le_rfl,v⟩
  · exact ⟨v,le_rfl⟩
lemma fare_coal (s:Slot) (p:HPrime):
    z.fare p (z.sepBill s p)≤(s.t + 1/z.n) * z.coal p:=by
  by_cases h:z.k.diff p=0
  · have d:Pin27.map₂ (fun a b:ℝ=>⌈a/b⌉₊) (z.k.diff p) p.log=0:=by
      rw [ceil_pair29,h,zero_div]
      simpa using Pin27.mapStd (fun a:ℝ=>⌈a⌉₊) 0
    rw [coal,coal_eq,ite_eq_left h,mul_zero,fare,sepBill,hc29,d,mul_zero,hnatCast_zero,
      hintCast_zero,zero_mul,zero_div]
  · exact le_trans (z.sepBill_le s p).2 (by
      rw [coal,coal_eq,ite_eq_right h]
      exact le_of_eq (by ring))
end Params
namespace Params
theorem coal29d (z:Params) {p} (hp:z.Has p):z.d.Mod (z.coal p):=
 B29.down ((B29.twoMod z.d).mul (((z.mod_diff p).mono z.gaps_d.1.le).add (z.log29 hp)))
  (z.coal_bounds p).1 (z.coal_bounds p).2
end Params
namespace Factory
variable (z:Factory) {s:Slot} {p:HPrime}
variable (hs:z.Live s) (hp:z.Has p)
private theorem mod29cut {d G:Scale} {x y t:G.R}
    (b:d.Mod t.val) (f:d.Mod y.val) (l:0≤x+y) (u:x+y≤t):d.Mod x.val:=by
  have l':=Scale.R.val_le.mpr l
  rw [Scale.R.val_zero] at l'
  have a:=B29.down b l' (Scale.R.val_le.mpr u)
  rw [Scale.R.val_add] at a
  simpa only [add_sub_cancel_right] using a.sub f
include hs hp
theorem cost_sep_le:
    z.cost s p .sep≤z.G.res (s.t * s.nu * z.coal p):=by
  have he:=z.sep29 hs hp
  have h:=z.cost_mono hs hp (z.valid_sep.twist he) z.valid_canon (z.sub_sep s p)
  rw [z.cost_twist hs hp z.valid_sep he,z.cost_canon hs hp,sub_nonpos] at h
  refine h.trans ?_
  have i:=mul_le_mul_of_nonneg_right (z.fare_coal s p) s.nu_pos.le
  rw [mul_right_comm s.t,← show (s.t+1/z.n)*z.coal p*s.nu -
      1/z.n*z.coal p*s.nu=s.t * z.coal p * s.nu by ring]
  have t:=(z.t29 hs).mono z.dG29.le
  have c:=(z.coal29d hp).mono z.dG29.le
  have n:=(z.nu29 hs).mono z.dG29.le
  have r:=(((z.tiny_div29 z.u.mod_one).mono z.sharp_ge).mul_mod c).mul_mod n
  rw [Scale.res_sub (((t.add (z.n29.mono z.dG29.le)).mul c).mul n) r.mod,B29.resTiny r,sub_zero]
  exact B29.res (((z.fare29 hp he).mono z.dG29.le).mul n)
    (((t.add (z.n29.mono z.dG29.le)).mul c).mul n) i
theorem cost_ratio_le:
    z.cost s p .ratio≤z.cost s p .sep + z.G.res (s.t * p.log * s.nu):=by
  have he:=z.ratio29 hs
  have h:=z.cost_mono hs hp (z.valid_ratio.twist he) z.valid_sep (z.sub_ratio s p)
  rw [z.cost_twist hs hp z.valid_ratio he,sub_le_iff_le_add] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [z.fare_eq]
  have m:=he.mono z.dG29.le
  have t:=(z.t29 hs).mono z.dG29.le
  have l:=(z.log29 hp).mono z.dG29.le
  have n:=(z.nu29 hs).mono z.dG29.le
  have b:z.G.res (z.load (z.ratioBill s))=z.G.res s.t:=by
    apply (Scale.res_eq_iff m t).mpr
    apply Grow.trans_much _ ((z.tiny_div29 z.u.mod_one).mono z.sharp_ge)
    apply Grow.of_abs_le
    unfold Params.load
    rw [abs_of_nonneg (sub_nonneg.mpr (z.ratioBill_load s).1)]
    exact (sub_le_iff_le_add'.mpr (z.ratioBill_load s).2).trans (le_abs_self _)
  rw [Scale.res_mul (m.mul l) n,Scale.res_mul (t.mul l) n,Scale.res_mul m l,Scale.res_mul t l,b]
theorem cost_bounds {m} (hm:z.Valid m):
    let c:=z.cost s p m + z.G.res (z.fare p m.shift * s.nu)
    0≤c∧c≤z.G.res (s.t * s.nu * (z.coal p + p.log)):=by
  have l:=z.cost_mono hs hp (z.valid_canon.twist hm) hm
    (z.sub_shape (by simp;exact m.shape_min) (by simp) s p)
  rw [z.cost_twist hs hp z.valid_canon hm,z.cost_canon hs hp] at l
  have u:=z.cost_mono hs hp hm (z.valid_ratio.twist hm)
    (z.sub_shape (by simp;exact m.shape_max) (by simp) s p)
  rw [z.cost_twist hs hp z.valid_ratio hm,le_sub_iff_add_le] at u
  refine ⟨sub_le_iff_le_add.mp l,u.trans ((z.cost_ratio_le hs hp).trans ?_)⟩
  refine (add_le_add (z.cost_sep_le hs hp) le_rfl).trans ?_
  have t:=(z.t29 hs).mono z.dG29.le
  have n:=(z.nu29 hs).mono z.dG29.le
  rw [← Scale.res_add ((t.mul n).mul ((z.coal29d hp).mono z.dG29.le))
    ((t.mul ((z.log29 hp).mono z.dG29.le)).mul n)]
  exact le_of_eq (congrArg z.G.res (by ring))
set_option maxHeartbeats 1300000 in
theorem mod_cost {m} (hm:z.Valid m):z.d.Mod (z.cost s p m).val:=by
  obtain ⟨l,u⟩:=z.cost_bounds hs hp hm
  have n:=z.nu29 hs
  have b:=B29.resMod z.dG29.le (((z.t29 hs).mul n).mul ((z.coal29d hp).add (z.log29 hp)))
  have f:=B29.resMod z.dG29.le ((z.fare29 hp (e:=m.shift) hm).mul n)
  exact mod29cut (x:=z.cost s p m) b f l u
end Factory
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.ResSlice
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Slot
theorem cell_of_le {s t:Slot} (h:t≤s):s.Cell t.a t.b:=by
  rw [le_def,HB.subset] at h
  exact ⟨h.1.1,t.lt.le,h.1.2⟩
theorem muOn_of_le {s t:Slot} (h:t≤s) (e:t.t=s.t):
    s.muOn t.a t.b=t.mu:=by
  rw [(cell_of_le h).muOn,← e,← t.muOn_full,t.full.muOn]
end Slot
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj}
theorem RadialView.slice_intertwine {f:HX.Hom X Y} {P:RadialView X} {Q:RadialView Y}
    (h:∀ a,f.comp (P a)=(Q a).comp f) (a b):
    f.comp (P.slice a b)=(Q.slice a b).comp f:=by
  apply HX.Hom.ext;intro x
  have hh c:f (P c x)=Q c (f x):=by simpa using Hom.congr (h c) x
  simp [RadialView.slice,hh]
private theorem ker_eq {f:HX.Hom X Y} (hf:f.Surjective) {S:HX.Hom X X}
    (e:f.comp S=f) (d:S.rank=Y.dim):f.ker=S.ker:=by
  symm
  apply HX.Obj.Sub.eq_of_le_of_dim_ge
  · intro _ x hx
    rw [← e,Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
  · apply le_of_eq
    rw [← hf.rank] at d
    unfold Hom.rank at d
    apply add_right_cancel (b:=S.range.dim)
    rw [Hom.dim_ker_add_range,d,Hom.dim_ker_add_range]
/- Project back membership through a restriction. -/
theorem viaSlice {f:HX.Hom X Y} {S:HX.Hom X X} {U:X.Sub} {s} {x:X.El s}
    (k:f.ker=S.ker) (stable:∀ y:X.El s,(U).contains y→(U).contains (S y))
    (h:(f.image U).contains (f x)):(U).contains (S x):=by
  obtain ⟨y,hy,e⟩:=Hom.mem_image.mp h
  rw [show S x=S y by rw [← sub_eq_zero,← S.apply_sub,← Hom.mem_ker,
    ← k,Hom.mem_ker,f.apply_sub,e,sub_self]]
  exact stable y hy
end
namespace Plates
open Params Chassis Sheets
variable {plain:Bool} (z:Plates plain)
section
variable [ColdPage z]
theorem res_slice {s t} (hs:z.Live s) (ht:t≤s):
    (z.res s t).comp ((z.rad s).slice t.a t.b)=z.res s t:=by
  rw [RadialView.slice_intertwine (z.res_rad hs ht),
    (z.rad_on (hs.mono ht)).slice_all,Hom.id_comp]
theorem ker_res [SectionPage z] {s t} (hs:z.Live s) (ht:t≤s) (e:t.t=s.t):
    (z.res s t).ker=((z.rad s).slice t.a t.b).ker:=by
  apply ker_eq (z.res_surj hs ht) (z.res_slice hs ht)
  rw [z.rad_rank_mass hs (Slot.cell_of_le ht),Slot.muOn_of_le ht e,
    z.dim_X_mass (hs.mono ht)]
end
variable [HotPage z]
theorem resY_slice {s t p m} (hs:z.Live s) (ht:t≤s) (hp:z.Has p) (hm:z.Valid m):
    (z.resY s t p m).comp ((z.radY s p m).slice t.a t.b)=z.resY s t p m:=by
  rw [RadialView.slice_intertwine (z.resY_radY hs ht hp hm),
    (z.radY_on (hs.mono ht) hp hm).slice_all,Hom.id_comp]
theorem ker_resY {s t p m} (hs:z.Live s) (ht:t≤s)
    (hp:z.Has p) (hm:z.Valid m) (e:t.t=s.t):
    (z.resY s t p m).ker=((z.radY s p m).slice t.a t.b).ker:=by
  apply ker_eq (z.resY_surj_thick hs ht hp hm e) (z.resY_slice hs ht hp hm)
  rw [Hom.rank,z.radY_rank_mass hs hp hm (Slot.cell_of_le ht),Slot.muOn_of_le ht e,
    (z.free_Y_mass (hs.mono ht) hp hm).dim]
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.SlicePower
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
open Params Chassis Sheets
variable {plain:Bool} (z:Plates plain)
variable [HotPage z] [FlightPage z]
variable {s t:Slot} {p:HPrime} {m:Mode}
variable (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
include hs hp hm
theorem resY_image_powY (ht:t≤s) (surj:(z.resY s t p m).Surjective) (e):
    (z.resY s t p m).image (z.powY s p m e).range =
      (z.powY t p m e).range:=by
  rw [Hom.range,← Hom.image_comp,z.resY_powY hs hp hm ht,Hom.image_comp,
    Hom.image_top (z.resY ..),surj.range,Hom.image_top]
omit [FlightPage z] [HotPage z] hs hp hm in
theorem resY_image_roll (surj:(z.resY s t p m).Surjective) (b):
    (z.resY s t p m).image ((z.Y s p m).rollIm b)=(z.Y t p m).rollIm b:=by
  rw [Hom.image_rollIm,surj.range]
  rfl
theorem slice_mem_powY (ht:t≤s) (et:t.t=s.t)
    {e} {o} {x:(z.Y s p m).El o}
    (h:((z.powY t p m e).range).contains (z.resY s t p m x)):
    ((z.powY s p m e).range).contains ((z.radY s p m).slice t.a t.b x):=by
  rw [← z.resY_image_powY hs hp hm ht (z.resY_surj_thick hs ht hp hm et)] at h
  apply viaSlice (z.ker_resY hs ht hp hm et) _ h
  intro y hy
  obtain ⟨x,rfl⟩:=Hom.mem_range.mp hy
  rw [← Hom.comp_apply,← RadialView.slice_intertwine
    (fun a=>(z.radY_powY hs hp hm e a).symm),Hom.comp_apply]
  exact Hom.apply_mem_range ..
omit [FlightPage z] in
theorem slice_mem_roll (ht:t≤s) (et:t.t=s.t)
    {b} {o} {x:(z.Y s p m).El o}
    (h:((z.Y t p m).rollIm b).contains (z.resY s t p m x)):
    ((z.Y s p m).rollIm b).contains ((z.radY s p m).slice t.a t.b x):=by
  rw [← z.resY_image_roll (z.resY_surj_thick hs ht hp hm et)] at h
  exact viaSlice (z.ker_resY hs ht hp hm et) (fun _=>Hom.apply_mem_rollIm _) h
theorem slice_powY_le {a b} (c:s.Cell a b) {e:(NSA.fixed Nat)} {h} (mh:z.G.Mod h)
    (le:PL27 (z.sharp.v) (h * b) (z.fare p e - s.t * p.log * m.flag)):
    ((z.radY s p m).slice a b).image (z.powY s p m e).range≤
      (z.Y s p m).rollIm (z.G.res h):=by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
  rcases c.2.1.eq_or_lt with rfl|lt
  · simp [RadialView.slice]
  obtain ⟨t,ts,et,rfl,rfl⟩:∃ t≤s,t.t=s.t∧t.a=a∧t.b=b:=
    ⟨_,s.trim_le a b,s.trim_t ..,c.trim lt⟩
  apply z.slice_mem_roll hs hp hm ts et
  rw [← et] at le
  apply z.powY_range_le (hs.mono ts) hp hm mh le
  rw [← z.resY_image_powY hs hp hm ts (z.resY_surj_thick hs ts hp hm et)]
  exact Hom.mem_image_of_mem _ hy
theorem slice_le_powY {a b} (c:s.Cell a b) {e:(NSA.fixed Nat)} {h} (mh:z.G.Mod h)
    (le:PL27 (z.sharp.v) (z.fare p e + s.t * p.log * m.flag) (h * a)):
    ((z.radY s p m).slice a b).image ((z.Y s p m).rollIm (z.G.res h))≤
      (z.powY s p m e).range:=by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
  rcases c.2.1.eq_or_lt with rfl|lt
  · simp [RadialView.slice]
  obtain ⟨t,ts,et,rfl,rfl⟩:∃ t≤s,t.t=s.t∧t.a=a∧t.b=b:=
    ⟨_,s.trim_le a b,s.trim_t ..,c.trim lt⟩
  apply z.slice_mem_powY hs hp hm ts et
  rw [← et] at le
  apply z.le_powY_range (hs.mono ts) hp hm mh le
  exact Hom.apply_mem_rollIm _ hy
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.LensOn
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
open Params Chassis Sheets
variable {plain:Bool} (z:Plates plain)
variable [HotPage z] [LensPage z]
variable {s t S T:Slot} {p:HPrime} {k:(NSA.fixed Nat)}
variable (h:z.Pairing s t p k)
variable (hS:z.Live S) (ls:s≤S) (hT:z.Live T) (lt:t≤T)
include h
section
include hS ls
omit [LensPage z] in
theorem loOn_slice:
    (z.loOn s t S p).comp ((z.radY S p .canon).slice s.a s.b) =
      z.loOn s t S p:=by
  rw [loOn,Hom.comp_assoc,z.resY_slice hS ls h.has z.valid_canon]
theorem loOn_surj:(z.loOn s t S p).Surjective:=
  (z.lo_surj h).comp (z.resY_surj_canon hS ls h.has)
omit [LensPage z] in
theorem loOn_ey {w} (hw:z.Width w):
    (z.loOn s t S p).comp (z.ey S p w)=(z.lo s t p).comp (z.ey s p w):=by
  rw [loOn,Hom.comp_assoc,z.resY_ey hS ls h.has hw]
end
section
include hT lt
omit [LensPage z] in
theorem hiOn_slice:
    (z.hiOn s t T p).comp ((z.radY T p .canon).slice t.a t.b) =
      z.hiOn s t T p:=by
  rw [hiOn,Hom.comp_assoc,z.resY_slice hT lt h.has z.valid_canon]
theorem hiOn_surj:(z.hiOn s t T p).Surjective:=
  (z.hi_surj h).comp (z.resY_surj_canon hT lt h.has)
omit [LensPage z] in
theorem hiOn_ey {w} (hw:z.Width w):
    (z.hiOn s t T p).comp (z.ey T p w)=(z.hi s t p).comp (z.ey t p w):=by
  rw [hiOn,Hom.comp_assoc,z.resY_ey hT lt h.has hw]
end
omit [HotPage z] in
theorem le_loOn_ker (S):
    (z.Y S p .canon).rollIm (z.G.res ((t.t + s.t) * p.log / t.a))≤
      (z.loOn s t S p).ker:=by
  intro _ x hx
  rw [loOn,Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker]
  exact z.le_lo_ker h (Hom.apply_mem_rollIm _ hx)
include hS ls in
theorem slice_loOn_ker_le (e:s.t=S.t):
    ((z.radY S p .canon).slice s.a s.b).image (z.loOn s t S p).ker≤
      (z.Y S p .canon).rollIm (z.G.res ((t.t - s.t) * p.log / t.b)):=by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
  rw [loOn,Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker] at hy
  exact z.slice_mem_roll hS h.has z.valid_canon ls e (z.lo_ker_le h hy)
section
variable [FlightPage z]
include hT lt
theorem le_hiOn_ker {e:(NSA.fixed Nat)}
    (g:PL27 (z.sharp.v) ((s.t + t.t / (p.num ^ k)) * p.log) (z.fare p e)):
    (z.powY T p .canon e).range≤(z.hiOn s t T p).ker:=by
  intro _ x hx
  rw [hiOn,Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker]
  apply z.le_hi_ker h g
  rw [← z.resY_image_powY hT h.has z.valid_canon lt (z.resY_surj_canon hT lt h.has)]
  exact Hom.mem_image_of_mem _ hx
theorem slice_hiOn_ker_le (et:t.t=T.t) {e:(NSA.fixed Nat)}
    (g:PL27 (z.sharp.v) (z.fare p e) ((s.t - t.t / (p.num ^ k)) * p.log)):
    ((z.radY T p .canon).slice t.a t.b).image (z.hiOn s t T p).ker≤
      (z.powY T p .canon e).range:=by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
  rw [hiOn,Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker] at hy
  exact z.slice_mem_powY hT h.has z.valid_canon lt et (z.hi_ker_le h g hy)
end
include hS ls hT lt
theorem lensOn_ey {w} (hw:z.Width w):
    (z.loOn s t S p).comp (z.ey S p w)=(z.hiOn s t T p).comp (z.ey T p w):=by
  rw [z.loOn_ey h hS ls hw,z.hiOn_ey h hT lt hw,z.lo_ey h hw]
theorem beam_commOn [FlightPage z] {A B}
    (ha:z.OkLocal (p:=p) A) (hb:z.OkLocal B)
    (ca:z.Coherent A) (cb:z.Coherent B)
    (co:∀ v σ,A v σ=B v (z.k.asHigh v k σ)):
    (z.beam s t p A B).comp (z.loOn s t S p) =
      (z.loOn s t S p).comp (z.fly S p .canon .canon A)∧
    (z.beam s t p A B).comp (z.hiOn s t T p) =
      (z.hiOn s t T p).comp (z.fly T p .canon .canon B):=by
  obtain ⟨e,f⟩:=z.beam_comm h ha hb ca cb co
  have m:=z.valid_canon
  constructor
  · rw [loOn,← Hom.comp_assoc,e,Hom.comp_assoc,Hom.comp_assoc,
      z.resY_fly hS ls h.has m m (z.flies_coherent ha ca le_rfl le_rfl S)]
  · rw [hiOn,← Hom.comp_assoc,f,Hom.comp_assoc,Hom.comp_assoc,
      z.resY_fly hT lt h.has m m (z.flies_coherent hb cb le_rfl le_rfl T)]
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.EllipticRank.QBar.Rebate
/-
# Height and grading with rebate
-/
section
noncomputable section
namespace QGauge
open NSA HX Growth
variable {G:Scale} {P:NSA.Obj.{0}} {labels:HFinset P} [G.Light labels] {D:G.R} {sigX:Sig G}
variable (q:QGauge G P labels D sigX) {A B:sigX.Wire}
@[simp] theorem ht_bot:q.ht (⊥:q.C.Zone A)=0:=q.ht_isWeight.bot
theorem ht_nonneg (U:q.C.Zone A):0≤q.ht U:=q.ht_isWeight.nonneg U
theorem ht_image_le (U:q.C.Zone A) (f:sigX.Arr A B):
    q.ht (U.image f)≤q.ht U:=
  (q.ht_isWeight).image_le U f
theorem ht_prod (U:q.C.Zone A) (V:q.C.Zone B):
    q.ht (U.prod V)=q.ht U + q.ht V:=
  (q.ht_isWeight).prod U V
theorem ht_pi {I:NSA.Obj.{0}} [G.Small I] {W:I→sigX.Wire}
    (U:∀ i,q.C.Zone (W i)) (hW:Legal W:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hU:Legal U:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
    q.ht (Zone.pi U)=Scale.sum (fun i=>q.ht (U i)):=
  (q.ht_isWeight).pi U hW hU
private theorem joint_image {G:Scale} {kx:Sig G} {C:HX G kx} {A B:kx.Wire}
    (U:C.Zone A) (V:C.Zone B) (f:kx.Arr A B):
    (U.prod V).image (f.comp (Knobs.fst A B) + Knobs.snd A B)=U.image f ⊔ V:=by
  apply Zone.ext;intro x
  simp [Zone.mem_sup,Zone.mem_image,Pin.exists_pair]
  aesop
private theorem joint_kernel {G:Scale} {kx:Sig G} {C:HX G kx} {A B:kx.Wire}
    (U:C.Zone A) (V:C.Zone B) (f:kx.Arr A B):
    ((U.prod V).ker (f.comp (Knobs.fst A B) + Knobs.snd A B)).image (Knobs.fst A B) =
    U.whereIn f V:=by
  apply Zone.ext;intro x
  simp [Zone.mem_image,Pin.exists_pair,add_eq_zero_iff_neg_eq]
/- Grading on pairs. -/
theorem ht_whereIn
    (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B):
    q.ht (U.whereIn f V) + q.ht (U.image f ⊔ V) +
      Scale.sumOn labels (fun p=>
        D * (U.image f).leak V - ((q.red p U).image f).leak (q.red p V))≤
    (1+q.δ) * (q.ht U + q.ht V):=by
  have g:=q.ht_grade (U.prod V) (f.comp (Knobs.fst A B) + Knobs.snd A B)
  simp_rw [QBar.red_prod,joint_image,ht_prod] at g
  apply le_trans _ g
  apply add_le_add
  · rw [← joint_kernel]
    exact add_le_add_left (q.ht_image_le ..) _
  · refine Scale.sumOn_mono (G:=G) labels ?_ ?_ fun p hp=>?_
    · refine legal_fun fun I p h=>?_
      have a:=((q.legal_red.map h).app (legal_all A).plot).app (legal_all U).plot
      have b:=((q.legal_red.map h).app (legal_all B).plot).app (legal_all V).plot
      have i:=(((Zone.legal_image.map (legal_all A).plot).app (legal_all B).plot).app a).app (legal_all f).plot
      exact (Scale.legal_sub.map (legal_all (D * (U.image f).leak V)).plot).app
        (((Zone.legal_leak.map (legal_all B).plot).app i).app b)
    · refine legal_fun fun I p h=>?_
      have a:=((q.legal_red.map h).app (legal_all A).plot).app (legal_all U).plot
      have b:=((q.legal_red.map h).app (legal_all B).plot).app (legal_all V).plot
      have i:=(((Zone.legal_image.map (legal_all A).plot).app (legal_all B).plot).app a).app (legal_all f).plot
      exact (Scale.legal_sub.map (legal_all (D * (U.image f ⊔ V).dim)).plot).app
        ((Zone.legal_dim.map (legal_all B).plot).app (((Zone.legal_sup.map (legal_all B).plot).app i).app b))
    rw [Zone.leak_eq,Zone.leak_eq,q.dim_red_pos hp]
    exact le_of_eq (by ring)
theorem ht_whereIn_plain (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B):
    q.ht (U.whereIn f V) + q.ht (U.image f ⊔ V)≤q.ht U + q.ht V:=by
  have g:=q.ht_isWeight.grade (U.prod V) (f.comp (Knobs.fst A B) + Knobs.snd A B)
  rw [joint_image,ht_prod] at g
  rw [← joint_kernel]
  apply le_trans _ g
  exact add_le_add_left (q.ht_image_le ..) _
end QGauge
end
end
-- Unit OAI.NumberTheory.EllipticRank.QBar.Flat
section
noncomputable section
section
open NSA HX Growth
namespace HX.Zone
variable {G:Scale} {kx:Sig G} {C:HX G kx} {A:kx.Wire}
@[simp] theorem whereIn_id (U V:C.Zone A):
    U.whereIn (Knobs.id A) V=U ⊓ V:=by apply Zone.ext;intro x;simp
@[simp] theorem image_knob_id (U:C.Zone A):
    U.image (Knobs.id A)=U:=by apply Zone.ext;intro x;simp [mem_image]
end HX.Zone
namespace QGauge
variable {G:Scale} {P:NSA.Obj.{0}} {labels:HFinset P} [G.Light labels]
variable {D:G.R} {sigX:Sig G}
variable (q:QGauge G P labels D sigX) {A B:sigX.Wire}
theorem gap_one_nonneg {p} (hp:p ∈ labels) (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B):
    0≤D * (U.image f).leak V - ((q.red p U).image f).leak (q.red p V):=by
  rw [sub_nonneg]
  simpa only [QBar.active,ite_eq_left hp] using q.leak_image_red_le p U f V
theorem rebate_one {p} (hp:p ∈ labels) (U:q.C.Zone A) (f:sigX.Arr A B) (V:q.C.Zone B):
    D * (U.image f).leak V - ((q.red p U).image f).leak (q.red p V)≤
      (1+q.δ) * (q.ht U + q.ht V):=by
  refine le_trans ?_ (q.ht_whereIn U f V)
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (q.ht_nonneg _) (q.ht_nonneg _)))
  exact Scale.single_le_sumOn (G:=G) labels ((fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (D * (U.image f).leak V) J)) (Plot.app (Plot.app (Plot.app (Zone.legal_leak J) (legal_auto B J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto A J)) (legal_auto B J)) (Plot.app (Plot.app (Plot.app (q.legal_red J) a) (legal_auto A J)) (legal_auto U J))) (legal_auto f J))) (Plot.app (Plot.app (Plot.app (q.legal_red J) a) (legal_auto B J)) (legal_auto V J))))) (fun _ h=>q.gap_one_nonneg h U f V) hp
section
variable {U:q.C.Zone A} {V:q.C.Zone B}
variable (hu:q.ht U=0) (hv:q.ht V=0) (f:sigX.Arr A B)
include hu hv
theorem ht_zero_whereIn:q.ht (U.whereIn f V)=0:=by
  linarith only [q.ht_whereIn_plain U f V,hu,hv,q.ht_nonneg (U.whereIn f V),
    q.ht_nonneg (U.image f ⊔ V)]
theorem ht_zero_image_sup:q.ht (U.image f ⊔ V)=0:=by
  linarith only [q.ht_whereIn_plain U f V,hu,hv,q.ht_nonneg (U.whereIn f V),
    q.ht_nonneg (U.image f ⊔ V)]
variable {p} (hp:p ∈ labels)
include hp
theorem red_leak:
    ((q.red p U).image f).leak (q.red p V)=D * (U.image f).leak V:=by
  refine sub_eq_zero.mp (le_antisymm ?_ (q.gap_one_nonneg hp U f V)) |>.symm
  simpa [hu,hv] using q.rebate_one hp U f V
theorem red_whereIn:
    q.red p (U.whereIn f V)=(q.red p U).whereIn f (q.red p V):=by
  refine Zone.eq_of_le_of_dim_ge (q.red_whereIn_le ..) ?_
  rw [Zone.dim_whereIn,q.red_leak hu hv f hp,q.dim_red_pos hp,
      q.dim_red_pos hp,Zone.dim_whereIn,mul_sub]
theorem red_image_sup:
    q.red p (U.image f ⊔ V)=(q.red p U).image f ⊔ q.red p V:=by
  refine Eq.symm (Zone.eq_of_le_of_dim_ge (sup_le (q.red_carries p U f _ le_sup_left)
    (q.red_mono p le_sup_right)) ?_)
  rw [q.dim_red_pos hp]
  have h:=q.red_leak hu hv f hp
  rw [Zone.leak_eq,q.dim_red_pos hp,Zone.leak_eq,mul_sub] at h
  exact le_of_eq (sub_left_inj.mp h.symm)
end
variable {U V:q.C.Zone A} (hu:q.ht U=0) (hv:q.ht V=0)
include hu hv
theorem ht_zero_inf:q.ht (U ⊓ V)=0:=by simpa using q.ht_zero_whereIn hu hv (Knobs.id A)
theorem ht_zero_sup:q.ht (U ⊔ V)=0:=by simpa using q.ht_zero_image_sup hu hv (Knobs.id A)
variable {p} (hp:p ∈ labels)
include hp
theorem red_inf:q.red p (U ⊓ V)=q.red p U ⊓ q.red p V:=by
  simpa using q.red_whereIn hu hv (Knobs.id A) hp
theorem red_sup:q.red p (U ⊔ V)=q.red p U ⊔ q.red p V:=by
  simpa using q.red_image_sup hu hv (Knobs.id A) hp
end QGauge
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.NSA.Named
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Standard
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Slice
section
noncomputable section
namespace Square
open NSA Growth
open HX
namespace Plates
variable {plain:Bool} (z:Plates plain) [SectionPage z]
theorem free_V₂_mass {p x} (hp:z.Has p) (hx:z.Width x):
    (z.V₂ x p).Free (2*z.B) (z.unit * z.G.res x):=by
  rw [← z.dim_V_mass hx];exact z.free_V₂_dim hp _
theorem free_Vy_mass {p x} (hp:z.Has p) (hx:z.Width x):
    (z.Vy x p).Free z.B (z.unit * z.G.res x):=by
  rw [← z.dim_V_mass hx];exact z.free_Vy_dim hp _
variable {p:HPrime} (hp:z.Has p)
include hp
theorem vy_crop {x y A} (h:z.Pass x y A):
    z.vy p x y A=(z.vy₂ p x y A).crop (z.B/2) z.B:=by
  obtain ⟨_,e⟩:=z.slice_vy hp h
  refine Hom.crop_ext _ _ (fun a=>?_)
  erw [Hom.crop_proj]
  simpa only [Hom.comp_apply] using! Hom.congr e.symm a
theorem vy_one {x} (hx:z.Width x):z.vy p x x 1=Hom.id _:=by
  rw [z.vy_crop hp hx.diag,z.vy₂_one hp hx,Hom.crop_id]
  rfl
theorem vy_mul {x y w A B} (h:z.Pass y w A) (j:z.Pass x y B):
    z.vy p x w (A*B)=(z.vy p y w A).comp (z.vy p x y B):=by
  rw [z.vy_crop hp (h.mul j),z.vy_crop hp h,z.vy_crop hp j,z.vy₂_mul hp h j,Hom.crop_comp] <;> rfl
theorem vy_add {x y A B} (h:z.Pass x y A) (j:z.Pass x y B):
    z.vy p x y (A+B)=z.vy p x y A + z.vy p x y B:=by
  rw [z.vy_crop hp (h.add j),z.vy_crop hp h,z.vy_crop hp j,z.vy₂_add hp h j,Hom.crop_add] <;> rfl
theorem vy_neg {x y A} (h:z.Pass x y A):
    z.vy p x y (-A) = -z.vy p x y A:=by
  rw [z.vy_crop hp h.neg,z.vy_crop hp h,z.vy₂_neg hp h,Hom.crop_neg] <;> rfl
theorem vy_zero {x y} (h:z.Pass x y 0):z.vy p x y 0=0:=by
  rw [z.vy_crop hp h,z.vy₂_zero hp h,Hom.crop_zero] <;> rfl
omit hp in
theorem vx_nat_inj {x y} {m:(NSA.fixed Nat)} (hx:z.Width x) (hy:z.Width y) (pos:0 < m)
    (h:PL27 (z.sharp.v) (x + z.logSize m) (y)):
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
  have e:1 * (z.natMat m)=z.natMat m:=by
    rw [← z.scalar_one,Params.natMat,← z.scalar_mul]
    congr 1
    obtain ⟨_,_,_,g,v⟩:=NSA.Pin27.bundle StationField.K z.k (z.k.nn m)
    exact ((NF.rep_fieldMul g (NF.rep_fieldOne g) v).eq_iff v).mpr (.of_forall fun _=>one_mul _)
  rw [← e,z.vx_mul a b]
  refine (z.vx_inc_inj a).comp ?_
  intro s u v eq
  have:=k.1 (x:=HX.Obj.El.pair 0 u) (x':=HX.Obj.El.pair 0 v) (by simp [eq])
  simpa using congrArg HX.Obj.El.snd this
theorem vy₂_inj {x y A} (h:z.Pass x y A) (hx:(z.vx x y A).Injective):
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
theorem vy_inj {x y A} (h:z.Pass x y A) (hx:(z.vx x y A).Injective):
    (z.vy p x y A).Injective:=by
  rw [z.vy_crop hp h]
  exact (z.vy₂_inj hp h hx).crop _ _ (z.free_V₂_dim hp _) (z.free_V₂_dim hp _)
end Plates
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.API
section
noncomputable section
namespace Square
open NSA Growth
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Budget
section
noncomputable section
namespace Square
open NSA Growth
open HMeasure
variable {G g:Scale} {I:NSA.Obj}
theorem budget_reval (μ:HMeasure I) [SlimSupport μ]
    [G.ModMass μ] [g.ModMass μ] {f:I→G.R}
    (b:∀ i ∈ supp μ,g.Mod (f i))
    (hf:Legal f:=by
      first
      | assumption
      | exact legal_fun fun _ _ _=>(legal_all _).plot
      | exact legal_fun fun _ _ h=>HX.Obj.legal_dim.map (Legal.map (by assumption) h)):
    g.Mod (reval μ f):=by
  rcases le_total G g with r|r
  · exact (reval μ f).mod.mono r
  obtain ⟨a,ha⟩:=hf.approxRes_on μ
  have h:=reval_approx_on μ (legal_ieval_const a) ha
  have bm:=heval_mod μ (G:=g) (f:=ieval a) (legal_ieval_const a) (by
    intro i hi
    have u:G.Tiny (a i - (f i).val):=ha i hi
    simpa only [sub_add_cancel] using (u.mono r).mod.add (b i hi))
  have u:G.Tiny (heval μ (ieval a) - (reval μ f).val):=h
  simpa only [sub_sub_cancel] using bm.sub (u.mono r).mod
theorem budget_sumOn (s:HFinset I)
    [G.Light s] [g.Light s] {f:I→G.R}
    (b:∀ i ∈ s,g.Mod (f i))
    (hf:Legal f:=by
      first
      | assumption
      | exact legal_fun fun _ _ _=>(legal_all _).plot
      | exact legal_fun fun _ _ h=>HX.Obj.legal_dim.map (Legal.map (by assumption) h)):
    g.Mod (Scale.sumOn s f):=
  letI:=Scale.count_slim G s
  budget_reval (count s) (by simpa [supp_count] using b) hf
theorem budget_sum
    [G.Small I] [g.Small I] {f:I→G.R}
    (b:∀ i,g.Mod (f i))
    (hf:Legal f:=by
      first
      | assumption
      | exact legal_fun fun _ _ _=>(legal_all _).plot
      | exact legal_fun fun _ _ h=>HX.Obj.legal_dim.map (Legal.map (by assumption) h)):
    g.Mod (Scale.sum f):=
  budget_sumOn _ (fun i _=>b i) hf
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Swatch
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
/- Legal assignment of modes at all primes (values at omitted
primes usually immaterial). -/
structure Swatch where
  atP:HPrime→Mode
  legal:Legal atP:=by
    first
    | assumption
    | exact legal_fun fun _ _ _=>(legal_all _).plot
    | apply legal_fun
      intro _ _ h
      refine plot_ite (((legal_internal_eq.map (legal_all (fixed Nat.Primes)).plot).app h).app
        (legal_all _).plot) (legal_all _).plot ?_
      exact (Swatch.legal _).map h
namespace Swatch
instance:CoeFun Swatch (fun _=>HPrime→Mode):=⟨atP⟩
abbrev spaceOf (α:Type*) {S} [Law α S]:=S
instance:Law Swatch (spaceOf (HPrime→Mode)):=
  Law.pull atP
instance:AllLegal Swatch:=⟨fun M=>M.legal⟩
theorem legal_atP:Legal atP:=legal_fun (fun _ _ h=>h)
theorem legal_mk:Legal @mk:=by
  refine legal_fun fun SI0 oI0 hI0=>?_
  refine plot_fun fun I rI1 g k=>?_
  let f:=fun i₀:I=>oI0 (rI1 i₀)
  have h:Plot f:=(hI0.reindex rI1)
  exact h
theorem ext (M N:Swatch) (h:∀ p,M p=N p):M=N:=by
  cases M;cases N
  simp;exact funext h
def const (m:Mode):Swatch:={ atP:=fun _=>m }
open Classical in
private theorem plots {I:Probe} {M:I→Swatch} {p q:I→HPrime} {e:I→Hy ℤ}
    (a:Plot M) (b:Plot p) (c:Plot e) (d:Plot q):
    Plot (fun i=>if q i=p i then ((M i) (q i)).twist (e i) else (M i) (q i)):=by
  have m:=(legal_atP.map a).app d
  have w:=((legal_internal_eq.map (legal_all (fixed Nat.Primes)).plot).app d).app b
  refine plot_ite w ?_ m
  unfold Mode.twist
  exact Lift.plot_map₂ (fun (u:Gauge) (t:ℤ)=>(⟨u.shape,u.shift+t⟩:Gauge)) m c
open Classical in
def twist (M:Swatch) (p:HPrime) (e:(NSA.fixed Int)):Swatch:=
  { atP:=fun q=>if q=p then (M q).twist e else M q
    legal:=legal_fun fun _ _ h=>plots (legal_all M).plot (legal_all p).plot (legal_all e).plot h }
abbrev canon:=const .canon
abbrev sep:=const .sep
abbrev ratio:=const .ratio
theorem legal_const:Legal const:=by
  refine legal_fun fun I m h=>?_
  change Plot (fun i=>(const (m i)).atP)
  exact plot_fun fun _ r _ _=>h.reindex r
theorem legal_twist:Legal twist:=by
  refine legal_fun fun I M h=>plot_fun fun J r p a=>plot_fun fun K s e b=>?_
  change Plot (fun i=>(twist (M (r (s i))) (p (s i)) (e i)).atP)
  exact plot_fun fun _ u _ c=>plots (((h.reindex r).reindex s).reindex u)
    ((a.reindex s).reindex u) (b.reindex u) c
@[simp] theorem const_at (m:Mode) (p:HPrime):const m p=m:=rfl
@[simp] theorem canon_at (p:HPrime):canon p=.canon:=rfl
@[simp] theorem sep_at (p:HPrime):sep p=.sep:=rfl
@[simp] theorem ratio_at (p:HPrime):ratio p=.ratio:=rfl
variable (M:Swatch)
open Classical in
theorem twist_at (p e q):
    M.twist p e q=if q=p then (M q).twist e else M q:=rfl
@[simp] theorem twist_at_self (p e):M.twist p e p=(M p).twist e:=by simp [twist_at]
theorem twist_at_ne {p q} (h:q ≠ p) (e):M.twist p e q=M q:=by simp [twist_at,h]
@[simp] theorem twist_zero (p):M.twist p 0=M:=by apply Swatch.ext;intro q;simp [twist_at]
theorem twist_add (p e f):M.twist p (e+f)=(M.twist p e).twist p f:=by
  apply Swatch.ext;intro q;simp only [twist_at];split
  · exact Mode.twist_add ..
  · rfl
private theorem pairmin (M N:Swatch):
    Legal (fun p=>Mode.ratio.twist (min (M p).shift (N p).shift)):=by
      refine legal_fun fun I p hp=>?_
      have t:=Lift.plot_map₂ (min:ℤ→ℤ→ℤ)
        (Lift.plot_map Gauge.shift (M.legal.map hp)) (Lift.plot_map Gauge.shift (N.legal.map hp))
      exact Lift.plot_map₂ (fun (u:Gauge) v=>(⟨u.shape,u.shift+v⟩:Gauge))
        (legal_all Mode.ratio).plot t
private theorem pairmax (M N:Swatch):
    Legal (fun p=>Mode.canon.twist (max (M p).shift (N p).shift)):=by
      refine legal_fun fun I p hp=>?_
      have t:=Lift.plot_map₂ (max:ℤ→ℤ→ℤ)
        (Lift.plot_map Gauge.shift (M.legal.map hp)) (Lift.plot_map Gauge.shift (N.legal.map hp))
      exact Lift.plot_map₂ (fun (u:Gauge) v=>(⟨u.shape,u.shift+v⟩:Gauge))
        (legal_all Mode.canon).plot t
end Swatch
namespace Station
open Params Chassis Sheets Plates Trial Factory
/- Valid at all retained primes. -/
def Worn (z:Station) (M:Swatch):Prop:=∀ p,z.Has p→z.Valid (M p)
variable {z:Station} {M N:Swatch}
end Station
section
open Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station} {M N:Swatch}
theorem Params.Valid.worn {m} (h:z.Valid m):z.Worn (.const m):=fun _ _=>h
end
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station} {M N:Swatch}
theorem worn_canon (z:Station):z.Worn .canon:=z.valid_canon.worn
theorem worn_sep (z:Station):z.Worn .sep:=z.valid_sep.worn
theorem worn_ratio (z:Station):z.Worn .ratio:=z.valid_ratio.worn
theorem Worn.twist (h:z.Worn M) (p:HPrime) {e} (he:z.d.Mod (z.load e)):
    z.Worn (M.twist p e):=by
  intro q hq;rw [Swatch.twist_at];split
  · exact (h q hq).twist he
  · exact h q hq
/- Global subordination (not including validity). -/
def Under (z:Station) (s:Slot) (M N:Swatch):Prop:=
  ∀ p,z.Has p→z.Sub s p (M p) (N p)
variable {s:Slot}
theorem under_refl (z:Station) (s:Slot) (M:Swatch):z.Under s M M:=
  fun _ _=>z.sub_refl ..
theorem Under.trans (h:z.Under s M N) {O} (k:z.Under s N O):
    z.Under s M O:=fun p hp=>(h p hp).trans (k p hp)
theorem Under.twist (h:z.Under s M N) (p e):
    z.Under s (M.twist p e) (N.twist p e):=by
  intro q hq;rw [Swatch.twist_at,Swatch.twist_at];split
  · exact (h q hq).twist e
  · exact h q hq
theorem under_sep (z:Station) (s:Slot):z.Under s .canon .sep:=
  fun _ _=>z.sub_shape Mode.sep.shape_min (by simp) _ _
theorem under_ratio (z:Station) (s:Slot):z.Under s .sep .ratio:=
  fun _ _=>z.sub_shape Mode.sep.shape_max (by simp) _ _
theorem common_upper (s:Slot) (hm:z.Worn M) (hn:z.Worn N):
    ∃ O,z.Worn O∧z.Under s M O∧z.Under s N O:=by
  refine ⟨{ atP:=fun p=>Mode.ratio.twist (min (M p).shift (N p).shift),legal:=Swatch.pairmin M N },?_,?_,?_⟩
  · intro p hp
    apply z.valid_ratio.twist
    rcases min_choice (M p).shift (N p).shift with e|e
    · rw [e];exact hm p hp
    · rw [e];exact hn p hp
  · intro p _
    exact z.sub_shape (by simp;exact Mode.shape_max _) (by simp) _ _
  · intro p _
    exact z.sub_shape (by simp;exact Mode.shape_max _) (by simp) _ _
theorem common_lower (s:Slot) (hm:z.Worn M) (hn:z.Worn N):
    ∃ O,z.Worn O∧z.Under s O M∧z.Under s O N:=by
  refine ⟨{ atP:=fun p=>Mode.canon.twist (max (M p).shift (N p).shift),legal:=Swatch.pairmax M N },?_,?_,?_⟩
  · intro p hp
    apply z.valid_canon.twist
    rcases max_choice (M p).shift (N p).shift with e|e
    · rw [e];exact hm p hp
    · rw [e];exact hn p hp
  · intro p _
    exact z.sub_shape (by simp;exact Mode.shape_min _) (by simp) _ _
  · intro p _
    exact z.sub_shape (by simp;exact Mode.shape_min _) (by simp) _ _
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Index
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open Classical in
private theorem spike29 {G:Scale} (p:HPrime) (x:G.R):
    Legal (fun q:HPrime=>if p=q then x else 0):=
  legal_fun fun _ _ h=>plot_ite (((legal_internal_eq.map (legal_all (fixed Nat.Primes)).plot).app
    (legal_all p).plot).app h) (legal_all x).plot (legal_all _).plot
private theorem sub29 {G:Scale} {x y:HPrime→G.R} (p:Legal x) (q:Legal y):
    Legal (fun i=>x i-y i):=
  legal_fun fun _ _ h=>(Scale.legal_sub.map (p.map h)).app (q.map h)
private theorem costSum29 {plain:Bool} (z:Plates plain):
    Legal (fun (s:Slot) (M:Swatch)=>Scale.sumOn z.primes (fun p=>z.cost s p (M p))):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>?_
  apply (((Scale.legal_sumOn.map (legal_all hPrimes).plot).app
    (legal_all z.primes).plot).app (plot_proof _)).app
  refine plot_fun fun _ u _ c=>?_
  exact ((z.legal_cost.map ((a.reindex r).reindex u)).app c).app
    ((Swatch.legal_atP.map (b.reindex u)).app c)
private theorem leak29 {G:Scale} {k:HX.Sig G} {C:HX G k} {X Y:HPrime→C.Obj}
    {f:∀ i,HX.Hom (X i) (Y i)} (a:Legal X) (b:Legal Y) (h:Legal f):
    Legal (fun i=>(⊤:(Y i).Sub).leak (f i).range):=by
  refine legal_fun fun _ _ u=>?_
  exact ((Sub.legal_leak.map (b.map u)).app (Sub.legal_top.map (b.map u))).app
    (((Hom.legal_range.map (a.map u)).app (b.map u)).app (h.map u))
private theorem sep29 {G:Scale} {s:HFinset hPrimes} [G.Light s] {a:Hy ℝ} {f:HPrime→G.R}
    {g:HPrime→Hy ℝ} (hf:Legal f) (l:Legal g) (m:G.Mod a) (h:∀ p,G.Mod (g p))
    (b:G.Mod (2*hsumOn s g)) (e:∀ p∈s,f p≤G.res (a*g p)):
    Scale.sumOn s f≤G.res (a*hsumOn s g):=by
  have t:=Scale.legal_res_of_mod l h
  have u:G.Mod (hsumOn s g):=by
    have v:G.Mod (2:Hy ℝ)⁻¹:=(HasSt.inv (HasSt.ofNat (K:=Hy ℝ) 2) (by norm_num)).bdd.weaken
    simpa only [←mul_assoc,inv_mul_cancel₀ (by norm_num:(2:Hy ℝ)≠0),one_mul] using v.mul b
  rw [Scale.res_mul m u,←Scale.sumOn_res s l (fun p _=>h p),←Scale.sumOn_mul s _ t]
  refine Scale.sumOn_mono s hf (legal_fun fun _ _ k=>(Scale.legal_mul.map (legal_all _).plot).app (t.map k)) ?_
  intro p hp
  rw [←Scale.res_mul m (h p)]
  exact e p hp
namespace Station
open Params Chassis Sheets Plates Trial Factory
/- Total volume shift. -/
def index (z:Station) (s:Slot) (M:Swatch):z.G.R:=
  Scale.sumOn z.primes (fun p=>z.cost s p (M p))
private theorem legalCost29 (z:Station) (s:Slot) (M:Swatch):
    Legal (fun p=>z.cost s p (M p)):=
  legal_fun fun _ _ h=>((z.legal_cost.map (legal_all s).plot).app h).app (M.legal.map h)
theorem legal_index (z:Station):Legal z.index:=costSum29 z.toPlates
abbrev change (z:Station) (s:Slot) (M N:Swatch) (p:HPrime):=
  z.changeY s p (M p) (N p)
theorem legal_change (z:Station):Legal z.change:=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=>plot_fun fun _ v _ d=>?_
  have t:=(z.legal_changeY.map (((a.reindex r).reindex u).reindex v)).app d
  exact (t.app ((Swatch.legal_atP.map ((b.reindex u).reindex v)).app d)).app
    ((Swatch.legal_atP.map (c.reindex v)).app d)
variable (z:Station) {s:Slot} {M N:Swatch}
theorem index_canon (hs:z.Live s):z.index s .canon=0:=by
  simp only [index,Swatch.canon_at]
  rw [Scale.sumOn_congr _ (g:=fun _=>0) (h:=fun p hp=>z.cost_canon hs hp)]
  · have:=Scale.count_slim z.G z.primes
    exact NSA.reval_zero _
  all_goals first | exact legalCost29 z s .canon | exact legal_fun fun _ _ _=>(legal_all _).plot
theorem index_twist (hs:z.Live s) (hm:z.Worn M)
    {p e} (hp:z.Has p) (he:z.d.Mod (z.load e)):
    z.index s (M.twist p e)=z.index s M - z.G.res (z.fare p e * s.nu):=by
  unfold index
  have t:=spike29 p (z.G.res (z.fare p e*s.nu))
  have u:=legalCost29 z s M
  rw [← Scale.sumOn_spike z.primes hp (z.G.res (z.fare p e*s.nu)),← Scale.sumOn_sub z.primes u t]
  · refine Scale.sumOn_congr z.primes (legalCost29 z s (M.twist p e)) (sub29 u t) fun q _=>?_
    split
    · subst q
      rw [Swatch.twist_at_self,z.cost_twist hs hp (hm p hp) he]
    · rw [Swatch.twist_at_ne _ (Ne.symm ‹_›),sub_zero]
theorem index_change (hs:z.Live s) (hm:z.Worn M) (hn:z.Worn N)
    (h:z.Under s M N):
    z.index s N - z.index s M =
      Scale.sumOn z.primes (fun p=>(⊤:(z.Y s p (N p)).Sub).leak
        (z.changeY s p (M p) (N p)).range):=by
  unfold index
  have u:=legalCost29 z s N
  have v:=legalCost29 z s M
  have y (P:Swatch):Legal (fun p=>z.Y s p (P p)):=
    legal_fun fun _ _ h=>((z.legal_Y.map (legal_all s).plot).app h).app (P.legal.map h)
  have t:=((z.legal_change.app (legal_all s)).app (legal_all M)).app (legal_all N)
  rw [← Scale.sumOn_sub z.primes u v]
  · refine Scale.sumOn_congr z.primes (sub29 u v) (leak29 (y M) (y N) t) fun p hp=>?_
    rw [Sub.leak,top_inf_eq,Sub.dim_top,(z.free_Y hs hp (hn p hp)).dim,
      z.dim_changeY hs hp (hm p hp) (hn p hp) (h p hp),sub_sub_cancel]
theorem mod_index (hs:z.Live s) (hm:z.Worn M):
    z.d.Mod (z.index s M):=by
  have:z.d.Light z.primes:=⟨(z.u.light_mod z.primes).mono z.gaps_d.1.le⟩
  exact budget_sumOn z.primes (f:=fun p=>z.cost s p (M p)) (G:=z.G)
    (fun p hp=>z.mod_cost hs hp (hm p hp)) (legalCost29 z s M)
lemma coal_lt (p:HPrime):z.u.Mod (z.coal p):=by
  by_cases h:z.Has p
  · rw [Params.coal,Params.coal_eq];exact z.coal29 (z.mod_diff p) (z.log_mod p h)
  · have a:z.k.diff p=0:=z.k.diff_zero (mt (z.fits.ram p) h)
    rw [Params.coal,Params.coal_eq,ite_eq_left a]
    exact z.u.mod_zero
def ash:=2 * hsumOn z.primes z.coal
theorem ash_bounds:0≤z.ash∧z.u.Mod z.ash:=by
  letI:=Scale.count_slim z.G z.primes
  have a:z.u.Mod (hsumOn z.primes z.coal):=by
    apply heval_mod
    · exact z.legalCoal29
    · exact fun p _=>z.coal_lt p
  have b:0≤hsumOn z.primes z.coal:=by
    unfold hsumOn
    rw [← heval_zero (μ:=HMeasure.count z.primes)]
    exact heval_mono _ (legal_fun fun _ _ _=>(legal_all _).plot) z.legalCoal29 (fun p=>(z.coal_bounds p).1)
  exact ⟨mul_nonneg zero_le_two b,(show z.u.Mod 2 from (HasSt.ofNat (K:=Hy ℝ) 2).bdd.weaken).mul a⟩
theorem index_sep (hs:z.Live s):
    z.index s .sep≤z.G.res (s.t * s.nu * z.ash / 2):=by
  unfold ash
  rw [show s.t*s.nu*(2*hsumOn z.primes z.coal)/2=s.t*s.nu*hsumOn z.primes z.coal from by ring]
  refine sep29 (legalCost29 z s .sep) z.legalCoal29 (z.slotMod29 hs)
    (fun p=>(z.coal_lt p).mono z.diff_scale) (z.ash_bounds.2.mono z.diff_scale) ?_
  intro p hp
  rw [Swatch.sep_at]
  exact z.cost_sep_le hs hp
end Station
end Square
end
end
end OAI.NumberTheory.RankCircuits
