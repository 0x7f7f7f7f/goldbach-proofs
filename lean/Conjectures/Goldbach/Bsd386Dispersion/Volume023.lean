import Conjectures.Goldbach.Bsd386Dispersion.Volume009
import Conjectures.Goldbach.Bsd386Dispersion.Volume022
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Regular
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.Algebra.Algebra.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open CategoryTheory
open Representation
namespace CurveBSD.BSD.Common
namespace CRep
open Representation Representation Topology CategoryTheory
variable {R H G:Type} [CommRing R] [Group H] [Group G]
 [TopologicalSpace H] [TopologicalSpace G]
variable (φ:H →ₜ* G) (hφ:IsOpenEmbedding φ) (X:CRep R H)
variable [IsTopologicalGroup G]
include hφ in
lemma continuous_coind_eval:
  Continuous (fun p:coindV φ.toMonoidHom X.ρ×G => p.1.1 p.2):=by
 apply continuous_iff_continuousAt.mpr
 rintro ⟨f,g⟩
 let j:=Prod.map (id:coindV φ.toMonoidHom X.ρ → _) (fun h => φ h*g)
 have hj:IsOpenEmbedding j:=
  IsOpenEmbedding.id.prodMap ((Homeomorph.mulRight g).isOpenEmbedding.comp hφ)
 have hp:j (f,1)=(f,g):=by simp [j]
 have eqn:(fun p:coindV φ.toMonoidHom X.ρ×G => p.1.1 p.2)∘j =
   (fun p => X.ρ p.2 (p.1.1 g)):=funext fun p => p.1.2 p.2 g
 rw [← hp, ← hj.continuousAt_iff,eqn]
 exact (continuous_ρ continuous_snd
  ((continuous_apply g).comp (continuous_subtype_val.comp continuous_fst))).continuousAt
abbrev coind:CRep R G:=
 letI:ContinuousConstSMul R (coindV φ.toMonoidHom X.ρ):=
  ⟨fun c => (continuous_induced_rng (f:=Subtype.val)).mpr
   (continuous_subtype_val.const_smul c)⟩
 of (Representation.coind φ.toMonoidHom X.ρ) <|
  (continuous_induced_rng (f:=Subtype.val)).mpr <| continuous_pi fun g =>
   (continuous_coind_eval φ hφ X).comp
    (continuous_snd.prodMk ((continuous_const (y:=g)).mul continuous_fst))
def coindEval:(X.coind φ hφ).res φ ⟶ X where
 hom:=(LinearMap.proj 1).comp (coindV φ.toMonoidHom X.ρ).subtype
 comm h f:=by
  change f.1 (1*φ h)=X.ρ h (f.1 1)
  rw [one_mul, ← f.2,mul_one]
  rfl
 cont:=(continuous_apply 1).comp continuous_subtype_val
variable {X}
def coindLift {Y:CRep R G} (u:Y.res φ ⟶ X):Y ⟶ X.coind φ hφ where
 hom:=(LinearMap.pi (fun g => u.hom.comp (Y.ρ g))).codRestrict _ fun y h g => by
  change u (Y.ρ (_*g) y)=_
  rw [map_mul,Module.End.mul_apply]
  exact u.comm h (Y.ρ g y)
 comm g y:=by
  ext h
  change u (Y.ρ h (Y.ρ g y))=u (Y.ρ (h*g) y)
  rw [map_mul,Module.End.mul_apply]
 cont:=(continuous_induced_rng (f:=Subtype.val)).mpr
  (continuous_pi fun g => continuous_hom u
   (continuous_ρ (X:=Y) (continuous_const (y:=g)) continuous_id'))
def Hom.coind {X':CRep R H} (u:X ⟶ X'):
  X.coind φ hφ ⟶ X'.coind φ hφ where
 hom:=(u.hom.compLeft G).restrict fun f hf h g => by
  change u (f _)=_
  rw [hf]
  exact u.comm h (f g)
 comm _ _:=rfl
 cont:=(continuous_induced_rng (f:=Subtype.val)).mpr
  (continuous_pi fun g => continuous_hom u ((continuous_apply g).comp continuous_subtype_val))
abbrev coindFunctor:CRep R H ⥤ CRep R G where
 obj X:=coind φ hφ X
 map u:=Hom.coind φ hφ u
 map_id _:=by exact hom_ext fun _ => rfl
 map_comp _ _:=by exact hom_ext fun _ => rfl
instance:(coindFunctor (R:=R) φ hφ).Additive where
 map_add:=by intros; exact hom_ext fun _ => rfl
variable (X)
end CRep
end CurveBSD.BSD.Common
end
noncomputable section
section
open CategoryTheory
open Representation
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory Topology Function Representation Representation
variable {R H G:Type} [CommRing R] [Group H] [Group G]
 [TopologicalSpace H] [TopologicalSpace G] (φ:H →ₜ* G)
section Unit
variable (hφ:IsOpenEmbedding φ) (X:CRep R H)
open Classical in
private def unitAux (g:G):X →ₗ[R] X:=
 if h : ∃ t,φ t=g then X.ρ h.choose else 0
include hφ in
private lemma unitAux_pos (t:H):unitAux φ X (φ t)=X.ρ t:=by
 unfold unitAux
 split
 · rename_i h
   rw [hφ.injective h.choose_spec]
 · rename_i h
   exact (h ⟨_,rfl⟩).elim
private lemma unitAux_neg (g:G) (h:g∉φ.toMonoidHom.range):
  unitAux φ X g=0:=
 dite_eq_right h
variable [IsTopologicalGroup G]
def coindUnit:X ⟶ (X.coind φ hφ).res φ where
 hom:=(LinearMap.pi (unitAux φ X)).codRestrict _ fun x t g => by
  change unitAux φ X (φ t*g) x=X.ρ t (unitAux φ X g x)
  by_cases hg:g∈φ.toMonoidHom.range
  · obtain ⟨t',rfl⟩:=hg
    change unitAux φ X (φ t*φ t') x=X.ρ t (unitAux φ X (φ t') x)
    rw [← map_mul,unitAux_pos φ hφ,map_mul,Module.End.mul_apply]
    rw [unitAux_pos φ hφ X t']
  · rw [unitAux_neg φ X g hg,unitAux_neg,LinearMap.zero_apply,map_zero]
    exact (φ.toMonoidHom.range.mul_mem_cancel_left (show φ t∈_ from ⟨_,rfl⟩)).not.mpr hg
 comm t x:=by
  ext g
  change unitAux φ X g (X.ρ t x)=unitAux φ X (g*φ t) x
  by_cases hg:g∈φ.toMonoidHom.range
  · obtain ⟨t',rfl⟩:=hg
    change unitAux φ X (φ t') _=unitAux φ X (φ t'*φ t) x
    rw [← map_mul,unitAux_pos φ hφ,unitAux_pos φ hφ,map_mul,Module.End.mul_apply]
  · rw [unitAux_neg φ X g hg,unitAux_neg,LinearMap.zero_apply,LinearMap.zero_apply]
    exact (φ.toMonoidHom.range.mul_mem_cancel_right (show φ t∈_ from ⟨_,rfl⟩)).not.mpr hg
 cont:=(continuous_induced_rng (f:=Subtype.val)).mpr (continuous_pi fun g => by
  change Continuous (unitAux φ X g)
  unfold unitAux
  split
  · exact continuous_ρ continuous_const continuous_id'
  · exact continuous_const)
lemma coindUnit_apply (x:X) (t:H):
  (coindUnit φ hφ X x).1 (φ t)=X.ρ t x:=by
 change unitAux φ X _ x=_
 rw [unitAux_pos φ hφ]
lemma coindUnit_apply_of_notMem (x:X) (g:G) (hg:g∉φ.toMonoidHom.range):
  (coindUnit φ hφ X x).1 g=0:=by
 change unitAux φ X _ x=_
 rw [unitAux_neg φ X g hg,LinearMap.zero_apply]
lemma coindUnit_eval:
  coindUnit φ hφ X ≫ coindEval φ hφ X=𝟙 X:=by
 refine hom_ext fun x => ?_
 change (coindUnit φ hφ X x).1 1=x
 simpa using coindUnit_apply φ hφ X x 1
lemma coindUnit_eval_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  coindUnit φ hφ X ≫ coindEval φ hφ X ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply coindUnit_eval <;> assumption
end Unit
variable (X:CRep R H)
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CurveBSD
open CategoryTheory CategoryTheory
variable {R G G':Type} [CommRing R]
 [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
 (M:CRep R G) {N:CRep R G'}
def to0:M ≃ₗ[R] (M.cochains.X 0) where
 toFun x:=(ContinuousMap.const _ x:M.Cochain 0)
 invFun f:=(f:M.Cochain 0) Fin.elim0
 left_inv _:=rfl
 right_inv f:=ContinuousMap.ext fun _ =>
  congrArg (f:M.Cochain 0) (Subsingleton.elim ..)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def to1:M.Z1 →ₗ[R] (M.cochains.X 1) where
 toFun z:=(⟨fun g => z (g 0),z.continuous.comp (continuous_apply 0)⟩:M.Cochain 1)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma to1_injective:Function.Injective M.to1:=
 fun _ _ h => Z1.ext fun g => congrArg (fun f => f (fun _ => g)) h
lemma d_to0 (x:M):
  M.cochains.d 0 1 (M.to0 x)=M.to1 (M.coboundary x):=by
 rw [show M.cochains.d 0 1=ModuleCat.ofHom (M.d 0) from M.cochains_d 0]
 exact ContinuousMap.ext fun g => M.d_zero (M.to0 x) g
lemma d_to1 (z:M.Z1):
  M.cochains.d 1 (1+1) (M.to1 z)=0:=by
 rw [show M.cochains.d 1 (1+1)=ModuleCat.ofHom (M.d 1) from M.cochains_d 1]
 refine ContinuousMap.ext fun g => (M.d_one (M.to1 z) g).trans ?_
 change M.ρ (g 0) (z (g 1))-z (g 0*g 1)+z (g 0)=0
 rw [z.mul]
 abel
def from1 (f:M.cochains.X 1) (hf:M.cochains.d 1 (1+1) f=0):M.Z1:=
 .mk (fun g => f fun _ => g)
  (ContinuousMap.continuous f |>.comp <| continuous_pi fun _ => continuous_id)
  (by
   intro g h
   rw [show M.cochains.d 1 (1+1)=ModuleCat.ofHom (M.d 1) from M.cochains_d 1] at hf
   change M.d 1 f=0 at hf
   have a:=M.d_one f ![g,h]
   rw [hf] at a
   change 0=M.ρ g (f fun _ => h)-f (fun _ => g*h)+f (fun _ => g) at a
   rw [← add_zero (f fun _ => g*h),a]
   abel)
@[simp] lemma to1_from1 (f:M.cochains.X 1) (hf):
  M.to1 (M.from1 f hf)=f:=by
 refine ContinuousMap.ext fun g => congrArg f ?_
 ext i
 fin_cases i
 rfl
@[simp] lemma from1_to1 (z:M.Z1):
  M.from1 (M.to1 z) (M.d_to1 z)=z:=rfl
lemma d_to0_eq_zero_iff (x:M):
  M.cochains.d 0 1 (M.to0 x)=0 ↔ x∈M.invariants:=by
 rw [d_to0,map_eq_zero_iff _ M.to1_injective,coboundary_eq_zero_iff]
lemma d_to0_invariants (x:M.invariants):
  M.cochains.d 0 (0+1) (M.to0 x)=0:=
 (M.d_to0_eq_zero_iff x).mpr x.2
section
def cls0:M.invariants →ₗ[R] (M.H 0):=
 (M.cochains.clsMap 0).comp
  ((M.to0.toLinearMap.comp M.invariants.subtype).codRestrict _ M.d_to0_invariants)
lemma cls0_apply (x:M.invariants):
  M.cls0 x=M.cochains.cls 0 (M.to0 x) (M.d_to0_invariants x):=rfl
lemma cls0_bijective:Function.Bijective M.cls0:=by
 constructor
 · rw [injective_iff_map_eq_zero]
   intro x hx
   rw [cls0_apply,CochainComplex.cls_eq_zero_iff] at hx
   obtain ⟨y,hy⟩:=hx
   rw [show M.cochains.d (0-1) 0=0 from
    (cochains_isZero_neg (by decide)).eq_of_src ..] at hy
   apply Subtype.ext
   exact M.to0.injective (hy.symm.trans M.to0.map_zero.symm)
 · intro c
   obtain ⟨f,hf,rfl⟩:=M.cochains.exists_cls 0 c
   obtain ⟨x,rfl⟩:=M.to0.surjective f
   exact ⟨⟨x,(M.d_to0_eq_zero_iff x).mp hf⟩,rfl⟩
def h0Equiv:(M.H 0) ≃ₗ[R] M.invariants:=
 (LinearEquiv.ofBijective M.cls0 M.cls0_bijective).symm
lemma h0Equiv_symm_apply (x:M.invariants):
  M.h0Equiv.symm x=M.cochains.cls 0 (M.to0 x) (M.d_to0_invariants x):=rfl
def cls1:M.Z1 →ₗ[R] (M.H 1):=
 (M.cochains.clsMap 1).comp (M.to1.codRestrict _ M.d_to1)
lemma cls1_apply (z:M.Z1):
  M.cls1 z=M.cochains.cls 1 (M.to1 z) (M.d_to1 z):=rfl
lemma cls1_eq_zero_iff (z:M.Z1):
  M.cls1 z=0 ↔ ∃ x,M.coboundary x=z:=by
 rw [cls1_apply,CochainComplex.cls_eq_zero_iff' _ 1 0 rfl]
 rw [M.to0.surjective.exists]
 exact exists_congr <| fun x => by rw [M.d_to0 x,M.to1_injective.eq_iff]
def fromH1:M.H1 →ₗ[R] (M.H 1):=
 H1.desc M.cls1 (fun _ => (M.cls1_eq_zero_iff _).mpr ⟨_,rfl⟩)
lemma fromH1_bijective:Function.Bijective M.fromH1:=by
 constructor
 · rw [injective_iff_map_eq_zero]
   intro c
   cases c using H1.induction_on with
   | mk z => exact (H1.mk_eq_zero_iff z).mpr∘(M.cls1_eq_zero_iff z).mp
 · intro c
   obtain ⟨f,hf,rfl⟩:=M.cochains.exists_cls 1 c
   refine ⟨H1.mk (M.from1 f hf), ?_⟩
   change M.cls1 _=_
   rw [cls1_apply]
   exact M.cochains.cls_congr _ (M.to1_from1 f hf)
def h1Equiv:(M.H 1) ≃ₗ[R] M.H1:=
 (LinearEquiv.ofBijective M.fromH1 M.fromH1_bijective).symm
lemma h1Equiv_symm_mk (z:M.Z1):
  M.h1Equiv.symm (H1.mk z)=M.cochains.cls 1 (M.to1 z) (M.d_to1 z):=rfl
lemma h1Equiv_cls (f:M.cochains.X 1) (hf):
  M.h1Equiv (M.cochains.cls 1 f hf)=H1.mk (M.from1 f hf):=by
 apply M.h1Equiv.symm.injective
 rw [LinearEquiv.symm_apply_apply,h1Equiv_symm_mk]
 exact M.cochains.cls_congr _ (M.to1_from1 f hf).symm
@[simp] lemma h0Equiv_cls0 (x:M.invariants):
  M.h0Equiv (M.cls0 x)=x:=
 M.h0Equiv.apply_symm_apply x
@[simp] lemma h1Equiv_cls1 (z:M.Z1):
  M.h1Equiv (M.cls1 z)=H1.mk z:=
 (M.h1Equiv_cls _ _).trans <| congrArg H1.mk (M.from1_to1 _)
end
section Map
variable {M} (φ:G' →ₜ* G) (u:M.res φ ⟶ N)
lemma map_to0 (x:M):
  (map φ u).f 0 (M.to0 x)=N.to0 (u x):=rfl
lemma map_to1 (z:M.Z1):
  (map φ u).f 1 (M.to1 z)=N.to1 (mapZ1 φ u z):=rfl
lemma h0Equiv_symm_map (x:M.invariants):
  N.h0Equiv.symm (mapInv φ u x)=mapH φ u 0 (M.h0Equiv.symm x):=by
 rw [h0Equiv_symm_apply,h0Equiv_symm_apply]
 unfold mapH
 rw [CochainComplex.homologyMap_cls]
 exact N.cochains.cls_congr _ (map_to0 φ u (x:M)).symm
lemma h1Equiv_symm_map (c:M.H1):
  N.h1Equiv.symm (mapH1 φ u c)=mapH φ u 1 (M.h1Equiv.symm c):=by
 cases c using H1.induction_on with
 | mk z =>
   rw [mapH1_mk,h1Equiv_symm_mk,h1Equiv_symm_mk]
   unfold mapH
   rw [CochainComplex.homologyMap_cls]
   exact N.cochains.cls_congr _ (map_to1 φ u z).symm
lemma h0Equiv_map (c:M.H 0):
  N.h0Equiv (mapH φ u 0 c)=mapInv φ u (M.h0Equiv c):=by
 apply N.h0Equiv.symm.injective
 rw [LinearEquiv.symm_apply_apply,h0Equiv_symm_map,LinearEquiv.symm_apply_apply]
lemma h1Equiv_map (c:M.H 1):
  N.h1Equiv (mapH φ u 1 c)=mapH1 φ u (M.h1Equiv c):=by
 apply N.h1Equiv.symm.injective
 rw [LinearEquiv.symm_apply_apply,h1Equiv_symm_map,LinearEquiv.symm_apply_apply]
variable {M':CRep R G} (v:M ⟶ M')
lemma h0Equiv_natural (c:M.H 0):
  M'.h0Equiv (v.H 0 c)=v.invts (M.h0Equiv c):=
 h0Equiv_map (ContinuousMonoidHom.id G) v c
lemma h1Equiv_natural (c:M.H 1):
  M'.h1Equiv (v.H 1 c)=v.H1 (M.h1Equiv c):=
 h1Equiv_map (ContinuousMonoidHom.id G) v c
end Map
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
open CategoryTheory HomologicalComplex
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory CategoryTheory Function Topology
variable {R:Type} [CommRing R]
private lemma isSES {A B C:CochainComplex (ModuleCat R) ℤ}
  {u:A ⟶ B} {v:B ⟶ C}
  (ha : ∀ {i},i<0 → Limits.IsZero (A.X i))
  (hb : ∀ {i},i<0 → Limits.IsZero (B.X i))
  (hc : ∀ {i},i<0 → Limits.IsZero (C.X i))
  (h : ∀ n:ℕ,IsSES (u.f n) (v.f n)):IsSES u v:=by
 apply IsSES.of_f
 intro i
 rcases lt_or_ge i 0 with hi|hi
 · have:=ModuleCat.isZero_iff_subsingleton.mp (ha hi)
   have:=ModuleCat.isZero_iff_subsingleton.mp (hb hi)
   have:=ModuleCat.isZero_iff_subsingleton.mp (hc hi)
   exact .of_module (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => ⟨fun _ => ⟨0,Subsingleton.elim ..⟩,fun _ => Subsingleton.elim ..⟩)
    (fun _ => ⟨0,Subsingleton.elim ..⟩)
 · lift i to ℕ using hi
   exact h i
variable {H G:Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  {X Y Z:CRep R H}
  {f:X ⟶ Y} {g:Y ⟶ Z}
namespace StrictSES
lemma exists_continuous_lift (e:StrictSES f g)
  {A:Type*} [TopologicalSpace A] (p:C(A,Y)) (h : ∀ a,g (p a)=0):
  ∃ q:C(A,X), ∀ a,f (q a)=p a:=by
 choose q hq using fun a => (e.exact _).mp (h a)
 exact ⟨⟨q,e.inducing.continuous_iff.mpr
  (p.continuous.congr (fun a => (hq a).symm))⟩,hq⟩
lemma cochains [IsTopologicalGroup H] (e:StrictSES f g):
  IsSES f.cochains g.cochains:=by
 apply isSES cochains_isZero_neg cochains_isZero_neg cochains_isZero_neg
 intro n
 apply IsSES.of_module
 · intro x y h
   ext a
   exact e.injective (congrArg (fun p:Y.Cochain n => p a) h)
 · intro p
   constructor
   · intro h
     obtain ⟨q,hq⟩:=e.exists_continuous_lift p (fun a =>
      congrArg (fun z:Z.Cochain n => z a) h)
     exact ⟨q,ContinuousMap.ext hq⟩
   · rintro ⟨q,rfl⟩
     ext a
     exact e.exact.apply_apply_eq_zero _
 · obtain ⟨s,hs⟩:=e.split
   exact fun p => ⟨s.comp p,ContinuousMap.ext (fun a => hs _)⟩
variable [IsTopologicalGroup H]
def rectify {ι:H →ₜ* G} (r:C(G,H)) (hr : ∀ x h,r (x*ι h)=r x*h)
  (s:C(Z,Y)) {n:ℕ} (p:Z.Amb ι n):Y.Amb ι n:=
 ⟨⟨fun x => Y.ρ (r (x 0))⁻¹ (s (Z.ρ (r (x 0)) (p.1 x))),by have := @continuous_ρ; fun_prop⟩,by
  intro x h
  dsimp
  rw [hr,mul_inv_rev,p.equivariance,map_mul,map_mul]
  simp⟩
abbrev δ (e:StrictSES f g) (i:ℤ):Z.H i ⟶ X.H (i+1):=
 e.cochains.δ i
lemma exact₁ (e:StrictSES f g) (i:ℤ):
  ExactPair (e.δ i) (f.H (i+1)):=
 e.cochains.exact₁ i
lemma exact₂ (e:StrictSES f g) (i:ℤ):
  ExactPair (f.H i) (g.H i):=
 e.cochains.exact₂ i
lemma exact₃ (e:StrictSES f g) (i:ℤ):
  ExactPair (g.H i) (e.δ i):=
 e.cochains.exact₃ i
end StrictSES
variable [IsTopologicalGroup H] [IsTopologicalGroup G]
namespace Hom
lemma cochains_id:cochains (𝟙 X)=𝟙 _:=map_id
lemma cochains_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  cochains (f ≫ g)=f.cochains ≫ g.cochains:=
 (cochainsFunctor R H).map_comp f g
lemma cochains_zero:cochains (0:X ⟶ Y)=0:=
 (cochainsFunctor R H).map_zero _ _
lemma cochains_add (f g:X ⟶ Y):
  cochains (f+g)=f.cochains+g.cochains:=
 (cochainsFunctor R H).map_add
open HomologicalComplex HomologicalComplex
lemma H_comp (f:X ⟶ Y) (g:Y ⟶ Z) (i:ℤ):
  Hom.H (f ≫ g) i=f.H i ≫ g.H i:=by
 rw [Hom.H,cochains_comp,homologyMap_comp]
lemma H_id (i:ℤ):Hom.H (𝟙 X) i=𝟙 _:=by
 rw [Hom.H,cochains_id,homologyMap_id]
lemma H_zero (i:ℤ):Hom.H (0:X ⟶ Y) i=0:=by
 rw [Hom.H,cochains_zero,homologyMap_zero]
lemma H_add (f g:X ⟶ Y) (i:ℤ):
  Hom.H (f+g) i=f.H i+g.H i:=by
 rw [Hom.H,cochains_add,homologyMap_add]
end Hom
lemma restH_naturality (f:X ⟶ Y) (φ:G →ₜ* H) (i:ℤ):
  X.restH φ i ≫ (f.res φ).H i=f.H i ≫ Y.restH φ i:=
 HomologicalComplex.homologyMap_square (rest_naturality f φ) i
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory
variable {R G:Type} [CommRing R] [Group G] [TopologicalSpace G]
variable {I:Type} (X:I → CRep R G)
abbrev pi:CRep R G:=
 of (Representation.pi fun i => (X i).ρ)
  (continuous_pi fun i => continuous_ρ continuous_fst
   ((continuous_apply i).comp continuous_snd))
namespace pi
def π (i:I):pi X ⟶ X i:=
 ⟨LinearMap.proj i,fun _ _ => rfl,continuous_apply i⟩
variable {X} {Z:CRep R G}
lemma hom_ext {f g:Z ⟶ pi X} (h : ∀ i,f ≫ π X i=g ≫ π X i):f=g:=
 CRep.hom_ext fun z => funext fun i => congrArg (·.hom z) (h i)
def lift (f : ∀ i,Z ⟶ X i):Z ⟶ pi X where
 hom:=LinearMap.pi fun i => (f i).hom
 comm g z:=funext fun i => (f i).comm g z
 cont:=continuous_pi fun i => (f i).cont
@[simp]
lemma lift_π (f : ∀ i,Z ⟶ X i) (i):lift f ≫ π X i=f i:=rfl
@[simp] lemma lift_π_assoc (f : ∀ i,Z ⟶ X i) (i)
  {BXZ} (BXw:_ ⟶ BXZ):
  lift f ≫ π X i ≫ BXw=f i ≫ BXw:=by
 apply BX.Follow.one
 apply lift_π <;> assumption
variable {Y:I → CRep R G}
def map (f : ∀ i,X i ⟶ Y i):pi X ⟶ pi Y:=
 lift fun i => π X i ≫ f i
@[simp]
lemma map_π (f : ∀ i,X i ⟶ Y i) (i):map f ≫ π Y i=π X i ≫ f i:=rfl
@[simp] lemma map_π_assoc (f : ∀ i,X i ⟶ Y i) (i)
  {BXZ} (BXw:_ ⟶ BXZ):
  map f ≫ π Y i ≫ BXw=π X i ≫ f i ≫ BXw:=by
 apply BX.Follow.two
 apply map_π <;> assumption
variable (X)
open Limits
abbrev fan:Fan X:=Fan.mk _ (π X)
def isLimit:IsLimit (fan X):=
 Fan.IsLimit.mk _ (fun s => lift s.proj) (fun _ _ => rfl) (fun _ _ h => hom_ext h)
open Classical in
def ι (i:I):X i ⟶ pi X:=
 lift (fun j => if h:i=j then eqToHom (congrArg X h) else 0)
@[simp]
lemma ι_π (i):ι X i ≫ π X i=𝟙 _:=by simp [ι]
@[simp] lemma ι_π_assoc (i)
  {BXZ} (BXw:_ ⟶ BXZ):
  ι X i ≫ π X i ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply ι_π <;> assumption
@[simp]
lemma ι_π_ne {i j} (h:i≠j):ι X i ≫ π X j=0:=by simp [ι,h]
@[simp] lemma ι_π_ne_assoc {i j} (h:i≠j)
  {BXZ} (BXw:_ ⟶ BXZ):
  ι X i ≫ π X j ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply ι_π_ne <;> assumption
end pi
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory Topology
variable {R H G:Type} [CommRing R] [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ:H →ₜ* G) (hφ:IsOpenEmbedding φ)
include hφ in
lemma exists_slice_open:
  ∃ r:C(G,H), ∀ g h,r (g*φ h)=r g*h:=by
 let s:G ⧸ φ.range → G:=Quotient.out
 have:DiscreteTopology (G ⧸ φ.range):=QuotientGroup.discreteTopology hφ.isOpen_range
 have hs:Continuous s:=continuous_of_discreteTopology
 have hm (g:G):(s ↑g)⁻¹*g∈φ.range:=
  QuotientGroup.eq.mp (Quotient.out_eq _)
 choose r hr using hm
 have rc:Continuous r:=by
  rw [hφ.isInducing.continuous_iff]
  exact (((hs.comp (QuotientGroup.isQuotientMap_mk _).continuous).inv).mul
   continuous_id').congr (fun x => (hr x).symm)
 change ∀ g,φ (r g)=_ at hr
 refine ⟨⟨r,rc⟩,fun g h => hφ.injective ?_⟩
 change φ (r _)=φ (r g*h)
 rw [map_mul,hr,hr,QuotientGroup.mk_mul_of_mem _ (show φ h∈φ.range from ⟨_,rfl⟩),
  mul_assoc]
namespace CRep
variable (M:CRep R H)
variable {X Y:Type} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
section Ambient
variable {ι:G →ₜ* X} {j:H →ₜ* Y}
  (u:C(Y,X)) (hu : ∀ y h,u (y*j h)=u y*ι (φ h))
def ambientShapiro:
  (M.coind φ hφ).ambient ι ⟶ M.ambient j:=
 ambientMap φ (coindEval φ hφ M) u hu
variable [IsTopologicalGroup X]
private def unshapiro {n:ℕ} (f:M.Amb (ι.comp φ) n):
  (M.coind φ hφ).Amb ι n:=
 let a (x:Fin (n+1) → X):M.coind φ hφ:=
  ⟨fun g => f.1 (fun i => x i*ι (g⁻¹)),by
   intro h g
   have e:=f.equivariance (fun i => x i*ι (g⁻¹)) h⁻¹
   simpa [mul_assoc] using e⟩
 ⟨⟨a,(continuous_induced_rng (f:=Subtype.val)).mpr
    (continuous_pi fun _ => f.1.continuous.comp <|
     continuous_pi fun i => (continuous_apply i).mul continuous_const)⟩,by
  intro x g
  ext g'
  change f.1 (fun i => x i*ι g*ι g'⁻¹)=f.1 (fun i => x i*ι (g'*g⁻¹)⁻¹)
  simp [mul_assoc]⟩
lemma ambientShapiro_id_isIso:
  IsIso (ambientShapiro (ι:=ι) (j:=ι.comp φ) φ hφ M (.id _) (fun _ _ => rfl)):=by
 refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
 rintro (n|n)
 · rw [ConcreteCategory.isIso_iff_bijective]
   refine Function.bijective_iff_has_inverse.mpr ⟨unshapiro φ hφ M, ?_, ?_⟩
   · intro f
     ext x g
     change ((f:(M.coind φ hφ).Amb ι n).1 (fun i => x i*ι (g⁻¹))).1 1=_
     rw [Amb.equivariance,inv_inv]
     change ((f:(M.coind φ hφ).Amb ι n).1 x).1 (1*g)=_
     rw [one_mul]
   · intro f
     ext x
     change (f:M.Amb (ι.comp φ) n).1 (fun i => x i*ι 1⁻¹)=_
     simp
 · exact Limits.IsZero.isIso (Nonneg.isZero_neg (by omega))
    (Nonneg.isZero_neg (by omega)) _
lemma ambientShapiro_quasiIso (v:C(X,Y))
  (hv : ∀ x h,v (x*ι (φ h))=v x*j h):
  QuasiIso (ambientShapiro φ hφ M u hu):=by
 let a:=ambientShapiro (ι:=ι) (j:=ι.comp φ) φ hφ M (.id _) (fun _ _ => rfl)
 let b:=ambientPull (ι:=ι.comp φ) (j:=j) M u hu
 have:IsIso a:=ambientShapiro_id_isIso φ hφ M
 have:QuasiIso b:=ambientPull_quasiIso _ _ _ v hv
 have e:ambientShapiro φ hφ M u hu=a ≫ b:=
  Nonneg.hom_ext Nonneg.isZero_neg fun _ => rfl
 rw [e]
 infer_instance
end Ambient
variable [IsTopologicalGroup H]
def shapiro:(M.coind φ hφ).cochains ⟶ M.cochains:=
 map φ (coindEval φ hφ M)
abbrev homogeneousShapiro:
  (M.coind φ hφ).ambient (ContinuousMonoidHom.id G) ⟶
   M.ambient (ContinuousMonoidHom.id H):=
 ambientShapiro φ hφ M ⟨φ,φ.continuous⟩ φ.map_mul
omit [IsTopologicalGroup H] in
lemma homogeneousShapiro_quasiIso:
  QuasiIso (homogeneousShapiro φ hφ M):=by
 obtain ⟨v,hv⟩:=exists_slice_open φ hφ
 exact ambientShapiro_quasiIso _ _ _ _ _ v hv
lemma shapiro_homogeneousIso:
  shapiro φ hφ M ≫ M.homogeneousIso.hom =
   (M.coind φ hφ).homogeneousIso.hom ≫ homogeneousShapiro φ hφ M:=by
 refine Nonneg.hom_ext Nonneg.isZero_neg fun n => ?_
 refine ConcreteCategory.hom_ext _ _ fun f => ?_
 exact homogenize_map φ (coindEval φ hφ M) f
lemma shapiro_homogeneousIso_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  shapiro φ hφ M ≫ M.homogeneousIso.hom ≫ BXw=(M.coind φ hφ).homogeneousIso.hom ≫ homogeneousShapiro φ hφ M ≫ BXw:=by
 apply BX.Follow.two
 apply shapiro_homogeneousIso <;> assumption
instance shapiro_quasiIso:QuasiIso (shapiro φ hφ M):=by
 have:=homogeneousShapiro_quasiIso φ hφ M
 rw [← Category.comp_id (shapiro φ hφ M), ← M.homogeneousIso.hom_inv_id,
  ← Category.assoc,shapiro_homogeneousIso]
 infer_instance
variable {M} {N:CRep R H}
lemma shapiro_naturality (f:M ⟶ N):
  (f.coind φ hφ).cochains ≫ shapiro φ hφ N=shapiro φ hφ M ≫ f.cochains:=
 Nonneg.hom_ext Nonneg.isZero_neg fun _ => rfl
lemma shapiro_naturality_assoc (f:M ⟶ N)
  {BXZ} (BXw:_ ⟶ BXZ):
  (f.coind φ hφ).cochains ≫ shapiro φ hφ N ≫ BXw=shapiro φ hφ M ≫ f.cochains ≫ BXw:=by
 apply BX.Follow.two
 apply shapiro_naturality <;> assumption
end CRep
end CurveBSD.BSD.Common
end
section
open CategoryTheory
open CategoryTheory HomologicalComplex
namespace CurveBSD
namespace BSD.Common
open CategoryTheory CategoryTheory Topology
class IsDiscreteAction (G ι:Type*) [TopologicalSpace G] [SMul G ι]:Prop where
 eventual (i:ι) (g:G) : ∀ᶠ g' in 𝓝 g,g'•i=g•i
namespace CRep
variable {R G H:Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] (M:CRep R G)
  (φ:H →ₜ* G) (hφ:IsOpenEmbedding φ)
section Perm
variable (ι:Type) [MulAction G ι] [IsDiscreteAction G ι]
abbrev perm:CRep R G:=
 of (W:=ι → M) {
  toFun g:=LinearMap.pi fun i => (M.ρ g).comp (LinearMap.proj (g⁻¹•i))
  map_one':=by ext; simp
  map_mul':=by intros; ext; simp [mul_smul]
 } (continuous_pi fun i => continuous_ρ continuous_fst
  (continuous_iff_continuousAt.mpr fun p =>
   (((continuous_apply (p.1⁻¹•i)).comp continuous_snd).continuousAt).congr (by
    filter_upwards [continuous_fst.inv.continuousAt.eventually
     (IsDiscreteAction.eventual i _)] with q h using congrArg q.2 h.symm)))
lemma perm_ρ (g:G) (x:ι → M) (i):(M.perm ι).ρ g x i=M.ρ g (x (g⁻¹•i)):=rfl
def permSum [Fintype ι]:M.perm ι ⟶ M where
 hom:=
  { toFun:=fun x => ∑ i,x i
    map_add':=by intros; simp [Finset.sum_add_distrib]
    map_smul':=by intros; simp [Finset.smul_sum] }
 comm g x:=(Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun i => M.ρ g (x i))).trans
  (map_sum (M.ρ g) x _).symm
 cont:=continuous_finsetSum _ fun _ _ => continuous_apply _
variable {ι}
variable (i:ι) (hi:MulAction.stabilizer G i=φ.range)
def permEval:(M.perm ι).res φ ⟶ M.res φ where
 hom:=LinearMap.proj i
 comm h x:=by
  have:(φ h)⁻¹∈MulAction.stabilizer G i:=hi.symm ▸ φ.range.inv_mem ⟨_,rfl⟩
  change M.ρ _ (x ((φ h)⁻¹•i))=M.ρ _ (x i)
  rw [show _•i=_ from this]
 cont:=continuous_apply i
variable [MulAction.IsPretransitive G ι]
def permBackMap:(M.res φ).coind φ hφ →ₗ[R] (ι → M):=
 LinearMap.pi fun j =>
  let g:=(MulAction.exists_smul_eq G i j).choose
  (M.ρ g).comp ((LinearMap.proj g⁻¹).comp (Submodule.subtype _))
omit [IsDiscreteAction G ι] in
include hi in
lemma permBackMap_apply (x) (g:G):
  permBackMap M φ hφ i x (g•i)=M.ρ g (x.1 g⁻¹):=by
 let t:=(MulAction.exists_smul_eq G i (g•i)).choose
 change M.ρ t (x.1 t⁻¹)=_
 have ht:t•i=g•i:=(MulAction.exists_smul_eq G i _).choose_spec
 have ht':t⁻¹*g∈MulAction.stabilizer G i:=by
  change _•i=i
  rw [mul_smul, ← ht,inv_smul_smul]
 rw [hi] at ht'
 obtain ⟨h,hh⟩:=ht'
 have:x.1 t⁻¹=M.ρ (t⁻¹*g) (x.1 g⁻¹):=by
  have h1:x.1 (φ h*g⁻¹)=M.ρ (φ h) (x.1 g⁻¹):=x.2 h g⁻¹
  change φ h=_ at hh
  simpa only [hh,mul_inv_cancel_right] using h1
 rw [this, ← Module.End.mul_apply, ← map_mul,mul_inv_cancel_left]
def permCoind:M.perm ι ≅ (M.res φ).coind φ hφ where
 hom:=coindLift φ hφ (permEval M φ i hi)
 inv:=
  { hom:=permBackMap M φ hφ i
    comm a x:=by
     ext j
     obtain ⟨g,rfl⟩:=MulAction.exists_smul_eq G i j
     rw [perm_ρ, ← mul_smul,permBackMap_apply M φ hφ i hi,
      permBackMap_apply M φ hφ i hi,mul_inv_rev,inv_inv,
      ← Module.End.mul_apply, ← map_mul,mul_inv_cancel_left]
     rfl
    cont:=continuous_pi fun _ => continuous_ρ continuous_const
     ((continuous_apply _).comp continuous_subtype_val) }
 hom_inv_id:=by
  apply CRep.hom_ext; intro x; ext j
  obtain ⟨g,rfl⟩:=MulAction.exists_smul_eq G i j
  rw [comp_apply,id_apply]
  refine (permBackMap_apply M φ hφ i hi _ g).trans ?_
  change M.ρ g (M.ρ g⁻¹ (x (g⁻¹⁻¹•i)))=_
  rw [inv_inv, ← Module.End.mul_apply, ← map_mul,mul_inv_cancel,map_one,
   Module.End.one_apply]
 inv_hom_id:=by
  apply CRep.hom_ext; intro x; ext g
  change M.ρ g (permBackMap M φ hφ i x (g⁻¹•i))=x.1 g
  rw [permBackMap_apply M φ hφ i hi,inv_inv, ← Module.End.mul_apply,
   ← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
lemma permCoind_inv_apply (x) (g:G):
  (M.permCoind φ hφ i hi).inv x (g•i)=M.ρ g (x.1 g⁻¹):=
 permBackMap_apply M φ hφ i hi x g
lemma permSum_unit [Fintype ι] (x:M):
  permSum M ι ((M.permCoind φ hφ i hi).inv (coindUnit φ hφ (M.res φ) x))=x:=by
 let v:=coindUnit φ hφ (M.res φ) x
 change ∑ j,(M.permCoind φ hφ i hi).inv v j=x
 rw [Fintype.sum_eq_single i]
 · have hv:v.1 1=x:=by simpa [v] using coindUnit_apply φ hφ (M.res φ) x 1
   simpa [hv] using permCoind_inv_apply M φ hφ i hi v 1
 · intro j hne
   obtain ⟨g,rfl⟩:=MulAction.exists_smul_eq G i j
   have h:g∉MulAction.stabilizer G i:=hne
   rw [hi] at h
   have hv:v.1 g⁻¹=0:=coindUnit_apply_of_notMem φ hφ _ _ _
    (φ.range.inv_mem_iff.not.mpr h)
   rw [permCoind_inv_apply,hv,map_zero]
end Perm
def coindDiag:M ⟶ (M.res φ).coind φ hφ:=coindLift φ hφ (𝟙 _)
lemma coindDiag_apply (x) (g):(M.coindDiag φ hφ x).1 g=M.ρ g x:=rfl
variable [CompactSpace G]
lemma exists_coindTrace:
  ∃ t:(M.res φ).coind φ hφ ⟶ M,
   coindUnit φ hφ (M.res φ) ≫ t.res φ=𝟙 _ ∧
   M.coindDiag φ hφ ≫ t=φ.range.index•𝟙 M:=by
 have:=φ.range.quotient_finite_of_isOpen hφ.isOpen_range
 have h:DiscreteTopology (G ⧸ φ.range):=QuotientGroup.discreteTopology hφ.isOpen_range
 have:IsDiscreteAction G (G ⧸ φ.range):=by
  constructor
  intro i g
  exact ((continuous_id.smul (continuous_const (y:=i))).tendsto g)
   ((isOpen_discrete {g•i}).mem_nhds rfl)
 let:=Fintype.ofFinite (G ⧸ φ.range)
 let i:G ⧸ φ.range := ↑(1:G)
 have hi:MulAction.stabilizer G i=φ.range:=MulAction.stabilizer_quotient _
 refine ⟨(M.permCoind φ hφ i hi).inv ≫ permSum M _,hom_ext fun x =>
  permSum_unit M φ hφ i hi x,hom_ext fun x => ?_⟩
 have he (j):(M.permCoind φ hφ i hi).inv (M.coindDiag φ hφ x) j=x:=by
  obtain ⟨g,rfl⟩:=MulAction.exists_smul_eq G i j
  rw [permCoind_inv_apply,coindDiag_apply, ← Module.End.mul_apply,
   ← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
 change ∑ j,(M.permCoind φ hφ i hi).inv (M.coindDiag φ hφ x) j=φ.range.index•x
 simp only [he,Subgroup.index,Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ]
def coindTrace:(M.res φ).coind φ hφ ⟶ M:=(exists_coindTrace M φ hφ).choose
lemma coindUnit_trace:
  coindUnit φ hφ (M.res φ) ≫ (M.coindTrace φ hφ).res φ=𝟙 _:=
 (exists_coindTrace M φ hφ).choose_spec.1
lemma coindUnit_trace_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  coindUnit φ hφ (M.res φ) ≫ (M.coindTrace φ hφ).res φ ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply coindUnit_trace <;> assumption
lemma coindDiag_trace:
  M.coindDiag φ hφ ≫ M.coindTrace φ hφ=φ.range.index•𝟙 M:=
 (exists_coindTrace M φ hφ).choose_spec.2
lemma coindDiag_trace_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  M.coindDiag φ hφ ≫ M.coindTrace φ hφ ≫ BXw=(φ.range.index•𝟙 M) ≫ BXw:=by
 apply BX.Follow.one
 apply coindDiag_trace <;> assumption
variable {M} {N:CRep R G} {X Y:CRep R H}
omit [CompactSpace G] in
lemma coind_decompose {ι:Type} [Fintype ι] {t:ι → G}
  (ht:IsTransversal φ.toMonoidHom t) (x:X.coind φ hφ):
  ∑ i,(X.coind φ hφ).ρ (t i)⁻¹ (coindUnit φ hφ X (x.1 (t i)))=x:=by
 apply ht.injective X.ρ
 funext j
 rw [map_sum,Finset.sum_apply,Fintype.sum_eq_single j]
 · change (coindUnit φ hφ X (x.1 (t j))).1 (t j*(t j)⁻¹)=x.1 (t j)
   rw [mul_inv_cancel]
   simpa using coindUnit_apply φ hφ X (x.1 (t j)) 1
 · intro i hij
   have:t j*(t i)⁻¹∉φ.toMonoidHom.range:=by
    rintro ⟨h,hh⟩
    exact hij (ht.disjoint h i j (by rw [hh,inv_mul_cancel_right]))
   exact coindUnit_apply_of_notMem φ hφ X _ _ this
variable {φ hφ} in
lemma coind_desc_ext (u v:X.coind φ hφ ⟶ M)
  (h:coindUnit φ hφ X ≫ u.res φ=coindUnit φ hφ X ≫ v.res φ):u=v:=by
 have:=φ.toMonoidHom.range.quotient_finite_of_isOpen hφ.isOpen_range
 let:=Fintype.ofFinite (G ⧸ φ.toMonoidHom.range)
 refine hom_ext fun x => ?_
 rw [← coind_decompose φ hφ (.standard _) x,map_sum,map_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [u.comm,v.comm]
 congr 1
 exact congrArg (fun f => f (x.1 i.out⁻¹)) h
omit [CompactSpace G] in
lemma coindUnit_naturality (f:X ⟶ Y):
  coindUnit φ hφ X ≫ (f.coind φ hφ).res φ=f ≫ coindUnit φ hφ Y:=by
 apply CRep.hom_ext; intro x; ext g
 change f ((coindUnit φ hφ X x).1 g)=(coindUnit φ hφ Y (f x)).1 g
 by_cases h:g∈φ.toMonoidHom.range
 · obtain ⟨a,ha⟩:=h
   rw [← show φ a=g from ha,coindUnit_apply,coindUnit_apply,f.comm]
 · rw [coindUnit_apply_of_notMem φ hφ X x g h,
     coindUnit_apply_of_notMem φ hφ Y _ g h,map_zero]
omit [CompactSpace G] in
lemma coindUnit_naturality_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  coindUnit φ hφ X ≫ (f.coind φ hφ).res φ ≫ BXw=f ≫ coindUnit φ hφ Y ≫ BXw:=by
 apply BX.Follow.two
 apply coindUnit_naturality <;> assumption
def coindDesc (f:X ⟶ M.res φ):X.coind φ hφ ⟶ M:=
 f.coind φ hφ ≫ M.coindTrace φ hφ
lemma coindUnit_desc (f:X ⟶ M.res φ):
  coindUnit φ hφ X ≫ (coindDesc φ hφ f).res φ=f:=by
 change coindUnit φ hφ X ≫ (f.coind φ hφ).res φ ≫ (M.coindTrace φ hφ).res φ=f
 rw [coindUnit_naturality_assoc,coindUnit_trace,Category.comp_id]
lemma coindUnit_desc_assoc (f:X ⟶ M.res φ)
  {BXZ} (BXw:_ ⟶ BXZ):
  coindUnit φ hφ X ≫ (coindDesc φ hφ f).res φ ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply coindUnit_desc <;> assumption
lemma coindTrace_naturality (f:M ⟶ N):
  (f.res φ).coind φ hφ ≫ N.coindTrace φ hφ=M.coindTrace φ hφ ≫ f:=by
 apply coind_desc_ext
 refine (coindUnit_desc φ hφ (f.res φ)).trans ?_
 exact (Category.id_comp _).symm.trans (coindUnit_trace_assoc M φ hφ (f.res φ)).symm
lemma coindTrace_naturality_assoc (f:M ⟶ N)
  {BXZ} (BXw:_ ⟶ BXZ):
  (f.res φ).coind φ hφ ≫ N.coindTrace φ hφ ≫ BXw=M.coindTrace φ hφ ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply coindTrace_naturality <;> assumption
variable (M)
lemma permCoind_trace {ι:Type} [MulAction G ι] [IsDiscreteAction G ι]
  [MulAction.IsPretransitive G ι] [Fintype ι] (i:ι) (hi:MulAction.stabilizer G i=φ.range):
  (M.permCoind φ hφ i hi).hom ≫ M.coindTrace φ hφ=M.permSum ι:=by
 rw [← Iso.eq_inv_comp]
 apply coind_desc_ext
 rw [coindUnit_trace]
 exact (hom_ext (permSum_unit M φ hφ i hi)).symm
lemma permCoind_trace_assoc {ι:Type} [MulAction G ι] [IsDiscreteAction G ι] [MulAction.IsPretransitive G ι] [Fintype ι] (i:ι) (hi:MulAction.stabilizer G i=φ.range)
  {BXZ} (BXw:_ ⟶ BXZ):
  (M.permCoind φ hφ i hi).hom ≫ M.coindTrace φ hφ ≫ BXw=M.permSum ι ≫ BXw:=by
 apply BX.Follow.one
 apply permCoind_trace <;> assumption
end BSD.Common.CRep
namespace BSD.Common.CRep
open CategoryTheory CategoryTheory Topology HomologicalComplex HomologicalComplex
variable {R G H K:Type} [CommRing R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {M N:CRep R G} {X Y:CRep R H} {Z:CRep R K}
  (φ:H →ₜ* G)
section Map
variable (u:M.res φ ⟶ X)
lemma mapH_comp (ψ:K →ₜ* H) (v:X.res ψ ⟶ Z) (j:ℤ):
  mapH (φ.comp ψ) (M:=M) (u.res ψ ≫ v) j=mapH φ u j ≫ mapH ψ v j:=by
 rw [mapH,map_comp,homologyMap_comp]
lemma mapH_post (f:X ⟶ Y) (j:ℤ):
  mapH φ (u ≫ f) j=mapH φ u j ≫ f.H j:=
 mapH_comp φ u (ContinuousMonoidHom.id H) f j
lemma mapH_pre (f:N ⟶ M) (j:ℤ):
  mapH φ (f.res φ ≫ u) j=f.H j ≫ mapH φ u j:=
 mapH_comp (ContinuousMonoidHom.id G) (M:=N) f φ u j
lemma restH_comp (ψ:K →ₜ* H) (j:ℤ):
  M.restH (φ.comp ψ) j=M.restH φ j ≫ (M.res φ).restH ψ j:=
 mapH_comp φ (𝟙 (M.res φ)) ψ (𝟙 _) j
lemma mapH_homogeneous (a:C(H,G)) (ha : ∀ x h,a (x*h)=a x*φ h) (j:ℤ):
  mapH φ u j ≫ homologyMap X.homogeneousIso.hom j =
   homologyMap M.homogeneousIso.hom j ≫ homologyMap (ambientMap φ u a ha) j:=by
 rw [(prismHomotopy (ι := .id G) (j := .id H) φ u ⟨φ,φ.continuous⟩ a φ.map_mul ha).homologyMap_eq]
 refine homologyMap_square ?_ _
 exact Nonneg.hom_ext Nonneg.isZero_neg fun _ =>
  ConcreteCategory.hom_ext _ _ fun f => homogenize_map φ u f
end Map
lemma mapH_conjugate (ψ:H →ₜ* G) (g:G) (h : ∀ a,g*φ a=ψ a*g)
  (u:M.res φ ⟶ X) (v:M.res ψ ⟶ X) (hu : ∀ x,v (M.ρ g x)=u x) (j:ℤ):
  mapH φ u j=mapH ψ v j:=by
 let a:C(H,G):=⟨_,ψ.continuous.mul (continuous_const (y:=g))⟩
 have ha (x y):a (x*y)=a x*φ y:=by
  change ψ (x*y)*g=ψ x*g*φ y
  rw [map_mul,mul_assoc,mul_assoc,h]
 rw [← cancel_mono (homologyMap X.homogeneousIso.hom j),mapH_homogeneous φ u a ha,
  mapH_homogeneous ψ v ⟨ψ,ψ.continuous⟩ ψ.map_mul]
 congr 2
 refine Nonneg.hom_ext Nonneg.isZero_neg fun n => ConcreteCategory.hom_ext _ _ fun f => ?_
 ext x
 let F:M.Amb (.id G) n:=f
 change u (F.1 (fun i => ψ (x i)*g))=v (F.1 (ψ∘x))
 rw [← hu]
 have e:F.1 (fun i => ψ (x i)*g)=M.ρ g⁻¹ (F.1 (ψ∘x)):=
  F.equivariance (ψ∘x) g
 rw [e, ← Module.End.mul_apply, ← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
variable (hφ:IsOpenEmbedding φ)
def shapiroH (X:CRep R H) (j:ℤ):
  (X.coind φ hφ).H j ≅ X.H j:=
 asIso (homologyMap (shapiro φ hφ X) j)
lemma shapiroH_hom (j:ℤ):
  (shapiroH φ hφ X j).hom=mapH φ (coindEval φ hφ X) j:=rfl
lemma shapiroH_naturality (f:X ⟶ Y) (j:ℤ):
  (f.coind φ hφ).H j ≫ (shapiroH φ hφ Y j).hom =
   (shapiroH φ hφ X j).hom ≫ f.H j:=
 homologyMap_square (shapiro_naturality φ hφ f) j
lemma shapiroH_naturality_assoc (f:X ⟶ Y) (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  (f.coind φ hφ).H j ≫ (shapiroH φ hφ Y j).hom ≫ BXw=(shapiroH φ hφ X j).hom ≫ f.H j ≫ BXw:=by
 apply BX.Follow.two
 apply shapiroH_naturality <;> assumption
lemma coindLift_shapiroH (u:M.res φ ⟶ X) (j:ℤ):
  (coindLift φ hφ u).H j ≫ (shapiroH φ hφ X j).hom =
   mapH φ u j:=by
 rw [shapiroH_hom, ← mapH_pre]
 congr 1
 refine hom_ext fun x => ?_
 change u (M.ρ 1 x)=u x
 rw [map_one,Module.End.one_apply]
lemma coindLift_shapiroH_assoc (u:M.res φ ⟶ X) (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  (coindLift φ hφ u).H j ≫ (shapiroH φ hφ X j).hom ≫ BXw=mapH φ u j ≫ BXw:=by
 apply BX.Follow.one
 apply coindLift_shapiroH <;> assumption
variable (M)
lemma coindDiag_shapiroH (j:ℤ):
  (M.coindDiag φ hφ).H j ≫ (shapiroH φ hφ (M.res φ) j).hom =
   M.restH φ j:=
 coindLift_shapiroH φ hφ (𝟙 _) j
lemma coindDiag_shapiroH_assoc (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  (M.coindDiag φ hφ).H j ≫ (shapiroH φ hφ (M.res φ) j).hom ≫ BXw=M.restH φ j ≫ BXw:=by
 apply BX.Follow.one
 apply coindDiag_shapiroH <;> assumption
variable [CompactSpace G]
def cores (j:ℤ):(M.res φ).H j ⟶ M.H j:=
 (shapiroH φ hφ (M.res φ) j).inv ≫ (M.coindTrace φ hφ).H j
lemma shapiroH_cores (j:ℤ):
  (shapiroH φ hφ (M.res φ) j).hom ≫ M.cores φ hφ j=(M.coindTrace φ hφ).H j:=by
 rw [cores,Iso.hom_inv_id_assoc]
lemma shapiroH_cores_assoc (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  (shapiroH φ hφ (M.res φ) j).hom ≫ M.cores φ hφ j ≫ BXw=(M.coindTrace φ hφ).H j ≫ BXw:=by
 apply BX.Follow.one
 apply shapiroH_cores <;> assumption
lemma restH_cores (j:ℤ):
  M.restH φ j ≫ M.cores φ hφ j=φ.range.index•𝟙 _:=by
 rw [← coindDiag_shapiroH M φ hφ,Category.assoc,shapiroH_cores, ← Hom.H_comp,
  coindDiag_trace]
 have hh (n:ℕ):Hom.H (n•𝟙 M) j=n•𝟙 _:=by
  induction n with
  | zero => rw [zero_smul,zero_smul,Hom.H_zero]
  | succ n ih => rw [succ_nsmul,succ_nsmul,Hom.H_add,ih,Hom.H_id]
 exact hh _
lemma restH_cores_assoc (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  M.restH φ j ≫ M.cores φ hφ j ≫ BXw=(φ.range.index•𝟙 _) ≫ BXw:=by
 apply BX.Follow.one
 apply restH_cores <;> assumption
lemma cores_restH (j:ℤ) (x):
  M.cores φ hφ j (M.restH φ j x)=φ.range.index•x:=by
 rw [← ConcreteCategory.comp_apply,restH_cores]
 rfl
variable {M}
lemma cores_naturality (f:M ⟶ N) (j:ℤ):
  (f.res φ).H j ≫ N.cores φ hφ j=M.cores φ hφ j ≫ f.H j:=by
 rw [← cancel_epi (shapiroH φ hφ (M.res φ) j).hom, ← shapiroH_naturality_assoc,
  shapiroH_cores,shapiroH_cores_assoc, ← Hom.H_comp, ← Hom.H_comp,
  coindTrace_naturality]
lemma cores_naturality_assoc (f:M ⟶ N) (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  (f.res φ).H j ≫ N.cores φ hφ j ≫ BXw=M.cores φ hφ j ≫ f.H j ≫ BXw:=by
 apply BX.Follow.two
 apply cores_naturality <;> assumption
lemma shapiroH_desc (u:X ⟶ M.res φ) (j:ℤ):
  (shapiroH φ hφ X j).hom ≫ u.H j ≫ M.cores φ hφ j=(coindDesc φ hφ u).H j:=by
 rw [← shapiroH_naturality_assoc,shapiroH_cores,coindDesc,Hom.H_comp]
lemma shapiroH_desc_assoc (u:X ⟶ M.res φ) (j:ℤ)
  {BXZ} (BXw:_ ⟶ BXZ):
  (shapiroH φ hφ X j).hom ≫ u.H j ≫ M.cores φ hφ j ≫ BXw=(coindDesc φ hφ u).H j ≫ BXw:=by
 have bxDiagram:(shapiroH φ hφ X j).hom ≫ u.H j ≫ M.cores φ hφ j=(coindDesc φ hφ u).H j:=by
  apply shapiroH_desc <;> assumption
 simpa only [Category.assoc,Category.id_comp,Category.comp_id] using eq_whisker bxDiagram BXw
end BSD.Common.CRep
end CurveBSD
end
end
section
open Representation
namespace CurveBSD.BSD.Common
variable {H G D:Type*} [Group H] [Group G] [Group D]
variable {ι:Type*} {E:ι → Type*} [∀ i,Group (E i)]
structure IsMackey (φ:H →* G) (ψ:D →* G) (l : ∀ i,E i →* H)
  (r : ∀ i,E i →* D) (t:ι → G):Prop where
 comm (i) (e:E i):φ (l i e)*t i=t i*ψ (r i e)
 cover (g:G) : ∃ h i d,g=φ h*t i*ψ d
 disjoint (h:H) (i j:ι) (d:D):φ h*t i=t j*ψ d → i=j
 lift (h:H) (i:ι) (d:D):φ h*t i=t i*ψ d → ∃ e,l i e=h∧r i e=d
namespace IsMackey
open Representation
variable {φ:H →* G} {ψ:D →* G} {l : ∀ i,E i →* H} {r : ∀ i,E i →* D}
  {t:ι → G}
variable (sq:IsMackey φ ψ l r t)
variable {k V:Type*} [Semiring k] [AddCommMonoid V] [Module k V]
  (ρ:Representation k H V)
include sq
def restrictLinear:
  coindV φ ρ →ₗ[k] (∀ i,coindV (r i) (ρ.comp (l i))) where
 toFun f i:=⟨fun d ↦ f.1 (t i*ψ d),fun e d ↦ by
  dsimp only
  rw [map_mul, ← mul_assoc, ← sq.comm,mul_assoc]
  exact f.2 _ _⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma restrictLinear_injective:Function.Injective (sq.restrictLinear ρ):=by
 intro f f' he
 ext g
 obtain ⟨h,i,d,rfl⟩:=sq.cover g
 rw [mul_assoc,f.2,f'.2]
 exact congrArg (ρ h) <| congrFun (congrArg Subtype.val (congrFun he i)) d
lemma restrictLinear_surjective:Function.Surjective (sq.restrictLinear ρ):=by
 intro F
 choose hn j dn eqn using sq.cover
 let f:G → V:=fun g ↦ ρ (hn g) ((F (j g)).1 (dn g))
 have hf (h i d) (g) (he:g=φ h*t i*ψ d):
   f g=ρ h ((F i).1 d):=by
  have he':φ (h⁻¹*hn g)*t (j g)=t i*ψ (d*(dn g)⁻¹):=by
   rw [map_mul,map_inv,map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul,
    ← mul_assoc, ← mul_assoc, ← he]
   exact (eq_mul_inv_iff_mul_eq.mpr (eqn g).symm)
  obtain rfl:j g=i:=sq.disjoint _ _ _ _ he'
  obtain ⟨e,hl,hr⟩:=sq.lift _ _ _ he'
  have hd:d=r (j g) e*dn g:=by simp [hr]
  rw [hd,(F (j g)).2,MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul,hl,
   mul_inv_cancel_left]
 refine ⟨⟨f,fun h g ↦ ?_⟩, ?_⟩
 · obtain ⟨h',i,d,rfl⟩:=sq.cover g
   rw [hf (h*h') i d _ (by simp [mul_assoc]),hf h' i d _ rfl,map_mul,Module.End.mul_apply]
 · ext i d
   change f (t i*ψ d)=_
   rw [hf 1 i d _ (by simp),map_one,Module.End.one_apply]
noncomputable def equiv:coindV φ ρ ≃ₗ[k] (∀ i,coindV (r i) (ρ.comp (l i))):=
 LinearEquiv.ofBijective (sq.restrictLinear ρ)
  ⟨sq.restrictLinear_injective _,sq.restrictLinear_surjective _⟩
lemma equiv_apply (f:coindV φ ρ) (i) (d):(sq.equiv ρ f i).1 d=f.1 (t i*ψ d):=
 rfl
lemma equiv_symm_apply (F) (h i d):
  ((sq.equiv ρ).symm F).1 (φ h*t i*ψ d)=ρ h ((F i).1 d):=by
 rw [mul_assoc,((sq.equiv ρ).symm F).2, ← sq.equiv_apply,LinearEquiv.apply_symm_apply]
lemma equiv_comm (d) (f) (i):
  sq.equiv ρ (coind φ ρ (ψ d) f) i =
   coind (r i) (ρ.comp (l i)) d (sq.equiv ρ f i):=by
 ext d'
 change f.1 (t i*ψ d'*ψ d)=f.1 (t i*ψ (d'*d))
 rw [map_mul,mul_assoc]
end IsMackey
end CurveBSD.BSD.Common
end
noncomputable section
section
open CategoryTheory
open Representation
open CurveBSD Representation
namespace CurveBSD.BSD.Common
open CurveBSD
section Algebraic
variable {H G D:Type*} [Group H] [Group G] [Group D]
variable {ι:Type*} {E:ι → Type*} [∀ i,Group (E i)]
variable {φ:H →* G} {ψ:D →* G} {l : ∀ i,E i →* H} {r : ∀ i,E i →* D}
  {t:ι → G} (sq:IsMackey φ ψ l r t)
namespace IsMackey
open Function Representation Representation
open scoped RepNotation
def repEquiv {k V:Type*} [Semiring k] [AddCommMonoid V] [Module k V]
  (ρ:Representation k H V):
  (Representation.Equiv (((coind φ ρ).pull ψ)) (pi (fun i => coind (r i) (ρ.pull (l i))))):=
 .ofLinearEquiv (sq.equiv ρ) (fun d f => funext (sq.equiv_comm ρ d f))
include sq
end IsMackey
end Algebraic
open Topology CategoryTheory
variable {R H G D:Type} [CommRing R] [Group H] [Group G] [Group D]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace D]
variable {ι:Type} {E:ι → Type} [∀ i,Group (E i)] [∀ i,TopologicalSpace (E i)]
namespace CRep
variable [IsTopologicalGroup G] (φ:H →ₜ* G) (hφ:IsOpenEmbedding φ)
  (X:CRep R H)
end CRep
abbrev IsCMackey (φ:H →ₜ* G) (ψ:D →ₜ* G)
  (l : ∀ i,E i →ₜ* H) (r : ∀ i,E i →ₜ* D) (t:ι → G):Prop:=
 IsMackey φ.toMonoidHom ψ.toMonoidHom (fun i => (l i).toMonoidHom)
  (fun i => (r i).toMonoidHom) t
namespace IsCMackey
open CRep
variable [IsTopologicalGroup G] [IsTopologicalGroup D]
  {φ:H →ₜ* G} {ψ:D →ₜ* G}
  {l : ∀ i,E i →ₜ* H} {r : ∀ i,E i →ₜ* D} {t:ι → G}
  (sq:IsCMackey φ ψ l r t)
  (hφ:IsOpenEmbedding φ) (hr : ∀ i,IsOpenEmbedding (r i))
  (X:CRep R H)
def iso:(X.coind φ hφ).res ψ ≅ pi (fun i => (X.res (l i)).coind (r i) (hr i)) where
 hom:={
  hom:=(sq.equiv X.ρ).toLinearMap
  comm:=(sq.repEquiv X.ρ).comm
  cont:=continuous_pi fun i =>
   (continuous_induced_rng (f:=Subtype.val)).mpr (continuous_pi fun d =>
    (continuous_apply (t i*ψ d)).comp continuous_subtype_val)
 }
 inv:={
  hom:=(sq.equiv X.ρ).symm.toLinearMap
  comm:=(sq.repEquiv X.ρ).symm.comm
  cont:=by
   apply (continuous_induced_rng (f:=Subtype.val)).mpr
   apply continuous_pi
   intro g
   obtain ⟨h,i,d,rfl⟩:=sq.cover g
   change Continuous (fun f => ((sq.equiv X.ρ).symm f).1 _)
   simp only [sq.equiv_symm_apply]
   exact continuous_ρ continuous_const ((continuous_apply d).comp
    (continuous_subtype_val.comp (continuous_apply i)))
 }
 hom_inv_id:=hom_ext (sq.equiv X.ρ).symm_apply_apply
 inv_hom_id:=hom_ext (sq.equiv X.ρ).apply_symm_apply
end IsCMackey
end CurveBSD.BSD.Common
end
section
open CurveBSD
namespace CurveBSD.BSD.Common
open CurveBSD
structure ArtinRep (K:Type) [Field K] extends FiniteRep ℂ (GalAbs K) where
 openKer:IsOpen (ρ.ker:Set (GalAbs K))
namespace ArtinRep
variable {K:Type} [Field K]
instance:CoeSort (ArtinRep K) Type:=⟨fun V => V.toFiniteRep⟩
def triv (K:Type) [Field K]:ArtinRep K where
 carrier:=ℂ
 ρ:=Representation.trivial _ _ _
 openKer:=by
  convert isOpen_univ
  ext
  simp [Representation.trivial]
@[simp] theorem dim_triv:(triv K).dim=1:=Module.finrank_self _
@[simp] theorem character_triv (g:GalAbs K):
  (triv K).character g=1:=by
 change LinearMap.trace ℂ ℂ 1=_
 simp [LinearMap.trace_one]
variable (A:ArtinRep K)
abbrev Image:=GalAbs K ⧸ A.ρ.ker
lemma finite_image [CharZero K]:Finite A.Image:=
 A.ρ.ker.quotient_finite_of_isOpen A.openKer
def faithful:Representation ℂ A.Image A:=
 QuotientGroup.lift _ A.ρ le_rfl
@[simp] theorem faithful_mk (g:GalAbs K):A.faithful (g:A.Image)=A.ρ g:=rfl
open scoped ComplexConjugate
lemma character_inv [CharZero K] (g:GalAbs K):
  A.character g⁻¹=conj (A.character g):=
 letI:=A.finite_image
 A.faithful.character_inv (g:A.Image)
def dual:ArtinRep K where
 toFiniteRep:=A.toFiniteRep.dual
 openKer:=by
  apply Subgroup.isOpen_mono _ A.openKer
  intro g hg
  have h:A.ρ g⁻¹=1:=A.ρ.ker.inv_mem hg
  change A.ρ.dual g=1
  rw [Representation.dual_apply,h]
  rfl
@[simp] theorem character_dual [CharZero K] (g:GalAbs K):
  A.dual.character g=conj (A.character g):=by
 rw [← character_inv]
 exact Representation.char_dual _ _
end ArtinRep
structure ArtinTerm where
 K:Type
 [field:Field K]
 [number:NumberField K]
 [places:Places K]
 A:ArtinRep K
noncomputable instance projection509L121p1:BsdAux.TypeOf (@ArtinTerm.field) := @ArtinTerm.field
noncomputable instance projection509L121p2:BsdAux.TypeOf (@ArtinTerm.number) := @ArtinTerm.number
noncomputable instance projection509L121p3:BsdAux.TypeOf (@ArtinTerm.places) := @ArtinTerm.places
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CommRingCat
open scoped TensorProduct
namespace BSD.Common
variable {R A B C X Y:Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
 [CommRing X] [CommRing Y]
def RingPushout (f:R →+* A) (g:R →+* B) (i:A →+* C) (j:B →+* C):Prop:=
 IsPushout (ofHom f) (ofHom g) (ofHom i) (ofHom j)
namespace RingPushout
variable {f:R →+* A} {g:R →+* B} {i:A →+* C} {j:B →+* C}
variable (h:RingPushout f g i j)
include h
lemma isPushout:IsPushout (ofHom f) (ofHom g) (ofHom i) (ofHom j):=h
lemma comm:i.comp f=j.comp g:=
 congrArg Hom.hom h.isPushout.w
lemma ext {a b:C →+* X} (h₁:a.comp i=b.comp i) (h₂:a.comp j=b.comp j):
  a=b:=
 congrArg Hom.hom (h.isPushout.hom_ext (k:=ofHom a) (l:=ofHom b)
  (congrArg ofHom h₁) (congrArg ofHom h₂))
def desc (a:A →+* X) (b:B →+* X) (w:a.comp f=b.comp g):C →+* X:=
 (h.isPushout.desc (ofHom a) (ofHom b) (congrArg ofHom w)).hom
variable {a:A →+* X} {b:B →+* X} {w:a.comp f=b.comp g}
@[simp] lemma desc_left:(h.desc a b w).comp i=a:=
 congrArg Hom.hom (h.isPushout.inl_desc (ofHom a) (ofHom b) (congrArg ofHom w))
@[simp] lemma desc_right:(h.desc a b w).comp j=b:=
 congrArg Hom.hom (h.isPushout.inr_desc (ofHom a) (ofHom b) (congrArg ofHom w))
lemma flip:RingPushout g f j i:=h.isPushout.flip
lemma ofEquiv (e:C ≃+* X) (ha:e.toRingHom.comp i=a) (hb:e.toRingHom.comp j=b):
  RingPushout f g a b:=
 h.isPushout.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso rfl rfl
  (congrArg ofHom ha) (congrArg ofHom hb)
omit h
variable (R A B C)
lemma tensorProduct [Algebra R A] [Algebra R B]:
  RingPushout (algebraMap R A) (algebraMap R B) (algebraMap A (A ⊗[R] B))
   Algebra.TensorProduct.includeRight.toRingHom:=
 isPushout_tensorProduct R A B
end RingPushout
namespace Weil
variable {K:Type} [CommRing K] (L:Type) [CommRing L] [Algebra K L] (f:K →+* A)
def BC:=letI:=f.toAlgebra; L ⊗[K] A
namespace BC
instance:CommRing (BC L f):=
 letI:=f.toAlgebra
 (inferInstance:CommRing (L ⊗[K] A))
def left:L →+* BC L f:=letI:=f.toAlgebra; algebraMap L (L ⊗[K] A)
def right:A →+* BC L f:=
 letI:=f.toAlgebra
 (Algebra.TensorProduct.includeRight:A →ₐ[K] (L ⊗[K] A)).toRingHom
lemma push:RingPushout (algebraMap K L) f (left L f) (right L f):=
 letI:=f.toAlgebra
 RingPushout.tensorProduct K L A
variable {f} {g:K →+* B}
def map (i:A →+* B) (h:i.comp f=g):BC L f →+* BC L g:=
 (push L f).desc (left L g) ((right L g).comp i) (by
  rw [RingHom.comp_assoc,h]
  exact (push L g).comm)
@[simp] lemma map_left {i:A →+* B} {h:i.comp f=g}:
  (map L i h).comp (left L f)=left L g:=
 (push L f).desc_left
@[simp] lemma map_right {i:A →+* B} {h:i.comp f=g}:
  (map L i h).comp (right L f)=(right L g).comp i:=
 (push L f).desc_right
end BC
end Weil
end BSD.Common
end CurveBSD
end
end
namespace CurveBSD.BSD.Common
open GalAbs
section Factor
variable {I:Type*} {R:I → Type*} [∀ i,CommRing (R i)]
  {S:Type*} [CommRing S]
lemma exists_factor_pi [Finite I] [IsDomain S] (f:(∀ i,R i) →+* S):
  ∃ (i:I) (g:R i →+* S),g.comp (Pi.evalRingHom R i)=f:=by
 obtain ⟨i,q,h⟩:=PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker f,RingHom.ker_isPrime f⟩
 have he:Ideal.comap (Pi.evalRingHom R i) q.asIdeal=RingHom.ker f:=
  congrArg PrimeSpectrum.asIdeal h
 have hk:RingHom.ker (Pi.evalRingHom R i)≤RingHom.ker f:=by
  rw [← he]
  exact Ideal.ker_le_comap _
 exact ⟨i,_,RingHom.liftOfSurjective_comp _ (Function.surjective_eval _) ⟨f,hk⟩⟩
lemma index_eq_of_factor_pi [Nontrivial S] {i j:I} {f:R i →+* S} {g:R j →+* S}
  (h:f.comp (Pi.evalRingHom R i)=g.comp (Pi.evalRingHom R j)):i=j:=by
 classical
 by_contra hn
 have he:=DFunLike.congr_fun h (Pi.single j 1)
 simp [hn] at he
end Factor
variable {K L F:Type} [Field K] [Field L] [Field F]
  [Algebra K L] [Algebra K F]
  (a:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (b:AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
section Translator
variable {E:Type} [Field E] [Algebra L E] [Algebra F E]
  (c:AlgebraicClosure L →ₐ[L] AlgebraicClosure E)
  (d:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
def IsTranslator (t:GalAbs K):Prop:=
 ∀ x,c (a (t x))=d (b x)
lemma exists_translator
  (w:(algebraMap L E).comp (algebraMap K L) =
   (algebraMap F E).comp (algebraMap K F)):
  ∃ t,IsTranslator a b c d t:=by
 let i:=c.toRingHom.comp a.toRingHom
 let j:=d.toRingHom.comp b.toRingHom
 let:=(i.comp (algebraMap K _)).toAlgebra
 let f:AlgebraicClosure K →ₐ[K] AlgebraicClosure E:=⟨i,fun _ => rfl⟩
 let g:AlgebraicClosure K →ₐ[K] AlgebraicClosure E:=⟨j,fun x => by
  change d (b _)=c (a (algebraMap _ _ x))
  rw [b.commutes,a.commutes,IsScalarTower.algebraMap_apply K F,
   IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),d.commutes,c.commutes,
   IsScalarTower.algebraMap_apply F E,IsScalarTower.algebraMap_apply L E]
  exact congrArg _ (DFunLike.congr_fun w.symm x)⟩
 exact exists_gal_precomp f g
variable {a b c d} {t t':GalAbs K}
lemma IsTranslator.comm (h:IsTranslator a b c d t) (e:GalAbs E):
  restrict a (restrict c e)*t=t*restrict b (restrict d e):=by
 refine AlgEquiv.ext fun x => embedding_injective a (embedding_injective c ?_)
 rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,h,restrict_apply,restrict_apply,
  h,restrict_apply,restrict_apply]
lemma IsTranslator.embedding [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic F E]
  (h:IsTranslator a b c d t) (x):
  b (t⁻¹ (embedding a x))=embedding d (algebraMap L E x):=by
 apply embedding_injective d
 rw [embedding_commutes, ← h, ← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,
  embedding_commutes,c.commutes,IsScalarTower.algebraMap_apply L E]
end Translator
variable {I:Type} {E:I → Type} [∀ i,Field (E i)]
  [∀ i,Algebra L (E i)] [∀ i,Algebra F (E i)]
  (hp:RingPushout (algebraMap K L) (algebraMap K F)
   (.pi fun i => algebraMap L (E i)) (.pi fun i => algebraMap F (E i)))
include hp in
lemma RingPushout.factor [Finite I] {S:Type} [CommRing S] [IsDomain S]
  [Algebra F S] [Algebra K S] [IsScalarTower K F S]
  (u:L →ₐ[K] S):
  ∃ (i:I) (v:E i →ₐ[F] S), ∀ x,u x=v (algebraMap L (E i) x):=by
 have w:u.toRingHom.comp (algebraMap K L) =
   (algebraMap F S).comp (algebraMap K F):=
  u.comp_algebraMap.trans (IsScalarTower.algebraMap_eq K F S)
 obtain ⟨i,v,h⟩:=exists_factor_pi (hp.desc _ _ w)
 have vs (x:F):v (algebraMap F (E i) x)=algebraMap F S x:=
  DFunLike.congr_fun (show (v.comp (Pi.evalRingHom E i)).comp
   (.pi fun i => algebraMap F (E i))=algebraMap F S from by rw [h,hp.desc_right]) x
 exact ⟨i,⟨v,vs⟩,fun x => DFunLike.congr_fun
  (show u.toRingHom=(v.comp (Pi.evalRingHom E i)).comp
   (.pi fun i => algebraMap L (E i)) from by rw [h,hp.desc_left]) x⟩
include hp in
lemma RingPushout.factor_unique {S:Type} [CommRing S] [Algebra F S]
  {i j} (v:E i →ₐ[F] S) (v':E j →ₐ[F] S)
  (h : ∀ x:L,v (algebraMap L _ x)=v' (algebraMap L _ x)):
  v.toRingHom.comp (Pi.evalRingHom E i)=v'.toRingHom.comp (Pi.evalRingHom E j):=
 hp.ext (RingHom.ext h) (RingHom.ext fun x => (v.commutes x).trans (v'.commutes x).symm)
variable [Algebra.IsAlgebraic K L] [∀ i,Algebra.IsAlgebraic F (E i)]
  (c : ∀ i,AlgebraicClosure L →ₐ[L] AlgebraicClosure (E i))
  (d : ∀ i,AlgebraicClosure F →ₐ[F] AlgebraicClosure (E i))
  {t:I → GalAbs K}
  (ht : ∀ i,IsTranslator a b (c i) (d i) (t i))
include hp ht in
private lemma stabilize (h) (i j) (δ)
  (he:restrict a h*t i=t j*restrict b δ):
  (embedding (d i)).toRingHom.comp (Pi.evalRingHom E i) =
   (δ⁻¹.toAlgHom.comp (embedding (d j))).toRingHom.comp (Pi.evalRingHom E j):=by
 apply hp.factor_unique
 intro x
 change _=δ⁻¹ (embedding _ _)
 rw [← (ht i).embedding, ← (ht j).embedding, ← restrict_apply, ← AlgEquiv.mul_apply,
  map_inv, ← mul_inv_rev, ← he,mul_inv_rev, ← map_inv,AlgEquiv.mul_apply,restrict_embedding]
include hp ht in
lemma galMackey [Finite I]:
  IsCMackey (restrict a) (restrict b)
   (fun i => restrict (c i)) (fun i => restrict (d i)) t where
 comm i:=(ht i).comm
 disjoint h i j δ he:=index_eq_of_factor_pi (stabilize a b hp c d ht h i j δ he)
 lift h i δ he:=by
  have hs:=stabilize a b hp c d ht h i i δ he
  have hh:δ∈(restrict (d i)).range:=by
   rw [mem_range_restrict]
   intro x
   obtain ⟨y,rfl⟩:=Function.surjective_eval (β:=E) i x
   have hy:embedding (d i) (y i)=δ⁻¹ (embedding (d i) (y i)):=
    DFunLike.congr_fun hs y
   simpa using congrArg δ hy
  obtain ⟨e,rfl⟩:=hh
  refine ⟨e,restrict_injective a (mul_right_cancel (((ht i).comm e).trans he.symm)),rfl⟩
 cover g:=by
  obtain ⟨i,v,hv⟩:=hp.factor (b.comp (g⁻¹.toAlgHom.comp (embedding a)))
  obtain ⟨δ,hδ⟩:=exists_gal_postcomp (embedding (d i)) v
  have hr:g*restrict b δ*(t i)⁻¹∈(restrict a).range:=by
   rw [mem_range_restrict]
   intro x
   rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply]
   have hh:restrict b δ ((t i)⁻¹ (embedding a x))=g⁻¹ (embedding a x):=by
    apply embedding_injective b
    rw [restrict_apply,(ht i).embedding,hδ]
    exact (hv x).symm
   rw [hh]
   simp
  obtain ⟨h,hh⟩:=hr
  refine ⟨h,i,δ⁻¹, ?_⟩
  rw [hh,inv_mul_cancel_right,map_inv]
  exact (mul_inv_cancel_right g (restrict b δ)).symm
end CurveBSD.BSD.Common
noncomputable section
section
open CurveBSD
namespace CurveBSD
open CurveBSD
open Matrix
open scoped ComplexConjugate RepNotation BigOperators
namespace BSD.Common.Irr
variable {G:Type} [Group G]
section
variable [Fintype G] (r:Irr G)
lemma fourier_eq_expect (f:G → ℂ):
  r.fourier f=𝔼 g,f g•r.matrix g⁻¹:=by
 rw [fourier_apply,Nat.card_eq_fintype_card,Finset.expect,Finset.card_univ]
 conv_rhs => rw [← algebraMap_smul ℂ]
 congr 1
 simp
lemma coeff_eq_expect (f:G → ℂ):
  r.coeff f=𝔼 g,f g*r.char g⁻¹:=by
 rw [coeff_apply,Fintype.expect_eq_sum_div_card,Nat.card_eq_fintype_card,div_eq_inv_mul]
lemma trace_fourier_mul_matrix (f:G → ℂ) (g:G):
  (r.fourier f*r.matrix g).trace=𝔼 x,f x*r.char (x⁻¹*g):=by
 simp [fourier_apply,Finset.sum_mul, ← map_mul,Fintype.expect_eq_sum_div_card,
  Nat.card_eq_fintype_card,div_eq_inv_mul]
lemma trace_mul_fourier_conjTranspose (A:r.Mat) (h:G → ℂ):
  (A*(r.fourier h)ᴴ).trace=𝔼 g,(A*r.matrix g).trace*conj (h g):=by
 simp [fourier_apply,matrix_inv,conjTranspose_sum,Finset.mul_sum,Fintype.expect_eq_sum_div_card,
  Nat.card_eq_fintype_card,div_eq_inv_mul,mul_comm]
end
section
variable [Finite G]
lemma trace_fourier (r:Irr G) (f:G → ℂ):
  (r.fourier f).trace=r.coeff f:=by
 let:=Fintype.ofFinite G
 simpa [coeff_eq_expect] using r.trace_fourier_mul_matrix f 1
lemma inversion (f:G → ℂ) (g:G):
  ∑ r:Irr G,(r.d:ℂ)*(r.fourier f*r.matrix g).trace=f g:=by
 classical
 let:=Fintype.ofFinite G
 simp_rw [trace_fourier_mul_matrix,Finset.mul_expect]
 rw [← Finset.expect_sum_comm]
 simp_rw [mul_left_comm _ (f _), ← Finset.mul_sum,sum_d_mul_char]
 rw [Fintype.expect_eq_sum_div_card]
 simp [inv_mul_eq_one, ← Nat.card_eq_fintype_card,NeZero.ne]
lemma fourier_injective {f h:G → ℂ} (he : ∀ r:Irr G,r.fourier f=r.fourier h):
  f=h:=by
 funext g
 rw [← inversion f, ← inversion h]
 simp_rw [he]
def fourierEquiv:(G → ℂ) ≃ₗ[ℂ] (∀ r:Irr G,r.Mat):=
 LinearEquiv.ofBijective (LinearMap.pi fourier) <| by
  have hi:Function.Injective (LinearMap.pi (fourier (G:=G))):=
   fun _ _ h => fourier_injective (congrFun h)
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  let:=Fintype.ofFinite G
  simp [Mat,Module.finrank_pi_fintype,Module.finrank_matrix, ← sq,
   sum_d_sq,Nat.card_eq_fintype_card]
@[simp] lemma fourierEquiv_apply (f:G → ℂ) (r:Irr G):
  fourierEquiv f r=r.fourier f:=rfl
lemma fourierEquiv_symm_apply (A : ∀ r:Irr G,r.Mat) (g:G):
  fourierEquiv.symm A g = ∑ r:Irr G,(r.d:ℂ)*(A r*r.matrix g).trace:=by
 rw [← inversion (fourierEquiv.symm A)]
 simp_rw [← fourierEquiv_apply,LinearEquiv.apply_symm_apply]
end
lemma plancherel [Fintype G] (f h:G → ℂ):
  ∑ r:Irr G,(r.d:ℂ)*(r.fourier f*(r.fourier h)ᴴ).trace =
   𝔼 g,f g*conj (h g):=by
 simp_rw [trace_mul_fourier_conjTranspose,Finset.mul_expect, ← mul_assoc]
 rw [← Finset.expect_sum_comm]
 simp_rw [← Finset.sum_mul,inversion]
variable [Finite G] (r:Irr G)
lemma star_pairing (f h:G → ℂ):
  (((star r).fourier (fun g => conj (f g))) *
   ((star r).fourier (fun g => conj (h g)))ᴴ).trace =
   conj ((r.fourier f*(r.fourier h)ᴴ).trace):=by
 let:=Fintype.ofFinite G
 simp [trace_mul_fourier_conjTranspose,trace_fourier_mul_matrix,
  Fintype.expect_eq_sum_div_card]
lemma fourier_mul_left (f:G → ℂ) (x:G):
  r.fourier (fun g => f (x*g))=r.fourier f*r.matrix x:=by
 let:=Fintype.ofFinite G
 rw [fourier_eq_expect,fourier_eq_expect,Finset.expect_mul]
 apply Fintype.expect_equiv (Equiv.mulLeft x)
 simp [← map_mul]
lemma fourier_mul_right (f:G → ℂ) (x:G):
  r.fourier (fun g => f (g*x))=r.matrix x*r.fourier f:=by
 let:=Fintype.ofFinite G
 rw [fourier_eq_expect,fourier_eq_expect,Finset.mul_expect]
 apply Fintype.expect_equiv (Equiv.mulRight x)
 simp [← map_mul]
lemma schur (A:r.Mat) (h : ∀ g,A*r.matrix g=r.matrix g*A):
  A=(A.trace/r.d)•1:=by
 let T:(Representation.IntertwiningMap r.rep r.rep) := .ofLinearMap A.toLin' fun g v => by
  change A *ᵥ r.matrix g *ᵥ v=r.matrix g *ᵥ A *ᵥ v
  rw [mulVec_mulVec,mulVec_mulVec,h]
 obtain ⟨z,hz⟩:=
  Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
 have he:A=z•1:=by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_smul,map_one]
  exact congrArg Representation.IntertwiningMap.toLinearMap hz.symm
 rw [he]
 simp [NeZero.ne]
lemma fourier_central {f:G → ℂ}
  (hf : ∀ x g,f (x*g*x⁻¹)=f g):
  r.fourier f=(r.coeff f/r.d)•1:=by
 rw [← trace_fourier]
 apply schur
 intro x
 rw [← fourier_mul_left, ← fourier_mul_right]
 congr 1
 funext g
 simpa [mul_assoc] using hf x (g*x)
lemma expect_matrix {μ:Law G} (hμ:μ.IsCentral):
  μ.expect r.matrix=(μ.expect r.char/r.d)•1:=by
 let:=Fintype.ofFinite G
 have ht:(μ.expect r.matrix).trace=μ.expect r.char:=by
  simp [Law.expect_eq]
 rw [← ht]
 apply schur
 intro x
 rw [Law.expect_eq,Finset.sum_mul,Finset.mul_sum]
 symm
 apply Fintype.sum_equiv (MulAut.conj x).toEquiv
 simp [← map_mul,hμ x]
lemma mem_unitaryGroup (g:G):r.matrix g∈Matrix.unitaryGroup _ ℂ:=by
 rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose, ← matrix_inv,
  ← map_mul,mul_inv_cancel,map_one]
lemma norm_matrix_le (g:G) (i j:Fin r.d) : ‖r.matrix g i j‖ ≤ 1:=
 entry_norm_bound_of_unitary (r.mem_unitaryGroup g) _ _
lemma norm_char_le (g:G) : ‖r.char g‖ ≤ r.d:=by
 rw [← trace_matrix,Matrix.trace]
 apply (norm_sum_le _ _).trans
 exact (Finset.sum_le_sum fun i _ => r.norm_matrix_le g i i).trans (by simp)
open scoped ComplexOrder in
lemma matrix_eq_one_iff (g:G):r.matrix g=1 ↔ r.char g=r.d:=by
 constructor
 · intro h; rw [← trace_matrix,h]; simp
 · intro h
   rw [← sub_eq_zero, ← Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
   simp [mul_sub,sub_mul, ← matrix_inv, ← map_mul,char_inv,h]
@[simp] lemma one_matrix (g:G):(1:Irr G).matrix g=1:=by
 simp [matrix_eq_one_iff]
lemma fourier_conj_inv (f:G → ℂ):
  r.fourier (fun g => conj (f g⁻¹))=(r.fourier f)ᴴ:=by
 let:=Fintype.ofFinite G
 simp only [fourier_apply,conjTranspose_smul,conjTranspose_sum,star_inv₀,star_natCast]
 congr 1
 apply Fintype.sum_equiv (Equiv.inv G)
 simp [← matrix_inv]
lemma char_conj (x g:G):r.char (x*g*x⁻¹)=r.char g:=by
 rw [← character_rep]
 exact Representation.char_conj ..
lemma fourier_char (s:Irr G) [Decidable (r=s)]:
  r.fourier s.char=if r=s then (r.d:ℂ)⁻¹•1 else 0:=by
 rw [fourier_central _ s.char_conj,coeff_char]
 by_cases h:s=r <;> simp [h]
 simp [Ne.symm h]
end BSD.Common.Irr
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
def spMap (f:R →+* S):Spec (.of S) ⟶ Spec (.of R):=
 Spec.map (CommRingCat.ofHom f)
@[simp] lemma spMap_id:spMap (.id R)=𝟙 _:=
 Spec.map_id _
lemma spMap_comp (f:R →+* S) (g:S →+* T):
  spMap (g.comp f)=spMap g ≫ spMap f:=
 Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
abbrev spOver (f:R →+* S):Over (Spec (.of R)):=
 Over.mk (spMap f)
abbrev spOverMap {f:R →+* S} {g:R →+* T} (i:S →+* T)
  (h:i.comp f=g):spOver g ⟶ spOver f:=
 Over.homMk (spMap i) ((spMap_comp f i).symm.trans (congrArg spMap h))
structure SchemeModel
  (pt:{S:Type} → [CommRing S] → (R →+* S) → Type)
  (map:{S T:Type} → [CommRing S] → [CommRing T] → {f:R →+* S} → {g:R →+* T} →
   (i:S →+* T) → i.comp f=g → pt f → pt g) where
 obj:Over (Spec (.of R))
 equiv {S:Type} [CommRing S] (f:R →+* S):pt f ≃ (spOver f ⟶ obj)
 naturality {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
   (i:S →+* T) (h:i.comp f=g) (x:pt f):
  equiv g (map i h x)=spOverMap i h ≫ equiv f x
structure Sch (R:Type) [CommRing R] where
 pt {S:Type} [CommRing S]:(R →+* S) → Type
 map {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}:
  (i:S →+* T) → i.comp f=g → pt f → pt g
 representable:Nonempty (SchemeModel (@pt) (@map))
structure GS (R:Type) [CommRing R] where
 pt {S:Type} [CommRing S]:(R →+* S) → Type
 [group {S:Type} [CommRing S] (f:R →+* S):AddCommGroup (pt f)]
 map {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}:
  (i:S →+* T) → i.comp f=g → pt f →+ pt g
 representable:Nonempty (SchemeModel (@pt) (fun i h => map i h))
noncomputable instance projection331L78p1:BsdAux.TypeOf (@GS.group) := @GS.group
abbrev GS.space (G:GS R):Sch R where
 pt:=G.pt
 map i h:=G.map i h
 representable:=G.representable
abbrev Sch.Model (X:Sch R):=SchemeModel (@X.pt) (@X.map)
abbrev GS.Model (G:GS R):=G.space.Model
def Sch.model (X:Sch R):X.Model:=X.representable.some
abbrev GS.model (G:GS R):=G.space.model
abbrev Sch.scheme (X:Sch R):=X.model.obj
abbrev GS.scheme (G:GS R):=G.space.scheme
def Sch.dim (X:Sch R):ℕ:=(topologicalKrullDim X.scheme.left).unbotD 0 |>.toNat
abbrev GS.dim (G:GS R):=G.space.dim
abbrev Sch.pts (X:Sch R) (S:Type) [CommRing S] [Algebra R S]:=X.pt (algebraMap R S)
abbrev GS.pts (G:GS R) (S:Type) [CommRing S] [Algebra R S]:=G.pt (algebraMap R S)
variable {K L:Type} [Field K] [Field L]
class GS.IsAV (G:GS K):Prop where
 exists_model : ∃ m:G.Model,
  Smooth m.obj.hom∧IsProper m.obj.hom∧GeometricallyIntegral m.obj.hom
structure AV (K:Type) [Field K] extends GS K where
 isAV:toGS.IsAV
noncomputable instance projection331L111p1:BsdAux.TypeOf (@AV.isAV) := @AV.isAV
instance:Coe (AV K) (GS K):=⟨AV.toGS⟩
lemma Sch.map_id (X:Sch R) {f:R →+* S} (x:X.pt f):
  X.map (.id S) (show (RingHom.id _).comp f=f from rfl) x=x:=by
 apply (X.model.equiv f).injective
 rw [X.model.naturality]
 have:spOverMap (f:=f) (g:=f) (.id S) rfl=𝟙 _:=by
  ext1
  exact spMap_id
 rw [this,Category.id_comp]
lemma GS.map_id (G:GS R) {f:R →+* S} (x:G.pt f):
  G.map (g:=f) (.id S) rfl x=x:=G.space.map_id x
@[simp] theorem rewrite331L126p1:BsdAux.TypeOf (@Sch.map_id) := @Sch.map_id
@[simp] theorem rewrite331L126p2:BsdAux.TypeOf (@GS.map_id) := @GS.map_id
variable {f:R →+* S} {g:R →+* T} {k:R →+* U}
lemma ringHom_triangle {i:S →+* T} {j:T →+* U}
  (hi:i.comp f=g) (hj:j.comp g=k):(j.comp i).comp f=k:=by
 subst g k
 rfl
lemma Sch.map_map (X:Sch R) (i:S →+* T) (hi:i.comp f=g)
  (j:T →+* U) (hj:j.comp g=k) (x:X.pt f):
  X.map j hj (X.map i hi x)=X.map (j.comp i) (ringHom_triangle hi hj) x:=by
 apply (X.model.equiv k).injective
 rw [X.model.naturality,X.model.naturality,X.model.naturality, ← Category.assoc]
 congr 1
 ext1
 exact (spMap_comp i j).symm
lemma GS.map_map (G:GS R) (i:S →+* T) (hi:i.comp f=g)
  (j:T →+* U) (hj:j.comp g=k) (x:G.pt f):
  G.map j hj (G.map i hi x)=G.map (j.comp i) (ringHom_triangle hi hj) x:=
 G.space.map_map i hi j hj x
lemma right_whisker (a:R →+* S) {b:S →+* T} {c:S →+* U} {i:T →+* U}
  (h:i.comp b=c):i.comp (b.comp a)=c.comp a:=by subst c; rfl
section
def spPullEquiv (X:Over (Spec (.of R))) (a:R →+* S) (b:S →+* T):
  (spOver (b.comp a) ⟶ X) ≃ (spOver b ⟶ (Over.pullback (spMap a)).obj X) where
 toFun u:=Over.homMk (pullback.lift u.left (spMap b) ((Over.w u).trans (spMap_comp a b)))
  (pullback.lift_snd _ _ _)
 invFun u:=Over.homMk (u.left ≫ pullback.fst _ _) (by
  rw [Category.assoc,pullback.condition, ← Category.assoc]
  exact (congrArg (· ≫ spMap a) (Over.w u)).trans (spMap_comp a b).symm)
 left_inv u:=by ext1; exact pullback.lift_fst _ _ _
 right_inv u:=by
  ext1
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans (Over.w u).symm
def SchemeModel.bc
  {pt:{S:Type} → [CommRing S] → (R →+* S) → Type}
  {map:{S T:Type} → [CommRing S] → [CommRing T] → {f:R →+* S} → {g:R →+* T} →
   (i:S →+* T) → i.comp f=g → pt f → pt g}
  (m:SchemeModel (@pt) (@map)) (a:R →+* S):
  SchemeModel (fun b => pt (b.comp a)) (fun i h => map i (right_whisker a h)) where
 obj:=(Over.pullback (spMap a)).obj m.obj
 equiv b:=(m.equiv (b.comp a)).trans (spPullEquiv _ a b)
 naturality {T U} _ _ {b c} i h x:=by
  apply (spPullEquiv m.obj a c).symm.injective
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [m.naturality]
  ext1
  simp [spPullEquiv,spOverMap]
end
abbrev Sch.bc (X:Sch R) (a:R →+* S):Sch S where
 pt b:=X.pt (b.comp a)
 map i h:=X.map i (right_whisker a h)
 representable:=⟨X.model.bc a⟩
abbrev GS.bc (G:GS R) (a:R →+* S):GS S where
 pt b:=G.pt (b.comp a)
 group _:=G.group _
 map i h:=G.map i (right_whisker a h)
 representable:=(G.space.bc a).representable
instance (G:GS K) [h:G.IsAV] (a:K →+* L):(G.bc a).IsAV where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=h.exists_model
  refine ⟨m.bc a, ?_⟩
  change Smooth (pullback.snd m.obj.hom (spMap a)) ∧
   IsProper (pullback.snd m.obj.hom (spMap a)) ∧
   GeometricallyIntegral (pullback.snd m.obj.hom (spMap a))
  exact ⟨by infer_instance,by infer_instance,by infer_instance⟩
abbrev AV.bc (A:AV K) (a:K →+* L):AV L where
 toGS:=A.toGS.bc a
 isAV:=inferInstance
namespace Sch
structure NatHom (X Y:Sch R) where
 app {S:Type} [CommRing S] (f:R →+* S):X.pt f → Y.pt f
 naturality {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
   (i:S →+* T) (h:i.comp f=g) (x:X.pt f):
  app g (X.map i h x)=Y.map i h (app f x)
instance:Category (Sch R) where
 Hom:=NatHom
 id X:=⟨fun _ x => x,fun _ _ _ => rfl⟩
 comp u v:=⟨fun f x => v.app f (u.app f x),
  fun i h x => by rw [u.naturality,v.naturality]⟩
variable {X Y Z:Sch R}
abbrev Hom (X Y:Sch R):=X ⟶ Y
lemma hom_ext {u v:X ⟶ Y}
  (h : ∀ {S} [CommRing S] (f:R →+* S) (x:X.pt f),u.app f x=v.app f x):u=v:=by
 suffices aux : ∀ u₀ v₀:NatHom X Y,
   (∀ {S} [CommRing S] (f:R →+* S) (x:X.pt f),u₀.app f x=v₀.app f x) → u₀=v₀ by
  exact aux u v h
 intro u₀ v₀ h₀
 cases u₀; cases v₀
 congr
 funext S _ f x
 exact h₀ f x
@[simp] lemma id_app (X:Sch R) (f:R →+* S) (x:X.pt f):(𝟙 X:X ⟶ X).app f x=x:=rfl
@[simp] lemma comp_app (u:X ⟶ Y) (v:Y ⟶ Z) (f:R →+* S) (x:X.pt f):
  (u ≫ v).app f x=v.app f (u.app f x):=rfl
abbrev NatHom.bc (u:X ⟶ Y) (a:R →+* S):X.bc a ⟶ Y.bc a where
 app b:=u.app (b.comp a)
 naturality i h x:=u.naturality i (right_whisker a h) x
abbrev baseChange (a:R →+* S):Sch R ⥤ Sch S where
 obj X:=X.bc a
 map u:=u.bc a
abbrev ofOver (X:Over (Spec (.of R))):Sch R where
 pt f:=spOver f ⟶ X
 map i h x:=spOverMap i h ≫ x
 representable:=⟨⟨X,fun _ => Equiv.refl _,fun _ _ _ => rfl⟩⟩
end Sch
namespace GS
structure NatHom (X Y:GS R) where
 app {S:Type} [CommRing S] (f:R →+* S):X.pt f →+ Y.pt f
 naturality {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
   (i:S →+* T) (h:i.comp f=g) (x:X.pt f):
  app g (X.map i h x)=Y.map i h (app f x)
instance:Category (GS R) where
 Hom:=NatHom
 id X:=⟨fun _ => .id _,fun _ _ _ => rfl⟩
 comp u v:=⟨fun f => (v.app f).comp (u.app f),
  fun i h x => by
   simp only [AddMonoidHom.coe_comp,Function.comp_apply]
   rw [u.naturality,v.naturality]⟩
variable {X Y Z:GS R}
abbrev Hom (X Y:GS R):=X ⟶ Y
lemma hom_ext {u v:X ⟶ Y}
  (h : ∀ {S} [CommRing S] (f:R →+* S) (x:X.pt f),u.app f x=v.app f x):u=v:=by
 suffices aux : ∀ u₀ v₀:NatHom X Y,
   (∀ {S} [CommRing S] (f:R →+* S) (x:X.pt f),u₀.app f x=v₀.app f x) → u₀=v₀ by
  exact aux u v h
 intro u₀ v₀ h₀
 cases u₀; cases v₀
 congr
 funext S _ f
 ext x
 exact h₀ f x
@[simp] lemma id_app (X:GS R) (f:R →+* S) (x:X.pt f):(𝟙 X:X ⟶ X).app f x=x:=rfl
@[simp] lemma comp_app (u:X ⟶ Y) (v:Y ⟶ Z) (f:R →+* S) (x:X.pt f):
  (u ≫ v).app f x=v.app f (u.app f x):=rfl
abbrev NatHom.bc (u:X ⟶ Y) (a:R →+* S):X.bc a ⟶ Y.bc a where
 app b:=u.app (b.comp a)
 naturality i h x:=u.naturality i (right_whisker a h) x
abbrev baseChange (a:R →+* S):GS R ⥤ GS S where
 obj X:=X.bc a
 map u:=u.bc a
abbrev NatHom.space (u:X ⟶ Y):X.space ⟶ Y.space where
 app f:=u.app f
 naturality i h x:=u.naturality i h x
abbrev homGroup (X Y:GS R):AddCommGroup (X ⟶ Y):=
 letI:Zero (X ⟶ Y):=⟨⟨fun _ => 0,by intros; simp⟩⟩
 letI:Add (X ⟶ Y):=⟨fun u v => ⟨fun f => u.app f+v.app f,
  by intros; simp [NatHom.naturality]⟩⟩
 letI:Neg (X ⟶ Y):=⟨fun u => ⟨fun f => -u.app f,
  by intros; simp [NatHom.naturality]⟩⟩
 letI:Sub (X ⟶ Y):=⟨fun u v => ⟨fun f => u.app f-v.app f,
  by intros; simp [NatHom.naturality]⟩⟩
 letI:SMul ℕ (X ⟶ Y):=⟨fun n u => ⟨fun f => n•u.app f,
  by intros; simp [NatHom.naturality]⟩⟩
 letI:SMul ℤ (X ⟶ Y):=⟨fun n u => ⟨fun f => n•u.app f,
  by intros; simp [NatHom.naturality]⟩⟩
 Function.Injective.addCommGroup
  (fun u S _ f => u.app f:(X ⟶ Y) → ∀ (S:Type) [CommRing S] (f:R →+* S),
   X.pt f →+ Y.pt f)
  (by intro u v h; apply hom_ext; intro S _ f x; exact (DFunLike.congr_fun (congrFun (congrFun (congrFun h S) (inferInstance:CommRing S)) f) x))
  rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:Preadditive (GS R) :=
 { homGroup:=homGroup
 , add_comp X Y Z u v w:=by
    apply hom_ext; intro S _ f x
    exact (w.app f).map_add _ _
 , comp_add _ _ _ _ _ _:=rfl }
@[simp] lemma zero_app (f:R →+* S) (x:X.pt f):
  (0:X ⟶ Y).app f x=0:=rfl
@[simp] lemma add_app (u v:X ⟶ Y) (f:R →+* S) (x:X.pt f):
  (u+v).app f x=u.app f x+v.app f x:=rfl
@[simp] lemma neg_app (u:X ⟶ Y) (f:R →+* S) (x:X.pt f):
  (-u).app f x = -u.app f x:=rfl
@[simp] lemma sub_app (u v:X ⟶ Y) (f:R →+* S) (x:X.pt f):
  (u-v).app f x=u.app f x-v.app f x:=rfl
@[simp] lemma nsmul_app (n:ℕ) (u:X ⟶ Y) (f:R →+* S) (x:X.pt f):
  (n•u).app f x=n•u.app f x:=rfl
@[simp] lemma zsmul_app (n:ℤ) (u:X ⟶ Y) (f:R →+* S) (x:X.pt f):
  (n•u).app f x=n•u.app f x:=rfl
end GS
abbrev AV.Hom (A B:AV K):=A.toGS ⟶ B.toGS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Sch
variable (X:Sch R) {Y:Sch R}
variable {f:R →+* S} {g:R →+* T} {k:R →+* U}
lemma map_congr {i j:S →+* T} {hi:i.comp f=g} {hj:j.comp f=g}
  (e:i=j) (x:X.pt f):X.map i hi x=X.map j hj x:=by subst i; rfl
lemma map_map_eq {i:S →+* T} {j:T →+* U} {ij:S →+* U}
  {hi:i.comp f=g} {hj:j.comp g=k} {hij:ij.comp f=k}
  (e:j.comp i=ij) (x:X.pt f):
  X.map j hj (X.map i hi x)=X.map ij hij x:=by
 subst ij
 exact X.map_map i hi j hj x
abbrev transport {f f':R →+* S} (h:f=f'):X.pt f ≃ X.pt f' where
 toFun:=X.map (.id S) h
 invFun:=X.map (.id S) h.symm
 left_inv:=by subst h; intro; simp
 right_inv:=by subst h; intro; simp
@[simp] lemma transport_rfl (x:X.pt f):X.transport rfl x=x:=
 X.map_id _
abbrev mapPts [Algebra R S] [Algebra R T] (i:S →ₐ[R] T):X.pts S → X.pts T:=
 X.map _ i.comp_algebraMap
abbrev extend (S T:Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]:X.pts S → X.pts T:=
 X.mapPts (IsScalarTower.toAlgHom R S T)
variable [Algebra R S] [Algebra R T] [Algebra R U]
@[simp] lemma mapPts_id (x:X.pts S):X.mapPts (.id _ _) x=x:=X.map_id x
lemma mapPts_mapPts (i:S →ₐ[R] T) (j:T →ₐ[R] U) (x:X.pts S):
  X.mapPts j (X.mapPts i x)=X.mapPts (j.comp i) x:=
 X.map_map _ i.comp_algebraMap _ j.comp_algebraMap x
@[simp] lemma extend_self (x:X.pts S):X.extend S S x=x:=X.map_id x
@[simp] lemma mapPts_extend (i:S →ₐ[R] T) (x:X.pts R):
  X.mapPts i (X.extend R S x)=X.extend R T x:=
 X.map_map_eq i.comp_algebraMap _
instance:MulAction (S ≃ₐ[R] S) (X.pts S) where
 smul e:=X.mapPts e
 one_smul x:=X.map_id x
 mul_smul e e' x:=(X.mapPts_mapPts e'.toAlgHom e.toAlgHom x).symm
lemma smul_pts (e:S ≃ₐ[R] S) (x:X.pts S):e•x=X.mapPts e.toAlgHom x:=rfl
@[simp] lemma smul_extend (e:S ≃ₐ[R] S) (x:X.pts R):
  e•X.extend R S x=X.extend R S x:=
 X.mapPts_extend e.toAlgHom x
variable {X}
abbrev NatHom.onPts (u:X ⟶ Y) (S:Type) [CommRing S] [Algebra R S]:
  X.pts S → Y.pts S:=u.app (algebraMap R S)
lemma NatHom.onPts_mapPts (u:X ⟶ Y) (i:S →ₐ[R] T) (x:X.pts S):
  u.onPts T (X.mapPts i x)=Y.mapPts i (u.onPts S x):=
 u.naturality _ i.comp_algebraMap x
end Sch
namespace GS
variable (X:GS R) {Y:GS R}
variable {f:R →+* S} {g:R →+* T} {k:R →+* U}
lemma map_congr {i j:S →+* T} {hi:i.comp f=g} {hj:j.comp f=g}
  (e:i=j) (x:X.pt f):X.map i hi x=X.map j hj x:=by subst i; rfl
lemma map_map_eq {i:S →+* T} {j:T →+* U} {ij:S →+* U}
  {hi:i.comp f=g} {hj:j.comp g=k} {hij:ij.comp f=k}
  (e:j.comp i=ij) (x:X.pt f):
  X.map j hj (X.map i hi x)=X.map ij hij x:=by
 subst ij
 exact X.map_map i hi j hj x
abbrev transport {f f':R →+* S} (h:f=f'):X.pt f ≃+ X.pt f' where
 toFun:=X.map (.id S) h
 invFun:=X.map (.id S) h.symm
 map_add':=(X.map _ h).map_add
 left_inv:=by subst h; intro; simp
 right_inv:=by subst h; intro; simp
@[simp] lemma transport_rfl (x:X.pt f):X.transport rfl x=x:=
 X.map_id _
abbrev mapPts [Algebra R S] [Algebra R T] (i:S →ₐ[R] T):X.pts S →+ X.pts T:=
 X.map _ i.comp_algebraMap
abbrev extend (S T:Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]:X.pts S →+ X.pts T:=
 X.mapPts (IsScalarTower.toAlgHom R S T)
variable [Algebra R S] [Algebra R T] [Algebra R U]
@[simp] lemma mapPts_id (x:X.pts S):X.mapPts (.id _ _) x=x:=X.map_id x
lemma mapPts_mapPts (i:S →ₐ[R] T) (j:T →ₐ[R] U) (x:X.pts S):
  X.mapPts j (X.mapPts i x)=X.mapPts (j.comp i) x:=
 X.map_map _ i.comp_algebraMap _ j.comp_algebraMap x
@[simp] lemma extend_self (x:X.pts S):X.extend S S x=x:=X.map_id x
@[simp] lemma mapPts_extend (i:S →ₐ[R] T) (x:X.pts R):
  X.mapPts i (X.extend R S x)=X.extend R T x:=
 X.map_map_eq i.comp_algebraMap _
instance:DistribMulAction (S ≃ₐ[R] S) (X.pts S) where
 smul e:=X.mapPts e.toAlgHom
 one_smul x:=X.map_id x
 mul_smul e e' x:=(X.mapPts_mapPts e'.toAlgHom e.toAlgHom x).symm
 smul_zero e:=(X.mapPts e.toAlgHom).map_zero
 smul_add e:=(X.mapPts e.toAlgHom).map_add
lemma smul_pts (e:S ≃ₐ[R] S) (x:X.pts S):e•x=X.mapPts e.toAlgHom x:=rfl
@[simp] lemma smul_extend (e:S ≃ₐ[R] S) (x:X.pts R):
  e•X.extend R S x=X.extend R S x:=
 X.mapPts_extend e.toAlgHom x
variable {X}
abbrev NatHom.onPts (u:X ⟶ Y) (S:Type) [CommRing S] [Algebra R S]:
  X.pts S →+ Y.pts S:=u.app (algebraMap R S)
lemma NatHom.onPts_mapPts (u:X ⟶ Y) (i:S →ₐ[R] T) (x:X.pts S):
  u.onPts T (X.mapPts i x)=Y.mapPts i (u.onPts S x):=
 u.naturality _ i.comp_algebraMap x
lemma NatHom.onPts_smul (u:X ⟶ Y) (e:S ≃ₐ[R] S) (x:X.pts S):
  u.onPts S (e•x)=e•(u.onPts S x):=
 u.onPts_mapPts e.toAlgHom x
end GS
namespace Sch
variable {X Y:Sch R}
abbrev isoPt (e:X ≅ Y) (f:R →+* S):X.pt f ≃ Y.pt f where
 toFun:=e.hom.app f
 invFun:=e.inv.app f
 left_inv x:=by rw [← comp_app,e.hom_inv_id,id_app]
 right_inv x:=by rw [← comp_app,e.inv_hom_id,id_app]
abbrev isoOfBijective (u:X ⟶ Y)
  (h : ∀ {S} [CommRing S] (f:R →+* S),Function.Bijective (u.app f)):X ≅ Y where
 hom:=u
 inv:=
  { app:=fun f => (Equiv.ofBijective _ (h f)).symm
    naturality:=by
     intro S T _ _ f g i hi x
     apply (h g).injective
     rw [u.naturality]
     simp only [Equiv.ofBijective_apply_symm_apply] }
 hom_inv_id:=by
  apply Sch.hom_ext; intro S _ f x
  exact (Equiv.ofBijective _ (h f)).symm_apply_apply _
 inv_hom_id:=by
  apply Sch.hom_ext; intro S _ f x
  exact (Equiv.ofBijective _ (h f)).apply_symm_apply _
end Sch
namespace GS
variable {X Y:GS R}
abbrev isoPt (e:X ≅ Y) (f:R →+* S):X.pt f ≃+ Y.pt f where
 toFun:=e.hom.app f
 invFun:=e.inv.app f
 map_add':=(e.hom.app f).map_add
 left_inv x:=by rw [← comp_app,e.hom_inv_id,id_app]
 right_inv x:=by rw [← comp_app,e.inv_hom_id,id_app]
abbrev isoOfBijective (u:X ⟶ Y)
  (h : ∀ {S} [CommRing S] (f:R →+* S),Function.Bijective (u.app f)):X ≅ Y where
 hom:=u
 inv:=
  { app:=fun f => (AddEquiv.ofBijective _ (h f)).symm.toAddMonoidHom
    naturality:=by
     intro S T _ _ f g i hi x
     apply (h g).injective
     rw [u.naturality]
     change (u.app g) ((AddEquiv.ofBijective _ (h g)).symm _) =
      Y.map i hi (u.app f ((AddEquiv.ofBijective _ (h f)).symm _))
     rw [show ∀ y,u.app g ((AddEquiv.ofBijective _ (h g)).symm y)=y from
      (AddEquiv.ofBijective _ (h g)).apply_symm_apply]
     exact congrArg (Y.map i hi) ((AddEquiv.ofBijective _ (h f)).apply_symm_apply _).symm }
 hom_inv_id:=by apply GS.hom_ext; intro S _ f x; exact (AddEquiv.ofBijective _ (h f)).symm_apply_apply _
 inv_hom_id:=by apply GS.hom_ext; intro S _ f x; exact (AddEquiv.ofBijective _ (h f)).apply_symm_apply _
abbrev forgetSpace (R:Type) [CommRing R]:GS R ⥤ Sch R where
 obj G:=G.space
 map u:=u.space
instance:(forgetSpace R).Faithful where
 map_injective h:=by
  apply GS.hom_ext; intro S _ f x
  exact (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) h)
abbrev evalHom (X Y:GS R) (f:R →+* S):(X ⟶ Y) →+ (X.pt f →+ Y.pt f) where
 toFun u:=u.app f
 map_zero':=rfl
 map_add' _ _:=rfl
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
lemma spMap_injective:Function.Injective (spMap (R:=R) (S:=S)):=by
 intro f g h
 exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
def spPreimage (u:Spec (.of S) ⟶ Spec (.of R)):R →+* S:=
 (Spec.preimage u).hom
@[simp] lemma spMap_spPreimage (u:Spec (.of S) ⟶ Spec (.of R)):
  spMap (spPreimage u)=u:=Spec.map_preimage _
@[simp] lemma spPreimage_spMap (f:R →+* S):
  spPreimage (spMap f)=f:=
 spMap_injective (spMap_spPreimage _)
def spOverEquiv (a:R →+* S) (f:R →+* T):
  {i:S →+* T // i.comp a=f} ≃ (spOver f ⟶ spOver a) where
 toFun i:=spOverMap i.val i.property
 invFun u:=⟨spPreimage u.left,by
  apply spMap_injective
  rw [spMap_comp,spMap_spPreimage]
  exact Over.w u⟩
 left_inv _:=Subtype.ext (spPreimage_spMap _)
 right_inv _:=by ext1; exact spMap_spPreimage _
def SchemeModel.affine
  {pt:{T:Type} → [CommRing T] → (R →+* T) → Type}
  {map:{T U:Type} → [CommRing T] → [CommRing U] → {f:R →+* T} → {g:R →+* U} →
   (j:T →+* U) → j.comp f=g → pt f → pt g}
  (a:R →+* S)
  (e : ∀ {T} [CommRing T] (f:R →+* T),pt f ≃ {i:S →+* T // i.comp a=f})
  (h : ∀ {T U} [CommRing T] [CommRing U] {f:R →+* T} {g:R →+* U}
   (j:T →+* U) (w:j.comp f=g) (x:pt f),
    (e g (map j w x)).val=j.comp (e f x).val):SchemeModel (@pt) (@map) where
 obj:=spOver a
 equiv f:=(e f).trans (spOverEquiv a f)
 naturality j w x:=by ext1; exact (congrArg spMap (h j w x)).trans (spMap_comp _ _)
namespace Sch
abbrev spec (a:R →+* S):Sch R where
 pt {T} _ f:={i:S →+* T // i.comp a=f}
 map j h x:=⟨j.comp x.val,ringHom_triangle x.property h⟩
 representable:=⟨.affine a (fun _ => .refl _) (fun _ _ _ => rfl)⟩
def specModel (a:R →+* S):(spec a).Model:=
 .affine a (fun _ => .refl _) (fun _ _ _ => rfl)
variable {a:R →+* S}
abbrev specId (a:R →+* S):(spec a).pt a:=
 ⟨RingHom.id _,rfl⟩
abbrev ofPt (X:Sch R) (x:X.pt a):spec a ⟶ X where
 app _ i:=X.map i.val i.property x
 naturality j h i:=(X.map_map _ i.property j h x).symm
@[simp] lemma ofPt_app (X:Sch R) (x:X.pt a) (f:R →+* T) (i:(spec a).pt f):
  (X.ofPt x).app f i=X.map i.val i.property x:=rfl
lemma ofPt_app_id (X:Sch R) (x:X.pt a):(X.ofPt x).app a (specId a)=x:=
 X.map_id _
lemma ofPt_specId {X:Sch R} (u:spec a ⟶ X):X.ofPt (u.app a (specId a))=u:=by
 apply Sch.hom_ext; intro T _ f i
 rw [ofPt_app, ← u.naturality]
 rfl
lemma ofPt_comp {X Y:Sch R} (u:X ⟶ Y) (x:X.pt a):
  X.ofPt x ≫ u=Y.ofPt (u.app a x):=by
 apply Sch.hom_ext; intro T _ f i
 exact u.naturality _ i.property x
def ofPtEquiv (X:Sch R) (a:R →+* S):X.pt a ≃ (spec a ⟶ X) where
 toFun:=X.ofPt
 invFun u:=u.app a (specId a)
 left_inv:=X.ofPt_app_id
 right_inv:=ofPt_specId
abbrev specMap {b:R →+* T} (i:S →+* T) (h:i.comp a=b):spec b ⟶ spec a:=
 (spec a).ofPt ⟨i,h⟩
lemma specMap_ofPt (X:Sch R) (x:X.pt a) {b:R →+* T}
  (i:S →+* T) (h:i.comp a=b):
  specMap i h ≫ X.ofPt x=X.ofPt (X.map i h x):=
 ofPt_comp (X.ofPt x) (show (spec a).pt b from ⟨i,h⟩)
end Sch
namespace GS
namespace Vector
open Polynomial
def ptEquiv (f:R →+* S):S ≃ {i:R[X] →+* S // i.comp C=f} where
 toFun x:=⟨eval₂RingHom f x,by ext; simp⟩
 invFun i:=i.val X
 left_inv _:=by simp
 right_inv i:=by
  refine Subtype.ext (Polynomial.ringHom_ext (fun a => ?_) (by simp))
  simpa using (DFunLike.congr_fun i.property.symm a)
def model (R:Type) [CommRing R]:
  SchemeModel (fun {S} _ (_:R →+* S) => S) (fun i _ x => i x):=
 .affine C ptEquiv (by
  intro S T _ _ f g i w x
  subst g
  apply Polynomial.ringHom_ext <;> simp [ptEquiv])
end Vector
abbrev Ga (R:Type) [CommRing R]:GS R where
 pt {S} _ _:=S
 group _:=inferInstance
 map i _:=i.toAddMonoidHom
 representable:=⟨Vector.model R⟩
namespace MultiplicativeGroup
open LaurentPolynomial
lemma ext_hom {i j:LaurentPolynomial R →+* S} (h:i.comp C=j.comp C)
  (e:i (LaurentPolynomial.T 1)=j (LaurentPolynomial.T 1)):i=j:=by
 apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X:Polynomial R))
 apply Polynomial.ringHom_ext
 · intro a
   simpa [algebraMap_eq_toLaurent] using DFunLike.congr_fun h a
 · simpa [algebraMap_eq_toLaurent] using e
def ptEquiv (f:R →+* S):
  Sˣ ≃ {i:LaurentPolynomial R →+* S // i.comp C=f} where
 toFun x:=⟨eval₂ f x,by ext; simp⟩
 invFun i:=((isUnit_T 1).map i.val).unit
 left_inv x:=Units.ext (by simp)
 right_inv i:=by
  apply Subtype.ext
  exact ext_hom (by rw [i.property]; ext; simp) (by simp)
def map (i:S →+* T):Additive Sˣ →+ Additive Tˣ:=
 MonoidHom.toAdditive (Units.map i.toMonoidHom)
def model (R:Type) [CommRing R]:
  SchemeModel (fun {S} _ (_:R →+* S) => Additive Sˣ) (fun i _ => map i):=
 .affine C (fun f => Additive.toMul.trans (ptEquiv f)) (by
  intro S T _ _ f g i w x
  subst g
  apply ext_hom
  · ext; simp [ptEquiv]
  · simp [ptEquiv]
    rfl)
end MultiplicativeGroup
abbrev Gm (R:Type) [CommRing R]:GS R where
 pt {S} _ _:=Additive Sˣ
 group _:=inferInstance
 map i _:=MultiplicativeGroup.map i
 representable:=⟨MultiplicativeGroup.model R⟩
def Gm.model (R:Type) [CommRing R]:(Gm R).Model:=MultiplicativeGroup.model R
def Ga.model (R:Type) [CommRing R]:(Ga R).Model:=Vector.model R
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace AffineDensity
variable {X Y:Scheme.{0}}
lemma ext {f g:X ⟶ Y}
  (h : ∀ {R:CommRingCat} (x:Spec R ⟶ X),x ≫ f=x ≫ g):f=g:=
 X.affineCover.hom_ext _ _ (fun i => h (X.affineCover.f i))
lemma exists_hom (q : ∀ {R:CommRingCat},(Spec R ⟶ X) → (Spec R ⟶ Y))
  (nat : ∀ {R S:CommRingCat} (u:Spec R ⟶ Spec S) (x:Spec S ⟶ X),
   u ≫ q x=q (u ≫ x)):
  ∃ f:X ⟶ Y, ∀ {R:CommRingCat} (x:Spec R ⟶ X),x ≫ f=q x:=by
 have overlap {R S:CommRingCat} (x:Spec R ⟶ X) (y:Spec S ⟶ X):
   pullback.fst x y ≫ q x=pullback.snd x y ≫ q y:=by
  apply ext
  intro _ z
  rw [← Category.assoc,nat, ← Category.assoc z,nat,
   Category.assoc,Category.assoc,pullback.condition]
 let 𝒰:=X.affineCover
 let f:=𝒰.glueMorphisms (fun i => q (𝒰.f i)) (fun i j => overlap _ _)
 refine ⟨f, ?_⟩
 intro R x
 apply Scheme.Cover.hom_ext (𝒰.pullback₁ x)
 intro i
 change pullback.fst x (𝒰.f i) ≫ x ≫ f=pullback.fst x (𝒰.f i) ≫ q x
 have glue:𝒰.f i ≫ f=q (𝒰.f i):=𝒰.ι_glueMorphisms _ _ _
 rw [← Category.assoc,pullback.condition,Category.assoc,glue]
 exact (overlap x (𝒰.f i)).symm
end AffineDensity
namespace Sch
section
abbrev fromOver (R:Type) [CommRing R]:Over (Spec (.of R)) ⥤ Sch R where
 obj:=ofOver
 map u:=
  { app:=fun _ x => x ≫ u
    naturality:=fun _ _ _ => Category.assoc _ _ _ }
 map_id _:=hom_ext (fun _ x => Category.comp_id x)
 map_comp u v:=hom_ext (fun _ x => (Category.assoc x u v).symm)
variable {X Y:Over (Spec (.of R))}
lemma test_ext {u v:X ⟶ Y}
  (h : ∀ {S} [CommRing S] (a:R →+* S) (x:spOver a ⟶ X),x ≫ u=x ≫ v):
  u=v:=by
 ext1
 apply AffineDensity.ext
 intro S x
 exact congrArg (·.left)
  (h (spPreimage (x ≫ X.hom)) (Over.homMk x (spMap_spPreimage _).symm))
instance:(fromOver R).Faithful where
 map_injective h:=test_ext (fun a x => (congrArg (fun φ:Sch.NatHom _ _ => φ.app a x) h))
private lemma has_mark {S:CommRingCat} (x:Spec S ⟶ X.left):
  ∃ (a:R →+* S) (t:spOver a ⟶ X),t.left=x:=
 ⟨spPreimage (x ≫ X.hom),Over.homMk x (spMap_spPreimage _).symm,rfl⟩
private lemma full_aux (u:ofOver X ⟶ ofOver Y)
  (q : ∀ {S:CommRingCat},(Spec S ⟶ X.left) → (Spec S ⟶ Y.left))
  (val : ∀ {S} [CommRing S] (a:R →+* S) (x:spOver a ⟶ X),q x.left=(u.app a x).left):
  ∃ w,(fromOver R).map w=u:=by
  have nat {S T:CommRingCat} (v:Spec S ⟶ Spec T) (x:Spec T ⟶ X.left):
    v ≫ q x=q (v ≫ x):=by
   obtain ⟨i,rfl⟩ : ∃ i,spMap i=v:=⟨_,spMap_spPreimage v⟩
   obtain ⟨a,t,rfl⟩:=has_mark x
   let b:=i.comp a
   change spMap i ≫ q t.left=q (spOverMap (g:=b) i rfl ≫ t).left
   rw [val,val]
   exact congrArg (·.left) (u.naturality (g:=b) i rfl t).symm
  obtain ⟨w,hw⟩:=AffineDensity.exists_hom q nat
  have over:w ≫ Y.hom=X.hom:=by
   apply AffineDensity.ext
   intro S x
   rw [← Category.assoc,hw]
   obtain ⟨a,t,rfl⟩:=has_mark x
   rw [val,Over.w,Over.w]
  refine ⟨Over.homMk w over,hom_ext (fun a x => ?_)⟩
  change x ≫ Over.homMk w over=_
  ext1
  exact (hw x.left).trans (val a x)
instance:(fromOver R).Full where
 map_surjective {X Y} u:=by
  change ofOver X ⟶ ofOver Y at u
  have point {S:CommRingCat} (x:Spec S ⟶ X.left):
    ∃ y:Spec S ⟶ Y.left, ∀ (a:R →+* S) (t:spOver a ⟶ X),t.left=x →
     y=(u.app a t).left:=by
   obtain ⟨b,z,rfl⟩:=has_mark x
   refine ⟨(u.app b z).left, ?_⟩
   intro a t h
   have:a=b:=spMap_injective ((Over.w t).symm.trans
    ((congrArg (· ≫ X.hom) h).trans (Over.w z)))
   subst b
   have:t=z:=by ext1; exact h
   rw [this]
  exact full_aux u (fun x => (point x).choose) (fun a x => (point x.left).choose_spec a x rfl)
end
variable {X Y Z:Sch R}
def modelIso (m:X.Model):X ≅ (fromOver R).obj m.obj:=
 isoOfBijective
  { app:=fun f => m.equiv f
    naturality:=fun _ _ _ => m.naturality _ _ _ }
  (fun f => (m.equiv f).bijective)
def modelHom (m:X.Model) (n:Y.Model) (u:X ⟶ Y):m.obj ⟶ n.obj:=
 (fromOver R).preimage ((modelIso m).inv ≫ u ≫ (modelIso n).hom)
lemma modelHom_app (m:X.Model) (n:Y.Model) (u:X ⟶ Y)
  (f:R →+* S) (x:X.pt f):
  m.equiv f x ≫ modelHom m n u=n.equiv f (u.app f x):=by
 have h:(modelIso m).hom ≫ (fromOver R).map (modelHom m n u) =
   u ≫ (modelIso n).hom:=by erw [modelHom,(fromOver R).map_preimage,Iso.hom_inv_id_assoc]
 exact (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) h)
lemma modelHom_ext (m:X.Model) {W:Over (Spec (.of R))} {u v:m.obj ⟶ W}
  (h : ∀ {S} [CommRing S] (f:R →+* S) (x:X.pt f),
   m.equiv f x ≫ u=m.equiv f x ≫ v):u=v:=
 test_ext (fun f t => by obtain ⟨x,rfl⟩:=(m.equiv f).surjective t; exact h f x)
@[simp] lemma modelHom_id (m:X.Model):modelHom m m (𝟙 X)=𝟙 _:=by
 apply modelHom_ext m
 simp [modelHom_app]
lemma modelHom_comp (m:X.Model) (n:Y.Model) (p:Z.Model)
  (u:X ⟶ Y) (v:Y ⟶ Z):
  modelHom m p (u ≫ v)=modelHom m n u ≫ modelHom n p v:=by
 apply modelHom_ext m
 intros
 rw [modelHom_app,comp_app, ← Category.assoc,modelHom_app,modelHom_app]
def modelMapIso (m:X.Model) (n:Y.Model) (e:X ≅ Y):m.obj ≅ n.obj where
 hom:=modelHom m n e.hom
 inv:=modelHom n m e.inv
 hom_inv_id:=by rw [← modelHom_comp]; simp
 inv_hom_id:=by rw [← modelHom_comp]; simp
def compareModel (m n:X.Model):m.obj ≅ n.obj:=
 modelMapIso m n (.refl X)
def NatHom.scheme (u:X ⟶ Y):X.scheme ⟶ Y.scheme:=
 modelHom X.model Y.model u
@[simp] lemma scheme_id (X:Sch R):(𝟙 X:X ⟶ X).scheme=𝟙 _:=modelHom_id _
@[simp] lemma scheme_comp (u:X ⟶ Y) (v:Y ⟶ Z):
  (u ≫ v).scheme=u.scheme ≫ v.scheme:=modelHom_comp _ _ _ _ _
lemma scheme_app (u:X ⟶ Y) (f:R →+* S) (x:X.pt f):
  X.model.equiv f x ≫ u.scheme=Y.model.equiv f (u.app f x):=
 modelHom_app _ _ _ _ _
abbrev toOver (R:Type) [CommRing R]:Sch R ⥤ Over (Spec (.of R)) where
 obj X:=X.scheme
 map u:=u.scheme
 map_id:=scheme_id
 map_comp:=scheme_comp
instance:(fromOver R).IsEquivalence where
 essSurj:=⟨fun X => ⟨X.scheme,⟨(modelIso X.model).symm⟩⟩⟩
def unitIso (R:Type) [CommRing R]:𝟭 (Sch R) ≅ toOver R ⋙ fromOver R:=
 NatIso.ofComponents (fun X => modelIso X.model)
  (fun u => hom_ext (fun f x => (scheme_app u f x).symm))
instance:(toOver R).IsEquivalence:=by
 have:=Functor.isEquivalence_of_iso (unitIso R)
 exact Functor.isEquivalence_of_comp_right _ (fromOver R)
instance:Small.{0} (X ⟶ Y):=small_of_injective (toOver R).map_injective
end Sch
namespace GS
variable {G H D:GS R}
abbrev NatHom.scheme (u:G ⟶ H):G.scheme ⟶ H.scheme:=u.space.scheme
@[simp] lemma scheme_id (G:GS R):(𝟙 G:G ⟶ G).scheme=𝟙 _:=Sch.scheme_id _
@[simp] lemma scheme_comp (u:G ⟶ H) (v:H ⟶ D):
  (u ≫ v).scheme=u.scheme ≫ v.scheme:=Sch.scheme_comp u.space v.space
instance:Small.{0} (G ⟶ H):=small_of_injective (forgetSpace R).map_injective
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
variable (G:GS R)
class LocallyFiniteType:Prop where
 exists_model : ∃ m:G.Model,LocallyOfFiniteType m.obj.hom
instance [h:G.LocallyFiniteType] (a:R →+* S):(G.bc a).LocallyFiniteType where
 exists_model:=by
  obtain ⟨m,h₁⟩:=h.exists_model
  refine ⟨m.bc a, ?_⟩
  change LocallyOfFiniteType (pullback.snd m.obj.hom (spMap a))
  infer_instance
class FiniteType:Prop where
 exists_model : ∃ m:G.Model,LocallyOfFiniteType m.obj.hom∧QuasiCompact m.obj.hom
instance [h:G.FiniteType] (a:R →+* S):(G.bc a).FiniteType where
 exists_model:=by
  obtain ⟨m,h₁,h₂⟩:=h.exists_model
  refine ⟨m.bc a, ?_⟩
  change LocallyOfFiniteType (pullback.snd m.obj.hom (spMap a)) ∧
   QuasiCompact (pullback.snd m.obj.hom (spMap a))
  exact ⟨by infer_instance,by infer_instance⟩
class IsSmooth:Prop where
 exists_model : ∃ m:G.Model,Smooth m.obj.hom
instance [h:G.IsSmooth] (a:R →+* S):(G.bc a).IsSmooth where
 exists_model:=by
  obtain ⟨m,h₁⟩:=h.exists_model
  refine ⟨m.bc a, ?_⟩
  change Smooth (pullback.snd m.obj.hom (spMap a))
  infer_instance
class GeomConnected:Prop where
 exists_model : ∃ m:G.Model,GeometricallyConnected m.obj.hom
instance [h:G.GeomConnected] (a:R →+* S):(G.bc a).GeomConnected where
 exists_model:=by
  obtain ⟨m,h₁⟩:=h.exists_model
  refine ⟨m.bc a, ?_⟩
  change GeometricallyConnected (pullback.snd m.obj.hom (spMap a))
  infer_instance
class Separated:Prop where
 exists_model : ∃ m:G.Model,IsSeparated m.obj.hom
instance [h:G.Separated] (a:R →+* S):(G.bc a).Separated where
 exists_model:=by
  obtain ⟨m,h₁⟩:=h.exists_model
  refine ⟨m.bc a, ?_⟩
  change IsSeparated (pullback.snd m.obj.hom (spMap a))
  infer_instance
instance (priority:=low) [h:G.FiniteType]:G.LocallyFiniteType where
 exists_model:=by obtain ⟨m,h₁,_⟩:=h.exists_model; exact ⟨m,h₁⟩
instance (priority:=low) [h:G.IsSmooth]:G.LocallyFiniteType where
 exists_model:=by obtain ⟨m,h₁⟩:=h.exists_model; exact ⟨m,inferInstance⟩
lemma geomConn_of_geomInt {X Y:Scheme.{0}} (f:X ⟶ Y)
  [GeometricallyIntegral f]:GeometricallyConnected f:=by
 constructor
 intro K _ i Z g h hpb
 have:=GeometricallyIntegral.geometrically_isIntegral (f:=f) _ _ _ hpb
 infer_instance
variable {K:Type} [Field K] (A:GS K) [hA:A.IsAV]
instance (priority:=low):A.FiniteType where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=hA.exists_model
  exact ⟨m,inferInstance,inferInstance⟩
instance (priority:=low):A.IsSmooth where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=hA.exists_model
  exact ⟨m,inferInstance⟩
instance (priority:=low):A.GeomConnected where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=hA.exists_model
  exact ⟨m,geomConn_of_geomInt _⟩
instance (priority:=low):A.Separated where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=hA.exists_model
  exact ⟨m,inferInstance⟩
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
namespace GS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T] (G:GS R)
def translate (y:G.pts R):G.space ⟶ G.space where
 app f:=fun (x:G.pt f) => x+G.map f (g:=f) rfl y
 naturality:=by
  intro S T _ _ f g i h x
  change G.pt f at x
  subst g
  change G.map i (g:=i.comp f) rfl (x:G.pt f)+_=G.map i rfl _
  rw [map_add,map_map]
lemma translate_app (y:G.pts R) (f:R →+* S) (x:G.pt f):
  (G.translate y).app f x=x+G.map f (g:=f) rfl y:=rfl
@[simp] lemma translate_zero:G.translate 0=𝟙 _:=by
 apply Sch.hom_ext; intro S _ f x
 rw [translate_app,Sch.id_app,map_zero,add_zero]
lemma translate_add (y z:G.pts R):G.translate (y+z)=G.translate y ≫ G.translate z:=by
 apply Sch.hom_ext; intro S _ f x
 rw [translate_app,Sch.comp_app,translate_app,translate_app,map_add,add_assoc]
def translateIso (y:G.pts R):G.space ≅ G.space:=
 ⟨G.translate y,G.translate (-y),by simp [← translate_add],by simp [← translate_add]⟩
instance (y:G.pts R):IsIso (G.translate y):=(G.translateIso y).isIso_hom
lemma translate_comp {H:GS R} (u:G ⟶ H) (y:G.pts R):
  G.translate y ≫ u.space=u.space ≫ H.translate (u.onPts R y):=by
 apply Sch.hom_ext; intro S _ f x
 change G.pt f at x
 change u.app f (x+_)=u.app f x+_
 rw [map_add,u.naturality]
end GS
end CurveBSD.BSD.Common
end
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common.GS
noncomputable instance (priority:=1100) intEndAlgebra {R:Type} [CommRing R] (G:GS R):
  Algebra ℤ (End G):=Ring.toIntAlgebra _
end BSD.Common.GS
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Sch
variable {X Y:Sch R}
lemma compareModel_app (m n:X.Model) (f:R →+* S) (x:X.pt f):
  m.equiv f x ≫ (compareModel m n).hom=n.equiv f x:=
 modelHom_app _ _ (𝟙 X) _ _
lemma compareModel_naturality (m m':X.Model) (n n':Y.Model) (u:X ⟶ Y):
  (compareModel m m').hom ≫ modelHom m' n' u =
   modelHom m n u ≫ (compareModel n n').hom:=by
 change modelHom m m' (𝟙 _) ≫ _=_ ≫ modelHom n n' (𝟙 _)
 rw [← modelHom_comp, ← modelHom_comp,Category.id_comp,Category.comp_id]
lemma prop_model_iff (P:MorphismProperty Scheme.{0}) [P.RespectsIso]
  (m n:X.Model):P m.obj.hom ↔ P n.obj.hom:=by
 rw [← Over.w (compareModel m n).hom,P.cancel_left_of_respectsIso]
lemma prop_modelHom_iff (P:MorphismProperty Scheme.{0}) [P.RespectsIso]
  (m:X.Model) (n:Y.Model) (u:X ⟶ Y):
  P (modelHom m n u).left ↔ P u.scheme.left:=by
 rw [← P.cancel_right_of_respectsIso _ (compareModel n Y.model).hom.left,
  ← Over.comp_left, ← compareModel_naturality m X.model,Over.comp_left,
  P.cancel_left_of_respectsIso]
 rfl
lemma test_ext_left {Y:Scheme.{0}} {u v:X.scheme.left ⟶ Y}
  (h : ∀ {S} [CommRing S] (a:R →+* S) (x:X.pt a),
   (X.model.equiv a x).left ≫ u=(X.model.equiv a x).left ≫ v):u=v:=by
 apply AffineDensity.ext
 intro S x
 let a:=spPreimage (x ≫ X.scheme.hom)
 let y:spOver a ⟶ X.scheme:=Over.homMk x (spMap_spPreimage _).symm
 change y.left ≫ _=y.left ≫ _
 obtain ⟨z,hz⟩:=(X.model.equiv a).surjective y
 rw [← hz]
 exact h _ _
def bcIso (X:Sch R) (a:R →+* S):
  (X.bc a).scheme ≅ (Over.pullback (spMap a)).obj X.scheme:=
 compareModel (X.bc a).model (X.model.bc a)
def bcProj (X:Sch R) (a:R →+* S):(X.bc a).scheme.left ⟶ X.scheme.left:=
 (X.bcIso a).hom.left ≫ pullback.fst _ _
lemma isPullback_bc (X:Sch R) (a:R →+* S):
  IsPullback (X.bcProj a) (X.bc a).scheme.hom X.scheme.hom (spMap a):=by
 change IsPullback (_ ≫ _) _ _ _
 have w:(X.bcIso a).hom.left ≫ pullback.snd _ _=(X.bc a).scheme.hom:=
  Over.w (X.bcIso a).hom
 refine .of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso (X.bcIso a)) rfl w
 rw [Category.assoc,pullback.condition, ← Category.assoc,w]
lemma bcProj_app (X:Sch R) (a:R →+* S) (f:S →+* T) (x:(X.bc a).pt f):
  ((X.bc a).model.equiv f x).left ≫ X.bcProj a=(X.model.equiv (f.comp a) x).left:=by
 have e:(X.bc a).model.equiv f x ≫ (X.bcIso a).hom=(X.model.bc a).equiv f x:=
  compareModel_app (X.bc a).model (X.model.bc a) f x
 rw [bcProj, ← Category.assoc, ← Over.comp_left,e]
 exact pullback.lift_fst _ _ _
lemma bcProj_naturality (u:X ⟶ Y) (a:R →+* S):
  (u.bc a).scheme.left ≫ Y.bcProj a=X.bcProj a ≫ u.scheme.left:=by
 apply test_ext_left
 intro T _ f x
 rw [← Category.assoc, ← Over.comp_left,scheme_app,bcProj_app,
  ← Category.assoc,bcProj_app]
 exact congrArg (·.left) (scheme_app u (f.comp a) x).symm
lemma isPullback_bcProj (u:X ⟶ Y) (a:R →+* S):
  IsPullback (u.bc a).scheme.left (X.bcProj a) (Y.bcProj a) u.scheme.left:=by
 apply IsPullback.of_right _ (bcProj_naturality u a) (Y.isPullback_bc a).flip
 rw [Over.w,Over.w]
 exact (X.isPullback_bc a).flip
lemma prop_bc (P:MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
  (u:X ⟶ Y) (h:P u.scheme.left) (a:R →+* S):P (u.bc a).scheme.left:=
 MorphismProperty.of_isPullback (isPullback_bcProj u a).flip h
end Sch
namespace GS
lemma prop_bc (P:MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
  {G H:GS R} (u:G ⟶ H) (h:P u.scheme.left) (a:R →+* S):
  P (u.bc a).scheme.left:=Sch.prop_bc P u.space h a
variable {K:Type} [Field K]
local instance:MorphismProperty.RespectsIso (@LocallyOfFiniteType:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@QuasiCompact:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@Smooth:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@GeometricallyConnected:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@IsProper:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@GeometricallyIntegral:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
lemma LocallyFiniteType.onModel (G:GS R) [h:G.LocallyFiniteType] (m:G.Model):
  LocallyOfFiniteType m.obj.hom:=by
 obtain ⟨n,hn⟩:=h.exists_model
 rw [Sch.prop_model_iff (@LocallyOfFiniteType) m n]
 exact hn
instance (priority:=low) (G:GS R) [G.LocallyFiniteType]:LocallyOfFiniteType G.scheme.hom:=
 (LocallyFiniteType.onModel G G.model)
lemma FiniteType.onModel (G:GS R) [h:G.FiniteType] (m:G.Model):
  LocallyOfFiniteType m.obj.hom∧QuasiCompact m.obj.hom:=by
 obtain ⟨n,hn⟩:=h.exists_model
 rw [Sch.prop_model_iff (@LocallyOfFiniteType) m n,
  Sch.prop_model_iff (@QuasiCompact) m n]
 exact hn
instance (priority:=low) (G:GS R) [G.FiniteType]:QuasiCompact G.scheme.hom:=
 (FiniteType.onModel G G.model).2
lemma IsSmooth.onModel (G:GS R) [h:G.IsSmooth] (m:G.Model):
  Smooth m.obj.hom:=by
 obtain ⟨n,hn⟩:=h.exists_model
 rw [Sch.prop_model_iff (@Smooth) m n]
 exact hn
instance (priority:=low) (G:GS R) [G.IsSmooth]:Smooth G.scheme.hom:=
 (IsSmooth.onModel G G.model)
lemma GeomConnected.onModel (G:GS R) [h:G.GeomConnected] (m:G.Model):
  GeometricallyConnected m.obj.hom:=by
 obtain ⟨n,hn⟩:=h.exists_model
 rw [Sch.prop_model_iff (@GeometricallyConnected) m n]
 exact hn
instance (priority:=low) (G:GS R) [G.GeomConnected]:GeometricallyConnected G.scheme.hom:=
 (GeomConnected.onModel G G.model)
lemma Separated.onModel (G:GS R) [h:G.Separated] (m:G.Model):
  IsSeparated m.obj.hom:=by
 obtain ⟨n,hn⟩:=h.exists_model
 rw [Sch.prop_model_iff (@IsSeparated) m n]
 exact hn
instance (priority:=low) (G:GS R) [G.Separated]:IsSeparated G.scheme.hom:=
 (Separated.onModel G G.model)
lemma IsAV.onModel (G:GS K) [h:G.IsAV] (m:G.Model):
  Smooth m.obj.hom∧IsProper m.obj.hom∧GeometricallyIntegral m.obj.hom:=by
 obtain ⟨n,hn⟩:=h.exists_model
 rw [Sch.prop_model_iff (@Smooth) m n,
  Sch.prop_model_iff (@IsProper) m n,
  Sch.prop_model_iff (@GeometricallyIntegral) m n]
 exact hn
instance (priority:=low) (G:GS K) [G.IsAV]:IsProper G.scheme.hom:=
 (IsAV.onModel G G.model).2.1
instance (priority:=low) (G:GS K) [G.IsAV]:GeometricallyIntegral G.scheme.hom:=
 (IsAV.onModel G G.model).2.2
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {ι κ:Type} [Finite ι] [Finite κ]
variable {K:Type} [Field K]
namespace Sch
def trivialModel (R:Type) [CommRing R]:
  SchemeModel (R:=R) (fun _ => PUnit) (fun _ _ => id) where
 obj:=Over.mk (𝟙 _)
 equiv _:=
  { toFun:=fun _ => Over.mkIdTerminal.from _
    invFun:=fun _ => .unit
    left_inv:=fun _ => rfl
    right_inv:=fun _ => Over.mkIdTerminal.hom_ext _ _ }
 naturality _ _ _:=Over.mkIdTerminal.hom_ext _ _
abbrev trivial (R:Type) [CommRing R]:Sch R where
 pt _:=PUnit
 map _ _:=id
 representable:=⟨trivialModel R⟩
variable {X Y:Sch R}
open MonoidalCategory CartesianMonoidalCategory in
def prodModel (m:X.Model) (n:Y.Model):
  SchemeModel (fun f => X.pt f×Y.pt f) (fun i h => Prod.map (X.map i h) (Y.map i h)) where
 obj:=m.obj ⊗ n.obj
 equiv f:=((m.equiv f).prodCongr (n.equiv f)).trans liftEquiv
 naturality i h x:=by
  simp [m.naturality,n.naturality]
abbrev prod (X Y:Sch R):Sch R where
 pt f:=X.pt f×Y.pt f
 map i h:=Prod.map (X.map i h) (Y.map i h)
 representable:=⟨prodModel X.model Y.model⟩
def piModel {Z:ι → Sch R} (m : ∀ i,(Z i).Model):
  SchemeModel (fun f => ∀ i,(Z i).pt f)
   (fun j h x i => (Z i).map j h (x i)) where
 obj := ∏ᶜ fun i => (m i).obj
 equiv f:=
  { toFun:=fun x => Pi.lift (fun i => (m i).equiv f (x i))
    invFun:=fun u i => ((m i).equiv f).symm (u ≫ Pi.π _ i)
    left_inv:=fun x => by funext i; simp
    right_inv:=fun u => by ext1; simp }
 naturality j h x:=by ext1; simp [SchemeModel.naturality]
abbrev pi (X:ι → Sch R):Sch R where
 pt f := ∀ i,(X i).pt f
 map j h x i:=(X i).map j h (x i)
 representable:=⟨piModel (fun i => (X i).model)⟩
abbrev prodFst (X Y:Sch R):X.prod Y ⟶ X where
 app _:=Prod.fst
 naturality _ _ _:=rfl
abbrev prodSnd (X Y:Sch R):X.prod Y ⟶ Y where
 app _:=Prod.snd
 naturality _ _ _:=rfl
abbrev prodLift {Z:Sch R} (u:Z ⟶ X) (v:Z ⟶ Y):Z ⟶ X.prod Y where
 app f x:=(u.app f x,v.app f x)
 naturality j h x:=Prod.ext (u.naturality j h x) (v.naturality j h x)
abbrev piπ (X:ι → Sch R) (i:ι):pi X ⟶ X i where
 app _ x:=x i
 naturality _ _ _:=rfl
abbrev piLift {Z:ι → Sch R} (u : ∀ i,X ⟶ Z i):X ⟶ pi Z where
 app f x i:=(u i).app f x
 naturality j h x:=funext (fun i => (u i).naturality j h x)
def modelOfIso (e:X ≅ Y) (m:Y.Model):X.Model where
 obj:=m.obj
 equiv f:=(isoPt e f).trans (m.equiv f)
 naturality j h x:=by
  change m.equiv _ (e.hom.app _ _)=_
  rw [e.hom.naturality,m.naturality]
  rfl
end Sch
namespace GS
abbrev trivial (R:Type) [CommRing R]:GS R where
 pt _:=PUnit
 group _:=inferInstance
 map _ _ := .id _
 representable:=(Sch.trivial R).representable
abbrev prod (G H:GS R):GS R where
 pt f:=G.pt f×H.pt f
 group _:=inferInstance
 map j h:=(G.map j h).prodMap (H.map j h)
 representable:=(G.space.prod H.space).representable
abbrev pi (G:ι → GS R):GS R where
 pt f := ∀ i,(G i).pt f
 group _:=inferInstance
 map j h:=AddMonoidHom.pi (fun i => ((G i).map j h).comp (Pi.evalAddMonoidHom _ i))
 representable:=(Sch.pi (fun i => (G i).space)).representable
variable {G H D:GS R}
abbrev prodFst (G H:GS R):G.prod H ⟶ G where
 app _ := .fst _ _
 naturality _ _ _:=rfl
abbrev prodSnd (G H:GS R):G.prod H ⟶ H where
 app _ := .snd _ _
 naturality _ _ _:=rfl
abbrev prodLift (u:D ⟶ G) (v:D ⟶ H):D ⟶ G.prod H where
 app f:=(u.app f).prod (v.app f)
 naturality j h x:=Prod.ext (u.naturality j h x) (v.naturality j h x)
abbrev piπ (G:ι → GS R) (i:ι):pi G ⟶ G i where
 app _:=Pi.evalAddMonoidHom _ i
 naturality _ _ _:=rfl
abbrev piLift {J:ι → GS R} (u : ∀ i,G ⟶ J i):G ⟶ pi J where
 app f:=AddMonoidHom.pi (fun i => (u i).app f)
 naturality j h x:=funext (fun i => (u i).naturality j h x)
def modelOfIso (e:G ≅ H) (m:H.Model):G.Model:=
 Sch.modelOfIso ((forgetSpace R).mapIso e) m
def piEmpty [IsEmpty ι] (J:ι → GS R):pi J ≅ trivial R:=
 isoOfBijective 0 (fun f => by
  change Function.Bijective (fun (_ : ∀ i,(J i).pt f) => PUnit.unit)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,rfl⟩⟩)
abbrev piReindex (J:κ → GS R) (e:ι ≃ κ):pi J ≅ pi (fun i => J (e i)):=
 isoOfBijective (piLift fun i => piπ J (e i))
  (fun f => (Equiv.piCongrLeft (fun i => (J i).pt f) e).symm.bijective)
abbrev piOption (J:Option ι → GS R):
  pi J ≅ (J none).prod (pi (fun i => J (some i))):=
 isoOfBijective (prodLift (piπ J none) (piLift fun i => piπ J (some i)))
  (fun f => (Equiv.piOptionEquivProd (β:=fun i => (J i).pt f)).bijective)
lemma pi_property (P:GS R → Prop)
  (iso : ∀ {G H} (_:G ≅ H),P H → P G)
  (unit:P (trivial R))
  (mul : ∀ {G H},P G → P H → P (prod G H)):
  ∀ (J:ι → GS R),(∀ i,P (J i)) → P (pi J):=by
 let Q (ι:Type) := ∀ [Finite ι] (J:ι → GS R),(∀ i,P (J i)) → P (pi J)
 apply Finite.induction_empty_option (P:=Q) _ _ _ ι
 · intro α β e ih _ J h
   have:=Finite.of_equiv _ e.symm
   exact iso (piReindex J e) (ih _ (fun i => h _))
 · intro _ J _; exact iso (piEmpty J) unit
 · intro α _ ih _ J h
   exact iso (piOption J) (mul (h _) (ih _ (fun i => h _)))
lemma IsAV.of_iso {G H:GS K} (e:G ≅ H) [h:H.IsAV]:G.IsAV:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact ⟨modelOfIso e m,hm⟩
lemma geomInt_iso {X Y:Scheme.{0}} (f:X ⟶ Y) [IsIso f]:
  GeometricallyIntegral f:=by
 constructor
 intro K _ a Z p q h
 have:=h.isIso_snd_of_isIso
 exact AlgebraicGeometry.IsIntegral.of_isIso (inv q)
instance:(trivial K).IsAV where
 exists_model:=by
  refine ⟨Sch.trivialModel K, ?_⟩
  exact ⟨inferInstanceAs (Smooth (𝟙 (Spec (.of K)))),
   inferInstanceAs (IsProper (𝟙 (Spec (.of K)))),geomInt_iso (𝟙 _)⟩
lemma geomInt_comp {X Y Z:Scheme.{0}} (f:X ⟶ Y) (g:Y ⟶ Z)
  [Smooth f] [LocallyOfFiniteType g] [GeometricallyIntegral f] [GeometricallyIntegral g]:
  GeometricallyIntegral (f ≫ g):=by
 constructor
 intro K _ a W p q h
 let k:=pullback.lift (p ≫ f) q ((Category.assoc _ _ _).trans h.w)
 have s:IsPullback p k f (pullback.fst g a):=by
  apply IsPullback.of_bot _ _ (.of_hasPullback g a)
  · unfold k; rw [pullback.lift_snd]; exact h
  · exact (pullback.lift_fst _ _ _).symm
 have:GeometricallyIntegral k:=MorphismProperty.of_isPullback s inferInstance
 have:Smooth k:=MorphismProperty.of_isPullback s inferInstance
 have:AlgebraicGeometry.IsIntegral (pullback g a):=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback g a)
 have:IsLocallyNoetherian (pullback g a):=
  LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g a)
 exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian k
instance (G H:GS K) [hG:G.IsAV] [hH:H.IsAV]:(prod G H).IsAV where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=hG.exists_model
  obtain ⟨n,h₄,h₅,h₆⟩:=hH.exists_model
  refine ⟨Sch.prodModel m n, ?_⟩
  change Smooth (pullback.fst m.obj.hom n.obj.hom ≫ m.obj.hom) ∧
   IsProper (pullback.fst m.obj.hom n.obj.hom ≫ m.obj.hom) ∧
   GeometricallyIntegral (pullback.fst m.obj.hom n.obj.hom ≫ m.obj.hom)
  exact ⟨inferInstance,inferInstance,geomInt_comp _ _⟩
instance (G:ι → GS K) [h : ∀ i,(G i).IsAV]:(pi G).IsAV:=
 pi_property IsAV (fun e _ => IsAV.of_iso e) inferInstance
  (fun _ _ => by infer_instance) G h
abbrev prodMap {G' H':GS R} (u:G ⟶ G') (v:H ⟶ H'):prod G H ⟶ prod G' H':=
 prodLift (prodFst _ _ ≫ u) (prodSnd _ _ ≫ v)
abbrev prodInl (G H:GS R):G ⟶ prod G H:=prodLift (𝟙 G) 0
abbrev prodInr (G H:GS R):H ⟶ prod G H:=prodLift 0 (𝟙 H)
variable {J J':ι → GS R}
abbrev piMap (u : ∀ i,J i ⟶ J' i):pi J ⟶ pi J':=
 piLift (fun i => piπ J i ≫ u i)
def piι (J:ι → GS R) (i:ι):J i ⟶ pi J:=by
 classical
 exact piLift (fun j => if h:i=j then eqToHom (congrArg J h) else 0)
@[simp] lemma prodLift_fst (u:D ⟶ G) (v:D ⟶ H):
  prodLift u v ≫ prodFst G H=u:=rfl
@[simp] lemma prodLift_snd (u:D ⟶ G) (v:D ⟶ H):
  prodLift u v ≫ prodSnd G H=v:=rfl
@[simp] lemma piLift_π (u : ∀ i,G ⟶ J i) (i:ι):
  piLift u ≫ piπ J i=u i:=rfl
@[simp] lemma piι_π_same (J:ι → GS R) (i:ι):
  piι J i ≫ piπ J i=𝟙 _:=by simp [piι]
@[simp] lemma piι_π_ne (J:ι → GS R) {i j:ι} (h:i≠j):
  piι J i ≫ piπ J j=0:=by simp [piι,h]
lemma pi_ext {u v:G ⟶ pi J} (h : ∀ i,u ≫ piπ J i=v ≫ piπ J i):u=v:=by
 apply GS.hom_ext; intro S _ f x; funext i
 exact (congrArg (fun φ:GS.NatHom _ _ => φ.app f x) (h i))
lemma pi_total {ι:Type} [Fintype ι] (J:ι → GS R):
  ∑ i,(piπ J i ≫ piι J i)=𝟙 _:=by
 apply pi_ext
 intro i
 rw [Preadditive.sum_comp,Finset.sum_eq_single i]
 · simp
 · intro j _ h; simp [h]
 · simp
@[simp] lemma piπ_app (J:ι → GS R) (i:ι) (f:R →+* S) (x:(pi J).pt f):
  (piπ J i).app f x=x i:=rfl
@[simp] lemma piLift_app (u : ∀ i,G ⟶ J i) (f:R →+* S) (x:G.pt f) (i:ι):
  (piLift u).app f x i=(u i).app f x:=rfl
end GS
namespace AV
abbrev trivial (K:Type) [Field K]:AV K where
 toGS:=GS.trivial K
 isAV:=inferInstance
abbrev prod (A B:AV K):AV K where
 toGS:=A.toGS.prod B
 isAV:=inferInstance
abbrev pi (A:ι → AV K):AV K where
 toGS:=GS.pi (fun i => (A i).toGS)
 isAV:=inferInstance
end AV
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Sch
variable {X Y:Sch R} {f:R →+* S} {g:R →+* T}
def probe (X:Sch R) (x:X.pt f):Spec (.of S) ⟶ X.scheme.left:=
 (X.model.equiv f x).left
lemma probe_injective (X:Sch R):
  Function.Injective (X.probe (f:=f)):=by
 intro _ _ h
 exact (X.model.equiv f).injective (by ext1; exact h)
lemma probe_over (x:X.pt f):X.probe x ≫ X.scheme.hom=spMap f:=
 Over.w (X.model.equiv f x)
lemma exists_probe_of_over (p:Spec (.of S) ⟶ X.scheme.left)
  (h:p ≫ X.scheme.hom=spMap f) : ∃ x:X.pt f,X.probe x=p:=by
 obtain ⟨x,hx⟩:=(X.model.equiv f).surjective (Over.homMk p h)
 exact ⟨x,congrArg (·.left) hx⟩
lemma exists_probe (p:Spec (.of S) ⟶ X.scheme.left):
  ∃ (f:R →+* S) (x:X.pt f),X.probe x=p:=
 ⟨_,exists_probe_of_over p (spMap_spPreimage _).symm⟩
lemma probe_map (i:S →+* T) (h:i.comp f=g) (x:X.pt f):
  X.probe (X.map i h x)=spMap i ≫ X.probe x:=
 congrArg (·.left) (X.model.naturality i h x)
lemma probe_app (u:X ⟶ Y) (x:X.pt f):
  Y.probe (u.app f x)=X.probe x ≫ u.scheme.left:=
 congrArg (·.left) (scheme_app u f x).symm
lemma probe_bc (a:R →+* S) (b:S →+* T) (x:(X.bc a).pt b):
  (X.bc a).probe x ≫ X.bcProj a=X.probe (f:=b.comp a) x:=
 bcProj_app _ _ _ _
lemma specModel_id (f:R →+* S):
  (specModel f).equiv f (specId f)=(𝟙 (spOver f)):=by
 ext1
 exact spMap_id
instance probe_specId_isIso:IsIso ((spec f).probe (specId f)):=by
 have e:=compareModel_app (X:=spec f) (specModel f) (spec f).model f (specId f)
 erw [specModel_id,Category.id_comp] at e
 rw [probe, ← e]
 exact inferInstanceAs (IsIso ((Over.forget _).map (compareModel (specModel f) (spec f).model).hom))
lemma probe_ofPt (x:X.pt f):
  (spec f).probe (specId f) ≫ (X.ofPt x).scheme.left=X.probe x:=by
 rw [← probe_app,ofPt_app_id]
lemma prop_probe_iff (P:MorphismProperty Scheme.{0}) [P.RespectsIso] (x:X.pt f):
  P (X.probe x) ↔ P (X.ofPt x).scheme.left:=by
 rw [← probe_ofPt,P.cancel_left_of_respectsIso]
lemma NatHom.app_injective_of_mono (u:X ⟶ Y) [Mono u.scheme.left] (f:R →+* S):
  Function.Injective (u.app f):=by
 intro x y h
 apply X.probe_injective
 rw [← cancel_mono u.scheme.left, ← probe_app, ← probe_app,h]
lemma NatHom.range_app_of_open (u:X ⟶ Y) [IsOpenImmersion u.scheme.left] (y:Y.pt f):
  y∈Set.range (u.app f) ↔ Set.range (Y.probe y)⊆Set.range u.scheme.left:=by
 constructor
 · rintro ⟨x,rfl⟩
   rw [probe_app]
   rintro _ ⟨p,rfl⟩
   exact ⟨_,rfl⟩
 · intro h
   have over:IsOpenImmersion.lift _ _ h ≫ X.scheme.hom=spMap f:=by
    rw [← Over.w u.scheme, ← Category.assoc,IsOpenImmersion.lift_fac,probe_over]
   obtain ⟨x,hx⟩:=exists_probe_of_over _ over
   exact ⟨x,Y.probe_injective (by rw [probe_app,hx,IsOpenImmersion.lift_fac])⟩
open IsLocalRing
def support (X:Sch R) [IsLocalRing S] (x:X.pt f):X.scheme.left:=
 X.probe x (closedPoint S)
lemma support_mem_iff [IsLocalRing S] (x:X.pt f) (V:X.scheme.left.Opens):
  X.support x∈V ↔ Set.range (X.probe x)⊆V:=by
 constructor
 · rintro h _ ⟨p,rfl⟩
   have sp:p ⤳ (closedPoint S):=specializes_closedPoint p
   exact (sp.map (X.probe x).continuous).mem_open V.isOpen h
 · exact fun h => h ⟨_,rfl⟩
lemma support_map [IsLocalRing S] [IsLocalRing T]
  (i:S →+* T) [IsLocalHom i] (h:i.comp f=g) (x:X.pt f):
  X.support (X.map i h x)=X.support x:=by
 erw [support,probe_map,Scheme.Hom.comp_apply]
 exact congrArg _ (comap_closedPoint i)
lemma support_app [IsLocalRing S] (u:X ⟶ Y) (x:X.pt f):
  Y.support (u.app f x)=u.scheme.left (X.support x):=by
 rw [support,probe_app]
 rfl
lemma exists_support_field (p:X.scheme.left):
  ∃ (K:Type) (_:Field K) (f:R →+* K) (x:X.pt f),X.support x=p:=by
 obtain ⟨f,x,h⟩:=exists_probe (X.scheme.left.fromSpecResidueField p)
 refine ⟨_,inferInstance,f,x,?_⟩
 rw [support,h]
 exact Scheme.fromSpecResidueField_apply p _
structure AffChart (X:Sch R) where
 S:Type
 [inst:CommRing S]
 a:R →+* S
 pt:X.pt a
 openImmersion:IsOpenImmersion (X.probe pt)
noncomputable instance projection346L151p1:BsdAux.TypeOf (@AffChart.inst) := @AffChart.inst
noncomputable instance projection346L151p2:BsdAux.TypeOf (@AffChart.openImmersion) := @AffChart.openImmersion
namespace AffChart
variable (c:X.AffChart)
abbrev hom:spec c.a ⟶ X:=X.ofPt c.pt
instance:IsOpenImmersion c.hom.scheme.left:=
 (prop_probe_iff (@IsOpenImmersion) c.pt).mp c.openImmersion
def opens:X.scheme.left.Opens:=(X.probe c.pt).opensRange
lemma mem_opens (p:X.scheme.left):
  p∈c.opens ↔ p∈Set.range (X.probe c.pt):=Iff.rfl
lemma range_hom:Set.range c.hom.scheme.left=c.opens:=by
 change _=Set.range (X.probe c.pt)
 rw [← probe_ofPt]
 exact (((spec c.a).probe (specId c.a)).surjective.range_comp c.hom.scheme.left).symm
def contains (x:X.pt f):Prop:=Set.range (X.probe x)⊆c.opens
lemma contains_iff [IsLocalRing S] (x:X.pt f):
  c.contains x ↔ X.support x∈c.opens:=
 (support_mem_iff x _).symm
lemma contains_iff_range (x:X.pt f):
  c.contains x ↔ x∈Set.range (c.hom.app f):=by
 rw [c.hom.range_app_of_open,range_hom]
 rfl
lemma contains_pt:c.contains c.pt:=Set.Subset.rfl
lemma contains_map {x:X.pt f} (hx:c.contains x) (i:S →+* T) (h:i.comp f=g):
  c.contains (X.map i h x):=by
 rw [contains,probe_map]
 rintro _ ⟨p,rfl⟩
 exact hx ⟨_,rfl⟩
lemma contains_map_pt (i:c.S →+* S) (h:i.comp c.a=f):
  c.contains (X.map i h c.pt):=
 c.contains_map c.contains_pt i h
lemma exists_lift {x:X.pt f} (hx:c.contains x):
  ∃ (i:c.S →+* S) (h:i.comp c.a=f),X.map i h c.pt=x:=by
 obtain ⟨⟨i,h⟩,e⟩:=(c.contains_iff_range x).mp hx
 exact ⟨i,h,e⟩
lemma map_inj {i j:c.S →+* S} {hi:i.comp c.a=f} {hj:j.comp c.a=f}
  (h:X.map i hi c.pt=X.map j hj c.pt):i=j:=
 have:(⟨i,hi⟩:(spec c.a).pt f)=⟨j,hj⟩:=c.hom.app_injective_of_mono f h
 congrArg Subtype.val this
def lift {x:X.pt f} (hx:c.contains x):c.S →+* S:=
 (c.exists_lift hx).choose
lemma lift_a {x:X.pt f} (hx:c.contains x):(c.lift hx).comp c.a=f:=
 (c.exists_lift hx).choose_spec.choose
lemma map_lift {x:X.pt f} (hx:c.contains x):
  X.map _ (c.lift_a hx) c.pt=x:=
 (c.exists_lift hx).choose_spec.choose_spec
lemma lift_map_pt (i:c.S →+* S) (h:i.comp c.a=f):
  c.lift (c.contains_map_pt i h)=i:=
 c.map_inj (c.map_lift _)
lemma lift_pt:c.lift c.contains_pt = .id _:=
 c.map_inj ((c.map_lift c.contains_pt).trans (X.map_id _).symm)
lemma lift_map {x:X.pt f} (hx:c.contains x) (i:S →+* T) (h:i.comp f=g):
  c.lift (c.contains_map hx i h)=i.comp (c.lift hx):=
 c.map_inj (hi:=c.lift_a _) (hj:=ringHom_triangle (c.lift_a hx) h)
  (by rw [map_lift, ← X.map_map _ (c.lift_a hx) i h,map_lift])
lemma contains_map_local_iff [IsLocalRing S] [IsLocalRing T]
  (x:X.pt f) (i:S →+* T) [IsLocalHom i] (h:i.comp f=g):
  c.contains (X.map i h x) ↔ c.contains x:=by
 rw [contains_iff,contains_iff,support_map]
instance:Preorder X.AffChart:=Preorder.lift opens
variable {c}
lemma le_iff {d:X.AffChart}:d≤c ↔ c.contains d.pt:=Iff.rfl
def res {d:X.AffChart} (h:d≤c):c.S →+* d.S:=c.lift (le_iff.mp h)
lemma res_a {d:X.AffChart} (h:d≤c):(res h).comp c.a=d.a:=
 c.lift_a (le_iff.mp h)
lemma map_res {d:X.AffChart} (h:d≤c):
  X.map _ (res_a h) c.pt=d.pt:=
 c.map_lift (le_iff.mp h)
lemma contains_mono {d:X.AffChart} (h:d≤c) {x:X.pt f} (hx:d.contains x):
  c.contains x:=
 hx.trans h
lemma lift_mono {d:X.AffChart} (h:d≤c) {x:X.pt f} (hx:d.contains x):
  c.lift (contains_mono h hx)=(d.lift hx).comp (res h):=
 c.map_inj (hi:=c.lift_a _) (hj:=ringHom_triangle (res_a h) (d.lift_a hx)) (by
  rw [map_lift, ← X.map_map _ (res_a h) _ (d.lift_a hx),map_res,map_lift])
end AffChart
lemma exists_affChart_opens (V:X.scheme.left.Opens) (h:IsAffineOpen V):
  ∃ c:X.AffChart,c.opens=V:=by
 obtain ⟨f,x,hx⟩:=exists_probe h.fromSpec
 refine ⟨⟨_,f,x,?_⟩, ?_⟩
 · rw [hx]
   infer_instance
 · ext p
   change p∈Set.range (X.probe x) ↔ _
   rw [hx,h.range_fromSpec]
lemma exists_affChart_le {V:X.scheme.left.Opens} {p:X.scheme.left} (hp:p∈V):
  ∃ c:X.AffChart,p∈c.opens∧c.opens≤V:=by
 obtain ⟨W,hW,hp,h⟩:=exists_isAffineOpen_mem_and_subset hp
 obtain ⟨c,rfl⟩:=exists_affChart_opens W hW
 exact ⟨c,hp,h⟩
lemma exists_affChart (X:Sch R) (p:X.scheme.left):
  ∃ c:X.AffChart,p∈c.opens:=by
 obtain ⟨c,hc,-⟩:=exists_affChart_le (V:=⊤) (p:=p) (by simp)
 exact ⟨c,hc⟩
lemma exists_affChart_contains (X:Sch R) [IsLocalRing S] (x:X.pt f):
  ∃ c:X.AffChart,c.contains x:=by
 obtain ⟨c,hc⟩:=X.exists_affChart (X.support x)
 exact ⟨c,(c.contains_iff x).mpr hc⟩
namespace AffChart
variable (c:X.AffChart)
lemma isAffineOpen:IsAffineOpen c.opens:=isAffineOpen_opensRange (X.probe c.pt)
lemma prop (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  (h:P X.scheme.hom):P (spMap c.a):=by
 rw [← probe_over c.pt]
 exact IsZariskiLocalAtSource.comp h _
lemma ringProp (P:MorphismProperty Scheme.{0})
  {Q : ∀ {S T:Type},[CommRing S] → [CommRing T] → (S →+* T) → Prop}
  [HasRingHomProperty P Q] (h:P X.scheme.hom):Q c.a:=
 (HasRingHomProperty.Spec_iff (P:=P)).mp (c.prop P h)
lemma finiteType [h:LocallyOfFiniteType X.scheme.hom]:c.a.FiniteType:=
 c.ringProp (@LocallyOfFiniteType) h
lemma finitePresentation [h:LocallyOfFinitePresentation X.scheme.hom]:
  c.a.FinitePresentation:=
 c.ringProp (@LocallyOfFinitePresentation) h
lemma smooth [h:Smooth X.scheme.hom]:c.a.Smooth:=
 c.ringProp (@Smooth) h
end AffChart
universe v
variable {ι:Type v}
def IsAtlas (c:ι → X.AffChart):Prop:=
 ∀ p:X.scheme.left, ∃ i,p∈(c i).opens
namespace IsAtlas
variable {c:ι → X.AffChart}
abbrev cover (h:IsAtlas c):Scheme.OpenCover.{v} X.scheme.left:=
 Scheme.Cover.mkOfCovers ι _ (fun i => X.probe (c i).pt) h
lemma exists_contains (h:IsAtlas c) [IsLocalRing S] (x:X.pt f):
  ∃ i,(c i).contains x:=by
 obtain ⟨i,hi⟩:=h (X.support x)
 exact ⟨_,((c i).contains_iff x).mpr hi⟩
lemma of_exists_contains_field
  (h : ∀ {K} [Field K] {f:R →+* K} (x:X.pt f), ∃ i,(c i).contains x):
  IsAtlas c:=by
 intro p
 obtain ⟨K,_,f,x,rfl⟩:=exists_support_field p
 obtain ⟨i,hi⟩:=h x
 exact ⟨i,((c i).contains_iff x).mp hi⟩
lemma prop_iff (h:IsAtlas c) (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]:
  P X.scheme.hom ↔ ∀ i,P (spMap (c i).a):=by
 constructor
 · exact fun h i => (c i).prop P h
 intro h'
 rw [IsZariskiLocalAtSource.iff_of_openCover (P:=P) h.cover]
 intro i
 change P (X.probe (c i).pt ≫ _)
 rw [probe_over]
 exact h' i
lemma ringProp_iff (h:IsAtlas c) (P:MorphismProperty Scheme.{0})
  {Q : ∀ {S T:Type},[CommRing S] → [CommRing T] → (S →+* T) → Prop}
  [HasRingHomProperty P Q]:P X.scheme.hom ↔ ∀ i,Q (c i).a:=
 (h.prop_iff P).trans (forall_congr' fun _ => HasRingHomProperty.Spec_iff (P:=P))
lemma quasiCompact (h:IsAtlas c) [Finite ι]:QuasiCompact X.scheme.hom:=by
 have:Finite h.cover.I₀ := ‹Finite ι›
 have (i:h.cover.I₀):CompactSpace (h.cover.X i):=
  inferInstanceAs (CompactSpace (Spec (.of (c i).S)))
 rw [quasiCompact_iff_compactSpace]
 exact h.cover.compactSpace
lemma exists_finite (h:IsAtlas c) [QuasiCompact X.scheme.hom]:
  ∃ t:Finset ι,IsAtlas fun i:t => c i:=by
 have:=QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
 obtain ⟨t,ht⟩:=(isCompact_univ (X:=X.scheme.left)).elim_finite_subcover
  (fun i => ((c i).opens:Set X.scheme.left)) (fun i => (c i).opens.isOpen)
  (by intro p _; rw [Set.mem_iUnion]; exact h p)
 refine ⟨t,fun p => ?_⟩
 simpa using ht (Set.mem_univ p)
end IsAtlas
lemma exists_atlas (X:Sch R) : ∃ (ι:Type) (c:ι → X.AffChart),IsAtlas c:=by
 choose c hc using X.exists_affChart
 exact ⟨_,c,fun p => ⟨p,hc p⟩⟩
lemma exists_finite_atlas (X:Sch R) [QuasiCompact X.scheme.hom]:
  ∃ (ι:Type) (_:Finite ι) (c:ι → X.AffChart),IsAtlas c:=by
 obtain ⟨ι,c,h⟩:=X.exists_atlas
 obtain ⟨t,ht⟩:=h.exists_finite
 exact ⟨_,inferInstance,_,ht⟩
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S:Type} [CommRing R] [CommRing S] [Finite S]
private lemma finiteSpec (f:R →+* S) {A:Type} [CommRing A]
  (u:Spec (.of A) ⟶ Spec (.of R)) (hu:LocallyOfFiniteType u):
  Finite (spOver f ⟶ Over.mk u):=by
 obtain ⟨a,rfl⟩ : ∃ a,spMap a=u:=⟨_,spMap_spPreimage _⟩
 let:=a.toAlgebra
 let:=f.toAlgebra
 have:RingHom.FiniteType a:=HasRingHomProperty.Spec_iff.mp hu
 have:Algebra.FiniteType R A:=this
 obtain ⟨s,hs⟩:=this.out
 have:Finite (A →ₐ[R] S):=Finite.of_injective
  (fun g => fun x:s => g x) (fun _ _ h =>
   AlgHom.ext_of_adjoin_eq_top hs (fun x hx => congrFun h ⟨x,hx⟩))
 let toAlg (v:{i:A →+* S // i.comp a=f}):A →ₐ[R] S:={
  __:=v.1
  commutes':=DFunLike.congr_fun v.2
 }
 have:=Finite.of_injective toAlg (fun _ _ h => Subtype.ext (congrArg AlgHom.toRingHom h))
 exact Finite.of_equiv _ (spOverEquiv a f)
variable [IsLocalRing S]
lemma finite_over_hom (f:R →+* S) (X:Over (Spec (.of R)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]:
  Finite (spOver f ⟶ X):=by
 have:=QuasiCompact.compactSpace_of_compactSpace X.hom
 let U:=X.left.affineCover.finiteSubcover
 let Y i:=Over.mk (U.f i ≫ X.hom)
 have hf (i):Finite (spOver f ⟶ Y i):=
  let hu:LocallyOfFiniteType (U.f i ≫ X.hom):=inferInstance
  finiteSpec f _ hu
 let toX i:Y i ⟶ X:=Over.homMk (U.f i)
 refine Finite.of_surjective
  (fun z:Σ i,spOver f ⟶ Y i => z.2 ≫ toX z.1) (fun u => ?_)
 obtain ⟨i,y,hy⟩:=U.exists_eq (u.left (IsLocalRing.closedPoint S))
 have h:Set.range u.left⊆Set.range (U.f i):=by
  rintro _ ⟨x,rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map u.left.continuous).mem_open
   (U.f i).opensRange.isOpen ⟨y,hy⟩
 let z:=IsOpenImmersion.lift (U.f i) u.left h
 have hz:z ≫ U.f i=u.left:=IsOpenImmersion.lift_fac ..
 have hw:z ≫ U.f i ≫ X.hom=(spOver f).hom:=by rw [←Category.assoc,hz,Over.w]
 refine ⟨⟨i,Over.homMk z hw⟩, ?_⟩
 ext1
 exact hz
instance (G:GS R) [h:G.FiniteType] (f:R →+* S):
  Finite (G.pt f):=by
 obtain ⟨m,h₁,h₂⟩:=h.exists_model
 have:=finite_over_hom f m.obj
 exact Finite.of_equiv _ (m.equiv f).symm
end CurveBSD.BSD.Common
end
end
namespace CurveBSD.BSD.Common
structure EC (K:Type) [Field K] extends AV K where
 dim_eq_one:toAV.dim=1
instance {K:Type} [Field K]:Coe (EC K) (AV K):=⟨EC.toAV⟩
end CurveBSD.BSD.Common
