import Conjectures.Goldbach.Bsd386Dispersion.Volume048
import Conjectures.Goldbach.Bsd386Dispersion.Volume050
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common.Sch
local instance:MorphismProperty.RespectsIso (@Etale:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:IsZariskiLocalAtSource (@Etale:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
variable {R A B:Type} [CommRing R] [CommRing A] [CommRing B]
 {X Y:Sch R} {f:R →+* A} {g:R →+* B}
 {x:X.pt f} {p:A →+* B}
section Lifting
variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
 {c:X.AffChart} {d:Y.AffChart}
namespace NatHom
variable (u:X ⟶ Y)
lemma ext_of_tangent (hx:Function.Bijective (u.tangent x))
  (h:SqZero p) (hp:p.comp f=g) {z:X.pt f}
  (e:X.map p hp z=X.map p hp x) (e':u.app f z=u.app f x):
  z=x:=by
 obtain ⟨v,rfl⟩:=(Split.range_realize h.ker_sq h rfl hp z).mpr e
 have hv:v=0:=by
  apply (u.bijective_splitTo_of_tangent _ rfl hx).1
  apply Split.realize_injective h.ker_sq
  rw [← Split.app_realize,e',map_zero,Split.realize_zero]
 rw [hv,Split.realize_zero]
lemma lift_of_tangent (hu : ∀ z:X.pt f,c.contains z → Function.Bijective (u.tangent z))
  (h:SqZero p) (hp:p.comp f=g)
  (x':X.pt g) (y:Y.pt f) (hx:c.contains x') (e:u.app g x'=Y.map p hp y):
  ∃ z,X.map p hp z=x'∧u.app f z=y:=by
 obtain ⟨x,rfl⟩:=c.exists_lift_sq c.smooth h hp x' hx
 have hux:=hu _ (c.contains_of_nilSurj h.nilSurj hp _ hx)
 rw [u.naturality] at e
 obtain ⟨v,rfl⟩:=(Split.range_realize h.ker_sq h rfl hp y).mpr e.symm
 obtain ⟨w,rfl⟩:=(u.bijective_splitTo_of_tangent _ rfl hux).2 v
 exact ⟨_,Split.reduce_realize _ h rfl hp w,Split.app_realize h.ker_sq u rfl w⟩
end NatHom
namespace AffChart.MapsTo
variable {u:X ⟶ Y} (hc:c.MapsTo u d)
 (hu : ∀ {A} [CommRing A] {f:R →+* A} (z:X.pt f),
  c.contains z → Function.Bijective (u.tangent z))
include hu
private lemma unique_lift (h:SqZero p)
  (j:d.S →+* A) (i:c.S →+* B) (e:i.comp hc.map=p.comp j):
  ∃! l:c.S →+* A,p.comp l=i∧l.comp hc.map=j:=by
 let f:=j.comp d.a
 have base {l:c.S →+* A} (hl:l.comp hc.map=j):l.comp c.a=f:=by
  rw [← hc.triangle, ← RingHom.comp_assoc,hl]
 have bi:i.comp c.a=p.comp f:=by
  rw [← hc.triangle, ← RingHom.comp_assoc,e]; rfl
 obtain ⟨z,hz,hz'⟩:=u.lift_of_tangent hu h (f:=f) rfl
  (X.map i bi c.pt) (Y.map j rfl d.pt) (c.contains_map_pt _ _) (by
   rw [u.naturality, ← hc.app_pt,Y.map_map j]
   exact Y.map_map_eq e _)
 have hz₀:=c.contains_of_nilSurj h.nilSurj rfl z (hz.symm ▸ c.contains_map_pt i bi)
 refine ⟨c.lift hz₀,⟨?_,?_⟩, ?_⟩
 · rw [← c.map_lift hz₀,X.map_map] at hz
   exact c.map_inj hz
 · rw [← c.map_lift hz₀,u.naturality, ← hc.app_pt,Y.map_map] at hz'
   exact d.map_inj hz'
 rintro l ⟨hl,hl'⟩
 apply c.map_inj (hi:=base hl') (hj:=c.lift_a _)
 rw [c.map_lift hz₀]
 apply u.ext_of_tangent (hu z hz₀) h rfl
 · rw [hz]; exact X.map_map_eq hl _
 · rw [hz',u.naturality, ← hc.app_pt]
   exact Y.map_map_eq hl' _
lemma etale_of_tangent:hc.map.Etale:=by
 let:=hc.map.toAlgebra
 apply RingHom.etale_algebraMap.mpr
 rw [Algebra.etale_iff]
 refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, ?_⟩
 · intro A _ _ I hI
   rw [Function.bijective_iff_existsUnique]
   intro i
   obtain ⟨l,⟨hl,hl'⟩,un⟩:=unique_lift hc hu (.quotient I hI) (algebraMap d.S A)
    i.toRingHom (RingHom.ext i.commutes)
   exact ⟨{ l with commutes':=RingHom.congr_fun hl' },
    AlgHom.coe_ringHom_injective hl,fun m e => AlgHom.coe_ringHom_injective
     (un m.toRingHom ⟨congrArg AlgHom.toRingHom e,RingHom.ext m.commutes⟩)⟩
 · apply RingHom.finitePresentation_algebraMap.mp
   change hc.map.FinitePresentation
   exact RingHom.FinitePresentation.of_comp_finiteType d.a (by
    rw [hc.triangle]; exact c.finitePresentation) d.finiteType
include hc
lemma etale_hom_comp_of_tangent:Etale (c.hom ≫ u).scheme.left:=by
 rw [c.prop_hom_iff u (@Etale), ← hc.square]
 have:Etale (spMap hc.map):=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (hc.etale_of_tangent hu)
 infer_instance
end AffChart.MapsTo
end Lifting
namespace AffChart
variable {c:X.AffChart} {d:Y.AffChart} {u:X ⟶ Y}
 {n:ℕ} {s:Fin n → c.S} {t:Fin n → d.S}
 (h:c.MapsTo u d) (hs:Etale (c.toAffine s).scheme.left)
 (ht:Etale (d.toAffine t).scheme.left)
include hs ht
def MapsTo.deriv (hx:c.contains x):(Fin n → A) →ₗ[A] (Fin n → A):=
 (d.etaleEquiv (h.contains hx) t ht A).toLinearMap ∘ₗ
 u.tangent x ∘ₗ (c.etaleEquiv hx s hs A).symm.toLinearMap
lemma MapsTo.isUnit_det_deriv_iff (hx:c.contains x):
  IsUnit (h.deriv hs ht hx).det ↔ Function.Bijective (u.tangent x):=by
 rw [← LinearMap.isUnit_iff_isUnit_det,Module.End.isUnit_iff]
 exact (Function.Bijective.of_comp_iff' (d.etaleEquiv (h.contains hx) t ht A).bijective _).trans
  (Function.Bijective.of_comp_iff (u.tangent x) (c.etaleEquiv hx s hs A).symm.bijective)
lemma MapsTo.deriv_apply (hx:c.contains x) (v:Fin n → A) (j:Fin n):
  h.deriv hs ht hx v j =
   c.dcoord hx (h.map (t j)) ((c.etaleEquiv hx s hs A).symm v):=
 h.dsplit_splitTo rfl hx (h.contains hx) _ _
lemma MapsTo.det_deriv_map
  {z:X.pt g} (hx:c.contains x) (hz:c.contains z)
  (i:A →+* B) (hi:i.comp f=g) (e:X.map i hi x=z):
  i (h.deriv hs ht hx).det=(h.deriv hs ht hz).det:=by
 rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix',i.map_det]
 congr 1
 ext j k
 change i (LinearMap.toMatrix' _ j k)=_
 rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,h.deriv_apply,h.deriv_apply,
  ← c.dcoord_map hx hz _ i hi e]
 congr 1
 apply (c.etaleEquiv hz s hs B).injective
 rw [LinearEquiv.apply_symm_apply]
 ext j
 rw [etaleEquiv_apply, ← dcoord,c.dcoord_map hx,dcoord, ← c.etaleEquiv_apply hx s hs,
  LinearEquiv.apply_symm_apply]
 rcases eq_or_ne j k with rfl|ne <;> simp [*]
lemma MapsTo.contains_away_det_iff (hx:c.contains x):
  (c.away (h.deriv hs ht c.contains_pt).det).contains x ↔
   Function.Bijective (u.tangent x):=by
 rw [c.contains_away_iff _ hx,h.det_deriv_map hs ht _ hx _ _ (c.map_lift hx),
  h.isUnit_det_deriv_iff]
end AffChart
namespace NatHom
variable (u:X ⟶ Y)
lemma bijective_tangent_of_factor
  {Z:Sch R} (j:Z ⟶ X) [Etale j.scheme.left] [Etale (j ≫ u).scheme.left]
  (hx:x∈Set.range (j.app f)):Function.Bijective (u.tangent x):=by
 obtain ⟨x,rfl⟩:=hx
 exact (Function.Bijective.of_comp_iff _ (j.bijective_tangent x)).mp
  ((j ≫ u).bijective_tangent x)
lemma bijective_tangent_of_chart (c:X.AffChart) (hc:c.contains x)
  (het:Etale (c.hom ≫ u).scheme.left):Function.Bijective (u.tangent x):=
 u.bijective_tangent_of_factor c.hom ((c.contains_iff_range _).mp hc)
section
variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
lemma bijective_tangent_iff_chart [IsLocalRing A] (x:X.pt f):
  Function.Bijective (u.tangent x) ↔
   ∃ c:X.AffChart,c.contains x∧Etale (c.hom ≫ u).scheme.left:=by
 refine ⟨fun hx => ?_,fun ⟨c,hc,het⟩ => u.bijective_tangent_of_chart c hc het⟩
 obtain ⟨d,m,t,hd,ht⟩:=Y.exists_etale_chart (u.app f x)
 obtain ⟨b,hb,hbd⟩:=AffChart.exists_mapsTo hd
 obtain ⟨c,n,hc,le,st⟩:=AffChart.exists_standard hb
 obtain ⟨s,hs⟩:=exists_eval_etale st
 rw [← c.etale_toAffine_iff] at hs
 have:n=m:=by
  have e:=(LinearEquiv.ofBijective _ hx).finrank_eq
  rw [c.finrank_tangent hc s hs,d.finrank_tangent hd t ht] at e
  simpa using e
 subst m
 have h:=hbd.shrink le
 refine ⟨_,(h.contains_away_det_iff hs ht hc).mpr hx,(h.away _).etale_hom_comp_of_tangent ?_⟩
 intro _ _ _ z hz
 exact (h.contains_away_det_iff hs ht (AffChart.contains_mono (c.away_le _) hz)).mp hz
lemma etale_iff_tangent:
  Etale u.scheme.left ↔
   ∀ {K} [Field K] {g:R →+* K} (x:X.pt g),Function.Bijective (u.tangent x):=by
 refine ⟨fun _ _ _ _ y => u.bijective_tangent y,fun h => ?_⟩
 exact u.prop_of_charts (@Etale) (fun x => (u.bijective_tangent_iff_chart x).mp (h x))
lemma bijective_tangent_map (h:Function.Bijective (u.tangent x))
  (i:A →+* B) (hi:i.comp f=g):
  Function.Bijective (u.tangent (X.map i hi x)):=by
 let:=i.toAlgebra
 obtain ⟨_,_⟩:=Split.exists_right A B
 let L:=Split.towerId A B B
 have hi₁:=Split.bijective_map i hi (x:=x) rfl L Function.bijective_id
 have hi₂:=Split.bijective_map i hi (u.naturality i hi x).symm L Function.bijective_id
 apply (Function.Bijective.of_comp_iff _ hi₁).mp
 convert hi₂.comp (u.bijective_splitTo_of_tangent B rfl h) using 1
 exact funext (u.splitTo_map rfl rfl i hi rfl _ L)
def tangentLocus:X.OpenSub:=
 .ofOpens (⨆ c:X.AffChart, ⨆ (_:Etale (c.hom ≫ u).scheme.left),c.opens)
end
variable (n:ℕ)
 [SmoothOfRelativeDimension n X.scheme.hom]
 [SmoothOfRelativeDimension n Y.scheme.hom]
 {K:Type} [Field K] {e:R →+* K}
include n
end NatHom
variable {K:Type} [Field K] [IsAlgClosed K] {X Y:Sch K} (u:X ⟶ Y)
variable (n:ℕ)
end BSD.Common.Sch
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R A B:Type} [CommRing R] [CommRing A] [CommRing B]
 {f:R →+* A} {g:R →+* B}
 {G H:GS R}
 {M:Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
 {N:Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
namespace Sch.Split
variable {x:G.pt f}
abbrev gval (v:G.space.Split x M):
  G.pt ((SplitSq.incl A M).comp f):=v.val
lemma reduce_gval (v:G.space.Split x M):
  G.map (g:=f) (SplitSq.proj A M) rfl v.gval=x:=
 v.reduce
@[simp]
lemma zero_gval':(0:G.space.Split (0:G.pt f) M).gval=0:=
 map_zero (G.map (SplitSq.incl A M) rfl)
lemma post_gval (L:M →ₗ[A] N) (v:G.space.Split x M):
  (post L v).gval=G.map _ (SplitSq.map_comp (f:=f) (g:=f) rfl L) v.gval:=rfl
private def combine (u v:G.space.Split x M):G.space.Split x M:=
 ⟨(u.gval+v.gval-(0:G.space.Split x M).gval:G.pt _),by
  change G.map _ _ _=_
  rw [map_sub,map_add,reduce_gval,reduce_gval,reduce_gval,add_sub_cancel_right]⟩
private lemma combine_zero (u:G.space.Split x M):combine u 0=u:=
 ext (add_sub_cancel_right u.gval _)
private lemma zero_combine (u:G.space.Split x M):combine 0 u=u:=
 ext (add_sub_cancel_left _ u.gval)
private lemma post_combine (L:M →ₗ[A] N) (u v:G.space.Split x M):
  post L (combine u v)=combine (post L u) (post L v):=by
 apply ext
 change G.map _ _ (_+_-_) =
  (post L u).gval+(post L v).gval-(0:G.space.Split x N).gval
 rw [map_sub,map_add, ← post_gval, ← post_gval, ← post_gval,post_zero]
lemma add_gval (u v:G.space.Split x M):
  (u+v).gval=u.gval+v.gval-(0:G.space.Split x M).gval:=by
 obtain ⟨a,a₁,a₂⟩:=exists_pair u (0:G.space.Split x M)
 obtain ⟨b,b₁,b₂⟩:=exists_pair (0:G.space.Split x M) v
 have e:=post_sum (combine a b)
 rw [post_combine,post_combine,post_combine,
  post_add_coeff,post_add_coeff,a₁,a₂,b₁,b₂,add_zero,zero_add,
  combine_zero,zero_combine] at e
 exact congrArg gval e.symm
@[simp]
lemma add_gval' (u v:G.space.Split (0:G.pt f) M):
  (u+v).gval=u.gval+v.gval:=by
 rw [add_gval,zero_gval',sub_zero]
end Sch.Split
namespace GS
open Sch (Split)
def tangentLie (G:GS R) (x:G.pt f):
  G.space.Tangent x ≃ₗ[A] (G.bc f).Lie where
 toFun v:=⟨(v.gval-(0:G.space.Tangent x).gval:G.pt _),by
  change G.map (g:=f) (SplitSq.proj A A) _ _=0
  rw [map_sub,Split.reduce_gval,Split.reduce_gval,sub_self]⟩
 invFun w:=⟨((w.val:G.pt ((SplitSq.incl A A).comp f)) +
  (0:G.space.Tangent x).gval:G.pt _),by
  have e:G.map (f:=(SplitSq.incl A A).comp f) (g:=f) (SplitSq.proj A A) rfl w.val=0:=
   w.reduce_eq_zero
  change G.map _ _ _=_
  rw [map_add,e,Split.reduce_gval,zero_add]⟩
 left_inv v:=Split.ext (sub_add_cancel v.gval _)
 right_inv w:=Lie.ext (add_sub_cancel_right w.val _)
 map_add' v w:=by
  apply Lie.ext
  change (v+w).gval-(0:G.space.Tangent x).gval =
   (v.gval-(0:G.space.Tangent x).gval)+(w.gval-(0:G.space.Tangent x).gval)
  rw [Split.add_gval]
  abel
 map_smul' a v:=by
  apply Lie.ext
  let L:A →ₗ[A] A:=a•LinearMap.id
  change (Split.post L v).gval-(0:G.space.Tangent x).gval =
   G.map _ (SplitSq.map_comp (f:=f) (g:=f) rfl L) (v.gval-(0:G.space.Tangent x).gval)
  rw [map_sub, ← Split.post_gval, ← Split.post_gval,Split.post_zero]
variable (G) (x:G.pt f)
lemma tangentLie_val (v:G.space.Tangent x):
  (G.tangentLie x v).val=v.gval-(0:G.space.Tangent x).gval:=rfl
lemma tangentLie_map (i:A →+* B) (hi:i.comp f=g)
  {y:G.pt g} (e:G.map i hi x=y) (v:G.space.Tangent x):
  G.tangentLie y (G.space.tangentMap i hi e v)=G.lieMap i hi (G.tangentLie x v):=by
 apply Lie.ext
 rw [tangentLie_val,lieMap_val,tangentLie_val,map_sub]
 have h:=map_zero (G.space.tangentMap i hi e)
 rw [← h]
 rfl
lemma tangentLie_symm_map (i:A →+* B) (hi:i.comp f=g)
  {y:G.pt g} (e:G.map i hi x=y) (w:(G.bc f).Lie):
  (G.tangentLie y).symm (G.lieMap i hi w) =
   G.space.tangentMap i hi e ((G.tangentLie x).symm w):=by
 apply (G.tangentLie y).injective
 rw [G.tangentLie_map x i hi e,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
variable {G x}
lemma NatHom.tangentLie (u:G ⟶ H) {y:H.pt f} (e:u.app f x=y)
  (v:G.space.Tangent x):
  H.tangentLie y (u.space.tangentTo e v)=(u.bc f).lie (G.tangentLie x v):=by
 apply Lie.ext
 rw [tangentLie_val,lie_val,tangentLie_val,map_sub, ← map_zero (u.space.tangentTo e)]
 rfl
variable (G)
def lieTangent:
  G.Lie ≃ₗ[R] G.space.Tangent (0:G.pt (.id R)):=
 (G.tangentLie (0:G.pt (.id R))).symm
lemma lieTangent_baseChange (f:R →+* A) (w:G.Lie):
  (G.tangentLie (0:G.pt f)).symm (G.lieBaseChange f w) =
   G.space.tangentMap f rfl (map_zero (G.map _ _)) (G.lieTangent w):=
 G.tangentLie_symm_map (f := .id R) 0 f rfl (map_zero _) w
namespace Impl
variable [G.IsSmooth]
lemma lie_finite_projective:
  Module.Finite R G.Lie∧Module.Projective R G.Lie:=by
 have:Smooth G.space.scheme.hom:=inferInstanceAs (Smooth G.scheme.hom)
 obtain ⟨_,_⟩:=G.space.tangent_finite_projective (0:G.pt (.id R))
 exact ⟨Module.Finite.equiv G.lieTangent.symm,Module.Projective.of_equiv G.lieTangent.symm⟩
lemma isBaseChange_lieExtend (S:Type) [CommRing S] [Algebra R S]:
  IsBaseChange S (G.lieExtend S):=by
 have:Smooth G.space.scheme.hom:=inferInstanceAs (Smooth G.scheme.hom)
 have h:=G.space.isBaseChange_tangentExtend (f := .id R) (g:=algebraMap R S)
  rfl (map_zero (G.map _ _))
 apply IsBaseChange.of_equiv
  (LinearEquiv.baseChange R S _ _ G.lieTangent ≪≫ₗ h.equiv ≪≫ₗ G.tangentLie _)
 intro w
 apply (G.tangentLie (0:G.pt (algebraMap R S))).symm.injective
 simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.baseChange_tmul,
  h.equiv_tmul,one_smul]
 exact (G.lieTangent_baseChange _ _).symm
end Impl
end GS
namespace Sch.AffChart
variable (c:G.space.AffChart)
end Sch.AffChart
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.Common.GS
variable {R:Type} [CommRing R] (G:GS R) [G.IsSmooth]
lemma lie_finite_projective:
  Module.Finite R G.Lie∧Module.Projective R G.Lie:=by
 exact Impl.lie_finite_projective G
lemma isBaseChange_lieExtend (S:Type) [CommRing S] [Algebra R S]:
  IsBaseChange S (G.lieExtend S):=by
 exact Impl.isBaseChange_lieExtend G S
instance:Module.Finite R G.Lie:=G.lie_finite_projective.1
instance:Module.Projective R G.Lie:=G.lie_finite_projective.2
instance (priority:=low) {A:Type*} [CommSemiring A] [Algebra A R] [Module.Finite A R]:
  Module.Finite A G.Lie:=Module.Finite.trans R G.Lie
end CurveBSD.BSD.Common.GS
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Module
namespace BSD.Common.GS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {f:R →+* S} {g:R →+* T} (G:GS R) [G.IsSmooth]
variable {ι:Type*} {M:Type*} [AddCommMonoid M]
section
variable [Algebra R S]
variable {G} in
lemma lie_induction {motive:G.LieOver S → Prop} (x:G.LieOver S)
  (extend : ∀ v,motive (G.lieExtend S v))
  (smul : ∀ (s:S) v,motive v → motive (s•v))
  (add : ∀ v w,motive v → motive w → motive (v+w)):motive x:=
 (G.isBaseChange_lieExtend S).inductionOn x (motive:=motive) extend smul add
end
lemma lie_bc_induction {motive:(G.bc f).Lie → Prop} (x:(G.bc f).Lie)
  (bc : ∀ v,motive (G.lieBaseChange f v))
  (smul : ∀ (s:S) v,motive v → motive (s•v))
  (add : ∀ v w,motive v → motive w → motive (v+w)):motive x:=by
 let:=f.toAlgebra
 exact lie_induction (G:=G) (S:=S) x bc smul add
def lieLift (S:Type) [CommRing S] [Algebra R S] [Module R M] [Module S M]
  [IsScalarTower R S M] (u:G.Lie →ₗ[R] M):
  G.LieOver S →ₗ[S] M:=
 (G.isBaseChange_lieExtend S).lift u
@[simp] lemma lieLift_lieExtend [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]
  (u:G.Lie →ₗ[R] M) (x:G.Lie):
  G.lieLift S u (G.lieExtend S x)=u x:=
 (G.isBaseChange_lieExtend S).lift_eq u x
def lieDualBC (f:R →+* S) (u:G.Lie →ₗ[R] R):(G.bc f).Lie →ₗ[S] S:=
 letI:=f.toAlgebra
 G.lieLift S ((Algebra.linearMap R S).comp u)
@[simp] lemma lieDualBC_baseChange (f:R →+* S) (u:G.Lie →ₗ[R] R) (x:G.Lie):
  G.lieDualBC f u (G.lieBaseChange f x)=f (u x):=by
 let:=f.toAlgebra
 exact G.lieLift_lieExtend (S:=S) ((Algebra.linearMap R S).comp u) x
def lieBasisBC (f:R →+* S) (b:Basis ι R G.Lie):Basis ι S (G.bc f).Lie:=
 letI:=f.toAlgebra
 (G.isBaseChange_lieExtend S).basis b
@[simp] lemma lieBasisBC_repr (f:R →+* S) (b:Basis ι R G.Lie) (x:G.Lie) (j:ι):
  (G.lieBasisBC f b).repr (G.lieBaseChange f x) j=f (b.repr x j):=by
 let:=f.toAlgebra
 exact (G.isBaseChange_lieExtend S).basis_repr_comp_apply b x j
abbrev lieDualOver (S:Type) [CommRing S] [Algebra R S] (u:G.Lie →ₗ[R] R):
  G.LieOver S →ₗ[S] S:=G.lieDualBC (algebraMap R S) u
abbrev lieBasisOver (S:Type) [CommRing S] [Algebra R S] (b:Basis ι R G.Lie):
  Basis ι S (G.LieOver S):=G.lieBasisBC (algebraMap R S) b
variable [Algebra R S] [Algebra R T]
@[simp] lemma lieDualOver_lieExtend (u:G.Lie →ₗ[R] R) (x:G.Lie):
  G.lieDualOver S u (G.lieExtend S x)=algebraMap R S (u x):=
 G.lieDualBC_baseChange _ u x
@[simp] lemma lieBasisOver_repr (b:Basis ι R G.Lie) (x:G.Lie) (j:ι):
  (G.lieBasisOver S b).repr (G.lieExtend S x) j=algebraMap R S (b.repr x j):=
 G.lieBasisBC_repr _ b x j
variable {G} {H:GS R} [H.IsSmooth]
 {κ:Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
end BSD.Common.GS
namespace BSD.Common.GS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {f:R →+* S} {g:R →+* T} (G:GS R) [G.IsSmooth]
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Order
namespace BSD.Common
namespace Krull
variable {X Y:Scheme.{0}}
lemma topologicalKrullDim_eq_krullDim (X:Scheme.{0}):
  topologicalKrullDim X=krullDim X:=
 krullDim_eq_of_orderIso irreducibleSetEquivPoints
lemma strictMono_of_locallyQuasiFinite (f:X ⟶ Y) [LocallyQuasiFinite f]:
  StrictMono f:=by
 intro x y h
 have s:y ⤳ x:=h.le
 let:=specializationOrder Y
 exact lt_of_le_of_ne (show f x≤f y from s.map f.continuous) (fun e =>
  h.ne' ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes s rfl e))
lemma coheight_eq (f:X ⟶ Y) [Flat f] [LocallyQuasiFinite f] (x:X):
  coheight x=coheight (f x):=by
 apply coheight_eq_of_strictMono f (strictMono_of_locallyQuasiFinite f)
 intro x y h
 obtain ⟨z,s,hz⟩:=Flat.generalizingMap f (show y ⤳ f x from h.le)
 let:=specializationOrder X
 exact ⟨z,lt_of_le_of_ne (show x≤z from s) (fun e => h.ne (e.symm ▸ hz)),hz⟩
lemma topologicalKrullDim_eq_iSup_closedPoints (X:Scheme.{0}) [JacobsonSpace X]:
  topologicalKrullDim X = ⨆ x:closedPoints X,(coheight x.val:WithBot ℕ∞):=by
 rw [topologicalKrullDim_eq_krullDim,krullDim_eq_iSup_coheight]
 refine le_antisymm ?_ (iSup_mono' fun x => ⟨x.val,le_rfl⟩)
 apply iSup_mono'
 intro x
 obtain ⟨y,s,h⟩:=nonempty_inter_closedPoints
  ((Set.singleton_nonempty x).mono subset_closure) isClosed_closure.isLocallyClosed
 exact ⟨⟨y,h⟩,WithBot.coe_le_coe.mpr
  (coheight_anti (show y≤x from specializes_iff_mem_closure.mpr s))⟩
variable {K:Type} [Field K]
lemma height_polynomial (n:ℕ) (p:Ideal (MvPolynomial (Fin n) K)) [p.IsMaximal]:
  p.height=n:=by
 induction n with
 | zero =>
   let e:=(MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
   have:(p.map e).IsMaximal:=Ideal.map_isMaximal_of_equiv e
   rw [← e.height_map]
   rw [(eq_bot_or_eq_top (p.map e)).resolve_right this.ne_top]; simp
 | succ n ih =>
   let R:=MvPolynomial (Fin n) K
   let e:=(MvPolynomial.finSuccEquiv K n).toRingEquiv
   let q:=p.map e
   have:q.IsMaximal:=Ideal.map_isMaximal_of_equiv e
   have:(q.under R).IsMaximal:=Polynomial.isMaximal_comap_C_of_isJacobsonRing q
   rw [← e.height_map p,Polynomial.height_eq_height_add_one (q.under R) q,
    ih (q.under R),Nat.cast_succ]
lemma lqf_unramified (f:X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]:
  LocallyQuasiFinite f where
 quasiFinite_appLE {U} hU {V} hV e:=by
  let:=(f.appLE U V e).hom.toAlgebra
  have:Algebra.FormallyUnramified Γ(Y,U) Γ(X,V):=
   FormallyUnramified.formallyUnramified_appLE f hU hV e
  have:Algebra.FiniteType Γ(Y,U) Γ(X,V):=
   HasRingHomProperty.appLE (@LocallyOfFiniteType) f inferInstance ⟨U,hU⟩ ⟨V,hV⟩ e
  apply RingHom.quasiFinite_algebraMap.mpr
  infer_instance
lemma coheight_map_polynomial (n:ℕ) (f:X ⟶ Spec (.of (MvPolynomial (Fin n) K)))
  [Etale f] {x:X} (hx:IsClosed ({x}:Set X)):coheight x=n:=by
 have:=lqf_unramified f
 have hm:=(PrimeSpectrum.isClosed_singleton_iff_isMaximal (f x)).mp
  (f.closePoints_subset_preimage_closedPoints hx)
 rw [coheight_eq f, ← idealHeight_eq_coheight]
 exact height_polynomial n _
end Krull
variable {K:Type} [Field K]
namespace Sch
variable {X:Sch K}
lemma coheight_support [Smooth X.scheme.hom]
  {A:Type} [CommRing A] [IsLocalRing A] {f:K →+* A} (x:X.pt f)
  (hx:IsClosed ({X.support x}:Set X.scheme.left)):
  coheight (X.support x)=Module.finrank A (X.Tangent x):=by
 obtain ⟨c,n,v,hc,het⟩:=X.exists_etale_chart x
 let j:=X.probe c.pt
 obtain ⟨y,hy⟩:X.support x∈Set.range j:=(c.contains_iff x).mp hc
 have h:IsClosed ({y}:Set _):=preimage_closedPoints_subset
  j.isOpenEmbedding.injective j.continuous (show j y∈closedPoints _ from hy.symm ▸ hx)
 let i:=spMap (MvPolynomial.eval₂Hom c.a v)
 have:Etale i:=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ((c.etale_toAffine_iff v).mp het)
 rw [← hy, ← Krull.coheight_eq j,Krull.coheight_map_polynomial n i h,
  c.finrank_tangent hc v het]
 simp
lemma topologicalKrullDim_eq (X:Sch K) [Nonempty X.scheme.left] (n:ℕ)
  [SmoothOfRelativeDimension n X.scheme.hom]:
  topologicalKrullDim X.scheme.left=(n:WithBot ℕ∞):=by
 have:=SmoothOfRelativeDimension.smooth n X.scheme.hom
 have:=LocallyOfFiniteType.jacobsonSpace X.scheme.hom
 have:Nonempty (closedPoints X.scheme.left):=
  (dense_iff_closure_eq.mpr closure_closedPoints).nonempty.to_subtype
 rw [Krull.topologicalKrullDim_eq_iSup_closedPoints,
  ← iSup_const (ι:=closedPoints X.scheme.left) (a:=(n:WithBot ℕ∞))]
 refine iSup_congr ?_
 rintro ⟨p,hp⟩
 obtain ⟨L,_,f,x,rfl⟩:=exists_support_field p
 rw [coheight_support x hp,X.finrank_tangent n,WithBot.coe_natCast]
lemma dim_eq (X:Sch K) [Nonempty X.scheme.left] (n:ℕ)
  [SmoothOfRelativeDimension n X.scheme.hom]:X.dim=n:=by
 simp [dim,X.topologicalKrullDim_eq n]
end Sch
namespace GS
variable {R A:Type} [CommRing R] [CommRing A] {G H:GS R}
namespace NatHom
variable (u:G ⟶ H)
lemma bijective_tangent_iff {f:R →+* A} (x:G.pt f):
  Function.Bijective (u.space.tangent x) ↔ Function.Bijective (u.bc f).lie:=by
 have he:H.tangentLie _∘u.space.tangent x=(u.bc f).lie∘G.tangentLie x:=
  funext (u.tangentLie rfl)
 rw [← Function.Bijective.of_comp_iff' (H.tangentLie _).bijective _,he]
 exact Function.Bijective.of_comp_iff _ (G.tangentLie x).bijective
lemma bijective_lie_of_etale [Etale u.scheme.left]:Function.Bijective u.lie:=by
 have:Etale u.space.scheme.left:=inferInstanceAs (Etale u.scheme.left)
 exact (u.bijective_tangent_iff (0:G.pt (.id R))).mp (u.space.bijective_tangent _)
lemma etale_iff_lie [G.IsSmooth] [H.IsSmooth]:
  Etale u.scheme.left ↔ Function.Bijective u.lie:=by
 refine ⟨fun _ => u.bijective_lie_of_etale,fun h => ?_⟩
 have:Smooth G.space.scheme.hom:=inferInstanceAs (Smooth G.scheme.hom)
 have:Smooth H.space.scheme.hom:=inferInstanceAs (Smooth H.scheme.hom)
 have ht:=(u.bijective_tangent_iff (0:G.pt (.id R))).mpr h
 apply u.space.etale_iff_tangent.mpr
 intro K _ f x
 rw [u.bijective_tangent_iff]
 exact (u.bijective_tangent_iff _).mp (u.space.bijective_tangent_map ht f rfl)
end NatHom
lemma nsmul_etale (G:GS R) [G.IsSmooth] (n:ℕ) (h:IsUnit (n:R)):
  Etale (n•𝟙 G).scheme.left:=by
 rw [NatHom.etale_iff_lie,nsmul_lie,id_lie, ← Nat.cast_smul_eq_nsmul R]
 exact h.smul_bijective
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f:R →+* S} {g:R →+* T} {k:R →+* U} {G H G' H':GS R}
namespace Biext
open FrameGrid.Triv
def trivial (G H:GS R):Biext G H where
 obj f:=FrameGrid.trivial _ (G.pt f) (H.pt f)
 map i h e:=⟨G.map i h e.x,H.map i h e.y,Units.map i.toMonoidHom e.z⟩
 fst_map _ _ _:=rfl
 snd_map _ _ _:=rfl
 map_h i h _ _ _:=E.ext ((G.map i h).map_add ..) rfl (map_mul ..)
 map_v i h _ _ _:=E.ext rfl ((H.map i h).map_add ..) (map_mul ..)
 line:=1
 frame {S} _ _:=
  let u:=LineMod.Frame.oneEquiv S
  { toFun:=fun e => ⟨(e.x,e.y),u e.z⟩
    invFun:=fun x => ⟨x.point.1,x.point.2,u.symm x.frame⟩
    left_inv:=fun _ => E.ext rfl rfl (u.symm_apply_apply _)
    right_inv:=fun x => congrArg (LineBundle.TotalRaw.mk x.point) (u.apply_symm_apply _) }
 point_frame _:=rfl
 frame_smul r e:=congrArg (LineBundle.TotalRaw.mk _) (mul_smul r e.z LineMod.Frame.o)
 frame_map i h e:=by
  refine congrArg (LineBundle.TotalRaw.mk _) (LineMod.Frame.ext ?_)
  change (LineMod.Frame.oneEquiv _ (Units.map _ e.z)).val =
   i (LineMod.Frame.oneEquiv _ e.z).val
  simp
end Biext
variable {K L L':Type} [Field K] [Field L] [Field L']
variable {A B C:AV K}
namespace Biext
def Universal (P:Biext A.toGS B.toGS):Prop:=
 ∀ {L:Type} [Field L] (i:K →+* L) {C D:AV L}
  (Q:Biext C.toGS D.toGS) (f:(A.bc i).Hom C),
  ∃! g:D.Hom (B.bc i),(P.bc i).IsAdjoint Q f g
def IsDuality (P:Biext A.toGS B.toGS):Prop:=
 P.Universal∧P.flip.Universal
end Biext
namespace AV
open Classical in
def chosenDual (A:AV K):Σ B:AV K,Biext A.toGS B.toGS:=
 if h : ∃ P:Σ B:AV K,Biext A.toGS B.toGS,P.2.IsDuality then
  h.choose
 else ⟨A,Biext.trivial _ _⟩
def dual (A:AV K):AV K:=(chosenDual A).1
def poincare (A:AV K):Biext A.toGS A.dual.toGS:=(chosenDual A).2
end AV
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
namespace Biext
variable {R:Type} [CommRing R] {G H:GS R}
abbrev diagonal (P:Biext G H) (f:G ⟶ H):LineBundle G.space:=
 P.line.pull (Sch.prodLift (𝟙 _) f.space)
end Biext
namespace AV
variable {K:Type} [Field K] {A:AV K}
structure IsPolarization (f:A.Hom A.dual):Prop where
 symmetric:A.poincare.IsAdjoint A.poincare.flip f f
 ample:(A.poincare.diagonal f).IsAmpleClosed
end AV
end CurveBSD.BSD.Common
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.BSD.BinSum
open CurveBSD
open CategoryTheory CategoryTheory Category Limits Preadditive
open CategoryTheory.Subobject CategoryTheory.Subobject
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {A B X Y Z:C} (s:BinSum A B) (t:BinSum X Y)
variable (U:Subobject A) (V:Subobject B)
variable {U':Subobject X} {V':Subobject Y} {W:Subobject Z}
def subobj:Subobject s.pt:=U.push s.inl⊔V.push s.inr
lemma mapsTo_inl:MapsTo s.inl U (s.subobj U V):=le_sup_left
lemma mapsTo_inr:MapsTo s.inr V (s.subobj U V):=le_sup_right
variable {U V} in
lemma mapsTo_subobj_left {f:s.pt ⟶ Z}:
  MapsTo f (s.subobj U V) W ↔ MapsTo (s.inl ≫ f) U W∧MapsTo (s.inr ≫ f) V W:=by
 rw [subobj,MapsTo.sup_left_iff,MapsTo.comp_push,MapsTo.comp_push]
lemma mapsTo_fst:MapsTo s.fst (s.subobj U V) U:=by
 rw [mapsTo_subobj_left,s.inl_fst,s.inr_fst]
 exact ⟨MapsTo.id _,MapsTo.zero _ _⟩
lemma mapsTo_snd:MapsTo s.snd (s.subobj U V) V:=by
 rw [mapsTo_subobj_left,s.inl_snd,s.inr_snd]
 exact ⟨MapsTo.zero _ _,MapsTo.id _⟩
section MapsTo
variable {U V}
lemma mapsTo_subobj_right {f:Z ⟶ s.pt}:
  MapsTo f W (s.subobj U V) ↔ MapsTo (f ≫ s.fst) W U∧MapsTo (f ≫ s.snd) W V:=by
 refine ⟨fun h => ⟨h.comp (s.mapsTo_fst ..),h.comp (s.mapsTo_snd ..)⟩, ?_⟩
 rintro ⟨h,k⟩
 rw [← s.lift_fst_snd f]
 exact (h.comp (s.mapsTo_inl ..)).add (k.comp (s.mapsTo_inr ..))
end MapsTo
lemma subobj_eq_pull:
  s.subobj U V=U.pull s.fst⊓V.pull s.snd:=by
 apply eq_of_forall_le_iff
 intro W
 rw [← MapsTo.id_iff,mapsTo_subobj_right,id_comp,id_comp,le_inf_iff,
  mapsTo_iff_le_pull,mapsTo_iff_le_pull]
@[simp]
lemma subobj_top:s.subobj ⊤ ⊤=⊤:=by simp [subobj_eq_pull]
@[simp]
lemma subobj_bot:s.subobj ⊥ ⊥=⊥:=by simp [subobj]
lemma push_fst:(s.subobj U V).push s.fst=U:=by
 simp [subobj,push_sup, ← push_comp]
lemma push_snd:(s.subobj U V).push s.snd=V:=by
 simp [subobj,push_sup, ← push_comp]
lemma pull_inl:(s.subobj U V).pull s.inl=U:=by
 simp [subobj_eq_pull,pull_inf, ← pull_comp]
@[simp]
lemma subobj_le {U U':Subobject A} {V V':Subobject B}:
  s.subobj U V ≤ s.subobj U' V' ↔ U ≤ U' ∧ V ≤ V' := by
 rw [subobj_eq_pull s U',le_inf_iff, ← push_le_iff_le_pull, ← push_le_iff_le_pull,
  push_fst,push_snd]
@[simp]
lemma subobj_inj {U U':Subobject A} {V V':Subobject B}:
  s.subobj U V=s.subobj U' V' ↔ U=U'∧V=V':=by
 rw [le_antisymm_iff,subobj_le,subobj_le,and_and_and_comm, ← le_antisymm_iff,
  ← le_antisymm_iff]
abbrev subSum:BinSum (U:C) (V:C) where
 pt:=s.subobj U V
 fst:=(s.mapsTo_fst ..).restrict
 snd:=(s.mapsTo_snd ..).restrict
 inl:=(s.mapsTo_inl ..).restrict
 inr:=(s.mapsTo_inr ..).restrict
 inl_fst:=by rw [← cancel_mono U.arrow]; simp
 inl_snd:=by rw [← cancel_mono V.arrow]; simp
 inr_fst:=by rw [← cancel_mono U.arrow]; simp
 inr_snd:=by rw [← cancel_mono V.arrow]; simp
 total:=by
  rw [← cancel_mono (s.subobj U V).arrow]
  simp only [add_comp,assoc,MapsTo.restrict_arrow,MapsTo.restrict_arrow_assoc,id_comp]
  rw [← comp_add,s.total,comp_id]
abbrev quotSum:BinSum U.quot V.quot where
 pt:=(s.subobj U V).quot
 fst:=(s.mapsTo_fst ..).quot
 snd:=(s.mapsTo_snd ..).quot
 inl:=(s.mapsTo_inl ..).quot
 inr:=(s.mapsTo_inr ..).quot
 inl_fst:=by rw [← cancel_epi U.proj]; simp
 inl_snd:=by rw [← cancel_epi U.proj]; simp
 inr_fst:=by rw [← cancel_epi V.proj]; simp
 inr_snd:=by rw [← cancel_epi V.proj]; simp
 total:=by
  rw [← cancel_epi (s.subobj U V).proj]
  simp only [comp_add,MapsTo.proj_quot_assoc,MapsTo.proj_quot,comp_id]
  rw [← assoc, ← assoc s.snd, ← add_comp,s.total,id_comp]
section Naturality
variable {U V} {a:A ⟶ X} {b:B ⟶ X} {c:A ⟶ Y} {d:B ⟶ Y}
 (ha:MapsTo a U U') (hb:MapsTo b V U') (hc:MapsTo c U V') (hd:MapsTo d V V')
end Naturality
end CurveBSD.BSD.BinSum
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2.Primary
open SharedCat
variable {C:Type*} [Category* C] [Abelian C] [Length C] {X Y:C}
lemma len_bin (p:BinSum X Y):len p.pt=len X+len Y:=
 (len_iso (p.iso (.std _ _))).trans (len_biprod X Y)
lemma size_bin (p:BinSum X Y) (u:Subobject X) (v:Subobject Y):
  size (p.subobj u v)=size u+size v:=
 len_bin (p.subSum u v)
omit [Length C]
lemma inf_bin (p:BinSum X Y) (u u':Subobject X) (v v':Subobject Y):
  p.subobj u v⊓p.subobj u' v'=p.subobj (u⊓u') (v⊓v'):=by
 simp only [BinSum.subobj_eq_pull,Subobject.pull_inf]
 exact inf_inf_inf_comm ..
end BSD.P2.Primary
end CurveBSD
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open Filter Real CategoryTheory CategoryTheory
open scoped Topology
namespace BSD.P2
open H
variable {A:Arith}
def H.Depth.leak (d:Depth A) {X Y:A.C} (f:X ⟶ Y) (S:Cut X):ℝ:=
 deg (((sat S).push (f ≫ d.π _)):A.C)
class Tape.Detection [Shifts A] (T:Tape A):Prop where
 sense (F:Level) (v:Place F) (g:F.G)
   {s w δ:ℝ} (hs:0<s) (hw:0<w)
   (hδ:0<δ∨δ=0 ∧ ∃ z,v=Place.finite z)
   {x:ℝ} {B:ℕ → FreqBox} (thin:ThinBox x B):
  Tendsto (fun n =>
   (A.shiftAt F (g⁻¹•v) (exp x*s)).leak
    (T.eval w ((B n).pulse F g))
    (T.cut w (s•(Cell.place F v).pole+δ•Pole.H))
   / (B n).μ)
   atTop (𝓝 0)
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.SharedCat.Regular
variable {E C D:Type*} [Category* E] [Category* C] [Category* D]
def Continuous (J:E ⥤ C) (F:E ⥤ D):Prop:=
 ∀ ⦃A B⦄ (a:A ⟶ B),Epi (J.map a) → At F a
namespace Extend
variable {J:E ⥤ C} {F:E ⥤ D} {X:C} {Z:D}
def Compat (F:E ⥤ D) {A} (p:J.obj A ⟶ X) (k:F.obj A ⟶ Z):Prop:=
 ∀ ⦃S⦄ (a b:S ⟶ A),J.map a ≫ p=J.map b ≫ p → F.map a ≫ k=F.map b ≫ k
structure Coc (J:E ⥤ C) (F:E ⥤ D) (X:C) (Z:D) where
 leg : ∀ ⦃A⦄,(J.obj A ⟶ X) → (F.obj A ⟶ Z)
 w : ∀ ⦃A B⦄ (a:A ⟶ B) (p:J.obj B ⟶ X),
  F.map a ≫ leg p=leg (J.map a ≫ p)
lemma Coc.compat (u:Coc J F X Z) {A} (p:J.obj A ⟶ X):
  Compat F p (u.leg p):=fun _ _ _ e => by rw [u.w,u.w,e]
variable [LocalEpi C] [Basis J]
private lemma leg_aux (hF:Continuous J F)
  {A} {p:J.obj A ⟶ X} [Epi p] {k:F.obj A ⟶ Z} (hk:Compat F p k)
  {B} (q:J.obj B ⟶ X):
  ∃ l:F.obj B ⟶ Z, ∀ ⦃T⦄ (a:T ⟶ A) (b:T ⟶ B),
   J.map a ≫ p=J.map b ≫ q → F.map a ≫ k=F.map b ≫ l:=by
 obtain ⟨_,a,b,hb,e⟩:=square p q
 obtain ⟨l,el⟩:=(hF b hb).desc (F.map a ≫ k) (by
  intro _ i j w
  rw [← F.map_comp_assoc, ← F.map_comp_assoc]
  apply hk
  rw [J.map_comp_assoc,J.map_comp_assoc,e, ← J.map_comp_assoc,w,J.map_comp_assoc])
 refine ⟨l,fun _ c d w => ?_⟩
 obtain ⟨_,i,j,hj,e'⟩:=square (J.map b) (J.map d)
 have eq:i ≫ b=j ≫ d:=Basis.inj (J:=J) (by rw [J.map_comp,e',J.map_comp])
 have:=(hF _ hj).epi
 rw [← cancel_epi (F.map j), ← F.map_comp_assoc, ← F.map_comp_assoc, ← eq,
  F.map_comp_assoc _ b,el, ← F.map_comp_assoc]
 apply hk
 rw [J.map_comp_assoc,J.map_comp_assoc,e,w, ← Category.assoc, ← e',Category.assoc]
private lemma leg (hF:Continuous J F)
  {A} {p:J.obj A ⟶ X} [Epi p] {k:F.obj A ⟶ Z} (hk:Compat F p k):
  ∃ u:Coc J F X Z,u.leg p=k:=by
 choose l w using fun (B:E) (q:J.obj B ⟶ X) => leg_aux hF hk q
 have nat {B T} (c:T ⟶ B) (q:J.obj B ⟶ X):
   F.map c ≫ l _ q=l _ (J.map c ≫ q):=by
  obtain ⟨_,a,b,hb,e⟩:=square p (J.map c ≫ q)
  have:=(hF _ hb).epi
  rw [← cancel_epi (F.map b), ← w _ _ a b e, ← F.map_comp_assoc,
   w _ q a (b ≫ c) (by rw [J.map_comp_assoc,e])]
 refine ⟨⟨l,fun _ _ => nat⟩,?_⟩
 change l _ p=k
 simpa using (w _ p (𝟙 _) (𝟙 _) rfl).symm
private lemma epi_leg (hF:Continuous J F) {A} (p:J.obj A ⟶ X)
  (u:Coc J F X Z) (h:Epi (u.leg p))
  {B} (q:J.obj B ⟶ X) (hq:Epi q):Epi (u.leg q):=by
 obtain ⟨_,b,a,ha,e⟩:=square q p
 have:=(hF _ ha).epi
 exact epi_of_epi_fac (show F.map b ≫ u.leg q=F.map a ≫ u.leg p from by rw [u.w,e,u.w])
structure Col (J:E ⥤ C) (F:E ⥤ D) (X:C) where
 obj:D
 u:Coc J F X obj
 epi : ∀ ⦃A⦄ (p:J.obj A ⟶ X),Epi p → Epi (u.leg p)
 desc : ∀ ⦃Z⦄ (v:Coc J F X Z),
  ∃ l, ∀ ⦃A⦄ (p:J.obj A ⟶ X),u.leg p ≫ l=v.leg p
omit [LocalEpi C] in
private lemma compat (hF:Continuous J F) {A S} {p:J.obj A ⟶ X} (a b:S ⟶ A)
  (h:WPair p (J.map a) (J.map b)) (k:F.obj A ⟶ Z)
  (hk:F.map a ≫ k=F.map b ≫ k):Compat F p k:=by
 intro _ i j w
 obtain ⟨_,r,hr,l,e₁,e₂⟩:=h.lift _ _ w
 obtain ⟨_,s,hs,c,d,e₃,e₄⟩:=Basis.span r l
 have:=(hF c (by rw [← e₃]; infer_instance)).epi
 have ci:c ≫ i=d ≫ a:=Basis.inj (J:=J) (by
  rw [J.map_comp,J.map_comp, ← e₃, ← e₄,Category.assoc,e₁,Category.assoc])
 have cj:c ≫ j=d ≫ b:=Basis.inj (J:=J) (by
  rw [J.map_comp,J.map_comp, ← e₃, ← e₄,Category.assoc,e₂,Category.assoc])
 rw [← cancel_epi (F.map c), ← F.map_comp_assoc, ← F.map_comp_assoc,
  ci,cj,F.map_comp_assoc,F.map_comp_assoc,hk]
lemma exists_col [Abelian D] (hF:Continuous J F) (X:C):Nonempty (Col J F X):=by
 obtain ⟨_,p,hp⟩:=present J X
 obtain ⟨_,a,b,h⟩:=LocalEpi.pair p
 obtain ⟨_,r,hr,i,j,ei,ej⟩:=Basis.span a b
 have wh:=h.pre r
 rw [ei,ej] at wh
 obtain ⟨u,e⟩:=leg hF (compat hF i j wh _ (coequalizer.condition _ _))
 refine ⟨⟨_,u,fun _ => epi_leg hF p u (by rw [e]; infer_instance),?_⟩⟩
 intro Z v
 let t:=coequalizer.desc (v.leg p) (v.compat p i j wh.w)
 have et:u.leg p ≫ t=v.leg p:=by rw [e]; exact coequalizer.π_desc _ _
 refine ⟨t,fun _ q => ?_⟩
 obtain ⟨_,a,b,hb,w⟩:=square p q
 have:=(hF _ hb).epi
 rw [← cancel_epi (F.map b), ← Category.assoc,u.w,v.w, ← w,
  ← u.w, ← v.w,Category.assoc,et]
lemma Col.leg_desc (c:Col J F X) (hF:Continuous J F)
  {A} {p:J.obj A ⟶ X} [Epi p] {k:F.obj A ⟶ Z} (hk:Compat F p k):
  ∃ t,c.u.leg p ≫ t=k:=by
 obtain ⟨v,e⟩:=leg hF hk
 obtain ⟨t,w⟩:=c.desc v
 exact ⟨t,(w p).trans e⟩
end Extend
open Extend
lemma extend {E':Type*} [Category* E'] [LocalEpi C] [Abelian D]
  (J:E ⥤ C) [Basis J] (K:E' ⥤ D) (f:E ⥤ E') (hf:Continuous J (f ⋙ K)):
  ∃ F,Nonempty (Op J K f F):=by
 let c (X:C):=(exists_col hf X).some
 have map_aux (X Y:C) (g:X ⟶ Y):
   ∃ t, ∀ ⦃A⦄ (p:J.obj A ⟶ X),(c X).u.leg p ≫ t=(c Y).u.leg (p ≫ g):=
  (c X).desc ⟨fun _ p => (c Y).u.leg (p ≫ g),
   fun _ _ a p => by rw [(c Y).u.w,Category.assoc]⟩
 choose map w using map_aux
 let F:C ⥤ D:={
  obj X:=(c X).obj
  map g:=map _ _ g
  map_id X:=by
   obtain ⟨_,p,hp⟩:=present J X
   have:=(c X).epi p hp
   rw [← cancel_epi ((c X).u.leg p),w,Category.comp_id,Category.comp_id]
  map_comp {X} _ _ g h:=by
   obtain ⟨_,p,hp⟩:=present J X
   have:=(c X).epi p hp
   symm; rw [← cancel_epi ((c X).u.leg p), ← Category.assoc,w,w,w,Category.assoc]
 }
 refine ⟨F,⟨⟨Good.ofAt ?_,fun _ X p => (c X).u.leg p, ?_, ?_⟩⟩⟩
 · intro X Y g hg
   obtain ⟨_,p,hp⟩:=present J X
   have:=(c X).epi p hp
   have:=(c Y).epi (p ≫ g) inferInstance
   refine ⟨epi_of_epi_fac (w _ _ g p),?_⟩
   intro T k hk
   change (c X).obj ⟶ T at k
   have fl {B} (r:J.obj B ⟶ X):
     (c X).u.leg r=(c _).u.leg (𝟙 _) ≫ map _ _ r:=by rw [w,Category.id_comp]
   have comp:Compat (f ⋙ K) (p ≫ g) ((c X).u.leg p ≫ k):=by
    intro _ a b e
    have eq:map _ _ (J.map a ≫ p) ≫ k=map _ _ (J.map b ≫ p) ≫ k:=
     hk _ _ (by rw [Category.assoc,e,Category.assoc])
    rw [← Category.assoc, ← Category.assoc,(c X).u.w,(c X).u.w,
     fl,Category.assoc,eq, ← Category.assoc, ← fl]
   obtain ⟨t,e⟩:=(c Y).leg_desc hf comp
   refine ⟨t,show map _ _ g ≫ t=k from ?_⟩
   rw [← cancel_epi ((c X).u.leg p), ← Category.assoc,w,e]
 · intro A
   have hk:Compat (f ⋙ K) (𝟙 (J.obj A)) (𝟙 _):=by
    intro _ a b e
    rw [Basis.inj ((cancel_mono _).mp e)]
   obtain ⟨t,et⟩:=(c _).leg_desc hf hk
   have:=(c _).epi (𝟙 (J.obj A)) inferInstance
   change IsIso ((c _).u.leg (𝟙 (J.obj A)))
   exact ⟨⟨t,et,(cancel_epi _).mp (by rw [← Category.assoc,et,
    Category.id_comp,Category.comp_id])⟩⟩
 · intro _ _ X Y u v a g h
   constructor
   change (f ⋙ K).map a ≫ (c Y).u.leg v=(c X).u.leg u ≫ map _ _ g
   rw [(c Y).u.w,h.w,w]
open scoped CategoryTheory.Prod
lemma At.of_iso {F G:E ⥤ D} (e:F ≅ G) {A B} {a:A ⟶ B} (h:At F a):At G a:=by
 have:=h.epi
 refine ⟨epi_of_epi_fac (e.hom.naturality a).symm,?_⟩
 intro T k hk
 obtain ⟨l,w⟩:=h.desc (e.hom.app _ ≫ k) (fun _ i j eq => by
  rw [e.hom.naturality_assoc,e.hom.naturality_assoc,hk _ _ eq])
 exact ⟨e.inv.app _ ≫ l,by rw [e.inv.naturality_assoc,w,Iso.inv_hom_id_app_assoc]⟩
open CategoryTheory.Prod in
lemma joint {J:E ⥤ C} {F:E×E ⥤ D}
  (h₁ : ∀ B,Continuous J (sectL E B ⋙ F))
  (h₂ : ∀ A,Continuous J (sectR A E ⋙ F)):
  Continuous (J.prod J) F:=by
 rintro ⟨A,B⟩ ⟨A',B'⟩ ⟨a,b⟩ he
 obtain ⟨ha,hb⟩:=(epi_prod _).mp he
 have ea (Z:E):Epi (F.map (a ×ₘ 𝟙 Z)):=(h₁ Z a ha).epi
 have eb:Epi (F.map (𝟙 A' ×ₘ b)):=(h₂ A' b hb).epi
 have eq:F.map (a ×ₘ b)=F.map (a ×ₘ 𝟙 B) ≫ F.map (𝟙 A' ×ₘ b):=by
  rw [← F.map_comp]; congr 1; simp
 change At F (a ×ₘ b)
 refine ⟨by rw [eq]; infer_instance,?_⟩
 intro T k hk
 obtain ⟨l,w⟩:=(h₁ B a ha).desc k (fun _ i j e =>
  hk (i ×ₘ 𝟙 _) (j ×ₘ 𝟙 _) (Prod.hom_ext e rfl))
 change F.obj (A',B) ⟶ T at l
 change F.map (a ×ₘ 𝟙 B) ≫ l=k at w
 have nat {Z} (i:Z ⟶ B):
   F.map (a ×ₘ 𝟙 Z) ≫ F.map (𝟙 A' ×ₘ i) ≫ l=F.map (𝟙 A ×ₘ i) ≫ k:=by
  rw [← w, ← F.map_comp_assoc, ← F.map_comp_assoc]; simp
 obtain ⟨t,et⟩:=(h₂ A' b hb).desc l (by
  intro Z i j e
  change F.map (𝟙 A' ×ₘ i) ≫ l=F.map (𝟙 A' ×ₘ j) ≫ l
  rw [← cancel_epi (F.map (a ×ₘ 𝟙 Z)),nat,nat]
  exact hk _ _ (Prod.hom_ext rfl e))
 change F.obj (A',B') ⟶ T at t
 change F.map (𝟙 A' ×ₘ b) ≫ t=l at et
 exact ⟨t,by rw [eq,Category.assoc,et,w]⟩
open CategoryTheory.Prod BraidedCategory Functor in
lemma joint_tensor [MonoidalCategory E] [BraidedCategory E]
  {J:E ⥤ C} {K:E ⥤ D}
  (h : ∀ A,Continuous J (tensorRight A ⋙ K)):
  Continuous (J.prod J) (tensor E ⋙ K):=by
 apply joint
 · intro B _ _ a ha
   have e:tensorRight B ≅ sectL E B ⋙ tensor E:=
    NatIso.ofComponents (fun X => Iso.refl (X ⊗ B)) (by
     intro X Y g; change g ▷ B ≫ 𝟙 (Y ⊗ B)=𝟙 (X ⊗ B) ≫ (g ⊗ₘ 𝟙 B); simp [tensorHom_def])
   exact At.of_iso (isoWhiskerRight e K) (h B a ha)
 · intro A _ _ b hb
   have e:tensorLeft A ≅ sectR A E ⋙ tensor E:=
    NatIso.ofComponents (fun X => Iso.refl (A ⊗ X)) (by
     intro X Y g; change A ◁ g ≫ 𝟙 (A ⊗ Y)=𝟙 (A ⊗ X) ≫ (𝟙 A ⊗ₘ g); simp [tensorHom_def])
   exact At.of_iso (isoWhiskerRight ((tensorLeftIsoTensorRight A).symm ≪≫ e) K) (h A b hb)
lemma good_tensor [MonoidalCategory C] [BraidedCategory C]
  [Abelian C] [TensorRightExact C]:Good (tensor C):=by
 apply Good.ofAt
 intro _ _ f hf
 exact joint_tensor (J:=𝟭 C) (K:=𝟭 C)
  (fun A _ _ a ha => (Good.of_finite (F:=tensorRight A)).toAt a ha) f hf
lemma extend_tensor [Preadditive E] [HasFiniteLimits E]
  [MonoidalCategory E] [BraidedCategory E] [MonoidalPreadditive E]
  [Abelian C] (J:E ⥤ C) [Basis J] [J.Additive] [PreservesFiniteLimits J]
  (h:TensorCondition J):
  ∃ F,Nonempty (Op (J.prod J) J (tensor E) F):=by
 apply extend
 apply joint_tensor
 intro B _ _ a ha
 let s:ShortComplex E := .mk _ _ (kernel.condition a)
 have hs:(s.map J).ShortExact:={
  exact:=ShortComplex.exact_of_f_is_kernel _
   (isLimitForkMapOfIsLimit' J (kernel.condition a) (kernelIsKernel a))
  mono_f:=inferInstanceAs (Mono (J.map (kernel.ι a)))
  epi_g:=ha
 }
 exact At.of_cokernel (kernel.condition a) _ (h B s hs).gIsCokernel
variable [MonoidalCategory E]
structure Pairing (J:E ⥤ C) where
 F:C×C ⥤ C
 o:Op (J.prod J) J (tensor E) F
namespace Pairing
variable {J:E ⥤ C} (T:Pairing J) {A B:E} {X Y:C}
def pair (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y):
  J.obj (A ⊗ B) ⟶ T.F.obj (X,Y):=
 T.o.p (A:=(A,B)) (p ×ₘ q)
lemma epi (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y)
  (hp:Epi p) (hq:Epi q):Epi (T.pair p q):=
 T.o.epi (A:=(A,B)) (p ×ₘ q) ((epi_prod _).mpr ⟨hp,hq⟩)
lemma sq {p:J.obj A ⟶ X} {q:J.obj B ⟶ Y}
  {A' B' X' Y'} {p':J.obj A' ⟶ X'} {q':J.obj B' ⟶ Y'}
  {a b f g} (h:Sq J p p' a f) (k:Sq J q q' b g):
  Sq J (T.pair p q) (T.pair p' q') (a ⊗ₘ b) (T.F.map (f ×ₘ g)):=
 T.o.sq (A:=(A,B)) (B:=(A',B')) (u:=p ×ₘ q) (v:=p' ×ₘ q')
  (a:=a ×ₘ b) (g:=f ×ₘ g) ⟨Prod.hom_ext h.w k.w⟩
lemma pre_left {A'} (a:A' ⟶ A) (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y):
  T.pair (J.map a ≫ p) q=J.map (a ▷ B) ≫ T.pair p q:=by
 have h:Sq J (J.map a ≫ p) p a (𝟙 _):=⟨(Category.comp_id _).symm⟩
 have w:=(T.sq h (Sq.id q)).w
 rw [tensorHom_id, ← prod_id,T.F.map_id,Category.comp_id] at w
 exact w.symm
lemma post {X' Y'} (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y) (f:X ⟶ X') (g:Y ⟶ Y'):
  T.pair (p ≫ f) (q ≫ g)=T.pair p q ≫ T.F.map (f ×ₘ g):=
 T.o.post (A:=(A,B)) (p ×ₘ q) (f ×ₘ g)
variable [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E]
 [Abelian C] [J.Additive]
open Preadditive in
lemma add_left (p p':J.obj A ⟶ X) (q:J.obj B ⟶ Y):
  T.pair (p+p') q=T.pair p q+T.pair p' q:=by
 let r:J.obj (A ⨯ A) ⟶ X:=J.map prod.fst ≫ p+J.map prod.snd ≫ p'
 let i:A ⟶ A ⨯ A:=prod.lift (𝟙 _) 0
 let j:A ⟶ A ⨯ A:=prod.lift 0 (𝟙 _)
 have hi:J.map i ≫ r=p:=by
  unfold r i
  rw [comp_add, ← J.map_comp_assoc, ← J.map_comp_assoc,prod.lift_fst,prod.lift_snd]
  simp
 have hj:J.map j ≫ r=p':=by
  unfold r j
  rw [comp_add, ← J.map_comp_assoc, ← J.map_comp_assoc,prod.lift_fst,prod.lift_snd]
  simp
 rw [← hi, ← hj, ← add_comp, ← J.map_add,T.pre_left,
  MonoidalPreadditive.add_whiskerRight,J.map_add,add_comp,T.pre_left,T.pre_left]
open CategoryTheory.Prod Preadditive in
lemma right_exact [Basis J] (Y:C):PreservesFiniteColimits (sectL C Y ⋙ T.F):=by
 have inst:(sectL C Y ⋙ T.F).Additive:=by
  constructor
  intro X _ f g
  change T.F.map ((f+g) ×ₘ 𝟙 Y)=T.F.map (f ×ₘ 𝟙 Y)+T.F.map (g ×ₘ 𝟙 Y)
  obtain ⟨_,p,hp⟩:=present J X
  obtain ⟨_,q,hq⟩:=present J Y
  have:=T.epi p q hp hq
  rw [← cancel_epi (T.pair p q),comp_add, ← T.post, ← T.post, ← T.post,comp_add,T.add_left]
 exact Good.finite (show Good (sectL C Y ⋙ T.F) from
  (Good.id.prod' (Good.const Y)).comp T.o.good)
end Pairing
end BSD.SharedCat.Regular
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.SharedCat.Regular
open scoped CategoryTheory.Prod
namespace Op
variable {E C E' D:Type*} [Category* E] [Category* C] [Category* E'] [Category* D]
 {J:E ⥤ C} {K:E' ⥤ D} {f g:E ⥤ E'} {F G:C ⥤ D}
structure Transport (O:Op J K f F) (P:Op J K g G) (e : ∀ A,f.obj A ≅ g.obj A) where
 iso:F ≅ G
 hom : ∀ {A X} (p:J.obj A ⟶ X),
  Sq K (O.p p) (P.p p) (e A).hom (iso.hom.app X)
 inv : ∀ {A X} (p:J.obj A ⟶ X),
  Sq K (P.p p) (O.p p) (e A).inv (iso.inv.app X)
def transport [Basis J] [LocalEpi C] [Abelian D] (O:Op J K f F) (P:Op J K g G)
  (e : ∀ A,f.obj A ≅ g.obj A)
  (nat : ∀ {A B} (a:A ⟶ B),f.map a ≫ (e B).hom=(e A).hom ≫ g.map a):
  Transport O P e:=
 let i:=NatIso.ofComponents e nat
 ⟨O.liftIso P i,O.lift_sq P i.hom,P.lift_sq O i.inv⟩
end Op
variable {E C:Type*} [Category* E] [Category* C]
 [MonoidalCategory E] [Abelian C] {J:E ⥤ C} [Basis J]
namespace Pairing
variable (T:Pairing J)
def lu:=
 Op.transport (((Op.const J J (𝟙_ E)).prod' (Op.id J)).comp T.o) (Op.id J)
  (fun X => λ_ X) (by
   intro X Y a
   change (𝟙 (𝟙_ E) ⊗ₘ a) ≫ (λ_ Y).hom=(λ_ X).hom ≫ a
   rw [id_tensorHom,leftUnitor_naturality])
def ru:=
 Op.transport (((Op.id J).prod' (Op.const J J (𝟙_ E))).comp T.o) (Op.id J)
  (fun X => ρ_ X) (by
   intro X Y a
   change (a ⊗ₘ 𝟙 (𝟙_ E)) ≫ (ρ_ Y).hom=(ρ_ X).hom ≫ a
   rw [tensorHom_id,rightUnitor_naturality])
def ass:=
 let y:=Op.snd J (J.prod J)
 let x:=Op.fst J (J.prod J)
 let xy:=(x.prod' (y.comp (Op.fst J J))).comp T.o
 Op.transport
  ((xy.prod' (y.comp (Op.snd J J))).comp T.o)
  ((x.prod' (y.comp T.o)).comp T.o)
  (fun S => α_ S.1 S.2.1 S.2.2)
  (fun a => associator_naturality a.1 a.2.1 a.2.2)
def br [BraidedCategory E]:=
 Op.transport T.o (((Op.snd J J).prod' (Op.fst J J)).comp T.o)
  (fun S => β_ S.1 S.2)
  (fun a => BraidedCategory.braiding_naturality a.1 a.2)
abbrev raw:MonoidalCategoryStruct C where
 tensorObj X Y:=T.F.obj (X,Y)
 tensorHom f g:=T.F.map (f ×ₘ g)
 whiskerLeft X _ _ f:=T.F.map (𝟙 X ×ₘ f)
 whiskerRight f X:=T.F.map (f ×ₘ 𝟙 X)
 tensorUnit:=J.obj (𝟙_ E)
 associator X Y Z:=T.ass.iso.app (X,Y,Z)
 leftUnitor:=T.lu.iso.app
 rightUnitor:=T.ru.iso.app
section
variable {A B S:E} {X Y Z:C}
 (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y) (r:J.obj S ⟶ Z)
lemma sl:letI:=T.raw
  Sq J (T.pair (𝟙 _) p) p (λ_ A).hom (λ_ X).hom:=
 T.lu.hom p
lemma sr:letI:=T.raw
  Sq J (T.pair p (𝟙 _)) p (ρ_ A).hom (ρ_ X).hom:=
 T.ru.hom p
lemma sa:letI:=T.raw
  Sq J (T.pair (T.pair p q) r) (T.pair p (T.pair q r))
   (α_ A B S).hom (α_ X Y Z).hom:=
 T.ass.hom (A:=(A,B,S)) (p ×ₘ q ×ₘ r)
lemma sai:letI:=T.raw
  Sq J (T.pair p (T.pair q r)) (T.pair (T.pair p q) r)
   (α_ A B S).inv (α_ X Y Z).inv:=
 T.ass.inv (A:=(A,B,S)) (p ×ₘ q ×ₘ r)
end
abbrev monoidal:MonoidalCategory C:=
 letI:=T.raw
 MonoidalCategory.ofTensorHom
  (fun X Y => T.F.map_id (X,Y))
  (fun _ _ _ _ => rfl)
  (fun _ _ => rfl)
  (fun a b c d => (T.F.map_comp (a ×ₘ b) (c ×ₘ d)).symm)
  (fun a b c => T.ass.iso.hom.naturality (a ×ₘ b ×ₘ c))
  (fun a => T.lu.iso.hom.naturality a)
  (fun a => T.ru.iso.hom.naturality a)
  (by
   intro W X Y Z
   obtain ⟨_,p,hp⟩:=present J W
   obtain ⟨_,q,hq⟩:=present J X
   obtain ⟨_,r,hr⟩:=present J Y
   obtain ⟨_,s,hs⟩:=present J Z
   have left:=
    (T.sq (T.sa p q r) (Sq.id s)).comp
     ((T.sa p (T.pair q r) s).comp (T.sq (Sq.id p) (T.sa q r s)))
   have right:=(T.sa (T.pair p q) r s).comp (T.sa p q (T.pair r s))
   exact left.eq right (by rw [tensorHom_id,id_tensorHom,pentagon])
    (T.epi _ _ (T.epi _ _ (T.epi _ _ hp hq) hr) hs))
  (by
   intro X Y
   obtain ⟨_,p,hp⟩:=present J X
   obtain ⟨_,q,hq⟩:=present J Y
   exact ((T.sa p (𝟙 _) q).comp (T.sq (Sq.id p) (T.sl q))).eq
    (T.sq (T.sr p) (Sq.id q))
    (by rw [tensorHom_id,id_tensorHom,triangle])
    (T.epi _ _ (T.epi _ _ hp (by infer_instance)) hq))
lemma sqL {A B S:E} {X Y Z:C}
  (p:J.obj A ⟶ X) {q:J.obj B ⟶ Y} {r:J.obj S ⟶ Z}
  {a f} (h:Sq J q r a f):
  letI:=T.monoidal
  Sq J (T.pair p q) (T.pair p r) (A ◁ a) (X ◁ f):=by
 have e:=T.sq (Sq.id p) h
 rw [id_tensorHom] at e
 exact e
lemma sqR {A B S:E} {X Y Z:C}
  {p:J.obj A ⟶ X} {q:J.obj B ⟶ Y} {a f} (h:Sq J p q a f)
  (r:J.obj S ⟶ Z):
  letI:=T.monoidal
  Sq J (T.pair p r) (T.pair q r) (a ▷ S) (f ▷ Z):=by
 have e:=T.sq h (Sq.id r)
 rw [tensorHom_id] at e
 exact e
variable [SymmetricCategory E]
def swap (X Y:C):letI:=T.monoidal
  X ⊗ Y ≅ Y ⊗ X:=
 T.br.iso.app (X,Y)
lemma sb {A B:E} {X Y:C} (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y):
  Sq J (T.pair p q) (T.pair q p) (β_ A B).hom (T.swap X Y).hom:=
 T.br.hom (A:=(A,B)) (p ×ₘ q)
open BraidedCategory SymmetricCategory in
abbrev symmetric:letI:=T.monoidal; SymmetricCategory C:=
 letI:=T.monoidal
 { braiding:=T.swap
   braiding_naturality_right X _ _ f:=T.br.iso.hom.naturality (𝟙 X ×ₘ f)
   braiding_naturality_left f X:=T.br.iso.hom.naturality (f ×ₘ 𝟙 X)
   hexagon_forward X Y Z:=by
    obtain ⟨_,p,hp⟩:=present J X
    obtain ⟨_,q,hq⟩:=present J Y
    obtain ⟨_,r,hr⟩:=present J Z
    have left:=(T.sa p q r).comp ((T.sb p (T.pair q r)).comp (T.sa q r p))
    have right:=(T.sqR (T.sb p q) r).comp
     ((T.sa q p r).comp (T.sqL q (T.sb p r)))
    exact left.eq right (hexagon_forward _ _ _) (T.epi _ _ (T.epi _ _ hp hq) hr)
   hexagon_reverse X Y Z:=by
    obtain ⟨_,p,hp⟩:=present J X
    obtain ⟨_,q,hq⟩:=present J Y
    obtain ⟨_,r,hr⟩:=present J Z
    have left:=(T.sai p q r).comp ((T.sb (T.pair p q) r).comp (T.sai r p q))
    have right:=(T.sqL p (T.sb q r)).comp
     ((T.sai p r q).comp (T.sqR (T.sb p r) q))
    exact left.eq right (hexagon_reverse _ _ _) (T.epi _ _ hp (T.epi _ _ hq hr))
   symmetry X Y:=by
    obtain ⟨_,p,hp⟩:=present J X
    obtain ⟨_,q,hq⟩:=present J Y
    exact ((T.sb p q).comp (T.sb q p)).eq (Sq.id _) (symmetry _ _) (T.epi _ _ hp hq) }
def mu (A B:E):letI:=T.monoidal; J.obj A ⊗ J.obj B ≅ J.obj (A ⊗ B):=
 (asIso (T.o.p (𝟙 ((J.prod J).obj (A,B))))).symm
omit [SymmetricCategory E] in
lemma smu (A B:E):
  Sq J (T.pair (𝟙 (J.obj A)) (𝟙 (J.obj B))) (𝟙 (J.obj (A ⊗ B))) (𝟙 _) (T.mu A B).hom:=by
 constructor
 rw [J.map_id,Category.id_comp]
 exact (T.mu A B).inv_hom_id.symm
omit [Abelian C] [Basis J] [MonoidalCategory E] [SymmetricCategory E] in
lemma sj (J:E ⥤ C) {A B} (a:A ⟶ B):Sq J (𝟙 _) (𝟙 _) a (J.map a):=
 ⟨by rw [Category.comp_id,Category.id_comp]⟩
omit [Abelian C] [Basis J] [SymmetricCategory E] in
lemma emu (A B:E):Epi (T.pair (𝟙 (J.obj A)) (𝟙 (J.obj B))):=
 T.epi _ _ (by infer_instance) (by infer_instance)
def core:letI:=T.monoidal; J.CoreMonoidal:=
 letI:=T.monoidal
 { εIso:=Iso.refl _
   μIso:=T.mu
   μIso_hom_natural_left {A B} a S:=
    ((T.sqR (sj J a) (𝟙 (J.obj S))).comp (T.smu B S)).eq
     ((T.smu A S).comp (sj J (a ▷ S))) (by simp) (T.emu _ _)
   μIso_hom_natural_right {A B} S a:=
    ((T.sqL (𝟙 (J.obj S)) (sj J a)).comp (T.smu S B)).eq
     ((T.smu S A).comp (sj J (S ◁ a))) (by simp) (T.emu _ _)
   associativity A B S:=
    ((T.sqR (T.smu A B) (𝟙 (J.obj S))).comp ((T.smu _ _).comp (sj J (α_ A B S).hom))).eq
     ((T.sa (𝟙 (J.obj A)) (𝟙 (J.obj B)) (𝟙 (J.obj S))).comp
      ((T.sqL (𝟙 (J.obj A)) (T.smu B S)).comp (T.smu _ _)))
     (by simp)
     (T.epi _ _ (T.emu _ _) (by infer_instance))
   left_unitality A:=
    (T.sl (𝟙 (J.obj A))).eq
     ((T.sqR (Sq.id (𝟙 (J.obj (𝟙_ E)))) (𝟙 (J.obj A))).comp ((T.smu _ _).comp (sj J (λ_ A).hom)))
     (by simp) (T.emu _ _)
   right_unitality A:=
    (T.sr (𝟙 (J.obj A))).eq
     ((T.sqL (𝟙 (J.obj A)) (Sq.id (𝟙 (J.obj (𝟙_ E))))).comp ((T.smu _ _).comp (sj J (ρ_ A).hom)))
     (by simp) (T.emu _ _) }
abbrev braided:
  letI:=T.monoidal
  letI:=T.symmetric
  J.Braided:=
 letI:=T.monoidal
 letI:=T.symmetric
 letI:=T.core.toMonoidal
 ⟨fun A B => ((T.smu A B).comp (sj J (β_ A B).hom)).eq
  ((T.sb (𝟙 (J.obj A)) (𝟙 (J.obj B))).comp (T.smu B A)) (by simp) (T.emu _ _)⟩
lemma rightExact [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E] [J.Additive]:
  letI:=T.monoidal; TensorRightExact C:=
 letI:=T.monoidal
 letI:=T.symmetric
 have r (X:C):PreservesFiniteColimits (tensorRight X):=T.right_exact X
 ⟨fun X => preservesFiniteColimits_of_natIso
  (BraidedCategory.tensorLeftIsoTensorRight X).symm,r⟩
def extn [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E] [J.Additive]:
  Extension J:=
 @Extension.mk _ _ _ _ _ _ J T.monoidal T.symmetric T.rightExact T.braided
end Pairing
lemma make_extension [Preadditive E] [HasFiniteLimits E]
  [SymmetricCategory E] [MonoidalPreadditive E]
  (J:E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]
  (hs:Spans J) (ht:TensorCondition J):
  Nonempty (Extension J):=by
 have:=hs.basis
 obtain ⟨F,⟨O⟩⟩:=extend_tensor J ht
 exact ⟨(Pairing.mk F O).extn⟩
end BSD.SharedCat.Regular
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.SharedCat.Regular
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod
variable {E C D:Type*} [Category* E] [Category* C] [Category* D]
 [MonoidalCategory E] [SymmetricCategory E]
 [Abelian C] [Abelian D] [MonoidalCategory D] [SymmetricCategory D]
 [TensorRightExact D]
structure Agreement (J:E ⥤ C) (K:E ⥤ D) (F:C ⥤ D) where
 iso : ∀ A,K.obj A ≅ F.obj (J.obj A)
 nat : ∀ {A B} (a:A ⟶ B),
  K.map a ≫ (iso B).hom=(iso A).hom ≫ F.map (J.map a)
structure Plus (J:E ⥤ C) (K:E ⥤ D) [K.Braided]
  (F:C ⥤ D) (e:Agreement J K F) extends Extension J where
 [braidedF:F.Braided]
 unit:
  ε F ≫ F.map (ε J)=ε K ≫ (e.iso _).hom
 mul (A B:E):
  ((e.iso A).hom ⊗ₘ (e.iso B).hom) ≫ μ F _ _ ≫ F.map (μ J A B) =
   μ K A B ≫ (e.iso _).hom
namespace Pairing
def canon:Op ((𝟭 D).prod (𝟭 D)) (𝟭 D) (tensor D) (tensor D) where
 good:=good_tensor
 p _ _ p:=(tensor D).map p
 unit A:=by
  change IsIso ((tensor D).map (𝟙 A))
  infer_instance
 sq A B X Y u v a g h:=by
  have w:a ≫ v=u ≫ g:=h.w
  exact ⟨show (tensor D).map a ≫ _=_ from by
   rw [← Functor.map_comp,w]; exact (tensor D).map_comp u g⟩
variable {J:E ⥤ C} [Basis J] (T:Pairing J)
  {K:E ⥤ D} [K.Braided] {F:C ⥤ D}
def mulTrans (O:Op J (𝟭 D) K F):=
 let L:=((Op.fst J J).comp O).prod' ((Op.snd J J).comp O)
 Op.transport (L.comp canon) (T.o.comp O)
  (fun S => Functor.Monoidal.μIso K S.1 S.2)
  (fun a => μ_natural K a.1 a.2)
variable (O:Op J (𝟭 D) K F)
structure SqD {A B X Y:D} (p:A ⟶ X) (q:B ⟶ Y) (a:A ⟶ B) (f:X ⟶ Y):Prop where
 w:a ≫ q=p ≫ f
namespace SqD
variable {A B S X Y Z:D} {p:A ⟶ X} {q:B ⟶ Y}
omit [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [TensorRightExact D] in
lemma comp {r:S ⟶ Z} {a b f g} (h:SqD p q a f) (k:SqD q r b g):
  SqD p r (a ≫ b) (f ≫ g):=
 ⟨by rw [Category.assoc,k.w, ← Category.assoc,h.w,Category.assoc]⟩
omit [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [TensorRightExact D] in
lemma eq {a b f g} (h:SqD p q a f) (k:SqD p q b g) (e:a=b) [Epi p]:f=g:=
 (cancel_epi p).mp (by rw [← h.w, ← k.w,e])
omit [Abelian D] [TensorRightExact D]
section
omit [SymmetricCategory D]
lemma left (r:S ⟶ Z) {a f} (h:SqD p q a f):
  SqD (r ⊗ₘ p) (r ⊗ₘ q) (S ◁ a) (Z ◁ f):=
 ⟨by rw [← id_tensorHom, ← id_tensorHom,
  tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h.w,Category.id_comp,Category.comp_id]⟩
lemma right {a f} (h:SqD p q a f) (r:S ⟶ Z):
  SqD (p ⊗ₘ r) (q ⊗ₘ r) (a ▷ S) (f ▷ Z):=
 ⟨by rw [← tensorHom_id, ← tensorHom_id,
  tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h.w,Category.id_comp,Category.comp_id]⟩
variable (p q)
lemma associator (r:S ⟶ Z):
  SqD ((p ⊗ₘ q) ⊗ₘ r) (p ⊗ₘ q ⊗ₘ r) (α_ A B S).hom (α_ X Y Z).hom:=
 ⟨(associator_naturality p q r).symm⟩
lemma lu:
  SqD (𝟙 (𝟙_ D) ⊗ₘ p) p (λ_ A).hom (λ_ X).hom:=
 ⟨by rw [id_tensorHom,leftUnitor_naturality]⟩
lemma ru:
  SqD (p ⊗ₘ 𝟙 (𝟙_ D)) p (ρ_ A).hom (ρ_ X).hom:=
 ⟨by rw [tensorHom_id,rightUnitor_naturality]⟩
end
variable (p q)
lemma braiding:SqD (p ⊗ₘ q) (q ⊗ₘ p) (β_ A B).hom (β_ X Y).hom:=
 ⟨(BraidedCategory.braiding_naturality p q).symm⟩
end SqD
variable {A B:E} {X Y:C}
def compLeg (p:J.obj A ⟶ X):K.obj A ⟶ F.obj X:=O.p p
def liftedMul (X Y:C):
  letI:=T.monoidal; F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y):=
 (T.mulTrans O).iso.app (X,Y)
def liftedUnit:
  letI:=T.monoidal; 𝟙_ D ≅ F.obj (𝟙_ C):=
 have:IsIso (compLeg O (𝟙 (J.obj (𝟙_ E)))):=O.unit _
 Functor.Monoidal.εIso K ≪≫ (asIso (compLeg O (𝟙 (J.obj (𝟙_ E)))))
lemma lifted_mul (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y):
  SqD (compLeg O p ⊗ₘ compLeg O q) (compLeg O (T.pair p q))
   (μ K A B) (T.liftedMul O X Y).hom:=
 ⟨((T.mulTrans O).hom (A:=(A,B)) (p ×ₘ q)).w⟩
omit [Abelian D] [TensorRightExact D] in
lemma lifted_unit:
  SqD (𝟙 _) (compLeg O (𝟙 _)) (ε K) (T.liftedUnit O).hom:=
 ⟨by rw [Category.id_comp]; rfl⟩
section
omit [MonoidalCategory E] [SymmetricCategory E] [Abelian C] [Abelian D]
 [MonoidalCategory D] [SymmetricCategory D] [TensorRightExact D] [Basis J] [K.Braided]
instance epi_leg (p:J.obj A ⟶ X) [Epi p]:Epi (compLeg O p):=
 O.epi p inferInstance
lemma lifted_sq {p:J.obj A ⟶ X} {q:J.obj B ⟶ Y} {a f} (h:Sq J p q a f):
  SqD (compLeg O p) (compLeg O q) (K.map a) (F.map f):=
 ⟨(O.sq h).w⟩
end
lemma lifted_nat {Z W} (f:X ⟶ Z) (g:Y ⟶ W):
  letI:=T.monoidal
  (F.map f ⊗ₘ F.map g) ≫ (T.liftedMul O Z W).hom =
   (T.liftedMul O X Y).hom ≫ F.map (f ⊗ₘ g):=
 (T.mulTrans O).iso.hom.naturality (f ×ₘ g)
def lifted_core:letI:=T.monoidal; F.CoreMonoidal:=
 letI:=T.monoidal
 { μIso:=T.liftedMul O
   εIso:=T.liftedUnit O
   μIso_hom_natural_left f X:=by
    have e:=T.lifted_nat O f (𝟙 X)
    rw [F.map_id,tensorHom_id,tensorHom_id] at e
    exact e
   μIso_hom_natural_right X f:=by
    have e:=T.lifted_nat O (𝟙 X) f
    rw [F.map_id,id_tensorHom,id_tensorHom] at e
    exact e
   associativity X Y Z:=by
    obtain ⟨_,p,hp⟩:=present J X
    obtain ⟨_,q,hq⟩:=present J Y
    obtain ⟨_,r,hr⟩:=present J Z
    have left:=
     ((T.lifted_mul O p q).right (compLeg O r)).comp
      ((T.lifted_mul O _ r).comp (lifted_sq O (T.sa p q r)))
    have right:=(SqD.associator (compLeg O p) (compLeg O q) (compLeg O r)).comp
     (((T.lifted_mul O q r).left _).comp (T.lifted_mul O p _))
    exact left.eq right (Functor.LaxMonoidal.associativity K _ _ _)
   left_unitality X:=by
    obtain ⟨_,p,hp⟩:=present J X
    exact (SqD.lu (compLeg O p)).eq
     (((T.lifted_unit O).right _).comp
      ((T.lifted_mul O _ p).comp (lifted_sq O (T.sl p))))
     (left_unitality K _)
   right_unitality X:=by
    obtain ⟨_,p,hp⟩:=present J X
    exact (SqD.ru (compLeg O p)).eq
     (((T.lifted_unit O).left _).comp
      ((T.lifted_mul O p _).comp (lifted_sq O (T.sr p))))
     (right_unitality K _) }
abbrev lifted_braided:
  letI:=T.monoidal
  letI:=T.symmetric
  F.Braided:=
 letI:=T.monoidal
 letI:=T.symmetric
 letI:=(T.lifted_core O).toMonoidal
 ⟨fun X Y => by
  obtain ⟨_,p,hp⟩:=present J X
  obtain ⟨_,q,hq⟩:=present J Y
  exact ((T.lifted_mul O p q).comp (lifted_sq O (T.sb p q))).eq
   ((SqD.braiding _ _).comp (T.lifted_mul O q p)) (Functor.LaxBraided.braided _ _)⟩
lemma lifted_agree_mul (A B:E):
  letI:=T.monoidal
  (compLeg O (𝟙 _) ⊗ₘ compLeg O (𝟙 _)) ≫
   (T.liftedMul O (J.obj A) (J.obj B)).hom ≫ F.map (T.mu A B).hom =
  μ K A B ≫ compLeg O (𝟙 _):=by
 have h:=((T.lifted_mul O _ _).comp (lifted_sq O (T.smu A B))).w.symm
 rw [K.map_id,Category.comp_id] at h
 exact h
def agree (hF:Good F) (e:Agreement J K F):Op J (𝟭 D) K F where
 good:=hF
 p A _ p:=(e.iso A).hom ≫ F.map p
 unit A:=by
  change IsIso ((e.iso A).hom ≫ F.map (𝟙 _))
  infer_instance
 sq A B _ _ p q a f h:=by
  constructor
  change K.map a ≫ (e.iso B).hom ≫ F.map q=((e.iso A).hom ≫ F.map p) ≫ F.map f
  rw [← Category.assoc,e.nat,Category.assoc, ← F.map_comp,h.w,F.map_comp,Category.assoc]
def plus [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E] [J.Additive]
  (hF:Good F) (e:Agreement J K F):Plus J K F e:=
 let L:=agree hF e
 have hl (A:E):compLeg L (𝟙 _)=(e.iso A).hom:=by
  change (e.iso A).hom ≫ F.map (𝟙 _)=_
  rw [F.map_id,Category.comp_id]
 { toExtension:=T.extn
   braidedF:=T.lifted_braided L
   unit:=by
    change (ε K ≫ compLeg L (𝟙 _)) ≫ F.map (𝟙 _)=ε K ≫ (e.iso _).hom
    rw [hl,F.map_id,Category.comp_id]
   mul A B:=by
    rw [← hl, ← hl, ← hl]
    exact T.lifted_agree_mul L A B }
end Pairing
lemma lift_tensor [Preadditive E] [HasFiniteLimits E] [MonoidalPreadditive E]
  (J:E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]
  (K:E ⥤ D) [K.Braided]
  (F:C ⥤ D) [F.Additive] [PreservesFiniteColimits F] (e:Agreement J K F)
  (hs:Spans J) (ht:TensorCondition J):
  Nonempty (Plus J K F e):=by
 have:=hs.basis
 obtain ⟨T,⟨o⟩⟩:=extend_tensor J ht
 exact ⟨(Pairing.mk T o).plus Good.of_finite e⟩
end BSD.SharedCat.Regular
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.SharedCat.Regular
variable {E C:Type*} [Category* E] [Category* C]
 [Preadditive E] [HasFiniteLimits E]
 [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E]
 [Abelian C]
 (J:E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]
lemma exists_tensor (hs:Spans J) (ht:TensorCondition J):
  Nonempty (Extension J):=by
 exact make_extension J hs ht
end BSD.SharedCat.Regular
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.SlopeLaw
open MeasureTheory Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace
private abbrev Two:=WithLp 2 (ℝ×ℝ)
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance:SFinite (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
private lemma fiber {c r:ℝ} (hc:0<c) (hr:r≠0) {f:ℝ → ℝ≥0∞}
  (hf:Measurable f):
  ∫⁻ z,ENNReal.ofReal (c / ‖toLp 2 (r,z)‖ ^ 3)*f z =
   ENNReal.ofReal |r| * (ENNReal.ofReal (2*c / |r|^3) * ∫⁻ y,f (|r| * y) ∂law):=by
 have hnorm (y:ℝ) : ‖toLp 2 (r,|r| * y)‖ = |r| * root y:=by
  rw [prod_norm_eq_of_L2]
  change Real.sqrt (‖r‖^2 + ‖|r| * y‖^2)=_
  simp only [Real.norm_eq_abs,sq_abs,mul_pow]
  rw [← Real.sqrt_sq_eq_abs,root, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring
 rw [← Real.smul_map_volume_mul_left (abs_ne_zero.mpr hr),abs_abs,lintegral_smul_measure,
  lintegral_map (by fun_prop) (by fun_prop),smul_eq_mul]
 rw [law,lintegral_withDensity_eq_lintegral_mul _ d_meas (by fun_prop),
  ← lintegral_const_mul' (ENNReal.ofReal (2*c/|r|^3)) _ ENNReal.ofReal_ne_top]
 congr 1
 refine lintegral_congr fun y => ?_
 rw [hnorm,Pi.mul_apply, ← mul_assoc (ENNReal.ofReal (2*c / |r|^3)),
  ← ENNReal.ofReal_mul (by positivity)]
 simp [density]
 ring_nf
private lemma two_marg {F G:Two → ℝ≥0∞} (hF:Measurable F) (hG:Measurable G)
  (he : ∀ r:ℝ,r≠0 → ∫⁻ y,F (toLp 2 (r, |r| * y)) ∂law =
   ∫⁻ y,G (toLp 2 (r, |r| * y)) ∂law):
  ∫⁻ x,F x ∂Lam = ∫⁻ x,G x ∂Lam:=by
 obtain ⟨c,hc,h⟩:=Lam_density (E:=Two)
 have hd:Module.finrank ℝ Two+1=3:=by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq,Module.finrank_prod]; simp
 rw [hd] at h
 let D:=fun x:Two => ENNReal.ofReal (c / ‖x‖ ^ 3)
 have hD:Measurable D:=by fun_prop
 have exp (v:Two → ℝ≥0∞) (hv:Measurable v):
   ∫⁻ x,v x ∂Lam = ∫⁻ r:ℝ, ∫⁻ z:ℝ,D (toLp 2 (r,z))*v (toLp 2 (r,z)):=by
  rw [h,lintegral_withDensity_eq_lintegral_mul _ hD hv,
   ← (volume_preserving_toLp ℝ ℝ).lintegral_comp (hD.mul hv),Measure.volume_eq_prod,
   lintegral_prod]
  · rfl
  · exact (((hD.mul hv).comp (volume_preserving_toLp ℝ ℝ).measurable)).aemeasurable
 rw [exp F hF,exp G hG]
 refine lintegral_congr_ae ?_
 filter_upwards [show ∀ᵐ r:ℝ,r≠0 from by rw [ae_iff]; simp] with r hr
 unfold D
 rw [fiber hc hr (by fun_prop),fiber hc hr (by fun_prop),he r hr]
variable {e f:E}
private lemma projection (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef:⟪e,f⟫=0):
  MeasurePreserving (fun q => toLp 2 (⟪e,q⟫,⟪f,q⟫)) Lam Lam:=by
 let ι:Two →ₗᵢ[ℝ] E:={
  toFun x:=x.fst•e+x.snd•f
  map_add' x y:=by simp [add_smul]; abel
  map_smul' t x:=by simp [smul_add,mul_smul]
  norm_map' x:=by
   change ‖x.fst•e+x.snd•f‖ = _
   rw [prod_norm_eq_of_L2 x, ← Real.sqrt_sq (norm_nonneg _),norm_add_sq_real]
   simp [real_inner_smul_left,real_inner_smul_right,hef,norm_smul,he,hf] }
 have hm:(fun q => toLp 2 (⟪e,q⟫,⟪f,q⟫)) = ⇑(adj ι):=by
  funext q
  refine ext_inner_left ℝ fun x => ?_
  rw [inner_adj,prod_inner_apply]
  change ⟪x.fst,⟪e,q⟫⟫+⟪x.snd,⟪f,q⟫⟫=⟪x.fst•e+x.snd•f,q⟫
  simp [inner_add_left,real_inner_smul_left,mul_comm]
 rw [hm]
 exact mp_Lam ι
private lemma one (he : ‖e‖ = 1):
  MeasurePreserving (fun q => ⟪e,q⟫) Lam Lam:=by
 simp_rw [← adj_rayIso he]; exact mp_Lam _
private lemma pair_marg (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef:⟪e,f⟫=0)
  {F:ℝ → ℝ → ℝ≥0∞} (hF:Measurable (Function.uncurry F))
  {g:ℝ → ℝ≥0∞} (hg:Measurable g)
  (h : ∀ r,r≠0 → ∫⁻ y,F r (|r| * y) ∂law=g r):
  ∫⁻ q,F ⟪e,q⟫ ⟪f,q⟫ ∂Lam = ∫⁻ r,g r ∂Lam:=by
 rw [← (one he).lintegral_comp hg]
 have h₁:Measurable (fun x:Two => F x.fst x.snd):=
  hF.comp (volume_preserving_ofLp ℝ ℝ).measurable
 have h₂:Measurable (fun x:Two => g x.fst):=
  hg.comp (volume_preserving_ofLp ℝ ℝ).measurable.fst
 refine ((projection he hf hef).lintegral_comp h₁).trans (Eq.trans ?_
  ((projection he hf hef).lintegral_comp h₂).symm)
 refine two_marg h₁ h₂ fun r hr => ?_
 change ∫⁻ y,F r (|r| * y) ∂law = ∫⁻ _,g r ∂law
 rw [h r hr,lintegral_const,measure_univ,mul_one]
lemma mp (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef:⟪e,f⟫=0):
  MeasurePreserving (fun q => (⟪e,q⟫,⟪f,q⟫/|⟪e,q⟫|)) Lam (Lam.prod law):=by
 refine ⟨by fun_prop,(Measure.ext_iff_lintegral _).mpr fun φ hφ => ?_⟩
 rw [lintegral_map hφ (by fun_prop),lintegral_prod _ hφ.aemeasurable]
 refine pair_marg he hf hef (F:=fun r z => φ (r,z/|r|))
  (hφ.comp (by fun_prop)) hφ.lintegral_prod_right' fun r hr => ?_
 simp [mul_div_cancel_left₀ _ (abs_ne_zero.mpr hr)]
lemma horizontal_mp {e f:Axis} (hef:⟪(e:Base),(f:Base)⟫=0):
  MeasurePreserving (fun q => (horizontal e q,horizontal f q / |horizontal e q|)) Lam
   (Lam.prod law):=
 mp (e:=Base.plane e) (f:=Base.plane f) (by simp [e.2]) (by simp [f.2]) (by simpa)
end CurveBSD.BSD.H.SlopeLaw
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
open scoped ENNReal
namespace Count
structure Pair (I:ℕ → Type) where
 n:ℕ
 i:I n
 j:I n
variable {σ:Scale} {I A B:ℕ → Type}
def delta [∀ n,Sub (A n)] (x : ∀ n,I n → A n) (r:Pair I):A r.n:=
 x r.n r.i-x r.n r.j
lemma delta_add [∀ n,AddCommGroup (A n)] (x y : ∀ n,I n → A n) (r:Pair I):
  delta (x+y) r=delta x r+delta y r:= add_sub_add_comm ..

lemma delta_sub [∀ n,AddCommGroup (A n)] (x y : ∀ n,I n → A n) (r:Pair I):
  delta (x-y) r=delta x r-delta y r:=
 sub_sub_sub_comm ..
def pairs (σ:Scale) (I:ℕ → Type) [∀ n,Finite (I n)]:Filter (Pair I) where
 sets:={s | ∃ (B:ℕ → Type) (z : ∀ n,I n → B n),cost σ z=0 ∧
  ∀ᶠ n in σ.f, ∀ i j,z n i=z n j → (⟨n,i,j⟩:Pair I)∈s}
 univ_sets:=⟨_,_,cost_const σ I (fun _ => ()),by simp⟩
 sets_of_superset:=by
  rintro _ _ ⟨B,z,hz,h⟩ hs
  exact ⟨B,z,hz,h.mono fun _ hn i j h => hs (hn i j h)⟩
 inter_sets:=by
  rintro _ _ ⟨B,z,hz,h⟩ ⟨C,y,hy,h'⟩
  refine ⟨fun n => B n×C n,fun n i => (z n i,y n i), ?_, ?_⟩
  · exact le_antisymm ((cost_map₂_le σ z y fun _ => Prod.mk).trans
     (by rw [hz,hy,add_zero])) zero_le
  filter_upwards [h,h'] with n h h' i j e
  exact ⟨h i j (Prod.mk.inj e).1,h' i j (Prod.mk.inj e).2⟩
variable [∀ n,Finite (I n)]
lemma pairs_tendsto (σ:Scale) (I:ℕ → Type) [∀ n,Finite (I n)]:
  Tendsto Pair.n (pairs σ I) σ.f:=
 fun s h => ⟨_,_,cost_const σ I (fun _ => ()),
  Eventually.mono (show ∀ᶠ n in σ.f,n∈s from h) (fun _ hn _ _ _ => hn)⟩
lemma pairs_tag {x : ∀ n,I n → A n} (hx:cost σ x=0):
  ∀ᶠ r in pairs σ I,x r.n r.i=x r.n r.j:=
 ⟨_,x,hx,Eventually.of_forall fun _ _ _ => id⟩
lemma cost_le_of_fibers {x : ∀ n,I n → A n} {y : ∀ n,I n → B n}
  (h : ∀ᶠ n in σ.f, ∀ i j,y n i=y n j → x n i=x n j):
  cost σ x≤cost σ y:=by
 refine rate_mono (h.mono fun n hn => ?_)
 dsimp only
 rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
 have rep (a:Set.range (x n)):=a.2
 choose r hr using rep
 refine Nat.card_le_card_of_injective (fun a => ⟨y n (r a),r a,rfl⟩) ?_
 intro a b hab
 exact Subtype.ext ((hr a).symm.trans ((hn _ _ (congrArg Subtype.val hab)).trans (hr b)))
lemma cost_le_of_pairs {x : ∀ n,I n → A n} {y : ∀ n,I n → B n}
  (h : ∀ᶠ r in pairs σ I,y r.n r.i=y r.n r.j → x r.n r.i=x r.n r.j):
  cost σ x≤cost σ y:=by
 obtain ⟨C,z,hz,h⟩:=h
 refine le_trans (b:=cost σ (fun n i => (y n i,z n i))) (cost_le_of_fibers ?_)
  ((cost_map₂_le σ y z fun _ => Prod.mk).trans (by rw [hz,add_zero]))
 exact h.mono fun _ hn i j e => hn i j (Prod.mk.inj e).2 (Prod.mk.inj e).1
lemma cost_zero_iff_pairs (x : ∀ n,I n → A n):
  cost σ x=0 ↔ ∀ᶠ r in pairs σ I,x r.n r.i=x r.n r.j:=by
 refine ⟨pairs_tag, ?_⟩
 rintro ⟨C,z,hz,h⟩
 exact le_antisymm ((cost_le_of_fibers h).trans hz.le) zero_le
lemma cost_sub_zero_iff_pairs [∀ n,AddCommGroup (A n)] (x y : ∀ n,I n → A n):
  cost σ (x-y)=0 ↔ ∀ᶠ r in pairs σ I,delta x r=delta y r:=
 (cost_zero_iff_pairs _).trans (eventually_congr (Eventually.of_forall fun r => by
  rw [← sub_eq_zero]
  change delta (x-y) r=0 ↔ _
  rw [delta_sub,sub_eq_zero]))
lemma pairs_center {P:Pair I → Prop} (h : ∀ᶠ r in pairs σ I,P r):
  ∃ g : ∀ n,I n → I n,cost σ g=0 ∧
   ∀ᶠ n in σ.f, ∀ i,P ⟨n,i,g n i⟩:=by
 obtain ⟨C,z,hz,h⟩:=h
 choose r hr using show ∀ n (b:Set.range (z n)), ∃ i,z n i=b from fun n b => b.2
 refine ⟨fun n i => r n ⟨_,i,rfl⟩,le_antisymm ((cost_le_of_fibers ?_).trans hz.le) zero_le,
  h.mono fun n hn i => hn i _ (hr n ⟨_,i,rfl⟩).symm⟩
 exact Eventually.of_forall fun n _ _ e => congrArg (r n) (Subtype.ext e)
def center [∀ n,Sub (A n)] (g : ∀ n,I n → I n) (x : ∀ n,I n → A n):
  ∀ n,I n → A n:=
 fun n i => delta x ⟨n,i,g n i⟩
lemma cost_sub_center [∀ n,AddCommGroup (A n)]
  {g : ∀ n,I n → I n} (h:cost σ g=0) (x : ∀ n,I n → A n):
  cost σ (x-center g x)=0:=by
 change cost σ (x-(x-(fun n i => x n (g n i))))=0
 rw [sub_sub_cancel]
 exact le_antisymm ((cost_map_le σ g x).trans h.le) zero_le
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
namespace Eisenstein
open PowerSeries Pole Filter
abbrev A:=Qbar⟦X⟧
def poly:=Algebra.adjoin Qbar ({X}:Set A)
def ring (b:A):=Algebra.adjoin Qbar ({X,b}:Set A)
variable {b f g:A} {F:Level} {n:ℕ} {p q:Pole}
def Bound (b:A) (F:Level) (n:ℕ) (p:Pole) (f:A):Prop:=
 ∀ i j:ℕ,
  let a:=coeff n (X^i*b^j*f)
  a∈F.toIntermediateField∧p.Fits a
lemma cost (hf:f∈ring b) : ∀ᶠ F:Level in atTop,
  ∃ p:Pole,p.IsPin∧0≤p ∧ ∀ n q g,Bound b F n q g →
   Bound b F n (p+q) (f*g):=by
 induction hf using Algebra.adjoin_induction with
 | mem f hf =>
   refine Eventually.of_forall fun F => ⟨0, ?_,le_rfl, ?_⟩
   · intro; simp
   intro n q g hg i j
   rw [zero_add]
   rcases hf with rfl|rfl
   · simpa only [pow_succ,mul_assoc,mul_left_comm (b^j) X] using hg (i+1) j
   · simpa only [pow_succ,mul_assoc] using hg i (j+1)
 | algebraMap c =>
   obtain ⟨F,hF⟩:=Level.exists_mem c
   filter_upwards [eventually_ge_atTop F] with F' h
   refine ⟨(growth c)⁺, fun z => by simp,posPart_nonneg _, ?_⟩
   intro n q g hg i j
   rw [mul_left_comm,show algebraMap Qbar A c=C c from rfl,coeff_C_mul]
   exact ⟨mul_mem (h hF) (hg i j).1,(fits_posPart_growth c).mul (hg i j).2⟩
 | add f f' _ _ ih ih' =>
   filter_upwards [ih,ih'] with F ⟨p,hp,hp0,hf⟩ ⟨r,hr,hr0,hf'⟩
   refine ⟨p+r+Real.log 2•H,(hp.add hr).add (isPin_H.smul _), add_nonneg (add_nonneg hp0 hr0) (smul_nonneg (Real.log_nonneg (by norm_num)) H_nonneg), ?_⟩

   intro n q g hg i j
   rw [add_right_comm,add_mul,mul_add,map_add]
   obtain ⟨a,c⟩:=hf _ _ _ hg i j
   obtain ⟨a',c'⟩:=hf' _ _ _ hg i j
   exact ⟨add_mem a a',(c.mono (by gcongr; exact le_add_of_nonneg_right hr0)).add
    (c'.mono (by gcongr; exact le_add_of_nonneg_left hp0))⟩
 | mul f f' _ _ ih ih' =>
   filter_upwards [ih,ih'] with F ⟨p,hp,hp0,hf⟩ ⟨r,hr,hr0,hf'⟩
   refine ⟨p+r,hp.add hr,add_nonneg hp0 hr0,?_⟩
   intro n q g hg
   rw [add_assoc,mul_assoc]
   exact hf _ _ _ (hf' _ _ _ hg)
def Tame (f:A):Prop:=
 SeriesGrowth f ∧ ∀ᶠ F in atTop,SeriesAtLevel f F
lemma of_fixed_point (hb:b=X*g) (hg:g∈ring b)
  (hf:f∈ring b):Tame f:=by
 suffices hh : ∀ᶠ F in atTop,SeriesGrowth f∧SeriesAtLevel f F from
  ⟨hh.exists.choose_spec.1,hh.mono fun _ => And.right⟩
 filter_upwards [cost hg,cost hf] with F ⟨p,hp,hp0,hg⟩ ⟨q,hq,hq0,hf⟩
 have H (n:ℕ):Bound b F n (n•p) 1:=by
  induction n with
  | zero =>
    intro i j
    rw [hb,zero_smul]
    cases i <;> cases j <;> simp [pow_succ,Fits.one]
  | succ n ih =>
    intro i j
    rw [succ_nsmul',mul_one]
    cases j with
    | zero =>
      rw [pow_zero,mul_one,coeff_X_pow]
      have hp':=add_nonneg hp0 (nsmul_nonneg hp0 n)
      split
      · exact ⟨one_mem _,Fits.one.mono hp'⟩
      · exact ⟨zero_mem _,Fits.zero _⟩
    | succ j =>
      rw [show X^i*b^(j+1)=X*(X^i*b^j*(g*1)) by rw [hb]; ring,coeff_succ_X_mul]
      exact hg _ _ _ ih i j
 have HH (n:ℕ):coeff n f∈F.toIntermediateField∧(q+n•p).Fits (coeff n f):=by
  simpa using hf _ _ _ (H n) 0 0
 refine ⟨⟨p+q,hp.add hq,add_nonneg hp0 hq0,?_⟩,fun n => (HH n).1⟩
 intro v n
 apply ((HH n).2 v).trans
 rw [Real.exp_le_exp,add_apply,add_apply,Pole.nsmul_apply,nsmul_eq_mul]
 have:0≤p (.inl v):=hp0 _
 have:0≤q (.inl v):=hq0 _
 nlinarith
lemma X_mem:X∈poly:=Algebra.subset_adjoin rfl
lemma C_mem (c:Qbar):C c∈poly:=poly.algebraMap_mem _
lemma poly_le (b):poly≤ring b:=Algebra.adjoin_mono (by simp)
lemma of_poly (hf:f∈poly):Tame f:=
 of_fixed_point (mul_zero X).symm (zero_mem _) (poly_le _ hf)
private lemma shift (hf:f∈poly):
  ∃ t∈poly,f=C f.constantCoeff+X*t:=by
 induction hf using Algebra.adjoin_induction with
 | mem f hf =>
   obtain rfl:f=X:=hf
   exact ⟨1,one_mem _,by simp⟩
 | algebraMap c =>
   exact ⟨0,zero_mem _,by simp⟩
 | add f g _ _ ih ik =>
   obtain ⟨u,hu,he⟩:=ih
   obtain ⟨v,hv,hd⟩:=ik
   exact ⟨_,add_mem hu hv,by rw [map_add,map_add]; linear_combination he+hd⟩
 | mul f g _ hg ih ik =>
   obtain ⟨u,hu,he⟩:=ih
   obtain ⟨v,hv,hd⟩:=ik
   exact ⟨_,add_mem (mul_mem hu hg) (mul_mem (C_mem f.constantCoeff) hv),
    by rw [map_mul,map_mul]; linear_combination g*he+C f.constantCoeff*hd⟩
private lemma strip (n:ℕ) (hf:X^n*f∈poly):f∈poly:=by
 induction n with
 | zero => simpa using hf
 | succ n ih =>
   apply ih
   rw [pow_succ',mul_assoc] at hf
   obtain ⟨t,ht,e⟩:=shift hf
   simp only [map_mul,constantCoeff_X,zero_mul,map_zero,zero_add] at e
   rwa [mul_left_cancel₀ X_ne_zero e]
private lemma cut (n:ℕ) (f:A):
  ∃ s∈poly, ∃ b,constantCoeff b=0∧f=s+X^n*b:=by
 induction n generalizing f with
 | zero => exact ⟨_,C_mem f.constantCoeff,f-C f.constantCoeff,by simp,by ring⟩
 | succ n ih =>
   obtain ⟨u,hu⟩:X∣f-C f.constantCoeff:=X_dvd_iff.mpr (by simp)
   obtain ⟨s,hs,b,hb,rfl⟩:=ih u
   refine ⟨_,add_mem (C_mem f.constantCoeff) (mul_mem X_mem hs),b,hb, ?_⟩
   linear_combination hu
private lemma eval_mem (hf:f∈poly) (P:Polynomial poly):
  Polynomial.aeval f P∈poly:=by
 induction P using Polynomial.induction_on' with
 | add _ _ i j => rw [map_add]; exact add_mem i j
 | monomial n c =>
   rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,
    map_pow,Polynomial.aeval_X]
   exact mul_mem c.2 (pow_mem hf n)
open Polynomial (aeval)
private lemma tay {s z:A} (hs:s∈poly) (hz:z∈ring b)
  (P:Polynomial poly):
  ∃ w∈ring b,aeval (s+z) P=aeval s P+z*(aeval s P.derivative+z*w):=by
 induction P using Polynomial.induction_on with
 | C c => exact ⟨0,zero_mem _,by simp⟩
 | add P Q i j =>
   obtain ⟨u,hu,e⟩:=i
   obtain ⟨v,hv,d⟩:=j
   exact ⟨_,add_mem hu hv,by simp only [map_add,e,d]; ring⟩
 | monomial n c ih =>
   obtain ⟨w,hw,e⟩:=ih
   rw [pow_succ,← mul_assoc]
   generalize Polynomial.C c*Polynomial.X^n=P at e ⊢
   refine ⟨_,add_mem (poly_le b (eval_mem hs P.derivative))
    (mul_mem hw (add_mem (poly_le b hs) hz)), ?_⟩
   simp only [Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,
    map_mul,map_add,Polynomial.aeval_X,e]
   ring
private lemma of_deriv (P:Polynomial poly) (hf:aeval f P=0)
  (hd:aeval f P.derivative≠0):Tame f:=by
 obtain ⟨d,u,hu,he⟩ : ∃ (d:ℕ) (u:A),u.constantCoeff≠0∧aeval f P.derivative=X^d*u:=
  ⟨_,_,mt constantCoeff_divXPowOrder_eq_zero_iff.mp hd,
   X_pow_order_mul_divXPowOrder.symm⟩
 obtain ⟨s,hs,b,hb,rfl⟩:=cut (d+1) f
 have bm:b∈ring b:=Algebra.subset_adjoin (by simp)
 have hz:X^(d+1)*b∈ring b:=mul_mem (pow_mem (poly_le b X_mem) _) bm
 obtain ⟨v,hv,hv0,ev⟩ : ∃ v∈poly,constantCoeff v≠0∧aeval s P.derivative=X^d*v:=by
  obtain ⟨t,_,et⟩:=tay hs hz P.derivative
  let v:=u-X*b*(aeval s P.derivative.derivative+X^(d+1)*b*t)
  have e:aeval s P.derivative=X^d*v:=by
   unfold v
   linear_combination he-et
  exact ⟨_,strip d (e ▸ eval_mem hs P.derivative),by simp [v,hu],e⟩
 obtain ⟨r,hr,er⟩:=tay hs hz P
 rw [ev] at er
 let w:=b*(v+X*b*r)
 have hw:w∈poly:=by
  apply strip (d+1+d)
  have e:X^(d+1+d)*w = -aeval s P:=by
   unfold w
   linear_combination hf-er
  rw [e]
  exact neg_mem (eval_mem hs P)
 obtain ⟨k,hk,ek⟩:=shift hv
 obtain ⟨t,ht,et⟩:=shift hw
 rw [show constantCoeff w=0 by simp [w,hb],map_zero,zero_add] at et
 unfold w at et
 have e:b*C v.constantCoeff=X*(t-b*(k+b*r)):=by
  linear_combination et-b*ek
 have ee:b=X*((t-b*(k+b*r))*C v.constantCoeff⁻¹):=by
  rw [← mul_assoc, ← e,mul_assoc, ← map_mul,mul_inv_cancel₀ hv0,map_one,mul_one]
 exact of_fixed_point ee (mul_mem (sub_mem (poly_le _ ht)
  (mul_mem bm (add_mem (poly_le _ hk) (mul_mem bm hr)))) (poly_le _ (C_mem _)))
  (add_mem (poly_le _ hs) hz)
private lemma of_eqn (P:Polynomial poly) (hne:P≠0)
  (hf:aeval f P=0):Tame f:=by
 have hd:P.natDegree≠0:=by
  intro he
  rw [Polynomial.eq_C_of_natDegree_eq_zero he] at hf hne
  rw [Polynomial.aeval_C] at hf
  exact hne (by rw [show P.coeff 0=0 from Subtype.ext hf,map_zero])
 have:CharZero A:=⟨fun _ _ e => by simpa using congrArg constantCoeff e⟩
 have:CharZero poly:=CharZero.of_module A
 by_cases h:aeval f P.derivative=0
 · exact of_eqn P.derivative (mt Polynomial.derivative_eq_zero.mp hd) h
 · exact of_deriv P hf h
termination_by P.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt hd
lemma of_algebraic (hf:IsAlgebraic poly f):Tame f:=by
 obtain ⟨P,hne,hf⟩:=hf
 exact of_eqn P hne hf
end Eisenstein
namespace Pencil
open Eisenstein PowerSeries Filter
variable {P:Pencil}
private lemma tame (h:P.Radical) (p:P.Point):
  Tame (P.tX p)∧Tame (P.tY p) ∧ ∀ g,Tame (P.tGen p g):=by
 have hx:P.tX p∈poly∧P.tY p∈poly:=by
  obtain ⟨e,_,⟨hy,a,hx⟩|⟨hx,hy⟩⟩:=h p
  · rw [hy,hx]; exact ⟨add_mem (C_mem _) (pow_mem X_mem _),one_mem _⟩
  · rw [hx,hy]; exact ⟨one_mem _,pow_mem X_mem _⟩
 refine ⟨of_poly hx.1,of_poly hx.2,fun g => of_algebraic (IsIntegral.isAlgebraic ?_)⟩
 let S:=Submodule.span (↥poly) (Set.range (P.tGen p))
 have gen j:P.tGen p j∈S:=Submodule.subset_span ⟨_,rfl⟩
 have hS:S≠⊥:=by
  intro e
  have:=gen P.unit
  rw [P.good.gen_unit,e,Submodule.mem_bot] at this
  exact one_ne_zero this
 apply isIntegral_of_smul_mem_submodule S hS (Submodule.fg_span (Set.finite_range _))
 intro u hu
 induction hu using Submodule.span_induction with
 | zero => rw [smul_zero]; exact zero_mem _
 | add _ _ _ _ i j => rw [smul_add]; exact add_mem i j
 | smul c _ _ i => rw [smul_comm]; exact S.smul_mem c i
 | mem u hu =>
   obtain ⟨j,rfl⟩:=hu
   rw [smul_eq_mul, ← P.good.expansion_table,PencilData.expansion,Finsupp.linearCombination_apply]
   have mul {a b:A} (ha:a∈poly) (hb:b∈S):a*b∈S:=
    S.smul_mem (⟨a,ha⟩:poly) hb
   refine sum_mem fun m _ => ?_
   dsimp only
   rw [Algebra.smul_def,PencilData.term,mul_assoc (P.tGen _ _),mul_comm (P.tGen _ _)]
   exact mul (C_mem _) (mul (mul_mem (pow_mem hx.1 _) (pow_mem hx.2 _)) (gen _))
lemma Radical.isArith_impl {P:Pencil} (h:P.Radical):P.IsArith where
 growth_tX p:=(tame h p).1.1
 growth_tY p:=(tame h p).2.1.1
 growth_tGen p g:=((tame h p).2.2 g).1
 goodPoint p:=by
  obtain ⟨hx,hy,hg⟩:=tame h p
  have hh:=eventually_all.mpr (fun g => (hg g).2)
  obtain ⟨F,⟨a,b⟩,c⟩:=((hx.2.and hy.2).and hh).exists
  exact ⟨F,a,b,c⟩
end Pencil
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory
open Filter Topology
open scoped ENNReal
namespace BSD.P2.Count
section Reduced
variable (σ:Scale) (I:Index) (G:ℕ → Type) [∀ n,AddCommGroup (G n)]
def negligible:AddSubgroup (∀ n,I n → G n) :=
 { carrier:={x | cost σ x=0}
 , zero_mem':=cost_zero σ
 , add_mem' {x y} hx hy:=by
    change cost σ x=0 at hx
    change cost σ y=0 at hy
    exact eq_bot_iff.mpr ((cost_add_le σ x y).trans (by rw [hx,hy,add_zero];rfl))
 , neg_mem' {_} hx:=(cost_neg σ _).trans hx }
abbrev Reduced:=(∀ n,I n → G n) ⧸ negligible σ I G
end Reduced
namespace Reduced
variable {σ:Scale} {I J:Index} {G:ℕ → Type} [∀ n,AddCommGroup (G n)]
def mk (σ:Scale) (I:Index) (G:ℕ → Type) [∀ n,AddCommGroup (G n)]:
  (∀ n,I n → G n) →+ Reduced σ I G:=
 QuotientAddGroup.mk' _
lemma mk_surj:Function.Surjective (mk σ I G):=
 QuotientAddGroup.mk'_surjective _
lemma mk_eq_mk (x y : ∀ n,I n → G n):
  mk σ I G x=mk σ I G y ↔ cost σ (x-y)=0:=
 QuotientAddGroup.eq_iff_sub_mem
def reindex (f : ∀ n,J n → I n):Reduced σ I G →+ Reduced σ J G:=
 QuotientAddGroup.lift _
  { toFun:=fun x => mk σ J G (fun n j => x n (f n j))
    map_zero':=map_zero (mk σ J G)
    map_add':=fun _ _ => map_add (mk σ J G) _ _ }
  (by
   intro x hx
   show mk σ J G _=0
   rw [← map_zero (mk σ J G),mk_eq_mk,sub_zero]
   exact le_antisymm ((cost_reindex_le σ x f).trans hx.le) zero_le)
def charge:Reduced σ I G → ℝ≥0∞ :=
 Quotient.lift (cost σ) (by
  intro x y h
  exact cost_eq_of_sub ((mk_eq_mk _ _).mp (Quotient.sound h)))
@[simp] theorem charge_mk (x : ∀ n,I n → G n):charge (mk σ I G x)=cost σ x:=rfl
end Reduced
def Thin (σ:Scale) (G:ℕ → Type) [∀ n,AddCommGroup (G n)]:Prop:=
 ∃ (I:Index) (m : ∀ n,I n → ℕ),
  Tendsto (fun n => (I.card n:ℝ)/σ.s n) σ.f (𝓝 0) ∧
  (∀ n i,m n i≠0) ∧
  (∀ n,Nonempty (G n ≃+ (∀ i,ZMod (m n i))))
end BSD.P2.Count
namespace BSD.P2
open Count
structure CountCat (σ:Scale) where
 val:ℕ → Type
 [grp (n:ℕ):AddCommGroup (val n)]
 [fin (n:ℕ):Finite (val n)]
 thin:Thin σ val
 bounded:rate σ (fun n => Nat.card (val n)) ≠ ∞
namespace CountCat
noncomputable instance projection1924L96p1:BsdAux.TypeOf (@grp) := @grp
noncomputable instance projection1924L96p2:BsdAux.TypeOf (@fin) := @fin
variable {σ:Scale}
instance:CoeFun (CountCat σ) (fun _ => ℕ → Type):=⟨val⟩
def weight (X:CountCat σ):ℝ≥0∞ := rate σ (fun n => Nat.card (X n))
abbrev Test (X:CountCat σ) (I:Index):=Reduced σ I X
abbrev test (X:CountCat σ) (I:Index):(∀ n,I n → X n) →+ X.Test I:=Reduced.mk _ _ _
def Natural {X Y:CountCat σ} (u : ∀ I:Index,X.Test I →+ Y.Test I):Prop:=
 ∀ (I J:Index) (p : ∀ n,J n → I n) (x:X.Test I),
  Reduced.reindex p (u I x)=u J (Reduced.reindex p x)
def homGroup (X Y:CountCat σ):AddSubgroup (∀ I:Index,X.Test I →+ Y.Test I) :=
 { carrier:={u | Natural (X:=X) (Y:=Y) u}
 , zero_mem' _ _ p _:=map_zero (Reduced.reindex p)
 , add_mem' {u v} hu hv I J p x:=by
    simp only [Pi.add_apply,AddMonoidHom.add_apply,map_add,hu I J p x,hv I J p x]
 , neg_mem' {u} hu I J p x:=by
    simp only [Pi.neg_apply,AddMonoidHom.neg_apply,map_neg,hu I J p x] }
instance:SmallCategory (CountCat σ) where
 Hom X Y:=homGroup X Y
 id _:=⟨fun _ => AddMonoidHom.id _,fun _ _ _ _ => rfl⟩
 comp u v:=⟨fun I => (v.1 I).comp (u.1 I),fun I J p x =>
  (v.2 I J p (u.1 I x)).trans (congrArg (v.1 J) (u.2 I J p x))⟩
variable {X Y Z:CountCat σ}
def app (I:Index) (u:X ⟶ Y):X.Test I →+ Y.Test I:=u.1 I
lemma naturality (u:X ⟶ Y) {I J:Index} (p : ∀ n,J n → I n) (x:X.Test I):
  Reduced.reindex p (app I u x)=app J u (Reduced.reindex p x):=u.2 I J p x
lemma hom_ext {u v:X ⟶ Y}
  (h : ∀ I x,app I u x=app I v x):u=v:=
 Subtype.ext <| funext fun I => AddMonoidHom.ext (h I)
def mkHom (u : ∀ I,X.Test I →+ Y.Test I)
  (hu:Natural (X:=X) (Y:=Y) u):X ⟶ Y:=⟨u,hu⟩
instance:Preadditive (CountCat σ) :=
 { homGroup X Y:=inferInstanceAs (AddCommGroup (homGroup X Y))
 , add_comp _ _ _ u v w:=hom_ext fun I x => map_add (app I w) (app I u x) (app I v x)
 , comp_add _ _ _ _ _ _:=rfl }
@[simp] theorem app_id (I:Index) (x:X.Test I):app I (𝟙 X) x=x:=rfl
@[simp] theorem app_comp (I:Index) (u:X ⟶ Y) (v:Y ⟶ Z) (x:X.Test I):
  app I (u ≫ v) x=app I v (app I u x):=rfl
@[simp] theorem app_add (I:Index) (u v:X ⟶ Y) (x:X.Test I):
  app I (u+v) x=app I u x+app I v x:=rfl
@[simp] theorem app_sub (I:Index) (u v:X ⟶ Y) (x:X.Test I):
  app I (u-v) x=app I u x-app I v x:=rfl
@[simp] theorem app_zero (I:Index) (x:X.Test I):app I (0:X ⟶ Y) x=0:=rfl
def testFunctor (I:Index):CountCat σ ⥤ AddCommGrpCat where
 obj X := .of (X.Test I)
 map u:=AddCommGrpCat.ofHom (app I u)
instance (I:Index):(testFunctor (σ:=σ) I).Additive where
 map_add:=by intros; rfl
end CountCat
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology
namespace Count
variable {σ:Scale}
structure Packet (σ:Scale) where
 word:ℕ → Type
 [grp (n:ℕ):AddCommGroup (word n)]
 idx:Type
 [fin:Fintype idx]
 radix:ℕ → ℕ
 radix_pos : ∀ n,0<radix n
 equiv : ∀ n,Nonempty (word n ≃+ (idx → ZMod (radix n)))
 width:ℝ
 width_nonneg:0≤width
 limit:Tendsto (fun n => Real.log (radix n)/σ.k n) σ.f (𝓝 width)
noncomputable instance projection1937L34p1:BsdAux.TypeOf (@Packet.grp) := @Packet.grp
noncomputable instance projection1937L34p2:BsdAux.TypeOf (@Packet.fin) := @Packet.fin
namespace Packet
variable (g:Packet σ) (c:Coords σ)
instance (n):NeZero (g.radix n):=⟨(g.radix_pos n).ne'⟩
instance (n):Finite (g.word n):=
 Finite.of_equiv _ (g.equiv n).some.symm.toEquiv
lemma card_word (n):Nat.card (g.word n)=g.radix n^Fintype.card g.idx:=by
 classical
 rw [Nat.card_congr (g.equiv n).some.toEquiv,Nat.card_eq_fintype_card,Fintype.card_fun,
  ZMod.card]
lemma rate_tape:rate σ (fun n => Nat.card (c n → g.word n)) =
  ENNReal.ofReal (c.volume*Fintype.card g.idx*g.width):=by
 apply rate_of_tendsto
 apply ((c.tendsto.mul_const _).mul g.limit).congr
 intro n
 rw [Nat.card_fun,card_word,Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_pow,Real.log_pow,
  Real.log_pow]
 change _=(c.card n:ℝ)*_/_
 have hk:=σ.k_pos n
 have hs:=σ.s_pos n
 field_simp
lemma thin:Thin σ (fun n => c n → g.word n):=by
 let i:Index:=⟨fun n => c n×g.idx⟩
 refine ⟨i,fun n _ => g.radix n, ?_,fun n _ => (g.radix_pos n).ne', ?_⟩
 · have h:=c.small.mul_const (Fintype.card g.idx:ℝ)
   rw [zero_mul] at h
   apply h.congr
   intro n
   simp only [Index.card,i,Fintype.card_prod,Nat.cast_mul]
   ring
 · intro n
   let e:=(g.equiv n).some
   exact ⟨{
    toFun:=fun x a => e (x a.1) a.2
    invFun:=fun y j => e.symm (fun t => y (j,t))
    left_inv:=fun x => funext fun j => e.symm_apply_apply (x j)
    right_inv:=fun y => funext fun ⟨j,t⟩ => congrFun (e.apply_symm_apply (fun z => y (j,z))) t
    map_add':=fun x y => funext fun a => congrFun (map_add e (x a.1) (y a.1)) _
   }⟩
def tape:CountCat σ where
 val n:=c n → g.word n
 thin:=g.thin c
 bounded:=by rw [rate_tape]; exact ENNReal.ofReal_ne_top
lemma weight_tape:(g.tape c).weight =
  ENNReal.ofReal (c.volume*Fintype.card g.idx*g.width):=
 g.rate_tape c
end Packet
def modulus (k:ℕ) (w:ℝ) := ⌈Real.exp (k*w)⌉₊
instance (k:ℕ) (w:ℝ):NeZero (modulus k w):=by
 unfold modulus; constructor; positivity
lemma modulus_of_nonpos (k) {w} (h:w≤0):modulus k w=1:=by
 apply Nat.le_antisymm _ (NeZero.pos (modulus k w))
 simpa [modulus,Real.exp_le_one_iff] using
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) h
lemma modulus_posPart (k) (w):modulus k w⁺ = modulus k w:=by
 rcases le_total 0 w with h | h
 · rw [posPart_of_nonneg h]
 · rw [modulus_of_nonpos k h,posPart_of_nonpos h,modulus_of_nonpos k le_rfl]
lemma rad_le_modulus (σ:Scale) (w:ℝ) (n:ℕ):
  σ.rad n w ≤ modulus (σ.k n) w :=
 Nat.le_ceil _
lemma modulus_le (σ:Scale) {w:ℝ} (hw:0≤w) (n:ℕ):
  (modulus (σ.k n) w:ℝ)≤2*σ.rad n w:=by
 have:1≤σ.rad n w:=(σ.rad_zero n).symm.trans_le (σ.rad_mono n hw)
 exact (Nat.ceil_lt_add_one (σ.rad_pos n w).le).le.trans (by linarith)
lemma limit_modulus (σ:Scale) (w:ℝ):
  Tendsto (fun n => Real.log (modulus (σ.k n) w)/σ.k n) σ.f (𝓝 w⁺):=by
 have h:=((tendsto_const_nhds (x:=Real.log 2)).div_atTop σ.k_real).add_const w⁺
 rw [zero_add] at h
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
 · intro n
   rw [le_div_iff₀ (show 0<(σ.k n:ℝ) by exact_mod_cast σ.k_pos n),mul_comm, ← modulus_posPart]
   exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos _))).mpr (rad_le_modulus ..)
 · intro n
   have hh:=Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (modulus_le σ (posPart_nonneg w) n)
   rw [Real.log_mul (by norm_num) (σ.rad_pos ..).ne',Scale.rad,Real.log_exp,
    modulus_posPart] at hh
   have hk:0<(σ.k n:ℝ):=by exact_mod_cast σ.k_pos n
   rw [div_le_iff₀ hk,add_mul,div_mul_cancel₀ _ hk.ne',mul_comm w⁺]
   exact hh
abbrev Digit (k:ℕ) (w:ℝ):=ZMod (modulus k w)
def digitPacket (σ:Scale) (m:Type) [Fintype m] (w:ℝ):Packet σ where
 word n:=m → Digit (σ.k n) w
 idx:=m
 radix n:=modulus (σ.k n) w
 radix_pos _:=NeZero.pos _
 equiv _:=⟨AddEquiv.refl _⟩
 width:=w⁺
 width_nonneg:=posPart_nonneg _
 limit:=limit_modulus ..
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology
namespace Count
variable (F:Level) (v:FPlace F)
def tail (m:ℕ):AddSubgroup (LocalInt v.Completion) :=
 { carrier:={x | ‖(x:v.Completion)‖ ≤ ((v.p:ℕ):ℝ)⁻¹^m}
 , zero_mem':=by
    simp only [Set.mem_ofPred]
    change ‖(0:v.Completion)‖ ≤ _
    rw [norm_zero]; positivity
 , add_mem' hx hy:=(IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
 , neg_mem' hx:=(norm_neg _).trans_le hx }
abbrev residue (m:ℕ):=LocalInt v.Completion ⧸ tail F v m
def tailLog (k:ℕ) (d:ℝ) := ⌈k*d/Real.log (v.p:ℕ)⌉₊
def rho (k:ℕ) (h:ℝ):v.Completion:=
 ((v.p:ℕ):v.Completion)^(-⌊k*h/Real.log (v.p:ℕ)⌋)
lemma rho_ne_zero (k:ℕ) (h:ℝ):rho F v k h≠0:=by
 unfold rho
 exact zpow_ne_zero _ (by exact_mod_cast v.p.property.ne_zero)
lemma tailLog_posPart (k:ℕ) (d:ℝ):
  tailLog F v k d⁺ = tailLog F v k d:=by
 rcases le_total 0 d with h | h
 · rw [posPart_of_nonneg h]
 have hp:0<Real.log (v.p:ℕ):=Real.log_pos (by exact_mod_cast v.p.property.one_lt)
 simp [tailLog,posPart_of_nonpos h,Nat.ceil_eq_zero.mpr
  (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h) hp.le)]
lemma tailLog_bounds (k:ℕ) (d:ℝ):
  k*d⁺ ≤ tailLog F v k d*Real.log (v.p:ℕ) ∧
  tailLog F v k d*Real.log (v.p:ℕ)<k*d⁺ + Real.log (v.p:ℕ):=by
 rw [← tailLog_posPart]
 have h:0<Real.log (v.p:ℕ):=Real.log_pos (by exact_mod_cast v.p.property.one_lt)
 refine ⟨(div_le_iff₀ h).mp (Nat.le_ceil _),(lt_div_iff₀ h).mp ?_⟩
 rw [add_div,div_self h.ne']
 exact Nat.ceil_lt_add_one (by positivity)
lemma limit_tailLog (σ:Scale) (d:ℝ):
  Tendsto (fun n => Real.log (↑((v.p:ℕ)^tailLog F v (σ.k n) d):ℝ)/σ.k n)
   σ.f (𝓝 d⁺):=by
 simp only [Nat.cast_pow,Real.log_pow]
 have h:=((tendsto_const_nhds (x:=Real.log (v.p:ℕ))).div_atTop σ.k_real).const_add d⁺
 rw [add_zero] at h
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h <;>
  intro n <;>
  have hk:0<(σ.k n:ℝ):=by exact_mod_cast σ.k_pos n
 · rw [le_div_iff₀ hk,mul_comm]; exact (tailLog_bounds ..).1
 · rw [div_le_iff₀ hk,add_mul,div_mul_cancel₀ _ hk.ne',mul_comm d⁺]
   exact (tailLog_bounds ..).2.le
end CurveBSD.BSD.P2.Count
end
section
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory
open Count
namespace CountCat
variable {σ:Scale} {X Y:CountCat σ}
open Classical in
def byRule (R : ∀ I:Index,X.Test I → Y.Test I → Prop):X ⟶ Y:=
 if h : ∃ f:X ⟶ Y, ∀ I x y,R I x y → app I f x=y then h.choose else 0
structure GoodRule (R : ∀ I:Index,X.Test I → Y.Test I → Prop):Prop where
 total I x : ∃ y,R I x y
 unique {I x y y'}:R I x y → R I x y' → y=y'
 add {I x y x' y'}:R I x y → R I x' y' → R I (x+x') (y+y')
 nat {I J x y} (p : ∀ n,J n → I n):
  R I x y → R J (Reduced.reindex p x) (Reduced.reindex p y)
lemma GoodRule.spec {R : ∀ I:Index,X.Test I → Y.Test I → Prop} (h:GoodRule R)
  {I x y} (hxy:R I x y):app I (byRule R) x=y:=by
 choose g hg using h.total
 have ha I x x':g I (x+x')=g I x+g I x':=
  h.unique (hg ..) (h.add (hg ..) (hg ..))
 let G (I):X.Test I →+ Y.Test I:={
  toFun:=g I
  map_add':=ha I
  map_zero':=by simpa using ha I 0 0
 }
 have hn:Natural (X:=X) (Y:=Y) G:=
  fun I J p x => h.unique (h.nat p (hg I x)) (hg ..)
 have hex : ∃ f:X ⟶ Y, ∀ I x y,R I x y → app I f x=y:=
  ⟨mkHom G hn,fun I x _ hr => show g I x=_ from h.unique (hg ..) hr⟩
 rw [byRule,dite_eq_left hex]
 exact hex.choose_spec _ _ _ hxy
end CurveBSD.BSD.P2.CountCat
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open Filter
namespace Count
abbrev BasisIdx (F:Level):=
 Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)
def basis (F:Level):Module.Basis (BasisIdx F) ℚ F:=
 NumberField.integralBasis F
lemma card_basisIdx (F:Level):Fintype.card (BasisIdx F)=F.degree:=
 (Module.finrank_eq_card_basis (basis F)).symm
abbrev Word (F:Level) (k:ℕ) (w:ℝ):=
 BasisIdx F → Digit k w
def encode (F:Level) (k:ℕ) (w:ℝ) (x:Qbar):Word F k w:=
 fun i => (⌊(basis F).repr (toLevel F x) i⌋ : ℤ)
def decode (F:Level) (k:ℕ) (w:ℝ) (z:Word F k w):Qbar:=
 ((basis F).equivFun.symm (fun i => ((z i).val:ℚ)):F)
lemma encode_decode (F:Level) (k:ℕ) (w:ℝ) (z:Word F k w):
  encode F k w (decode F k w z)=z:=by
 funext i
 unfold encode decode
 rw [toLevel_coe, ← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
 rw [Int.floor_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
structure Balance (p:Pole) (F:Level) (a:ℕ → Qbar):Prop where
 nonzero (k:ℕ):a k≠0
 mem (k:ℕ):a k∈F.toIntermediateField
 error : ∃ b:Pole,b.Valid F∧0≤b ∧
  ∀ k:ℕ, |Pole.growth (a k)-(k:ℝ)•p| ≤ b
 finite (k:ℕ) (v:AbsPlace) (hv:v.base ≠ .infinite ratInf):
  (p (.inl v)≤0 → v.abs (a k)≤1) ∧
  (0≤p (.inl v) → 1≤v.abs (a k))
open Classical in
def balance (F:Level) (p:Pole):ℕ → Qbar:=
 if p=0 then 1 else if h : ∃ a,Balance p F a then h.choose else 1
@[simp] theorem balance_zero (F:Level):balance F 0=1:=by simp [balance]
lemma balance_ne_zero (F:Level) (p:Pole) (k):balance F p k≠0:=by
 unfold balance
 split
 · exact one_ne_zero
 split
 · rename_i h; exact h.choose_spec.nonzero k
 · exact one_ne_zero
variable {σ:Scale}
def tape (c:Coords σ) (F:Level) (w:ℝ):CountCat σ:=
 (digitPacket σ (BasisIdx F) w).tape c
variable (c:Coords σ) (F:Level) (p:Pole)
def room:CountCat σ:=tape c F p.width
lemma weight_room:(room c F p).weight =
  ENNReal.ofReal (c.volume*F.degree*p.width⁺):=by
 rw [← card_basisIdx]; exact (digitPacket σ (BasisIdx F) p.width).weight_tape c
def roomLift (n:ℕ) (z:room c F p n):c n → Qbar:=
 fun j => balance F (p-p.width•Pole.H) (σ.k n) *
  decode F _ p.width (z j)
lemma roomLift_uniform (hp:p=p.width•Pole.H) (n) (z:room c F p n):
  roomLift c F p n z=fun j => decode F (σ.k n) p.width (z j):=by
 funext j
 simp [roomLift,sub_eq_zero.mpr hp]
lemma roomLift_injective (n:ℕ):Function.Injective (roomLift c F p n):=by
 intro x y h
 funext j
 have e:=congrFun h j
 simp only [roomLift,mul_right_inj' (balance_ne_zero _ _ _)] at e
 exact Function.LeftInverse.injective (encode_decode _ _ _) e
variable (I:Index)
def roomDecode (z : ∀ n,I n → room c F p n):Lists I c:=
 fun n i => roomLift c F p n (z n i)
open Classical in
def roomRead (x:Lists I c):(room c F p).Test I:=
 if h : ∃ z,cost σ (x-roomDecode c F p I z)=0 then
  (room c F p).test I h.choose
 else 0
structure RoomRealization:Prop where
 bound (z):BB σ F p (roomDecode c F p I z)
 carry (z z'):cost σ (roomDecode c F p I (z+z') -
  (roomDecode c F p I z+roomDecode c F p I z'))=0
 cover {x:Lists I c} (hx:BB σ F p x):
  ∃ z,cost σ (x-roomDecode c F p I z)=0
 uniform (hp:p=p.width•Pole.H) {x:Lists I c} (hx:BB σ F p x)
   (he : ∀ᶠ n in σ.f, ∀ i j,IsIntegral ℤ (x n i j)):
  cost σ (x-roomDecode c F p I
   (fun n i j => encode F (σ.k n) p.width (x n i j)))=0
open CategoryTheory
def roomMap (c c':Coords σ) (F:Level) (p q:Pole) (M:Mat c c'):
  room c F p ⟶ room c' F q:=
 CountCat.byRule fun I u v =>
  ∃ x,BB σ F p x∧roomRead c F p I x=u∧roomRead c' F q I (run M x)=v
open Classical in
def roomIncl (q:Pole):room c F p ⟶ room c F q:=
 roomMap c c F p q 1
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
namespace Count.BalanceProof
open Filter Pole NumberField
variable {F:Level} {p q:Pole}
lemma valid_growth (a:F):(growth a).Valid F:=
 ⟨isPin_growth _,growth_atLevel a⟩
private lemma bal_zero:Balance 0 F 1 where
 nonzero _:=one_ne_zero
 mem _:=one_mem _
 error:=⟨0,Valid.zero,le_rfl,by simp⟩
 finite:=by simp
private def Bal (F:Level) (p:Pole):Prop := ∃ a,Balance p F a
private lemma bal_add (vp:p.Valid F) (vq:q.Valid F)
  (hp:Bal F p) (hq:Bal F q)
  (h : ∀ w:FPlace F,p.down F (.finite w)=0∨q.down F (.finite w)=0):
  Bal F (p+q):=by
 obtain ⟨a,ha⟩:=hp
 obtain ⟨b,hb⟩:=hq
 refine ⟨fun k => a k*b k, ?_, ?_, ?_, ?_⟩
 · exact fun _ => mul_ne_zero (ha.nonzero _) (hb.nonzero _)
 · exact fun _ => mul_mem (ha.mem _) (hb.mem _)
 · obtain ⟨c,vc,pc,hac⟩:=ha.error
   obtain ⟨d,vd,pd,hbd⟩:=hb.error
   refine ⟨_,vc.add vd,add_nonneg pc pd,fun k => ?_⟩
   rw [growth_mul (ha.nonzero _) (hb.nonzero _),smul_add,add_sub_add_comm]
   exact (abs_add_le ..).trans (add_le_add (hac k) (hbd k))
 · intro k v hv
   obtain ⟨w,hw⟩:=AbsPlace.finite_of_not_isArch hv F
   specialize h w
   rw [← hw,vp.2.down_res,vq.2.down_res] at h
   rw [map_mul,add_apply]
   rcases h with e | e
   · rw [le_antisymm ((ha.finite k v hv).1 e.le) ((ha.finite k v hv).2 e.ge),e,
       one_mul,zero_add]
     exact hb.finite k v hv
   · rw [le_antisymm ((hb.finite k v hv).1 e.le) ((hb.finite k v hv).2 e.ge),e,
       mul_one,add_zero]
     exact ha.finite k v hv
private lemma bal_principal (a:F) (ha:a≠0) (r:ℝ):
  Bal F (r•growth a):=by
 let f (k:ℕ) := ⌊k*r⌋
 have hn (k):(a:Qbar)^f k≠0:=zpow_ne_zero _ (by simpa using ha)
 refine ⟨_,hn,fun k => (a^f k).property, ?_, ?_⟩
 · refine ⟨|growth a|, (valid_growth a).sup (valid_growth a).neg,abs_nonneg _,fun k => ?_⟩
   rw [growth_zpow, ← Int.cast_smul_eq_zsmul ℝ,abs_sub_comm,smul_smul, ← sub_smul]
   intro x
   rw [abs_apply,abs_apply,Pole.smul_apply,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
   exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
 · intro k v _
   have hs:=v.abs.pos_iff.mpr (hn k)
   rw [← Real.log_nonpos_iff hs.le, ← Real.log_nonneg_iff hs, ← growth_inl,
    growth_zpow, ← Int.cast_smul_eq_zsmul ℝ,Pole.smul_apply,Pole.smul_apply]
   have hp (hr:0≤r):0≤(f k:ℝ):=by
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) hr)
   have hn (hr:r≤0):(f k:ℝ)≤0:=by
    exact_mod_cast Int.floor_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hr)
   simp only [mul_nonpos_iff,mul_nonneg_iff]
   constructor <;> exact Or.imp (And.imp_left hp) (And.imp_left hn)
open NumberField.Units dirichletUnitTheorem
private def archProj (F:Level):Pole →ₗ[ℝ] logSpace F where
 toFun p w:=w.1.mult*p.down F (.infinite (IPlace.equivInfinite.symm w.1))
 map_add':=by intros; ext; simp [mul_add]
 map_smul':=by intros; ext; simp; ring
private lemma archProj_unit (u:(𝓞 F)ˣ):
  archProj F (growth (u:F))=logEmbedding F (Additive.ofMul u):=by
 ext w
 simp only [archProj,LinearMap.coe_mk,AddHom.coe_mk,logEmbedding_component,down_growth]
 change _*Real.log ‖algebraMap F (IPlace.Completion _) (u:F)‖ = _
 rw [IPlace.norm_eq,IPlace.toInfinite,Equiv.apply_symm_apply]
private lemma down_unit (u:(𝓞 F)ˣ) (w:FPlace F):
  (growth (u:F)).down F (.finite w)=0:=by
 rw [down_growth]
 change Real.log (w.abs (u:F))=0
 have h:=le_antisymm (w.abs_le_one u) (calc
  1=w.abs (u⁻¹:(𝓞 F)ˣ)*w.abs u:=by rw [← map_mul]; simp
  _≤w.abs u:=mul_le_of_le_one_left (w.abs.nonneg _) (w.abs_le_one _))
 rw [h,Real.log_one]
private lemma bal_archProj (x:logSpace F):
  ∀ c:ℝ, ∃ p:Pole,p.Valid F∧p.width=0∧Bal F p ∧
   (∀ w:FPlace F,p.down F (.finite w)=0)∧archProj F p=c•x:=by
 have hx:x∈Submodule.span ℝ (unitLattice F:Set (logSpace F)):=by
  rw [unitLattice_span_eq_top]
  trivial
 induction hx using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨u,_,rfl⟩:=hx
   intro c
   exact ⟨_,(valid_growth (u.toMul:F)).smul c,by simp,bal_principal _ (by simp) c,
    fun w => by rw [down_smul,down_unit,mul_zero],by rw [map_smul,archProj_unit]; rfl⟩
 | zero => exact fun c => ⟨0,Valid.zero,by simp,⟨_,bal_zero⟩,by simp⟩
 | add x y _ _ ih jh =>
   intro c
   obtain ⟨p,hp,wp,bp,fp,ep⟩:=ih c
   obtain ⟨q,hq,wq,bq,fq,eq⟩:=jh c
   exact ⟨_,hp.add hq,by simp [wp,wq],
    bal_add hp hq bp bq (fun _ => Or.inl (fp _)),
    by simp [fp,fq],by rw [map_add,ep,eq,smul_add]⟩
 | smul a x _ ih =>
   intro c
   rw [smul_smul]
   exact ih _
lemma le_of_down (hp:p.Valid F) (hq:q.Valid F)
  (h : ∀ v,p.down F v≤q.down F v):p≤q:=by
 rintro (v|v)
 · simpa [hp.2.down_res,hq.2.down_res] using h (v.res F)
 · rw [hp.1 v,hq.1 v]
private lemma le_of_archProj (hp:p.Valid F) (hq:q.Valid F)
  (h : ∀ w:FPlace F,p.down F (.finite w)≤q.down F (.finite w))
  (he:archProj F p=archProj F q)
  (h₀:p.down F (.infinite (IPlace.equivInfinite.symm w₀)) ≤
     q.down F (.infinite (IPlace.equivInfinite.symm w₀))):p≤q:=by
 apply le_of_down hp hq
 rintro (v|v)
 · exact h v
 obtain ⟨w,rfl⟩:=IPlace.equivInfinite.symm.surjective v
 by_cases hw:w=w₀
 · exact hw ▸ h₀
 exact le_of_eq (mul_left_cancel₀ InfinitePlace.mult_coe_ne_zero (congrFun he ⟨w,hw⟩))
private lemma bal_arch (hp:p.Valid F) (wp:p.width=0)
  (fp : ∀ w:FPlace F,p.down F (.finite w)=0):Bal F p:=by
 obtain ⟨q,hq,wq,bq,fq,he⟩:=bal_archProj (archProj F p) 1
 rw [one_smul] at he
 let v:Place F := .infinite (IPlace.equivInfinite.symm w₀)
 suffices p=q by rwa [this]
 rcases le_total (p.down F v) (q.down F v) with h|h
 · exact eq_of_le_of_width_ge (le_of_archProj hp hq (by simp [fp,fq]) he.symm h) (by rw [wp,wq])
 · exact (eq_of_le_of_width_ge (le_of_archProj hq hp (by simp [fp,fq]) he h)
    (by rw [wp,wq])).symm
lemma principal_finite (v:FPlace F):
  ∃ a:F,a≠0∧(growth a).down F (.finite v)<0 ∧
   ∀ w≠v,(growth a).down F (.finite w)=0:=by
 let I:nonZeroDivisors (Ideal (𝓞 F)):=
  ⟨v.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr v.toPrime.ne_bot⟩
 have h:ClassGroup.mk0 (I^classNumber F)=1:=by
  rw [map_pow]; exact pow_card_eq_one
 obtain ⟨⟨a,ha⟩⟩:=(ClassGroup.mk0_eq_one_iff (I^classNumber F).property).mp h
 have ha0:(a:F)≠0:=by
  apply RingOfIntegers.coe_ne_zero_iff.mpr
  intro e
  apply nonZeroDivisors.coe_ne_zero (I^classNumber F)
  simp [ha,e]
 change v.asIdeal^classNumber F=Ideal.span {a} at ha
 refine ⟨a,ha0, ?_,fun w hw => ?_⟩
 · rw [down_growth]
   apply Real.log_neg (v.abs.pos_iff.mpr ha0)
   rw [v.abs_lt_one_iff_mem, ← Ideal.span_singleton_le_iff_mem, ← ha]
   exact Ideal.pow_le_self (classNumber_ne_zero _)
 · rw [down_growth]
   suffices w.abs (a:F)=1 from congrArg Real.log this |>.trans Real.log_one
   refine (w.abs_le_one a).eq_of_not_lt fun hlt => hw ?_
   rw [w.abs_lt_one_iff_mem, ← Ideal.span_singleton_le_iff_mem, ← ha] at hlt
   exact FPlace.asIdeal_injective (v.toPrime.isMaximal.eq_of_le w.toPrime.isMaximal.ne_top
    (Ideal.IsPrime.le_of_pow_le hlt)).symm
private lemma bal (s:Finset (FPlace F)) (hp:p.Valid F) (wp:p.width=0)
  (fp : ∀ w∉s,p.down F (.finite w)=0):Bal F p:=by
 classical
 induction s using Finset.induction_on generalizing p with
 | empty => exact bal_arch hp wp (by simpa using fp)
 | @insert v s _ ih =>
   obtain ⟨a,ha,hv,hf⟩:=principal_finite v
   let q:=(p.down F (.finite v)/(growth a).down F (.finite v))•growth a
   have hq:q.Valid F:=(valid_growth a).smul _
   have fq (w) (hw:w≠v):q.down F (.finite w)=0:=by simp [q,hf w hw]
   have eq:(p-q).down F (.finite v)=0:=by simp [q,hv.ne]
   have h:=ih (hp.sub hq) (by simp [q,wp]) (by
    intro w hw
    by_cases he:w=v
    · rwa [he]
    rw [down_sub,fp w (by simp [he,hw]),fq w he,sub_zero])
   rw [← sub_add_cancel p q]
   apply bal_add (hp.sub hq) hq h (bal_principal a ha _)
   exact fun w => (em (w=v)).imp (fun e => by rwa [e]) (fq w)
lemma balance_spec (hp:p.Valid F) (hw:p.width=0):Balance p F (balance F p):=by
 have hs:=(p.finite_support_down F).preimage (f:=Place.finite) (fun _ _ _ _ => Place.finite.inj)
 have h : ∃ a,Balance p F a:=bal hs.toFinset hp hw (by simp)
 unfold balance
 split
 · subst p; exact bal_zero
 exact h.choose_spec
lemma integral_of_abs {x:Qbar} (h : ∀ v:AbsPlace, ¬v.IsArch → v.abs x≤1):
  IsIntegral ℤ x:=by
 obtain ⟨F,x,rfl⟩:=Level.exists_coe x
 rw [show (x:Qbar)=algebraMap F Qbar x from rfl]
 apply (isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mpr
 have hx:=IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
  (R:=𝓞 F) F x (by
   intro w
   obtain ⟨v,rfl⟩:=FPlace.equivPrime.surjective w
   apply (v.norm_le_one_iff x).mp
   specialize h _ (AbsPlace.not_isArch_of_res (F.res_above (.finite v)))
   rwa [AbsPlace.abs_coe,Level.res_above] at h)
 obtain ⟨y,rfl⟩:=hx
 exact y.property
lemma integral {a:ℕ → Qbar} (h:Balance p F a)
  {w:ℝ} (hp:p≤w•Pole.H) (k):IsIntegral ℤ (a k):=by
 apply integral_of_abs
 intro v hv
 apply (h.finite k v hv).1
 exact (hp _).trans (by simp [H_inl,hv])
lemma scalarBound (σ:Scale) {a:ℕ → Qbar} (h:Balance p F a):
  ScalarBound σ F p (fun n => a (σ.k n)) where
 mem:=Eventually.of_forall fun _ _ => h.mem _
 outside:=by
  classical
  refine ⟨insert (.infinite ratInf) p.finite_baseSupport.toFinset,
   Eventually.of_forall fun n _ v hv => ?_⟩
  simp only [Finset.mem_insert,Set.Finite.mem_toFinset,not_or] at hv
  apply (h.finite _ v hv.1).1
  exact le_of_eq (by_contra fun hn => hv.2 (mem_baseSupport hn))
 point v ε hε:=by
  obtain ⟨b,_,_,he⟩:=h.error
  filter_upwards [σ.mul_rad_le (lt_add_of_pos_right (p (.inl v)) hε)
   (Real.exp (b (.inl v)))] with n hn i
  apply le_trans _ hn
  rw [Scale.rad, ← Real.exp_add, ← Real.log_le_iff_le_exp (v.abs.pos_iff.mpr (h.nonzero _))]
  specialize he (σ.k n) (.inl v)
  rw [abs_apply,sub_apply,growth_inl,Pole.smul_apply] at he
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans he)
lemma inv {a:ℕ → Qbar} (h:Balance p F a):Balance (-p) F (fun n => (a n)⁻¹) where
 nonzero _:=inv_ne_zero (h.nonzero _)
 mem _:=F.toIntermediateField.inv_mem (h.mem _)
 error:=by
  obtain ⟨b,hb,hb0,he⟩:=h.error
  refine ⟨b,hb,hb0,fun k => ?_⟩
  rw [growth_inv,smul_neg, ← neg_sub',abs_neg]
  exact he k
 finite k v hv:=by
  have hpos:=v.abs.pos_iff.mpr (h.nonzero k)
  rw [map_inv₀,inv_le_one₀ hpos,one_le_inv₀ hpos,neg_apply,neg_nonpos,neg_nonneg]
  exact (h.finite k v hv).symm
lemma scalarBound_inv (σ:Scale) {a:ℕ → Qbar} (h:Balance p F a):
  ScalarBound σ F (-p) (fun n => (a (σ.k n))⁻¹):=
 scalarBound σ (inv h)
open Topology
variable {σ:Scale} {I:ℕ → Type} {x : ∀ n,I n → Qbar}
private lemma k_pos (σ:Scale) (n):0<(σ.k n:ℝ):=by exact_mod_cast σ.k_pos n
lemma fits_expansion (hx:Bound σ F p x) (hp:p.Valid F):
  ∃ b:Pole,b.Valid F∧0≤b ∧ ∃ m:ℕ → ℕ,
   Tendsto (fun n => (m n:ℝ)/σ.k n) σ.f (𝓝 0) ∧
   ∀ᶠ n in σ.f, ∀ i,((σ.k n:ℝ)•p+(m n:ℝ)•b).Fits (x n i):=by
 classical
 obtain ⟨s,hs⟩:=hx.outside
 let t:=s∪p.finite_baseSupport.toFinset
 let b := ∑ w∈t,atBase w
 have hb:0≤b:=Finset.sum_nonneg fun _ _ => atBase_nonneg _
 refine ⟨b,⟨IsPin.sum (fun _ _ => isPin_atBase _),
  AtLevel.sum (fun _ _ => atLevel_atBase _ F)⟩,hb, ?_⟩
 let P n (a:ℕ) := ∀ i,((σ.k n:ℝ)•p+(a:ℝ)•b).Fits (x n i)
 have hP (ε:ℝ) (hε:0<ε) : ∀ᶠ n in σ.f,P n ⌈σ.k n*ε⌉₊ := by
  have hh : ∀ᶠ n in σ.f, ∀ w∈t, ∀ v:{v:Place F // v.below ℚ=w}, ∀ i,
    ‖localize F v (x n i)‖ ≤ σ.rad n (p.down F v+ε):=
   (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => hx.loc _ ε hε
  filter_upwards [hs,hh,hx.mem] with n hs hh hm i v
  rw [add_apply,Pole.smul_apply,Pole.smul_apply]
  by_cases hv:v.base∈t
  · rw [← norm_localize F v (hm i), ← hp.2.down_res,sum_apply,
     Finset.sum_eq_single_of_mem v.base hv,atBase_inl,ite_eq_left rfl,mul_one]
    · apply (hh _ hv ⟨_,v.below F⟩ i).trans
      change σ.rad n (p.down F (v.res F)+ε)≤_
      rw [Scale.rad,mul_add]
      exact Real.exp_le_exp.mpr (add_le_add le_rfl (Nat.le_ceil _))
    · intro w _ hw; simp [atBase_inl,Ne.symm hw]
  · have hon:v.base∉s∧v.base∉p.baseSupport:=by simpa [t] using hv
    have he:p (.inl v)=0:=by_contra fun hn => hon.2 (mem_baseSupport hn)
    rw [he,mul_zero,zero_add]
    exact (hs i v hon.1).trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hb _)))
 let m n:=if h : ∃ a,P n a then Nat.find h else 0
 refine ⟨m,?_,?_⟩
 · refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n =>
    hc.trans_le (by positivity),fun c hc => ?_⟩
   filter_upwards [hP _ (half_pos hc),
    (σ.k_real.atTop_mul_const (half_pos hc)).eventually (eventually_ge_atTop 1)] with n hn hk
   rw [div_lt_iff₀ (k_pos σ n)]
   have hmn:m n ≤ ⌈σ.k n*(c/2)⌉₊ := by
    have : ∃ a,P n a:=⟨_,hn⟩
    rw [show m n=Nat.find this from dite_eq_left this]
    exact Nat.find_min' _ hn
   exact (Nat.cast_le (α:=ℝ)).mpr hmn |>.trans_lt
    ((Nat.ceil_lt_add_one (by positivity)).trans_le (by linarith))
 · filter_upwards [hP 1 one_pos] with n hn
   have : ∃ a,P n a:=⟨_,hn⟩
   change P n (m n)
   rw [show m n=Nat.find this from dite_eq_left this]
   exact Nat.find_spec this
lemma eventually_zero (hx:Bound σ F p x) (hp:p.Valid F) (h:p.width<0):
  ∀ᶠ n in σ.f,x n=0:=by
 obtain ⟨b,vb,_,m,hm,hx⟩:=fits_expansion hx hp
 have hh:=hm.mul_const b.width
 rw [zero_mul] at hh
 filter_upwards [hx,hh.eventually (gt_mem_nhds (neg_pos.mpr h))] with n hx hh
 funext i
 by_contra hne
 have hw:=(hx i).width_nonneg hne
 rw [((hp.1.smul _).add (vb.1.smul _)).pin_eq,width_add,width_smul,width_smul] at hw
 rw [div_mul_eq_mul_div,div_lt_iff₀ (k_pos σ n)] at hh
 linarith
lemma of_fits_expansion (hm : ∀ᶠ n in σ.f, ∀ i,x n i∈F.toIntermediateField)
  {m:ℕ → ℕ} (h:Tendsto (fun n => (m n:ℝ)/σ.k n) σ.f (𝓝 0))
  (hx : ∀ᶠ n in σ.f, ∀ i,((σ.k n:ℝ)•p+(m n:ℝ)•q).Fits (x n i)):
  Bound σ F p x where
 mem:=hm
 point v ε hε:=by
  have hh:=h.mul_const (q (.inl v))
  rw [zero_mul] at hh
  filter_upwards [hx,hh.eventually (gt_mem_nhds hε)] with n hx hh i
  rw [div_mul_eq_mul_div,div_lt_iff₀ (k_pos σ n),mul_comm ε] at hh
  apply (hx i v).trans
  rw [Scale.rad,mul_add,add_apply,Pole.smul_apply,Pole.smul_apply]
  exact Real.exp_le_exp.mpr (add_le_add le_rfl hh.le)
 outside:=by
  refine ⟨(p.finite_baseSupport.union q.finite_baseSupport).toFinset, ?_⟩
  filter_upwards [hx] with n hx i v hv
  simp only [Set.Finite.mem_toFinset,Set.mem_union,not_or] at hv
  have hp:p (.inl v)=0:=by_contra fun hn => hv.1 (mem_baseSupport hn)
  have hq:q (.inl v)=0:=by_contra fun hn => hv.2 (mem_baseSupport hn)
  simpa [hp,hq] using hx i v
private lemma clearPlaces (F:Level) (p:Pole):
  ∃ d:ℕ,0<d ∧ ∀ v:FPlace F,v.abs d≤Real.exp (-p.down F (.finite v)):=by
 classical
 let s:=((p.finite_support_down F).preimage (f:=Place.finite)
  (fun _ _ _ _ => Place.finite.inj)).toFinset
 have h (v:FPlace F) : ∃ a:ℕ,0<a∧v.abs a≤Real.exp (-p.down F (.finite v)):=by
  have hp:v.abs v.p.val<1:=by
   rw [v.abs_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (Real.exp_pos (-p.down F (.finite v))) hp
  exact ⟨_,pow_pos v.p.property.pos n,by simpa using hn.le⟩
 choose a ha hv using h
 refine ⟨∏ v∈s,a v,Finset.prod_pos fun _ _ => ha _,fun v => ?_⟩
 have hk (k:ℕ):v.abs k≤1:=by simpa using v.abs_le_one k
 by_cases he:p.down F (.finite v)=0
 · simpa [he] using hk (∏ v∈s,a v)
 have hs:v∈s:=by simpa [s]
 obtain ⟨k,hk'⟩:=Finset.dvd_prod_of_mem a hs
 rw [hk',Nat.cast_mul,map_mul]
 exact (mul_le_of_le_one_right (v.abs.nonneg _) (hk k)).trans (hv v)
lemma clearPole (hp:p.Valid F):
  ∃ (d:ℕ) (w:ℝ),0<d∧growth d+p≤w•H:=by
 obtain ⟨d,hd,h⟩:=clearPlaces F p
 let q:=growth d+p
 obtain ⟨w,hw⟩:=(Set.finite_range fun v => q.down F (.infinite v)).bddAbove
 refine ⟨d,w,hd,?_⟩
 have he:((d:F):Qbar)=d:=map_natCast F.toIntermediateField.val _
 have vd:(growth d).Valid F:=by rw [← he]; exact valid_growth _
 apply le_of_down (vd.add hp) (Valid.H.smul _)
 intro v
 rw [down_smul,down_eq H,H_inl]
 cases v with
 | infinite v =>
   rw [ite_eq_left (AbsPlace.isArch_of_res (F.res_above _)),mul_one]
   exact hw (Set.mem_range_self v)
 | finite v =>
   rw [ite_eq_right (AbsPlace.not_isArch_of_res (F.res_above _)),mul_zero,down_add,
     ← he,down_growth, ← le_sub_iff_add_le,zero_sub]
   exact (Real.log_le_iff_le_exp (v.abs.pos_iff.mpr (by exact_mod_cast hd.ne'))).mpr (h v)
lemma integral_fits {x:Qbar} {w:ℝ} (hx:(w•H).Fits x):IsIntegral ℤ x:=by
 apply integral_of_abs
 intro v hv
 simpa [H_inl,hv] using hx v
lemma clear_small {w:ℝ} (hx:Bound σ F (w•Pole.H) x):
  ∃ d:ℕ → ℕ,(∀ n,0<d n)∧Slow σ d ∧
   ScalarBound σ F 0 (fun n => d n)∧ScalarBound σ F 0 (fun n => (d n:Qbar)⁻¹) ∧
   ∀ᶠ n in σ.f, ∀ i,IsIntegral ℤ ((d n:Qbar)*x n i):=by
 obtain ⟨b,vb,_,m,hm,hx⟩:=fits_expansion hx (Valid.H.smul _)
 obtain ⟨d,u,hd,hdb⟩:=clearPole vb
 have h (a:Qbar) (ha:a∈F.toIntermediateField):
   ScalarBound σ F 0 (fun n => a^m n):=by
  refine of_fits_expansion (q:=growth a) (Eventually.of_forall fun _ _ => pow_mem ha _) hm ?_
  exact Eventually.of_forall fun n _ => by simpa [Nat.cast_smul_eq_nsmul] using (Fits.self a).pow (m n)
 refine ⟨fun n => d^m n,fun _ => pow_pos hd _,Slow.iff_tendsto.mpr ?_, ?_, ?_, ?_⟩
 · simpa [Real.log_pow,div_mul_eq_mul_div] using hm.mul_const (Real.log d)
 · simpa using h d (natCast_mem _ _)
 · simpa using h _ (F.toIntermediateField.inv_mem (natCast_mem _ d))
 · filter_upwards [hx] with n hx i
   rw [Nat.cast_pow]
   apply integral_fits (w:=σ.k n*w+m n*u)
   apply (((Fits.self _).pow _).mul (hx i)).mono
   rw [← Nat.cast_smul_eq_nsmul ℝ,add_left_comm, ← smul_add,add_smul,mul_smul,mul_smul]
   exact add_le_add le_rfl (smul_le_smul_of_nonneg_left hdb (Nat.cast_nonneg _))
lemma scale {a:ℕ → Qbar} (ha:ScalarBound σ F p a) (hx:Bound σ F q x):
  Bound σ F (p+q) (fun n i => a n*x n i):=
 (ha.reindex (fun _ _ => ())).mul hx
lemma clear_large (hx:Bound σ F p x) (hp:p.Valid F):
  ∃ (w:ℝ) (d:ℕ → ℕ),(∀ n,0<d n) ∧
   ScalarBound σ F (w•Pole.H) (fun n => d n) ∧
   Bound σ F (w•Pole.H) (fun n i => (d n:Qbar)*x n i) ∧
   ∀ᶠ n in σ.f, ∀ i,IsIntegral ℤ ((d n:Qbar)*x n i):=by
 obtain ⟨d,w,hd,hw⟩:=clearPole (hp.sup Valid.zero)
 have h:ScalarBound σ F (growth d) (fun n => (d:Qbar)^σ.k n):=by
  refine of_fits_expansion (m:=0) (q:=0)
   (Eventually.of_forall fun _ _ => pow_mem (natCast_mem _ _) _) (by simp) ?_
  exact Eventually.of_forall fun n _ => by
   simpa [Nat.cast_smul_eq_nsmul] using (Fits.self d).pow (σ.k n)
 have hy:=(scale h (hx.mono le_sup_left)).mono hw
 have h':=h.mono ((le_add_of_nonneg_right le_sup_right).trans hw)
 obtain ⟨c,hc,_,hb,_,hi⟩:=clear_small hy
 refine ⟨w,fun n => c n*d^σ.k n,fun _ => mul_pos (hc _) (pow_pos hd _), ?_, ?_, ?_⟩
 · simpa using scale hb h'
 · simpa [mul_assoc] using scale hb hy
 · simpa [mul_assoc] using hi
end CurveBSD.BSD.P2.Count.BalanceProof
end
section
open CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open CategoryTheory Limits SharedCat
open scoped MonoidalCategory
universe u
structure TensorCat where
 carrier:Type u
 [cat:SmallCategory carrier]
 [ab:Abelian carrier]
 [lin:Linear ℚ carrier]
 [mon:MonoidalCategory carrier]
 [sym:SymmetricCategory carrier]
 [len:Length carrier]
 [complete:Length.Complete carrier]
 [mul:Length.Multiplicative carrier]
 [exactTensor:TensorExact carrier]
namespace TensorCat
instance:CoeSort TensorCat (Type u):=⟨carrier⟩
noncomputable instance projection1882L36p1:BsdAux.TypeOf (@cat) := @cat
noncomputable instance projection1882L36p2:BsdAux.TypeOf (@ab) := @ab
noncomputable instance projection1882L36p3:BsdAux.TypeOf (@lin) := @lin
noncomputable instance projection1882L36p4:BsdAux.TypeOf (@mon) := @mon
noncomputable instance projection1882L36p5:BsdAux.TypeOf (@sym) := @sym
noncomputable instance projection1882L36p6:BsdAux.TypeOf (@len) := @len
noncomputable instance projection1882L36p7:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection1882L36p8:BsdAux.TypeOf (@mul) := @mul
noncomputable instance projection1882L36p9:BsdAux.TypeOf (@exactTensor) := @exactTensor
abbrev of (C:Type u) [SmallCategory C] [Abelian C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C] [Length C]
  [Length.Complete C] [Length.Multiplicative C] [TensorExact C]:
  TensorCat:=⟨C⟩
end TensorCat
structure TensorEmb (C D:Type u)
  [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [SymmetricCategory C]
  [SmallCategory D] [Abelian D] [Length D] [MonoidalCategory D] [SymmetricCategory D] where
 F:C ⥤ D
 [lim:PreservesFiniteLimits F]
 [colim:PreservesFiniteColimits F]
 [braided:F.Braided]
 len_obj (X:C):len (F.obj X)=len X
namespace TensorEmb
noncomputable instance projection1882L57p1:BsdAux.TypeOf (@lim) := @lim
noncomputable instance projection1882L57p2:BsdAux.TypeOf (@colim) := @colim
noncomputable instance projection1882L57p3:BsdAux.TypeOf (@braided) := @braided
variable {C D E:Type u}
variable [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [SymmetricCategory C]
variable [SmallCategory D] [Abelian D] [Length D] [MonoidalCategory D] [SymmetricCategory D]
variable [SmallCategory E] [Abelian E] [Length E] [MonoidalCategory E] [SymmetricCategory E]
def refl (C:Type u) [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [SymmetricCategory C]:
  TensorEmb C C where
 F:=𝟭 C
 len_obj _:=rfl
def trans (L:TensorEmb C D) (R:TensorEmb D E):TensorEmb C E where
 F:=L.F ⋙ R.F
 lim:=comp_preservesFiniteLimits _ _
 colim:=comp_preservesFiniteColimits _ _
 len_obj X:=(R.len_obj _).trans (L.len_obj X)
end TensorEmb
end CurveBSD.BSD.P2.Gauss
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped ZeroObject
namespace CategoryTheory.IsSES
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C} {i:X ⟶ Y} {p:Y ⟶ Z}
def isoOfProjective (s:IsSES i p) [Projective Z]:Y ≅ X ⊞ Z:=
 have:Projective s.sc.X₃:=inferInstanceAs (Projective Z)
 s.shortExact.splittingOfProjective.isoBinaryBiproduct
lemma baseChange (s:IsSES i p) {Y' Z':C}
  {r:Y' ⟶ Y} {p':Y' ⟶ Z'} {t:Z' ⟶ Z} (h:IsPullback r p' p t):
  ∃ i',IsSES i' p'∧i' ≫ r=i:=by
 have:=s.mono
 have:=s.epi
 obtain ⟨i',h₁,h₂⟩:=h.exists_lift i 0 (by rw [s.zero,zero_comp])
 have:=mono_of_mono_fac h₁
 refine ⟨i',⟨.of_isKernel h₂ (KernelFork.IsLimit.ofι' _ _ ?_),this,
  epi_of_epi_fac h.isoPullback_inv_snd⟩,h₁⟩
 intro A k hk
 refine ⟨s.lift (k ≫ r) (by rw [Category.assoc,h.w, ← Category.assoc,hk,zero_comp]),
  h.hom_ext ?_ ?_⟩
 · rw [Category.assoc,h₁,s.lift_f]
 · rw [Category.assoc,h₂,comp_zero,hk]
lemma stabilizeRight (s:IsSES i p) (Q:C):
  IsSES (i ≫ biprod.inl) (biprod.map p (𝟙 Q)):=by
 have:=s.mono
 have:=s.epi
 refine ⟨.of_isKernel (by simp [s.zero_assoc]) (KernelFork.IsLimit.ofι' _ _ ?_),
  inferInstance,inferInstance⟩
 intro A k hk
 have hk₁:(k ≫ biprod.fst) ≫ p=0:=by
  simpa using hk =≫ biprod.fst
 have hk₂:k ≫ biprod.snd=0:=by
  simpa using hk =≫ biprod.snd
 refine ⟨s.lift (k ≫ biprod.fst) hk₁, ?_⟩
 ext
 · simp [s.lift_f]
 · simp [hk₂]
end CategoryTheory.IsSES
namespace BSD.SharedCat
structure ProjectiveWeight (C:Type u) [Category.{v} C] [Abelian C]
  (G:Type*) [AddCommGroup G] where
 val:C → G → Prop
 zero:val 0 0
 projective {X a}:val X a → Projective X
 iso {X Y a}:val X a → (X ≅ Y) → val Y a
 unique {X a b}:val X a → val X b → a=b
 add {X Y a b}:val X a → val Y b → val (X ⊞ Y) (a+b)
namespace ProjectiveWeight
variable {C:Type u} [Category.{v} C] [Abelian C]
 {G:Type*} [AddCommGroup G] (w:ProjectiveWeight C G)
inductive Euler:ℕ → C → G → Prop
| basic {X a} (h:w.val X a):Euler 0 X a
| step {n} {X P K:C} {a b c} {i:K ⟶ P} {p:P ⟶ X}
   (s:IsSES i p) (hP:w.val P b) (hK:Euler n K c) (h:b=c+a):
   Euler (n+1) X a
namespace Euler
variable {w} {n:ℕ} {X Y Z:C} {a b c:G}
lemma iso (hX:w.Euler n X a) (e:X ≅ Y):w.Euler n Y a:=by
 cases hX with
 | basic h => exact basic (w.iso h e)
 | @step _ _ P K _ _ _ i p s hP hK h =>
   have:IsSES i (p ≫ e.hom):=
    s.of_iso (.refl K) (.refl P) e (by simp) (by simp)
   exact step this hP hK h
lemma stabilize (hX:w.Euler n X a) (hY:w.val Y b):
  w.Euler n (X ⊞ Y) (a+b):=by
 cases hX with
 | basic h => exact basic (w.add h hY)
 | step s hP hK h =>
   exact step (s.stabilizeRight Y) (w.add hP hY) hK (by rw [h,add_assoc])
private def Additive (w:ProjectiveWeight C G) (n m k:ℕ):Prop:=
 ∀ ⦃X Y Z:C⦄ ⦃a b c i p⦄,w.Euler n X a → w.Euler m Y b → w.Euler k Z c →
  IsSES (i:X ⟶ Y) (p:Y ⟶ Z) → b=a+c
private lemma rotate {m k:ℕ} (ih:Additive w k n m):
  Additive w n m (k+1):=by
 intro X Y Z a b c i p hX hY hZ s
 cases hZ with
 | @step _ _ P K _ d e j q t hP hK h =>
   have:=w.projective hP
   obtain ⟨_,s',_⟩:=s.baseChange (.of_hasPullback p q)
   obtain ⟨_,t',_⟩:=t.baseChange (IsPullback.of_hasPullback p q).flip
   have h':=ih hK ((hX.stabilize hP).iso s'.isoOfProjective.symm) hY t'
   rw [h,add_left_comm] at h'
   exact add_left_cancel h'.symm
private lemma additive:Additive w n n n:=by
 induction n with
 | zero =>
   rintro X Y Z a b c i p ⟨hX⟩ ⟨hY⟩ ⟨hZ⟩ s
   have:=w.projective hZ
   exact w.unique hY (w.iso (w.add hX hZ) s.isoOfProjective.symm)
 | succ _ ih => exact rotate (rotate (rotate ih))
lemma succ (hX:w.Euler n X a):w.Euler (n+1) X a:=by
 induction hX with
 | @basic X _ h =>
   exact step (.kernel (𝟙 X)) h ((basic w.zero).iso (kernel.ofMono _).symm)
    (zero_add _).symm
 | step s hP _ h ih => exact step s hP ih h
lemma mono (hX : w.Euler n X a) {m : ℕ} (h : n ≤ m) : w.Euler m X a := by
 induction h with
 | refl => exact hX
 | step _ ih => exact ih.succ
lemma exact {m k:ℕ} (hX:w.Euler n X a) (hY:w.Euler m Y b)
  (hZ:w.Euler k Z c) {i:X ⟶ Y} {p:Y ⟶ Z} (s:IsSES i p):
  b=a+c:=
 additive (n:=n+m+k) (hX.mono (by omega)) (hY.mono (by omega)) (hZ.mono (by omega)) s
lemma unique {m:ℕ} (h₁:w.Euler n X a) (h₂:w.Euler m X b):a=b:=by
 simpa using ((basic w.zero).iso (kernel.ofMono _).symm).exact h₁ h₂ (.kernel (𝟙 X))
end Euler
def len [PartialOrder G] (l:C → G) (hl : ∀ X, ∃ n,w.Euler n X (l X))
  (hl' : ∀ X,0≤l X):Len C G where
 toFun:=l
 nonneg':=hl'
 zero' h:=(hl _).choose_spec.unique ((Euler.basic w.zero).iso ((isZero_zero C).iso h))
 iso' e:=((hl _).choose_spec.iso e).unique (hl _).choose_spec
 exact' h:=Euler.exact (hl _).choose_spec (hl _).choose_spec (hl _).choose_spec h.ses
end ProjectiveWeight
namespace FP
variable {E:Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] [HasFiniteLimits E]
 {G:Type*} [AddCommGroup G] [PartialOrder G]
noncomputable local instance projection2283L184p1:BsdAux.TypeOf (@HasBinaryBiproducts.of_hasBinaryProducts) := @HasBinaryBiproducts.of_hasBinaryProducts
structure Admissible (l:E → G):Prop where
 iso {P Q:E} (e:P ≅ Q):l P=l Q
 add (P Q:E):l (P ⊞ Q)=l P+l Q
 kernel {P Q:E} (f:P ⟶ Q):0≤l Q-(l P-l (Limits.kernel f))
namespace Admissible
variable {l:E → G} (h:Admissible l)
def weight (h:Admissible l):ProjectiveWeight (FP E) G where
 val X a := ∃ P,Nonempty ((y E).obj P ≅ X)∧a=l P
 zero:=by
  refine ⟨0,⟨((y E).map_isZero (isZero_zero E)).iso (isZero_zero _)⟩, ?_⟩
  have hz:IsZero ((0:E) ⊞ (0:E)):=by simp [isZero_zero]
  exact add_left_cancel (((add_zero _).trans (h.iso ((isZero_zero E).iso hz))).trans (h.add 0 0))
 projective:=by
  rintro _ _ ⟨P,⟨e⟩,_⟩
  exact Projective.of_iso e inferInstance
 iso:=by
  rintro _ _ _ ⟨P,⟨e⟩,rfl⟩ e'
  exact ⟨P,⟨e ≪≫ e'⟩,rfl⟩
 unique:=by
  rintro _ _ _ ⟨_,⟨e⟩,rfl⟩ ⟨_,⟨e'⟩,rfl⟩
  exact h.iso ((y E).preimageIso (e ≪≫ e'.symm))
 add:=by
  rintro _ _ _ _ ⟨P,⟨e⟩,rfl⟩ ⟨Q,⟨e'⟩,rfl⟩
  have:=preservesBinaryBiproducts_of_preservesBinaryProducts (y E)
  exact ⟨P ⊞ Q,⟨(y E).mapBiprod P Q ≪≫ biprod.mapIso e e'⟩,(h.add P Q).symm⟩
lemma weight_y (P:E):h.weight.val ((y E).obj P) (l P):=
 ⟨P,⟨.refl _⟩,rfl⟩
lemma euler_image {P Q:E} (f:P ⟶ Q):
  h.weight.Euler 1 (image ((y E).map f)) (l P-l (Limits.kernel f)):=by
 let g:=(y E).map f
 refine .step (.kernel (factorThruImage g)) (h.weight_y P) ?_
  (add_sub_cancel _ _).symm
 refine (ProjectiveWeight.Euler.basic (h.weight_y _)).iso (PreservesKernel.iso (y E) f ≪≫ ?_)
 exact eqToIso (by congr; exact (image.fac g).symm) ≪≫ kernelCompMono _ (image.ι g)
lemma euler (X:FP E):
  h.weight.Euler 2 X (l X.gen-(l X.rel-l (Limits.kernel X.d))):=by
 let g:=(y E).map X.d
 have s:IsSES (image.ι g) X.π:=by
  refine ⟨(exactPair_epi_comp_iff (factorThruImage g)).mp ?_,inferInstance,inferInstance⟩
  rw [image.fac]
  exact .of_isCokernel _ X.presentation
 exact .step s (h.weight_y X.gen) (h.euler_image X.d) (add_sub_cancel _ _).symm
def len (h:Admissible l):Len (FP E) G:=
 h.weight.len _ (fun X => ⟨_,h.euler X⟩) (fun X => h.kernel X.d)
lemma len_y (P:E):h.len ((y E).obj P)=l P:=
 (h.euler ((y E).obj P)).unique (.basic (h.weight_y _))
end Admissible
end FP
end BSD.SharedCat
end CurveBSD
end
end
