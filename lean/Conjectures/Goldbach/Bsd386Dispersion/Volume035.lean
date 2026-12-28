import Conjectures.Goldbach.Bsd386Dispersion.Volume020
import Conjectures.Goldbach.Bsd386Dispersion.Volume021
import Conjectures.Goldbach.Bsd386Dispersion.Volume032
import Conjectures.Goldbach.Bsd386Dispersion.Volume033
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalRing
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace BSD.Common.Sch
local instance (n:ℕ):MorphismProperty.RespectsIso
  (@SmoothOfRelativeDimension n:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@Etale:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {ι:Type}
namespace AffineSpace
def equiv (f:R →+* T):(ι → T) ≃ (spec (C (σ:=ι))).pt f where
 toFun x:=⟨eval₂Hom f x,by ext; simp⟩
 invFun j i:=j.val (X i)
 left_inv x:=funext fun _ => by simp
 right_inv j:=Subtype.ext (ringHom_ext
  (fun r => by simpa using RingHom.congr_fun j.property.symm r) (fun i => by simp))
end AffineSpace
abbrev affineSpace (R:Type) [CommRing R] (ι:Type):Sch R where
 pt {T} _ _:=ι → T
 map j _ x:=j∘x
 representable:=⟨.affine C AffineSpace.equiv (by
  intro S T _ _ f g j w x
  subst g
  exact (comp_eval₂Hom f x j).symm)⟩
namespace AffineSpace
lemma map_apply {f:R →+* S} {g:R →+* T} (j:S →+* T) (w:j.comp f=g)
  (x:(affineSpace R ι).pt f) (i:ι):
  (affineSpace R ι).map j w x i=j (x i):=rfl
abbrev generic (R:Type) [CommRing R] (ι:Type):
  (affineSpace R ι).pt (C (σ:=ι)):=X
instance:IsIso ((affineSpace R ι).probe (generic R ι)):=by
 rw [prop_probe_iff (@IsIso _ _),isIso_scheme_iff,isIso_iff_app]
 exact fun f => (equiv f).symm.bijective
variable (R ι) in
def presentation:Algebra.SubmersivePresentation R (MvPolynomial ι R) ι Empty where
 val:=X
 σ':=id
 aeval_val_σ':=by simp
 relation:=Empty.elim
 span_range_relation_eq_ker:=by
  rw [Set.range_eq_empty,Ideal.span_empty]
  symm
  change RingHom.ker (aeval (R:=R) (X (R:=R) (σ:=ι)))=⊥
  rw [← RingHom.injective_iff_ker_eq_bot]
  rw [aeval_X_left]
  exact Function.injective_id
 map:=Empty.elim
 map_inj:=Function.injective_of_subsingleton _
 jacobian_isUnit:=by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,Matrix.det_isEmpty,map_one]
  exact isUnit_one
lemma standard_C [Finite ι]:
  RingHom.IsStandardSmoothOfRelativeDimension (Nat.card ι) (C (R:=R) (σ:=ι)):=
 (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr
  ((presentation R ι).isStandardSmoothOfRelativeDimension
   (by simp [Algebra.Presentation.dimension]))
instance [Finite ι]:
  SmoothOfRelativeDimension (Nat.card ι) (affineSpace R ι).scheme.hom:=by
 rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (Nat.card ι))
  ((affineSpace R ι).probe (generic R ι)),probe_over]
 apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)).mpr
 exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ standard_C
instance (n:ℕ):SmoothOfRelativeDimension n (affineSpace R (Fin n)).scheme.hom:=by
 simpa using (inferInstance:
  SmoothOfRelativeDimension (Nat.card (Fin n)) (affineSpace R (Fin n)).scheme.hom)
instance [Finite ι]:Smooth (affineSpace R ι).scheme.hom:=
 SmoothOfRelativeDimension.smooth (Nat.card ι) _
variable {a:R →+* S}
lemma probe_eq (x:(affineSpace R ι).pt a):
  (affineSpace R ι).probe x =
   spMap (eval₂Hom a x) ≫ (affineSpace R ι).probe (generic R ι):=by
 rw [← probe_map _ (show (eval₂Hom a x).comp C=a by ext; simp)]
 congr 1
 exact funext fun i => by rw [map_apply]; simp [generic]
lemma etale_probe_iff (x:(affineSpace R ι).pt a):
  Etale ((affineSpace R ι).probe x) ↔ (eval₂Hom a x).Etale:=by
 rw [probe_eq,MorphismProperty.cancel_right_of_respectsIso (@Etale)]
 exact HasRingHomProperty.Spec_iff (P := @Etale)
end AffineSpace
variable {Y Z:Sch R} {f:R →+* S} {n:ℕ}
namespace AffChart
variable (d:Y.AffChart) (ι)
abbrev polyBase:R →+* MvPolynomial ι d.S:=C.comp d.a
abbrev polyPt:(Y.prod (affineSpace R ι)).pt (d.polyBase ι):=
 (Y.map C rfl d.pt,X)
lemma polyPt_square:PtPullback (specMap (a:=d.a) (b:=d.polyBase ι) C rfl)
  ((Y.prod (affineSpace R ι)).ofPt (d.polyPt ι))
  d.hom (Y.prodFst (affineSpace R ι)) where
 w:=by rw [hom,specMap_ofPt,ofPt_comp]
 ext {S} _ f z z' h₁ h₂:=by
  refine Subtype.ext (ringHom_ext (fun s => ?_) (fun i => ?_))
  · exact congrArg (fun t => t.val s) h₁
  · exact congrArg (fun t => t.2 i) h₂
 lift x y h:=by
  let k:=eval₂Hom x.val y.2
  have e:k.comp C=x.val:=by ext; simp [k]
  refine ⟨⟨k,by rw [polyBase, ← RingHom.comp_assoc,e,x.property]⟩,Subtype.ext e,
   Prod.ext ?_ (funext fun i => show k (X i)=_ from by simp [k])⟩
  exact (Y.map_map_eq e d.pt).trans h
abbrev poly:(Y.prod (affineSpace R ι)).AffChart where
 S:=MvPolynomial ι d.S
 a:=d.polyBase ι
 pt:=d.polyPt ι
 openImmersion:=by
  rw [prop_probe_iff (@IsOpenImmersion)]
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
   (d.polyPt_square ι).scheme inferInstance
variable {ι}
variable (c:Z.AffChart)
abbrev toAffine (v:ι → c.S):spec c.a ⟶ affineSpace R ι:=
 (affineSpace R ι).ofPt v
abbrev toRelative (u:Z ⟶ Y) (v:ι → c.S):
  spec c.a ⟶ Y.prod (affineSpace R ι):=
 prodLift (c.hom ≫ u) (c.toAffine v)
lemma etale_toAffine_iff (v:ι → c.S):
  Etale (c.toAffine v).scheme.left ↔ (eval₂Hom c.a v).Etale:=
 (prop_probe_iff (@Etale) _).symm.trans (AffineSpace.etale_probe_iff _)
variable {c d}
end AffChart
lemma exists_eval_etale (h:f.IsStandardSmoothOfRelativeDimension n):
  ∃ v:Fin n → S,(eval₂Hom f v).Etale:=by
 obtain ⟨k,hk,h⟩:=h.exists_etale_mvPolynomial
 subst f
 refine ⟨k∘X, ?_⟩
 have:eval₂Hom (k.comp C) (k∘X)=k:=by ext <;> simp
 rwa [this]
lemma exists_n_standard (h:f.IsStandardSmooth):
  ∃ n,f.IsStandardSmoothOfRelativeDimension n:=by
 let:=f.toAlgebra
 change Algebra.IsStandardSmooth R S at h
 obtain ⟨_,_,_,_,⟨P⟩⟩:=h.out
 exact ⟨_,P.isStandardSmoothOfRelativeDimension rfl⟩
namespace AffChart
variable [IsLocalRing S] {x:Z.pt f} {c:Z.AffChart}
lemma exists_standard [h:Smooth Z.scheme.hom] (hx:c.contains x):
  ∃ (b:Z.AffChart) (n:ℕ),b.contains x∧b≤c ∧
   b.a.IsStandardSmoothOfRelativeDimension n:=by
 obtain ⟨b,hx,hle,hb⟩:=exists_refine hx
  (RingHom.smooth_iff_locally_isStandardSmooth.mp c.smooth)
 obtain ⟨n,e⟩:=exists_n_standard hb
 exact ⟨_,_,hx,hle,e⟩
lemma exists_standard_dim (n:ℕ) [h:SmoothOfRelativeDimension n Z.scheme.hom]
  (hx:c.contains x):
  ∃ b:Z.AffChart,b.contains x∧b≤c∧b.a.IsStandardSmoothOfRelativeDimension n:=
 exists_refine hx (c.ringProp (@SmoothOfRelativeDimension _) h)
variable {u:Z ⟶ Y} {d:Y.AffChart}
end AffChart
variable [IsLocalRing S]
lemma exists_etale_chart (Z:Sch R)
  [Smooth Z.scheme.hom] (x:Z.pt f):
  ∃ (c:Z.AffChart) (n:ℕ) (v:Fin n → c.S),c.contains x ∧
   Etale (c.toAffine v).scheme.left:=by
 obtain ⟨c,hx⟩:=Z.exists_affChart_contains x
 obtain ⟨b,n,hx,-,e⟩:=AffChart.exists_standard hx
 obtain ⟨v,hv⟩:=exists_eval_etale e
 exact ⟨b,n,v,hx,(b.etale_toAffine_iff v).mpr hv⟩
lemma exists_etale_chart_dim (Z:Sch R) (n:ℕ)
  [SmoothOfRelativeDimension n Z.scheme.hom] (x:Z.pt f):
  ∃ (c:Z.AffChart) (v:Fin n → c.S),c.contains x ∧
   Etale (c.toAffine v).scheme.left:=by
 obtain ⟨c,hx⟩:=Z.exists_affChart_contains x
 obtain ⟨b,hx,-,e⟩:=AffChart.exists_standard_dim n hx
 obtain ⟨v,hv⟩:=exists_eval_etale e
 exact ⟨b,v,hx,(b.etale_toAffine_iff v).mpr hv⟩
end BSD.Common.Sch
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
variable {G H J:GS R}
def NatHom.IsIsogeny (u:G ⟶ H):Prop:=
 ∃ (n:ℕ),0<n ∧ ∃ (v:H ⟶ G),u ≫ v=n•𝟙 G∧v ≫ u=n•𝟙 H
abbrev IsIsogeny (u:G ⟶ H):=u.IsIsogeny
def Isogenous (G H:GS R):Prop := ∃ (u:G ⟶ H),u.IsIsogeny
namespace NatHom.IsIsogeny
lemma of_isIso (u:G ⟶ H) [IsIso u]:u.IsIsogeny:=
 ⟨1,by decide,inv u,by simp,by simp⟩
end NatHom.IsIsogeny
namespace Isogenous
lemma of_iso (e:G ≅ H):G.Isogenous H:=⟨_, .of_isIso e.hom⟩
lemma refl (G:GS R):G.Isogenous G:=of_iso (.refl _)
end Isogenous
variable {K L:Type} [Field K] [Field L]
def GeomIsogenous (G H:GS K):Prop:=
 (G.bc (algebraMap K (AlgebraicClosure K))).Isogenous
  (H.bc (algebraMap K (AlgebraicClosure K)))
section
variable {G₁ G₂ G₃:GS K}
namespace GeomIsogenous
lemma refl (G:GS K):G.GeomIsogenous G:=Isogenous.refl _
end GeomIsogenous
end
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
namespace Sch
variable {X Y:Sch R} {f:R →+* S} {g:R →+* T}
lemma specMap_pb (i:S →+* T) (h:i.comp f=g):
  IsPullback ((spec g).probe (specId g)) (spMap i) (specMap i h).scheme.left
   ((spec f).probe (specId f)):=
 .of_horiz_isIso ⟨(probe_ofPt _).trans (probe_map i h (specId f))⟩
lemma PtPullback.probe {u:X ⟶ Y} {y:Y.pt f} {x:X.pt g}
  {i:S →+* T} {h:i.comp f=g}
  (pb:PtPullback (X.ofPt x) (specMap i h) u (Y.ofPt y)):
  IsPullback (X.probe x) (spMap i) u.scheme.left (Y.probe y):=by
 rw [← probe_ofPt, ← probe_ofPt y]
 exact (specMap_pb i h).paste_horiz pb.scheme
lemma lqf_incomparable {A B:Scheme} (w:A ⟶ B) [LocallyQuasiFinite w] {p q:A}
  (sp:p ⤳ q) (h:w p=w q):p=q:=by
 let s:=w ⁻¹' {w q}
 have:DiscreteTopology s:=isDiscrete_iff_discreteTopology.mp
  (w.isDiscrete_preimage_singleton _)
 have:(⟨p,h⟩:s) ⤳ ⟨q,rfl⟩:=Topology.IsInducing.subtypeVal.specializes_iff.mp sp
 exact congrArg Subtype.val this.eq
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
 [AlgebraicGeometry.IsIntegral Y.scheme.left]
namespace NatHom
variable (u:X ⟶ Y) [hd:IsDominant u.scheme.left] [LocallyQuasiFinite u.scheme.left]
lemma generic_of_app {x:X.pt f} (hx:Y.Generic (u.app f x)):X.Generic x:=by
 intro p
 apply Eq.symm
 apply lqf_incomparable u.scheme.left (genericPoint_specializes _)
 rw [(dominant_iff_generic _).mp hd, ← hx p,probe_app]
 rfl
lemma pb_eta:
  PtPullback (X.ofPt X.eta) (specMap _ u.ffMap.comp_algebraMap) u (Y.ofPt Y.eta) where
 w:=by
  rw [ofPt_comp,specMap_ofPt]
  exact congrArg _ u.map_ffMap.symm
 ext h _:=Subtype.ext (X.eta_inj h)
 lift {S} _ {f} x i e:=by
  have:X.Generic x:=u.generic_of_app (e.symm ▸ Y.generic_eta.map _ i.property)
  obtain ⟨j,h,rfl⟩:=this.exists_map_eta
  rw [u.naturality] at e
  have eq:u.app _ X.eta=Y.map _ u.ffMap.comp_algebraMap Y.eta:=u.map_ffMap.symm
  rw [eq,map_map] at e
  exact ⟨⟨j,h⟩,rfl,Subtype.ext (Y.eta_inj e)⟩
lemma genericFiber:
  IsPullback (X.probe X.eta) (spMap u.ffMap.toRingHom) u.scheme.left (Y.probe Y.eta):=
 u.pb_eta.probe
lemma ffMap_prop (P:MorphismProperty Scheme.{0})
  {Q : ∀ {S T:Type},[CommRing S] → [CommRing T] → (S →+* T) → Prop}
  [P.IsStableUnderBaseChange] [HasRingHomProperty P Q] (hu:P u.scheme.left):
  Q u.ffMap.toRingHom:=
 (HasRingHomProperty.Spec_iff (P:=P)).mp
  (MorphismProperty.of_isPullback u.genericFiber hu)
lemma ffMap_finite:
  letI:=u.ffMap.toRingHom.toAlgebra
  Module.Finite Y.ff X.ff:=by
 let:=u.ffMap.toRingHom.toAlgebra
 have:Algebra.QuasiFinite Y.ff X.ff:=
  u.ffMap_prop (@LocallyQuasiFinite) inferInstance
 exact .of_quasiFinite
lemma ffMap_separable [FormallyUnramified u.scheme.left]:
  letI:=u.ffMap.toRingHom.toAlgebra
  Algebra.IsSeparable Y.ff X.ff:=by
 let:=u.ffMap.toRingHom.toAlgebra
 have:Algebra.FormallyUnramified Y.ff X.ff:=
  u.ffMap_prop (@FormallyUnramified) inferInstance
 have:=u.ffMap_finite
 exact Algebra.FormallyUnramified.isSeparable _ _
lemma fiber_generic_equiv (i:Y.ff →+* S) (h:i.comp (algebraMap R Y.ff)=f):
  letI:=u.ffMap.toRingHom.toAlgebra
  letI:=i.toAlgebra
  Nonempty ((X.ff →ₐ[Y.ff] S) ≃ {x // u.app f x=Y.map i h Y.eta}):=by
 let:=u.ffMap.toRingHom.toAlgebra
 let:=i.toAlgebra
 have w (j:X.ff →ₐ[Y.ff] S):j.toRingHom.comp u.ffMap.toRingHom=i:=j.comp_algebraMap
 have k (j:X.ff →ₐ[Y.ff] S):j.toRingHom.comp (algebraMap R X.ff)=f:=by
  rw [← u.ffMap.comp_algebraMap, ← RingHom.comp_assoc]
  exact (congrArg (·.comp (algebraMap R Y.ff)) (w j)).trans h
 have mem (j:X.ff →ₐ[Y.ff] S):
   u.app f (X.map _ (k j) X.eta)=Y.map i h Y.eta:=by
  have eq:u.app _ X.eta=Y.map _ u.ffMap.comp_algebraMap Y.eta:=u.map_ffMap.symm
  rw [u.naturality,eq]
  exact Y.map_map_eq (w j) _
 refine ⟨Equiv.ofBijective (fun j => ⟨_,mem j⟩) ⟨?_,?_⟩⟩
 · intro j j' e
   exact AlgHom.coe_ringHom_injective (X.eta_inj (congrArg Subtype.val e))
 · rintro ⟨x,hx⟩
   obtain ⟨⟨j,kj⟩,e₁,e₂⟩:=u.pb_eta.lift x ⟨i,h⟩ hx
   have e:j.comp u.ffMap.toRingHom=i:=congrArg Subtype.val e₂
   exact ⟨⟨j,DFunLike.congr_fun e⟩,Subtype.ext e₁⟩
variable {Ω:Type} [Field Ω] [IsAlgClosed Ω] {a:R →+* Ω} {y:Y.pt a}
lemma card_fiber_generic (hy:Y.Generic y):
  letI:=u.ffMap.toRingHom.toAlgebra
  Nat.card {x // u.app a x=y}=Field.finSepDegree Y.ff X.ff:=by
 obtain ⟨i,h,rfl⟩:=hy.exists_map_eta
 let:=i.toAlgebra
 let:=u.ffMap.toRingHom.toAlgebra
 have:=u.ffMap_finite
 exact ((Field.finSepDegree_eq_of_isAlgClosed Y.ff X.ff Ω).trans
  (Nat.card_congr (u.fiber_generic_equiv i h).some)).symm
lemma card_fiber_generic_eq (hy:Y.Generic y) [FormallyUnramified u.scheme.left]:
  Nat.card {x // u.app a x=y}=u.genericDegree:=by
 let:=u.ffMap.toRingHom.toAlgebra
 have:=u.ffMap_separable
 exact (u.card_fiber_generic hy).trans (Field.finSepDegree_eq_finrank_of_isSeparable _ _)
lemma card_fiber_generic_mul (hy:Y.Generic y) (q:ℕ) [ExpChar Ω q]:
  ∃ n:ℕ,Nat.card {x // u.app a x=y}*q^n=u.genericDegree:=by
 obtain ⟨i,-⟩:=hy.exists_map_eta
 let:=u.ffMap.toRingHom.toAlgebra
 have:=u.ffMap_finite
 have:=i.expChar i.injective q
 obtain ⟨n,e⟩:=finInsepDegree_eq_pow Y.ff X.ff q
 refine ⟨n, ?_⟩
 rw [u.card_fiber_generic hy, ← e]
 exact Field.finSepDegree_mul_finInsepDegree _ _
end NatHom
lemma finrank_spMap (R S:Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Free R S] [Module.Finite R S] (x:PrimeSpectrum R):
  (spMap (algebraMap R S)).finrank x=Module.finrank R S:=by
 refine (Scheme.Hom.finrank_SpecMap_algebraMap R S x).trans ?_
 rw [Module.rankAtStalk_eq_finrank_of_free]
 simp
namespace NatHom
variable (u:X ⟶ Y) [IsDominant u.scheme.left]
section
variable [LocallyQuasiFinite u.scheme.left]
lemma finrank_genericFiber (p:PrimeSpectrum Y.ff):
  (spMap u.ffMap.toRingHom).finrank p=u.genericDegree:=by
 let:=u.ffMap.toRingHom.toAlgebra
 have:=u.ffMap_finite
 exact finrank_spMap _ _ _
end
variable [IsFinite u.scheme.left] [Flat u.scheme.left]
lemma finrank_generic:
  u.scheme.left.finrank (genericPoint Y.scheme.left)=u.genericDegree:=by
 erw [← Y.generic_eta (⊥:PrimeSpectrum Y.ff), ← Scheme.Hom.finrank_of_isPullback _ _ _ _ u.genericFiber]
 exact u.finrank_genericFiber _
variable [LocallyOfFinitePresentation u.scheme.left]
end NatHom
end Sch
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
variable {X Y:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
namespace AffChart
variable (c:X.AffChart) [Nontrivial c.S]
variable [AlgebraicGeometry.IsIntegral Y.scheme.left] {c} {u:X ⟶ Y} {d:Y.AffChart}
 [Nontrivial d.S]
end AffChart
namespace OpenSub
variable (P:X.OpenSub) (h:P.contains X.eta)
include h in
lemma nonempty_of_eta:Nonempty P.obj.scheme.left:=
 ⟨P.obj.support (f:=algebraMap R X.ff) ⟨X.eta,h⟩⟩
lemma integral [Nonempty P.obj.scheme.left]:AlgebraicGeometry.IsIntegral P.obj.scheme.left:=
 isIntegral_of_isOpenImmersion P.ι.scheme.left
lemma dominant [Nonempty P.obj.scheme.left]:IsDominant P.ι.scheme.left:=by
 have:=P.integral
 exact (dominant_iff_generic _).mpr (genericPoint_eq_of_isOpenImmersion _)
end OpenSub
lemma eval_eta_injective:Function.Injective (X.eval X.eta):=by
 let eval (f:X.Func):X ⟶ (GS.Ga R).space:=
  ⟨fun _ x => X.eval x f,fun i h x => eval_map_apply i h x f⟩
 intro f g h
 have:IsSeparated (GS.Ga R).space.scheme.hom:=
  GS.Separated.onModel (GS.Ga R) (GS.Ga R).model
 have e:eval f=eval g:=hom_ext_eta h
 exact func_ext (fun {_} _ {a} x => (congrArg (fun φ:Sch.NatHom _ _ => φ.app a x) e))
lemma OpenSub.eval_eta_injective (P:X.OpenSub) (h:P.contains X.eta):
  Function.Injective (P.obj.eval (f:=algebraMap R X.ff) ⟨X.eta,h⟩):=by
 have:=P.nonempty_of_eta h
 have:=P.integral
 have:=P.dominant
 intro f g e
 apply Sch.eval_eta_injective
 have lift:P.obj.map _ P.ι.ffMap.comp_algebraMap ⟨X.eta,h⟩=P.obj.eta:=
  Subtype.ext P.ι.map_ffMap
 rw [← lift,eval_map_apply,eval_map_apply,e]
namespace NatHom
variable [AlgebraicGeometry.IsIntegral Y.scheme.left]
 (u:X ⟶ Y) [IsDominant u.scheme.left]
end NatHom
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common.Sch
variable {R:Type} [CommRing R] {X Y Z:Sch R} {p:X.scheme.left}
lemma OpenSub.contains_localPt (P:X.OpenSub):
  P.contains (X.localPt p) ↔ p∈P.opens:=by
 rw [contains_local,support_localPt]
lemma extend_localPt
  (u:X ⟶ Z) (v:Y ⟶ Z)
  [LocallyOfFiniteType v.scheme.left] [X.scheme.left.IsGermInjectiveAt p]
  (y:Y.pts (X.stalk p))
  (h:v.onPts _ y=u.onPts _ (X.localPt p)):
  ∃ (P:X.OpenSub) (hp:P.contains (X.localPt p)) (f:P.obj ⟶ Y),
   f.onPts _ ⟨X.localPt p,hp⟩=y∧f ≫ v=P.ι ≫ u:=by
 have e:Y.probe y ≫ v.scheme.left=X.scheme.left.fromSpecStalk p ≫ u.scheme.left:=by
  erw [← probe_app, ← probe_localPt, ← probe_app]
  exact congrArg (Z.probe ·) h
 obtain ⟨U,hp,g,hg,k⟩:=spread_out_of_isGermInjective' _ _ (x:=p) _ e
 let P:=OpenSub.ofOpens (X:=X) U
 have hx:P.contains (X.localPt p):=P.contains_localPt.mpr
  (by simpa [P])
 let x:P.obj.pts (X.stalk p):=⟨X.localPt p,hx⟩
 have le:Set.range P.ι.scheme.left⊆Set.range U.ι:=by
  simp [OpenSub.range_ι,P]
 let l:=IsOpenImmersion.lift U.ι P.ι.scheme.left le
 have hl:l ≫ U.ι=P.ι.scheme.left:=IsOpenImmersion.lift_fac _ _ _
 have ov:(l ≫ g) ≫ v.scheme.left=P.ι.scheme.left ≫ u.scheme.left:=by
  rw [Category.assoc,k, ← Category.assoc,hl]
 obtain ⟨f,hf⟩:=exists_natHom (X:=Y) (Y:=P.obj) (l ≫ g) (by
  rw [← Over.w v.scheme, ← Category.assoc,ov,Category.assoc,
    Over.w,Over.w])
 refine ⟨P,hx,f,Y.probe_injective ?_, ?_⟩
 · change Y.probe (f.app _ x)=_
   have a:P.obj.probe x ≫ l=U.fromSpecStalkOfMem p hp:=by
    erw [← cancel_mono U.ι,Category.assoc,hl, ← probe_app,
     Scheme.Opens.fromSpecStalkOfMem_ι]
    exact X.probe_localPt p
   rw [probe_app,hf, ← Category.assoc,a,hg] <;> rfl
 · apply (toOver R).map_injective
   ext1
   rw [Functor.map_comp,Functor.map_comp,Over.comp_left,Over.comp_left]
   change f.scheme.left ≫ _=_
   rw [hf]
   exact ov
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
lemma hom_ext_eta_rel (v:Y ⟶ Z) [IsSeparated v.scheme.left] {f g:X ⟶ Y}
  (h:f ≫ v=g ≫ v)
  (e:f.onPts _ X.eta=g.onPts _ X.eta):f=g:=by
 apply (toOver R).map_injective
 ext1
 change f.scheme.left=g.scheme.left
 refine ext_of_isDominant_of_isSeparated v.scheme.left ?_ (X.probe X.eta) ?_
 · have a:=congrArg (fun j => j.scheme.left) h
   simpa only [scheme_comp,Over.comp_left] using a
 · rw [← probe_app, ← probe_app]
   exact congrArg (Y.probe ·) e
lemma OpenSub.ext_eta_rel (P:X.OpenSub) (h:P.contains X.eta)
  (v:Y ⟶ Z) [IsSeparated v.scheme.left] {f g:P.obj ⟶ Y}
  (k:f ≫ v=g ≫ v)
  (e:f.onPts _ ⟨X.eta,h⟩=g.onPts _ ⟨X.eta,h⟩):
  f=g:=by
 have:=P.nonempty_of_eta h
 have:=P.integral
 have:=P.dominant
 apply hom_ext_eta_rel v k
 have l:P.obj.mapPts P.ι.ffMap ⟨X.eta,h⟩=P.obj.eta:=Subtype.ext P.ι.map_ffMap
 rw [← l,f.onPts_mapPts,g.onPts_mapPts,e]
def ExtendsAt (u:X ⟶ Z) (v:Y ⟶ Z) (y:Y.pts X.ff) (p:X.scheme.left):Prop:=
 ∃ z,Y.mapPts (X.stalkFF p) z=y∧v.onPts _ z=u.onPts _ (X.localPt p)
namespace ExtendsAt
variable {u:X ⟶ Z} {v:Y ⟶ Z} {y:Y.pts X.ff}
lemma of_open (P:X.OpenSub) (h:P.contains X.eta)
  (f:P.obj ⟶ Y) (k:f ≫ v=P.ι ≫ u)
  (e:f.onPts _ ⟨X.eta,h⟩=y) (hp:p∈P.opens):
  ExtendsAt u v y p:=by
 let x:P.obj.pts (X.stalk p):=⟨X.localPt p,P.contains_localPt.mpr hp⟩
 have m:P.obj.mapPts (X.stalkFF p) x=⟨X.eta,h⟩:=Subtype.ext (X.map_stalkFF p)
 exact ⟨f.onPts _ x,by rw [← f.onPts_mapPts,m,e],congrArg (fun u:Sch.NatHom P.obj Z => u.onPts (X.stalk p) x) k⟩
lemma pull {W:Sch R} [AlgebraicGeometry.IsIntegral W.scheme.left] (i:W ⟶ X)
  [IsDominant i.scheme.left] (q:W.scheme.left)
  (h:ExtendsAt u v y (i.scheme.left q)):
  ExtendsAt (i ≫ u) v (Y.mapPts i.ffMap y) q:=by
 obtain ⟨z,rfl,hz⟩:=h
 refine ⟨Y.mapPts (i.stalkMap (p:=q) rfl) z, ?_, ?_⟩
 · rw [mapPts_mapPts,i.stalkFF_stalkMap,mapPts_mapPts]
 · rw [v.onPts_mapPts,hz, ← u.onPts_mapPts,i.map_stalkMap]
   rfl
variable [LocallyOfFiniteType v.scheme.left]
lemma locally (h:ExtendsAt u v y p):
  ∃ (P:X.OpenSub) (a:P.contains X.eta) (f:P.obj ⟶ Y),
   p∈P.opens∧f ≫ v=P.ι ≫ u∧f.onPts _ ⟨X.eta,a⟩=y:=by
 obtain ⟨z,rfl,hz⟩:=h
 obtain ⟨P,b,f,e,k⟩:=extend_localPt u v z hz
 have a:P.contains X.eta:=by
  rw [← X.map_stalkFF p]
  exact P.contains_map b _ _
 have m:P.obj.mapPts (X.stalkFF p) ⟨X.localPt p,b⟩=⟨X.eta,a⟩:=
  Subtype.ext (X.map_stalkFF p)
 exact ⟨P,a,f,P.contains_localPt.mp b,k,by rw [← m,f.onPts_mapPts,e]⟩
lemma isOpen:IsOpen {p | ExtendsAt u v y p}:=by
 apply isOpen_iff_forall_mem_open.mpr
 intro p hp
 obtain ⟨P,a,f,b,k,e⟩:=locally hp
 exact ⟨P.opens,fun _ => of_open P a f k e,P.opens.isOpen,b⟩
variable [IsSeparated v.scheme.left]
lemma exists_hom (h : ∀ p,ExtendsAt u v y p):
  ∃ f:X ⟶ Y,f ≫ v=u∧f.onPts _ X.eta=y:=by
 choose P a f b k e using fun p => (h p).locally
 have cov:IsCover (fun p => (P p).ι):=
  ⟨fun p => inferInstance,fun p => ⟨p,(P p).range_ι.symm ▸ b p⟩⟩
 refine (cov.exists_glue f ?_).elim ?_
 rotate_left
 · intro g hg
   refine ⟨g,cov.hom_ext (fun p => ?_),?_⟩
   · rw [← Category.assoc,hg,k]
   · let p:=genericPoint X.scheme.left
     have t:=e p
     rw [← hg] at t
     exact t
 · rintro p q S _ i ⟨x,hx⟩ ⟨x',hx'⟩ m
   change x=x' at m
   subst x'
   have eq:OpenSub.inclusion (inf_le_left (b:=P q)) ≫ f p =
     OpenSub.inclusion inf_le_right ≫ f q:=by
    apply (P p⊓P q).ext_eta_rel ((OpenSub.contains_inf ..).mpr ⟨a p,a q⟩) v
    · rw [Category.assoc,Category.assoc,k,k]
      rfl
    · exact (e p).trans (e q).symm
   exact congrArg (fun φ:Sch.NatHom (P p⊓P q).obj Y => φ.app i ⟨x,(OpenSub.contains_inf ..).mpr ⟨hx,hx'⟩⟩) eq
end ExtendsAt
lemma NatHom.ffMap_bijective_of_open [AlgebraicGeometry.IsIntegral Y.scheme.left]
  (i:Y ⟶ X) [IsDominant i.scheme.left] [IsOpenImmersion i.scheme.left]:
  Function.Bijective i.ffMap:=by
 let q:=genericPoint Y.scheme.left
 have e:=i.stalkFF_stalkMap (p:=q) rfl
 refine ⟨i.ffMap.injective,Function.Surjective.of_comp (g:=X.stalkFF (i.scheme.left q)) ?_⟩
 change Function.Surjective (i.ffMap.comp _)
 rw [← e]
 exact (Y.stalkFF_generic).2.comp (i.stalkMap_bijective_of_open rfl).2
lemma ExtendsAt.exists_on {u:X ⟶ Z} {v:Y ⟶ Z}
  [LocallyOfFiniteType v.scheme.left] [IsSeparated v.scheme.left]
  {y:Y.pts X.ff} (P:X.OpenSub) (a:P.contains X.eta)
  (h : ∀ p∈P.opens,ExtendsAt u v y p):
  ∃ f:P.obj ⟶ Y,f ≫ v=P.ι ≫ u∧f.onPts _ ⟨X.eta,a⟩=y:=by
 have:=P.nonempty_of_eta a
 have:=P.integral
 have:=P.dominant
 obtain ⟨f,k,e⟩:=exists_hom fun q => pull P.ι q (h _ (P.range_ι.subset ⟨q,rfl⟩))
 have l:P.obj.mapPts P.ι.ffMap ⟨X.eta,a⟩=P.obj.eta:=Subtype.ext P.ι.map_ffMap
 let i:=AlgEquiv.ofBijective _ P.ι.ffMap_bijective_of_open
 have s:i.symm.toAlgHom.comp P.ι.ffMap = .id _ _:=
  AlgHom.ext (fun x => i.symm_apply_apply x)
 rw [← l,f.onPts_mapPts] at e
 exact ⟨f,k,by simpa only [mapPts_mapPts,s,mapPts_id] using congrArg (Y.mapPts i.symm.toAlgHom) e⟩
namespace Rat
omit [AlgebraicGeometry.IsIntegral X.scheme.left] in
def base (X:Sch R):X ⟶ trivial R:=
 ⟨fun _ _ => (),fun _ _ _ => rfl⟩
instance [LocallyOfFiniteType Y.scheme.hom]:
  LocallyOfFiniteType (base Y).scheme.left:=by
 have:LocallyOfFiniteType ((base Y).scheme.left ≫ (trivial R).scheme.hom):=by
  rw [Over.w]
  infer_instance
 exact locallyOfFiniteType_of_comp _ (trivial R).scheme.hom
instance [IsSeparated Y.scheme.hom]:
  IsSeparated (base Y).scheme.left:=by
 have:IsSeparated ((base Y).scheme.left ≫ (trivial R).scheme.hom):=by
  rw [Over.w]
  infer_instance
 exact IsSeparated.of_comp _ (trivial R).scheme.hom
def RegularAt (y:Y.pts X.ff) (p:X.scheme.left):Prop:=
 y∈Set.range (Y.mapPts (X.stalkFF p))
variable {y:Y.pts X.ff}
lemma regularAt_iff:
  RegularAt y p ↔ ExtendsAt (base X) (base Y) y p:=
 ⟨fun ⟨z,h⟩ => ⟨z,h,rfl⟩,fun ⟨z,h,_⟩ => ⟨z,h⟩⟩
variable [LocallyOfFiniteType Y.scheme.hom]
lemma isOpen_regularAt:IsOpen {p | RegularAt y p}:=by
 simp only [regularAt_iff]
 exact ExtendsAt.isOpen
variable [IsSeparated Y.scheme.hom]
lemma exists_hom (h : ∀ p,RegularAt y p):
  ∃ f:X ⟶ Y,f.onPts _ X.eta=y:=by
 obtain ⟨f,-,e⟩:=ExtendsAt.exists_hom (regularAt_iff.mp <| h ·)
 exact ⟨f,e⟩
lemma exists_on (P:X.OpenSub) (a:P.contains X.eta)
  (h : ∀ p∈P.opens,RegularAt y p):
  ∃ f:P.obj ⟶ Y,f.onPts _ ⟨X.eta,a⟩=y:=by
 obtain ⟨f,-,e⟩:=ExtendsAt.exists_on P a (fun p hp => regularAt_iff.mp (h p hp))
 exact ⟨f,e⟩
end Rat
def RegularFnAt (x:X.ff) (p:X.scheme.left):Prop:=
 x∈Set.range (X.stalkFF p)
lemma isOpen_regularFnAt (x:X.ff):IsOpen {p | RegularFnAt x p}:=by
 have:LocallyOfFiniteType (GS.Ga R).space.scheme.hom:=
  (GS.FiniteType.onModel (GS.Ga R) (GS.Ga R).model).1
 exact Rat.isOpen_regularAt (X:=X) (Y:=(GS.Ga R).space) (y:=x)
lemma OpenSub.exists_func_of_regular (P:X.OpenSub) (a:P.contains X.eta)
  {x:X.ff} (h : ∀ p∈P.opens,RegularFnAt x p):
  ∃ f:P.obj.Func,P.obj.eval (f:=algebraMap R X.ff) ⟨X.eta,a⟩ f=x:=by
 have:LocallyOfFiniteType (GS.Ga R).space.scheme.hom:=
  (GS.FiniteType.onModel (GS.Ga R) (GS.Ga R).model).1
 have:IsSeparated (GS.Ga R).space.scheme.hom:=
  GS.Separated.onModel (GS.Ga R) (GS.Ga R).model
 obtain ⟨u,e⟩:=Rat.exists_on (Y:=(GS.Ga R).space) (y:=x) P a h
 obtain ⟨f,k⟩:=P.obj.exists_func (fun y => u.app _ y) (fun _ _ _ => u.naturality _ _ _)
 exact ⟨f,(k _).trans e⟩
end BSD.Common.Sch
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common.Sch
variable {R:Type} [CommRing R] {X Y:Sch R}
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
 [AlgebraicGeometry.IsIntegral Y.scheme.left]
variable (p:X.scheme.left)
def ffUnit:(X.stalk p)ˣ →* X.ffˣ:=
 Units.map (X.stalkFF p).toMonoidHom
def Equation:Type:=Additive (X.ffˣ ⧸ (ffUnit p).range)
instance:AddCommGroup (Equation p):=by unfold Equation; infer_instance
def eqn (f:X.ffˣ):Equation p:=
 Additive.ofMul (QuotientGroup.mk' _ f)
@[simp] theorem eqn_mul (f g:X.ffˣ):
  eqn p (f*g)=eqn p f+eqn p g:=rfl
@[simp] theorem eqn_one:eqn p 1=0:=rfl
@[simp] theorem eqn_inv (f:X.ffˣ):
  eqn p f⁻¹ = -eqn p f:=rfl
@[simp] theorem eqn_div (f g:X.ffˣ):
  eqn p (f/g)=eqn p f-eqn p g:=rfl
lemma eqn_surjective:Function.Surjective (eqn p):=
 Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)
lemma eqn_zero_iff (f:X.ffˣ):
  eqn p f=0 ↔ ∃ u,ffUnit p u=f:=
 QuotientGroup.eq_one_iff _
@[simp] theorem eqn_ffUnit (u):eqn p (ffUnit p u)=0:=
 (eqn_zero_iff ..).mpr ⟨_,rfl⟩
variable {p}
lemma eqn_zero_iff_regular (f:X.ffˣ):
  eqn p f=0 ↔ RegularFnAt (f:X.ff) p∧RegularFnAt (↑(f⁻¹):X.ff) p:=by
 rw [eqn_zero_iff]
 constructor
 · rintro ⟨u,rfl⟩
   exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
 · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
   have h:a*b=1:=by
    apply X.stalkFF_injective p
    rw [map_mul,map_one,ha,hb]
    exact f.val_inv
   exact ⟨⟨a,b,h,(mul_comm ..).trans h⟩,Units.ext ha⟩
def Equation.Rel (a b:Equation p):Prop:=
 ∃ f:X.ffˣ,eqn p f=b-a∧RegularFnAt f.val p
lemma Equation.rel_iff {a b:Equation p} {f} (h:eqn p f=b-a):
  Rel a b ↔ RegularFnAt f.val p:=by
 refine ⟨?_,fun k => ⟨_,h,k⟩⟩
 rintro ⟨g,e,y,hy⟩
 obtain ⟨u,hu⟩:=(eqn_zero_iff p (f/g)).mp (by rw [eqn_div,h,e,sub_self])
 have e':ffUnit p u*g=f:=by rw [hu,div_mul_cancel]
 rw [← e']
 exact ⟨↑u*y,by rw [map_mul,hy]; rfl⟩
instance:PartialOrder (Equation p) where
 le:=Equation.Rel
 le_refl a:=⟨1,(sub_self a).symm,1,map_one _⟩
 le_trans:=by
  rintro a b c ⟨f,h,x,hx⟩ ⟨g,k,y,hy⟩
  exact ⟨g*f,by rw [eqn_mul,k,h,sub_add_sub_cancel],
   y*x,by rw [map_mul,hy,hx]; rfl⟩
 le_antisymm:=by
  rintro a b ⟨f,h,k⟩ l
  have j:eqn p f⁻¹=a-b:=by rw [eqn_inv,h,neg_sub]
  exact (sub_eq_zero.mp (h.symm.trans ((eqn_zero_iff_regular f).mpr
   ⟨k,(Equation.rel_iff j).mp l⟩))).symm
instance:IsOrderedAddMonoid (Equation p) :=
 { add_le_add_left:=by
    rintro a b ⟨f,h,k⟩ c
    exact ⟨f,by simpa using h,k⟩ }
lemma eqn_nonneg {f:X.ffˣ}:0≤eqn p f ↔ RegularFnAt f.val p:=
 Equation.rel_iff (sub_zero _).symm
variable (X)
def cartGroup:AddSubgroup (∀ p:X.scheme.left,Equation p) :=
 { carrier:={ d | ∀ p, ∃ f, ∀ᶠ q in 𝓝 p,eqn q f=d q }
 , zero_mem' p:=⟨1,Eventually.of_forall (fun _ => rfl)⟩
 , add_mem':=by
    intro a b h k p
    obtain ⟨f,hf⟩:=h p
    obtain ⟨g,hg⟩:=k p
    refine ⟨f*g, ?_⟩
    filter_upwards [hf,hg] with q e i
    rw [eqn_mul,e,i]
    rfl
 , neg_mem':=by
    intro a h p
    obtain ⟨f,hf⟩:=h p
    refine ⟨f⁻¹, ?_⟩
    filter_upwards [hf] with q e
    rw [eqn_inv,e]
    rfl }
def Cartier:Type:=X.cartGroup
instance:AddCommGroup X.Cartier:=by unfold Cartier; infer_instance
instance:PartialOrder X.Cartier:=by unfold Cartier; infer_instance
variable {X}
namespace Cartier
instance:CoeFun X.Cartier (fun _ => ∀ p:X.scheme.left,Equation p):=⟨Subtype.val⟩
lemma ext {D E:X.Cartier} (h : ∀ p,D p=E p):D=E:=Subtype.ext (funext h)
lemma le_def {D E:X.Cartier}:D≤E ↔ ∀ p,D p≤E p:=Iff.rfl
@[simp] theorem zero_apply (p:X.scheme.left):(0:X.Cartier) p=0:=rfl
@[simp] theorem add_apply (D E:X.Cartier) (p):(D+E) p=D p+E p:=rfl
@[simp] theorem neg_apply (D:X.Cartier) (p):(-D) p = -D p:=rfl
@[simp] theorem sub_apply (D E:X.Cartier) (p):(D-E) p=D p-E p:=rfl
instance:IsOrderedAddMonoid X.Cartier :=
 { add_le_add_left:=by
    intro D E h F
    rw [le_def] at *
    simpa using h }
def mk (d : ∀ p:X.scheme.left,Equation p)
  (h : ∀ p, ∃ f, ∀ᶠ q in 𝓝 p,eqn q f=d q):
  X.Cartier:=⟨d,h⟩
lemma locally (D:X.Cartier) (p:X.scheme.left):
  ∃ f, ∀ᶠ q in 𝓝 p,eqn q f=D q:=
 D.2 p
def principal (f:X.ffˣ):X.Cartier:=
 mk (fun p => eqn p f) (fun _ => ⟨f,Eventually.of_forall (fun _ => rfl)⟩)
@[simp] theorem principal_apply (f:X.ffˣ) (p):principal f p=eqn p f:=rfl
@[simp] theorem principal_mul (f g:X.ffˣ):
  principal (f*g)=principal f+principal g:=rfl
@[simp] theorem principal_one:principal (1:X.ffˣ)=0:=rfl
@[simp] theorem principal_inv (f:X.ffˣ):
  principal f⁻¹ = -principal f:=rfl
lemma isOpen_nonneg (D:X.Cartier):IsOpen {p | 0≤D p}:=by
 apply isOpen_iff_mem_nhds.mpr
 intro p hp
 change 0≤D p at hp
 obtain ⟨f,hf⟩:=D.locally p
 rw [← hf.self_of_nhds,eqn_nonneg] at hp
 filter_upwards [hf,(isOpen_regularFnAt _).mem_nhds hp] with q e k
 exact show 0≤D q from e ▸ eqn_nonneg.mpr k
lemma isOpen_le (D E:X.Cartier):IsOpen {p | D p≤E p}:=by
 simpa only [sub_apply,sub_nonneg] using isOpen_nonneg (E-D)
lemma isOpen_eq (D E:X.Cartier):IsOpen {p | D p=E p}:=by
 simp only [le_antisymm_iff,Set.ofPred_and]
 exact (D.isOpen_le E).inter (E.isOpen_le D)
end Cartier
namespace Equation
lemma exists_lift {A:Type*} [AddCommGroup A] (g:X.ffˣ → A)
  (mul : ∀ x y,g (x*y)=g x+g y)
  (units : ∀ u,g (ffUnit p u)=0):
  ∃ h:Equation p →+ A, ∀ x,h (eqn p x)=g x:=by
 let m:X.ffˣ →* Multiplicative A:=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (g x)) (fun x y => by rw [mul]; rfl)
 have le:(ffUnit p).range≤m.ker:=by
  rintro _ ⟨u,rfl⟩; exact units u
 refine ⟨(QuotientGroup.lift _ m le).toAdditive, ?_⟩
 intro; rfl
variable (i:Y ⟶ X) [IsDominant i.scheme.left]
 {q:Y.scheme.left} (e:i.scheme.left q=p)
include e in
lemma exists_pull:
  ∃ h:Equation p →+ Equation q,
   ∀ f,h (eqn p f)=eqn q (Units.map i.ffMap.toMonoidHom f):=by
 apply exists_lift
 · simp
 · intro u
   exact (eqn_zero_iff ..).mpr
    ⟨Units.map (i.stalkMap e).toMonoidHom u,
     Units.ext (DFunLike.congr_fun (i.stalkFF_stalkMap e) u.val)⟩
def pull:Equation p →+ Equation q:=
 (exists_pull i e).choose
lemma pull_eqn (f):
  pull i e (eqn p f)=eqn q (Units.map i.ffMap.toMonoidHom f):=
 (exists_pull i e).choose_spec f
end Equation
namespace Cartier
variable (i:Y ⟶ X) [IsDominant i.scheme.left]
def pull:X.Cartier →+ Y.Cartier where
 toFun D:=mk (fun q => Equation.pull i rfl (D (i.scheme.left q))) (by
  intro q
  obtain ⟨f,h⟩:=D.locally (i.scheme.left q)
  refine ⟨Units.map i.ffMap.toMonoidHom f, ?_⟩
  filter_upwards [(i.scheme.left.continuous.tendsto q).eventually h] with r hr
  rw [← hr,Equation.pull_eqn])
 map_zero':=ext (fun _ => map_zero _)
 map_add' _ _:=ext (fun _ => map_add _ _ _)
end Cartier
end BSD.Common.Sch
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
variable (d e:Depth A)
open Subobject
lemma down_mono {d e:Depth A} (h:d≤e) (X:A.C):e.down X≤d.down X:=by
 change imageSubobject _ ≤ imageSubobject _
 simp only [← inc_tr h X,image_comp]
 exact push_le_image _ _
lemma onSub_eq (S:Subobject X):
  d.onSub S=imageSubobject (d.tr S ≫ S.arrow):=
 (image_comp _ _).symm
lemma onSub_le (S:Subobject X):d.onSub S≤S:=by
 unfold onSub
 exact le_trans (push_le_image _ _) (by rw [imageSubobject_mono,mk_arrow])
lemma onSub_eq_push_fmap (S:Subobject X):
  d.onSub S=(S.fmap d.functor).push (d.transition.app X):=by
 rw [onSub_eq]
 simp only [naturality,image_comp]
 rfl
lemma onSub_mono {S T:Subobject X} (h:S≤T):d.onSub S≤d.onSub T:=by
 rw [onSub_eq_push_fmap,onSub_eq_push_fmap]
 exact push_mono _ (fmap_mono _ h)
lemma onSub_anti {d e:Depth A} (h:d≤e) (S:Subobject X):
  e.onSub S≤d.onSub S:=
 push_mono _ (down_mono h S)
lemma onSub_push (f:X ⟶ Y) (S:Subobject X):
  d.onSub (S.push f)=(d.onSub S).push f:=by
 simp only [onSub_eq_push_fmap,fmap_push, ← push_comp]
 rw [d.transition.naturality f,Functor.id_map]
@[simp] lemma onSub_bot:d.onSub (⊥:Subobject X)=⊥:=le_bot_iff.mp (d.onSub_le _)
@[simp] lemma onSub_top (X:A.C):d.onSub (⊤:Subobject X)=d.down X:=by
 rw [onSub_eq_push_fmap,fmap_top,push_top]
 rfl
lemma onSub_sup (S T:Subobject X):
  d.onSub (S⊔T)=d.onSub S⊔d.onSub T:=by
 simp only [onSub_eq_push_fmap,fmap_sup,push_sup]
instance [Bundle X]:Mono (d.transition.app X):=
 inferInstanceAs (Mono (d.tr X))
lemma onSub_inf [Bundle X] (S T:Subobject X):
  d.onSub (S⊓T)=d.onSub S⊓d.onSub T:=by
 simp only [onSub_eq_push_fmap,fmap_inf,push_inf]
lemma onSub_image (f:X ⟶ Y):
  d.onSub (imageSubobject f)=imageSubobject (d.tr X ≫ f):=by
 rw [← push_top,onSub_push,onSub_top,image_comp]
 rfl
lemma onSub_kernel (f:X ⟶ Y) [Bundle Y]:
  d.onSub (kernelSubobject f)=d.down X⊓kernelSubobject f:=by
 rw [onSub_eq_push_fmap,fmap_kernel]
 have aux:kernelSubobject (d.functor.map f ≫ d.transition.app Y)=_:=
  (kernel_comp ..).trans (by rw [kernel_eq_bot_iff.mpr (by infer_instance),pull_bot])
 simp only [← aux,d.transition.naturality f]
 rw [kernel_comp,push_pull]
 rfl
lemma onSub_of_saturated (S:Subobject X) (h:Saturated S):
  d.onSub S=d.down X⊓S:=by
 let:Bundle S.quot:=h
 have:=d.onSub_kernel S.proj
 rwa [← pull_bot,pull_proj_bot] at this
instance:IsIso ((0:Depth A).tr X):=by unfold tr; infer_instance
@[simp] lemma zero_down (X:A.C):(0:Depth A).down X=⊤:=
 image_eq_top_iff.mpr inferInstance
@[simp] lemma zero_onSub (S:Subobject X):(0:Depth A).onSub S=S:=by
 rw [onSub,zero_down,push_arrow_top]
lemma add_onSub (S:Subobject X):
  (d+e).onSub S=e.onSub (d.onSub S):=by
 rw [onSub_eq,d.onSub_eq,onSub_image,
  ← image_comp_epi (d.compIso e _).hom,compIso_hom_tr_assoc]
lemma add_down (X:A.C):(d+e).down X=e.onSub (d.down X):=by
 simpa using add_onSub d e (⊤:Subobject X)
lemma onSub_le_down (S:Subobject X):d.onSub S≤d.down X:=
 (d.onSub_mono le_top).trans_eq (d.onSub_top _)
lemma onSub_le_onSub_iff [Bundle X] {S T:Subobject X}:
  d.onSub S≤d.onSub T ↔ S≤T:=by
 rw [onSub_eq_push_fmap,onSub_eq_push_fmap]
 exact (push_le_push_iff _).trans (fmap_le_fmap_iff _ _ _)
lemma exists_onSub_eq {S:Subobject X} (h:S≤d.down X):
  ∃ T:Subobject X,d.onSub T=S:=by
 let P:=S.pull (d.transition.app X)
 let i:=d.functor.objObjPreimageIso (P:A.C)
 refine ⟨imageSubobject (d.functor.preimage (i.hom ≫ P.arrow)), ?_⟩
 rw [onSub_eq_push_fmap,fmap_image,Functor.map_preimage,image_comp_epi,imageSubobject_mono,
  mk_arrow]
 exact push_pull_of_le h
lemma down_unit:d.down (𝟙_ A.C)=d.sub:=by
 have key:d.tr (𝟙_ A.C)=(λ_ d.obj).hom ≫ d.ι:=by unfold tr; monoidal
 unfold down
 simp only [key,image_comp_epi]
 rw [imageSubobject_mono]
 exact mk_arrow _
lemma add_sub:(d+e).sub=e.onSub d.sub:=by rw [← down_unit,add_down,down_unit]
instance:IsOrderedCancelAddMonoid (Depth A) :=
 { add_le_add_left _ _ h _:=by
    rwa [le_def,add_sub,add_sub,onSub_le_onSub_iff]
 , le_of_add_le_add_left c d e h:=by
    rwa [add_comm c d,add_comm c e,le_def,add_sub,add_sub,onSub_le_onSub_iff] at h }
@[simp] lemma nonneg:0≤d:=le_top (a:=d.sub)
lemma proj_spec {d e:Depth A} (h:d≤e) (S:Cut X):
  (e.spec S).push (proj h X)=d.spec S:=by
 rw [spec, ← push_comp,π_proj]
 rfl
lemma kernel_π (X:A.C):kernelSubobject (d.π X)=d.down X:=by
 rw [← pull_bot,pull_proj_bot]
lemma kernel_band (X:A.C) [Bundle X]:kernelSubobject (band d e X)=⊥:=by
 apply pull_injective (e.π _)
 rw [← kernel_comp,π_band,kernel_comp,kernel_π,pull_bot,kernel_π]
 rw [add_down,down,onSub_image,image_comp]
 exact pull_push_of_mono _ _
instance (X:A.C) [Bundle X]:Mono (band d e X):=kernel_eq_bot_iff.mp (kernel_band d e X)
lemma redMap_image (f:X ⟶ Y):
  imageSubobject (d.redMap f)=(imageSubobject f).push (d.π Y):=by
 rw [← image_comp_epi (d.π _),π_redMap,image_comp]
lemma redMap_pull_kernel (f:X ⟶ Y):
  (kernelSubobject (d.redMap f)).pull (d.π X)=(d.down Y).pull f:=by
 rw [← kernel_comp,π_redMap,kernel_comp,kernel_π]
lemma kills_iff_down:d.Kills X ↔ d.down X=⊥:=image_eq_bot_iff.symm
lemma push_down_of_epi (f:X ⟶ Y) [Epi f]:
  (d.down X).push f=d.down Y:=by
 rw [← onSub_top, ← onSub_push,push_top,image_eq_top_iff.mpr inferInstance,onSub_top]
lemma kills_red (X:A.C):d.Kills (d.red X):=by
 rw [kills_iff_down, ← push_down_of_epi d (d.π X),push_eq_bot_iff,kernel_π]
lemma kills_quot_iff (S:Subobject X):d.Kills S.quot ↔ d.down X≤S:=by
 rw [kills_iff_down, ← push_down_of_epi d S.proj,push_eq_bot_iff, ← pull_bot,pull_proj_bot]
lemma redMap_kernel_epi (f:X ⟶ Y) [Epi f]:
  kernelSubobject (d.redMap f)=(kernelSubobject f).push (d.π X):=by
 apply pull_injective (d.π X)
 rw [redMap_pull_kernel, ← push_down_of_epi d f,pull_push,pull_push,kernel_π]
 exact sup_comm _ _
end Depth
namespace Shift
lemma monotone (v:Shift A):Monotone v:=by
 intro s t h
 rcases le_total s 0 with hs|hs
 · rw [v.of_nonpos hs]; simp
 · obtain ⟨r,rfl⟩:=exists_add_of_le h
   rw [v.map_add hs (by simpa using h)]
   simp
end Shift
end BSD.P2.H
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
open BSD.SharedCat Subobject
variable (d e:Depth A)
@[simp] theorem mass_obj:mass d.obj=1:=
 calc
  _=mass (𝟙_ A.C):=len_iso (asIso (A.η.map d.ι))
  _=_:=mass_unit
lemma deg_obj:deg d.obj = -d.cost:=(neg_neg _).symm
lemma cost_nonneg:0≤d.cost:=
 neg_nonneg.mpr (Neutral.deg_sub d.sub)
@[simp] theorem cost_zero:(0:Depth A).cost=0:=by
 simp [cost,obj,Neutral.deg_zero]
lemma cost_strictMono:StrictMono (cost (A:=A)):=by
 intro d e h
 by_contra! h'
 have le:e.sub≤d.sub:=h.le
 let f:=e.sub.ofLE _ le
 have hd:deg d.obj≤deg e.obj:=neg_le_neg_iff.mp h'
 have:IsIso f:=isIso_of_mono_of_deg_le _ (e.mass_obj.trans d.mass_obj.symm) hd
 exact h.ne (eq_of_iso e d (asIso f) (Subobject.ofLE_arrow le)).symm
lemma cost_mono {d e:Depth A} (h:d≤e):d.cost≤e.cost:=
 cost_strictMono.monotone h
lemma eq_of_cost {d e:Depth A} (h:d≤e) (h':e.cost≤d.cost):d=e:=by
 by_contra hne
 exact h'.not_gt (cost_strictMono (lt_of_le_of_ne h hne))
lemma cost_eq_zero:d.cost=0 ↔ d=0:=
 ⟨fun h => (eq_of_cost d.nonneg (by rw [h,cost_zero])).symm,fun h => by rw [h,cost_zero]⟩
@[simp] theorem mass_tensor_obj (X:A.C):mass (X ⊗ d.obj)=mass X:=by simp
lemma deg_tensor_obj (X:A.C):
  deg (X ⊗ d.obj)=deg X-mass X*d.cost:=by
 rw [deg_tensor_right,mass_obj,deg_obj]
 ring
@[simp] theorem cost_add:(d+e).cost=d.cost+e.cost:=by
 calc
  _ = -deg (d.obj ⊗ e.obj):=congrArg Neg.neg (deg_iso (addIso d e))
  _=_:=by rw [deg_tensor_obj,mass_obj,deg_obj]; ring
def costHom:Depth A →+ ℝ where
 toFun:=cost
 map_zero':=cost_zero
 map_add':=cost_add
lemma cost_sum {ι:Type*} (s:Finset ι) (f:ι → Depth A):
  (∑ i∈s,f i).cost = ∑ i∈s,(f i).cost:=
 map_sum costHom _ _
instance:IsIso (A.η.map (d.tr X)):=by
 unfold tr
 rw [Functor.map_comp,Functor.Monoidal.map_whiskerLeft]
 infer_instance
@[simp] theorem liftCut_down (X:A.C):liftCut (d.down X)=⊤:=by
 rw [down,liftCut_image,image_eq_top_iff]
 infer_instance
@[simp] theorem liftCut_onSub (S:Subobject X):liftCut (d.onSub S)=liftCut S:=by
 rw [onSub,liftCut_push,liftCut_down,pushCut_arrow_top]
instance:Torsion (d.red X):=(liftCut_eq_top _).mp (d.liftCut_down X)
lemma mass_down (X:A.C):mass (d.down X:A.C)=mass X:=by
 rw [← size_liftCut,liftCut_down,size_cut_top]
lemma mass_onSub (S:Subobject X):mass (d.onSub S:A.C)=mass (S:A.C):=by
 rw [← size_liftCut,liftCut_onSub,size_liftCut]
lemma subdeg_down (X:A.C) [Bundle X]:
  subdeg (d.down X)=deg X-mass X*d.cost:=
 (deg_iso (asIso (d.lift X)).symm).trans (d.deg_tensor_obj X)
lemma subdeg_onSub [Bundle X] (S:Subobject X):
  subdeg (d.onSub S)=subdeg S-mass (S:A.C)*d.cost:=by
 rw [onSub,subdeg_push_mono,subdeg_down]
lemma deg_red (X:A.C) [Bundle X]:
  deg (d.red X)=mass X*d.cost:=by
 rw [red,deg_quot,subdeg_down]
 ring
lemma size_push_π (S:Subobject X):
  size (S.push (d.π X))=subdeg S-subdeg (S⊓d.down X):=by
 rw [size_eq_subdeg,subdeg_push,kernel_π]
lemma size_push_π_sat [Bundle X] {S:Subobject X} (hs:Saturated S):
  size (S.push (d.π X))=mass (S:A.C)*d.cost:=by
 rw [size_push_π,inf_comm, ← onSub_of_saturated _ _ hs,subdeg_onSub]
 ring
lemma size_top_red [Bundle X]:
  size (⊤:Subobject (d.red X))=mass X*d.cost:=by
 rw [size_eq_subdeg,subdeg_top,deg_red]
lemma redMap_pull (f:X ⟶ Y) (h:Saturated (imageSubobject f)):
  (d.down Y).pull f=kernelSubobject f⊔d.down X:=by
 have key:(d.down X).push f=(imageSubobject f)⊓d.down Y:=by
  rw [← onSub_top, ← onSub_push,push_top,onSub_of_saturated _ _ h,inf_comm]
 rw [← pull_push,key, ← push_pull,pull_push]
 exact (sup_eq_right.mpr (by rw [← pull_bot]; exact pull_mono _ bot_le)).symm
lemma redMap_kernel (f:X ⟶ Y) (h:Saturated (imageSubobject f)):
  kernelSubobject (d.redMap f)=(kernelSubobject f).push (d.π X):=by
 apply pull_injective (d.π X)
 rw [redMap_pull_kernel,d.redMap_pull f h,pull_push,kernel_π,sup_comm]
lemma mono_redMap (f:X ⟶ Y) [Mono f] (h:Saturated (imageSubobject f)):
  Mono (d.redMap f):=by
 rw [← kernel_eq_bot_iff,redMap_kernel _ _ h,kernel_eq_bot_iff.mpr inferInstance,push_bot]
lemma image_redMap_arrow (S:Subobject X):
  imageSubobject (d.redMap S.arrow)=S.push (d.π X):=by
 rw [redMap_image,imageSubobject_mono,mk_arrow]
lemma π_push_redMap (f:X ⟶ Y) (S:Subobject X):
  (S.push (d.π X)).push (d.redMap f)=(S.push f).push (d.π Y):=by
 rw [← push_comp,π_redMap,push_comp]
lemma π_pull_redMap (f:X ⟶ Y) [Epi f] (S:Subobject Y):
  (S.push (d.π Y)).pull (d.redMap f)=(S.pull f).push (d.π X):=by
 apply pull_injective (d.π X)
 rw [← pull_comp,π_redMap,pull_comp,pull_push,pull_push,kernel_π,kernel_π]
 rw [sup_comm, ← push_down_of_epi d f,pull_sup_push,sup_comm]
variable {S T:Cut X}
@[simp] theorem spec_top:d.spec (⊤:Cut X)=⊤:=by
 rw [spec,sat_top,push_top,image_eq_top_iff]
 infer_instance
@[simp] theorem spec_bot [Bundle X]:d.spec (⊥:Cut X)=⊥:=by
 rw [spec,sat_bot,push_bot]
lemma spec_mono (hs:Rational S) (ht:Rational T) (h:S≤T):
  d.spec S≤d.spec T:=
 push_mono _ (hs.sat_mono ht h)
lemma spec_inf_le (hs:Rational S) (ht:Rational T):
  d.spec (S⊓T)≤d.spec S⊓d.spec T:=
 le_inf (d.spec_mono (hs.inf ht) hs inf_le_left) (d.spec_mono (hs.inf ht) ht inf_le_right)
lemma sup_spec_le (hs:Rational S) (ht:Rational T):
  d.spec S⊔d.spec T≤d.spec (S⊔T):=
 sup_le (d.spec_mono hs (hs.sup ht) le_sup_left) (d.spec_mono ht (hs.sup ht) le_sup_right)
lemma spec_push_le (hs:Rational S) (f:X ⟶ Y):
  (d.spec S).push (d.redMap f)≤d.spec (pushCut f S):=by
 rw [spec,spec,π_push_redMap]
 exact push_mono _ (hs.push_sat_le _)
lemma spec_pull_epi (f:X ⟶ Y) [Epi f] {U:Cut Y} (hu:Rational U):
  (d.spec U).pull (d.redMap f)=d.spec (pullCut f U):=by
 rw [spec,spec,π_pull_redMap,hu.sat_pull]
lemma spec_push_mono (f:X ⟶ Y) [Mono f] (h:Saturated (imageSubobject f))
  (hs:Rational S):
  (d.spec S).push (d.redMap f)=d.spec (pushCut f S):=by
 rw [spec,spec,π_push_redMap,hs.sat_push_mono f h]
lemma size_spec [Bundle X] (hs:Rational S):
  size (d.spec S)=size S*d.cost:=by
 rw [spec,size_push_π_sat _ hs.saturated,hs.mass_sat]
lemma dirDist_spec_le [Bundle X] (hs:Rational S) (ht:Rational T):
  dirDist (d.spec S) (d.spec T)≤dirDist S T*d.cost:=by
 rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,sub_mul,d.size_spec ht,
   ← d.size_spec (hs.sup ht)]
 exact sub_le_sub (size_mono (d.sup_spec_le hs ht)) le_rfl
lemma dist_spec_le [Bundle X] (hs:Rational S) (ht:Rational T):
  dist (d.spec S) (d.spec T)≤d.cost*dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,mul_comm,add_mul]
 exact add_le_add (d.dirDist_spec_le hs ht) (d.dirDist_spec_le ht hs)
end Depth
end BSD.P2.H
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P1
open NumberField Ideal Filter Topology Complex
variable (K:Type) [Field K] [NumberField K]
lemma dedekind_summable {s:ℂ} (hs:1<s.re):
  LSeriesSummable (fun n => Nat.card {I:Ideal (𝓞 K) // I.absNorm=n}) s:=by
 have h:=(tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
  (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
 obtain ⟨x,hx,hxs⟩:=(h.and ((gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds)).exists
 apply LSeriesSummable.of_re_le_re (s:=(x:ℂ)) (by exact hxs.le)
 by_contra h'
 have hz:dedekindZeta K x=0:=tsum_eq_zero_of_not_summable h'
 exact hx (by rw [hz,mul_zero])
lemma dedekind_hasSum {s:ℂ} (hs:1<s.re):
  HasSum (fun I:Ideal (𝓞 K) => (I.absNorm:ℂ)^(-s)) (dedekindZeta K s):=by
 let F (n:ℕ):={I:Ideal (𝓞 K) // I.absNorm=n}
 let myFt (n):Fintype (F n):=(Ideal.finite_setOfPred_absNorm_eq n).fintype
 let u (n:ℕ):=(n:ℂ)^(-s)
 have hs0:s≠0:=by rintro rfl; norm_num at hs
 have h:HasSum (fun n => (Fintype.card (F n):ℂ)*u n) (dedekindZeta K s):=by
  apply (dedekind_summable K hs).hasSum.congr_fun
  intro n
  rw [LSeries.term_def]
  split
  · subst n; simp [u,hs0]
  · simp [u,cpow_neg,div_eq_mul_inv,F,Nat.card_eq_fintype_card]
 apply (Equiv.sigmaFiberEquiv (absNorm (S:=𝓞 K))).hasSum_iff.mp
 suffices hh:HasSum (fun p:Σ n,F n => u p.1) (dedekindZeta K s) from
  hh.congr_fun (fun ⟨_,I,rfl⟩ => rfl)
 apply h.sigma_of_hasSum
 · intro n
   simpa using hasSum_fintype (fun _:F n => u n)
 · apply Summable.of_norm
   rw [summable_sigma_of_nonneg (by intro; positivity)]
   exact ⟨fun _ => (hasSum_fintype _).summable,h.summable.norm.congr fun n => by simp [tsum_fintype]⟩
variable {K} [Places K]
open IsDedekindDomain
open scoped Classical in
private def sift (f:Ideal (𝓞 K) → ℂ) (s:Finset (FPlace K)) (I:Ideal (𝓞 K)):=
 if ∀ v∈s, ¬ I≤v.asIdeal then f I else 0
variable {f:Ideal (𝓞 K) → ℂ}
private lemma sift_mul (hmul : ∀ I J,f (I*J)=f I*f J)
  {s} {v:FPlace K} (hv:v∉s) (I:Ideal (𝓞 K)):
  sift f s (v.asIdeal*I)=f v.asIdeal*sift f s I:=by
 have h (w) (hw:w∈s):v.asIdeal*I≤w.asIdeal ↔ I≤w.asIdeal:=by
  have hne : ¬ v.asIdeal≤w.asIdeal:=by
   intro hle
   have he:=v.toPrime.isMaximal.eq_of_le w.toPrime.isPrime.ne_top hle
   have:v=w:=FPlace.equivPrime.injective (HeightOneSpectrum.ext he)
   subst w; contradiction
  rw [w.toPrime.isPrime.mul_le,or_iff_right hne]
 unfold sift
 have he:(∀ w∈s, ¬ v.asIdeal*I≤w.asIdeal) ↔ (∀ w∈s, ¬ I≤w.asIdeal):=
  ⟨fun g w hw => mt (h w hw).mpr (g w hw),fun g w hw => mt (h w hw).mp (g w hw)⟩
 by_cases h : ∀ w∈s, ¬ I≤w.asIdeal
 · rw [ite_eq_left (he.mpr h),ite_eq_left h,hmul]
 · rw [ite_eq_right (mt he.mp h),ite_eq_right h,mul_zero]
private lemma sift_sum (hmul : ∀ I J,f (I*J)=f I*f J)
  {c} (hf:HasSum f c) (s):
  HasSum (sift f s) ((∏ v∈s,(1-f v.asIdeal))*c):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   simp only [Finset.prod_empty,one_mul]
   exact hf.congr_fun fun _ => by simp [sift]
 | insert v s hv ih =>
   have hinj:=mul_right_injective₀ (show v.asIdeal≠0 from v.toPrime.ne_bot)
   rw [Finset.prod_insert hv,mul_assoc,sub_mul,one_mul]
   refine (ih.sub (f:=sift f s) (g:=fun I => if I≤v.asIdeal then sift f s I else 0)
    ?_).congr_fun ?_
   · apply (hinj.hasSum_iff ?_).mp
     · exact (ih.mul_left (f v.asIdeal)).congr_fun fun I => by
        have hle:v.asIdeal*I≤v.asIdeal:=dvd_iff_le.mp ⟨I,rfl⟩
        simp [hle,sift_mul hmul hv]
     · intro I hI
       refine ite_eq_right fun h => hI ?_
       obtain ⟨J,rfl⟩:=dvd_iff_le.mpr h
       exact ⟨J,rfl⟩
   · intro I
     by_cases h:I≤v.asIdeal <;> simp [sift,h]
private lemma sift_limit (h0:f 0=0) (hf:Summable f):
  Tendsto (fun s:Finset (FPlace K) => ∑' I,sift f s I) atTop (𝓝 (f 1)):=by
 classical
 have he:f 1 = ∑' I:Ideal (𝓞 K),if I=1 then f 1 else 0:=by simp
 rw [he]
 refine tendsto_tsum_of_dominated_convergence hf.norm ?_ ?_
 · intro I
   by_cases h1:I=1
   · subst I
     have h (v:FPlace K):v.asIdeal≠⊤:=v.toPrime.isPrime.ne_top
     simp [sift,h]
   rw [ite_eq_right h1]
   by_cases h:I=0
   · subst I
     simp [sift,show f ⊥=0 by simpa using h0]
   obtain ⟨M,hM,hle⟩:=exists_le_maximal I (by simpa using h1)
   have hm:M≠⊥:=by rintro rfl; exact h (by simpa using bot_unique hle)
   obtain ⟨v,hv⟩:=(FPlace.equivPrime (K:=K)).surjective ⟨M,hM.isPrime,hm⟩
   have hv':v.asIdeal=M:=congrArg _ hv
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_ge_atTop ({v}:Finset (FPlace K))] with s hs
   exact Eq.symm (ite_eq_right fun hw => hw v (hs (by simp)) (hv'.symm ▸ hle))
 · exact Eventually.of_forall fun s I => by unfold sift; split <;> simp
lemma hasProd_ideal (hmul : ∀ I J,f (I*J)=f I*f J)
  (h0:f 0=0) (h1:f 1=1) {c} (hf:HasSum f c):
  HasProd (fun v:FPlace K => (1-f v.asIdeal)⁻¹) c:=by
 have hlim:=sift_limit (K:=K) h0 hf.summable
 simp_rw [fun s => (sift_sum hmul hf s).tsum_eq,h1] at hlim
 have hc:c≠0:=by
  rintro rfl
  have hl:=tendsto_nhds_unique hlim (show Tendsto _ _ (𝓝 0) by simp)
  exact one_ne_zero hl
 have he:=(hlim.inv₀ one_ne_zero).mul_const c
 simp_rw [mul_inv,mul_assoc,inv_mul_cancel₀ hc,mul_one,inv_one,one_mul,
  ← Finset.prod_inv_distrib] at he
 exact he
open Common ArtinRep
lemma triv_L (K:Type) [Field K] [NumberField K] [Places K] {s:ℂ} (hs:1<s.re):
  (triv K).euler.L s=dedekindZeta K s:=by
 unfold Euler.L
 simp_rw [triv_D,FPlace.q_eq]
 apply (hasProd_ideal _ _ _ (dedekind_hasSum K hs)).tprod_eq
 · intro I J
   rw [map_mul,Nat.cast_mul,natCast_mul_natCast_cpow]
 · have:s≠0:=by rintro rfl; norm_num at hs
   simp [this]
 · simp
end CurveBSD.BSD.P1
end
end
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Common ArtinRep NumberField Complex Filter Topology
variable {f:MFunc} {L:ℂ → ℂ} {n p q:ℕ} {c:ℝ}
lemma finite_matches
  (h : ∀ s,1<s.re → f s=(s*(s-1))^n*arch p q c s*L s):
  Matches L (invArch p q c*((poleFactor n)⁻¹*f)):=by
 intro s hs
 have h₀:0<s.re:=by linarith
 have hp:=poleFactor_right n hs
 rw [mul_apply_left (ord_invArch _ _ _ h₀),invArch_apply,
  mul_apply_left (by simp [hp]),inv_apply,
  h s hs, ← poleFactor_apply,mul_assoc ((poleFactor n) _),
  inv_mul_cancel_left₀ (ord_zero.mp hp),inv_mul_cancel_left₀ (arch_ne _ _ _ h₀)]
lemma finite_ord
  (h : ∀ s,1<s.re → f s=(s*(s-1))^n*arch p q c s*L s)
  {s:ℂ} (hs:0<s.re):
  (continuation L).ord s=f.ord s-if s=1 then n else 0:=by
 have hne:s≠0:=by rintro rfl; simp at hs
 rw [continuation_eq (finite_matches h),ord_mul,ord_invArch _ _ _ hs,zero_add,ord_mul,
  ord_inv,poleFactor_ord,ite_eq_right hne,zero_add,neg_add_eq_sub]
variable (K:Type) [Field K] [NumberField K] [Places K]
lemma trivial_at_one (hf:0≤f.ord 1)
  (h : ∀ s,1<s.re → f s=(s*(s-1))^1*arch p q c s*(triv K).euler.L s):
  f 1=arch p q c 1*dedekindZeta_residue K:=by
 have hs:Tendsto (fun x:ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1):=by
  simpa using (continuous_ofReal.tendsto 1).mono_left
   (show 𝓝[>] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
 have hf':=(ord_nonneg.mp hf).continuousAt.tendsto.comp hs
 have ha:=(arch_analytic p q c (by simp:0<(1:ℂ).re)).continuousAt.tendsto.comp hs
 have hg:=(hs.mul ha).mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
 rw [one_mul] at hg
 apply tendsto_nhds_unique_of_eventuallyEq hf' hg
 refine eventually_mem_nhdsWithin.mono fun x hx => ?_
 have hx:1<(x:ℂ).re:=hx
 simp only [Function.comp_apply,h _ hx,triv_L _ hx]
 ring
lemma trivial_boundary (hf : ∀ z,0≤f.ord z)
  (h : ∀ s,1<s.re → f s=(s*(s-1))^1*arch p q c s*(triv K).euler.L s)
  {s:ℂ} (hs:s.re=1):f.ord s=0:=by
 have h₁:f.ord 1=0:=by
  rw [ord_zero,trivial_at_one K (hf _) h]
  exact mul_ne_zero (arch_ne _ _ _ (by simp))
   (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
 by_cases he:s=1
 · exact he.symm ▸ h₁
 let g:=continuation (triv K).euler.L
 have hm:Matches (triv K).euler.L g:=by
  rw [show g=_ from continuation_eq (finite_matches h)]
  exact finite_matches h
 have hg₁:g.ord 1 = -1:=by rw [finite_ord h (by simp),h₁]; simp
 have hg (z:ℂ) (hz:z.re=1) (hne:z≠1):g.ord z=f.ord z:=by
  rw [finite_ord h (by linarith)]
  simp [hne]
 rw [← hg s hs he]
 exact mertens_boundary K g hm hg₁.ge (fun z hz hn => by rw [hg z hz hn]; exact hf z) hs he
end CurveBSD.BSD.P1.MFunc
end
noncomputable section
section
open Filter
namespace CurveBSD
open Set Real MeasureTheory Filter
namespace BSD.P2.Film
structure Stripe (F:Level) where
 x:ℝ
 y:ℝ
 g:F.G
 xy:x<y
 len_le:y-x≤0.54
lemma Stripe.ext {F:Level} {a₁ a₂:Stripe F}
  (h1:a₁.x=a₂.x) (h2:a₁.y=a₂.y) (h3:a₁.g=a₂.g):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Stripe.mk.injEq]
 exact ⟨h1,h2,h3⟩
namespace Stripe
variable {F:Level} (I:Stripe F)
def len:=I.y-I.x
def κ:=I.len/(F.degree:ℝ)
def ικ:=(exp I.y-exp I.x)/(F.degree:ℝ)
def cell:TimeCell:=⟨F,I.g,I.x,I.y,I.xy⟩
def band:=Ico I.x I.y
def set:=I.cell.set
def atSet:Set F.Time:={z | z.t∈I.band∧z.g=I.g}
lemma len_pos:0<I.len:=sub_pos.mpr I.xy
lemma κ_pos:0<I.κ:=I.cell.mass_pos
lemma mem_set (z):z∈I.set ↔ z.t∈I.band∧F.res z.g=I.g:=Iff.rfl
lemma mem_closure (z):z∈closure I.set ↔ z.t∈Icc I.x I.y∧F.res z.g=I.g:=
 I.cell.mem_closure_set z
lemma nonempty_set:I.set.Nonempty:=I.cell.nonempty_set
@[simp] lemma resTime_mem (z):F.resTime z∈I.atSet ↔ z∈I.set:=Iff.rfl
lemma abs_sub_le {v w} (hv:v∈closure I.set) (hw:w∈closure I.set):
  |v.t-w.t| ≤ I.len:=by
 rw [mem_closure] at hv hw
 exact abs_sub_le_iff.mpr ⟨sub_le_sub hv.1.2 hw.1.1,sub_le_sub hw.1.2 hv.1.1⟩
def packet (h:ℝ):Profile:=h•I.cell.profile
lemma packet_of_mem {z} (hz:z∈I.set) (h):I.packet h z=h:=by
 rw [packet,Profile.smul_apply,I.cell.profile_apply_of_mem hz,mul_one]
lemma packet_of_notMem {z} (hz:z∉I.set) (h):I.packet h z=0:=by
 rw [packet,Profile.smul_apply,I.cell.profile_apply_of_notMem hz,mul_zero]
@[simp] lemma packet_zero:I.packet 0=0:=zero_smul ..
lemma packet_nonneg {h} (hh:0≤h):0≤I.packet h:=
 smul_nonneg hh I.cell.profile_nonneg
lemma packet_le {p:Profile} (hp:0≤p) {h} (hle : ∀ z∈I.set,h≤p z):
  I.packet h≤p:=by
 intro z
 by_cases hz:z∈I.set
 · rw [packet_of_mem _ hz]; exact hle z hz
 · rw [packet_of_notMem _ hz]; exact hp z
lemma packet_basic {h} (hh:0≤h):(I.packet h).Basic:=
 ⟨I.packet_nonneg hh,I.cell.compact_profile.smul _⟩
lemma packet_level (h):(I.packet h).AtLevel F:=
 I.cell.atLevel_profile.smul _
lemma mu_packet (h):(I.packet h).mu=h*I.κ:=by
 rw [packet,Profile.mu_smul,TimeCell.mu_profile]
 rfl
lemma nu_packet (h):(I.packet h).nu=h*I.ικ:=by
 rw [packet,Profile.nu_smul,TimeCell.nu_profile]
 rfl
lemma lower_le:exp I.x*I.κ≤I.ικ:=by
 have h:=I.cell.exp_mass_le_nu .left
 rw [TimeCell.nu_cutProfile] at h
 exact h
lemma le_upper:I.ικ≤exp I.y*I.κ:=by
 have h:=I.cell.nu_le_exp_mass .left
 rw [TimeCell.nu_cutProfile] at h
 exact h
lemma cell_injective:Function.Injective (cell (F:=F)):=by
 rintro ⟨⟩ ⟨⟩ h
 simpa [cell,and_comm,and_left_comm,and_assoc] using h
lemma set_injective:Function.Injective (set (F:=F)):=
 TimeCell.set_injective.comp cell_injective
instance:PartialOrder (Stripe F) := .lift set set_injective
variable {I} {J:Stripe F}
lemma le_def:I≤J ↔ I.set⊆J.set:=Iff.rfl
lemma le_iff:I≤J ↔ J.x≤I.x∧I.y≤J.y∧I.g=J.g:=by
 refine ⟨fun h => ?_, ?_⟩
 · have hr:I.cell.Refines J.cell:=⟨le_refl F,h⟩
   obtain ⟨z,hz⟩:=I.nonempty_set
   have hg (K:Stripe F) (hz':z∈K.set):=((K.mem_set z).mp hz').2
   exact ⟨hr.bounds.1,hr.bounds.2,(hg I hz).symm.trans (hg J (le_def.mp h hz))⟩
 · rintro ⟨hx,hy,hg⟩ z ⟨⟨hx',hy'⟩,hg'⟩
   exact ⟨⟨hx.trans hx',hy'.trans_le hy⟩,hg'.trans hg⟩
lemma packet_mono (h:I≤J) {a b} (hab:a≤b) (hb:0≤b):
  I.packet a≤J.packet b:=by
 apply packet_le _ (J.packet_nonneg hb)
 intro z hz
 rwa [packet_of_mem _ (le_def.mp h hz)]
variable (I)
def shift (z:F.Time):Stripe F where
 x:=I.x+z.t
 y:=I.y+z.t
 g:=I.g*z.g
 xy:=by simpa using I.xy
 len_le:=by simpa using I.len_le
@[simp] lemma shift_x (z):(I.shift z).x=I.x+z.t:=rfl
@[simp] lemma shift_y (z):(I.shift z).y=I.y+z.t:=rfl
@[simp] lemma shift_g (z):(I.shift z).g=I.g*z.g:=rfl
@[simp] lemma shift_len (z):(I.shift z).len=I.len:=by simp [len]
@[simp] lemma shift_κ (z):(I.shift z).κ=I.κ:=by simp [κ]
@[simp] lemma shift_ικ (z):(I.shift z).ικ=z.R*I.ικ:=by
 rw [ικ,shift_x,shift_y,exp_add,exp_add,ικ,TimeType.R]
 ring
@[simp] lemma shift_one:I.shift 1=I:=by apply Stripe.ext <;> simp
@[simp] lemma shift_shift (z w):(I.shift z).shift w=I.shift (z*w):=by
 apply Stripe.ext <;> simp [add_assoc,mul_assoc]
@[simp] lemma shift_le_shift_iff (J:Stripe F) (z):I.shift z≤J.shift z ↔ I≤J:=by
 simp [le_iff]
@[simp] lemma mul_mem_shift (v z):v*z∈(I.shift z).atSet ↔ v∈I.atSet:=by
 simp [atSet,band]
@[simp] lemma mul_mem_shift_set (v z):
  v*z∈(I.shift (F.resTime z)).set ↔ v∈I.set:=
 I.cell.mul_mem_translate_set ..
lemma right_packet (h z):
  (I.packet h).right z=(I.shift (F.resTime z)).packet h:=by
 rw [packet,Profile.right_smul, ← TimeCell.profile_translate]
 rfl
def lshift (z:F.Time):Stripe F:=I.shift ⟨z.t,I.g⁻¹*z.g*I.g⟩
@[simp] lemma lshift_x (z):(I.lshift z).x=I.x+z.t:=rfl
@[simp] lemma lshift_y (z):(I.lshift z).y=I.y+z.t:=rfl
@[simp] lemma lshift_g (z):(I.lshift z).g=z.g*I.g:=by simp [lshift,mul_assoc]
@[simp] lemma lshift_len (z):(I.lshift z).len=I.len:=by simp [len]
@[simp] lemma lshift_κ (z):(I.lshift z).κ=I.κ:=by simp [κ]
@[simp] lemma mul_mem_lshift_set (v z):
  z*v∈(I.lshift (F.resTime z)).set ↔ v∈I.set:=by
 rw [mem_set,mem_set]
 simp [band,add_comm z.t]
lemma left_packet (h z):
  (I.packet h).left z=(I.lshift (F.resTime z)).packet h:=by
 apply Profile.ext; intro v
 obtain ⟨v,rfl⟩:=(Equiv.mulLeft z).surjective v
 simp only [Equiv.coe_mulLeft]
 rw [Profile.left_apply,inv_mul_cancel_left]
 by_cases hv:v∈I.set
 · rw [packet_of_mem _ hv,packet_of_mem _ ((mul_mem_lshift_set ..).mpr hv)]
 · rw [packet_of_notMem _ hv,packet_of_notMem _ (mt (mul_mem_lshift_set ..).mp hv)]
def box {h:ℝ} (hh:0<h):FreqBox:=⟨I.x,I.y,h,I.xy,I.len_le,hh⟩
section
variable {h:ℝ} (hh:0<h)
@[simp] lemma box_x:(I.box hh).x=I.x:=rfl
@[simp] lemma box_y:(I.box hh).y=I.y:=rfl
@[simp] lemma box_len:(I.box hh).len=I.len:=rfl
@[simp] lemma box_h:(I.box hh).h=h:=rfl
@[simp] lemma box_band:(I.box hh).band=I.band:=rfl
@[simp] lemma box_μ:(I.box hh).μ=h*I.len:=rfl
end
def ofBox (B:FreqBox) (g:F.G):Stripe F:=⟨B.x,B.y,g,B.xy,B.len_le⟩
lemma ofBox_mono {B C:FreqBox} (h:B≤C) (g:F.G):ofBox B g≤ofBox C g:=
 le_def.mpr fun _ hz => ⟨h.1 hz.1,hz.2⟩
def halfL:=ofBox (I.box zero_lt_one).halfL I.g
def halfR:=ofBox (I.box zero_lt_one).halfR I.g
@[simp] lemma halfL_len:I.halfL.len=I.len/2:=(I.box zero_lt_one).halfL_len
@[simp] lemma halfR_len:I.halfR.len=I.len/2:=(I.box zero_lt_one).halfR_len
lemma halfL_le:I.halfL≤I:=ofBox_mono (I.box zero_lt_one).halfL_le _
lemma halfR_le:I.halfR≤I:=ofBox_mono (I.box zero_lt_one).halfR_le _
lemma half_κ:I.halfL.κ+I.halfR.κ=I.κ:=by simp [κ, ← add_div]
lemma shift_halfL (z):(I.shift z).halfL=I.halfL.shift z:=
 congrArg (fun B => ofBox B (I.g*z.g)) ((I.box zero_lt_one).trans_halfL z.t)
lemma shift_halfR (z):(I.shift z).halfR=I.halfR.shift z:=
 congrArg (fun B => ofBox B (I.g*z.g)) ((I.box zero_lt_one).trans_halfR z.t)
end Stripe
end BSD.P2.Film
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology Set
namespace BSD.P2.Film
structure Mesh where
 d:ℝ
 pos:0<d
 le:d≤0.54
abbrev Index (F:Level):=ℤ×F.G
namespace Mesh
variable (m:Mesh) {F:Level}
def stripe (i:Index F):Stripe F where
 x:=i.1*m.d
 y:=((i.1:ℝ)+1)*m.d
 g:=i.2
 xy:=mul_lt_mul_of_pos_right (lt_add_one _) m.pos
 len_le:=by simpa [add_mul] using m.le
def index (F:Level) (z:TimeAxis):Index F:=(⌊z.t/m.d⌋, F.res z.g)
lemma stripe_x (i:Index F):(m.stripe i).x=i.1*m.d:=rfl
lemma stripe_y (i:Index F):(m.stripe i).y=((i.1:ℝ)+1)*m.d:=rfl
@[simp] lemma stripe_g (i:Index F):(m.stripe i).g=i.2:=rfl
@[simp] lemma stripe_len (i:Index F):(m.stripe i).len=m.d:=by
 simp [Stripe.len,stripe,add_mul]
lemma floor_eq (i:Index F) (x:ℝ):
  ⌊x/m.d⌋ = i.1 ↔ x∈(m.stripe i).band:=by
 rw [Int.floor_eq_iff,le_div_iff₀ m.pos,div_lt_iff₀ m.pos]
 rfl
lemma index_eq (z) (i:Index F):m.index F z=i ↔ z∈(m.stripe i).set:=by
 rw [Prod.ext_iff,Stripe.mem_set, ← m.floor_eq]
 rfl
lemma mem_stripe (F:Level) (z):z∈(m.stripe (m.index F z)).set:=
 (m.index_eq ..).mp rfl
lemma disjoint {i j:Index F} (hne:i≠j):
  Disjoint (m.stripe i).set (m.stripe j).set:=by
 rw [disjoint_left]
 intro z
 rw [← m.index_eq, ← m.index_eq]
 exact fun h h' => hne (h.symm.trans h')
lemma finite_meet (F:Level) (C:ℝ):
  {i:Index F | ∃ z∈(m.stripe i).set, |z.t| ≤ C}.Finite:=by
 refine ((finite_Icc ⌊-C/m.d⌋ ⌊C/m.d⌋).prod (finite_univ (α:=F.G))).subset ?_
 rintro i ⟨z,hz,h⟩
 rw [← (m.index_eq ..).mpr hz]
 have mono:Monotone fun x => ⌊x/m.d⌋ :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h m.pos.le)
 exact ⟨⟨mono (abs_le.mp h).1,mono (abs_le.mp h).2⟩,trivial⟩
def test (n:ℕ):Mesh where
 d:=1/((n:ℝ)+2)
 pos:=by positivity
 le:=by
  rw [div_le_iff₀ (by positivity:0<(n:ℝ)+2)]
  linarith only [Nat.cast_nonneg (α:=ℝ) n]
lemma tendsto_test:Tendsto (fun n => (test n).d) atTop (𝓝 0):=
 tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
end Mesh
structure Step (F:Level) (m:Mesh) where
 h:Index F → ℝ
 nn (i):0≤h i
 finite:{i | 0<h i}.Finite
lemma Step.ext {F:Level} {m:Mesh} {a₁ a₂:Step F m}
  (h1:a₁.h=a₂.h):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Step.mk.injEq]
 exact h1
namespace Step
variable {F:Level} {m:Mesh} (S:Step F m)
def supp:=S.finite.toFinset
@[simp] lemma mem_supp (i):i∈S.supp ↔ 0<S.h i:=S.finite.mem_toFinset
lemma h_zero {i} (hi:i∉S.supp):S.h i=0:=
 (not_lt.mp (mt (S.mem_supp i).mpr hi)).antisymm (S.nn i)
def prof := ∑ i∈S.supp,(m.stripe i).packet (S.h i)
lemma prof_on {i z} (hz:z∈(m.stripe i).set):S.prof z=S.h i:=by
 rw [prof,Profile.sum_apply,Finset.sum_eq_single i]
 · exact Stripe.packet_of_mem _ hz _
 · intro j _ hji
   exact Stripe.packet_of_notMem _ (disjoint_right.mp (m.disjoint hji) hz) _
 · intro hi; simp [S.h_zero hi]
lemma prof_apply (z):S.prof z=S.h (m.index F z):=S.prof_on (m.mem_stripe F z)
lemma prof_nonneg:0≤S.prof:=by
 intro z; rw [prof_apply]; exact S.nn _
lemma packet_le (i):(m.stripe i).packet (S.h i)≤S.prof:=
 Stripe.packet_le _ S.prof_nonneg fun _ hz => (S.prof_on hz).ge
lemma prof_level:S.prof.AtLevel F:=
 Profile.AtLevel.sum (fun _ _ => Stripe.packet_level ..)
lemma prof_basic:S.prof.Basic:=
 ⟨S.prof_nonneg,Profile.Compact.sum (fun i _ => (Stripe.packet_basic _ (S.nn i)).compact)⟩
lemma mu_prof:S.prof.mu = ∑ i∈S.supp,S.h i*(m.stripe i).κ:=by
 rw [prof,Profile.mu_sum]
 simp_rw [Stripe.mu_packet]
lemma nu_prof:S.prof.nu = ∑ i∈S.supp,S.h i*(m.stripe i).ικ:=by
 rw [prof,Profile.nu_sum]
 simp_rw [Stripe.nu_packet]
lemma prof_le {p:Profile} (hp:0≤p)
  (h : ∀ i∈S.supp,(m.stripe i).packet (S.h i)≤p):
  S.prof≤p:=by
 intro z
 let i:=m.index F z
 rw [prof_apply]
 by_cases hi:i∈S.supp
 · exact le_trans (Stripe.packet_of_mem _ (m.mem_stripe F z) _).ge (h i hi z)
 · exact le_trans (S.h_zero hi).le (hp z)
lemma prof_eq_sup {t:Finset (Index F)} (ht:t.Nonempty) (hs:S.supp⊆t):
  S.prof=t.sup' ht (fun i => (m.stripe i).packet (S.h i)):=by
 let f:=fun i => (m.stripe i).packet (S.h i)
 apply le_antisymm
 · apply S.prof_le
   · obtain ⟨i,hi⟩:=ht
     exact (Stripe.packet_nonneg _ (S.nn i)).trans (Finset.le_sup' f hi)
   · exact fun i hi => Finset.le_sup' f (hs hi)
 · exact Finset.sup'_le _ _ (fun i _ => S.packet_le i)
lemma prof_eq_zero (he:S.supp = ∅):S.prof=0:=by simp [prof,he]
lemma prof_eq_sum {t:Finset (Index F)} (hs:S.supp⊆t):
  S.prof = ∑ i∈t,(m.stripe i).packet (S.h i):=
 Finset.sum_subset hs (by intro i _ hi; simp [S.h_zero hi])
instance:Add (Step F m):=⟨fun S T =>
 ⟨fun i => S.h i+T.h i,
  fun i => add_nonneg (S.nn _) (T.nn _),
  (S.finite.union T.finite).subset (by
   intro i (hi:0<S.h i+T.h i)
   change 0<S.h i∨0<T.h i
   by_contra! hf
   exact hi.not_ge (add_nonpos hf.1 hf.2))⟩⟩
@[simp] lemma add_h (T:Step F m) (i):
  (S+T).h i=S.h i+T.h i:=rfl
@[simp] lemma add_prof (T:Step F m):
  (S+T).prof=S.prof+T.prof:=by
 apply Profile.ext; intro z; simp [prof_apply]
instance:Min (Step F m):=⟨fun S T =>
 ⟨fun i => min (S.h i) (T.h i),
  fun _ => le_min (S.nn _) (T.nn _),
  S.finite.subset (fun i h => lt_of_lt_of_le (a:=0) h (min_le_left (S.h i) (T.h i)))⟩⟩
@[simp] lemma inf_h (T:Step F m) (i):
  (S⊓T).h i=S.h i⊓T.h i:=rfl
@[simp] lemma inf_prof (T:Step F m):
  (S⊓T).prof=S.prof⊓T.prof:=by
 apply Profile.ext; intro z; simp [prof_apply]
def scale {a:ℝ} (ha:0≤a):Step F m where
 h i:=a*S.h i
 nn i:=mul_nonneg ha (S.nn i)
 finite:=S.finite.subset (fun _ h => pos_of_mul_pos_right h ha)
@[simp] lemma scale_h {a:ℝ} (ha:0≤a) (i):
  (S.scale ha).h i=a*S.h i:=rfl
@[simp] lemma scale_prof {a:ℝ} (ha:0≤a):
  (S.scale ha).prof=a•S.prof:=by
 apply Profile.ext; intro z; simp [prof_apply]
def lower := ∑ i∈S.supp,S.h i*(Real.exp (m.stripe i).x*(m.stripe i).κ)
lemma lower_le_nu:S.lower≤S.prof.nu:=by
 rw [nu_prof]
 exact Finset.sum_le_sum (fun i _ =>
  mul_le_mul_of_nonneg_left (Stripe.lower_le _) (S.nn _))
lemma nu_le_exp_mul_lower:S.prof.nu≤Real.exp m.d*S.lower:=by
 rw [nu_prof,lower,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _ => ?_
 rw [mul_left_comm, ← mul_assoc (Real.exp m.d), ← Real.exp_add]
 have:m.d+(m.stripe i).x=(m.stripe i).y:=
  (eq_sub_iff_add_eq.mp (m.stripe_len i).symm)
 rw [this]
 exact mul_le_mul_of_nonneg_left (Stripe.le_upper _) (S.nn _)
lemma tendsto_lower {m:ℕ → Mesh} (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0))
  (t : ∀ n,Step F (m n)) {c}
  (h:Tendsto (fun n => (t n).prof.nu) atTop (𝓝 c)):
  Tendsto (fun n => (t n).lower) atTop (𝓝 c):=by
 have h':Tendsto (fun n => (t n).prof.nu/Real.exp (m n).d) atTop (𝓝 c):=by
  simpa using! h.div hm.rexp (Real.exp_pos _).ne'
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' h
  (fun n => (div_le_iff₀' (Real.exp_pos _)).mpr (nu_le_exp_mul_lower _))
  (fun _ => lower_le_nu _)
end Step
end BSD.P2.Film
namespace BSD.P2.Profile
open Film MeasureTheory
structure Rises (p:Profile) (f:ℕ → Profile):Prop where
 nn (n):0≤f n
 le (n):f n≤p
 lim (z):Tendsto (fun n => f n z) atTop (𝓝 (p z))
variable {p q:Profile} {f g:ℕ → Profile}
lemma Rises.mu (h:p.Rises f):Tendsto (fun n => (f n).mu) atTop (𝓝 p.mu):=by
 refine tendsto_integral_of_dominated_convergence p
  (fun n => (f n).integrable.1) p.integrable ?_ (.of_forall h.lim)
 intro n
 refine .of_forall fun z => ?_
 rw [Real.norm_of_nonneg (h.nn n z)]
 exact h.le n z
lemma Rises.nu (h:p.Rises f):Tendsto (fun n => (f n).nu) atTop (𝓝 p.nu):=by
 refine tendsto_integral_of_dominated_convergence _
  (fun n => (f n).integrable_R.1) p.integrable_R ?_ (.of_forall fun z => (h.lim z).const_mul _)
 intro n
 refine .of_forall fun z => ?_
 rw [Real.norm_of_nonneg (mul_nonneg z.R_pos.le (h.nn n z))]
 exact mul_le_mul_of_nonneg_left (h.le n z) z.R_pos.le
variable {F:Level}
lemma AtLevel.eventually_stripe (h:p.AtLevel F)
  {m:ℕ → Mesh} (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0))
  (z:TimeAxis) {P:ℝ → Prop} (hz : ∀ᶠ y in 𝓝 z,P (p y)):
  ∀ᶠ n in atTop, ∀ y∈closure ((m n).stripe ((m n).index F z)).set,P (p y):=by
 have h' : ∀ᶠ t:ℝ in 𝓝 z.t,P (p ⟨t,z.g⟩):=by
  have hc:Continuous (fun t:ℝ => (⟨t,z.g⟩:TimeAxis)):=(TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => z.g) continuous_id continuous_const)
  exact hc.continuousAt.eventually hz
 obtain ⟨ε,hε,hf⟩:=Metric.eventually_nhds_iff.mp h'
 filter_upwards [hm.eventually (gt_mem_nhds hε)] with n hn y hy
 have he:p y=p ⟨y.t,z.g⟩:=by
  apply h
  apply TimeType.ext
  · rfl
  · exact ((Stripe.mem_closure _ _).mp hy).2
 rw [he]
 apply hf
 rw [Real.dist_eq]
 apply lt_of_le_of_lt (Stripe.abs_sub_le _ hy (subset_closure ((m n).mem_stripe F z)))
 rwa [Mesh.stripe_len]
def Basic.inner (hp:p.Basic) (F:Level) (m:Mesh):Step F m where
 h i:=sInf (p '' (m.stripe i).set)
 nn i:=le_csInf ((m.stripe i).nonempty_set.image p) (by rintro _ ⟨z,_,rfl⟩; exact hp.nonneg z)
 finite:=by
  obtain ⟨C,hC⟩:=hp.compact
  refine (m.finite_meet F C).subset ?_
  intro i (hi:0<sInf (p '' (m.stripe i).set))
  obtain ⟨z,hz⟩:=(m.stripe i).nonempty_set
  refine ⟨z,hz,hC z (hi.trans_le (csInf_le ?_ ⟨z,hz,rfl⟩)).ne'⟩
  exact ⟨0,by rintro _ ⟨y,_,rfl⟩; exact hp.nonneg y⟩
lemma Basic.inner_le (hp:p.Basic) (F:Level) (m:Mesh):(hp.inner F m).prof≤p:=by
 intro z
 rw [Step.prof_apply]
 exact csInf_le ⟨0,by rintro _ ⟨y,_,rfl⟩; exact hp.nonneg y⟩ ⟨z,m.mem_stripe F z,rfl⟩
lemma Lsc.rises_inner (hp:p.Lsc) (hpF:p.AtLevel F)
  {m:ℕ → Mesh} (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0)):
  p.Rises fun n => (hp.toBasic.inner F (m n)).prof:=by
 refine ⟨fun _ => Step.prof_nonneg _,fun _ => hp.toBasic.inner_le _ _,fun z => ?_⟩
 refine tendsto_order.2 ⟨?_,fun _ h => .of_forall fun n => ((hp.toBasic.inner_le _ _) z).trans_lt h⟩
 intro a ha
 obtain ⟨b,hab,hb⟩:=exists_between ha
 filter_upwards [hpF.eventually_stripe hm z (P:=(b < ·)) (hp.lsc z b hb)] with n hn
 rw [Step.prof_apply]
 exact hab.trans_le (le_csInf (Stripe.nonempty_set _ |>.image p)
  (by rintro _ ⟨y,hy,rfl⟩; exact (hn y (subset_closure hy)).le))
end BSD.P2.Profile
end CurveBSD
end
end
section
noncomputable section
open Filter
namespace CurveBSD
open Set Filter Topology MeasureTheory
namespace BSD.P2.Profile
open Film
variable {F:Level} {p q:Profile}
structure Usc (p:Profile):Prop extends Basic p where
 usc:UpperSemicontinuous p
lemma exists_usc (hp:0≤p) (hpF:p.AtLevel F) {ε:ℝ} (hε:0<ε):
  ∃ q,q≤p∧q.AtLevel F∧q.Usc ∧ |q-p|.mu<ε:=by
 let g (z:TimeAxis):F.Time×ℝ:=(F.resTime z,p z)
 have gm:Measurable g:=F.continuous_resTime.measurable.prodMk p.measurable
 have ge:Function.FactorsThrough g F.resTime:=
  fun _ _ e => Prod.ext e (hpF e)
 let μ:=volume.withDensity (fun z => ENNReal.ofReal (p z))
 have:IsFiniteMeasure μ:=isFiniteMeasure_withDensity p.integrable.lintegral_lt_top.ne
 let S:Set (F.Time×ℝ):={x | x.2=p.down F x.1}
 have Sm:MeasurableSet S:=
  measurableSet_eq_fun measurable_snd ((p.measurable_down F).comp measurable_fst)
 have Smem (z):g z∈S:=(hpF.down_resTime z).symm
 obtain ⟨K,hsub,hK,hl⟩:=Sm.exists_isCompact_sdiff_lt
  (measure_ne_top (μ.map g) S) (ENNReal.ofReal_pos.mpr hε).ne'
 let X:=g ⁻¹' K
 have Xm:MeasurableSet X:=gm hK.measurableSet
 let f:=X.indicator p.toFun
 have fn (z):0≤f z:=indicator_nonneg (fun z _ => hp z) z
 have fl (z):f z≤p z:=by
  by_cases hz:z∈X
  · rw [show f z=_ from indicator_of_mem hz _]
  · rw [show f z=_ from indicator_of_notMem hz _]
    exact hp z
 have fF:Function.FactorsThrough f F.resTime:=by
  intro x y e
  classical
  simp only [f,X,indicator,mem_preimage,ge e,hpF e]
 let q:Profile:={
  toFun:=f
  level':=⟨F,fF⟩
  meas:=fun g => (p.measurable.indicator Xm).comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable
  tail:=p.tail.mono fun z => by
   rw [abs_of_nonneg (fn z),abs_of_nonneg (hp z)]
   exact fl z
 }
 refine ⟨q,fl,fF,⟨⟨fn, ?_⟩, ?_⟩, ?_⟩
 · have hc:Continuous (fun x:F.Time×ℝ => |x.1.t|):=(TimeType.continuous_t.comp continuous_fst).abs
   obtain ⟨C,hC⟩:=(hK.image hc).bddAbove
   refine ⟨C,fun z hz => ?_⟩
   have:z∈X:=by_contra fun h => hz (indicator_of_notMem h _)
   exact hC ⟨g z,this,rfl⟩
 · change UpperSemicontinuous f
   rw [upperSemicontinuous_iff_isClosed_preimage]
   intro a
   rcases le_or_gt a 0 with ha|ha
   · rw [eq_univ_of_forall (s:=f ⁻¹' Ici a) (fun z => ha.trans (fn z))]
     exact isClosed_univ
   have:f ⁻¹' Ici a=F.resTime ⁻¹' (Prod.fst '' (K∩Prod.snd ⁻¹' Ici a)):=by
    ext z
    constructor
    · intro (h:a≤f z)
      have hz:z∈X:=by_contra fun hn => (ha.trans_le h).ne' (indicator_of_notMem hn _)
      exact ⟨g z,⟨hz,h.trans (fl z)⟩,rfl⟩
    · rintro ⟨x,⟨hxk,hxa⟩,hx⟩
      have:x=g z:=by
       have hx':x.2=p.down F x.1:=hsub hxk
       rw [hx,hpF.down_resTime] at hx'
       exact Prod.ext hx hx'
      subst x
      exact show a≤f z from le_trans hxa (indicator_of_mem (show z∈X from hxk) _).ge
   rw [this]
   exact ((hK.inter_right (isClosed_Ici.preimage continuous_snd)).image
    continuous_fst).isClosed.preimage F.continuous_resTime
 · have:g ⁻¹' (S \ K)=Xᶜ:=by
    ext z; exact and_iff_right (Smem z)
   rw [Measure.map_apply gm (Sm.diff hK.measurableSet),this,withDensity_apply _ Xm.compl,
    ← lintegral_indicator Xm.compl] at hl
   apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
   rw [mu,ofReal_integral_eq_lintegral_ofReal |q-p|.integrable (.of_forall (fun _ => abs_nonneg _))]
   refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hl
   change ENNReal.ofReal |X.indicator p.toFun z-p z| = _
   by_cases hz:z∈X
   · rw [indicator_of_mem hz,sub_self,abs_zero,ENNReal.ofReal_zero,
       indicator_of_notMem (show z∉Xᶜ from not_not.mpr hz)]
   · rw [indicator_of_notMem hz,indicator_of_mem (show z∈Xᶜ from hz),
       zero_sub,abs_neg,abs_of_nonneg (hp z)]
namespace Usc
variable (h:p.Usc)
private lemma sample_exists (h:p.Usc) (I:Stripe F):
  ∃ z∈closure I.set,IsMaxOn p (closure I.set) z:=
 (h.usc.upperSemicontinuousOn _).exists_isMaxOn
  (I.nonempty_set.mono subset_closure) I.cell.isCompact_closure_set
def sample (h:p.Usc) (I:Stripe F):=(h.sample_exists I).choose
lemma sample_mem (I:Stripe F):h.sample I∈closure I.set:=
 (h.sample_exists I).choose_spec.1
lemma le_sample (I:Stripe F) {z} (hz:z∈closure I.set):p z≤p (h.sample I):=
 (h.sample_exists I).choose_spec.2 hz
private lemma radius (I:Stripe F) {C:ℝ} {z} (hz:z∈I.set)
  (hC : |(h.sample I).t| ≤ C) : |z.t| ≤ 0.54+C:=
 calc
  _ ≤ |z.t-(h.sample I).t| + |(h.sample I).t| := by
   simpa using abs_add_le (z.t-(h.sample I).t) (h.sample I).t
  _≤_:=add_le_add ((I.abs_sub_le (subset_closure hz) (h.sample_mem I)).trans I.len_le) hC
def outer (h:p.Usc) (F:Level) (m:Mesh):Step F m where
 h i:=p (h.sample (m.stripe i))
 nn i:=h.nonneg _
 finite:=by
  obtain ⟨C,hC⟩:=h.compact
  refine (m.finite_meet F (0.54+C)).subset ?_
  intro i (hi:0<p (h.sample (m.stripe i)))
  obtain ⟨z,hz⟩:=(m.stripe i).nonempty_set
  exact ⟨z,hz,h.radius _ hz (hC _ hi.ne')⟩
lemma outer_h (m:Mesh) (i):(h.outer F m).h i=p (h.sample (m.stripe i)):=by rfl
lemma outer_apply (F:Level) (m:Mesh) (z):
  (h.outer F m).prof z=p (h.sample (m.stripe (m.index F z))):=
 Step.prof_apply _ _
lemma le_outer (F:Level) (m:Mesh):p≤(h.outer F m).prof:=by
 intro z
 rw [outer_apply]
 exact h.le_sample _ (subset_closure (m.mem_stripe F z))
variable {m:ℕ → Mesh} (hF:p.AtLevel F) (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0))
include hF hm
lemma tendsto_outer (z):
  Tendsto (fun n => (h.outer F (m n)).prof z) atTop (𝓝 (p z)):=by
 refine tendsto_order.2 ⟨fun _ lt => .of_forall fun _ => lt.trans_le (h.le_outer _ _ z), ?_⟩
 intro b hb
 filter_upwards [hF.eventually_stripe hm z (P:=(· < b)) (h.usc z b hb)] with n hn
 rw [outer_apply]
 exact hn _ (h.sample_mem _)
lemma tendsto_mu_outer:
  Tendsto (fun n => (h.outer F (m n)).prof.mu) atTop (𝓝 p.mu):=by
 obtain ⟨C,hC⟩:=h.compact
 obtain ⟨B,hB⟩:=p.bounded
 let S:Set TimeAxis:=TimeType.t ⁻¹' Icc (-(0.54+C)) (0.54+C)
 have hS:IsCompact S:=TimeType.isCompact_preimage_t isCompact_Icc
 refine tendsto_integral_of_dominated_convergence (S.indicator fun _ => B)
  (fun _ => Profile.integrable _ |>.1)
  ((integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet)
  ?_ (.of_forall (h.tendsto_outer hF hm))
 intro n
 refine .of_forall fun z => ?_
 rw [outer_apply,Real.norm_eq_abs]
 by_cases hz:z∈S
 · rw [indicator_of_mem hz]; exact hB _
 · have:p (h.sample ((m n).stripe ((m n).index F z)))=0:=by
    by_contra ne
    exact hz (abs_le.mp (h.radius _ ((m n).mem_stripe F z) (hC _ ne)))
   rw [indicator_of_notMem hz,this,abs_zero]
lemma tendsto_mass_error_outer:
  Tendsto (fun n => |(h.outer F (m n)).prof-p|.mu) atTop (𝓝 0):=by
 have e:=(h.tendsto_mu_outer hF hm).sub_const p.mu
 rw [sub_self] at e
 refine e.congr fun n => ?_
 rw [abs_of_nonneg (sub_nonneg.mpr (h.le_outer _ _)),mu_sub]
end Usc
namespace MassTopology
scoped instance:SeminormedAddCommGroup Profile where
 norm p := |p|.mu
 dist p q := |p-q|.mu
 dist_self:=by simp
 dist_comm x y:=by rw [abs_sub_comm]
 dist_triangle x y z:=by rw [← mu_add]; exact mu_mono fun a => abs_sub_le (x a) (y a) (z a)
 dist_eq x y:=by change _ = |-x+y|.mu; rw [add_comm, ← sub_eq_add_neg,abs_sub_comm]
end MassTopology
open scoped MassTopology
lemma norm_mass (p:Profile) : ‖p‖ = |p|.mu:=rfl
lemma dist_mass (p q:Profile):dist p q = |p-q|.mu:=rfl
lemma continuous_mu:Continuous mu:=by
 refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
 intro p q
 rw [Real.dist_eq, ← mu_sub,NNReal.coe_one,one_mul]
 exact abs_mu_le _
namespace MassTopology
scoped instance:NormedSpace ℝ Profile where
 norm_smul_le a p:=by
  rw [norm_mass,norm_mass,Real.norm_eq_abs, ← mu_smul]
  apply mu_mono
  intro z; simp [abs_mul]
scoped instance:ContinuousSup Profile where
 continuous_sup:=by
  refine (LipschitzWith.of_dist_le_mul (K:=2) ?_).continuous
  rintro ⟨p,q⟩ ⟨p',q'⟩
  rw [Prod.dist_eq,NNReal.coe_ofNat,two_mul]
  refine le_trans ?_ (add_le_add (le_max_left ..) (le_max_right ..))
  rw [dist_mass,dist_mass,dist_mass, ← mu_add]
  refine mu_mono fun z => ?_
  exact (abs_max_sub_max_le_max (p z) (q z) (p' z) (q' z)).trans
   (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
scoped instance:ContinuousInf Profile where
 continuous_inf:=by
  have h:Continuous (fun p:Profile×Profile => -(-p.1 ⊔ -p.2)):=
   (continuous_fst.neg.sup continuous_snd.neg).neg
  simpa only [neg_sup,neg_neg] using h
end MassTopology
lemma Usc.tendsto_outer_mass (h:p.Usc)
  {m:ℕ → Mesh} (hF:p.AtLevel F) (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0)):
  Tendsto (fun n => (h.outer F (m n)).prof) atTop (𝓝 p):=
 tendsto_iff_dist_tendsto_zero.mpr (h.tendsto_mass_error_outer hF hm)
lemma approx_step (hp:0≤p) (hF:p.AtLevel F)
  {m:ℕ → Mesh} (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0)) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∃ s:Step F (m n),dist s.prof p<ε ∧
   ∀ i, ∃ z∈closure ((m n).stripe i).set,s.h i≤p z:=by
 obtain ⟨q,le,qF,hq,h⟩:=exists_usc hp hF (half_pos hε)
 filter_upwards [Metric.tendsto_nhds.mp (hq.tendsto_outer_mass qF hm) _ (half_pos hε)] with n hn
 exact ⟨hq.outer F (m n),(dist_triangle _ q _).trans_lt
  (add_halves ε ▸ add_lt_add hn h),fun i => ⟨_,hq.sample_mem _,le _⟩⟩
lemma exists_steps (hp:0≤p) (hF:p.AtLevel F)
  {m:ℕ → Mesh} (hm:Tendsto (fun n => (m n).d) atTop (𝓝 0)):
  ∃ s : ∀ n,Step F (m n),Tendsto (fun n => (s n).prof) atTop (𝓝 p) ∧
   ∀ n i, ∃ z∈closure ((m n).stripe i).set,(s n).h i≤p z:=by
 let ok (n) (t:Step F (m n)):=
  ∀ i, ∃ z∈closure ((m n).stripe i).set,t.h i≤p z
 have aux (n) : ∃ s,ok n s ∧ ∀ t,ok n t →
   dist s.prof p<dist t.prof p+(m n).d:=by
  obtain ⟨q,le, -, hq, -⟩:=exists_usc hp hF zero_lt_one
  let g (s:Step F (m n)):=dist s.prof p
  let X:=g '' {s | ok n s}
  have hx:X.Nonempty:=
   Nonempty.image g ⟨hq.outer F _,fun i => ⟨_,hq.sample_mem _,le _⟩⟩
  have hb:BddBelow X:=⟨0,by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
  obtain ⟨_,⟨s,hs,rfl⟩,h⟩:=exists_lt_of_csInf_lt hx (lt_add_of_pos_right _ (m n).pos)
  exact ⟨s,hs,fun t ht => h.trans_le (add_le_add_left (csInf_le hb ⟨t,ht,rfl⟩) _)⟩
 choose s hs hb using aux
 refine ⟨s,Metric.tendsto_nhds.mpr fun ε hε => ?_,hs⟩
 filter_upwards [approx_step hp hF hm (half_pos hε),
  hm.eventually (gt_mem_nhds (half_pos hε))] with n ha hd
 obtain ⟨t,lt,ht⟩:=ha
 exact (hb n t ht).trans (by simpa using add_lt_add lt hd)
lemma dist_right (p q:Profile) (z):
  dist (p.right z) (q.right z)=dist p q:=by
 rw [dist_mass, ← right_sub, ← right_abs,mu_right,dist_mass]
end BSD.P2.Profile
end CurveBSD
end
end
section
open Filter
namespace CurveBSD.BSD.P2.Level.DiscrimImpl
open NumberField Filter
lemma unram_iff_ramificationIdx {F:Level} (v:FPlace F):
  F.Unram v.p ↔ v.ramificationIdx ℚ=1:=by
 let i:F →ₐ[ℚ] AlgebraicClosure ℚ:=F.toIntermediateField.val
 have he:F.res=(GalAbs.quotient i).toMonoidHom:=by
  refine MonoidHom.ext fun g => AlgEquiv.ext fun x => i.injective ?_
  exact (F.coe_res g x).trans (GalAbs.quotient_apply i g x).symm
 rw [Unram,he]
 refine ((ratPlace v.p).inertia_le_ker_iff i).trans ?_
 obtain ⟨g,hg⟩:=FPlace.exists_smul_eq (v.below_rat.trans ((ratPlace v.p).below_over i).symm)
 rw [← hg,FPlace.ramificationIdx_smul]
lemma unram_iff_not_dvd_discr {F:Level} {p:Nat.Primes}:
  F.Unram p ↔ ¬ (p:ℤ)∣discr F:=by
 rw [not_dvd_discr_iff_ramificationIdx]
 constructor
 · rintro h v rfl
   exact (unram_iff_ramificationIdx v).mp h
 · intro h
   obtain ⟨v,hv⟩:=FPlace.below_surjective ℚ F (ratPlace p)
   have he:v.p=p:=v.below_rat.symm.trans hv
   rw [← he,unram_iff_ramificationIdx]
   exact h v he
lemma eventually_unram (F:Level) : ∀ᶠ p in cofinite,F.Unram p:=by
 apply (show Set.Finite ((↑) ⁻¹' ((discr F).natAbs.primeFactors:Set ℕ):Set Nat.Primes)
  from Finset.finite_toSet _ |>.preimage (Subtype.val_injective.injOn)).subset
 intro p hp
 have hp:=not_not.mp (unram_iff_not_dvd_discr.not.mp hp)
 exact Nat.mem_primeFactors.mpr
  ⟨p.prop,by simpa using Int.natAbs_dvd_natAbs.mpr hp,
   Int.natAbs_ne_zero.mpr (discr_ne_zero _)⟩
lemma logRootDisc_le (F:Level) (S:Finset Nat.Primes) (h : ∀ p∉S,F.Unram p):
  F.logRootDisc≤(∑ p∈S,Real.log (p:ℝ))+Real.log (Module.finrank ℚ F):=by
 let d:=Module.finrank ℚ F
 let m := ∏ p∈S,(p:ℕ)
 have hd:0<d:=Module.finrank_pos
 have hd':(0:ℝ)<d:=Nat.cast_pos.mpr hd
 have hm : 0 < m := Finset.prod_pos fun p _ => p.prop.pos
 have hle : |(discr F:ℝ)| ≤ ((d:ℝ)*m)^d:=by
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_mul, ← Nat.cast_pow,Nat.cast_le]
  apply Nat.le_of_dvd (pow_pos (Nat.mul_pos hd hm) _)
  refine natAbs_discr_dvd_pow F m fun p hp => Finset.dvd_prod_of_mem _ ?_
  by_contra hn
  exact unram_iff_not_dvd_discr.mp (h p hn) hp
 apply (div_le_iff₀' hd').mpr
 apply (Real.log_le_log (abs_pos.mpr <| by exact_mod_cast discr_ne_zero F) hle).trans
 rw [Real.log_pow,Real.log_mul hd'.ne' (Nat.cast_pos.mpr hm).ne',add_comm]
 dsimp only [m]
 rw [Nat.cast_prod,Real.log_prod (by exact fun p _ => Nat.cast_ne_zero.mpr p.prop.ne_zero)]
end CurveBSD.BSD.P2.Level.DiscrimImpl
end
section
open Filter
namespace CurveBSD.BSD.P2.Level
open NumberField Filter
lemma unram_iff_ramificationIdx {F:Level} (v:FPlace F):
  F.Unram v.p ↔ v.ramificationIdx ℚ=1:=by
 exact DiscrimImpl.unram_iff_ramificationIdx v
lemma eventually_unram (F:Level) : ∀ᶠ p in cofinite,F.Unram p:=by
 exact DiscrimImpl.eventually_unram F
lemma logRootDisc_le (F:Level) (S:Finset Nat.Primes) (h : ∀ p∉S,F.Unram p):
  F.logRootDisc≤(∑ p∈S,Real.log (p:ℝ))+Real.log (Module.finrank ℚ F):=by
 exact DiscrimImpl.logRootDisc_le F S h
end CurveBSD.BSD.P2.Level
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits
namespace BSD.P2
open H SharedCat
universe u
structure Tape (A:Arith.{u}) where
 obj (w:ℝ):A.C
 incl (w v:ℝ) (P:Pole):obj w ⟶ obj v
 cut (w:ℝ) (P:Pole):Cut (obj w)
namespace Tape
variable {A:Arith.{u}}
class Base (T:Tape A):Prop where
 neutral (w:ℝ):Neutral (T.obj w)
 mass (w:ℝ):P2.H.mass (T.obj w)=w⁺
 size (w:ℝ) {P:Pole} (hP:0≤P):size (T.cut w P)=(w-P.width)⁺
 rational (w:ℝ) {P:Pole} (hP:0≤P):Rational (T.cut w P)
 sup (w:ℝ) {P Q:Pole} (hP:0≤P) (hQ:0≤Q):
  T.cut w (P⊔Q)=T.cut w P⊓T.cut w Q
 zero (w:ℝ):T.incl w w 0=𝟙 _
 add {w v u:ℝ} {P Q:Pole} (hw:0≤w) (hP:0≤P) (pP:P.IsPin)
   (hQ:0≤Q) (pQ:Q.IsPin) (hv:v=w+P.width) (hu:u=v+Q.width):
  T.incl w v P ≫ T.incl v u Q=T.incl w u (P+Q)
 map_cut {w v:ℝ} {P Q:Pole} (hw:0≤w) (hP:0≤P) (pP:P.IsPin)
   (hQ:0≤Q) (hv:v=w+P.width):
  pushCut (T.incl w v P) (T.cut w Q)=T.cut v (P+Q)
variable (T:Tape A)
noncomputable def radix (p:Nat.Primes) (w v:ℝ):T.obj w ⟶ T.obj v:=
 T.incl w v ((v-w)•Pole.atBase (.finite p))
variable [T.Base]
instance (w:ℝ):Neutral (T.obj w):=Base.neutral _
@[simp] theorem mass_obj (w:ℝ):P2.H.mass (T.obj w)=w⁺ := Base.mass _
lemma size_cut (w:ℝ) {P:Pole} (hP:0≤P):
  size (T.cut w P)=(w-P.width)⁺ := Base.size _ hP
lemma rational_cut (w:ℝ) {P:Pole} (hP:0≤P):
  Rational (T.cut w P):=Base.rational _ hP
lemma cut_sup (w:ℝ) {P Q:Pole} (hP:0≤P) (hQ:0≤Q):
  T.cut w (P⊔Q)=T.cut w P⊓T.cut w Q:=Base.sup _ hP hQ
lemma cut_antitone (w:ℝ) {P Q:Pole} (hP:0≤P) (h:P≤Q):
  T.cut w Q≤T.cut w P:=by
 simpa [sup_eq_right.mpr h] using
  (T.cut_sup w hP (hP.trans h)).trans_le inf_le_left
@[simp] theorem incl_zero (w:ℝ):T.incl w w 0=𝟙 _:=Base.zero _
@[simp] theorem radix_self (p:Nat.Primes) (w:ℝ):T.radix p w w=𝟙 _:=by
 simp [radix]
end Tape
end BSD.P2
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MeasureTheory
open scoped Classical
namespace BSD.P2
open H SharedCat
variable {A:Arith} {X Y:A.C}
namespace H
abbrev face (s:Cut X):A.C:=(sat s).quot
abbrev faceπ (s:Cut X):X ⟶ face s:=(sat s).proj
def faceMap (f:X ⟶ Y) (s:Cut X) (t:Cut Y):face s ⟶ face t:=
 Classical.epsilon fun g => faceπ s ≫ g=f ≫ faceπ t
lemma faceMap_eq (f:X ⟶ Y) {s:Cut X} {t:Cut Y} {g:face s ⟶ face t}
  (h:faceπ s ≫ g=f ≫ faceπ t):
  faceMap f s t=g:=by
 rw [← cancel_epi (faceπ s),h]
 exact Classical.epsilon_spec (p:=fun g => faceπ s ≫ g=f ≫ faceπ t) ⟨_,h⟩
end H
namespace Tape
open MonoidalCategory
variable (T:Tape A)
def kernel (w:ℝ) (p:Profile):Cut (T.obj w):=
 Classical.epsilon fun s => ∀ P:Pole,0≤P → P.IsAnchor →
  dist s (T.cut w P) ≤ ∫ z, |p z-P (.inr z)|
def rect (a b:ℝ) (f g:Profile):Cut (T.obj a ⊗ T.obj b):=
 cylL (T.kernel a f) _⊔cylR _ (T.kernel b g)
end Tape
end BSD.P2
end CurveBSD
end
section
universe u
namespace CurveBSD.BSD.P2.H
class Shifts (A:Arith.{u}) where
 depthFn:Pole → Depth A
 shiftAtFn:(F:Level) → Place F → Shift A
 shiftBaseFn:Place ℚ → Shift A
 depth_zero':
  depthFn 0=0
 depth_cost' {P:Pole} (p:0≤P) (hp:P.IsPin):
  (depthFn P).cost=P.width
 depth_add' {P Q:Pole} (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  depthFn (P+Q)=depthFn P+depthFn Q
 depth_inf' {P Q:Pole} (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  (depthFn (P⊓Q)).sub=(depthFn P).sub⊔(depthFn Q).sub
 depth_sup' {P Q:Pole} (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  (depthFn (P⊔Q)).sub=(depthFn P).sub⊓(depthFn Q).sub
 weight_shiftAt' (F:Level) (v:Place F):
  (shiftAtFn F v).weight=F.mass v
 weight_shiftBase' (v:Place ℚ):
  (shiftBaseFn v).weight=1
 depth_place' (F : Level) (v : Place F) {s : ℝ} (hs : 0 ≤ s) :
  depthFn (s•(Cell.place F v).pole)=shiftAtFn F v s
 depth_base' (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
  depthFn (s•Pole.atBase v)=shiftBaseFn v s
namespace Arith
variable (A:Arith.{u}) [Shifts A]
def depth:Pole → Depth A:=Shifts.depthFn
def shiftAt:(F:Level) → Place F → Shift A:=Shifts.shiftAtFn
def shiftBase:Place ℚ → Shift A:=Shifts.shiftBaseFn
abbrev shiftP (p:Nat.Primes):=A.shiftBase (.finite (ratPlace p))
@[simp] theorem depth_zero:
  A.depth 0=0:=
 Shifts.depth_zero' (A:=A)
lemma depth_cost {P:Pole} (p:0≤P) (hp:P.IsPin):
  (A.depth P).cost=P.width:=
 Shifts.depth_cost' (A:=A) p hp
lemma depth_add {P Q:Pole} (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  A.depth (P+Q)=A.depth P+A.depth Q:=
 Shifts.depth_add' (A:=A) p hp q hq
lemma depth_inf {P Q:Pole} (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  (A.depth (P⊓Q)).sub=(A.depth P).sub⊔(A.depth Q).sub:=
 Shifts.depth_inf' (A:=A) p hp q hq
lemma depth_sup {P Q:Pole} (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  (A.depth (P⊔Q)).sub=(A.depth P).sub⊓(A.depth Q).sub:=
 Shifts.depth_sup' (A:=A) p hp q hq
@[simp] theorem weight_shiftAt (F:Level) (v:Place F):
  (A.shiftAt F v).weight=F.mass v:=
 Shifts.weight_shiftAt' (A:=A) F v
@[simp] theorem weight_shiftBase (v:Place ℚ):
  (A.shiftBase v).weight=1:=
 Shifts.weight_shiftBase' (A:=A) v
theorem depth_place (F : Level) (v : Place F) {s : ℝ} (hs : 0 ≤ s) :
  A.depth (s•(Cell.place F v).pole)=A.shiftAt F v s:=
 Shifts.depth_place' (A:=A) F v hs
theorem depth_base (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
  A.depth (s•Pole.atBase v)=A.shiftBase v s:=
 Shifts.depth_base' (A:=A) v hs
end Arith
end CurveBSD.BSD.P2.H
end
namespace CurveBSD.BSD.H.Restrict.Prob
open MeasureTheory Real Set
structure Drum (n m:ℕ) where
 info:ℝ
 step:ℝ
 target:ℝ
 quota:ℕ
 pos:0<step
 nonneg:0≤target
namespace Drum
abbrev State (m:ℕ):=Option (Fin m)
abbrev Tape (n m:ℕ):=Fin n → State m
abbrev Time (n:ℕ):=Fin (n+1)
abbrev Room (n:ℕ):=Fin n → ℝ
variable {n m:ℕ}
def span (t:Time n):=Finset.univ.filter fun j:Fin n => j.castSucc<t
@[simp] lemma mem_span {t:Time n} {j}:j∈span t ↔ j.castSucc<t:=by
 simp [span]
lemma span_mono:Monotone (span (n:=n)):=
 fun _ _ h _ hj => mem_span.mpr ((mem_span.mp hj).trans_le h)
@[simp] lemma span_zero:span (n:=n) 0 = ∅ := by ext; simp
@[simp] lemma span_last:span (Fin.last n)=Finset.univ:=by
 ext
 rw [mem_span]
 simp
lemma span_succ (i:Fin n):
  span i.succ=insert i (span i.castSucc):=by
 ext
 simp only [mem_span,Finset.mem_insert]
 rename_i j
 change j.val < i.val+1 ↔ j = i ∨ j.val < i.val
 omega
structure Heard (t:Time n) (A:Set (Room n)):Prop where
 meas:MeasurableSet A
 dep:DependsOn (· ∈ A) (span t:Set _)
namespace Heard
variable {t:Time n} {A B:Set (Room n)}
lemma mono (h:Heard t A) {u} (le:t≤u):Heard u A:=
 ⟨h.meas,h.dep.mono (fun _ hj => span_mono le hj)⟩
lemma inter (h:Heard t A) (k:Heard t B):Heard t (A∩B) where
 meas:=h.meas.inter k.meas
 dep:=by intro x y e; simp only [mem_inter_iff,h.dep e,k.dep e]
lemma fixed (c:Prop):Heard (n:=n) t {_x | c}:=
 ⟨MeasurableSet.const _,fun _ _ _ => rfl⟩
lemma iInter {ι:Sort*} [Countable ι] {f:ι → Set (Room n)}
  (h : ∀ i,Heard t (f i)):Heard t (⋂ i,f i) where
 meas:=MeasurableSet.iInter fun i => (h i).meas
 dep:=by intro x y e; simp only [mem_iInter,(h _).dep e]
lemma compl (h:Heard t A):Heard t Aᶜ where
 meas:=h.meas.compl
 dep:=by intro x y e; simp only [mem_compl_iff,h.dep e]
lemma union {ι:Sort*} [Countable ι] {f:ι → Set (Room n)}
  (h : ∀ i,Heard t (f i)):Heard t (⋃ i,f i) where
 meas:=MeasurableSet.iUnion fun i => (h i).meas
 dep:=by intro x y e; simp only [mem_iUnion,(h _).dep e]
end Heard
variable (d:Drum n m)
def drift:=d.info/n
lemma card_span (a:Time n):(span a).card=a:=by
 induction a using Fin.induction with
 | zero => simp
 | succ i ih => rw [span_succ,Finset.card_insert_of_notMem (by simp),ih]; rfl
def run (a b:Time n):=span b \ span a
lemma card_run {a b:Time n} (h:a≤b):
  (run a b).card=b.val-a.val:=by
 rw [run,Finset.card_sdiff_of_subset (span_mono h),card_span,card_span]
lemma run_succ {a : Time n} {i : Fin n} (h : a ≤ i.castSucc) :
  run a i.succ=insert i (run a i.castSucc):=by
 ext j
 rw [run,run,span_succ]
 by_cases e:j=i
 · simp [e,h]
 · simp [e]
def gain (s:Finset (Fin n)) (x:Room n):=
 ∑ j∈s,(x j-d.drift)
lemma gain_run {a b:Time n} (h:a≤b) (x):
  d.gain (run a b) x=d.gain (span b) x-d.gain (span a) x:=
 Finset.sum_sdiff_eq_sub (span_mono h)
lemma heard_gain (a b:Time n) {s} (hs:MeasurableSet s):
  Heard b {x | d.gain (run a b) x∈s} where
 meas:=hs.preimage (by unfold gain; fun_prop)
 dep:=by
  intro x y e
  have h:d.gain (run a b) x=d.gain (run a b) y:=
   Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_sdiff.mp hj).1]
  simp only [Set.mem_ofPred,h]
def Fits (a:Time n):Prop:=a.val+d.quota≤n
def inside:=Ioo (-d.step) d.target
def band:Bool → Set ℝ
 | false => Icc (-(d.step+d.step^3)) (-d.step)
 | true => Icc d.target (d.target+d.step^3)
def live (a t:Time n):={x | ∀ c,a≤c → c≤t → d.gain (run a c) x∈d.inside}
lemma heard_live (a t):Heard t (d.live a t):=by
 simp only [live,Set.ofPred_forall]
 exact .iInter fun c => .iInter fun _ => .iInter fun h =>
  (d.heard_gain a c measurableSet_Ioo).mono h
def beat (k:Bool) (a b:Time n):=
 {x | (a<b∧b.val≤a.val+d.quota) ∧
  (∀ c,a≤c → c<b → d.gain (run a c) x∈d.inside) ∧
  d.gain (run a b) x∈d.band k}
lemma heard_beat (k a b):Heard b (d.beat k a b):=by
 rw [beat,Set.ofPred_and,Set.ofPred_and (p:=fun x => ∀ c,a≤c → c<b → d.gain (run a c) x∈d.inside)]
 apply (Heard.fixed _).inter
 apply Heard.inter
 · simp only [Set.ofPred_forall]
   exact .iInter fun c => .iInter fun _ => .iInter fun h =>
    (d.heard_gain a c measurableSet_Ioo).mono h.le
 · exact d.heard_gain a b (by cases k <;> exact measurableSet_Icc)
variable {d} {a b b':Time n} {k k':Bool} {x:Room n}
lemma stops (h:x∈d.beat k a b):d.gain (run a b) x∉d.inside:=by
 cases k
 · exact fun g => g.1.not_ge h.2.2.2
 · exact fun g => g.2.not_ge h.2.2.1
lemma unique_end (h:x∈d.beat k a b) (g:x∈d.beat k' a b'):b=b':=
 le_antisymm
  (le_of_not_gt fun lt => stops g (h.2.1 b' g.1.1.le lt))
  (le_of_not_gt fun lt => stops h (g.2.1 b h.1.1.le lt))
private lemma clash (h:x∈d.beat false a b) (g:x∈d.beat true a b'):False:=by
 obtain rfl:=unique_end h g
 have:d.target ≤ -d.step:=g.2.2.1.trans h.2.2.2
 linarith only [this,d.pos,d.nonneg]
private lemma live_iff (h:x∈d.beat k a b) (t):
  x∈d.live a t ↔ t<b:=
 ⟨fun g => lt_of_not_ge fun le => stops h (g b h.1.1.le le),
  fun lt c u v => h.2.1 c u (v.trans_lt lt)⟩
variable (d)
def offer:ℕ → Time n → Set (Room n)
 | 0,a => {_x | d.Fits a∧a=0}
 | j+1,b => {x | d.Fits b ∧ ∃ a, ∃ _h:a<b,x∈offer j a∧x∈d.beat false a b}
lemma heard_offer (j a):Heard a (d.offer j a):=by
 induction j generalizing a with
 | zero => rw [offer]; exact .fixed _
 | succ j ih =>
   simp only [offer,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_mem_eq]
   exact (Heard.fixed _).inter (.union fun b => .union fun lt =>
    ((ih b).mono lt.le).inter (d.heard_beat ..))
variable {d} {i j:ℕ}
lemma fit (h:x∈d.offer i a):d.Fits a:=by
 cases i <;> rw [offer] at h <;> exact h.1
lemma unique_offer (h:x∈d.offer i a) (g:x∈d.offer i b):a=b:=by
 induction i generalizing a b with
 | zero => rw [offer] at h g; exact h.2.trans g.2.symm
 | succ i ih =>
   rw [offer] at h g
   obtain ⟨_,_,h,v⟩:=h.2
   obtain ⟨_,_,g,w⟩:=g.2
   obtain rfl:=ih h g
   exact unique_end v w
private lemma earlier (h:x∈d.offer i a) (g:x∈d.offer j b) (lt:i<j):
  ∃ t≤b,x∈d.beat false a t:=by
 induction j generalizing b with
 | zero => omega
 | succ j ih =>
   rw [offer] at g
   obtain ⟨c,hc,g,v⟩:=g.2
   rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|lt
   · subst j
     obtain rfl:=unique_offer h g
     exact ⟨_,le_rfl,v⟩
   · obtain ⟨t,ht,w⟩:=ih g lt
     exact ⟨t,ht.trans hc.le,w⟩
variable (d)
def result (j:ℕ) (k:Bool) (a b:Time n):=
 d.offer j a∩d.beat k a b
lemma heard_result (j k a b):Heard b (d.result j k a b):=by
 by_cases h:a≤b
 · exact ((d.heard_offer j a).mono h).inter (d.heard_beat ..)
 · have:d.result j k a b = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => h hx.2.1.1.le
   rw [this]
   exact Heard.fixed False
def finish:State m → Set (Room n)
 | none => ⋃ a,d.offer m a
 | some w => ⋃ a, ⋃ b,d.result w true a b
lemma heard_finish (w):Heard (Fin.last n) (d.finish w):=by
 cases w with
 | none => exact .union fun a => (d.heard_offer m a).mono (Fin.le_last _)
 | some w => exact .union fun a => .union fun b => (d.heard_result w true a b).mono (Fin.le_last _)
private lemma maximal {d:Drum n m} {w:Fin m}
  (h:x∈d.finish (some w)) (g:x∈d.offer j a):
  j≤w.val:=by
 obtain ⟨_,_,hw⟩:=mem_iUnion₂.mp h
 by_contra! k
 obtain ⟨_,_,v⟩:=earlier hw.1 g k
 exact clash v hw.2
lemma finish_unique {w w'} (h:x∈d.finish w) (g:x∈d.finish w'):w=w':=by
 cases w <;> cases w'
 · rfl
 · obtain ⟨_,h⟩:=mem_iUnion.mp h
   have:=maximal g h; omega
 · obtain ⟨_,g⟩:=mem_iUnion.mp g
   have:=maximal h g; omega
 · obtain ⟨_,_,u⟩:=mem_iUnion₂.mp h
   obtain ⟨_,_,v⟩:=mem_iUnion₂.mp g
   exact congrArg some (Fin.ext ((maximal g u.1).antisymm (maximal h v.1)))
def playing (t:Time n) (w:Fin m):=
 ⋃ a≤t,d.offer w a∩d.live a t
lemma heard_playing (t w):Heard t (d.playing t w):=
 .union fun a => .union fun le =>
  ((d.heard_offer w a).mono le).inter (d.heard_live a t)
private lemma playing_le {t w w'} (h:x∈d.playing t w) (g:x∈d.playing t w'):
  w'≤w:=by
 obtain ⟨_,_,h⟩:=mem_iUnion₂.mp h
 obtain ⟨_,le,g⟩:=mem_iUnion₂.mp g
 by_contra! lt
 obtain ⟨_,u,v⟩:=earlier h.1 g.1 lt
 exact ((live_iff v t).mp h.2).not_ge (u.trans le)
open scoped Classical in
def bid (t:Time n) (x:Room n):State m:=
 if h : ∃ w,x∈d.playing t w then some h.choose else none
lemma bid_some {t} (w):d.bid t x=some w ↔ x∈d.playing t w:=by
 rw [bid]
 split
 · rename_i h
   rw [Option.some.injEq]
   exact ⟨fun e => e ▸ h.choose_spec,
    fun g => (d.playing_le g h.choose_spec).antisymm (d.playing_le h.choose_spec g)⟩
 · rename_i h
   exact ⟨by simp,fun g => (h ⟨w,g⟩).elim⟩
lemma heard_bid (t:Time n) (w:State m):
  Heard t {x | d.bid t x=w}:=by
 cases w with
 | some w =>
   simp only [bid_some,Set.ofPred_mem_eq]
   exact d.heard_playing ..
 | none =>
   have:{x | d.bid t x=none}=(⋃ w,d.playing t w)ᶜ:=by
    ext; simp [bid]
   rw [this]
   exact (Heard.union (d.heard_playing t)).compl
def event (w:State m) (p:Tape n m):=
 d.finish w∩{x | ∀ j:Fin n,d.bid j.castSucc x=p j}
lemma meas_finish (w):MeasurableSet (d.finish w):=
 (d.heard_finish _).meas
lemma meas_event (w p):MeasurableSet (d.event w p):=by
 apply (d.meas_finish w).inter
 rw [Set.ofPred_forall]
 exact MeasurableSet.iInter fun j => (d.heard_bid _ _).meas
lemma finish_cover (w):d.finish w ⊆ ⋃ p,d.event w p:=
 fun _ hx => mem_iUnion.mpr ⟨_,hx,fun _ => rfl⟩
def active (w:State m) (p:Tape n m):=
 Finset.univ.filter fun j => w≠none∧p j=w
lemma active_none (p:Tape n m):active none p = ∅ := by simp [active]
lemma active_run {w:Fin m} {p} (h:x∈d.result w true a b)
  (g:x∈d.event (some w) p):
  active (some w) p=run a b:=by
 ext j
 simp [active,← g.2 j,bid_some,run]
 constructor
 · intro k
   obtain ⟨_,le,k⟩:=mem_iUnion₂.mp k
   obtain rfl:=unique_offer h.1 k.1
   exact ⟨(live_iff h.2 _).mp k.2,le⟩
 · rintro ⟨lt,le⟩
   exact mem_iUnion₂.mpr ⟨a,le,h.1,(live_iff h.2 _).mpr lt⟩
lemma selected {w:Fin m} {p} (h:x∈d.event (some w) p):
  (active (some w) p).card≤d.quota ∧
  d.gain (active (some w) p) x∈Icc d.target (d.target+d.step^3):=by
 obtain ⟨a,b,g⟩:=mem_iUnion₂.mp h.1
 rw [d.active_run g h,card_run g.2.1.1.le]
 exact ⟨by have:=g.2.1.2; omega,g.2.2.2⟩
lemma beat_exists (pos:0<d.target)
  {a b} (hab:a≤b) (hb:b.val≤a.val+d.quota)
  (far:d.gain (run a b) x∉d.inside)
  (jump : ∀ i, |x i-d.drift| ≤ d.step^3):
  ∃ k c,x∈d.beat k a c:=by
 classical
 let S:=Finset.univ.filter fun c => a≤c∧d.gain (run a c) x∉d.inside
 have sb:b∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,far⟩
 obtain ⟨c,hc,min⟩:=S.exists_min_image id ⟨b,sb⟩
 obtain ⟨ac,out⟩:=(Finset.mem_filter.mp hc).2
 have bound:c.val≤a.val+d.quota:=Nat.le_trans (min _ sb) hb
 have inb : ∀ t,a≤t → t<c → d.gain (run a t) x∈d.inside:=by
  intro t le lt
  by_contra g
  exact lt.not_ge (min t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le,g⟩))
 have lt:a<c:=lt_of_le_of_ne ac (by
  rintro rfl
  rw [d.gain_run le_rfl,sub_self] at out
  exact out ⟨neg_lt_zero.mpr d.pos,pos⟩)
 cases c using Fin.cases with
 | zero => exact (lt.not_ge (Fin.zero_le _)).elim
 | succ i =>
   have le : a ≤ i.castSucc := Nat.le_of_lt_succ lt
   have eq:d.gain (run a i.succ) x =
     (x i-d.drift)+d.gain (run a i.castSucc) x:=by
    rw [run_succ le,gain,Finset.sum_insert (by simp [run])]
    rfl
   obtain ⟨lo,hi⟩:=inb _ le Fin.castSucc_lt_succ
   by_cases low:d.gain (run a i.succ) x ≤ -d.step
   · exact ⟨false,i.succ,⟨lt,bound⟩,inb,by linarith only [eq,lo,abs_le.mp (jump i)],low⟩
   · exact ⟨true,i.succ,⟨lt,bound⟩,inb,
      le_of_not_gt (fun g => out ⟨lt_of_not_ge low,g⟩),
      by linarith only [eq,hi,abs_le.mp (jump i)]⟩
end Drum
end CurveBSD.BSD.H.Restrict.Prob
section
open Filter
namespace CurveBSD
namespace BSD.H2
open Set Filter Filter Topology
class MassConv {ι:Type*} (l:Ultrafilter ι) (X:ι → Type*)
  [∀ i,Lattice (X i)] [∀ i,Shifted (X i)]:Prop where
 conv : ∃ m,Tendsto (fun i => mass (X i)) (l:Filter ι) (𝓝 m)
end BSD.H2
namespace BSD.CAT.UL
open Set Filter Filter Topology H2
variable {ι:Type*} {X:ι → Type*} [∀ i,Lattice (X i)] [∀ i,Shifted (X i)]
 [∀ i,MetricSpace (X i)] [∀ i,Loose (X i)] {l:Ultrafilter ι}
 {o x y z : ∀ i,X i} {a b c:UL l o}
omit [∀ i,Lattice (X i)] [∀ i,Shifted (X i)] [∀ i,Loose (X i)] in
lemma Rep.eq_of_ae (hx:a.Rep x) (hy:b.Rep y)
  (h : ∀ᶠ i in (l:Filter ι),x i=y i):a=b:=
 (hx.congr h).unique hy
section Lattice
local instance:Max (UL l o):=⟨fun a b => mk l o (fun i => a.repr i⊔b.repr i)⟩
lemma Bd.sup (hx:Bd l o x) (hy:Bd l o y):
  Bd l o (fun i => x i⊔y i):=
 bd_of_le (hx.tendsto.add hy.tendsto) (Eventually.of_forall fun i => by
  simpa using dist_sup_le (x i) (y i) (o i) (o i))
lemma Rep.sup₀ (hx:a.Rep x) (hy:b.Rep y):
  (a⊔b).Rep (fun i => x i⊔y i):=by
 have h:=(hx.dist_lim a.rep).add (hy.dist_lim b.rep)
 simp only [dist_self,add_zero] at h
 exact (a.rep.bd.sup b.rep.bd).rep.of_le h (Eventually.of_forall fun _ => dist_sup_le ..)
local instance:Min (UL l o):=⟨fun a b => mk l o (fun i => a.repr i⊓b.repr i)⟩
lemma Bd.inf (hx:Bd l o x) (hy:Bd l o y):
  Bd l o (fun i => x i⊓y i):=
 bd_of_le (hx.tendsto.add hy.tendsto) (Eventually.of_forall fun i => by
  simpa using dist_inf_le (x i) (y i) (o i) (o i))
lemma Rep.inf₀ (hx:a.Rep x) (hy:b.Rep y):
  (a⊓b).Rep (fun i => x i⊓y i):=by
 have h:=(hx.dist_lim a.rep).add (hy.dist_lim b.rep)
 simp only [dist_self,add_zero] at h
 exact (a.rep.bd.inf b.rep.bd).rep.of_le h (Eventually.of_forall fun _ => dist_inf_le ..)
instance:Lattice (UL l o):=
 .mk'
  (fun a b => (a.rep.sup₀ b.rep).eq_of_ae (b.rep.sup₀ a.rep)
   (Eventually.of_forall fun _ => sup_comm ..))
  (fun a b c => ((a.rep.sup₀ b.rep).sup₀ c.rep).eq_of_ae
   (a.rep.sup₀ (b.rep.sup₀ c.rep)) (Eventually.of_forall fun _ => sup_assoc ..))
  (fun a b => (a.rep.inf₀ b.rep).eq_of_ae (b.rep.inf₀ a.rep)
   (Eventually.of_forall fun _ => inf_comm ..))
  (fun a b c => ((a.rep.inf₀ b.rep).inf₀ c.rep).eq_of_ae
   (a.rep.inf₀ (b.rep.inf₀ c.rep)) (Eventually.of_forall fun _ => inf_assoc ..))
  (fun a b => (a.rep.sup₀ (a.rep.inf₀ b.rep)).eq_of_ae a.rep
   (Eventually.of_forall fun _ => by simp))
  (fun a b => (a.rep.inf₀ (a.rep.sup₀ b.rep)).eq_of_ae a.rep
   (Eventually.of_forall fun _ => by simp))
end Lattice
lemma Rep.sup (hx:a.Rep x) (hy:b.Rep y):
  (a⊔b).Rep (fun i => x i⊔y i):=hx.sup₀ hy
lemma Rep.inf (hx:a.Rep x) (hy:b.Rep y):
  (a⊓b).Rep (fun i => x i⊓y i):=hx.inf₀ hy
lemma Rep.le (hx:a.Rep x) (hy:b.Rep y)
  (h : ∀ᶠ i in (l:Filter ι),x i≤y i):a≤b:=
 inf_eq_left.mp ((hx.inf hy).eq_of_ae hx (h.mono fun _ => inf_eq_left.mpr))
lemma Rep.exists_ge (hx:a.Rep x) {b:UL l o} (h:a≤b):
  ∃ y,b.Rep y ∧ ∀ i,x i≤y i:=
 ⟨_,sup_eq_right.mpr h ▸ hx.sup b.rep,fun _ => le_sup_left⟩
variable [MassConv l X]
omit [∀ i,MetricSpace (X i)] [∀ i,Loose (X i)] in
lemma mass_lim₀:Tendsto (fun i => mass (X i)) (l:Filter ι)
  (𝓝 (limUnder l fun i => mass (X i))):=
 tendsto_nhds_limUnder MassConv.conv
lemma Bd.shift_lim (hx:Bd l o x) {r:ι → ℝ} {t:ℝ}
  (hr:Tendsto r (l:Filter ι) (𝓝 t)):
  Bd l o (fun i => shift (r i) (x i)):=
 hx.trans (bd_of_le (hr.abs.mul (mass_lim₀ (X:=X)).sqrt)
  (Eventually.of_forall fun _ => (dist_shift_self ..).le))
lemma Bd.shift (hx:Bd l o x) (t:ℝ):Bd l o (fun i => H2.Shifted.shift t (x i)):=
 hx.shift_lim tendsto_const_nhds
def shift₀ (t:ℝ) (a:UL l o):=mk l o (fun i => shift t (a.repr i))
lemma Rep.shift_lim₀ (hx:a.Rep x) {r:ι → ℝ} {t:ℝ}
  (hr:Tendsto r (l:Filter ι) (𝓝 t)):
  (shift₀ t a).Rep (fun i => shift (r i) (x i)):=by
 have h:=(hx.dist_lim a.rep).add ((hr.sub_const t).abs.mul (mass_lim₀ (X:=X)).sqrt)
 simp only [dist_self,sub_self,abs_zero,zero_mul,add_zero] at h
 exact (a.rep.bd.shift t).rep.of_le h (Eventually.of_forall fun _ => dist_shift_le ..)
lemma Rep.shift₀ (hx:a.Rep x) (t:ℝ):
  (UL.shift₀ t a).Rep (fun i => shift t (x i)):=
 hx.shift_lim₀ tendsto_const_nhds
def vol₀ (a:UL l o):=
 (dist (shift₀ 1 a) 0^2-dist a 0^2-(limUnder l fun i => mass (X i)))/2
lemma Rep.vol_lim₀ (hx:a.Rep x):
  Tendsto (fun i => vol (x i)-vol (o i)) (l:Filter ι) (𝓝 (vol₀ a)):=by
 refine Tendsto.congr' ?_ (((((hx.shift₀ 1).dist_lim rep_zero).pow 2).sub
  ((hx.dist_lim rep_zero).pow 2)).sub mass_lim₀ |>.div_const 2)
 filter_upwards with i
 rw [dist_sq_shift]
 ring
private lemma ulim_pos:0≤limUnder (l:Filter ι) (fun i => mass (X i)):=by
 apply ge_of_tendsto' (mass_lim₀ (X:=X) (l:=l))
 intro i
 exact H2.Shifted.mass_nonneg (X:=X i)
instance:Shifted (UL l o) where
 mass:=limUnder l fun i => mass (X i)
 vol:=vol₀
 shift:=shift₀
 mass_nonneg:=ulim_pos (l:=l) (X:=X)
 vol_mono a b h:=by
  obtain ⟨_,hy,hxy⟩:=a.rep.exists_ge h
  exact le_of_tendsto_of_tendsto' a.rep.vol_lim₀ hy.vol_lim₀
   fun i => sub_le_sub_right (vol_mono (hxy i)) _
 vol_modular a b:=by
  refine tendsto_nhds_unique_of_eventuallyEq
   ((a.rep.inf b.rep).vol_lim₀.add (a.rep.sup b.rep).vol_lim₀)
   (a.rep.vol_lim₀.add b.rep.vol_lim₀) ?_
  filter_upwards with i
  linarith only [vol_modular (a.repr i) (b.repr i)]
 shift_zero a:=(a.rep.shift₀ 0).eq_of_ae a.rep
  (Eventually.of_forall fun _ => shift_zero ..)
 shift_shift s t a:=((a.rep.shift₀ t).shift₀ s).eq_of_ae (a.rep.shift₀ _)
  (Eventually.of_forall fun _ => shift_shift ..)
 vol_shift t a:=by
  refine tendsto_nhds_unique_of_eventuallyEq
   (a.rep.shift₀ t).vol_lim₀ (a.rep.vol_lim₀.add (mass_lim₀.const_mul t)) ?_
  filter_upwards with i
  simp only [vol_shift]
  ring
 shift_mono {s t a b} h k:=by
  obtain ⟨_,hy,hxy⟩:=a.rep.exists_ge k
  exact (a.rep.shift₀ s).le (hy.shift₀ t)
   (Eventually.of_forall fun i => shift_mono h (hxy i))
lemma mass_lim (o : ∀ i,X i):
  Tendsto (fun i => mass (X i)) (l:Filter ι) (𝓝 (mass (UL l o))):=mass_lim₀
lemma Rep.vol_lim (hx:a.Rep x):
  Tendsto (fun i => vol (x i)-vol (o i)) (l:Filter ι) (𝓝 (vol a)):=hx.vol_lim₀
lemma Rep.vol_sub_lim (hx:a.Rep x) (hy:b.Rep y):
  Tendsto (fun i => vol (x i)-vol (y i)) (l:Filter ι) (𝓝 (vol a-vol b)):=by
 simpa using hx.vol_lim.sub hy.vol_lim
lemma Rep.gap_lim (hx:a.Rep x) (hy:b.Rep y):
  Tendsto (fun i => gap (x i) (y i)) (l:Filter ι) (𝓝 (gap a b)):=
 (hx.sup hy).vol_sub_lim hy
lemma Rep.shift (hx:a.Rep x) (t:ℝ):
  (shift t a).Rep (fun i => shift t (x i)):=hx.shift₀ t
instance:Based (UL l o) where
 vol_zero:=tendsto_nhds_unique_of_eventuallyEq rep_zero.vol_lim tendsto_const_nhds
  (Eventually.of_forall fun _ => sub_self _)
instance:Loose (UL l o) where
 dist_sq_sort a b c d:=le_of_tendsto_of_tendsto'
  ((((a.rep.inf b.rep).dist_lim (c.rep.inf d.rep)).pow 2).add
   (((a.rep.sup b.rep).dist_lim (c.rep.sup d.rep)).pow 2))
  (((a.rep.dist_lim c.rep).pow 2).add ((b.rep.dist_lim d.rep).pow 2))
  (fun _ => dist_sq_sort ..)
 dist_sq_shift t a b:=tendsto_nhds_unique_of_eventuallyEq
  (((a.rep.shift t).dist_lim b.rep).pow 2)
  ((((a.rep.dist_lim b.rep).pow 2).add ((a.rep.vol_sub_lim b.rep).const_mul _)).add
   ((mass_lim o).const_mul _))
  (Eventually.of_forall fun _ => dist_sq_shift ..)
variable [∀ i,Zero (X i)] [∀ i,Based (X i)]
lemma Rep.vol_lim_based {p:UL l (0 : ∀ i,X i)} (hx:p.Rep x):
  Tendsto (fun i => vol (x i)) (l:Filter ι) (𝓝 (vol p)):=by
 simpa using hx.vol_lim
end BSD.CAT.UL
end CurveBSD
end
end
namespace CurveBSD.BSD.Common.Regular.Impl
open IsLocalRing
section
variable (R:Type) [CommRing R] [IsRegularLocalRing R]
private lemma dim_zero (hd:ringKrullDim R=0):IsField R:=by
 rw [isField_iff_maximalIdeal_eq, ← Submodule.spanFinrank_eq_zero_iff_eq_bot
  (IsNoetherian.noetherian _)]
 rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
 exact_mod_cast hd
private lemma avoid (hd:ringKrullDim R≠0) (I:Ideal R) (hI : ¬ maximalIdeal R≤I):
  ∃ t∈maximalIdeal R,t∉I ∧ ∀ p∈minimalPrimes R,t∉p:=by
 have : ¬ (maximalIdeal R:Set R) ⊆ ⋃ p∈insert I (minimalPrimes R),(p:Set R):=by
  rw [Ideal.subset_union_prime_finite ((minimalPrimes.finite_of_isNoetherianRing (R:=R)).insert I)
   (f:=fun p => p) I I (fun p hp hp' _ => (Or.resolve_left hp hp').1.1)]
  rintro ⟨p,rfl | hp,h⟩
  · exact hI h
  · obtain rfl:=h.antisymm' (le_maximalIdeal hp.1.1.ne_top)
    apply hd
    rw [← maximalIdeal_height_eq_ringKrullDim,Ideal.height_eq_zero_iff.mpr hp]
    rfl
 simpa [Set.not_subset] using this
private lemma parameter_aux (d:ℕ) (hd:ringKrullDim R = ↑(d+1)):
  ∃ t∈maximalIdeal R,t≠(0:R)∧(∀ p∈minimalPrimes R,t∉p) ∧
  ∃ I:Ideal R,I.spanFinrank≤d∧Ideal.span {t}⊔I=maximalIdeal R:=by
 classical
 have hc:(maximalIdeal R).spanFinrank=d+1:=by
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
  exact_mod_cast hd
 obtain ⟨s,c,hs⟩:=(IsNoetherian.noetherian
  (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
 obtain ⟨x,s,-,rfl,cs⟩:=Finset.card_eq_succ.mp (c.trans hc)
 let I:Ideal R:=Ideal.span s
 have cI:I.spanFinrank≤d:=by
  simpa [cs] using Submodule.spanFinrank_span_le_ncard_of_finite (R:=R) s.finite_toSet
 rw [Finset.coe_insert, ← Ideal.span,Ideal.span_insert] at hs
 have hI : I ≤ maximalIdeal R := le_sup_right.trans hs.le
 have hx:x∈maximalIdeal R:=
  (Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hs.le)
 have : ¬ maximalIdeal R≤I⊔maximalIdeal R*maximalIdeal R:=by
  intro h
  rw [hI.antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot
   (IsNoetherian.noetherian _) (jacobson_eq_maximalIdeal _ bot_ne_top).ge h),hc] at cI
  omega
 obtain ⟨t,ht,ht',ha⟩:=avoid R (by rw [hd]; exact_mod_cast Nat.succ_ne_zero d) _ this
 refine ⟨t,ht,by rintro rfl; exact ht' (zero_mem _),ha,I,cI, ?_⟩
 refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ht) hI)
  (hs.ge.trans <| sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right)
 obtain ⟨y,hy,z,hz,hyz⟩:=Submodule.mem_sup.mp (hs.ge ht)
 obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hy
 have hua:IsUnit a:=by
  by_contra hn
  apply ht'
  rw [← hyz]
  exact add_mem (Submodule.mem_sup_right (Ideal.mul_mem_mul hx hn))
   (Submodule.mem_sup_left hz)
 rw [← Ideal.unit_mul_mem_iff_mem _ hua,mul_comm,eq_sub_of_add_eq hyz]
 exact sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  (Submodule.mem_sup_right hz)
private lemma parameter (d:ℕ) (hd:ringKrullDim R = ↑(d+1)):
  ∃ t∈maximalIdeal R,t≠(0:R)∧(∀ p∈minimalPrimes R,t∉p) ∧
   IsRegularLocalRing (R ⧸ Ideal.span {t})∧ringKrullDim (R ⧸ Ideal.span {t})=d:=by
 obtain ⟨t,ht,ht0,ha,I,cI,e⟩:=parameter_aux R d hd
 have:Nontrivial (R ⧸ Ideal.span {t}):=Ideal.Quotient.nontrivial_iff.mpr
  (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (le_sup_left.trans e.le))
 have:IsLocalRing (R ⧸ Ideal.span {t}) := .of_surjective' _ Ideal.Quotient.mk_surjective
 haveI:IsNoetherianRing (R ⧸ Ideal.span {t}):=
  isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
 have hc:((maximalIdeal (R ⧸ Ideal.span {t})).spanFinrank:WithBot ℕ∞)≤d:=by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _)
   Ideal.Quotient.mk_surjective, ← e,Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq]
  exact_mod_cast (Ideal.spanFinrank_map_le_of_fg
   (Ideal.Quotient.mk (Ideal.span {t})) (IsNoetherian.noetherian I)).trans cI
 have hl:(d:WithBot ℕ∞)≤ringKrullDim (R ⧸ Ideal.span {t}):=by
  have h:=Ideal.height_le_ringKrullDim_quotient_add_one ht
  rw [maximalIdeal_height_eq_ringKrullDim,hd,Nat.cast_succ] at h
  exact ENat.WithBot.add_le_add_one_right_iff.mp h
 exact ⟨t,ht,ht0,ha, .of_spanFinrank_maximalIdeal_le _ (hc.trans hl),
  ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans hc).antisymm hl⟩
lemma domain:IsDomain R:=by
 obtain ⟨d,hd⟩ : ∃ d:ℕ,ringKrullDim R=d:=
  ⟨_,(IsRegularLocalRing.spanFinrank_maximalIdeal (R:=R)).symm⟩
 induction d generalizing R with
 | zero => exact (dim_zero R (by simpa using hd)).isDomain
 | succ d ih =>
   obtain ⟨t,ht,-,ha,hreg,eqn⟩:=parameter R d hd
   have:(Ideal.span {t}).IsPrime:=(Ideal.Quotient.isDomain_iff_prime _).mp (ih _ eqn)
   obtain ⟨p,hp,le⟩:=Ideal.exists_minimalPrimes_le
    (bot_le:(⊥:Ideal R)≤Ideal.span {t})
   have e:p=⊥:=by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _
     (IsNoetherian.noetherian _) ?_ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    intro y hy
    obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp (le hy)
    exact Ideal.mul_mem_mul ht ((hp.1.1.2 hy).resolve_left (ha p hp))
   exact @IsDomain.of_bot_isPrime _ _ (e ▸ hp.1.1)
private inductive Syzygy (A:Type) [CommRing A]:
  ℕ → (M:Type) → [AddCommGroup M] → [Module A M] → Prop
 | zero (M:Type) [AddCommGroup M] [Module A M]:Syzygy A 0 M
 | succ {n:ℕ} {M F N:Type}
   [AddCommGroup M] [AddCommGroup F] [AddCommGroup N]
   [Module A M] [Module A F] [Module A N] [Module.Free A F]
   (i:M →ₗ[A] F) (p:F →ₗ[A] N)
   (hi:Function.Injective i) (he:Function.Exact i p) (hp:Function.Surjective p)
   (hN:Syzygy A n N):Syzygy A (n+1) M
variable {R} {n:ℕ} {M:Type} [AddCommGroup M] [Module R M] {t:R}
private lemma Syzygy.regular (h:Syzygy R (n+1) M) (ht:t≠0):IsSMulRegular M t:=by
 have:=domain R
 cases h with
 | succ i _ hi =>
   intro x y hxy
   apply hi
   exact smul_right_injective _ ht (by simpa using congrArg i hxy)
private lemma Syzygy.reduce (h:Syzygy R (n+1) M) (ht:t≠0):
  Syzygy (R ⧸ Ideal.span {t}) n (QuotSMulTop t M):=by
 induction n generalizing M with
 | zero => exact .zero _
 | succ n ih =>
   cases h with
   | succ i p hi he hp hN =>
     have surj:Function.Surjective (algebraMap R (R ⧸ Ideal.span {t})):=
      Ideal.Quotient.mk_surjective
     have h0:Function.Exact (0:M →ₗ[R] M) i:=fun x => by
      simpa [map_eq_zero_iff i hi] using (eq_comm:x=0 ↔ 0=x)
     have h0':=QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
      h0 he (hN.regular ht)
     rw [map_zero] at h0'
     have hi':Function.Injective (QuotSMulTop.map t i):=
      (injective_iff_map_eq_zero _).mpr (fun x hx => by
       obtain ⟨_,rfl⟩:=(h0' x).mp hx
       rfl)
     exact .succ ((QuotSMulTop.map t i).extendScalarsOfSurjective surj)
      ((QuotSMulTop.map t p).extendScalarsOfSurjective surj)
      hi' (QuotSMulTop.map_exact t he hp) (QuotSMulTop.map_surjective t hp) (ih hN)
private lemma Syzygy.free (h:Syzygy R n M) [Module.Finite R M]
  (hd:ringKrullDim R=n):Module.Free R M:=by
 induction n generalizing R M with
 | zero =>
   let:=(dim_zero R (by simpa using hd)).toField
   infer_instance
 | succ n ih =>
   obtain ⟨t,ht,ht0,-,hreg,eqn⟩:=parameter R n hd
   have:=Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {t}) (QuotSMulTop t M)
   have:Module.FinitePresentation R M:=Module.finitePresentation_of_finite _ _
   exact (Module.free_quotSMulTop_iff_free R M
    (x:=t) (by rw [← Ideal.jacobson_bot,jacobson_eq_maximalIdeal _ bot_ne_top]; exact ht)
    (h.regular ht0)).mp
     (ih (h.reduce ht0) eqn)
variable (S:Type) [CommRing S] [Algebra R S] [Module.Flat R S]
open scoped TensorProduct
omit [Algebra R S] [Module.Flat R S] in
private lemma stable_step {A B F:Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup F]
  [Module S A] [Module S B] [Module S F]
  [Module.Free S F] [Module.Projective S B] [Module.Finite S A]
  (i:A →ₗ[S] F) (p:F →ₗ[S] B) (hi:Function.Injective i)
  (he:Function.Exact i p) (hp:Function.Surjective p)
  (h:Module.Projective S A → Module.IsStablyFree S A):
  Module.IsStablyFree S B:=by
 obtain ⟨s,hs⟩:=Module.projective_lifting_property p LinearMap.id hp
 obtain ⟨e,-⟩:=he.splitSurjectiveEquiv hi ⟨s,hs⟩
 have:=Module.Free.of_equiv (e.trans (LinearEquiv.prodComm ..))
 have:=h (Module.Projective.of_split (LinearMap.inr S B A) (LinearMap.snd ..) rfl)
 obtain ⟨N,a,b,c,d,e'⟩:=Module.IsStablyFree.exist_free_prod S A
 have:=Module.Free.of_equiv (LinearEquiv.prodAssoc S B A N)
 exact .of_free_prod S B (A×N)
private lemma stable_aux (m:ℕ) (h:Syzygy R n M) (hd:ringKrullDim R = ↑(n+m))
  [Module.Finite R M] [Module.Projective S (S ⊗[R] M)]:
  Module.IsStablyFree S (S ⊗[R] M):=by
 induction m generalizing n M with
 | zero =>
   have:=h.free hd
   infer_instance
 | succ m ih =>
   obtain ⟨_,p,hp⟩:=Module.Finite.exists_fin' R M
   let i:=(LinearMap.ker p).subtype
   have hi:Function.Injective i:=Subtype.val_injective
   have he:Function.Exact i p:=fun x => Subtype.range_coe ▸ Iff.rfl
   exact stable_step S (i.baseChange S) (p.baseChange S)
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=S) i hi)
    (Module.Flat.lTensor_exact S he) (LinearMap.lTensor_surjective S hp)
    (fun _ => ih (.succ i p hi he hp h) (by rwa [Nat.succ_add]))
private lemma stable (R M:Type) [CommRing R] [IsRegularLocalRing R] [AddCommGroup M]
  [Module R M] [Module.Finite R M] [Algebra R S] [Module.Flat R S]
  [Module.Projective S (S ⊗[R] M)]:Module.IsStablyFree S (S ⊗[R] M):=
 stable_aux S (maximalIdeal R).spanFinrank (.zero _) (by
  rw [zero_add,IsRegularLocalRing.spanFinrank_maximalIdeal])
end
open scoped TensorProduct
variable (R S:Type) [CommRing R] [CommRing S]
private lemma map_equiv [Algebra R S] (M:Submonoid R) [IsLocalization M S] (I:Ideal R):
  Nonempty (S ⊗[R] I ≃ₗ[S] (I.map (algebraMap R S))):=
 ⟨((isLocalizedModule_iff_isBaseChange M S (Algebra.idealMap S I)).mp inferInstance).equiv⟩
private lemma invertible_height [IsDomain S] [IsNoetherianRing S]
  (loc : ∀ (p:Ideal S) [p.IsMaximal],
   UniqueFactorizationMonoid (Localization.AtPrime p))
  (I:Ideal S) [I.IsPrime] (hI:I.height=1):Module.Invertible S I:=by
 have:Module.FinitePresentation S I:=Module.finitePresentation_of_finite ..
 apply invertible_of_maximal
 intro p hp
 let T:=Localization.AtPrime p
 obtain ⟨e⟩:=map_equiv S T p.primeCompl I
 suffices Module.Invertible T (I.map (algebraMap S T)) from .congr e.symm
 by_cases h:I≤p
 · have hd:Disjoint (p.primeCompl:Set S) I:=
    Set.disjoint_left.mpr fun _ hx hx' => hx (h hx')
   have:=IsLocalization.isPrime_of_isPrime_disjoint _ T I inferInstance hd
   have ht:=(IsLocalization.height_map_of_disjoint (S:=T) _ I hd).trans hI
   have:UniqueFactorizationMonoid T:=loc p
   obtain ⟨⟨x,hx⟩⟩:=UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ht
   rw [hx] at ht ⊢
   exact .congr (.toSpanNonzeroSingleton T T x (by rintro rfl; simp at ht))
 · rw [IsLocalization.AtPrime.map_eq_top_of_not_le _ h]
   exact .congr (Submodule.topEquiv.symm)
private lemma ufd_localization [Algebra R S] [IsDomain S] [IsNoetherianRing S] [Module.Flat R S]
  [IsRegularLocalRing R] (M:Submonoid R) [IsLocalization M S]
  (loc : ∀ (p:Ideal S) [p.IsMaximal],
   UniqueFactorizationMonoid (Localization.AtPrime p)):
  UniqueFactorizationMonoid S:=by
 apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
 intro I _ hI
 have:=invertible_height S loc I hI
 have e:=map_equiv R S M (I.under R)
 rw [IsLocalization.map_under M] at e
 obtain ⟨e⟩:=e
 have:=Module.Invertible.congr e.symm
 have:=stable S R (I.under R)
 have:=Module.IsStablyFree.equiv e
 have:=Module.free_of_isStablyFree_of_invertible S I
 exact (Submodule.rank_le_one_iff_isPrincipal _).mp (Module.Invertible.rank_eq_one S I).le
lemma of_localization [IsRegularRing R] [Algebra R S] (M:Submonoid R)
  [IsLocalization M S]:IsRegularRing S:=by
 have:IsRegularRing (Localization M):=(isRegularRing_iff).mpr (fun p _ =>
  IsRegularLocalRing.of_ringEquiv
   (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M p).toRingEquiv)
 exact IsRegularRing.of_ringEquiv (IsLocalization.algEquiv M (Localization M) S).toRingEquiv
variable [IsRegularRing R] [IsLocalRing R]
private lemma factor (n:ℕ) (hn:ringKrullDim R≤n):UniqueFactorizationMonoid R:=by
 induction n using Nat.strong_induction_on generalizing R with
 | ind n ih =>
   have:=IsRegularLocalRing.of_isRegularRing_of_isLocalRing (R:=R)
   obtain ⟨d,hd⟩ : ∃ d:ℕ,ringKrullDim R=d:=
    ⟨_,IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
   cases d with
   | zero =>
     let:=(dim_zero R (by simpa using hd)).toField
     infer_instance
   | succ d =>
     have:=domain R
     obtain ⟨t,ht,ht0, -, hreg, -⟩:=parameter R d hd
     have ht':Prime t:=(Ideal.span_singleton_prime ht0).mp
      ((Ideal.Quotient.isDomain_iff_prime _).mp (domain _))
     let M:=Submonoid.powers t
     have:IsDomain (Localization M):=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ (M:=M)
       (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht0))
     have:=of_localization R (Localization M) M
     refine (UniqueFactorizationMonoid.iff_localizationAway_of_prime ht').mpr
      (ufd_localization R (Localization M) M ?_)
     intro p hp
     have:=of_localization (Localization M) (Localization.AtPrime p) p.primeCompl
     have lt:d<n:=by rw [hd] at hn; exact_mod_cast hn
     apply ih d lt
     rw [IsLocalization.AtPrime.ringKrullDim_eq_height (p.comap (algebraMap R _)),
      ← ENat.WithBot.lt_add_one_iff, ← Nat.cast_succ, ← hd]
     refine lt_of_le_of_ne Ideal.height_le_ringKrullDim_of_isPrime (fun e => ?_)
     have hm:=Ideal.height_eq_ringKrullDim_iff.mp e
     exact hp.ne_top (p.eq_top_of_isUnit_mem (hm.ge ht)
      (IsLocalization.map_units (Localization M) (⟨t,Submonoid.mem_powers _⟩:M)))
lemma factorial:UniqueFactorizationMonoid R:=
 factor R _ (ringKrullDim_le_spanFinrank_maximalIdeal _)
end CurveBSD.BSD.Common.Regular.Impl
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Regular.Impl
open Algebra IsLocalRing
variable (R S:Type) [CommRing R] [CommRing S] [Algebra R S]
variable [IsRegularRing R]
open Localization
private lemma of_etale [Etale R S]:IsRegularRing S:=by
 have:=EssFiniteType.isNoetherianRing R S
 rw [isRegularRing_iff]
 intro q hq
 let p:=q.under R
 let:=AtPrime.algebraOfLiesOver p q
 have hm:Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) (maximalIdeal (Localization.AtPrime p))
   = maximalIdeal (Localization.AtPrime q):=by
  rw [← AtPrime.map_eq_maximalIdeal,Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact ((isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
 have le:ringKrullDim (Localization.AtPrime p)≤ringKrullDim (Localization.AtPrime q):=by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
   IsLocalization.AtPrime.ringKrullDim_eq_height q,WithBot.coe_le_coe,
   Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
  exact le_self_add
 rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at le
 apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
 rw [← hm]
 refine le_trans ?_ le
 rw [Nat.cast_le]
 exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
private lemma of_std [IsStandardSmooth R S]:IsRegularRing S:=by
 have h:(algebraMap R S).IsStandardSmooth:=by
  rw [RingHom.isStandardSmooth_algebraMap]; infer_instance
 obtain ⟨n,g,-,hg⟩:=h.exists_etale_mvPolynomial
 let:=g.toAlgebra
 have:Etale _ S:=hg
 exact of_etale (MvPolynomial (Fin n) R) S
private lemma of_local [EssFiniteType R S] [FormallySmooth R S] [IsLocalRing S]:
  IsRegularRing S:=by
 obtain ⟨A,M,_,_⟩:=(essFiniteType_iff_exists_subalgebra R S).mp inferInstance
 let p:=(maximalIdeal S).under A
 have:IsLocalization p.primeCompl S:=
  IsLocalization.of_le M _ (fun a ha h => h (IsLocalization.map_units S (⟨a,ha⟩:M)))
   (fun _ hx => of_not_not hx)
 have:IsSmoothAt R p:=FormallySmooth.of_equiv
  ((IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).restrictScalars R)
 have:FinitePresentation R A:=FinitePresentation.of_finiteType.mp inferInstance
 obtain ⟨f,hf,_⟩:=IsSmoothAt.exists_notMem_isStandardSmooth R p
 have:=of_std R (Away f)
 have le:Submonoid.powers f≤p.primeCompl:=Submonoid.powers_le.mpr hf
 let:=IsLocalization.localizationAlgebraOfSubmonoidLe (Away f) S _ _ le
 have:=IsLocalization.localization_isScalarTower_of_submonoid_le (Away f) S _ _ le
 have:=IsLocalization.isLocalization_of_submonoid_le (Away f) S _ _ le
 exact of_localization (Away f) S (p.primeCompl.map (algebraMap A _))
lemma of_essSmooth [EssFiniteType R S] [FormallySmooth R S]:
  IsRegularRing S:=by
 have:=EssFiniteType.isNoetherianRing R S
 rw [isRegularRing_iff]
 intro p hp
 have:FormallySmooth S (Localization.AtPrime p) := .of_isLocalization p.primeCompl
 have:=FormallySmooth.comp R S (Localization.AtPrime p)
 have:=EssFiniteType.comp R S (Localization.AtPrime p)
 have:=of_local R (Localization.AtPrime p)
 exact .of_isRegularRing_of_isLocalRing _
open CategoryTheory AlgebraicGeometry
lemma stalk {X:Scheme} (f:X ⟶ Spec (.of R)) [AlgebraicGeometry.Smooth f] (x:X):
  IsRegularRing (X.presheaf.stalk x):=by
 let A:=Γ(Spec (.of R),⊤)
 have:IsRegularRing A:=IsRegularRing.of_ringEquiv
  (show R ≃+* A from (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv)
 obtain ⟨U,hU,hx,-⟩:=exists_isAffineOpen_mem_and_subset
  (show x∈(⊤:X.Opens) from trivial)
 let:=(f.appLE ⊤ U le_top).hom.toAlgebra
 have:Algebra.Smooth A Γ(X,U):=
  Smooth.smooth_appLE f (isAffineOpen_top _) hU le_top
 have:=of_essSmooth A Γ(X,U)
 have:=hU.isLocalization_stalk ⟨x,hx⟩
 let:=(X.presheaf.germ U x hx).hom.toAlgebra
 exact of_localization Γ(X,U) _ (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
end CurveBSD.BSD.Common.Regular.Impl
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Regular
variable (R S:Type) [CommRing R] [CommRing S]
lemma factorial [IsRegularRing R] [IsLocalRing R]:UniqueFactorizationMonoid R:=by
 exact Impl.factorial R
variable [IsRegularRing R]
open CategoryTheory AlgebraicGeometry
lemma stalk {X:Scheme} (f:X ⟶ Spec (.of R)) [Smooth f] (x:X):
  IsRegularRing (X.presheaf.stalk x):=by
 exact Impl.stalk R f x
end CurveBSD.BSD.Common.Regular
end
