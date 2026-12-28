import Conjectures.Goldbach.Bsd386Dispersion.Volume020
import Conjectures.Goldbach.Bsd386Dispersion.Volume032
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Logic.Function.DependsOn
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
lemma Test.exists_to {R:Type} [CommRing R] {S:Test R}
  {P : ∀ {T:Test R},(S ⟶ T) → Prop}
  (h : ∃ (T:Test R) (i:S ⟶ T),P i) : ∃ A,P (S.underHom A):=by
 obtain ⟨T,i,hi⟩:=h
 induction i using Test.under_induction
 exact ⟨_,hi⟩
namespace Sch.RelFun
variable {R:Type} [CommRing R] {S T U:Test R} {X:Sch R} (F:X.RelFun)
abbrev mapT (i:S ⟶ T):F.pt S.ι → F.pt T.ι:=F.map i.φ i.w
lemma proj_mapT (i:S ⟶ T) (x:F.pt S.ι):F.proj (F.mapT i x)=X.mapT i (F.proj x):=
 F.naturality i.φ i.w x
namespace Representable
variable {F} (h:F.Representable)
abbrev testFun:TestFun R where
 pt S:=F.pt S.ι
 map:=F.mapT
 map_id:=h.map_id
 map_map i j:=h.map_map i.φ i.w j.φ j.w
lemma sep {y z:F.pt S.ι}
  (H : ∀ p:S.sp, ∃ (T:Test R) (i:S ⟶ T),i.Around p∧F.mapT i y=F.mapT i z)
  (h:F.Representable):y=z:=by
 have e:F.proj z=F.proj y:=X.testFun_isSheaf.sep (fun p => by
  obtain ⟨_,i,hi,s⟩:=H p
  refine ⟨_,i,hi,?_⟩
  exact (F.proj_mapT i z).symm.trans ((congrArg F.proj s.symm).trans (F.proj_mapT i y)))
 let z':F.fiberPt (F.proj y) (.id _):=⟨z,e.trans (X.map_id _).symm⟩
 suffices F.overSelf y=z' by exact congrArg Subtype.val this
 refine (h.fiber (F.proj y)).testFun_isSheaf.sep (S:=Test.self S) fun p => ?_
 obtain ⟨A,ha,s⟩:=Test.exists_to (H p)
 exact ⟨_,A.fromBase,ha,Subtype.ext s⟩
variable {h} (d:h.testFun.Family S)
def push:X.testFun.Family S where
 rel i x := ∃ y,d.rel i y∧F.proj y=x
 unique:=by
  rintro _ _ _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
  exact congrArg F.proj (d.unique hx hy)
 map:=by
  rintro _ _ _ _ ⟨y,hy,rfl⟩ j
  exact ⟨_,d.map hy j,F.proj_mapT _ _⟩
 cover p:=by
  obtain ⟨_,i,hi,y,r⟩:=d.cover p
  exact ⟨_,i,hi,_,y,r,rfl⟩
def restrict {x:X.pt S.ι} (hx:(push d).Glues x):
  (h.fiber x).testFun.Family (Test.self S) where
 rel {A} _ z:=d.rel (S.underHom A) z.val
 unique r s:=Subtype.ext (d.unique r s)
 map r j:=by
  have a:=d.map r (S.underMap j)
  rw [Test.to_underMap] at a
  exact a
 cover p:=by
  obtain ⟨A,ha,y,r⟩:=Test.exists_to (d.cover p)
  exact ⟨_,A.fromBase,ha,⟨y,(hx ⟨y,r,rfl⟩).symm⟩,r⟩
lemma glue : ∃ y,d.Glues y:=by
 obtain ⟨x,hx⟩:=X.testFun_isSheaf.glue (push d)
 obtain ⟨y,hy⟩:=(h.fiber x).testFun_isSheaf.glue (restrict d hx)
 refine ⟨y.val, ?_⟩
 intro T i
 induction i using Test.under_induction
 rename_i A
 intro z r
 exact congrArg Subtype.val (hy (i:=A.fromBase) (y:=⟨z,(hx ⟨z,r,rfl⟩).symm⟩) r)
lemma isSheaf (h:F.Representable):h.testFun.IsSheaf where
 sep H:=sep H h
 glue:=glue
end Representable
section Lift
variable {A B C:Type} [CommRing A] [CommRing B] [CommRing C]
 {f:R →+* A} {g:R →+* B} {k:R →+* C} (x:X.pt f)
def liftAlong (i:A →+* B) (w:i.comp f=g) (y:F.pt g)
  (e:X.map i w x=F.proj y):F.fiberPt x i:=by
 subst g; exact ⟨y,e.symm⟩
lemma liftAlong_inj {i:A →+* B} {w:i.comp f=g} {y z:F.pt g} {e e'}:
  F.liftAlong x i w y e=F.liftAlong x i w z e' → y=z:=by
 subst g; exact fun h => congrArg Subtype.val h
lemma liftAlong_map (i:A →+* B) (w:i.comp f=g) (y:F.pt g)
  (e:X.map i w x=F.proj y) (j:B →+* C) (h:j.comp g=k) (e'):
  F.liftAlong x (j.comp i) (ringHom_triangle w h) (F.map j h y) e' =
   F.fiberMap x j rfl (F.liftAlong x i w y e):=by
 subst g k; rfl
end Lift
variable (c:X.AffChart)
variable {A B:Type} [CommRing A] [CommRing B] {f:R →+* A} {g:R →+* B}
abbrev partPt (f:R →+* A):={y:F.pt f // c.contains (F.proj y)}
def partMap (i:A →+* B) (w:i.comp f=g) (y:F.partPt c f):F.partPt c g:=
 ⟨F.map i w y.1,by rw [F.naturality]; exact c.contains_map y.2 _ _⟩
namespace Representable
variable {F c} (h:F.Representable)
def toProbe (y:F.partPt c f):Spec (.of A) ⟶ (h.fiber c.pt).scheme.left:=
 (h.fiber c.pt).probe (F.liftAlong c.pt _ (c.lift_a y.2) y.1 (c.map_lift y.2))
lemma toProbe_over (y:F.partPt c f):
  h.toProbe y ≫ (h.fiber c.pt).scheme.hom=spMap (c.lift y.2):=
 probe_over _
lemma toProbe_eq (y:F.partPt c f) (i:c.S →+* A) (w:i.comp c.a=f)
  (e:X.map i w c.pt=F.proj y.1):
  h.toProbe y=(h.fiber c.pt).probe (F.liftAlong c.pt i w y.1 e):=by
 have eq:=c.map_inj ((c.map_lift y.2).trans e.symm)
 subst i; rfl
lemma toProbe_map (j:A →+* B) (w:j.comp f=g) (y:F.partPt c f):
  h.toProbe (F.partMap c j w y)=spMap j ≫ h.toProbe y:=by
 have e:X.map _ (ringHom_triangle (c.lift_a y.2) w) c.pt=F.proj (F.map j w y.1):=by
  rw [F.naturality, ← X.map_map _ (c.lift_a y.2),c.map_lift]
 refine (h.toProbe_eq _ _ _ e).trans ?_
 dsimp only [partMap]
 rw [F.liftAlong_map _ _ _ _ (c.map_lift y.2)]
 exact (h.fiber c.pt).probe_map j rfl _
lemma toProbe_inj {y z:F.partPt c f} (e:h.toProbe y=h.toProbe z):y=z:=by
 have hi:c.lift y.2=c.lift z.2:=
  spMap_injective (by rw [← h.toProbe_over, ← h.toProbe_over,e])
 have s:X.map _ (c.lift_a y.2) c.pt=F.proj z.1:=by
  rw [← c.map_lift z.2]
  exact X.map_congr hi _
 have s':=e.trans (h.toProbe_eq z _ _ s)
 exact Subtype.ext (F.liftAlong_inj _ ((h.fiber c.pt).probe_injective s'))
lemma toProbe_surj (u:Spec (.of A) ⟶ (h.fiber c.pt).scheme.left)
  (e:u ≫ (h.fiber c.pt).scheme.hom ≫ spMap c.a=spMap f):
  ∃ y:F.partPt c f,h.toProbe y=u:=by
 obtain ⟨i,z,rfl⟩:=(h.fiber c.pt).exists_probe u
 rw [← Category.assoc,probe_over,← spMap_comp] at e
 have:=spMap_injective e
 subst f
 have hz:c.contains (F.proj z.val):=z.property.symm ▸ c.contains_map_pt i rfl
 exact ⟨⟨z.val,hz⟩,h.toProbe_eq _ i rfl z.property.symm⟩
abbrev part (c:X.AffChart):Sch R where
 pt:=F.partPt c
 map:=F.partMap c
 representable:=by
  refine SchemeModel.of_bijective (Sch.ofOver
   (Over.mk ((h.fiber c.pt).scheme.hom ≫ spMap c.a)))
   (fun f y => Over.homMk (h.toProbe y) ?_) ?_ ?_
  · change h.toProbe y ≫ (h.fiber c.pt).scheme.hom ≫ spMap c.a=spMap f
    rw [← Category.assoc,toProbe_over, ← spMap_comp,c.lift_a]
  · intros
    exact Over.OverMorphism.ext (h.toProbe_map _ _ _)
  · intro A _ f
    constructor
    · intro y z e; exact h.toProbe_inj (congrArg (fun u => u.left) e)
    · intro u
      obtain ⟨y,e⟩:=h.toProbe_surj (f:=f) u.left (Over.w u)
      exact ⟨y,Over.OverMorphism.ext e⟩
def partProj (c:X.AffChart):h.part c ⟶ X where
 app _ y:=F.proj y.val
 naturality _ _ _:=F.naturality _ _ _
end Representable
section Atlas
variable {I:Type}
def Representable.atlas {F:X.RelFun} (h:F.Representable) (c:I → X.AffChart):
  AtlasRel (fun i => h.part (c i)) where
 rel x y:=x.val=y.val
 same:=Subtype.val_injective.eq_iff
 symm:=Eq.symm
 trans:=Eq.trans
 map e i w:=congrArg (F.map i w) e
 domain i j:=by
  refine ⟨(h.partProj (c i)).scheme.left ⁻¹ᵁ (c j).opens, ?_⟩
  intro S _ a x
  trans (c j).contains ((h.partProj (c i)).app a x)
  · change _ ↔ (c j).contains (F.proj x.val)
    constructor
    · rintro ⟨y,e⟩
      rw [e]
      exact y.property
    · intro h
      exact ⟨⟨x.val,h⟩,rfl⟩
  rw [AffChart.contains,probe_app]
  constructor <;> rintro h _ ⟨p,rfl⟩ <;> exact h ⟨p,rfl⟩
lemma exists_localEquiv (h:F.Representable):
  ∃ Z:Sch R,Nonempty (h.testFun.LocalEquiv Z.testFun):=by
 obtain ⟨I,c,hc⟩:=X.exists_atlas
 obtain ⟨Z,u,hu,he⟩:=(h.atlas c).exists_glue
 refine ⟨Z,⟨{
  rel:=fun y z => ∃ i x,x.val=y∧(u i).app _ x=z
  map := ?_
  unique := ?_
  unique' := ?_
  cover := ?_
  cover' := ?_ }⟩⟩
 · rintro S T _ _ ⟨i,x,rfl,rfl⟩ j
   exact ⟨i,(h.part _).mapT j x,rfl,(u i).naturalityT j x⟩
 · rintro _ _ _ _ ⟨i,x,rfl,rfl⟩ ⟨j,y,e,rfl⟩
   exact he.mp e.symm
 · rintro _ _ _ _ ⟨i,x,rfl,rfl⟩ ⟨j,y,rfl,e⟩
   exact he.mpr e.symm
 · intro S y p
   obtain ⟨i,hi⟩:=hc (X.probe (F.proj y) p)
   obtain ⟨_,j,hj,a⟩:=probe_around hi
   have:(c i).contains (F.proj (F.mapT j y)):=by rwa [proj_mapT]
   exact ⟨_,j,hj,_,i,⟨F.mapT j y,this⟩,rfl,rfl⟩
 · intro S y p
   obtain ⟨i,hi⟩:=hu.covers (Z.probe y p)
   have:=hu.openImmersion i
   obtain ⟨_,j,hj,a⟩:=probe_around (x:=y) (p:=p) (V:=(u i).scheme.left.opensRange) hi
   obtain ⟨x,e⟩:=((u i).range_app_of_open _).mpr a
   exact ⟨_,j,hj,x.val,i,x,rfl,e⟩
end Atlas
lemma representable_impl (h:F.Representable):
  Nonempty (SchemeModel (@F.pt) (@F.map)):=by
 obtain ⟨Z,⟨e⟩⟩:=F.exists_localEquiv h
 refine SchemeModel.of_equiv Z (fun a => e.equiv Z.testFun_isSheaf h.isSheaf (Test.of a)) ?_
 intro S T _ _ f g i w x
 exact e.naturality Z.testFun_isSheaf x (⟨i,w⟩:Test.of f ⟶ Test.of g)
end Sch.RelFun
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
namespace Sch.RelFun
variable {R:Type} [CommRing R] {X:Sch R} (F:X.RelFun)
lemma representable (h:F.Representable):
  Nonempty (SchemeModel (@F.pt) (@F.map)):=by
 exact F.representable_impl h
abbrev total (h:F.Representable):Sch R where
 pt:=F.pt
 map:=F.map
 representable:=F.representable h
def morphism (h:F.Representable):F.total h ⟶ X where
 app _:=F.proj
 naturality:=F.naturality
end Sch.RelFun
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace LocalLift
variable {X Y:Scheme.{0}}
lemma finite_cover (v:X ⟶ Y) [Surjective v] [CompactSpace Y]
  (hv:QuasiCompact v∨IsOpenMap v) (C:Scheme.OpenCover.{0} X):
  ∃ t:Finset C.I₀, ∀ y:Y, ∃ i:t,y∈Set.range (C.f i ≫ v):=by
 rcases hv with hv | hv
 · have:=QuasiCompact.compactSpace_of_compactSpace v
   obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover
    (fun i => Set.range (C.f i)) (fun i => (C.f i).isOpenEmbedding.isOpen_range)
    (le_of_eq C.iUnion_range.symm)
   refine ⟨t,fun y => ?_⟩
   obtain ⟨x,rfl⟩:=v.surjective y
   obtain ⟨i,hi,z,rfl⟩ : ∃ i∈t,x∈Set.range (C.f i):=by
    simpa using ht (Set.mem_univ x)
   exact ⟨⟨i,hi⟩,z,rfl⟩
 · have hopen (i:C.I₀):IsOpen (Set.range (C.f i ≫ v)):=
    (hv.comp (C.f i).isOpenEmbedding.isOpenMap).isOpen_range
   obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover _ hopen (by
    intro y _
    obtain ⟨x,rfl⟩:=v.surjective y
    obtain ⟨z,e⟩:=C.covers x
    exact Set.mem_iUnion.mpr ⟨_,z,congrArg v e⟩)
   refine ⟨t,fun y => ?_⟩
   obtain ⟨i,hi,h⟩ : ∃ i∈t,y∈Set.range (C.f i ≫ v):=by
    simpa using ht (Set.mem_univ y)
   exact ⟨⟨i,hi⟩,h⟩
lemma refine_affine (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  (v:X ⟶ Y) [Surjective v] [CompactSpace Y] (h:P v)
  (hv:QuasiCompact v∨IsOpenMap v):
  ∃ (A:CommRingCat) (p:Spec A ⟶ X),P (p ≫ v)∧Surjective (p ≫ v):=by
 let C:=X.affineCover
 obtain ⟨t,ht⟩:=finite_cover v hv C
 let q:=Sigma.desc (fun i:t => C.f i)
 let Z := ∐ (fun i:t => C.X i)
 have:IsAffine Z:=by unfold Z C; infer_instance
 have hp:P (q ≫ v):=by
  rw [show q ≫ v=Sigma.desc (fun i:t => C.f i ≫ v) by
   unfold q; ext1; rw [← Category.assoc,CategoryTheory.Limits.Sigma.ι_comp_desc,CategoryTheory.Limits.Sigma.ι_comp_desc]]
  exact IsZariskiLocalAtSource.sigmaDesc (fun _ => IsZariskiLocalAtSource.comp h _)
 have:Surjective (q ≫ v):=by
  constructor
  intro y
  obtain ⟨i,z,rfl⟩:=ht y
  exact ⟨Sigma.ι (fun i:t => C.X i) i z,by
   unfold q; rw [← Scheme.Hom.comp_apply, ← Category.assoc,CategoryTheory.Limits.Sigma.ι_comp_desc]⟩
 refine ⟨_,Z.isoSpec.inv ≫ q, ?_⟩
 rw [Category.assoc]
 exact ⟨IsZariskiLocalAtSource.comp hp _,inferInstance⟩
end LocalLift
namespace Sch
variable {X Y:Sch R} {f:R →+* S} {g:R →+* T} (u:X ⟶ Y)
lemma lift_probe (y:Y.pt f)
  (p:Spec (.of T) ⟶ pullback u.scheme.left (Y.probe y))
  (i:S →+* T) (h:p ≫ pullback.snd _ _=spMap i) (hi:i.comp f=g):
  ∃ x,u.app g x=Y.map i hi y:=by
 have e:(p ≫ pullback.fst _ _) ≫ u.scheme.left=Y.probe (Y.map i hi y):=by
  rw [Category.assoc,pullback.condition, ← Category.assoc,h,probe_map]
 obtain ⟨x,hx⟩:=exists_probe_of_over (f:=g) (p ≫ pullback.fst _ _) (by
  rw [← Over.w u.scheme, ← Category.assoc,e,probe_over])
 exact ⟨x,Y.probe_injective (by rw [probe_app,hx,e])⟩
lemma lift_local (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  [P.IsStableUnderBaseChange] [Surjective u.scheme.left] (h:P u.scheme.left)
  (hv:QuasiCompact u.scheme.left∨UniversallyOpen u.scheme.left) (y:Y.pt f):
  ∃ (T:Type) (_:CommRing T) (i:S →+* T),
   P (spMap i)∧Surjective (spMap i) ∧
   ∃ x,u.app (i.comp f) x=Y.map i rfl y:=by
 obtain ⟨T,p,h₁,h₂⟩:=LocalLift.refine_affine P
  (pullback.snd u.scheme.left (Y.probe y)) (P.pullback_snd _ _ h) (by
   rcases hv with k|k
   · letI:QuasiCompact u.scheme.left:=k
     exact .inl (by infer_instance)
   · exact .inr (Scheme.Hom.isOpenMap _))
 obtain ⟨i,e⟩ : ∃ i,p ≫ pullback.snd _ _=spMap i:=
  ⟨_,(spMap_spPreimage _).symm⟩
 rw [e] at h₁ h₂
 exact ⟨_,_,i,h₁,h₂,lift_probe u y p i e rfl⟩
lemma fpqcEpi_flat [Surjective u.scheme.left] [Flat u.scheme.left]
  (hv:QuasiCompact u.scheme.left∨UniversallyOpen u.scheme.left):
  FpqcEpi u:=by
 intro S _ f y
 letI:IsZariskiLocalAtSource (@AlgebraicGeometry.Flat:MorphismProperty Scheme.{0}):=
  @HasRingHomProperty.instIsZariskiLocalAtSource _ _ AlgebraicGeometry.Flat.instHasRingHomPropertyFlat
 letI:MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat:MorphismProperty Scheme.{0}):=
  AlgebraicGeometry.Flat.isStableUnderBaseChange
 obtain ⟨_,_,i,h₁,h₂,h⟩:=lift_local u (@AlgebraicGeometry.Flat) inferInstance hv y
 exact ⟨_,_,i,(fpqc_spMap_iff i).mp ⟨⟨h₂,h₁⟩,inferInstance⟩,h⟩
lemma fpqcEpi_smooth [Surjective u.scheme.left] [Smooth u.scheme.left]:
  FpqcEpi u:=
 fpqcEpi_flat u (.inr inferInstance)
variable {K:Type} [Field K] [IsAlgClosed K]
lemma exists_section_ac {X:Scheme.{0}} (p:X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
  [Nonempty X] : ∃ s,s ≫ p=𝟙 _:=by
 have:=LocallyOfFiniteType.jacobsonSpace p
 obtain ⟨x,hx⟩:(closedPoints X).Nonempty:=
  (dense_iff_closure_eq.mpr closure_closedPoints).nonempty
 exact ⟨_,pointOfClosedPoint_comp p x hx⟩
lemma range_app_ac [LocallyOfFiniteType u.scheme.left] {f:R →+* K} (y:Y.pt f):
  y∈Set.range (u.app f) ↔ Y.support y∈Set.range u.scheme.left:=by
 constructor
 · rintro ⟨x,rfl⟩
   exact ⟨X.support x,(support_app u x).symm⟩
 · rintro ⟨x,hx⟩
   obtain ⟨z,-⟩:=Scheme.Pullback.exists_preimage_pullback (g:=Y.probe y)
    x (IsLocalRing.closedPoint K) hx
   have:=Nonempty.intro z
   obtain ⟨s,hs⟩:=exists_section_ac (pullback.snd u.scheme.left (Y.probe y))
   obtain ⟨w,hw⟩:=lift_probe (g:=f) u y s (.id K) (hs.trans spMap_id.symm) rfl
   exact ⟨w,hw.trans (Y.map_id y)⟩
lemma surjective_app_ac [LocallyOfFiniteType u.scheme.left] [Surjective u.scheme.left]
  (f:R →+* K):Function.Surjective (u.app f):=
 fun y => (range_app_ac u y).mpr (u.scheme.left.surjective _)
lemma exists_support_ac (p:X.scheme.left):
  ∃ (K:Type) (_:Field K) (_:IsAlgClosed K) (f:R →+* K) (x:X.pt f),X.support x=p:=by
 obtain ⟨K,_,f,x,rfl⟩:=exists_support_field p
 exact ⟨AlgebraicClosure K,inferInstance,inferInstance,_,_,
  support_map (algebraMap K (AlgebraicClosure K)) rfl x⟩
section
variable {X Y:Sch K} [LocallyOfFiniteType X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom]
lemma range_support:
  Set.range (X.support (f := .id K))=closedPoints X.scheme.left:=by
 ext p
 constructor
 · rintro ⟨x,rfl⟩
   exact ((pointEquivClosedPoint X.scheme.hom)
    ⟨X.probe x,(probe_over x).trans spMap_id⟩).property
 · intro hp
   obtain ⟨⟨q,_⟩,h⟩:=(pointEquivClosedPoint X.scheme.hom).surjective ⟨p,hp⟩
   obtain ⟨x,rfl⟩:=exists_probe_of_over q (by rwa [spMap_id])
   exact ⟨x,congrArg Subtype.val h⟩
lemma support_injective:Function.Injective (X.support (f := .id K)):=
 fun x y h => X.probe_injective (ext_of_apply_closedPoint_eq X.scheme.hom
  ((probe_over x).trans spMap_id) ((probe_over y).trans spMap_id) h)
lemma dense_support:Dense (Set.range (X.support (f := .id K))):=by
 have:=LocallyOfFiniteType.jacobsonSpace X.scheme.hom
 rw [range_support,dense_iff_closure_eq,closure_closedPoints]
lemma hom_ext_ac [AlgebraicGeometry.IsReduced X.scheme.left] [IsSeparated Y.scheme.hom]
  {u v:X ⟶ Y} (h : ∀ x,u.app (.id K) x=v.app (.id K) x):u=v:=by
 apply (toOver K).map_injective
 ext1
 have:LocallyOfFiniteType (u.scheme.left ≫ Y.scheme.hom):=by rw [Over.w]; infer_instance
 refine ext_of_apply_eq (f:=u.scheme.left) (g:=v.scheme.left) Y.scheme.hom Set.univ
  isOpen_univ.isLocallyClosed dense_univ ?_ (by rw [Over.w,Over.w])
 intro p _ hp
 obtain ⟨x,rfl⟩:=(range_support (X:=X)).symm ▸ (show p∈closedPoints _ from hp)
 rw [← support_app, ← support_app,h]
end
variable {Z:Sch R}
lemma FpqcEpi.descend (P:MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
  [IsZariskiLocalAtTarget P] [P.DescendsAlong fpqcMap] {v:Z ⟶ Y} (h:FpqcEpi v)
  {X W:Scheme.{0}} {p:W ⟶ X} {q:W ⟶ Z.scheme.left} {u:X ⟶ Y.scheme.left}
  (sq:IsPullback p q u v.scheme.left) (hq:P q):P u:=by
 have aux (S:CommRingCat) (m:Spec S ⟶ Y.scheme.left):
   P (pullback.snd u m):=by
  obtain ⟨f,y,rfl⟩:=exists_probe m
  obtain ⟨T,_,i,hi,z,e⟩:=h y
  have hpb:=IsPullback.of_hasPullback (pullback.snd u (Y.probe y)) (spMap i)
  apply MorphismProperty.of_isPullback_of_descendsAlong hpb.flip ((fpqc_spMap_iff i).mpr hi)
  have hbig:=hpb.paste_horiz (.of_hasPullback u (Y.probe y))
  rw [← probe_map i (g:=i.comp f) rfl, ← e,probe_app] at hbig
  obtain ⟨r,hr,hr'⟩:=sq.exists_lift _ (_ ≫ Z.probe z)
   (hbig.w.trans (Category.assoc _ _ _).symm)
  rw [← hr] at hbig
  exact P.of_isPullback (IsPullback.of_right hbig hr' sq) hq
 exact IsZariskiLocalAtTarget.of_openCover Y.scheme.left.affineCover (fun i => aux _ _)
lemma FpqcEpi.surjective {u:X ⟶ Y} (h:FpqcEpi u):Surjective u.scheme.left where
 surj:=by
  intro p
  obtain ⟨_,_,f,y,rfl⟩:=exists_support_field p
  obtain ⟨T,_,i,hi,x,e⟩:=h y
  have:=((fpqc_spMap_iff i).mpr hi).1.1
  obtain ⟨t,ht⟩:=(spMap i).surjective (IsLocalRing.closedPoint _)
  exact ⟨X.probe x t,by
   rw [← Scheme.Hom.comp_apply, ← probe_app,e,probe_map,Scheme.Hom.comp_apply,ht]; rfl⟩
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
namespace GS
variable {X Y Z W:GS R} {i:X ⟶ Y} {p:Y ⟶ Z}
structure FpqcExact (i:X ⟶ Y) (p:Y ⟶ Z):Prop where
 injective {S:Type} [CommRing S] (a:R →+* S):Function.Injective (i.app a)
 exact {S:Type} [CommRing S] (a:R →+* S):Function.Exact (i.app a) (p.app a)
 fpqcEpi:FpqcEpi p
lemma SmoothExact.fpqc (h:SmoothExact i p):FpqcExact i p where
 injective:=h.injective
 exact:=h.exact
 fpqcEpi:=by
  have:=h.smooth
  have:=h.surjective
  intro S _ a x
  exact Sch.fpqcEpi_smooth p.space x
namespace FpqcExact
variable (h:FpqcExact i p)
include h
lemma comp:i ≫ p=0:=
 hom_ext fun f x => (h.exact f _).mpr ⟨x,rfl⟩
lemma mono:Mono i:=(mono_iff_app _).mpr h.injective
lemma epi:Epi p:=FpqcEpi.epi h.fpqcEpi
lemma surjective:Surjective p.scheme.left:=Sch.FpqcEpi.surjective (u:=p.space) h.fpqcEpi
lemma square:PtPullback i 0 p (0:trivial R ⟶ Z) where
 w:=congrArg (forgetSpace R).map h.comp
 ext he _:=h.injective _ he
 lift x _ e:=by
  obtain ⟨y,rfl⟩:=(h.exact _ x).mp e
  exact ⟨y,rfl,rfl⟩
lemma lift (a:W ⟶ Y) (ha:a ≫ p=0) : ∃ l,l ≫ i=a:=by
 obtain ⟨l,e,-⟩:=h.square.isPullback.exists_lift a 0 (ha.trans (by simp))
 exact ⟨l,e⟩
lemma desc (a:Y ⟶ W) (ha:i ≫ a=0) : ∃ d,p ≫ d=a:=by
 apply FpqcEpi.desc h.fpqcEpi
 intro S _ f x y e
 obtain ⟨z,hz⟩:=(h.exact f (x-y)).mp (by rw [map_sub,e,sub_self])
 rw [← sub_eq_zero, ← map_sub, ← hz]
 exact (congrArg (fun φ:GS.NatHom _ _ => φ.app f z) ha)
def kerIso (h:FpqcExact i p):X ≅ ker p:=
 h.square.isPullback.isoIsPullback _ _ (kerSquare p).isPullback
@[simp]
lemma kerIso_hom_ι:h.kerIso.hom ≫ kerι p=i:=
 IsPullback.isoIsPullback_hom_fst _ _ _ _
@[simp] lemma kerIso_hom_ι_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  h.kerIso.hom ≫ kerι p ≫ BXw=i ≫ BXw:=by
 apply BX.Follow.one
 apply kerIso_hom_ι <;> assumption
lemma torsor:
  PtPullback (prodFst X Y ≫ i+prodSnd X Y) (prodSnd X Y) p p where
 w:=congrArg (forgetSpace R).map (show (_+_) ≫ p=prodSnd X Y ≫ p from by
  simp [Preadditive.add_comp,h.comp])
 ext {S} _ {f z z'} e k:=by
  change z.2=z'.2 at k
  change i.app f z.1+z.2=i.app f z'.1+z'.2 at e
  rw [k] at e
  exact Prod.ext (h.injective _ (add_right_cancel e)) k
 lift {S} _ {f} y y' e:=by
  change Y.pt f at y y'
  obtain ⟨x,hx⟩:=(h.exact f (y-y')).mp (by rw [map_sub,show p.app f y=_ from e]; exact sub_self _)
  have E:=eq_sub_iff_add_eq.mp hx
  exact ⟨(x,y'),E,rfl⟩
lemma ker_prop (P:MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
  (hp:P p.scheme.left):P X.scheme.hom:=
 (prop_to_trivial P (0:X ⟶ trivial R)).mp (P.of_isPullback h.square.scheme hp)
lemma prop (P:MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
  [IsZariskiLocalAtTarget P] [P.DescendsAlong fpqcMap] (hp:P X.scheme.hom):
  P p.scheme.left:=by
 have sq:PtPullback (prodFst X Y) (prodSnd X Y)
   (0:X ⟶ trivial R) 0:=
  ⟨Sch.hom_ext (fun _ _ => rfl),fun h k => Prod.ext h k,fun x y _ => ⟨(x,y),rfl,rfl⟩⟩
 exact Sch.FpqcEpi.descend P h.fpqcEpi h.torsor.scheme
  (P.of_isPullback sq.scheme ((prop_to_trivial P _).mpr hp))
local instance:IsZariskiLocalAtTarget (@Smooth:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth:MorphismProperty Scheme.{0})
local instance:IsZariskiLocalAtTarget (@LocallyOfFiniteType:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtTarget (@LocallyOfFiniteType:MorphismProperty Scheme.{0})
local instance:IsZariskiLocalAtTarget (@QuasiCompact:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _
  instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
lemma smooth [X.IsSmooth]:SmoothExact i p where
 injective:=h.injective
 exact:=h.exact
 smooth:=h.prop (@Smooth) inferInstance
 surjective:=h.surjective
lemma extension (P:MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
  [IsZariskiLocalAtTarget P] [P.DescendsAlong fpqcMap] [P.IsStableUnderComposition]
  (hp:P X.scheme.hom) (hq:P Z.scheme.hom):P Y.scheme.hom:=by
 rw [← Over.w p.scheme]
 exact P.comp_mem _ _ (h.prop P hp) hq
lemma smooth_extension [X.IsSmooth] [Z.IsSmooth]:Y.IsSmooth:=
 ⟨Y.model,h.extension (@Smooth) inferInstance inferInstance⟩
lemma finite_extension [X.FiniteType] [Z.FiniteType]:Y.FiniteType:=
 ⟨Y.model,h.extension (@LocallyOfFiniteType) inferInstance inferInstance,
  h.extension (@QuasiCompact) inferInstance inferInstance⟩
lemma connected_extension [X.IsSmooth] [X.GeomConnected] [Z.IsSmooth] [Z.GeomConnected]:
  Y.GeomConnected:=by
 have:IsZariskiLocalAtTarget (@GeometricallyConnected:MorphismProperty Scheme.{0}):=by
  rw [GeometricallyConnected.eq_geometrically]; infer_instance
 have:=h.prop (@GeometricallyConnected) inferInstance
 have:=h.smooth.smooth
 exact ⟨Y.model,(Over.w p.scheme) ▸ GeometricallyConnected.comp p.scheme.left Z.scheme.hom⟩
omit h in
lemma of_square (sq:PtPullback i 0 p (0:trivial R ⟶ Z)) (e:FpqcEpi p):
  FpqcExact i p where
 fpqcEpi:=e
 injective _ _ _ he:=sq.ext he rfl
 exact f y:=
  ⟨fun k => by obtain ⟨x,r,-⟩:=sq.lift y .unit k; exact ⟨x,r⟩,
   fun ⟨x,r⟩ => by rw [← r]; exact (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) sq.w)⟩
omit h in
lemma ker {p:Y ⟶ Z} (e:FpqcEpi p):FpqcExact (kerι p) p:=
 of_square (kerSquare _) e
end FpqcExact
variable {X' Y' Z':GS R} {i':X' ⟶ Y'} {p':Y' ⟶ Z'}
lemma FpqcEpi.prod (h:FpqcEpi p) (h':FpqcEpi p'):FpqcEpi (prodMap p p'):=by
 intro S _ f z
 obtain ⟨T,_,a,ha,y,e⟩:=h z.1
 obtain ⟨U,_,b,hb,y',e'⟩:=h' (Z'.map (g:=a.comp f) a rfl z.2)
 change p.app _ y=Z.map _ _ _ at e
 change p'.app _ y'=Z'.map _ _ _ at e'
 rw [map_map] at e'
 refine ⟨_,_,_,ff_comp ha hb,(Y.map b rfl y,y'),Prod.ext ?_ e'⟩
 change p.app (b.comp (a.comp f)) (Y.map b rfl y)=Z.map (b.comp a) _ _
 rw [p.naturality,e,map_map]
 rfl
lemma FpqcExact.prod (h:FpqcExact i p) (h':FpqcExact i' p'):
  FpqcExact (prodMap i i') (prodMap p p') where
 fpqcEpi:=FpqcEpi.prod h.fpqcEpi h'.fpqcEpi
 injective _ _ _ e:=Prod.ext (h.injective _ (congrArg Prod.fst e)) (h'.injective _ (congrArg Prod.snd e))
 exact f y:=by
  constructor
  · intro k
    obtain ⟨x,e⟩:=(h.exact f y.1).mp (congrArg Prod.fst k)
    obtain ⟨x',e'⟩:=(h'.exact f y.2).mp (congrArg Prod.snd k)
    exact ⟨(x,x'),Prod.ext e e'⟩
  · rintro ⟨x,rfl⟩
    exact Prod.ext (congrArg (fun φ:GS.NatHom _ _ => φ.app f x.1) h.comp) (congrArg (fun φ:GS.NatHom _ _ => φ.app f x.2) h'.comp)
lemma fpqcEpi_iso (u:X ⟶ Y) [IsIso u]:FpqcEpi u:=
 Sch.FpqcEpi.of_surjective (fun f => ((isIso_iff_app u).mp inferInstance f).surjective)
lemma FpqcEpi.compose {u:X ⟶ Y} {v:Y ⟶ Z} (h:FpqcEpi u) (k:FpqcEpi v):
  FpqcEpi (u ≫ v):=
 Sch.FpqcEpi.comp h k
lemma FpqcExact.of_iso (h:FpqcExact i p) (x:X ≅ X') (y:Y ≅ Y') (z:Z ≅ Z')
  (e:i ≫ y.hom=x.hom ≫ i') (k:p ≫ z.hom=y.hom ≫ p'):
  FpqcExact i' p':=by
 refine .of_square (ptPullback_of
  (h.square.isPullback.of_iso x y (.refl _) z e (by simp) k (by simp))) ?_
 have:p'=y.inv ≫ p ≫ z.hom:=by rw [k,y.inv_hom_id_assoc]
 rw [this]
 intro _ _ _ t
 exact FpqcEpi.compose (u:=y.inv) (v:=p ≫ z.hom) (fpqcEpi_iso y.inv)
  (FpqcEpi.compose (u:=p) (v:=z.hom) h.fpqcEpi (fpqcEpi_iso z.hom)) t
namespace SmoothExact
lemma isSmooth (h:SmoothExact i p):X.IsSmooth:=
 ⟨X.model,h.fpqc.ker_prop (@Smooth) h.smooth⟩
lemma epi (h:SmoothExact i p):Epi p:=h.fpqc.epi
lemma mono (h:SmoothExact i p):Mono i:=h.fpqc.mono
lemma of_iso (h:SmoothExact i p) (x:X ≅ X') (y:Y ≅ Y') (z:Z ≅ Z')
  (e:i ≫ y.hom=x.hom ≫ i') (k:p ≫ z.hom=y.hom ≫ p'):
  SmoothExact i' p':=by
 have:=h.isSmooth
 have:=IsSmooth.of_iso x.symm
 exact (h.fpqc.of_iso x y z e k).smooth
lemma iso_middle (h:SmoothExact i p) (y:Y ≅ Y'):
  SmoothExact (i ≫ y.hom) (y.inv ≫ p):=
 h.of_iso (.refl _) y (.refl _) (by simp) (by simp)
lemma prod (h:SmoothExact i p) (h':SmoothExact i' p'):
  SmoothExact (prodMap i i') (prodMap p p'):=by
 have:=h.isSmooth
 have:=h'.isSmooth
 exact (h.fpqc.prod h'.fpqc).smooth
end SmoothExact
variable {K:Type} [Field K] {T G H:GS K} {A:AV K}
lemma SmoothExact.isSemiAV [T.IsTorus] {i:T ⟶ G} {p:G ⟶ A.toGS}
  (h:SmoothExact i p):G.IsSemiAV where
 smooth:=h.fpqc.smooth_extension
 finiteType:=h.fpqc.finite_extension
 geomConnected:=h.fpqc.connected_extension
 exists_extension:=⟨T,A,i,p,inferInstance,h⟩
lemma SmoothExact.isSplitSemiAV [T.IsSplitTorus] {i:T ⟶ G} {p:G ⟶ A.toGS}
  (h:SmoothExact i p):G.IsSplitSemiAV where
 toIsSemiAV:=h.isSemiAV
 exists_split_extension:=⟨T,A,i,p,inferInstance,h⟩
lemma IsSemiAV.of_iso (e:G ≅ H) [h:H.IsSemiAV]:G.IsSemiAV:=by
 obtain ⟨_,_,_,_,_,k⟩:=h.exists_extension
 exact (k.iso_middle e.symm).isSemiAV
instance [h:G.IsSemiAV] [k:H.IsSemiAV]:(G.prod H).IsSemiAV:=by
 obtain ⟨_,A,_,_,_,a⟩:=h.exists_extension
 obtain ⟨_,B,_,_,_,b⟩:=k.exists_extension
 exact SmoothExact.isSemiAV (A:=A.prod B) (a.prod b)
instance {ι:Type} [Finite ι] (F:ι → GS K) [h : ∀ i,(F i).IsSemiAV]:
  (pi F).IsSemiAV:=
 pi_property IsSemiAV (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) F h
lemma IsSplitSemiAV.of_iso (e:G ≅ H) [h:H.IsSplitSemiAV]:G.IsSplitSemiAV:=by
 obtain ⟨_,_,_,_,_,k⟩:=h.exists_split_extension
 exact (k.iso_middle e.symm).isSplitSemiAV
instance [h:G.IsSplitSemiAV] [k:H.IsSplitSemiAV]:(G.prod H).IsSplitSemiAV:=by
 obtain ⟨_,A,_,_,_,a⟩:=h.exists_split_extension
 obtain ⟨_,B,_,_,_,b⟩:=k.exists_split_extension
 exact SmoothExact.isSplitSemiAV (A:=A.prod B) (a.prod b)
instance {ι:Type} [Finite ι] (F:ι → GS K) [h : ∀ i,(F i).IsSplitSemiAV]:
  (pi F).IsSplitSemiAV:=
 pi_property IsSplitSemiAV (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) F h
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
variable {K:Type} [Field K]
lemma scheme_ext_kernel {X Y Z:Scheme.{0}} [Scheme.IsSeparated Y] {f g:X ⟶ Y}
  (i:Z ⟶ X) (hi:i.ker=⊥) (h:i ≫ f=i ≫ g):f=g:=by
 have:IsIso (equalizer.ι f g):=by
  apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
  apply le_bot_iff.mp
  rw [← hi, ← equalizer.lift_ι i h]
  exact Scheme.Hom.le_ker_comp _ _
 exact (cancel_epi (equalizer.ι f g)).mp (equalizer.condition f g)
lemma ker_spMap_of_injective {i:S →+* T} (hi:Function.Injective i):
  (spMap i).ker=⊥:=by
 apply Scheme.IdealSheafData.ext_of_isAffine
 rw [Scheme.Hom.ker_apply]
 apply (RingHom.injective_iff_ker_eq_bot _).mp
 intro x y e
 apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).hom).1
 apply hi
 let a:=CommRingCat.ofHom i
 change ((Scheme.ΓSpecIso _).hom ≫ a) x=((Scheme.ΓSpecIso _).hom ≫ a) y
 rw [← Scheme.ΓSpecIso_naturality]
 exact congrArg (Scheme.ΓSpecIso (.of T)).hom e
namespace Sch
variable (X:Sch R) {a:R →+* S}
lemma map_injective_sep [IsSeparated X.scheme.hom] {i:S →+* T} {b:R →+* T}
  (hi:Function.Injective i) (w:i.comp a=b):Function.Injective (X.map i w):=by
 have:X.scheme.left.IsSeparated:=by
  constructor; rw [← terminal.comp_from X.scheme.hom]; infer_instance
 intro x y e
 exact X.probe_injective (scheme_ext_kernel _ (ker_spMap_of_injective hi) (by
  rw [← probe_map i w, ← probe_map i w,e]))
variable [IsDomain S] [ValuationRing S] [Algebra S K] [IsFractionRing S K] {b:R →+* K}
lemma map_surjective_valuation [h:UniversallyClosed X.scheme.hom]
  (w:(algebraMap S K).comp a=b):
  Function.Surjective (X.map (algebraMap S K) w):=by
 intro x
 rw [UniversallyClosed.eq_valuativeCriterion] at h
 let v:ValuativeCommSq X.scheme.hom:=
  { R:=S,K:=K,i₁:=X.probe x,i₂:=spMap a
    commSq:=⟨(probe_over _).trans (by rw [← w,spMap_comp]; rfl)⟩ }
 obtain ⟨⟨⟨l,hl,h'⟩⟩⟩:=h.left v
 obtain ⟨y,e⟩:=exists_probe_of_over (f:=a) l h'
 exact ⟨y,X.probe_injective (by rw [probe_map,e]; exact hl)⟩
lemma map_bijective_valuation [IsProper X.scheme.hom]
  (w:(algebraMap S K).comp a=b):
  Function.Bijective (X.map (algebraMap S K) w):=
 ⟨X.map_injective_sep (IsFractionRing.injective S K) w,X.map_surjective_valuation w⟩
end Sch
namespace GS
lemma map_injective_sep (X:GS R) [X.Separated] {a:R →+* S} {i:S →+* T} {b:R →+* T}
  (hi:Function.Injective i) (w:i.comp a=b):Function.Injective (X.map i w):=
 @Sch.map_injective_sep _ _ _ _ _ _ X.space _ (inferInstanceAs (IsSeparated X.scheme.hom))
  _ _ hi w
lemma map_bijective_valuation (X:GS R) [IsProper X.scheme.hom]
  [IsDomain S] [ValuationRing S] [Algebra S K] [IsFractionRing S K]
  {a:R →+* S} {b:R →+* K} (w:(algebraMap S K).comp a=b):
  Function.Bijective (X.map (algebraMap S K) w):=
 letI:IsProper X.space.scheme.hom:=inferInstanceAs (IsProper X.scheme.hom)
 X.space.map_bijective_valuation w
section
variable {A:GS K} [A.IsAV]
private lemma gm_rescale (u:Gm K ⟶ A) (c:Kˣ)
  [IsDomain S] [ValuationRing S] (F:Type) [Field F] [Algebra S F] [IsFractionRing S F]
  (a:K →+* S) (q:S →+* K) (qa:q.comp a = .id K)
  (σ:S →+* S) (σa:σ.comp a=a) (qσ:q.comp σ=q) (hσ:Function.Injective σ)
  (t:S) (ht:t≠0) (e:σ t=a c*t):
  u.app (.id K) (Additive.ofMul c)=0:=by
 let i:=algebraMap S F
 have hi:=IsFractionRing.injective S F
 let b:=i.comp a
 let τ:F →+* F:=IsFractionRing.map hσ
 have w:τ.comp i=i.comp σ:=by
  ext x; change IsFractionRing.map (K:=F) (L:=F) hσ (algebraMap S F x)=_
  unfold IsFractionRing.map; rw [IsLocalization.map_eq]; rfl
 have τb:τ.comp b=b:=by
  rw [show b=i.comp a from rfl, ← RingHom.comp_assoc,w,RingHom.comp_assoc,σa]
 let c':(Gm K).pt (.id K):=Additive.ofMul c
 let t':(Gm K).pt b:=Additive.ofMul (Units.mk0 (i t) ((map_ne_zero_iff i hi).mpr ht))
 have e':(Gm K).map τ τb t'=(Gm K).map b rfl c'+t':=by
  apply Additive.toMul.injective
  apply Units.ext
  change τ (i t)=i (a c)*i t
  rw [← map_mul, ← e]; exact DFunLike.congr_fun w t
 have bij:=A.map_bijective_valuation (a:=a) (b:=b) rfl
 obtain ⟨x,hx⟩:=bij.2 (u.app b t')
 change A.map i rfl x=u.app b t' at hx
 have k:A.map σ σa x=A.map a rfl (u.app _ c')+x:=by
  apply bij.1
  change A.map i rfl _=A.map i rfl _
  have m:=Sch.map_square (X:=A.space) (hi:=rfl) (hj:=σa)
   (ha:=τb) (hb:=rfl) w x
  change A.map τ τb (A.map i rfl x)=A.map i rfl (A.map σ σa x) at m
  rw [← m,map_add,hx, ← u.naturality,e',map_add]
  exact congrArg (· + u.app b t') ((u.naturality b rfl c').trans
   (A.map_map a rfl i rfl (u.app _ c')).symm)
 have l:A.map q qa x=u.app _ c'+A.map q qa x:=by
  have m:A.map q qa (A.map σ σa x)=A.map q qa x:=by
   rw [map_map]; exact A.map_congr qσ _
  rw [k,map_add] at m
  exact m.symm.trans (congrArg (· + A.map q qa x)
   ((A.map_map_eq (hi:=rfl) (hj:=qa) (hij:=rfl) qa (u.app _ c')).trans
    (A.map_id _)))
 exact (add_right_cancel (l.symm.trans (zero_add _).symm))
open PowerSeries in
lemma gm_app_zero (u:Gm K ⟶ A) (c:(Gm K).pt (.id K)):
  u.app (.id K) c=0:=by
 let d:Kˣ:=Additive.toMul c
 refine gm_rescale u d (FractionRing (PowerSeries K)) C constantCoeff (by ext; simp)
  (rescale (d:K)) ?_ ?_ (rescale_injective d.ne_zero) X X_ne_zero (rescale_X _)
 · ext r n
   simp only [RingHom.coe_comp,Function.comp_apply,coeff_rescale,coeff_C]
   split_ifs with h; · simp [h]
   exact mul_zero _
 · ext x
   simp only [RingHom.coe_comp,Function.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale,pow_zero,one_mul]
private lemma gm_zero_ac [IsAlgClosed K] (u:Gm K ⟶ A):u=0:=by
 have:GeometricallyIntegral (Gm K).scheme.hom:=Gm.geomInt
 have:=GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (Gm K).scheme.hom
 apply (forgetSpace K).map_injective
 exact @Sch.hom_ext_ac _ _ _ (Gm K).space A.space
  (GS.FiniteType.onModel (Gm K) (Gm K).model).1
  (inferInstanceAs (LocallyOfFiniteType A.scheme.hom))
  (inferInstanceAs (AlgebraicGeometry.IsReduced (Gm K).scheme.left))
  (inferInstanceAs (IsSeparated A.scheme.hom)) _ _ (gm_app_zero u)
private lemma split_zero_ac [IsAlgClosed K] {D:GS K} (h:D.Split) (u:D ⟶ A):u=0:=by
 obtain ⟨n,⟨e⟩⟩:=h
 rw [← cancel_epi e.inv,comp_zero, ← Category.id_comp (e.inv ≫ u),
  ← pi_total,Preadditive.sum_comp]
 exact Finset.sum_eq_zero (fun i _ => by
  rw [Category.assoc,gm_zero_ac (piι (fun _ => Gm K) i ≫ e.inv ≫ u),comp_zero])
lemma from_torus_zero {D:GS K} [h:D.IsTorus] (u:D ⟶ A):u=0:=by
 let a:=algebraMap K (AlgebraicClosure K)
 exact bc_injective_ff (ff_field a) (split_zero_ac (h.geometric_split a) (u.bc a))
end
section
variable {D G A D' G' A' D'' G'' A'':GS K}
 {i:D ⟶ G} {p:G ⟶ A} {i':D' ⟶ G'} {p':G' ⟶ A'} {i'':D'' ⟶ G''} {p'':G'' ⟶ A''}
 [D.IsTorus] [A'.IsAV]
namespace SmoothExact
lemma exists_map (h:SmoothExact i p) (h':SmoothExact i' p') (u:G ⟶ G'):
  ∃ (v:D ⟶ D') (w:A ⟶ A'),i ≫ u=v ≫ i'∧u ≫ p'=p ≫ w:=by
 obtain ⟨v,hv⟩:=h'.fpqc.lift (i ≫ u) (from_torus_zero _)
 obtain ⟨w,hw⟩:=h.fpqc.desc (u ≫ p') (from_torus_zero _)
 exact ⟨v,w,hv.symm,hw.symm⟩
variable (h:SmoothExact i p) (h':SmoothExact i' p')
def torusMap (u:G ⟶ G'):D ⟶ D':=(h.exists_map h' u).choose
def avMap (u:G ⟶ G'):A ⟶ A':=(h.exists_map h' u).choose_spec.choose
lemma torusMap_comp_i (u:G ⟶ G'):
  h.torusMap h' u ≫ i'=i ≫ u:=
 (h.exists_map h' u).choose_spec.choose_spec.1.symm
lemma comp_avMap (u:G ⟶ G'):
  p ≫ h.avMap h' u=u ≫ p':=
 (h.exists_map h' u).choose_spec.choose_spec.2.symm
lemma torusMap_eq {u:G ⟶ G'} {v:D ⟶ D'} (e:v ≫ i'=i ≫ u):
  h.torusMap h' u=v:=by
 have:=h'.mono
 rw [← cancel_mono i',torusMap_comp_i,e]
lemma avMap_eq {u:G ⟶ G'} {w:A ⟶ A'} (e:p ≫ w=u ≫ p'):
  h.avMap h' u=w:=by
 have:=h.epi
 rw [← cancel_epi p,comp_avMap,e]
@[simp] lemma torusMap_id [A.IsAV]:h.torusMap h (𝟙 G)=𝟙 D:=
 torusMap_eq _ _ (by simp)
@[simp] lemma avMap_id [A.IsAV]:h.avMap h (𝟙 G)=𝟙 A:=
 avMap_eq _ _ (by simp)
variable [D'.IsTorus] [A''.IsAV] (h'':SmoothExact i'' p'')
variable [A.IsAV]
end SmoothExact
end
end GS
namespace Sch
end Sch
namespace GS
variable {A D:GS K} [A.IsAV]
variable {G D' G' A':GS K} {i:D ⟶ G} {p:G ⟶ A} {i':D' ⟶ G'} {p':G' ⟶ A'}
 [D'.IsTorus]
end GS
end BSD.Common
end CurveBSD
end
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.P2.Profile
open CurveBSD
open P1 Set
variable {F:Level} {p q:Profile} {C D:ℝ}
def HasVariation (p:Profile) (C:ℝ):Prop:=
 ∀ g,VariationBound (fun t ↦ p.bal ⟨t,g⟩) univ C
lemma BV.balDown (hp:p.BV) (F:Level) (g:F.G):
  BoundedVariationOn (fun t ↦ p.balDown F ⟨t,g⟩) univ:=
 hp (F.surjective_res g).choose
lemma HasVariation.balDown (hp:p.HasVariation C) (F:Level) (g:F.G):
  VariationBound (fun t ↦ p.balDown F ⟨t,g⟩) univ C:=
 hp (F.surjective_res g).choose
lemma AtLevel.hasVariation_iff (hp:p.AtLevel F):
  p.HasVariation C ↔ ∀ g,VariationBound (fun t ↦ p.balDown F ⟨t,g⟩) univ C:=by
 refine ⟨(·.balDown F),fun h g ↦ ?_⟩
 simp_rw [← hp.balDown_resTime]
 exact h (F.res g)
lemma HasVariation.bv (hp:p.HasVariation C):p.BV:=fun g ↦ (hp g).bv
lemma HasVariation.abs_bal_le (hp:p.HasVariation C) (z) : |p.bal z| ≤ C:=
 (hp z.g).norm_le_of_integrable (p.integrable_bal_slice z.g) z.t
lemma BV.exists_hasVariation (hp:p.BV) : ∃ C,p.HasVariation C:=by
 obtain ⟨F,hF⟩:=p.level
 choose c hc using fun g ↦ (hp.balDown F g).exists_variationBound
 obtain ⟨C,hC⟩:=(finite_range c).bddAbove
 exact ⟨C,hF.hasVariation_iff.mpr (fun g ↦ (hc g).mono (hC (mem_range_self g)))⟩
namespace HasVariation
lemma zero:(0:Profile).HasVariation 0:=by
 intro g
 simp only [bal_zero]
 exact .const _ _
lemma smul (hp:p.HasVariation C) (r:ℝ):
  (r•p).HasVariation (|r| * C):=by
 intro g
 simp only [bal_smul]
 exact (hp g).const_mul r
lemma transpose (hp:p.HasVariation C):p.transpose.HasVariation C:=by
 intro g
 simp only [bal_transpose]
 exact (hp g⁻¹).comp_anti (φ:=(fun t ↦ -t)) (fun _ _ h ↦ neg_le_neg h)
lemma U (hp:p.HasVariation C) (z:TimeAxis):(p.U z).HasVariation C:=by
 intro g
 simp only [bal_U]
 exact (hp (g*z.g⁻¹)).comp_mono (φ:=fun t ↦ t + -z.t)
  (fun _ _ h ↦ add_le_add h le_rfl)
lemma left (hp:p.HasVariation C) (z:TimeAxis):
  (p.left z).HasVariation (Real.exp (z.t/2)*C):=by
 intro g
 simp only [bal_left]
 have h:=(hp (z.g⁻¹*g)).comp_mono (φ:=fun t ↦ -z.t+t)
  (fun _ _ h ↦ add_le_add le_rfl h)
 simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using!
  h.const_mul (Real.exp (z.t/2))
lemma right (hp:p.HasVariation C) (z:TimeAxis):
  (p.right z).HasVariation (Real.exp (z.t/2)*C):=by
 intro g
 simp only [bal_right]
 have h:=(hp (g*z.g⁻¹)).comp_mono (φ:=fun t ↦ t + -z.t)
  (fun _ _ h ↦ add_le_add h le_rfl)
 simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using!
  h.const_mul (Real.exp (z.t/2))
end HasVariation
namespace BV
@[simp] lemma zero:(0:Profile).BV:=HasVariation.zero.bv
lemma neg (hp:p.BV):(-p).BV:=by
 intro g
 simp only [bal_neg]
 exact (hp g).neg
lemma add (hp:p.BV) (hq:q.BV):
  (p+q).BV:=by
 intro g
 simp only [bal_add]
 exact (hp g).add (hq g)
lemma sub (hp:p.BV) (hq:q.BV):
  (p-q).BV:=by
 intro g
 simp only [bal_sub]
 exact (hp g).sub (hq g)
lemma sup (hp:p.BV) (hq:q.BV):
  (p⊔q).BV:=by
 intro g
 simp only [bal_sup]
 exact (hp g).sup (hq g)
lemma inf (hp:p.BV) (hq:q.BV):
  (p⊓q).BV:=by
 intro g
 simp only [bal_inf]
 exact (hp g).inf (hq g)
lemma posPart (hp:p.BV):p⁺.BV:=hp.sup zero
lemma negPart (hp:p.BV):p⁻.BV:=hp.neg.sup zero
lemma smul (hp:p.BV) (r:ℝ):(r•p).BV:=
 (hp.exists_hasVariation.choose_spec.smul r).bv
lemma transpose (hp:p.BV):p.transpose.BV:=
 hp.exists_hasVariation.choose_spec.transpose.bv
lemma U (hp:p.BV) (z:TimeAxis):(p.U z).BV:=
 (hp.exists_hasVariation.choose_spec.U z).bv
lemma left (hp:p.BV) (z:TimeAxis):(p.left z).BV:=
 (hp.exists_hasVariation.choose_spec.left z).bv
lemma right (hp:p.BV) (z:TimeAxis):(p.right z).BV:=
 (hp.exists_hasVariation.choose_spec.right z).bv
end BV
def bvModule:Submodule ℝ Profile :=
 { carrier:={p | p.BV}
 , zero_mem':=BV.zero
 , add_mem':=BV.add
 , smul_mem' _ _ h:=BV.smul h _ }
lemma BV.sum {ι:Type*} {s:Finset ι} {p:ι → Profile}
  (h : ∀ i∈s,(p i).BV):(∑ i∈s,p i).BV:=
 bvModule.sum_mem h
lemma BV.test (hp:p.BV) (hc:p.Compact):
  BVTest (fun g t ↦ p.bal ⟨t,g⟩):=
 ⟨fun g ↦ (hc.hasCompactSupport_slice g).mul_left (f:=fun t ↦ Real.exp (t/2)),hp⟩
lemma BV.raw (hp:p.BV) (hc:p.Compact) (g:GQ):
  BoundedVariationOn (fun t ↦ p ⟨t,g⟩) univ:=by
 simp_rw [← p.unbal]
 simpa only [show ∀ t:ℝ, -1/2*t = -t/2 from fun t ↦ by ring] using
  ((hp.test hc).exp_mul (-1/2)).bv g
lemma BV.test_balDown (hp:p.BV) (hc:p.Compact) (F:Level):
  BVTest (fun g t ↦ p.balDown F ⟨t,g⟩):=
 (hp.test hc).reindex (fun g ↦ (F.surjective_res g).choose)
lemma Compact.bv_iff (hc:p.Compact):
  p.BV ↔ ∀ g,BoundedVariationOn (fun t ↦ p ⟨t,g⟩) univ:=by
 refine ⟨(·.raw hc),fun h g ↦ ?_⟩
 simpa only [bal,show ∀ t:ℝ,1/2*t=t/2 from fun t ↦ by ring] using
  (h g).exp_mul (hc.hasCompactSupport_slice g) (1/2)
lemma hasVariation_of_raw {T:ℝ} (hs : ∀ z,p z≠0 → z.t≤T)
  (hv : ∀ g,VariationBound (fun t ↦ p ⟨t,g⟩) univ C):
  p.HasVariation (2*Real.exp (T/2)*C):=by
 intro g
 have he (t) (ht:p ⟨t,g⟩≠0):Real.exp (1/2*t)≤Real.exp (T/2):=by
  have:t≤T:=hs _ ht
  exact Real.exp_le_exp.mpr (by linarith)
 simpa only [bal,show ∀ t:ℝ,1/2*t=t/2 from fun t ↦ by ring] using
  (hv g).exp_mul (p.integrable_slice g) (Real.exp_pos _).le he
lemma HasVariation.raw {T:ℝ} (hp:p.HasVariation C) (hs : ∀ z,p z≠0 → T≤z.t) (g:GQ):
  VariationBound (fun t ↦ p ⟨t,g⟩) univ (2*Real.exp (-T/2)*C):=by
 simp_rw [← p.unbal]
 have he (t) (ht:p.bal ⟨t,g⟩≠0):Real.exp (-1/2*t)≤Real.exp (-T/2):=by
  have:T≤t:=hs ⟨t,g⟩ (by simpa using ht)
  exact Real.exp_le_exp.mpr (by linarith)
 simpa only [show ∀ t:ℝ, -1/2*t = -t/2 from fun t ↦ by ring] using
  (hp g).exp_mul (p.integrable_bal_slice g) (Real.exp_pos _).le he
open MeasureTheory Filter
lemma continuousAt_iff_slice (p:Profile) (z):
  ContinuousAt p z ↔ ContinuousAt (fun t ↦ p ⟨t,z.g⟩) z.t:=by
 obtain ⟨F,hp⟩:=p.level
 constructor
 · intro hc
   exact hc.comp (f:=fun t ↦ (⟨t,z.g⟩:TimeAxis))
    (TimeType.continuous_mk continuous_id' continuous_const).continuousAt
 intro hc
 apply (hc.comp (f:=TimeType.t) TimeType.continuous_t.continuousAt).congr_of_eventuallyEq
 have hg : ∀ᶠ x in nhds z,F.res x.g=F.res z.g:=
  (F.continuous_res.comp TimeType.continuous_g).continuousAt.eventually
   (show ∀ᶠ y in nhds ((F.res∘TimeType.g) z),y=F.res z.g from by simp [nhds_discrete])
 filter_upwards [hg] with x hx
 exact hp (TimeType.ext rfl hx)
lemma BV.countable_time_not_continuousAt (hp:p.BV):
  {t | ∃ g, ¬ContinuousAt p ⟨t,g⟩}.Countable:=by
 obtain ⟨F,hF⟩:=p.level
 apply (countable_iUnion fun g ↦ (hp.balDown F g).countable_not_continuousAt).mono
 rintro t ⟨g,h⟩
 apply mem_iUnion.mpr
 refine ⟨F.res g,fun hc ↦ h ((p.continuousAt_iff_slice _).mpr ?_)⟩
 simp_rw [← p.unbal, ← hF.balDown_resTime]
 exact (show Continuous (fun t ↦ Real.exp (-t/2)) by fun_prop).continuousAt.mul hc
lemma BV.ae_time_continuousAt (hp:p.BV):
  ∀ᵐ t, ∀ g,ContinuousAt p ⟨t,g⟩:=by
 simpa only [ae_iff,not_forall] using hp.countable_time_not_continuousAt.measure_zero volume
lemma BV.ae_continuousAt (hp:p.BV) : ∀ᵐ z,ContinuousAt p z:=by
 filter_upwards [TimeType.measurePreserving_t.quasiMeasurePreserving.ae hp.ae_time_continuousAt] with z hz
 exact hz z.g
lemma BV.ae_continuousAt_down (hp:p.BV) (F:Level) : ∀ᵐ z,ContinuousAt (p.down F) z:=by
 filter_upwards [TimeType.measurePreserving_t.quasiMeasurePreserving.ae hp.ae_time_continuousAt]
  with z hz
 have hz':ContinuousAt p (F.liftTime z):=hz (F.liftTime z).g
 exact hz'.comp F.continuous_liftTime.continuousAt
end CurveBSD.BSD.P2.Profile
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
def dgap (S T:Subobject X):ℝ:=subdeg (S⊔T)-subdeg T
structure GapLE (S T:Subobject X) (r:ℝ):Prop where
 lift:liftCut S≤liftCut T
 le:dgap S T≤r
variable {S T U S' T':Subobject X} {r s:ℝ}
lemma dgap_eq (S T:Subobject X):
  dgap S T=subdeg S-subdeg (S⊓T):=
 sub_eq_sub_iff_add_eq_add.mpr (subdeg_modular S T)
lemma dgap_zero (h:S≤T):dgap S T=0:=by simp [dgap,sup_eq_right.mpr h]
@[simp] theorem dgap_self (S:Subobject X):dgap S S=0:=dgap_zero le_rfl
lemma dgap_of_le (h:S≤T):
  dgap T S=subdeg T-subdeg S:=by simp [dgap,sup_eq_left.mpr h]
lemma subdeg_sub (S T:Subobject X):
  subdeg S-subdeg T=dgap S T-dgap T S:=by
 simp [dgap_eq,inf_comm]
lemma dgap_nonneg (h:liftCut S≤liftCut T):0≤dgap S T:=
 sub_nonneg.mpr (subdeg_le le_sup_right (by rw [liftCut_sup,sup_eq_right.mpr h]))
lemma subdeg_sub_le (h:liftCut T≤liftCut S):
  subdeg S-subdeg T≤dgap S T:=by
 rw [subdeg_sub]; exact sub_le_self _ (dgap_nonneg h)
lemma dgap_nonpos_iff (h:liftCut S≤liftCut T):
  dgap S T≤0 ↔ S≤T:=by
 refine ⟨fun hd => sup_eq_right.mp (eq_of_subdeg_le le_sup_right ?_ (sub_nonpos.mp hd)).symm,
   fun hd => (dgap_zero hd).le⟩
 rw [liftCut_sup,sup_eq_right.mpr h]
lemma dgap_mono (h:liftCut S≤liftCut T) (hs:S'≤S) (ht:T≤T'):
  dgap S' T'≤dgap S T:=by
 calc
  _≤dgap S' T:=by
   rw [dgap_eq,dgap_eq]
   refine sub_le_sub_left (subdeg_le (inf_le_inf_left _ ht) ?_) _
   have h₀:=(liftCut_mono hs).trans h
   rw [liftCut_inf,liftCut_inf,inf_eq_left.mpr h₀,
     inf_eq_left.mpr (h₀.trans (liftCut_mono ht))]
  _≤_:=sub_le_sub_right (subdeg_le (sup_le_sup_right hs _) (by
   rw [liftCut_sup,liftCut_sup,sup_eq_right.mpr h,
     sup_eq_right.mpr ((liftCut_mono hs).trans h)])) _
@[simp] theorem dgap_sup (S T:Subobject X):dgap (S⊔T) T=dgap S T:=by simp [dgap]
@[simp] theorem dgap_inf (S T:Subobject X):dgap S (S⊓T)=dgap S T:=by simp [dgap_eq]
lemma dgap_triangle (h:liftCut S≤liftCut T) (h':liftCut T≤liftCut U):
  dgap S U≤dgap S T+dgap T U:=by
 calc
  _≤dgap (S⊔T) U:=dgap_mono (by rw [liftCut_sup,sup_eq_right.mpr h]; exact h')
   le_sup_left le_rfl
  _=dgap S (T⊔U)+dgap T U:=by simp [dgap,sup_assoc]
  _≤_:=add_le_add_left (dgap_mono h le_rfl le_sup_left) _
lemma dgap_push (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  dgap (S.push f) T=dgap S (T.pull f):=
 (sub_eq_sub_iff_add_eq_add.mpr (subdeg_exchange f S T)).trans (dgap_eq ..).symm
lemma dgap_push_mono (f:X ⟶ Y) [Mono f] (S T:Subobject X):
  dgap (S.push f) (T.push f)=dgap S T:=by
 rw [dgap_push,Subobject.pull_push_of_mono]
lemma dgap_pull_epi (f:Y ⟶ X) [Epi f] (S T:Subobject X):
  dgap (S.pull f) (T.pull f)=dgap S T:=by
 rw [← dgap_push,Subobject.push_pull_of_epi]
lemma dgap_le (h:liftCut S≤liftCut T):GapLE S T (dgap S T):=⟨h,le_rfl⟩
lemma gapLE_iff (h:liftCut S≤liftCut T):GapLE S T r ↔ dgap S T≤r:=
 ⟨GapLE.le,GapLE.mk h⟩
lemma gapLE_def:GapLE S T r ↔ liftCut S≤liftCut T∧dgap S T≤r:=
 ⟨fun h => ⟨h.lift,h.le⟩,fun ⟨h₁,h₂⟩ => ⟨h₁,h₂⟩⟩
lemma gapLE_push_iff (f:X ⟶ Y) {T:Subobject Y}:
  GapLE (S.push f) T r ↔ GapLE S (T.pull f) r:=by
 rw [gapLE_def,gapLE_def,dgap_push,liftCut_push,liftCut_pull,pushCut_le_iff]
@[simp] theorem gapLE_zero_iff:GapLE S T 0 ↔ S≤T:=
 ⟨fun h => (dgap_nonpos_iff h.lift).1 h.le,
  fun h => ⟨liftCut_mono h,(dgap_zero h).le⟩⟩
namespace GapLE
lemma of_le (h:S≤T):GapLE S T 0:=gapLE_zero_iff.2 h
lemma refl (S:Subobject X):GapLE S S 0:=of_le le_rfl
lemma mono (h:GapLE S T r) (hs:S'≤S) (ht:T≤T'):GapLE S' T' r:=
 ⟨(liftCut_mono hs).trans (h.lift.trans (liftCut_mono ht)),
  (dgap_mono h.lift hs ht).trans h.le⟩
theorem weaken (h : GapLE S T r) (hs : r ≤ s) : GapLE S T s := ⟨h.lift,h.le.trans hs⟩
lemma trans (h:GapLE S T r) (h':GapLE T U s):GapLE S U (r+s):=
 ⟨h.lift.trans h'.lift,(dgap_triangle h.lift h'.lift).trans (add_le_add h.le h'.le)⟩
lemma nonneg (h:GapLE S T r):0≤r:=(dgap_nonneg h.lift).trans h.le
lemma sup_right (h:GapLE S T r) (U:Subobject X):
  GapLE (S⊔U) (T⊔U) r:=by
 have h':=h.mono le_rfl (le_sup_left (b:=U))
 refine ⟨?_, ?_⟩
 · rw [liftCut_sup,liftCut_sup]; exact sup_le_sup_right h.lift _
 · unfold dgap
   rw [sup_assoc,sup_of_le_right le_sup_right]
   exact h'.le
lemma inf_right (h:GapLE S T r) (U:Subobject X):
  GapLE (S⊓U) (T⊓U) r:=by
 have h':=(h.mono (inf_le_left (b:=U)) le_rfl).le
 refine ⟨?_, ?_⟩
 · rw [liftCut_inf,liftCut_inf]; exact inf_le_inf_right _ h.lift
 · rw [dgap_eq] at h' ⊢
   rw [inf_comm T U, ← inf_assoc,inf_eq_left.mpr inf_le_right]
   exact h'
lemma sup_left (h:GapLE S T r) (U:Subobject X):
  GapLE (U⊔S) (U⊔T) r:=sup_comm S U ▸ sup_comm T U ▸ h.sup_right U
lemma inf_left (h:GapLE S T r) (U:Subobject X):
  GapLE (U⊓S) (U⊓T) r:=inf_comm S U ▸ inf_comm T U ▸ h.inf_right U
lemma sup (h:GapLE S T r) (h':GapLE S' T' s):
  GapLE (S⊔S') (T⊔T') (r+s):=
 (h.sup_right _).trans (h'.sup_left _)
lemma inf (h:GapLE S T r) (h':GapLE S' T' s):
  GapLE (S⊓S') (T⊓T') (r+s):=
 (h.inf_right _).trans (h'.inf_left _)
lemma push (h:GapLE S T r) (f:X ⟶ Y):
  GapLE (S.push f) (T.push f) r:=
 (gapLE_push_iff f).mpr (h.mono le_rfl (Subobject.push_le_iff_le_pull.mp le_rfl))
lemma pull (h:GapLE S T r) (f:Y ⟶ X):
  GapLE (S.pull f) (T.pull f) r:=
 (gapLE_push_iff f).mp (h.mono (Subobject.push_le_iff_le_pull.mpr le_rfl) le_rfl)
end GapLE
lemma le_of_gapLE_eps (h : ∀ ε>0,GapLE S T ε):S≤T:=
 (dgap_nonpos_iff (h _ one_pos).lift).mp
 (le_of_forall_pos_le_add (fun ε hε => by simpa only [zero_add] using (h ε hε).le))
lemma gapLE_push_mono_iff (f:X ⟶ Y) [Mono f]:
  GapLE (S.push f) (T.push f) r ↔ GapLE S T r:=by
 rw [gapLE_push_iff,Subobject.pull_push_of_mono]
lemma dgap_push_le (f:X ⟶ Y) (h:liftCut S≤liftCut T):
  dgap (S.push f) (T.push f)≤dgap S T:=((dgap_le h).push f).le
lemma dgap_pull_le (f:Y ⟶ X) (h:liftCut S≤liftCut T):
  dgap (S.pull f) (T.pull f)≤dgap S T:=((dgap_le h).pull f).le
lemma dgap_bot_right (S:Subobject X):dgap S ⊥=subdeg S:=by simp [dgap]
lemma dgap_proj_sup (S T U:Subobject X):
  dgap (S.push U.proj) (T.push U.proj)=dgap S (T⊔U):=by
 rw [dgap_push,Subobject.pull_push, ← Subobject.pull_bot,
   Subobject.pull_proj_bot,sup_comm U T]
lemma dgap_eq_dirDist [Torsion X] (S T:Subobject X):
  dgap S T=dirDist S T:=(dirDist_eq_size_sup_sub S T).symm
structure DNear (S T:Subobject X) (r:ℝ):Prop where
 fwd:GapLE S T r
 bwd:GapLE T S r
namespace DNear
lemma refl (S:Subobject X):DNear S S 0:=⟨.refl S,.refl S⟩
lemma symm (h:DNear S T r):DNear T S r:=⟨h.bwd,h.fwd⟩
lemma trans (h:DNear S T r) (h':DNear T U s):DNear S U (r+s):=
 ⟨h.fwd.trans h'.fwd,add_comm s r ▸ h'.bwd.trans h.bwd⟩
lemma lift (h:DNear S T r):liftCut S=liftCut T:=le_antisymm h.fwd.lift h.bwd.lift
theorem weaken (h : DNear S T r) (hs : r ≤ s) : DNear S T s :=
 ⟨h.fwd.weaken hs,h.bwd.weaken hs⟩
lemma push (h:DNear S T r) (f:X ⟶ Y):
  DNear (S.push f) (T.push f) r:=⟨h.fwd.push f,h.bwd.push f⟩
lemma pull (h:DNear S T r) (f:Y ⟶ X):
  DNear (S.pull f) (T.pull f) r:=⟨h.fwd.pull f,h.bwd.pull f⟩
lemma inf (h:DNear S T r) (h':DNear S' T' s):
  DNear (S⊓S') (T⊓T') (r+s):=⟨h.fwd.inf h'.fwd,h.bwd.inf h'.bwd⟩
lemma inf_right (h:DNear S T r) (U:Subobject X):
  DNear (S⊓U) (T⊓U) r:=⟨h.fwd.inf_right _,h.bwd.inf_right _⟩
lemma inf_left (h:DNear S T r) (U:Subobject X):
  DNear (U⊓S) (U⊓T) r:=⟨h.fwd.inf_left _,h.bwd.inf_left _⟩
end DNear
namespace Torsion
variable [Torsion X] [Torsion Y]
lemma dirDist_push (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  dirDist (S.push f) T=dirDist S (T.pull f):=by
 rw [← dgap_eq_dirDist, ← dgap_eq_dirDist,dgap_push]
lemma dirDist_push_le (f:X ⟶ Y) (S T:Subobject X):
  dirDist (S.push f) (T.push f)≤dirDist S T:=by
 rw [dirDist_push,Subobject.pull_push]
 exact dirDist_mono le_rfl le_sup_right
lemma dirDist_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  dirDist (S.pull f) (T.pull f)≤dirDist S T:=by
 rw [← dirDist_push,Subobject.push_pull]
 exact dirDist_mono inf_le_right le_rfl
lemma dirDist_push_mono (f:X ⟶ Y) [Mono f] (S T:Subobject X):
  dirDist (S.push f) (T.push f)=dirDist S T:=by
 rw [← dgap_eq_dirDist, ← dgap_eq_dirDist,dgap_push_mono]
lemma dist_push_le (f:X ⟶ Y) (S T:Subobject X):
  dist (S.push f) (T.push f)≤dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add S T]
 exact add_le_add (dirDist_push_le ..) (dirDist_push_le ..)
lemma dirDist_pull_epi (f:X ⟶ Y) [Epi f] (S T:Subobject Y):
  dirDist (S.pull f) (T.pull f)=dirDist S T:=by
 rw [← dgap_eq_dirDist, ← dgap_eq_dirDist,dgap_pull_epi]
lemma dist_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  dist (S.pull f) (T.pull f)≤dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add S T]
 exact add_le_add (dirDist_pull_le ..) (dirDist_pull_le ..)
lemma lipschitz_push (f:X ⟶ Y):LipschitzWith 1 (Subobject.push f):=
 .of_dist_le_mul fun S T => by simpa using dist_push_le f S T
lemma continuous_push (f:X ⟶ Y):Continuous (Subobject.push f):=
 (lipschitz_push f).continuous
lemma isometry_pull (f:X ⟶ Y) [Epi f]:Isometry (Subobject.pull f):=
 .of_dist_eq fun S T => by rw [dist_eq_dirDist_add,dirDist_pull_epi,
  dirDist_pull_epi, ← dist_eq_dirDist_add]
end Torsion
end CurveBSD.BSD.P2.H
end
end
section
section
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.H
open SharedCat MeasureTheory CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
variable {A:Arith} {X:A.C}
def chi (X:A.C) (b:ℝ):=deg X+b*mass X
def cutChi (P:Cut X) (b:ℝ):=cutDeg P+b*size P
def betweenH (L U:Cut X) (b:ℝ):ℝ:=
 sSup {v | ∃ P:Cut X,Rational P∧L≤P∧P≤U∧v=cutChi P b}
def Hcut (P:Cut X) (b:ℝ):ℝ:=
 betweenH ⊥ P b
def H0 (X:A.C) (b:ℝ):ℝ:=
 Hcut (⊤:Cut X) b
def H1 (X:A.C) (b:ℝ):ℝ:=
 H0 X b-chi X b
def betweenGE (L U:Cut X) (s:ℝ):Cut X:=
 sSup {P:Cut X | Rational P∧L≤P∧P≤U∧cutChi P (-s)=betweenH L U (-s)}
def betweenGT (L U:Cut X) (s:ℝ):Cut X:=
 sInf {P:Cut X | Rational P∧L≤P∧P≤U∧cutChi P (-s)=betweenH L U (-s)}
def geCut (X:A.C) (s:ℝ):Cut X:=betweenGE ⊥ ⊤ s
def gtCut (X:A.C) (s:ℝ):Cut X:=betweenGT ⊥ ⊤ s
def geSub (X:A.C) (s:ℝ):=sat (geCut X s)
def gtSub (X:A.C) (s:ℝ):=sat (gtCut X s)
def SlopesGE (X:A.C) (s:ℝ):Prop:=H1 X (-s)=0
def SlopesLE (X:A.C) (s:ℝ):Prop:=H0 X (-s)=0
def SlopesGT (X:A.C) (s:ℝ):Prop:=gtSub X s=⊤
def SlopesLT (X:A.C) (s:ℝ):Prop:=geSub X s=⊥
structure Semistable (X:A.C) (s:ℝ):Prop where
 le:SlopesLE X s
 ge:SlopesGE X s
open scoped Classical
def sigma (X:A.C):Measure ℝ:=
 if h : ∃ μ:Measure ℝ,IsFiniteMeasure μ ∧
   ∀ s:ℝ,μ.real (Set.Ici s)=size (geCut X s)
 then h.choose else 0
instance (X:A.C):IsFiniteMeasure (sigma X):=by
 unfold sigma
 split
 · rename_i h
   exact h.choose_spec.1
 infer_instance
class TensorSlope (A:Arith):Prop where
 sigma_tensor (X Y:A.C) [Bundle X] [Bundle Y]:
  sigma (X ⊗ Y)=sigma X∗sigma Y
export TensorSlope (sigma_tensor)
end CurveBSD.BSD.P2.H
end
end
end
noncomputable section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace SmoothIntegral
open Polynomial in
lemma integral_idempotent [Algebra R S] {x:S} (h:IsIdempotentElem x):
  IsIntegral R x:=
 ⟨X*(X-C 1),monic_X.mul (monic_X_sub_C _),by simp [mul_sub,h.eq]⟩
open PrimeSpectrum in
lemma field_of_normalization [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
  [IsReduced S] [IsArtinianRing S]
  (inj:Function.Injective (algebraMap R S))
  (sur : ∀ x:S,IsIntegral R x → ∃ a,algebraMap R S a=x):
  IsField S:=by
 have:Nontrivial R:=nonempty_iff_nontrivial.mp inferInstance
 have:Nontrivial S:=inj.nontrivial
 rw [← subsingleton_iff_isField_of_isReduced]
 constructor
 intro p q
 obtain ⟨e,id,h⟩:=PrimeSpectrum.isClopen_iff.mp (isClopen_discrete {q})
 obtain ⟨a,rfl⟩:=sur _ (integral_idempotent id)
 have ia:IsIdempotentElem a:=inj (by rw [map_mul]; exact id)
 have ha:IsClopen (basicOpen a:Set _):=PrimeSpectrum.isClopen_iff.mpr ⟨a,ia,rfl⟩
 have hp (r:PrimeSpectrum S):comap (algebraMap R S) r∈basicOpen a ↔ r=q:=by
  rw [← Set.mem_singleton_iff,h]; rfl
 exact (hp p).mp (show comap (algebraMap R S) p∈(basicOpen a:Set (PrimeSpectrum R)) by
  rw [ha.eq_univ ⟨_,(hp q).mpr rfl⟩]; trivial)
open scoped TensorProduct
section
variable [Algebra R S] (K:Type) [Field K] [Algebra R K] [IsFractionRing R K]
lemma generic_inj [Module.Flat R S]:
  Function.Injective (algebraMap S (S ⊗[R] K)):=by
 convert! (Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap R K)
  (IsFractionRing.injective R K)).comp (TensorProduct.rid R S).symm.injective using 1
 ext x
 simp [Algebra.TensorProduct.algebraMap_apply]
lemma generic_normal [IsIntegrallyClosed R] [Algebra.Smooth R S]
  (x:S ⊗[R] K) (h:IsIntegral S x):
  ∃ a,algebraMap S (S ⊗[R] K) a=x:=by
 obtain ⟨z,hz⟩:=TensorProduct.toIntegralClosure_bijective_of_smooth (R:=R)
  (S:=S) (B:=K) |>.2 ⟨x,h⟩
 rw [show x=(TensorProduct.toIntegralClosure R S K z).val from congrArg Subtype.val hz.symm]
 clear hz
 induction z with
 | add z w hz hw =>
   obtain ⟨a,ha⟩:=hz
   obtain ⟨b,hb⟩:=hw
   exact ⟨a+b,by rw [map_add,map_add,ha,hb]; rfl⟩
 | tmul a b =>
   obtain ⟨r,hr⟩:=IsIntegrallyClosed.isIntegral_iff.mp b.2
   refine ⟨r•a,?_⟩
   change (r•a) ⊗ₜ[R] 1=a ⊗ₜ[R] b.val
   rw [TensorProduct.smul_tmul,Algebra.smul_def,mul_one,hr]
lemma generic_field [IsIntegrallyClosed R] [ConnectedSpace (PrimeSpectrum S)] [Algebra.Etale R S]:
  IsField (S ⊗[R] K):=by
 let:Algebra K (S ⊗[R] K):=Algebra.TensorProduct.rightAlgebra
 have:Algebra.Etale K (S ⊗[R] K):=
  Algebra.Etale.of_equiv (A:=K ⊗[R] S)
   { (Algebra.TensorProduct.comm R K S).toRingEquiv with commutes':=fun _ => rfl }
 have:=Algebra.FormallyUnramified.isReduced_of_field K (S ⊗[R] K)
 have:=Algebra.FormallyUnramified.finite_of_free K (S ⊗[R] K)
 have:=IsArtinianRing.of_finite K (S ⊗[R] K)
 exact field_of_normalization (generic_inj K) (generic_normal K)
end
lemma normal_sub [Algebra R S] (hf:IsField S) (inj:Function.Injective (algebraMap R S))
  (sur : ∀ x:S,IsIntegral R x → ∃ a,algebraMap R S a=x):
  IsDomain R∧IsIntegrallyClosed R:=by
 let:=hf.toField
 have:IsDomain R:=inj.isDomain _
 let f:FractionRing R →ₐ[R] S:=
  IsFractionRing.liftAlgHom (g:=Algebra.ofId R S) inj
 refine ⟨this,(isIntegrallyClosed_iff (FractionRing R)).mpr ?_⟩
 intro x h
 obtain ⟨a,ha⟩:=sur _ (h.map f)
 exact ⟨a,f.injective ((f.commutes a).trans ha)⟩
lemma etale_normal (R S:Type) [CommRing R] [CommRing S] [Algebra R S]
  [IsDomain R] [IsIntegrallyClosed R] [Algebra.Etale R S] [ConnectedSpace (PrimeSpectrum S)]:
  IsDomain S∧IsIntegrallyClosed S:=
 normal_sub (generic_field (R:=R) (FractionRing R)) (generic_inj _) (generic_normal _)
open TopologicalSpace Set in
lemma clopen_component {X:Type*} [TopologicalSpace X] [NoetherianSpace X] (x:X):
  IsClopen (connectedComponent x):=by
 let F:={s∈irreducibleComponents X | s⊆(connectedComponent x)ᶜ}
 have hF:F.Finite:=NoetherianSpace.finite_irreducibleComponents.sep _
 have h:(connectedComponent x)ᶜ = ⋃ s∈F,s:=by
  refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset (fun _ h => h.2))
  obtain ⟨s,hs,hys⟩:y ∈ ⋃₀ irreducibleComponents X:=by
   rw [sUnion_irreducibleComponents]; trivial
  refine mem_biUnion (show s∈F from ⟨hs,?_⟩) hys
  intro z hz hzx
  apply hy
  rw [connectedComponent_eq hzx]
  exact hs.1.2.isPreconnected.subset_connectedComponent hz hys
 refine ⟨isClosed_connectedComponent,isClosed_compl_iff.mp ?_⟩
 rw [h]
 exact hF.isClosed_biUnion (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
open PrimeSpectrum in
lemma exists_connected_away [IsNoetherianRing R] (x:PrimeSpectrum R):
  ∃ r:R,x∈basicOpen r∧ConnectedSpace (PrimeSpectrum (Localization.Away r)):=by
 obtain ⟨r,-,e⟩:=PrimeSpectrum.isClopen_iff.mp (clopen_component x)
 refine ⟨r,(show x∈(basicOpen r:Set (PrimeSpectrum R)) from
  e ▸ mem_connectedComponent), ?_⟩
 have h:Topology.IsEmbedding (comap (algebraMap R (Localization.Away r))):=
  (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).isOpenEmbedding.isEmbedding
 rw [h.toHomeomorph.connectedSpace_iff, ← isConnected_iff_connectedSpace,
  localization_away_comap_range _ r, ← e]
 exact isConnected_connectedComponent
def NormalChart {X:Scheme.{0}} (x:X):Prop:=
 ∃ (A:Type) (_:CommRing A) (i:Spec (.of A) ⟶ X),
  IsOpenImmersion i∧x∈Set.range i∧IsDomain A∧IsIntegrallyClosed A
lemma NormalChart.of_open {X Y:Scheme.{0}} (i:X ⟶ Y) [IsOpenImmersion i] {x:X}
  (hx:NormalChart x):NormalChart (i x):=by
 obtain ⟨_,_,j,_,⟨p,rfl⟩,h⟩:=hx
 exact ⟨_,_,j ≫ i,inferInstance,⟨p,rfl⟩,h⟩
lemma etale_chart (R:Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Algebra R S] [Algebra.Etale R S] [IsNoetherianRing S] (x:Spec (.of S)):
  NormalChart x:=by
 obtain ⟨s,hx,_⟩:=exists_connected_away (R:=S) x
 exact ⟨Localization.Away s,_,Spec.map (CommRingCat.ofHom (algebraMap S _)),inferInstance,
  (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).symm ▸ hx,
  etale_normal R _⟩
variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
lemma spec_chart [Algebra R S] [Algebra.Smooth R S] (x:Spec (.of S)):
  NormalChart x:=by
 have:IsNoetherianRing S:=Algebra.FiniteType.isNoetherianRing R S
 obtain ⟨s,hx,n,_,_,_⟩:=Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
  (R:=R) (S:=S) (p:=(show PrimeSpectrum S from x).asIdeal)
 obtain ⟨y,rfl⟩:x∈Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))):=
  (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).symm ▸ hx
 apply NormalChart.of_open
 exact etale_chart (MvPolynomial (Fin n) R) y
lemma spec_chart' {A:CommRingCat.{0}} (f:Spec A ⟶ Spec (.of R)) (h:Smooth f) (x:Spec A):
  NormalChart x:=by
 obtain ⟨a,rfl⟩:=Spec.map_surjective f
 have h:=(HasRingHomProperty.Spec_iff (P := @Smooth) (φ:=a)).mp inferInstance
 algebraize [a.hom]
 exact spec_chart (R:=R) x
variable {X:Scheme.{0}}
lemma normalChart (f:X ⟶ Spec (.of R)) [Smooth f] (x:X):NormalChart x:=by
 obtain ⟨i,y,rfl⟩:=X.affineCover.exists_eq x
 have h:Smooth (X.affineCover.f i ≫ f):=by infer_instance
 exact .of_open _ (spec_chart' (X.affineCover.f i ≫ f) h y)
open Set in
lemma irr_local {Z:Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
  (h : ∀ x:Z, ∃ v,x∈v∧IsOpen v∧IsPreirreducible v):
  PreirreducibleSpace Z:=by
 have dense (u:Set Z) (hu:IsOpen u) (hn:u.Nonempty):closure u=univ:=by
  refine IsClopen.eq_univ ⟨isClosed_closure,isOpen_iff_forall_mem_open.mpr ?_⟩
   (hn.mono subset_closure)
  intro x hx
  obtain ⟨v,hxv,hv,hvv⟩:=h x
  refine ⟨v, ?_,hv,hxv⟩
  intro y hy
  rw [mem_closure_iff]
  intro w hw hyw
  obtain ⟨z,-,hz⟩:=hvv w u hw hu ⟨y,hy,hyw⟩ (mem_closure_iff.mp hx v hv hxv)
  exact ⟨z,hz⟩
 constructor
 rintro u v hu hv ⟨x,-,hx⟩ ⟨y,-,hy⟩
 obtain ⟨z,hz⟩:=mem_closure_iff.mp (show x∈closure v by rw [dense v hv ⟨y,hy⟩]; trivial)
  u hu hx
 exact ⟨z,trivial,hz⟩
variable (f:X ⟶ Spec (.of R)) [Smooth f]
include f
lemma irr [PreconnectedSpace X]:PreirreducibleSpace X:=by
 refine irr_local (fun x => ?_)
 obtain ⟨A,_,i,_,hx,hA,-⟩:=normalChart f x
 have:AlgebraicGeometry.IsIntegral (Spec (.of A)):=(affine_isIntegral_iff _).mpr hA
 exact ⟨_,hx,i.isOpenEmbedding.isOpen_range,Set.image_univ ▸
  PreirreducibleSpace.isPreirreducible_univ.image i i.continuous.continuousOn⟩
lemma normal_stalk (x:X):
  IsDomain (X.presheaf.stalk x)∧IsIntegrallyClosed (X.presheaf.stalk x):=by
 obtain ⟨A,_,i,_,⟨p,rfl⟩,_,_⟩:=normalChart f x
 let e:X.presheaf.stalk (i p) ≃+* Localization.AtPrime (show PrimeSpectrum A from p).asIdeal:=
  (asIso (i.stalkMap p) ≪≫ Spec.stalkIso _ p).commRingCatIsoToRingEquiv
 have:=isIntegrallyClosed_of_isLocalization
  (Localization.AtPrime (show PrimeSpectrum A from p).asIdeal) _
  (show PrimeSpectrum A from p).asIdeal.primeCompl_le_nonZeroDivisors
 exact ⟨e.injective.isDomain _, .of_equiv e.symm⟩
lemma reduced:AlgebraicGeometry.IsReduced X:=
 letI (x:X):=(normal_stalk f x).1
 isReduced_of_isReduced_stalk X
lemma integral [ConnectedSpace X]:AlgebraicGeometry.IsIntegral X:=
 letI:=reduced f
 letI:=irr f
 letI:IrreducibleSpace X:=⟨inferInstance⟩
 isIntegral_of_irreducibleSpace_of_isReduced X
end SmoothIntegral
namespace SmoothIntegral
lemma geomIntegral {X Y:Scheme.{0}} (f:X ⟶ Y) [Smooth f] [GeometricallyConnected f]:
  GeometricallyIntegral f:=by
 constructor
 intro K _ y W fst snd h
 have:ConnectedSpace W:=GeometricallyConnected.geometrically_connectedSpace _ _ _ h
 have:Smooth snd:=MorphismProperty.of_isPullback h inferInstance
 exact integral snd
lemma geomReduced {X Y:Scheme.{0}} (f:X ⟶ Y) [Smooth f]:GeometricallyReduced f:=by
 constructor
 refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_
 intro K _ y
 exact reduced (pullback.snd f y)
end SmoothIntegral
namespace GS
lemma integral_of_smooth_conn [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  (G:GS R) [G.IsSmooth] [G.GeomConnected]:
  AlgebraicGeometry.IsIntegral G.scheme.left:=
 letI:=GeometricallyConnected.connectedSpace G.scheme.hom G.scheme.hom.isOpenMap
 SmoothIntegral.integral G.scheme.hom
lemma isAV_of_proper {K:Type} [Field K] (G:GS K) [G.IsSmooth] [G.GeomConnected]
  [IsProper G.scheme.hom]:G.IsAV:=
 ⟨G.model,(inferInstanceAs (Smooth G.scheme.hom)),
  (inferInstanceAs (IsProper G.scheme.hom)),SmoothIntegral.geomIntegral G.scheme.hom⟩
end GS
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.P1
open Set Complex
private lemma norm_aux (p q:ℕ) (c:ℝ) (z:ℂ) (M:ℝ)
  (h₁ : ‖logDeriv Gammaℝ z‖ ≤ M) (h₂ : ‖logDeriv Gammaℝ (z+1)‖ ≤ M):
  ‖archLD p q c z‖ ≤ |c| / 2+(p+(q:ℝ))*M:=by
 rw [archLD,add_assoc,add_mul]
 refine (norm_add_le ..).trans (add_le_add (by simp) ((norm_add_le ..).trans ?_))
 simp
 gcongr
lemma const_le_log (B:ℝ) (hB:0≤B):
  ∃ C:ℝ,0<C ∧ ∀ y:ℝ,B≤C*Real.log (2 + |y|):=by
 have h2:0<Real.log 2:=Real.log_pos (by norm_num)
 refine ⟨(B+1)/Real.log 2,by positivity,fun y => ?_⟩
 calc
  B≤(B+1)/Real.log 2*Real.log 2:=by rw [div_mul_cancel₀ _ h2.ne']; linarith
  _≤_:=mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by simp)) (by positivity)
lemma archLD_strip (p q:ℕ) (c:ℝ):
  ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Icc (1/2) 2 →
   ‖archLD p q c z‖ ≤ C*Real.log (2+|z.im|):=by
 obtain ⟨C,hC,H⟩:=norm_logDeriv_Gammaℝ_le (1/2) 3 (by norm_num)
 obtain ⟨D,hD,H'⟩:=const_le_log (|c| / 2) (by positivity)
 refine ⟨D+(p+(q:ℝ))*C,by positivity, ?_⟩
 rintro z ⟨hl,hu⟩
 rw [add_mul,mul_assoc]
 apply le_trans _ (add_le_add (H' _) le_rfl)
 apply norm_aux
 · exact H z ⟨hl,by linarith⟩
 · simpa using H (z+1) (by simp; constructor <;> linarith)
lemma archLD_lower:
  ∃ C:ℝ,0<C ∧ ∀ (p q:ℕ) (c v:ℝ),
   c/2+(p+(q:ℝ))*(Real.log (2+|v|)/2-C)≤(archLD p q c (center v)).re:=by
 obtain ⟨C,hC,H⟩:=norm_logDeriv_Gammaℝ_sub_le (1/2) 2 (by norm_num)
 refine ⟨C,hC,fun p q c v => ?_⟩
 have h (z:ℂ) (hz:z.re∈Icc (1/2) 2) (hi:z.im=v):
   Real.log (2+|v|)/2-C≤(logDeriv Gammaℝ z).re:=by
  have h:=(abs_le.mp ((abs_re_le_norm _).trans (H z hz))).1
  simp [hi] at h
  linarith
 simp [archLD,add_mul,add_assoc]
 gcongr <;> apply h <;> norm_num
end P1
namespace Common
lemma exists_artinLift {K:Type} [Field K] [NumberField K] [Places K]
  (χ:GalAbs K →* Multiplicative (AddCircle (1:ℚ)))
  (hχ:IsOpen (χ.ker:Set (GalAbs K))):
  Nonempty (ArtinLift χ):=by
 exact Br.Char.artinLift ⟨χ,hχ⟩
end CurveBSD.BSD.Common
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Kakutani
open Set Function Filter Topology
variable {E:Type*} [CostSpace E] {h:E}
structure Tree (h:E) where
 base:E
 nonneg:0≤base
 le:base≤h
 e:ℕ → E
 perp : ∀ i,Perp (e i) (h-e i)
abbrev Ω:=ℕ → Bool
variable (T:Tree h)
namespace Tree
def branch (b:Bool):Tree h where
 base:=T.base⊓(if b then T.e 0 else h-T.e 0)
 nonneg:=le_inf T.nonneg (by split; exact (T.perp 0).left; exact (T.perp 0).right)
 le:=inf_le_left.trans T.le
 e i:=T.e (i+1)
 perp i:=T.perp (i+1)
lemma siblings:Perp (T.branch true).base (T.branch false).base:=
 ((T.perp 0).symm.mono (T.branch true).nonneg inf_le_right).symm.mono
  (T.branch false).nonneg inf_le_right
lemma split:(T.branch true).base+(T.branch false).base=T.base:=by
 rw [← T.siblings.join]
 change (T.base⊓T.e 0)⊔(T.base⊓(h-T.e 0))=_
 rw [← inf_sup_left,(T.perp 0).join,add_sub_cancel,inf_eq_left.mpr T.le]
def cons (b:Bool) (ω:Ω):Ω
 | 0 => b
 | i+1 => ω i
def shift (b:Bool):(Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
 toFun f:=f∘cons b
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def eval (T:Tree h):ℕ → (Ω → ℝ) →ₗ[ℝ] E
 | 0 =>
   { toFun:=fun f => (f (fun _ => false))•T.base
     map_add':=fun _ _ => add_smul ..
     map_smul':=fun r f => mul_smul r (f _) T.base }
 | n+1 =>
   ((T.branch true).eval n).comp (shift true) +
   ((T.branch false).eval n).comp (shift false)
lemma eval_zero (f):T.eval 0 f=(f (fun _ => false))•T.base:=by rw [eval]; rfl
lemma eval_step (n:ℕ) (f):T.eval (n+1) f =
  (T.branch true).eval n (f∘cons true)+(T.branch false).eval n (f∘cons false):=by
 rw [eval]; rfl
lemma constant (r:ℝ) (n:ℕ):T.eval n (fun _ => r)=r•T.base:=by
 induction n generalizing T with
 | zero => rw [eval_zero]
 | succ n ih =>
   rw [eval_step]
   simp only [Function.comp_def,ih, ← smul_add,split]
lemma mono (n:ℕ):Monotone (T.eval n):=by
 induction n generalizing T with
 | zero =>
   intro f g hfg
   rw [eval_zero,eval_zero]
   exact smul_le_smul_of_nonneg_right (hfg _) T.nonneg
 | succ n ih =>
   intro f g hfg
   rw [eval_step,eval_step]
   exact add_le_add (ih _ (fun _ => hfg _)) (ih _ (fun _ => hfg _))
lemma perp_eval {x:E} (p:Perp x T.base) {f:Ω → ℝ} (hf : ∀ ω,0≤f ω) (n:ℕ):
  Perp x (T.eval n f):=by
 induction n generalizing T f with
 | zero => rw [eval_zero]; exact p.smul (hf _)
 | succ n ih =>
   rw [eval_step]
   apply Perp.add
   · exact ih _ (p.mono (T.branch true).nonneg inf_le_left) (fun _ => hf _)
   · exact ih _ (p.mono (T.branch false).nonneg inf_le_left) (fun _ => hf _)
lemma disjoint (n:ℕ) (f g:Ω → ℝ) (p : ∀ ω,f ω⊓g ω=0):
  Perp (T.eval n f) (T.eval n g):=by
 have hf (ω):0≤f ω:=(p ω) ▸ inf_le_left
 have hg (ω):0≤g ω:=(p ω) ▸ inf_le_right
 induction n generalizing T f g with
 | zero =>
   rw [eval_zero,eval_zero]
   have hp:=p (fun _ => false)
   rcases le_total (f (fun _ => false)) (g _) with h | h
   · rw [inf_eq_left.mpr h] at hp
     rw [hp,zero_smul]
     exact (Perp.zero (smul_nonneg (hg _) T.nonneg)).symm
   · rw [inf_eq_right.mpr h] at hp
     rw [hp,zero_smul]
     exact Perp.zero (smul_nonneg (hf _) T.nonneg)
 | succ n ih =>
   rw [eval_step,eval_step]
   apply Perp.symm
   apply Perp.add <;> apply Perp.symm <;> apply Perp.add
   · exact ih _ _ _ (fun _ => p _) (fun _ => hf _) (fun _ => hg _)
   · exact perp_eval _ (perp_eval _ T.siblings.symm (fun _ => hf _) n).symm (fun _ => hg _) n
   · exact perp_eval _ (perp_eval _ T.siblings (fun _ => hf _) n).symm (fun _ => hg _) n
   · exact ih _ _ _ (fun _ => p _) (fun _ => hf _) (fun _ => hg _)
lemma positivePart (n:ℕ) (f:Ω → ℝ):T.eval n f⁺ = (T.eval n f)⁺ := by
 have p:=T.disjoint n f⁺ f⁻ (fun ω => posPart_inf_negPart_eq_zero (f ω))
 unfold Perp at p
 rwa [inf_eq_sub_posPart_sub,sub_eq_zero, ← map_sub,posPart_sub_negPart] at p
def bit (i:ℕ):C(Ω,ℝ) where
 toFun ω:=if ω i then 1 else 0
 continuous_toFun:=(continuous_of_discreteTopology (f:=fun b:Bool => if b then 1 else 0)).comp
  (continuous_apply i)
lemma eval_bit (n i:ℕ) (hi:i<n):
  T.eval n (bit i)=T.e i⊓T.base:=by
 induction n generalizing T i with
 | zero => omega
 | succ n ih =>
   rw [eval_step]
   cases i with
   | zero =>
     change (T.branch true).eval n (fun _ => 1)+(T.branch false).eval n (fun _ => 0)=_
     rw [constant,constant,zero_smul,add_zero,one_smul,inf_comm]
     rfl
   | succ i =>
     change (T.branch true).eval n (bit i)+(T.branch false).eval n (bit i)=_
     rw [ih _ _ (by omega),ih _ _ (by omega)]
     have next (b):(T.branch b).e i=T.e (i+1):=rfl
     rw [next,next]
     have p:=T.siblings
     have left (b:Bool):=le_inf (T.perp (i+1)).left (T.branch b).nonneg
     rw [← ((p.symm.mono (left _) inf_le_right).symm.mono (left _) inf_le_right).join,
      ← inf_sup_left,p.join,split]
lemma refinement (n m : ℕ) (hn : n ≤ m) (f : Ω → ℝ) (ε : ℝ)
  (hf : ∀ x y:Ω,(∀ i<n,x i=y i) → |f x-f y| ≤ ε):
  |T.eval m f-T.eval n f| ≤ ε•T.base:=by
 induction n generalizing T m f with
 | zero =>
   rw [eval_zero, ← T.constant _ m, ← map_sub, ← T.constant ε m,abs, ← map_neg]
   apply sup_le
   · exact T.mono _ (fun _ => le_trans (le_abs_self _) (hf _ _ (by simp)))
   · exact T.mono _ (fun _ => le_trans (neg_le_abs _) (hf _ _ (by simp)))
 | succ n ih =>
   cases m with
   | zero => omega
   | succ m =>
     have step (b:Bool) : ∀ x y:Ω,(∀ i<n,x i=y i) →
       |(f∘cons b) x-(f∘cons b) y| ≤ ε:=fun x y hxy => hf _ _ (by
        rintro (_|i) hi; · rfl
        exact hxy i (by omega))
     rw [eval_step,eval_step,add_sub_add_comm, ← T.split,smul_add]
     exact (abs_add_le _ _).trans (add_le_add
      (ih _ m (by omega) _ (step _)) (ih _ m (by omega) _ (step _)))
lemma cauchy (f:C(Ω,ℝ)):CauchySeq fun n => T.eval n f:=by
 rw [Metric.cauchySeq_iff']
 intro δ hδ
 let ε:=δ/(‖T.base‖ + 1)
 have hε:0<ε:=by unfold ε; positivity
 let:MetricSpace Ω:=PiNat.metricSpace
 let:UniformSpace Ω:=(inferInstance:MetricSpace Ω).toUniformSpace
 obtain ⟨r,hr,hu⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hr (by norm_num:(1/2:ℝ)<1)
 refine ⟨n,fun m hm => ?_⟩
 have hb:=T.refinement n m hm f ε (fun x y hxy =>
  (hu ((PiNat.mem_cylinder_iff_dist_le.mp hxy).trans_lt hn)).le)
 rw [dist_eq_norm]
 refine (norm_le_norm_of_abs_le_abs (hb.trans (le_abs_self _))).trans_lt ?_
 rw [norm_smul,Real.norm_of_nonneg hε.le]
 dsimp [ε]
 field_simp
 linarith
def value (f:C(Ω,ℝ)):E:=(cauchySeq_tendsto_of_complete (T.cauchy f)).choose
lemma limit (f:C(Ω,ℝ)):Tendsto (fun n => T.eval n f) atTop (𝓝 (T.value f)):=
 (cauchySeq_tendsto_of_complete (T.cauchy f)).choose_spec
def encode:C(Ω,ℝ) →ₗ[ℝ] E where
 toFun:=T.value
 map_add' _ _:=tendsto_nhds_unique_of_eventuallyEq (T.limit _) ((T.limit _).add (T.limit _))
  (Eventually.of_forall fun n => map_add (T.eval n) _ _)
 map_smul' r _:=tendsto_nhds_unique_of_eventuallyEq (T.limit _) ((T.limit _).const_smul r)
  (Eventually.of_forall fun n => map_smul (T.eval n) _ _)
lemma encode_posPart (f:C(Ω,ℝ)):T.encode f⁺ = (T.encode f)⁺ :=
 tendsto_nhds_unique_of_eventuallyEq (T.limit _) ((T.limit f).sup_nhds tendsto_const_nhds)
  (Eventually.of_forall fun n => T.positivePart n f)
lemma encode_one:T.encode 1=T.base:=
 tendsto_nhds_unique_of_eventuallyEq (T.limit _) tendsto_const_nhds
  (Eventually.of_forall fun n => (T.constant 1 n).trans (one_smul ..))
lemma encode_bit (i:ℕ):T.encode (bit i)=T.e i⊓T.base:=
 tendsto_nhds_unique_of_eventuallyEq (T.limit _) tendsto_const_nhds
  ((eventually_gt_atTop i).mono fun n hn => T.eval_bit n i hn)
end Tree
end CurveBSD.BSD.P2.Wild.Kakutani
end
namespace CurveBSD.BSD.P2.Wild.Kakutani
open MeasureTheory Topology
open scoped CompactlySupported
variable {E:Type*} [CostSpace E]
namespace Tree
variable {h:E} (T:Tree h)
private def functional:C_c(Ω,ℝ) →ₚ[ℝ] ℝ:=
 let embedFn:C_c(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ):=
  ⟨⟨fun f => f.toContinuousMap,fun _ _ => rfl⟩,fun _ _ => rfl⟩
 .mk₀ (cost.toLinearMap.comp (T.encode.comp embedFn)) (fun f hf => by
  change 0≤cost (T.encode (embedFn f))
  rw [← posPart_eq_self.mpr (show 0≤embedFn f from hf),encode_posPart]
  exact cost_nonneg (posPart_nonneg _))
private def prob:Measure Ω:=RealRMK.rieszMeasure T.functional
private lemma integral_prob (f:C(Ω,ℝ)) : ∫ ω,f ω ∂T.prob=cost (T.encode f):=
 RealRMK.integral_rieszMeasure T.functional ⟨f,HasCompactSupport.of_compactSpace _⟩
private local instance:IsFiniteMeasure T.prob:=by unfold prob; infer_instance
private lemma probability (hc:cost T.base=1):IsProbabilityMeasure T.prob:=by
 constructor
 have eq:=T.integral_prob 1
 rw [encode_one,hc] at eq
 have eq':T.prob.real Set.univ=1:=by simpa using eq
 simpa using congrArg ENNReal.ofReal eq'
private def approx:C(Ω,ℝ) →ₗ[ℝ] Lp ℝ 1 T.prob:=(ContinuousMap.toLp 1 T.prob ℝ).toLinearMap
private lemma dense:DenseRange T.approx:=ContinuousMap.toLp_denseRange ℝ _ ℝ ENNReal.one_ne_top
private lemma ae (f:C(Ω,ℝ)):(T.approx f:Ω → ℝ) =ᵐ[T.prob] f:=
 ContinuousMap.coeFn_toLp _ _
private lemma norm_encode (f:C(Ω,ℝ)) : ‖T.encode f‖ = ‖T.approx f‖ := by
 have e:T.encode |f| = |T.encode f| := by
  rw [← posPart_add_negPart f, ← posPart_neg,map_add,encode_posPart,
   encode_posPart,map_neg,posPart_neg,posPart_add_negPart]
 rw [← norm_abs_eq_norm,norm_eq_cost (abs_nonneg _), ← e,
  ← integral_prob,L1.norm_eq_integral_norm]
 apply integral_congr_ae
 filter_upwards [T.ae f] with ω hω
 rw [hω]
 rfl
private def decode:Lp ℝ 1 T.prob →L[ℝ] E:=LinearMap.extendOfNorm T.encode T.approx
private lemma decode_approx (f:C(Ω,ℝ)):T.decode (T.approx f)=T.encode f:=
 LinearMap.extendOfNorm_eq T.dense ⟨1,by simp [T.norm_encode]⟩ _
private lemma cost_decode (f:Lp ℝ 1 T.prob):cost (T.decode f) = ∫ ω,f ω ∂T.prob:=by
 refine T.dense.induction_on f (isClosed_eq (by fun_prop) continuous_integral) ?_
 intro g
 rw [decode_approx, ← integral_prob]
 exact integral_congr_ae (T.ae g).symm
private lemma norm_decode (f:Lp ℝ 1 T.prob) : ‖T.decode f‖ = ‖f‖ :=
 T.dense.induction_on f (isClosed_eq (by fun_prop) continuous_norm)
  (by simp [decode_approx,norm_encode])
private lemma positive_decode (f:Lp ℝ 1 T.prob):T.decode f⁺ = (T.decode f)⁺ := by
 refine T.dense.induction_on f (isClosed_eq ?_ ?_) ?_
 · exact T.decode.continuous.comp (continuous_id.sup continuous_const)
 · exact T.decode.continuous.sup continuous_const
 intro g
 have e:T.approx g⁺ = (T.approx g)⁺ := by
  apply Lp.ext
  refine (T.ae g⁺).trans ?_
  refine (Lp.coeFn_sup _ _).trans ?_ |>.symm
  filter_upwards [T.ae g,Lp.coeFn_zero ℝ 1 T.prob] with ω hg h0
  rw [Pi.sup_apply,hg,h0]
  rfl
 rw [← e,decode_approx,decode_approx,encode_posPart]
private def isometry:Lp ℝ 1 T.prob →ₗᵢ[ℝ] E where
 __:=T.decode.toLinearMap
 norm_map':=T.norm_decode
end Tree
lemma representation {x:ℕ → E} (hx : ∀ i,0≤x i) (hne : ∃ i,x i≠0):
  ∃ (μ:Measure Ω) (read:Lp ℝ 1 μ →ₗᵢ[ℝ] E),
   IsProbabilityMeasure μ ∧
   (∀ f,cost (read f) = ∫ ω,f ω ∂μ) ∧
   (∀ f,read f⁺ = (read f)⁺) ∧
   (∀ i,x i∈Set.range read):=by
 obtain ⟨h,e,hh,hc,hp,gen⟩:=freudenthal hx hne
 let T:Tree h:=⟨h,hh,le_rfl,e,hp⟩
 refine ⟨T.prob,T.isometry,T.probability hc,T.cost_decode,T.positive_decode,
  gen (LinearMap.range T.isometry.toLinearMap)
   T.isometry.isometry.isClosedEmbedding.isClosed_range ?_⟩
 intro i
 refine ⟨T.approx (Tree.bit i), ?_⟩
 change T.decode _=_
 rw [T.decode_approx,T.encode_bit]
 exact inf_eq_left.mpr (sub_nonneg.mp (hp i).right)
end CurveBSD.BSD.P2.Wild.Kakutani
end
namespace CurveBSD
open scoped ComplexConjugate
namespace BSD.Common.ArtinRep
variable {K:Type} [Field K] [NumberField K] [Places K]
 {ι:Type} [Fintype ι] {s:ℂ}
lemma euler_tr (A:ArtinRep K) (v:FPlace K) (n:ℕ):
  A.euler.tr v n=(inertiaRep A.ρ v.inertia).character ((v.frob false)^n):=by
 rw [Euler.tr_eq_trace (show A.euler v=_ from frobPoly_eq ..),Representation.character,
  map_pow (inertiaRep A.ρ v.inertia)]
 rfl
lemma Combo.euler_tr {A:ArtinRep K} {B:ι → ArtinRep K} {c:ι → ℤ}
  (h:Combo A B c) (v:FPlace K) (n:ℕ):
  A.euler.tr v n = ∑ i,(c i:ℂ)*(B i).euler.tr v n:=by
 simp_rw [ArtinRep.euler_tr]; exact h.inertia ..
lemma Conj.euler_tr {A B:ArtinRep K} (h:Conj A B) (v:FPlace K) (n:ℕ):
  A.euler.tr v n=conj (B.euler.tr v n):=by
 rw [ArtinRep.euler_tr,ArtinRep.euler_tr]; exact h.inertia ..
lemma Combo.L {A:ArtinRep K} {B:ι → ArtinRep K} {c:ι → ℤ}
  (h:Combo A B c) (hs:1<s.re):
  A.euler.L s = ∏ i,(B i).euler.L s^c i:=
 euler_relation_of_tr _ _ _ h.euler_tr hs
lemma Conj.L {A B:ArtinRep K} (h:Conj A B) (hs:1<s.re):
  A.euler.L s=conj (B.euler.L (conj s)):=
 euler_conj_of_tr _ _ h.euler_tr hs
variable (K) {F:Type} [Field F] [NumberField F] [Places F] [Algebra K F]
lemma L_coind (A:ArtinRep F) (hs:1<s.re):
  (A.coind K).euler.L s=A.euler.L s:=by
 have e:(A.coind K).euler=Euler.induce K A.euler:=by
  funext v
  exact frobPoly_coind false (GalAbs.lift K F) A.ρ v
 rw [e]
 exact A.euler_good.L_induce K (by simpa)
end BSD.Common.ArtinRep
namespace BSD.P1
open Common ArtinRep
variable {A:ArtinRep ℚ} {ι:Type} [Fintype ι] {B:ι → ArtinRep ℚ} {c:ι → ℤ} {s:ℂ}
private lemma mul_ne (hs:1<s.re):s*(s-1)≠0:=by
 refine mul_ne_zero ?_ (sub_ne_zero.mpr ?_) <;> rintro rfl <;> norm_num at hs
lemma raw_ne (A:ArtinRep ℚ) (hs:1<s.re):raw A s≠0:=
 mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne hs)) (arch_ne _ _ _ (by linarith))) (A.euler_ne hs)
lemma raw_combo (h:Combo A B c) (hs:1<s.re):
  raw A s = ∏ i,raw (B i) s^c i:=by
 unfold raw Y
 rw [pow_combo (mul_ne hs) h.invDim,arch_combo h.dPlus h.dMinus h.logConductor (by linarith),
  h.L hs]
 simp [mul_zpow,Finset.prod_mul_distrib]
lemma raw_conj {A':ArtinRep ℚ} (h:Conj A A') (hs:1<s.re):
  raw A s=conj (raw A' (conj s)):=by
 unfold raw Y
 rw [h.invDim,h.dPlus,h.dMinus,h.logConductor,h.L hs,arch_conj]
 simp
lemma raw_coind {K:Type} [Field K] [NumberField K] [Places K]
  (R:ArtinRep K) (hs:1<s.re):
  raw (R.coind ℚ) s=(s*(s-1))^R.invDim*Y (R.coind ℚ) s*R.euler.L s:=by
 rw [raw,R.L_coind ℚ hs,invDim_coind]
open MFunc
lemma match_combo (h:Combo A B c) (f:ι → MFunc) (hf : ∀ i,Matches (raw (B i)) (f i)):
  Matches (raw A) (∏ i,f i^c i):=by
 intro z hz
 have he (i):(f i).ord z=0:=ord_zero.mpr ((hf i z hz).trans_ne (raw_ne _ hz))
 rw [raw_combo h hz,prod_apply]
 · exact Finset.prod_congr rfl fun i _ => by rw [zpow_apply,hf i z hz]
 · intros; simp [he]
end BSD.P1
end CurveBSD
noncomputable section
namespace CurveBSD.BSD.P1
open Common MeasureTheory
variable {G:Type} [Group G]
section
variable [Finite G]
def fourierC (r:Irr G) (f:G → ℝ → ℂ) (s:ℂ):r.Mat:=
 r.fourier (fun g ↦ laplace (f g) (s-1/2))
def fourier (r:Irr G) (f:G → ℝ → ℝ):ℂ → r.Mat:=
 fourierC r (fun g x ↦ f g x)
def corr (L:Law G) (f h:G → ℝ → ℝ) (w:ℝ):ℝ:=
 L.expect (fun a ↦
  (Law.uniform G).expect fun g ↦ ∫ x,f g x*h (a*g) (x+w))
end
lemma corr_def [Fintype G] (L:Law G) (f h:G → ℝ → ℝ) (w:ℝ):
  corr L f h w=L.expect (fun a ↦
   (Nat.card G:ℝ)⁻¹ * ∑ g, ∫ x,f g x*h (a*g) (x+w)):=by
 simp only [corr,Law.expect_uniform,smul_eq_mul]
end CurveBSD.BSD.P1
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Filter
open scoped Topology
namespace BSD.P2.H
class ChainComplete (A:Arith):Prop where
 increasing (X:ℕ → A.C) [∀ n,Bundle (X n)]
   (f : ∀ n,X n ⟶ X (n+1)) (hf : ∀ n,IsIso (A.η.map (f n)))
   {d:ℝ} (h:Tendsto (fun n => deg (X n)) atTop (𝓝 d)):
  ∃ (Y:A.C),Bundle Y∧deg Y=d ∧ ∃ (g : ∀ n,X n ⟶ Y),
   (∀ n,f n ≫ g (n+1)=g n)∧(∀ n,IsIso (A.η.map (g n)))
 decreasing (X:ℕ → A.C) [∀ n,Bundle (X n)]
   (f : ∀ n,X (n+1) ⟶ X n) (hf : ∀ n,IsIso (A.η.map (f n)))
   {d:ℝ} (h:Tendsto (fun n => deg (X n)) atTop (𝓝 d)):
  ∃ (Y:A.C),Bundle Y∧deg Y=d ∧ ∃ (g : ∀ n,Y ⟶ X n),
   (∀ n,g (n+1) ≫ f n=g n)∧(∀ n,IsIso (A.η.map (g n)))
end BSD.P2.H
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.H.Restrict.Prob
open SharedCat P2 ProbabilityTheory
open scoped BigOperators
variable {X Y:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteSpace X] [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
structure Spreads {I:Type*} [Fintype I] (F:(I → Score X) → Score Y):Prop where
 map_add (f g):(∀ i,(f i).L2) → (∀ i,(g i).L2) → F (f+g)=F f+F g
 map_scale (f) (t):(∀ i,(f i).L2) → 0≤t →
  F (fun i => (f i).scale t)=(F f).scale t
 law_gaussian (f):(∀ i,(f i).L2) →
  (F f).law=gaussianReal 0 (𝔼 i,(f i).inner (f i)).toNNReal
def Broad (G:Score X → Score Y):Prop:=
 ∀ k:ℕ, ∃ F:(Fin (2^k) → Score X) → Score Y,
  (∀ f:Score X,f.L2 → F (fun _ => f)=G f)∧Spreads F
end CurveBSD.BSD.H.Restrict.Prob
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open Module BSD BSD.Common
namespace Representation
open Representation
variable {G:Type} [Group G] {I:Type} {V:I → Type}
 [∀ i,AddCommGroup (V i)] [∀ i,Module ℂ (V i)]
 (ρ : ∀ i,Representation ℂ G (V i))
private def archPiInv:
  (pi ρ).invariants ≃ₗ[ℂ] (∀ i,(ρ i).invariants) where
 toFun x i:=⟨x.val i,fun g ↦ congrFun (x.2 g) i⟩
 invFun x:=⟨fun i ↦ x i,fun g ↦ funext fun i ↦ (x i).2 g⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
end Representation
namespace BSD.Common.ArtinRep
variable {K:Type} [Field K] [NumberField K] [Places K] (A:ArtinRep K) (w:IPlace K)
def dPlusAt:ℕ:=finrank ℂ (1-A.ρ w.conj).ker
def dMinusAt:ℕ:=w.localDegree*A.dim-A.dPlusAt w
lemma dPlusAt_le:A.dPlusAt w≤A.dim:=Submodule.finrank_le _
lemma dPlusAt_add_dMinusAt:A.dPlusAt w+A.dMinusAt w=w.localDegree*A.dim:=
 Nat.add_sub_of_le ((A.dPlusAt_le w).trans (Nat.le_mul_of_pos_left _ w.localDegree_pos))
lemma dPlusAt_eq:
  (A.dPlusAt w:ℂ)=(A.dim+A.character w.conj)/2:=
 even_dim _ (by rw [← map_pow,w.conj_sq,map_one])
lemma dPlusAt_complex (h : ¬w.IsReal):A.dPlusAt w=A.dim:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [dPlusAt_eq,w.conj_eq_one_iff.mpr h,character_one]
 ring
lemma dMinusAt_complex (h : ¬w.IsReal):A.dMinusAt w=A.dim:=by
 rw [dMinusAt,w.localDegree_eq_two_iff.mpr h,dPlusAt_complex _ _ h,two_mul,
  Nat.add_sub_cancel]
lemma dPlusAt_rat (B:ArtinRep ℚ):B.dPlusAt ratInf=B.dPlus:=by
 rw [dPlusAt,dPlus,IPlace.ratInf_conj]
lemma dPlusAt_fixed:
  A.dPlusAt w=finrank ℂ (A.ρ.pull w.loc.toMonoidHom).invariants:=by
 unfold dPlusAt
 apply congrArg (fun S:Submodule ℂ A ↦ finrank ℂ S)
 ext x
 rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,End.one_apply]
 constructor
 · intro h g
   rcases w.local_eq_or g with rfl|rfl
   · rw [map_one,End.one_apply]
   · exact h.symm
 · intro h
   exact (h w.localConj).symm
variable [Fintype (IPlace K)]
open Representation Representation
lemma dPlus_coind:
  (A.coind ℚ).dPlus = ∑ w:IPlace K,A.dPlusAt w:=by
 rw [← dPlusAt_rat]
 simp_rw [dPlusAt_fixed]
 rw [← Module.finrank_pi_fintype]
 have h:Above (.infinite ratInf) (fun w:IPlace K ↦ Place.infinite w):=by
  refine ⟨fun v ↦ congrArg Place.infinite (Subsingleton.elim ..),
   fun _ _ ↦ Place.infinite.inj, ?_⟩
  rintro (v|v) hv
  · cases hv
  · exact ⟨v,rfl⟩
 let m:=h.mackey (GalAbs.lift ℚ K) (Ref.canon _) (Ref.canon _)
 exact ((IsMackey.repEquiv m A.ρ).invariantsEquiv.trans
  ((archPiInv _).trans (LinearEquiv.piCongrRight fun w ↦ coindInvariantsEquiv _ _))).finrank_eq
lemma sum_arch_degree:
  ∑ w:IPlace K,w.localDegree=finrank ℚ K:=by
 let:=Fintype.ofFinite {w:IPlace K // w.below ℚ=ratInf}
 have h:=ratInf.sum_localDegree K
 rw [ratInf.localDegree_eq_one_iff.mpr ratInf.isReal_rat,one_mul] at h
 rw [← h]
 exact (Equiv.subtypeUnivEquiv
  (show ∀ w:IPlace K,w.below ℚ=ratInf from fun _ ↦ Subsingleton.elim ..)).sum_comp IPlace.localDegree |>.symm
lemma dMinus_coind:
  (A.coind ℚ).dMinus = ∑ w:IPlace K,A.dMinusAt w:=by
 apply add_left_cancel (a:=(A.coind ℚ).dPlus)
 rw [dPlus_add_dMinus,dim_coind,dPlus_coind, ← Finset.sum_add_distrib]
 simp only [dPlusAt_add_dMinusAt, ← Finset.sum_mul,sum_arch_degree]
omit [Fintype (IPlace K)] in
lemma sign_even_odd (h:w.IsReal) (hd:A.dim=1):
  (A.character w.conj=1∧A.dPlusAt w=1∧A.dMinusAt w=0) ∨
  (A.character w.conj = -1∧A.dPlusAt w=0∧A.dMinusAt w=1):=by
 have hs:=A.dPlusAt_add_dMinusAt w
 have hc:=A.dPlusAt_eq w
 rw [hd,w.localDegree_eq_one_iff.mpr h,one_mul] at hs
 rw [hd,Nat.cast_one] at hc
 by_cases hp:A.dPlusAt w=1
 · refine .inl ⟨?_,hp,by omega⟩
   rw [hp,Nat.cast_one] at hc
   linear_combination -2*hc
 · have he:A.dPlusAt w=0:=by omega
   refine .inr ⟨?_,he,by omega⟩
   rw [he,Nat.cast_zero] at hc
   linear_combination -2*hc
end BSD.Common.ArtinRep
end CurveBSD
end
section
namespace CurveBSD.BSD.H2
open BSD.CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X] [Loose X]
variable {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [Loose Y]
namespace Solar
variable (R:Solar X Y)
def ofRadial [Tight X] (f:X → Y) (mono:Monotone f)
  (shift' : ∀ (t:ℝ) x,f (shift t x)=shift t (f x))
  (norm : ∀ x,dist 0 (f x)=dist 0 x):
  Solar X Y where
 toFun:=f
 monotone':=mono
 shift':=shift'
 norm':=norm
 dist_le':=by
  apply dist_le_of_radial f mono shift' 0
  intro x
  rw [show f 0=0 from (dist_eq_zero.mp (by simp [norm]:dist 0 (f 0)=0)).symm,norm]
@[simp] theorem ofRadial_apply [Tight X] {f:X → Y} {h₁ h₂ h₃} (x:X):
  (ofRadial f h₁ h₂ h₃) x=f x:=by rfl
lemma map_sort {x y:X} (h:Near x y)
  (hp:dist (R x) (R y)=dist x y):
  R (x⊓y)=R x⊓R y∧R (x⊔y)=R x⊔R y:=
 map_sort_of_dist R R.monotone R.dist_le (R.map_near h) hp
lemma map_sort_zero {x:X} (h:Near 0 x):
  R (x⊓0)=R x⊓0∧R (x⊔0)=R x⊔0:=by
 simpa using R.map_sort h.symm (by simp)
variable [Tight X]
@[simp] theorem map_inf_zero (x:X):R (x⊓0)=R x⊓0:=
 (R.map_sort_zero (near _ _)).1
@[simp] theorem map_sup_zero (x:X):R (x⊔0)=R x⊔0:=
 (R.map_sort_zero (near _ _)).2
@[simp] theorem map_inf_const (x:X) (t:ℝ):
  R (x⊓shift t 0)=R x⊓shift t 0:=by
 rw [← show shift t (shift (-t) x)=x by simp, ← shift_inf,map_shift,
   map_inf_zero,shift_inf,map_shift]
 simp
@[simp] theorem map_sup_const (x:X) (t:ℝ):
  R (x⊔shift t 0)=R x⊔shift t 0:=by
 rw [← show shift t (shift (-t) x)=x by simp, ← shift_sup,map_shift,
   map_sup_zero,shift_sup,map_shift]
 simp
end CurveBSD.BSD.H2.Solar
end
section
open CurveBSD Filter
namespace CurveBSD
open CurveBSD
namespace BSD.H2
open Set Filter Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [Zero X]
structure Solid (D:ℝ) (g:ℝ → X) (x:X):Prop where
 dur:0≤D
 anti:Antitone g
 nonneg (s:ℝ):0≤g s
 mem:x∈Icc 0 (shift D 0)
 under (s:ℝ) (hs:s∈Icc 0 1):g s⊓shift (D*s) 0≤x
 over (s:ℝ) (hs:s∈Icc 0 1):x≤g s⊔shift (D*s) 0
namespace Solid
variable {D:ℝ} {g:ℝ → X} {x y:X}
def Steps (D:ℝ) (g:ℝ → X) (P:X → Prop):Prop:=
 ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
  ∀ z,z⊓(g s⊓shift (D*t) 0)=g s⊓shift (D*s) 0 →
   P z → P (z⊔(g s⊓shift (D*t) 0))
private def Seat (D:ℝ) (g:ℝ → X) (s:ℝ) (z:X):Prop:=
 z ≤ shift (D*s) 0 ∧ ∀ a, 0 ≤ a → a < s → z ≤ g a ⊔ shift (D*a) 0
variable [MetricSpace X] [Loose X]
private lemma mesh_step {s t:ℝ} {z:X}
  (hD : 0 ≤ D) (hs : 0 ≤ s) (hst : s < t)
  (anti:Antitone g) (nn:0≤g s)
  (ih : ∀ w,Seat D g s w → w≤z):
  ∀ w,Seat D g t w → w≤z⊔(g s⊓shift (D*t) 0):=by
 let u:X:=shift (D*s) 0
 let v:X:=shift (D*t) 0
 let k:X:=g s⊓v
 have huv:u≤v:=shift_mono (mul_le_mul_of_nonneg_left hst.le hD) le_rfl
 have hv:=(bound_shift (0:X) (D*t)).near
 have nearUV:Near u v:=(bound_shift _ _).near.symm.trans hv
 intro w hw
 have wu:w≤k⊔u:=by
  rw [sup_comm,show k=g s⊓v from rfl, ← nearUV.modular huv (g s),sup_comm u]
  exact le_inf (hw.2 s hs hst) hw.1
 have kl:0≤k:=le_inf nn (le_shift_self (mul_nonneg hD (hs.trans hst.le)) _)
 have kr:k⊔w≤v:=sup_le inf_le_right hw.1
 have hk:=(Near.refl _).of_between hv kl (le_sup_left.trans kr)
 have hkw:=hk.symm.trans ((Near.refl _).of_between hv (kl.trans le_sup_left) kr)
 rw [sup_comm]
 refine (le_inf wu (le_sup_right (a:=k))).trans ?_
 rw [hkw.modular le_sup_left]
 refine sup_le_sup le_rfl (ih _ ⟨inf_le_left,fun a ha has => inf_le_right.trans ?_⟩)
 exact sup_le (inf_le_left.trans ((anti has.le).trans le_sup_left)) (hw.2 a ha (has.trans hst))
private lemma mesh_aux {P:X → Prop} (p0:P 0) (step:Steps D g P)
  (hD:0≤D) (anti:Antitone g) (nn : ∀ s,0≤g s)
  (hy : ∀ s∈Icc (0:ℝ) 1,g s⊓shift (D*s) 0≤y)
  {δ:ℝ} (hd:0<δ) (n:ℕ) (hle:n*δ≤1):
  ∃ z, P z ∧ z ≤ shift (D * δ) y ∧ z ≤ shift (D * (n * δ)) 0 ∧
   ∀ w,Seat D g (n*δ) w → w≤z:=by
 have hd':=mul_nonneg hD hd.le
 induction n with
 | zero =>
   rw [Nat.cast_zero,zero_mul,mul_zero,shift_zero]
   have hy0:0≤y:=by simpa [nn] using hy 0 (left_mem_Icc.mpr zero_le_one)
   exact ⟨0,p0,hy0.trans (le_shift_self hd' _),le_rfl,fun _ hw => by simpa using hw.1⟩
 | succ n ih =>
   let s:ℝ:=n*δ
   let t:ℝ:=n.succ*δ
   have hs : 0 ≤ s := mul_nonneg n.cast_nonneg hd.le
   have hst:s<t:=mul_lt_mul_of_pos_right (by norm_cast; exact Nat.lt_succ_self n) hd
   have hq:=monotone_shift_left (0:X) (mul_le_mul_of_nonneg_left hst.le hD)
   have hs1:=hst.le.trans hle
   obtain ⟨z,hp,hyz,hz,hzlo⟩:=ih hs1
   refine ⟨_,step s t hs hst.le hle z ?_ hp,sup_le hyz ?_,
    sup_le (hz.trans hq) inf_le_right,mesh_step hD hs hst anti (nn s) hzlo⟩
   · apply le_antisymm
     · exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hz)
     · refine le_inf (hzlo _ ⟨inf_le_right, ?_⟩) (inf_le_inf le_rfl hq)
       intro a _ has
       exact inf_le_left.trans ((anti has.le).trans le_sup_left)
   · refine le_trans ?_ (monotone_shift _ (hy s ⟨hs,hs1⟩))
     have hts:D*δ+D*s=D*t:=by dsimp [s,t]; push_cast; ring
     rw [shift_inf,shift_shift,hts]
     exact inf_le_inf (le_shift_self hd' _) le_rfl
private lemma mesh {P:X → Prop} (p0:P 0) (step:Steps D g P)
  (hD:0≤D) (anti:Antitone g) (nn : ∀ s,0≤g s)
  (h : x ≤ shift D 0)
  (hx : ∀ s∈Icc (0:ℝ) 1,x≤g s⊔shift (D*s) 0)
  (hy : ∀ s∈Icc (0:ℝ) 1,g s⊓shift (D*s) 0≤y):
  ∃ f:ℕ → X,Tendsto f atTop (𝓝 y) ∧ ∀ n, ∃ z,P z∧x≤z∧z≤f n:=by
 refine ⟨(fun n => shift (D*(1/(n+1))) y), ?_,fun n => ?_⟩
 · simpa using (tendsto_const_nhds (x:=y)).h2Shift
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)
 · have e:(n+1:ℕ)*(1/(n+1:ℝ))=1:=by
    push_cast
    rw [one_div,mul_inv_cancel₀ (by positivity)]
   have m:=mesh_aux p0 step hD anti nn hy (by positivity) _ e.le
   rw [e] at m
   obtain ⟨z,p,hi, -, lo⟩:=m
   refine ⟨z,p,lo _ ⟨by simpa using h,fun _ hs hs1 => hx _ ⟨hs,hs1.le⟩⟩,hi⟩
lemma order (hD:0≤D) (anti:Antitone g) (nn : ∀ s,0≤g s)
  (h : x ≤ shift D 0)
  (hx : ∀ s∈Icc (0:ℝ) 1,x≤g s⊔shift (D*s) 0)
  (hy : ∀ s∈Icc (0:ℝ) 1,g s⊓shift (D*s) 0≤y):
  x≤y:=by
 obtain ⟨f,tend,m⟩:=
  mesh (P:=fun _ => True) trivial (by simp [Steps]) hD anti nn h hx hy
 refine le_of_tendsto_of_tendsto' tendsto_const_nhds tend fun n => ?_
 obtain ⟨_, -, lo,hi⟩:=m n
 exact lo.trans hi
lemma le_iff (h:Solid D g x):
  x≤y ↔ ∀ s∈Icc (0:ℝ) 1,g s⊓shift (D*s) 0≤y:=
 ⟨fun e s hs => (h.under s hs).trans e,order h.dur h.anti h.nonneg h.mem.2 h.over⟩
theorem ge_iff (h : Solid D g x) (hy : y ≤ shift D 0) :
  y≤x ↔ ∀ s∈Icc (0:ℝ) 1,y≤g s⊔shift (D*s) 0:=
 ⟨fun e s hs => e.trans (h.over s hs),fun p => order h.dur h.anti h.nonneg hy p h.under⟩
lemma closed (h:Solid D g x) {P:X → Prop} (hc:IsClosed {z | P z})
  (p0:P 0) (step:Steps D g P):P x:=by
 obtain ⟨f,tend,m⟩:=mesh p0 step h.dur h.anti h.nonneg h.mem.2 h.over h.under
 choose z p lo hi using m
 refine hc.mem_of_tendsto (f:=z) (b:=atTop) ?_ (Eventually.of_forall p)
 refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
  (tendsto_iff_dist_tendsto_zero.mp tend))
 intro n
 simpa only [dist_comm x] using dist_le_of_le (lo n) (hi n)
lemma compare {f:ℝ → X} (hx:Solid D f x) (hy:Solid D g y)
  (h : ∀ s t:ℝ,0≤t → t<s → s≤1 →
   f s⊓shift (D*s) 0≤g t⊔shift (D*t) 0):
  x≤y:=by
 refine hx.le_iff.mpr fun s hs =>
  (hy.ge_iff ((hx.under s hs).trans hx.mem.2)).mpr fun t ht => ?_
 rcases le_or_gt s t with hst | hts
 · have:=mul_le_mul_of_nonneg_left hst hx.dur
   exact inf_le_right.trans ((shift_mono this le_rfl).trans le_sup_right)
 · exact h s t ht.1 hts hs.2
end Solid
end BSD.H2
namespace BSD.H2.Solid
open Set CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [Loose X] [Based X] [CAT0 X] [IsCone X]
lemma cost_le {x:X} {g:ℝ → X} (h:Solid 1 g x)
  (clip : ∀ s t,t∈Icc (0:ℝ) 1 → g s⊓shift t 0=scale t (g s))
  {f:X → WithTop ℝ} {slope:ℝ} (hf:IsExpense f slope)
  {C:ℝ} (bound : ∀ s∈Icc (0:ℝ) 1,f (g s) ≤ ↑(vol (g s)*C)):
  f x ≤ ↑(vol x*C):=by
 refine h.closed (P:=fun z => f z ≤ ↑(vol z*C)) ?_ ?_ ?_
 · exact (lowerSemicontinuous_iff_isClosed_epigraph.mp hf.lsc).preimage
    (continuous_id.prodMk
     (WithTop.continuous_coe.comp (continuous_vol.mul (continuous_const (y:=C)))))
 · simp [hf.zero]
 · intro s t hs hst ht z he hz
   have hs1:=hst.trans ht
   have ht0:=hs.trans hst
   rw [one_mul,one_mul,clip _ _ ⟨hs,hs1⟩,clip _ _ ⟨ht0,ht⟩] at he
   rw [one_mul,clip _ _ ⟨ht0,ht⟩]
   have hb:=bound s ⟨hs,hs1⟩
   obtain ⟨r,hr⟩:=Cost.get (ne_top_of_le_ne_top WithTop.coe_ne_top hb)
   rw [hr,WithTop.coe_le_coe] at hb
   have v:=vol_modular z (scale t (g s))
   rw [he,vol_scale hs,vol_scale ht0] at v
   have k:=(hf.submod z (scale t (g s))).trans (add_le_add hz le_rfl)
   rw [he,hf.map_scale hs,hf.map_scale ht0,hr,Cost.nn_smul_coe hs,
    Cost.nn_smul_coe ht0] at k
   refine (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp (k.trans ?_)
   rw [← WithTop.coe_add, ← WithTop.coe_add,WithTop.coe_le_coe]
   linarith only [congrArg (· * C) v,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hst)]
omit [Based X]
variable [Tight X]
variable {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [Loose Y]
lemma spec {x:X} {g:ℝ → X} (h:Solid 1 g x)
  (R:Solar X Y) {D:ℝ} (hd:0≤D):
  Solid D (fun s => R (scale D (g s))) (R (scale D x)):=by
 have nn {y:X} (hy:0≤y):0≤R (scale D y):=by
  simpa using R.monotone (scale_nonneg D hy)
 refine ⟨hd,fun _ _ hst => R.monotone (scale_mono D (h.anti hst)),
  fun s => nn (h.nonneg s),⟨nn h.mem.1, ?_⟩, ?_, ?_⟩
 · simpa [scale_shift hd] using R.monotone (scale_mono D h.mem.2)
 · intro s hs
   simpa [scale_inf,scale_shift hd] using R.monotone (scale_mono D (h.under s hs))
 · intro s hs
   simpa [scale_sup,scale_shift hd] using R.monotone (scale_mono D (h.over s hs))
end BSD.H2.Solid
end CurveBSD
end
namespace CurveBSD.BSD.P1
open Common Set MeasureTheory
variable {G:Type} [Group G] [Finite G]
lemma corr_eq_right {L:Law G} (hL:L.IsCentral) (f h:G → ℝ → ℝ) (w:ℝ):
  corr L f h w=L.expect (fun a ↦
   (Law.uniform G).expect fun g ↦ ∫ x,f g x*h (g*a) (x+w)):=by
 let:=Fintype.ofFinite G
 simp only [corr,Law.expect_eq,Finset.smul_sum]
 rw [Finset.sum_comm]
 conv_rhs => rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun g _ ↦ ?_
 rw [← Equiv.sum_comp ((Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹))]
 simp [hL _]
lemma corr_eq_zero (L:Law G) {f h:G → ℝ → ℝ} {w:ℝ}
  (he : ∀ g g' x,f g x≠0 → h g' (x+w)=0):
  corr L f h w=0:=by
 have hz (g g' x):f g x*h g' (x+w)=0:=
  mul_eq_zero.mpr (or_iff_not_imp_left.mpr (he g g' x))
 simp [corr,hz]
lemma corr_swap (L:Law G) (f h:G → ℝ → ℝ) (w:ℝ):
  corr L f h w=corr (L.map (·⁻¹)) h f (-w):=by
 unfold corr
 rw [Law.expect_map]
 refine congrArg L.expect (funext fun a ↦ ?_)
 let:=Fintype.ofFinite G
 simp only [Law.expect_uniform]
 conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft a)]
 simp only [Equiv.coe_mulLeft,inv_mul_cancel_left]
 congr 1
 refine Finset.sum_congr rfl fun g _ ↦ ?_
 conv_rhs => rw [← integral_add_right_eq_self _ w]
 simp [mul_comm]
lemma corr_point_one (f:G → ℝ → ℝ):
  corr (Law.point 1) f f 0=l2Sq f:=by
 let:=Fintype.ofFinite G
 simp only [corr_def,Law.expect_point,one_mul,add_zero,l2Sq_def_real,sq]
lemma corr_nonneg (L:Law G) {f h:G → ℝ → ℝ} (hf:0≤f) (hh:0≤h) (w:ℝ):
  0≤corr L f h w:=
 L.expect_nonneg fun _ ↦ (Law.uniform G).expect_nonneg fun _ ↦
  integral_nonneg fun _ ↦ mul_nonneg (hf _ _) (hh _ _)
section
variable (L:Law G)
@[simp] lemma corr_zero_left (f:G → ℝ → ℝ) (w:ℝ):corr L 0 f w=0:=by
 simp [corr]
@[simp] lemma corr_zero_right (f:G → ℝ → ℝ) (w:ℝ):corr L f 0 w=0:=by
 simp [corr]
end
namespace BVTest
variable {f h k:G → ℝ → ℝ}
omit [Group G] [Finite G] in
lemma integrable_mul_shift (hf:BVTest f) (hh:BVTest h) (g g':G) (w:ℝ):
  Integrable (fun x ↦ f g x*h g' (x+w)):=
 (hf.mul ((hh.comp_add w).reindex fun _ ↦ g')).integrable g
lemma corr_add_left (hf:BVTest f) (hh:BVTest h) (hk:BVTest k)
  (L:Law G) (w:ℝ):
  corr L (f+h) k w=corr L f k w+corr L h k w:=by
 simp only [corr,Pi.add_apply,add_mul,
  integral_add (hf.integrable_mul_shift hk _ _ _) (hh.integrable_mul_shift hk _ _ _),
  Law.expect_add]
lemma corr_add_right (hf:BVTest f) (hh:BVTest h) (hk:BVTest k)
  (L:Law G) (w:ℝ):
  corr L f (h+k) w=corr L f h w+corr L f k w:=by
 rw [corr_swap,corr_swap L f h,corr_swap L f k,hh.corr_add_left hk hf]
lemma corr_sum_left {ι:Type*} {S:Finset ι} {f:ι → G → ℝ → ℝ}
  (hf : ∀ i∈S,BVTest (f i)) (hh:BVTest h) (L:Law G) (w:ℝ):
  corr L (∑ i∈S,f i) h w = ∑ i∈S,corr L (f i) h w:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert i S hi ih =>
   have hs : ∀ j∈S,BVTest (f j):=fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
   rw [Finset.sum_insert hi,Finset.sum_insert hi,
    (hf _ (Finset.mem_insert_self ..)).corr_add_left (sum hs) hh,ih hs]
lemma corr_sum_right {ι:Type*} {S:Finset ι} {h:ι → G → ℝ → ℝ}
  (hf:BVTest f) (hh : ∀ i∈S,BVTest (h i)) (L:Law G) (w:ℝ):
  corr L f (∑ i∈S,h i) w = ∑ i∈S,corr L f (h i) w:=by
 rw [corr_swap,corr_sum_left hh hf]
 exact Finset.sum_congr rfl fun _ _ ↦ (corr_swap ..).symm
lemma corr_eq_zero_outside (hf:BVTest f) (hh:BVTest h):
  ∃ R:ℝ, ∀ (L:Law G) (w:ℝ),R < |w| → corr L f h w=0:=by
 obtain ⟨A,_,ha⟩:=hf.exists_support
 obtain ⟨B,_,hb⟩:=hh.exists_support
 refine ⟨A+B,fun L w hw ↦ corr_eq_zero L fun g g' x hx ↦ ?_⟩
 by_contra h'
 have h₁:=abs_le.mp (ha _ _ hx)
 have h₂:=abs_le.mp (hb _ _ h')
 rcases lt_abs.mp hw with _ | _ <;> linarith
lemma compact_corr (hf:BVTest f) (hh:BVTest h) (L:Law G):
  HasCompactSupport (corr L f h):=by
 obtain ⟨R,hR⟩:=hf.corr_eq_zero_outside hh
 apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b:=R))
 intro w hw
 exact abs_le.mp (le_of_not_gt fun he ↦ hw (hR L w he))
omit [Group G] in
private lemma abs_expect_le (L:Law G) {u v:G → ℝ} (h : ∀ g, |u g| ≤ v g):
  |L.expect u| ≤ L.expect v:=by
 let:=Fintype.ofFinite G
 rw [Law.expect_eq,Law.expect_eq]
 refine le_trans (Finset.abs_sum_le_sum_abs ..) (Finset.sum_le_sum fun g _ ↦ ?_)
 rw [smul_eq_mul,abs_mul,abs_of_nonneg (L.nonneg g)]
 exact mul_le_mul_of_nonneg_left (h g) (L.nonneg g)
lemma abs_corr_le (hf:BVTest f) (hh:BVTest h) (L:Law G) (w:ℝ):
  |corr L f h w| ≤ (l2Sq f+l2Sq h)/2:=by
 let:=Fintype.ofFinite G
 unfold corr
 rw [← L.expect_const ((l2Sq f+l2Sq h)/2)]
 apply abs_expect_le
 intro a
 calc
  _≤(Law.uniform G).expect (fun g ↦
    ((∫ x, ‖f g x‖ ^ 2) + ∫ x, ‖h (a*g) x‖ ^ 2)/2):=by
   refine abs_expect_le _ fun g ↦ ?_
   have hi:=(hh.integrable_norm_sq (a*g)).comp_add_right w
   rw [← integral_add_right_eq_self (fun x ↦ ‖h (a*g) x‖ ^ 2) w,
    ← integral_add (hf.integrable_norm_sq g) hi, ← integral_div, ← Real.norm_eq_abs]
   refine norm_integral_le_of_norm_le
    (((hf.integrable_norm_sq g).add hi).div_const _) ?_
   refine Filter.Eventually.of_forall fun x ↦ ?_
   change ‖f g x*h (a*g) (x+w)‖ ≤ (_+_)/2
   rw [norm_mul]
   nlinarith [sq_nonneg (‖f g x‖ - ‖h (a*g) (x+w)‖)]
  _=_:=by
   rw [Law.expect_uniform,smul_eq_mul, ← Finset.sum_div,Finset.sum_add_distrib,
    l2Sq_def,l2Sq_def, ← Equiv.sum_comp (Equiv.mulLeft a)
     (fun g ↦ ∫ x, ‖h g x‖ ^ 2)]
   simp only [Equiv.coe_mulLeft]
   ring
lemma lipschitz_corr (hf:BVTest f) (hh:BVTest h):
  ∃ C, ∀ (L:Law G),LipschitzWith C (corr L f h):=by
 obtain ⟨A,hA,ha⟩:=hf.exists_bound
 obtain ⟨B,hB,hb⟩:=hh.exists_variationBound
 refine ⟨⟨A*B,mul_nonneg hA hB⟩,fun L ↦ LipschitzWith.of_dist_le_mul ?_⟩
 intro u v
 let C:=A*B * |u-v|
 have aux (L:Law G) {s t:G → ℝ} (he : ∀ g, |s g-t g| ≤ C):
   |L.expect s-L.expect t| ≤ C:=by
  have he':=abs_expect_le L (v:=fun _ ↦ C) he
  rw [Law.expect_const] at he'
  simpa only [Law.expect,smul_sub,Finset.sum_sub_distrib] using he'
 rw [Real.dist_eq,Real.dist_eq]
 exact aux L fun a ↦ aux (Law.uniform G) fun g ↦ by
  rw [← integral_sub (hf.integrable_mul_shift hh g _ u)
   (hf.integrable_mul_shift hh g _ v), ← Real.norm_eq_abs]
  calc
   _ ≤ ∫ x,A*dist (h (a*g) (x+u)) (h (a*g) (x+v)):=by
    have hi:=hh.integrable (a*g)
    simp only [dist_eq_norm]
    apply norm_integral_le_of_norm_le
     (((hi.comp_add_right u).sub (hi.comp_add_right v)).norm.const_mul A)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (ha g x) (norm_nonneg _)
   _≤C:=by
    rw [integral_const_mul,show C=A*(|u-v| * B) by unfold C; ring]
    exact mul_le_mul_of_nonneg_left ((hb _).integral_dist_add_add_le u v) hA
lemma continuous_corr (hf:BVTest f) (hh:BVTest h) (L:Law G):
  Continuous (corr L f h):=
 ((hf.lipschitz_corr hh).choose_spec L).continuous
lemma integrable_corr (hf:BVTest f) (hh:BVTest h) (L:Law G):
  Integrable (corr L f h):=
 (hf.continuous_corr hh L).integrable_of_hasCompactSupport (hf.compact_corr hh L)
end BVTest
end CurveBSD.BSD.P1
section
open Filter
namespace CurveBSD.BSD.P1
open Common MeasureTheory
open scoped ComplexConjugate Matrix
section Laplace
open Filter
variable {f g:ℝ → ℂ} {z:ℂ}
lemma laplace_sub
  (hf:Integrable (fun x:ℝ ↦ Complex.exp (z*x)*f x))
  (hg:Integrable (fun x:ℝ ↦ Complex.exp (z*x)*g x)):
  laplace (f-g) z=laplace f z-laplace g z:=by
 simp only [laplace,Pi.sub_apply,mul_sub,integral_sub hf hg]
lemma laplace_sum {ι:Type*} {s:Finset ι} {f:ι → ℝ → ℂ}
  (h : ∀ i∈s,Integrable (fun x:ℝ ↦ Complex.exp (z*x)*f i x)):
  laplace (∑ i∈s,f i) z = ∑ i∈s,laplace (f i) z:=by
 simp only [laplace,Finset.sum_apply,Finset.mul_sum,integral_finsetSum _ h]
lemma laplace_smul (c:ℂ) (f:ℝ → ℂ) (z:ℂ):
  laplace (c•f) z=c•laplace f z:=
 laplace_const_mul _ _ _
lemma laplace_ofReal_conj (f:ℝ → ℝ) (z:ℂ):
  laplace (fun x ↦ f x) (conj z)=conj (laplace (fun x ↦ f x) z):=by
 simpa using laplace_conj (fun x ↦ f x) (conj z)
lemma laplace_comp_add (f:ℝ → ℂ) (c:ℝ) (z:ℂ):
  laplace (fun x ↦ f (x+c)) z=Complex.exp (-z*c)*laplace f z:=by
 simpa using laplace_shift f (-c) z
lemma laplace_ofReal (f:ℝ → ℝ) (a:ℝ):
  laplace (fun x ↦ f x) a=(∫ x,Real.exp (a*x)*f x:ℝ):=by
 simp [laplace, ← integral_complex_ofReal]
lemma norm_laplace_le (f:ℝ → ℂ) (z:ℂ):
  ‖laplace f z‖ ≤ ∫ x,Real.exp (z.re*x) * ‖f x‖ := by
 unfold laplace
 apply le_trans (norm_integral_le_integral_norm _)
 simp [Complex.norm_exp]
lemma norm_laplace_le_of_re_zero (f:ℝ → ℂ) {z:ℂ} (hz:z.re=0):
  ‖laplace f z‖ ≤ ∫ x, ‖f x‖ := by
 simpa [hz] using norm_laplace_le f z
lemma integrable_laplace_of_re_zero (hf:Integrable f) (hz:z.re=0):
  Integrable (fun x:ℝ ↦ Complex.exp (z*x)*f x):=
 hf.bdd_mul (c:=1)
  ((continuous_const.mul Complex.continuous_ofReal).cexp.aestronglyMeasurable)
  (Eventually.of_forall fun _ ↦ by simp [Complex.norm_exp,hz])
end Laplace
variable {G:Type} [Group G] [Finite G]
section Complex
variable {f h:G → ℝ → ℂ} {s:ℂ}
@[simp] lemma fourierC_zero (r:Irr G) (s:ℂ):fourierC r 0 s=0:=by
 simp only [fourierC,Pi.zero_apply,laplace_zero]
 exact map_zero r.fourier
lemma fourierC_smul (r:Irr G) (c:ℂ) (f:G → ℝ → ℂ) (s:ℂ):
  fourierC r (c•f) s=c•fourierC r f s:=by
 simp only [fourierC,Pi.smul_apply,laplace_smul, ← map_smul]
 rfl
lemma fourierC_add (r:Irr G)
  (hf : ∀ g,Integrable (fun x:ℝ ↦ Complex.exp ((s-1/2)*x)*f g x))
  (hh : ∀ g,Integrable (fun x:ℝ ↦ Complex.exp ((s-1/2)*x)*h g x)):
  fourierC r (f+h) s=fourierC r f s+fourierC r h s:=by
 rw [fourierC,fourierC,fourierC, ← map_add]
 exact congrArg r.fourier (funext fun g ↦ laplace_add (hf g) (hh g))
lemma fourierC_sum (r:Irr G) {ι:Type*} {S:Finset ι} {f:ι → G → ℝ → ℂ}
  (hf : ∀ i∈S, ∀ g,Integrable (fun x:ℝ ↦ Complex.exp ((s-1/2)*x)*f i g x)):
  fourierC r (∑ i∈S,f i) s = ∑ i∈S,fourierC r (f i) s:=by
 simp only [fourierC,Finset.sum_apply, ← map_sum]
 refine congrArg r.fourier ?_
 ext1 g
 rw [Finset.sum_apply]
 exact laplace_sum fun i hi ↦ hf i hi g
lemma fourierC_shift (r:Irr G) (f:G → ℝ → ℂ) (c:ℝ) (s:ℂ):
  fourierC r (fun g x ↦ f g (x-c)) s =
   Complex.exp ((s-1/2)*c)•fourierC r f s:=by
 simp only [fourierC,laplace_shift, ← map_smul]
 rfl
lemma fourierC_single (r:Irr G) (g:G) (hf : ∀ a,a≠g → f a=0) (s:ℂ):
  fourierC r f s =
   ((Nat.card G:ℂ)⁻¹*laplace (f g) (s-1/2))•r.matrix (g⁻¹):=by
 let:=Fintype.ofFinite G
 rw [fourierC,Irr.fourier_apply,Finset.sum_eq_single g,smul_smul]
 · intro a _ ha
   simp [hf a ha]
 · simp
lemma fourierC_reflect (r:Irr G) (f:G → ℝ → ℂ) (s:ℂ):
  fourierC r (fun g x ↦ conj (f g⁻¹ (-x))) s =
   (fourierC r f (1-conj s))ᴴ:=by
 have hz : -(conj (s-1/2))=1-conj s-1/2:=by
  simp [map_ofNat]
  ring
 simp only [fourierC,laplace_conj,laplace_reflect,hz, ← Irr.fourier_conj_inv]
lemma fourierC_left (r:Irr G) (f:G → ℝ → ℂ) (a:G) (s:ℂ):
  fourierC r (fun g ↦ f (a*g)) s=fourierC r f s*r.matrix a:=
 Irr.fourier_mul_left r (fun g ↦ laplace (f g) _) a
lemma fourierC_right (r:Irr G) (f:G → ℝ → ℂ) (a:G) (s:ℂ):
  fourierC r (fun g ↦ f (g*a)) s=r.matrix a*fourierC r f s:=
 Irr.fourier_mul_right r (fun g ↦ laplace (f g) _) a
lemma fourierC_one [Fintype G] (f:G → ℝ → ℂ) (s:ℂ):
  fourierC 1 f s =
   ((Nat.card G:ℂ)⁻¹ * ∑ g,laplace (f g) (s-1/2))•1:=by
 simp only [fourierC,Irr.fourier_apply,Irr.one_matrix, ← Finset.sum_smul,smul_smul]
lemma finiteFourier_constant_zero {r:Irr G} (hr:r≠1) (c:ℂ):
  r.fourier (fun _ ↦ c)=0:=by
 classical
 rw [show (fun _ ↦ c)=c•(1:Irr G).char from funext (by simp)]
 rw [map_smul,Irr.fourier_char,ite_eq_right hr,smul_zero]
end Complex
section Real
variable {f h:G → ℝ → ℝ} {s:ℂ}
@[simp] lemma fourier_zero (r:Irr G) (s:ℂ):fourier r 0 s=0:=
 fourierC_zero r s
lemma fourier_smul (r:Irr G) (c:ℝ) (f:G → ℝ → ℝ) (s:ℂ):
  fourier r (c•f) s=c•fourier r f s:=by
 unfold fourier
 rw [← Complex.coe_smul, ← fourierC_smul]
 simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
 rfl
lemma fourier_add (r:Irr G)
  (hf : ∀ g,Integrable (fun x:ℝ ↦ Complex.exp ((s-1/2)*x)*f g x))
  (hh : ∀ g,Integrable (fun x:ℝ ↦ Complex.exp ((s-1/2)*x)*h g x)):
  fourier r (f+h) s=fourier r f s+fourier r h s:=by
 unfold fourier
 rw [← fourierC_add r hf hh]
 simp only [Pi.add_apply,Complex.ofReal_add]
 rfl
lemma fourier_add_center (r:Irr G)
  (hf : ∀ g,Integrable (f g)) (hh : ∀ g,Integrable (h g)) (y:ℝ):
  fourier r (f+h) (center y)=fourier r f (center y)+fourier r h (center y):=
 fourier_add r (fun g ↦ integrable_laplace_of_re_zero (hf g).ofReal (by simp))
  (fun g ↦ integrable_laplace_of_re_zero (hh g).ofReal (by simp))
lemma BVTest.fourier_add (hf:BVTest f) (hh:BVTest h) (r:Irr G) (s:ℂ):
  fourier r (f+h) s=fourier r f s+fourier r h s:=
 P1.fourier_add r (hf.ofReal.cexp_mul _).integrable (hh.ofReal.cexp_mul _).integrable
lemma fourier_sum (r:Irr G) {ι:Type*} {S:Finset ι} {f:ι → G → ℝ → ℝ}
  (hf : ∀ i∈S, ∀ g,Integrable (fun x:ℝ ↦ Complex.exp ((s-1/2)*x)*f i g x)):
  fourier r (∑ i∈S,f i) s = ∑ i∈S,fourier r (f i) s:=by
 unfold fourier
 rw [← fourierC_sum r hf]
 apply congrArg (fun f ↦ fourierC r f s)
 ext g x
 simp
lemma BVTest.fourier_sum {ι:Type*} {S:Finset ι} {f:ι → G → ℝ → ℝ}
  (hf : ∀ i∈S,BVTest (f i)) (r:Irr G) (s:ℂ):
  fourier r (∑ i∈S,f i) s = ∑ i∈S,fourier r (f i) s:=
 P1.fourier_sum r (fun i hi ↦ ((hf i hi).ofReal.cexp_mul _).integrable)
lemma fourier_single (r:Irr G) (g:G) (hf : ∀ a,a≠g → f a=0) (s:ℂ):
  fourier r f s =
   ((Nat.card G:ℂ)⁻¹*laplace (fun x ↦ f g x) (s-1/2))•r.matrix (g⁻¹):=
 fourierC_single r g (fun a ha ↦ by ext; simp [hf a ha]) s
lemma fourier_shift (r:Irr G) (f:G → ℝ → ℝ) (c:ℝ) (s:ℂ):
  fourier r (fun g x ↦ f g (x-c)) s =
   Complex.exp ((s-1/2)*c)•fourier r f s:=
 fourierC_shift r (fun g x ↦ f g x) c s
lemma fourier_left (r:Irr G) (f:G → ℝ → ℝ) (a:G) (s:ℂ):
  fourier r (fun g ↦ f (a*g)) s=fourier r f s*r.matrix a:=
 fourierC_left r (fun g x ↦ f g x) a s
lemma fourier_right (r:Irr G) (f:G → ℝ → ℝ) (a:G) (s:ℂ):
  fourier r (fun g ↦ f (g*a)) s=r.matrix a*fourier r f s:=
 fourierC_right r (fun g x ↦ f g x) a s
lemma fourier_reflect (r:Irr G) (f:G → ℝ → ℝ) (s:ℂ):
  fourier r (fun g x ↦ f g⁻¹ (-x)) s=(fourier r f (1-conj s))ᴴ:=by
 simpa [fourier] using fourierC_reflect r (fun g x ↦ f g x) s
lemma fourier_one [Fintype G] (f:G → ℝ → ℝ) (s:ℂ):
  fourier 1 f s =
   ((Nat.card G:ℂ)⁻¹ * ∑ g,laplace (fun x ↦ f g x) (s-1/2))•1:=
 fourierC_one _ s
lemma fourier_one_eq_mass (f:G → ℝ → ℝ) (a:ℝ):
  fourier 1 f a=(mass f (a-1/2):ℂ)•1:=by
 let:=Fintype.ofFinite G
 rw [fourier_one,show (a:ℂ)-1/2=(↑(a-1/2):ℂ) by simp]
 simp only [laplace_ofReal,mass_def,Complex.ofReal_mul,Complex.ofReal_inv,
  Complex.ofReal_natCast,Complex.ofReal_sum]
lemma fourier_pair_star (r:Irr G) (f h:G → ℝ → ℝ) (s w:ℂ):
  (fourier (star r) f (conj s)*(fourier (star r) h (conj w))ᴴ).trace =
   conj ((fourier r f s*(fourier r h w)ᴴ).trace):=by
 have hz (z:ℂ):conj z-1/2=conj (z-1/2):=by simp [map_ofNat]
 simp only [fourier,fourierC,hz,laplace_ofReal_conj, ← Irr.star_pairing]
end Real
open scoped Matrix.Norms.Frobenius
lemma analyticAt_fourierC (r:Irr G) {f:G → ℝ → ℂ} {s:ℂ}
  (hf : ∀ g,AnalyticAt ℂ (laplace (f g)) (s-1/2)):
  AnalyticAt ℂ (fourierC r f) s:=by
 let:=Fintype.ofFinite G
 unfold fourierC
 simp only [Irr.fourier_apply]
 exact analyticAt_const.fun_smul <| Finset.analyticAt_fun_sum _ fun g _ ↦
  ((hf g).comp (f:=fun z ↦ z-1/2) (analyticAt_id.sub analyticAt_const)).fun_smul analyticAt_const
lemma iteratedDeriv_fourierC (r:Irr G) {f:G → ℝ → ℂ} {s:ℂ}
  (hf : ∀ g,AnalyticAt ℂ (laplace (f g)) (s-1/2)) (k:ℕ):
  iteratedDeriv k (fourierC r f) s =
   r.fourier (fun g ↦ iteratedDeriv k (laplace (f g)) (s-1/2)):=by
 let:=Fintype.ofFinite G
 have hc (g):ContDiffAt ℂ k (fun z ↦ laplace (f g) (z-1/2)) s:=
  ((hf g).comp (f:=fun z ↦ z-1/2) (analyticAt_id.sub analyticAt_const)).contDiffAt
 unfold fourierC
 simp only [Irr.fourier_apply]
 rw [iteratedDeriv_fun_const_smul_field,
  iteratedDeriv_fun_sum (fun g _ ↦ (hc g).fun_smul contDiffAt_const)]
 simp only [iteratedDeriv_smul_const (hc _),iteratedDeriv_comp_sub_const]
namespace BVTest
lemma analyticAt_laplace {J:Type*} {f:J → ℝ → ℂ} (hf:BVTest f) (j:J) (s:ℂ):
  AnalyticAt ℂ (laplace (f j)) s:=by
 exact P1.analyticAt_laplace (.of_forall fun w ↦ (hf.cexp_mul w).integrable j)
lemma analyticAt_fourierC {f:G → ℝ → ℂ} (hf:BVTest f) (r:Irr G) (s:ℂ):
  AnalyticAt ℂ (fourierC r f) s:=
 P1.analyticAt_fourierC r (fun g ↦ hf.analyticAt_laplace g _)
variable {f:G → ℝ → ℝ}
lemma analyticAt_fourier (hf:BVTest f) (r:Irr G) (s:ℂ):
  AnalyticAt ℂ (fourier r f) s:=
 hf.ofReal.analyticAt_fourierC r s
lemma differentiable_fourier (hf:BVTest f) (r:Irr G):
  Differentiable ℂ (fourier r f):=
 fun s ↦ (hf.analyticAt_fourier r s).differentiableAt
lemma continuous_fourier_center (hf:BVTest f) (r:Irr G):
  Continuous (fun y:ℝ ↦ fourier r f (center y)):=
 (hf.differentiable_fourier r).continuous.comp
  (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
end BVTest
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory Set
namespace BSD.H.Restrict.Prob
variable {K:Type*}
abbrev History (K:Type*):=List (K×ℝ×Bool)
namespace History
def box:History K → Set (K → ℝ)
 | [] => univ
 | (k,t,true)::l => box l∩{x | t≤x k}
 | (k,t,false)::l => box l∩{x | t≤x k}ᶜ
def On (h:History K) (S:Set K):Prop := ∀ a∈h,a.1∈S
variable {h:History K} {S:Set K} {q:K×ℝ×Bool}
@[simp] lemma on_cons:On (q :: h) S ↔ q.1∈S∧On h S:=by simp [On]
@[simp] lemma on_nil:On [] S:=by simp [On]
lemma measurable_box (h:History K):MeasurableSet (box h):=by
 induction h with
 | nil => exact MeasurableSet.univ
 | cons q h ih =>
   rcases q with ⟨k,t,b⟩
   have p:MeasurableSet {x:K → ℝ | t≤x k}:=
    measurableSet_le measurable_const (measurable_pi_apply k)
   cases b
   · exact ih.inter p.compl
   · exact ih.inter p
lemma depends_box (w:On h S):DependsOn (· ∈ box h) S:=by
 induction h with
 | nil => intro x y _; simp [box]
 | cons q h ih =>
   rcases q with ⟨k,t,b⟩
   obtain ⟨hk,hh⟩:=on_cons.mp w
   intro x y e
   cases b <;> simp [box,e k hk,ih hh e]
end History
open History
structure Budget (g:History K → ℝ):Prop where
 nonneg : ∀ h,0≤g h
 split : ∀ h k t,g ((k,t,true)::h)+g ((k,t,false)::h)≤g h
def Fits (g:History K → ℝ) (S:Set K)
  (c:Set (K → ℝ) → ℝ):Prop:=
 ∀ h:History K,On h S → c (box h)≤g h
open Topology
private structure Charge {Ω:Type*} [MeasurableSpace Ω] (c:Set Ω → ℝ):Prop where
 empty:c ∅ = 0
 union : ∀ {A B},MeasurableSet A → MeasurableSet B → Disjoint A B →
  c (A∪B)=c A+c B
 lim : ∀ {A:ℕ → Set Ω},(∀ i,MeasurableSet (A i)) → Monotone A →
  Tendsto (fun i => c (A i)) atTop (𝓝 (c (⋃ i,A i)))
namespace Charge
variable {Ω:Type*} [MeasurableSpace Ω] {c d:Set Ω → ℝ}
private lemma measure (μ:Measure Ω) [IsFiniteMeasure μ]:Charge μ.real where
 empty:=measureReal_empty
 union _ hb hd:=measureReal_union hd hb
 lim _ h:=(ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  (tendsto_measure_iUnion_atTop h)
private lemma zero:Charge (fun _:Set Ω => 0):=
 ⟨rfl,fun _ _ _ => (add_zero _).symm,fun _ _ => tendsto_const_nhds⟩
private lemma add (hc:Charge c) (hd:Charge d):Charge (fun a => c a+d a) where
 empty:=by simp [hc.empty,hd.empty]
 union ha hb h:=by rw [hc.union ha hb h,hd.union ha hb h]; abel
 lim ha h:=(hc.lim ha h).add (hd.lim ha h)
private lemma sub (hc:Charge c) (hd:Charge d):Charge (fun a => c a-d a) where
 empty:=by simp [hc.empty,hd.empty]
 union ha hb h:=by rw [hc.union ha hb h,hd.union ha hb h]; abel
 lim ha h:=(hc.lim ha h).sub (hd.lim ha h)
private lemma sum {ι:Type*} {c:ι → Set Ω → ℝ} (hc : ∀ i,Charge (c i))
  (s:Finset ι):Charge (fun a => ∑ i∈s,c i a):=by
 classical
 induction s using Finset.induction with
 | empty => simpa using zero
 | @insert i s h ih => simpa [h] using (hc i).add ih
private lemma cut (hc:Charge c) {E} (he:MeasurableSet E):
  Charge (fun a => c (a∩E)) where
 empty:=by simp [hc.empty]
 union ha hb h:=by
  rw [union_inter_distrib_right]
  exact hc.union (ha.inter he) (hb.inter he)
   (h.mono inter_subset_left inter_subset_left)
 lim ha h:=by
  rw [iUnion_inter]
  exact hc.lim (fun i => (ha i).inter he)
   (fun _ _ hij => inter_subset_inter_left _ (h hij))
private lemma split (hc:Charge c) {A B} (ha:MeasurableSet A) (hb:MeasurableSet B):
  c (A∩Bᶜ)=c A-c (A∩B):=by
 rw [eq_sub_iff_add_eq, ← hc.union (ha.inter hb.compl) (ha.inter hb)]
 · simp [← inter_union_distrib_left]
 · exact disjoint_compl_left.mono inter_subset_right inter_subset_right
end Charge
variable {g:History K → ℝ} {S:Set K}
private structure Switch (g:History K → ℝ) (S:Set K) (A:Set (K → ℝ)):Prop where
 meas:MeasurableSet A
 fits : ∀ {c d},Charge c → Charge d → Fits g S c → Fits g S d →
  Fits g S (fun b => c (b∩A)+d (b∩Aᶜ))
namespace Switch
variable {A B:Set (K → ℝ)}
private lemma empty:Switch g S ∅ :=
 ⟨MeasurableSet.empty,by
  intro c d hc hd fc fd h on
  simpa [hc.empty] using fd h on⟩
private lemma compl (hA:Switch g S A):Switch g S Aᶜ where
 meas:=hA.meas.compl
 fits hc hd fc fd h on:=by
  dsimp only
  rw [compl_compl,add_comm]
  exact hA.fits hd hc fd fc h on
private lemma inter (hA:Switch g S A) (hB:Switch g S B):
  Switch g S (A∩B) where
 meas:=hA.meas.inter hB.meas
 fits {c d} hc hd fc fd h on:=by
  dsimp only
  have p:c (box h∩A∩B)+d (box h∩A∩Bᶜ)+d (box h∩Aᶜ)≤g h:=
   hA.fits ((hc.cut hB.meas).add (hd.cut hB.meas.compl))
    hd (hB.fits hc hd fc fd) fd h on
  have hm:=measurable_box h
  rw [hd.split (hm.inter hA.meas) hB.meas,hd.split hm hA.meas] at p
  rw [hd.split hm (hA.meas.inter hB.meas), ← inter_assoc]
  linarith
private lemma union (hA:Switch g S A) (hB:Switch g S B):
  Switch g S (A∪B):=by simpa [compl_inter] using (hA.compl.inter hB.compl).compl
private lemma lim {A:ℕ → Set (K → ℝ)} (m:Monotone A)
  (h : ∀ i,Switch g S (A i)):Switch g S (⋃ i,A i) where
 meas:=MeasurableSet.iUnion fun i => (h i).meas
 fits {c d} hc hd fc fd l on:=by
  dsimp only
  have hl:=measurable_box l
  rw [hd.split hl (MeasurableSet.iUnion fun i => (h i).meas),inter_iUnion]
  have hm:Monotone (fun i => box l∩A i):=
   fun _ _ hij => inter_subset_inter_right _ (m hij)
  have hs:=fun i => hl.inter (h i).meas
  refine le_of_tendsto
   ((hc.lim hs hm).add (tendsto_const_nhds.sub (hd.lim hs hm))) ?_
  filter_upwards with i
  rw [← hd.split hl (h i).meas]
  exact (h i).fits hc hd fc fd l on
private abbrev sigma (g:History K → ℝ) (S:Set K):
  MeasurableSpace (K → ℝ) where
 MeasurableSet':=Switch g S
 measurableSet_empty:=empty
 measurableSet_compl _:=compl
 measurableSet_iUnion A ha:=by
  rw [← iUnion_accumulate]
  refine lim monotone_accumulate fun i => ?_
  induction i with
  | zero => simpa using ha 0
  | succ i ih => rw [accumulate_succ]; exact ih.union (ha _)
private lemma cut (hg:Budget g) {k} (hk:k∈S) (t:ℝ):
  Switch g S {x | t≤x k} where
 meas:=measurableSet_le measurable_const (measurable_pi_apply k)
 fits _ _ fc fd h on:=le_trans
  (add_le_add
   (fc ((k,t,true)::h) (on_cons.mpr ⟨hk,on⟩))
   (fd ((k,t,false)::h) (on_cons.mpr ⟨hk,on⟩)))
  (hg.split h k t)
private lemma of_visible (hg:Budget g) (ha:MeasurableSet A)
  (dep:DependsOn (· ∈ A) S):Switch g S A:=by
 classical
 let p:=fun x:K → ℝ => fun k => if k∈S then x k else 0
 have hm:Measurable[sigma g S] p:=by
  let:=sigma g S
  refine Measurable.of_eval fun k => ?_
  by_cases hk:k∈S
  · simp only [p,hk,ite_true]
    exact measurable_of_Ici fun t => cut hg hk t
  · simp [p,hk]
 have he:p ⁻¹' A=A:=Set.ext fun x =>
  Iff.of_eq (dep (x:=p x) (fun k hk => by simp [p,hk]))
 rw [← he]
 exact hm ha
end Switch
lemma Fits.localize (hg:Budget g)
  {μ ν:Measure (K → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {P Q A:Set (K → ℝ)}
  (fit:Fits g S (fun b => μ.real (b∩P)-ν.real (b∩Q)))
  (hp:MeasurableSet P) (hq:MeasurableSet Q)
  (ha:MeasurableSet A) (dep:DependsOn (· ∈ A) S):
  Fits g S (fun b => μ.real (b∩A∩P)-ν.real (b∩A∩Q)):=by
 intro h on
 have hz:Fits g S (fun _ => 0):=fun h _ => hg.nonneg h
 simpa using (Switch.of_visible hg ha dep).fits
  (((Charge.measure μ).cut hp).sub ((Charge.measure ν).cut hq))
  Charge.zero fit hz h on
variable {L:Type*}
def shared (s:L → Set K) (v:Finset L):Set K:=
 {k | ∀ l∈v,k∈s l}
lemma shared_anti {s:L → Set K} {u v:Finset L} (h:u⊆v):
  shared s v⊆shared s u:=fun _ hk l hl => hk l (h hl)
def Fork (s:L → Set K) (E:L → Set (K → ℝ)) (v:Finset L):Prop:=
 ∃ (A:Set (K → ℝ)) (w:Set L),
  MeasurableSet A∧DependsOn (· ∈ A) (shared s v) ∧
  (∃ l∈v,l∈w)∧(∃ l∈v,l∉w) ∧
  ∀ l∈v, ∀ x∈E l,x∈A ↔ l∈w
def Forkable (s:L → Set K) (E:L → Set (K → ℝ)):Prop:=
 ∀ (v:Finset L),1<v.card → Fork s E v
namespace Fork
variable {s:L → Set K} {E:L → Set (K → ℝ)} {v:Finset L}
lemma of_label {α:Type*} (f:L → α)
  (hne : ∃ l∈v, ∃ l'∈v,f l≠f l')
  (read : ∀ a, ∃ A,MeasurableSet A∧DependsOn (· ∈ A) (shared s v) ∧
   ∀ l∈v, ∀ x∈E l,x∈A ↔ f l=a):Fork s E v:=by
 obtain ⟨l,hl,l',hl',h⟩:=hne
 obtain ⟨A,m,d,hA⟩:=read (f l')
 exact ⟨A,{i | f i=f l'},m,d,⟨_,hl',rfl⟩,⟨_,hl,h⟩,hA⟩
end Fork
namespace Forkable
variable {s:L → Set K} {E:L → Set (K → ℝ)}
lemma mono (hf:Forkable s E) {F:L → Set (K → ℝ)} (h : ∀ l,F l⊆E l):
  Forkable s F:=by
 intro v hv
 obtain ⟨A,w,ma,d,he,he',p⟩:=hf v hv
 exact ⟨A,w,ma,d,he,he',fun l hl x hx => p l hl x (h l hx)⟩
lemma spend (hf:Forkable s E) (hg:Budget g)
  (μ:L → Measure (K → ℝ)) [∀ l,IsFiniteMeasure (μ l)]
  (m : ∀ l,MeasurableSet (E l)) (v:Finset L)
  (fit : ∀ l∈v,Fits g (s l) (fun b => (μ l).real (b∩E l))):
  ∑ l∈v,(μ l).real (E l)≤g []:=by
 classical
 let c (u:Finset L) (b:Set (K → ℝ)) := ∑ l∈u,(μ l).real (b∩E l)
 have ch (u):Charge (c u):=
  Charge.sum (fun l => (Charge.measure (μ l)).cut (m l)) u
 suffices hu : ∀ u⊆v,Fits g (shared s u) (c u) by
  simpa [box,c] using hu v (by rfl) [] on_nil
 intro u
 refine Finset.strongInductionOn u ?_
 intro z ih hz
 rcases lt_trichotomy 1 z.card with hb | hb | hb
 · obtain ⟨A,w,ma,d,he,he',p⟩:=hf z hb
   have part (y:Finset L) (hy:y ⊂ z):Fits g (shared s z) (c y):=by
    intro h on
    exact ih y hy (hy.1.trans hz) h (fun a ha => shared_anti hy.1 (on a ha))
   let t:=z.filter (· ∈ w)
   let t':=z.filter (¬ · ∈ w)
   have ht:t ⊂ z:=Finset.filter_ssubset.mpr he'
   have ht':t' ⊂ z:=Finset.filter_ssubset.mpr (by simpa using he)
   have eq:c z=fun b => c t (b∩A)+c t' (b∩Aᶜ):=by
    funext b
    unfold c
    rw [← Finset.sum_filter_add_sum_filter_not z (· ∈ w)]
    refine congrArg₂ (·+·) (Finset.sum_congr rfl fun l hl => ?_)
     (Finset.sum_congr rfl fun l hl => ?_)
    · obtain ⟨hz,hw⟩:=Finset.mem_filter.mp hl
      have sub:E l⊆A:=fun x hx => (p l hz x hx).mpr hw
      rw [inter_assoc,inter_eq_self_of_subset_right sub]
    · obtain ⟨hz,hw⟩:=Finset.mem_filter.mp hl
      have sub:E l⊆Aᶜ:=fun x hx hx' => hw ((p l hz x hx).mp hx')
      rw [inter_assoc,inter_eq_self_of_subset_right sub]
   rw [eq]
   exact (Switch.of_visible hg ma d).fits (ch _) (ch _) (part t ht) (part t' ht')
 · obtain ⟨l,rfl⟩:=Finset.card_eq_one.mp hb.symm
   intro h on
   have mem:l∈({l}:Finset L):=by simp
   simpa [c] using fit l (hz mem) h (fun a ha => on a ha l mem)
 · have:=Finset.card_eq_zero.mp (show z.card=0 by omega)
   subst z
   intro h _
   simpa [c] using hg.nonneg h
lemma kraft (hf:Forkable s E)
  (μ:L → Measure (K → ℝ)) [∀ l,IsProbabilityMeasure (μ l)]
  (m : ∀ l,MeasurableSet (E l)) (v:Finset L)
  (agree : ∀ l∈v, ∀ i∈v, ∀ A,MeasurableSet A →
   DependsOn (· ∈ A) (s l∩s i) → μ l A=μ i A):
  ∑ l∈v,(μ l).real (E l)≤1:=by
 classical
 let covered (h:History K) := ∃ l∈v,On h (s l)
 let g (h:History K):=
  if hc:covered h then (μ hc.choose).real (box h) else 0
 have aux (l) (hl:l∈v) (h) (on:On h (s l)):g h=(μ l).real (box h):=by
  have hc:covered h:=⟨_,hl,on⟩
  obtain ⟨hi,on'⟩:=hc.choose_spec
  rw [show g h=_ from dite_eq_left hc]
  exact congrArg ENNReal.toReal (agree _ hi _ hl _ (measurable_box h)
   (depends_box (fun a ha => ⟨on' a ha,on a ha⟩)))
 have nn : ∀ h,0≤g h:=by intro h; unfold g; split <;> simp [measureReal_nonneg]
 have hg:Budget g:=by
  refine ⟨nn,fun h k t => ?_⟩
  by_cases hc : ∃ l∈v,k∈s l∧On h (s l)
  · obtain ⟨l,hl,hk,on⟩:=hc
    rw [aux l hl h on,aux l hl _ (on_cons.mpr ⟨hk,on⟩)]
    rw [aux l hl _ (on_cons.mpr ⟨hk,on⟩), ← measureReal_union _ (measurable_box _)]
    · simp [box, ← inter_union_distrib_left]
    · exact disjoint_compl_right.mono inter_subset_right inter_subset_right
  · have van (b):g ((k,t,b)::h)=0:=by
     refine dite_eq_right ?_
     simpa [covered] using hc
    rw [van,van,add_zero]
    exact nn _
 have hi:g []≤1:=by unfold g; split <;> simp [box]
 refine (hf.spend hg μ m v ?_).trans hi
 intro l hl h on
 rw [aux l hl h on]
 exact measureReal_mono inter_subset_left
end Forkable
end BSD.H.Restrict.Prob
end CurveBSD
end
end
