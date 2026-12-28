import Conjectures.Goldbach.Bsd386Dispersion.Volume040
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.PowerSeries.Inverse
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
section
universe w v v' u u'
noncomputable section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Pi CategoryTheory.Subobject
namespace CurveBSD
open CurveBSD
namespace CategoryTheory.Pi
open CategoryTheory CategoryTheory.Pi
open Limits BSD.SharedCat
variable {I:Type w} {C:I → Type u} [∀ i,Category.{v} (C i)]
variable {X Y Z : ∀ i,C i}
private lemma eu {A:I → Type*} (p:(i:I) → A i → Prop)
  (h : ∃! x : ∀ i,A i, ∀ i,p i (x i)) (i:I):
  ∃! a,p i a:=by
 classical
 obtain ⟨x,hx,hu⟩:=h
 refine ⟨_,hx i,fun a ha => ?_⟩
 simpa using congrFun (hu (Function.update x i a)
  ((Function.forall_update_iff x p).mpr ⟨ha,fun j _ => hx j⟩)) i
variable {J:Type*} [Category* J] {F:J ⥤ ∀ i,C i}
section Limits
def coneMk (c : ∀ i,Cone (F ⋙ eval C i)):Cone F where
 pt i:=(c i).pt
 π:=
  { app:=fun j i => (c i).π.app j
    naturality:=fun _ _ f => funext fun i => (c i).π.naturality f }
def isLimitOfEval {c:Cone F} (h : ∀ i,IsLimit ((eval C i).mapCone c)):IsLimit c where
 lift s i:=(h i).lift ((eval C i).mapCone s)
 fac s j:=funext fun i => (h i).fac ((eval C i).mapCone s) j
 uniq s m hm:=funext fun i => (h i).uniq ((eval C i).mapCone s) (m i)
  (fun j => congrFun (hm j) i)
lemma hasLimit [∀ i,HasLimit (F ⋙ eval C i)]:HasLimit F:=
 .mk ⟨coneMk (fun _ => limit.cone _),isLimitOfEval fun _ => limit.isLimit _⟩
instance [∀ i,HasLimitsOfShape J (C i)]:HasLimitsOfShape J (∀ i,C i) where
 has_limit _:=hasLimit
instance [∀ i,HasFiniteLimits (C i)]:HasFiniteLimits (∀ i,C i) where
 out _:=inferInstance
instance evalPreservesLimits (i:I):PreservesLimitsOfSize (eval C i):=by
 classical
 refine ⟨fun {J} _ => ⟨fun {F} => ⟨fun {c} hc => ⟨.ofExistsUnique ?_⟩⟩⟩⟩
 intro s
 obtain ⟨s,rfl⟩ : ∃ t : ∀ j,Cone (F ⋙ eval C j),s=t i:=
  ⟨Function.update (fun j => (eval C j).mapCone c) i s,by rw [Function.update_self]⟩
 refine eu (fun j (l:(s j).pt ⟶ c.pt j) =>
  ∀ k,l ≫ c.π.app k j=(s j).π.app k) ?_ i
 refine ⟨hc.lift (coneMk s),fun j k => congrFun (hc.fac (coneMk s) k) j,fun l h =>
  hc.uniq (coneMk s) l fun k => funext fun j => h j k⟩
lemma mono_iff (f:X ⟶ Y):Mono f ↔ ∀ i,Mono (f i):=by
 constructor
 · intro _ i
   change Mono ((eval C i).map f)
   infer_instance
 · intro h
   constructor
   intro _ _ _ h'
   exact funext fun i => (cancel_mono (f i)).mp (congrFun h' i)
variable {A:Type*} [Category* A]
lemma preservesLimitOfEval (H:A ⥤ ∀ i,C i) (K:J ⥤ A)
  (h : ∀ i,PreservesLimit K (H ⋙ eval C i)):PreservesLimit K H where
 preserves hc:=⟨isLimitOfEval fun i => isLimitOfPreserves (H ⋙ eval C i) hc⟩
lemma preservesFiniteLimitsOfEval (H:A ⥤ ∀ i,C i)
  (h : ∀ i,PreservesFiniteLimits (H ⋙ eval C i)):PreservesFiniteLimits H where
 preservesFiniteLimits _:=⟨preservesLimitOfEval _ _ fun _ => inferInstance⟩
instance (H : ∀ i,A ⥤ C i) [∀ i,PreservesLimitsOfShape J (H i)]:
  PreservesLimitsOfShape J (Functor.pi' H):=
 ⟨fun {K} => preservesLimitOfEval _ _ fun i =>
  inferInstanceAs (PreservesLimit K (H i))⟩
instance (H : ∀ i,A ⥤ C i) [∀ i,PreservesFiniteLimits (H i)]:
  PreservesFiniteLimits (Functor.pi' H) where
 preservesFiniteLimits _:=inferInstance
variable {D:I → Type u'} [∀ i,Category.{v'} (D i)]
instance (H : ∀ i,C i ⥤ D i) [∀ i,PreservesLimitsOfShape J (H i)]:
  PreservesLimitsOfShape J (Functor.pi H):=
 inferInstanceAs (PreservesLimitsOfShape J (Functor.pi' fun i => eval C i ⋙ H i))
instance (H : ∀ i,C i ⥤ D i) [∀ i,PreservesFiniteLimits (H i)]:
  PreservesFiniteLimits (Functor.pi H) where
 preservesFiniteLimits _:=inferInstance
instance {K:Type*} (f:K → I):PreservesLimitsOfSize (comap C f):=
 ⟨fun {J} _ =>
  inferInstanceAs (PreservesLimitsOfShape J (Functor.pi' fun k => eval C (f k)))⟩
end Limits
section Colimits
def coconeMk (c : ∀ i,Cocone (F ⋙ eval C i)):Cocone F where
 pt i:=(c i).pt
 ι:=
  { app:=fun j i => (c i).ι.app j
    naturality:=fun _ _ f => funext fun i => (c i).ι.naturality f }
def isColimitOfEval {c:Cocone F} (h : ∀ i,IsColimit ((eval C i).mapCocone c)):IsColimit c where
 desc s i:=(h i).desc ((eval C i).mapCocone s)
 fac s j:=funext fun i => (h i).fac ((eval C i).mapCocone s) j
 uniq s m hm:=funext fun i => (h i).uniq ((eval C i).mapCocone s) (m i)
  (fun j => congrFun (hm j) i)
lemma hasColimit [∀ i,HasColimit (F ⋙ eval C i)]:HasColimit F:=
 .mk ⟨coconeMk (fun _ => colimit.cocone _),isColimitOfEval fun _ => colimit.isColimit _⟩
instance [∀ i,HasColimitsOfShape J (C i)]:HasColimitsOfShape J (∀ i,C i) where
 has_colimit _:=hasColimit
instance [∀ i,HasFiniteColimits (C i)]:HasFiniteColimits (∀ i,C i) where
 out _:=inferInstance
instance evalPreservesColimits (i:I):PreservesColimitsOfSize (eval C i):=by
 classical
 refine ⟨fun {J} _ => ⟨fun {F} => ⟨fun {c} hc => ⟨.ofExistsUnique ?_⟩⟩⟩⟩
 intro s
 obtain ⟨s,rfl⟩ : ∃ t : ∀ j,Cocone (F ⋙ eval C j),s=t i:=
  ⟨Function.update (fun j => (eval C j).mapCocone c) i s,by rw [Function.update_self]⟩
 refine eu (fun j (l:c.pt j ⟶ (s j).pt) =>
  ∀ k,c.ι.app k j ≫ l=(s j).ι.app k) ?_ i
 refine ⟨hc.desc (coconeMk s),fun j k => congrFun (hc.fac (coconeMk s) k) j,fun l h =>
  hc.uniq (coconeMk s) l fun k => funext fun j => h j k⟩
lemma epi_iff (f:X ⟶ Y):Epi f ↔ ∀ i,Epi (f i):=by
 constructor
 · intro _ i
   change Epi ((eval C i).map f)
   infer_instance
 · intro h
   constructor
   intro _ _ _ h'
   exact funext fun i => (cancel_epi (f i)).mp (congrFun h' i)
variable {A:Type*} [Category* A]
lemma preservesColimitOfEval (H:A ⥤ ∀ i,C i) (K:J ⥤ A)
  (h : ∀ i,PreservesColimit K (H ⋙ eval C i)):PreservesColimit K H where
 preserves hc:=⟨isColimitOfEval fun i => isColimitOfPreserves (H ⋙ eval C i) hc⟩
lemma preservesFiniteColimitsOfEval (H:A ⥤ ∀ i,C i)
  (h : ∀ i,PreservesFiniteColimits (H ⋙ eval C i)):PreservesFiniteColimits H where
 preservesFiniteColimits _:=⟨preservesColimitOfEval _ _ fun _ => inferInstance⟩
instance (H : ∀ i,A ⥤ C i) [∀ i,PreservesColimitsOfShape J (H i)]:
  PreservesColimitsOfShape J (Functor.pi' H):=
 ⟨fun {K} => preservesColimitOfEval _ _ fun i =>
  inferInstanceAs (PreservesColimit K (H i))⟩
instance (H : ∀ i,A ⥤ C i) [∀ i,PreservesFiniteColimits (H i)]:
  PreservesFiniteColimits (Functor.pi' H) where
 preservesFiniteColimits _:=inferInstance
variable {D:I → Type u'} [∀ i,Category.{v'} (D i)]
instance (H : ∀ i,C i ⥤ D i) [∀ i,PreservesColimitsOfShape J (H i)]:
  PreservesColimitsOfShape J (Functor.pi H):=
 inferInstanceAs (PreservesColimitsOfShape J (Functor.pi' fun i => eval C i ⋙ H i))
instance (H : ∀ i,C i ⥤ D i) [∀ i,PreservesFiniteColimits (H i)]:
  PreservesFiniteColimits (Functor.pi H) where
 preservesFiniteColimits _:=inferInstance
instance {K:Type*} (f:K → I):PreservesColimitsOfSize (comap C f):=
 ⟨fun {J} _ =>
  inferInstanceAs (PreservesColimitsOfShape J (Functor.pi' fun k => eval C (f k)))⟩
end Colimits
section Preadditive
variable [∀ i,Preadditive (C i)]
instance:Preadditive (∀ i,C i) :=
 { homGroup X Y:=inferInstanceAs (AddCommGroup (∀ i,X i ⟶ Y i))
 , add_comp _ _ _ f g h:=funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
 , comp_add _ _ _ f g h:=funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i) }
@[simp] lemma hom_zero_apply (i:I):(0:X ⟶ Y) i=0:=rfl
@[simp] lemma hom_add_apply (f g:X ⟶ Y) (i:I):(f+g) i=f i+g i:=rfl
@[simp] lemma hom_sub_apply (f g:X ⟶ Y) (i:I):(f-g) i=f i-g i:=rfl
@[simp] lemma hom_neg_apply (f:X ⟶ Y) (i:I):(-f) i = -f i:=rfl
instance (i:I):(eval C i).Additive where
 map_add:=by intros; rfl
@[simp] lemma hom_sum_apply {α:Type*} (s:Finset α) (f:α → (X ⟶ Y)) (i:I):
  (∑ j∈s,f j) i = ∑ j∈s,f j i:=
 (eval C i).map_sum _ _
lemma isZero_iff:IsZero X ↔ ∀ i,IsZero (X i):=by
 simp only [IsZero.iff_id_eq_zero]
 exact funext_iff
variable {A:Type*} [Category* A] [Preadditive A]
variable {D:I → Type u'} [∀ i,Category.{v'} (D i)] [∀ i,Preadditive (D i)]
instance (H : ∀ i,A ⥤ C i) [∀ i,(H i).Additive]:(Functor.pi' H).Additive where
 map_add:=funext fun i => (H i).map_add
instance (H : ∀ i,C i ⥤ D i) [∀ i,(H i).Additive]:(Functor.pi H).Additive where
 map_add:=funext fun i => (H i).map_add
instance {K:Type*} (f:K → I):(comap C f).Additive where
 map_add:=rfl
instance [∀ i,IsNormalMonoCategory (C i)]:IsNormalMonoCategory (∀ i,C i) where
 normalMonoOfMono f hf:=by
  have:=(mono_iff f).mp hf
  let n i:=normalMonoOfMono (f i)
  refine ⟨⟨fun i => (n i).Z,fun i => (n i).g,funext fun i => (n i).w,
   KernelFork.IsLimit.ofι' _ _ ?_⟩⟩
  intro _ k h
  let l i:=NormalMono.lift' (f i) (k i) (congrFun h i)
  exact ⟨fun i => (l i).1,funext fun i => (l i).2⟩
instance [∀ i,IsNormalEpiCategory (C i)]:IsNormalEpiCategory (∀ i,C i) where
 normalEpiOfEpi f hf:=by
  have:=(epi_iff f).mp hf
  let n i:=normalEpiOfEpi (f i)
  refine ⟨⟨fun i => (n i).W,fun i => (n i).g,funext fun i => (n i).w,
   CokernelCofork.IsColimit.ofπ' _ _ ?_⟩⟩
  intro _ k h
  let l i:=NormalEpi.desc' (f i) (k i) (congrFun h i)
  exact ⟨fun i => (l i).1,funext fun i => (l i).2⟩
end Preadditive
variable [∀ i,Abelian (C i)]
instance:Abelian (∀ i,C i) where
lemma exact_iff (S:ShortComplex (∀ i,C i)):
  S.Exact ↔ ∀ i,(S.map (eval C i)).Exact:=by
 refine ⟨fun h i => h.map _,fun h => ?_⟩
 simp only [ShortComplex.exact_iff_isZero_homology] at h ⊢
 exact isZero_iff.mpr fun i => (h i).of_iso (S.mapHomologyIso (eval C i)).symm
lemma shortExact_iff (S:ShortComplex (∀ i,C i)):
  S.ShortExact ↔ ∀ i,(S.map (eval C i)).ShortExact:=by
 refine ⟨fun h i => h.map_of_exact _,fun h => ?_⟩
 exact {
  exact:=(exact_iff S).mpr fun i => (h i).exact
  mono_f:=(mono_iff _).mpr fun i => (h i).mono_f
  epi_g:=(epi_iff _).mpr fun i => (h i).epi_g
 }
def shortComplex (S : ∀ i,ShortComplex (C i)):ShortComplex (∀ i,C i) where
 X₁ i:=(S i).X₁
 X₂ i:=(S i).X₂
 X₃ i:=(S i).X₃
 f i:=(S i).f
 g i:=(S i).g
 zero:=funext fun i => (S i).zero
@[simp] lemma shortComplex_eval (S : ∀ i,ShortComplex (C i)) (i:I):
  (shortComplex S).map (eval C i)=S i:=rfl
end CategoryTheory.Pi
namespace CategoryTheory.Subobject
open CategoryTheory CategoryTheory.Subobject
open Limits BSD.SharedCat
variable {I:Type w} {C:I → Type u} [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable {X Y : ∀ i,C i}
def evalPi (S:Subobject X) (i:I):Subobject (X i):=fmap (Pi.eval C i) S
lemma le_iff_evalPi {S T:Subobject X}:
  S≤T ↔ ∀ i,S.evalPi i≤T.evalPi i:=by
 simp only [evalPi]
 refine ⟨fun h i => fmap_mono _ h,fun h => ?_⟩
 simp only [fmap_eq_mk] at h
 let g i:=ofMkLEMk _ _ (h i)
 exact le_of_comm (fun i => g i)
  (funext fun i => ofMkLEMk_comp (h i))
lemma evalPi_ext {S T:Subobject X} (h : ∀ i,S.evalPi i=T.evalPi i):S=T:=
 le_antisymm (le_iff_evalPi.mpr fun i => (h i).le) (le_iff_evalPi.mpr fun i => (h i).ge)
def piArrow (S : ∀ i,Subobject (X i)):(fun i => (S i:C i)) ⟶ X:=
 fun i => (S i).arrow
omit [∀ i,Abelian (C i)] in
@[simp] lemma piArrow_apply (S : ∀ i,Subobject (X i)) (i:I):
  piArrow S i=(S i).arrow:=rfl
instance piArrow_mono (S : ∀ i,Subobject (X i)):Mono (piArrow S):=
 (Pi.mono_iff _).mpr fun i => inferInstanceAs (Mono (S i).arrow)
def pi (S : ∀ i,Subobject (X i)):Subobject X:=
 mk (piArrow S)
@[simp] lemma evalPi_pi (S : ∀ i,Subobject (X i)) (i:I):
  (pi S).evalPi i=S i:=by
 rw [evalPi,pi,fmap_mk]
 change imageSubobject (S i).arrow=_
 rw [imageSubobject_mono,mk_arrow]
@[simp] lemma pi_evalPi (S:Subobject X):pi S.evalPi=S:=
 evalPi_ext (evalPi_pi _)
@[simp] lemma pi_le_pi {S T : ∀ i,Subobject (X i)}:
  pi S≤pi T ↔ ∀ i,S i≤T i:=by
 rw [le_iff_evalPi]
 simp
def evalPiOrderIso (X : ∀ i,C i):Subobject X ≃o ∀ i,Subobject (X i) where
 toFun:=evalPi
 invFun:=pi
 left_inv:=pi_evalPi
 right_inv S:=funext (evalPi_pi S)
 map_rel_iff':=le_iff_evalPi.symm
@[simp] lemma evalPi_image (f:X ⟶ Y) (i:I):
  (imageSubobject f).evalPi i=imageSubobject (f i):=
 fmap_image (Pi.eval C i) f
@[simp] lemma evalPi_kernel (f:X ⟶ Y) (i:I):
  (kernelSubobject f).evalPi i=kernelSubobject (f i):=
 fmap_kernel (Pi.eval C i) f
@[simp] lemma evalPi_push (S:Subobject X) (f:X ⟶ Y) (i:I):
  (S.push f).evalPi i=(S.evalPi i).push (f i):=
 fmap_push (Pi.eval C i) f S
@[simp] lemma evalPi_pull (S:Subobject Y) (f:X ⟶ Y) (i:I):
  (S.pull f).evalPi i=(S.evalPi i).pull (f i):=
 fmap_pull (Pi.eval C i) f S
@[simp] lemma evalPi_top (i:I):(⊤:Subobject X).evalPi i=⊤:=
 fmap_top (Pi.eval C i)
@[simp] lemma evalPi_bot (i:I):(⊥:Subobject X).evalPi i=⊥:=
 fmap_bot (Pi.eval C i)
@[simp] lemma evalPi_sup (S T:Subobject X) (i:I):
  (S⊔T).evalPi i=S.evalPi i⊔T.evalPi i:=
 fmap_sup (Pi.eval C i) S T
@[simp] lemma evalPi_inf (S T:Subobject X) (i:I):
  (S⊓T).evalPi i=S.evalPi i⊓T.evalPi i:=
 fmap_inf (Pi.eval C i) S T
variable [∀ i,SubobjectComplete (C i)]
instance:SubobjectComplete (∀ i,C i) where
 exists_isLUB {X} s:=by
  refine ⟨pi (fun i => ⨆ x∈s,x.evalPi i), ?_, ?_⟩
  · intro x hx
    refine le_iff_evalPi.mpr fun i => ?_
    rw [evalPi_pi]
    exact le_iSup₂ (f:=fun x (_:x∈s) => x.evalPi i) x hx
  · intro y hy
    refine le_iff_evalPi.mpr fun i => ?_
    rw [evalPi_pi]
    exact iSup₂_le fun _ hx => le_iff_evalPi.mp (hy hx) i
end CategoryTheory.Subobject
end CurveBSD
end
end
noncomputable section
section
universe v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Subobject
namespace CurveBSD
open CurveBSD
namespace CategoryTheory.ObjectProperty
open CategoryTheory CategoryTheory.ObjectProperty
open Limits
variable {C:Type u} [Category.{v} C] [Abelian C] (P:ObjectProperty C)
lemma isClosedUnderFiniteProducts_of_biprod [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  (h : ∀ ⦃X Y⦄,P X → P Y → P (X ⊞ Y)):P.IsClosedUnderFiniteProducts:=by
 have:P.IsClosedUnderBinaryProducts:={
  limitsOfShape_le:=by
   rintro X ⟨p⟩
   let hc:=(IsLimit.postcomposeHomEquiv (diagramIsoPair _) _).symm p.isLimit
   exact P.prop_of_iso ((BinaryBiproduct.isLimit _ _).conePointUniqueUpToIso hc)
    (h (p.prop_diag_obj _) (p.prop_diag_obj _)) }
 exact .mk'
instance (priority:=50) [P.IsSerreClass]:P.IsClosedUnderFiniteProducts:=
 P.isClosedUnderFiniteProducts_of_biprod (fun _ _ a b => P.prop_biprod a b)
section
variable [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
 [P.IsClosedUnderFiniteProducts]
instance:PreservesFiniteLimits P.ι:=by
 have:=P.preservesKernels_ι
 exact P.ι.preservesFiniteLimits_of_preservesKernels
instance:PreservesFiniteColimits P.ι:=by
 have:=P.preservesCokernels_ι
 exact P.ι.preservesFiniteColimits_of_preservesCokernels
lemma mono_hom_iff {X Y:P.FullSubcategory} (f:X ⟶ Y):Mono f.hom ↔ Mono f:=
 ⟨P.ι.mono_of_mono_map,fun _ => inferInstanceAs (Mono (P.ι.map f))⟩
lemma epi_hom_iff {X Y:P.FullSubcategory} (f:X ⟶ Y):Epi f.hom ↔ Epi f:=
 ⟨P.ι.epi_of_epi_map,fun _ => inferInstanceAs (Epi (P.ι.map f))⟩
end
end CategoryTheory.ObjectProperty
namespace CategoryTheory.ObjectProperty
open CategoryTheory CategoryTheory.ObjectProperty
open Limits
variable {C:Type u} [Category.{v} C] (P:ObjectProperty C)
 {D:Type u'} [Category.{v'} D] (F:D ⥤ C) (h : ∀ X,P (F.obj X))
instance [PreservesFiniteLimits F]:PreservesFiniteLimits (P.lift F h):=by
 have:PreservesFiniteLimits (P.lift F h ⋙ P.ι):=inferInstanceAs (PreservesFiniteLimits F)
 exact preservesFiniteLimits_of_reflects_of_preserves _ P.ι
instance [PreservesFiniteColimits F]:PreservesFiniteColimits (P.lift F h):=by
 have:PreservesFiniteColimits (P.lift F h ⋙ P.ι):=inferInstanceAs (PreservesFiniteColimits F)
 exact preservesFiniteColimits_of_reflects_of_preserves _ P.ι
end CategoryTheory.ObjectProperty
namespace CategoryTheory.Subobject
open CategoryTheory CategoryTheory.Subobject
open Limits
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {P:ObjectProperty C} {X Y:P.FullSubcategory}
def ambient (S:Subobject X):Subobject X.obj:=S.fmap P.ι
lemma ambient_eq_image (S:Subobject X):
  S.ambient=imageSubobject S.arrow.hom:=rfl
lemma ambient_mk (f:X ⟶ Y) [Mono f]:
  (mk f).ambient=imageSubobject f.hom:=fmap_mk P.ι f
@[simp] theorem ambient_top:
  (⊤:Subobject X).ambient=⊤:=fmap_top P.ι
variable [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
 [P.IsClosedUnderFiniteProducts]
@[simp] theorem ambient_bot:
  (⊥:Subobject X).ambient=⊥:=fmap_bot P.ι
@[simp] theorem ambient_le_ambient (S T:Subobject X):
  S.ambient≤T.ambient ↔ S≤T:=fmap_le_fmap_iff P.ι S T
lemma ambient_injective:Function.Injective (ambient (X:=X)):=
 fmap_injective P.ι
lemma ambient_push (f:X ⟶ Y) (S:Subobject X):
  (S.push f).ambient=S.ambient.push f.hom:=fmap_push P.ι f S
lemma ambient_pull (f:X ⟶ Y) (T:Subobject Y):
  (T.pull f).ambient=T.ambient.pull f.hom:=fmap_pull P.ι f T
variable [P.IsClosedUnderSubobjects]
lemma ambient_surjective:Function.Surjective (ambient (X:=X)):=by
 intro T
 let Z:P.FullSubcategory:=⟨T,P.prop_of_mono T.arrow X.property⟩
 let f:Z ⟶ X:=ObjectProperty.homMk T.arrow
 have:Mono f:=(P.mono_hom_iff f).mp (inferInstanceAs (Mono T.arrow))
 refine ⟨mk f,(ambient_mk f).trans ?_⟩
 exact (imageSubobject_mono T.arrow).trans (mk_arrow T)
def ambientOrderIso (X:P.FullSubcategory):Subobject X ≃o Subobject X.obj where
 toEquiv:=Equiv.ofBijective ambient ⟨ambient_injective,ambient_surjective⟩
 map_rel_iff':=ambient_le_ambient _ _
def fromAmbient (X:P.FullSubcategory) (T:Subobject X.obj):Subobject X:=
 (ambientOrderIso X).symm T
lemma ambientOrderIso_apply (S:Subobject X):ambientOrderIso X S=S.ambient:=rfl
@[simp] theorem ambient_fromAmbient (X:P.FullSubcategory) (T:Subobject X.obj):
  (fromAmbient X T).ambient=T:=(ambientOrderIso X).apply_symm_apply T
@[simp] theorem fromAmbient_ambient (S:Subobject X):
  fromAmbient X S.ambient=S:=(ambientOrderIso X).symm_apply_apply S
open BSD.SharedCat
variable [SubobjectComplete C]
instance:SubobjectComplete P.FullSubcategory where
 exists_isLUB {X} s:=by
  refine ⟨fromAmbient X (SupSet.sSup (ambient '' s)), ?_, ?_⟩
  · intro T hT
    rw [← ambient_le_ambient,ambient_fromAmbient]
    exact le_sSup ⟨T,hT,rfl⟩
  · intro T hT
    rw [← ambient_le_ambient,ambient_fromAmbient]
    apply sSup_le_iff.mpr
    rintro _ ⟨S,hS,rfl⟩
    exact (ambient_le_ambient ..).mpr (hT hS)
end CategoryTheory.Subobject
end CurveBSD
end
section
universe w v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {I:Type w} {C:I → Type u} {D:Type u'}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
structure Transport (C:I → Type u) (D:Type u')
  [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)] [Category.{v'} D] [Abelian D] where
 P:ObjectProperty (∀ i,C i)
 [serre:P.IsSerreClass]
 F:P.FullSubcategory ⥤ D
 [leftExact:PreservesFiniteLimits F]
 [rightExact:PreservesFiniteColimits F]
namespace Transport
noncomputable instance projection1633L46p1:BsdAux.TypeOf (@serre) := @serre
noncomputable instance projection1633L46p2:BsdAux.TypeOf (@leftExact) := @leftExact
noncomputable instance projection1633L46p3:BsdAux.TypeOf (@rightExact) := @rightExact
variable (R:Transport C D)
instance:R.F.Additive:=R.F.additive_of_preserves_binary_products
structure Rep (X : ∀ i,C i) (A:D) where
 property:R.P X
 iso:R.F.obj ⟨X,property⟩ ≅ A
def canon (X : ∀ i,C i) (h:R.P X):R.Rep X (R.F.obj ⟨X,h⟩):=
 ⟨h,Iso.refl _⟩
namespace Rep
variable {R}
variable {X Y Z : ∀ i,C i} {A B E:D}
variable {x:R.Rep X A} {y:R.Rep Y B} {z:R.Rep Z E}
variable (x y)
abbrev family:R.P.FullSubcategory:=⟨X,x.property⟩
@[simp] lemma family_obj:x.family.obj=X:=rfl
def trans (e:A ≅ B):R.Rep X B:=
 ⟨x.property,x.iso ≪≫ e⟩
lemma trans_iso (e:A ≅ B):(x.trans e).iso=x.iso ≪≫ e:=rfl
def liftHom (f : ∀ i,X i ⟶ Y i):x.family ⟶ y.family:=
 ⟨f⟩
noncomputable def mapPacket (f : ∀ i,X i ⟶ Y i):
  { g:A ⟶ B // g=x.iso.inv ≫ R.F.map (x.liftHom y f) ≫ y.iso.hom }:=
 ⟨_,rfl⟩
def map (f : ∀ i,X i ⟶ Y i):A ⟶ B:=
 (x.mapPacket y f).1
lemma map_def (f : ∀ i,X i ⟶ Y i):
  x.map y f=x.iso.inv ≫ R.F.map (x.liftHom y f) ≫ y.iso.hom:=
 (x.mapPacket y f).2
structure Hom (f : ∀ i,X i ⟶ Y i) (a:A ⟶ B):Prop where
 eq:x.map y f=a
lemma hom_iff (f : ∀ i,X i ⟶ Y i) (a:A ⟶ B):
  x.Hom y f a ↔ x.map y f=a:=
 ⟨Hom.eq,Hom.mk⟩
lemma hom_map (f : ∀ i,X i ⟶ Y i):x.Hom y f (x.map y f):=⟨rfl⟩
def liftSub:(∀ i,Subobject (X i)) ≃o Subobject x.family:=
 ((Subobject.ambientOrderIso x.family).trans (Subobject.evalPiOrderIso X)).symm
lemma liftSub_symm (S:Subobject x.family):x.liftSub.symm S=S.ambient.evalPi:=rfl
noncomputable def cutPacket (S : ∀ i,Subobject (X i)):
  { T:Subobject A // T=((x.liftSub S).fmap R.F).push x.iso.hom }:=
 ⟨_,rfl⟩
def cut (S : ∀ i,Subobject (X i)):Subobject A:=
 (x.cutPacket S).1
lemma cut_def (S : ∀ i,Subobject (X i)):
  x.cut S=((x.liftSub S).fmap R.F).push x.iso.hom:=
 (x.cutPacket S).2
structure Sub (S : ∀ i,Subobject (X i)) (T:Subobject A):Prop where
 eq:x.cut S=T
lemma sub_iff (S : ∀ i,Subobject (X i)) (T:Subobject A):
  x.Sub S T ↔ x.cut S=T:=
 ⟨Sub.eq,Sub.mk⟩
variable {x y}
variable {f f' : ∀ i,X i ⟶ Y i} {a a':A ⟶ B}
variable {g : ∀ i,Y i ⟶ Z i} {b:B ⟶ E}
lemma Hom.unique (h:x.Hom y f a) (h':x.Hom y f a'):a=a':=
 h.eq.symm.trans h'.eq
lemma Hom.comp (h:x.Hom y f a) (k:y.Hom z g b):
  x.Hom z (fun i => f i ≫ g i) (a ≫ b):=by
 rw [hom_iff, ← h.eq, ← k.eq,map_def,map_def,map_def]
 change _ ≫ R.F.map (x.liftHom y f ≫ y.liftHom z g) ≫ _=_
 simp
lemma of_epi_comp (h:x.Hom y f a) [Epi a]
  (k:x.Hom z (fun i => f i ≫ g i) (a ≫ b)):y.Hom z g b:=
 ⟨(cancel_epi a).mp ((h.comp (y.hom_map z g)).unique k)⟩
lemma zero (x:R.Rep X A) (y:R.Rep Y B):x.Hom y (fun _ => 0) 0:=by
 rw [hom_iff,map_def]
 change _ ≫ R.F.map (0:x.family ⟶ y.family) ≫ _=_
 simp
lemma Hom.add (h:x.Hom y f a) (k:x.Hom y f' a'):
  x.Hom y (fun i => f i+f' i) (a+a'):=by
 rw [hom_iff, ← h.eq, ← k.eq,map_def,map_def,map_def]
 change _ ≫ R.F.map (x.liftHom y f+x.liftHom y f') ≫ _=_
 simp
def mapAddHom (x:R.Rep X A) (y:R.Rep Y B):(∀ i,X i ⟶ Y i) →+ (A ⟶ B) where
 toFun:=x.map y
 map_zero':=(x.zero y).eq
 map_add' f g:=((x.hom_map y f).add (x.hom_map y g)).eq
lemma Hom.comm (h:x.Hom y f a):
  R.F.map (x.liftHom y f) ≫ y.iso.hom=x.iso.hom ≫ a:=by
 rw [← h.eq,map_def,Iso.hom_inv_id_assoc]
lemma Hom.of_comm (h:R.F.map (x.liftHom y f) ≫ y.iso.hom=x.iso.hom ≫ a):
  x.Hom y f a:=by rw [hom_iff,map_def,h,Iso.inv_hom_id_assoc]
lemma Hom.mono (h:x.Hom y f a) [m : ∀ i,Mono (f i)]:Mono a:=by
 rw [← h.eq,map_def]
 have:Mono (x.liftHom y f):=(R.P.mono_hom_iff _).mp ((Pi.mono_iff _).mpr m)
 infer_instance
lemma Hom.epi (h:x.Hom y f a) [m : ∀ i,Epi (f i)]:Epi a:=by
 rw [← h.eq,map_def]
 have:Epi (x.liftHom y f):=(R.P.epi_hom_iff _).mp ((Pi.epi_iff _).mpr m)
 infer_instance
lemma Hom.isIso (h:x.Hom y f a) [∀ i,IsIso (f i)]:IsIso a:=
 (isIso_iff_mono_and_epi _).mpr ⟨h.mono,h.epi⟩
instance [∀ i,Mono (f i)]:Mono (x.map y f):=(x.hom_map y f).mono
instance [∀ i,Epi (f i)]:Epi (x.map y f):=(x.hom_map y f).epi
instance [∀ i,IsIso (f i)]:IsIso (x.map y f):=(x.hom_map y f).isIso
def mapIso (x:R.Rep X A) (y:R.Rep Y B) (e : ∀ i,X i ≅ Y i):A ≅ B:=
 asIso (x.map y (fun i => (e i).hom))
def changeIso (x:R.Rep X A) (y:R.Rep X B):A ≅ B:=
 x.iso.symm ≪≫ y.iso
lemma change (x:R.Rep X A) (y:R.Rep X B):
  x.Hom y (fun _ => 𝟙 _) (x.changeIso y).hom:=by
 rw [hom_iff,map_def]
 change _ ≫ R.F.map (𝟙 x.family) ≫ _=_
 rw [R.F.map_id,Category.id_comp]
 rfl
lemma hom_trans (x:R.Rep X A) (e:A ≅ B):
  x.Hom (x.trans e) (fun _ => 𝟙 _) e.hom:=by
 simpa [changeIso,trans_iso] using x.change (x.trans e)
lemma iso_injective {y:R.Rep X A} (e:x.iso=y.iso):x=y:=by
 cases x
 cases y
 cases e
 rfl
lemma Hom.trans_right (h:x.Hom y f a) (e:B ≅ E):
  x.Hom (y.trans e) f (a ≫ e.hom):=by
 simpa using h.comp (y.hom_trans e)
end Rep
end Transport
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
variable {C:Type*} [Category* C] [Abelian C] [Length C]
variable {X Y Z W:C}
variable [MonoidalCategory C] [Length.Multiplicative C]
lemma len_tensor_obj (X Y:C):len (X ⊗ Y)=len X*len Y:=
 Length.Multiplicative.len_tensor X Y
variable [TensorExact C]
lemma rk_tensorHom (f:X ⟶ Y) (g:Z ⟶ W):
  rk (f ⊗ₘ g)=rk f*rk g:=by
 rw [rk_eq_len_image f,rk_eq_len_image g]
 have h:f ⊗ₘ g =
   (factorThruImage f ⊗ₘ factorThruImage g) ≫ (image.ι f ⊗ₘ image.ι g):=by simp
 rw [h,rk_epi_comp,rk_of_mono,len_tensor_obj]
lemma rk_whiskerRight (f:X ⟶ Y) (W:C):
  rk (f ▷ W)=rk f*len W:=by simpa using rk_tensorHom f (𝟙 W)
lemma size_tensor (S:Subobject X) (T:Subobject Y):
  size (S.tensor T)=size S*size T:=by
 rw [Subobject.tensor,size_imageSubobject,rk_tensorHom,rk_arrow,rk_arrow]
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z:Sch R}
def LineBundle.setoid (X:Sch R):Setoid (LineBundle X) where
 r L M:=Nonempty (L.Iso M)
 iseqv:=⟨fun _ => ⟨.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩
def Sch.Pics (X:Sch R):=Quotient (LineBundle.setoid X)
namespace LineBundle
def cl (L:LineBundle X):X.Pics:=Quotient.mk _ L
variable {L M:LineBundle X}
lemma cl_eq:L.cl=M.cl ↔ Nonempty (L.Iso M):=Quotient.eq
lemma Iso.cl (e:L.Iso M):L.cl=M.cl:=cl_eq.mpr ⟨e⟩
end LineBundle
namespace Sch.Pics
lemma induction {P:X.Pics → Prop} (c:X.Pics) (h : ∀ L:LineBundle X,P L.cl):
  P c:=Quotient.inductionOn c h
def rep (c:X.Pics):LineBundle X:=Quotient.out c
@[simp] lemma cl_rep (c:X.Pics):c.rep.cl=c:=Quotient.out_eq c
instance:Zero X.Pics:=⟨(1:LineBundle X).cl⟩
instance:Add X.Pics:=⟨Quotient.map₂ (· * ·)
 (fun _ _ ⟨e⟩ _ _ ⟨d⟩ => ⟨e.tensor d⟩)⟩
instance:Neg X.Pics:=⟨Quotient.map (·⁻¹) (fun _ _ ⟨e⟩ => ⟨e.dual⟩)⟩
open LineBundle.Iso in
instance:AddCommGroup X.Pics :=
 { nsmul:=nsmulRec
 , zsmul:=zsmulRec
 , add_assoc a b c:=by
    induction a using induction; induction b using induction; induction c using induction
    exact (assoc ..).cl
 , add_comm a b:=by
    induction a using induction; induction b using induction; exact (LineBundle.Iso.comm ..).cl
 , zero_add a:=by induction a using induction; exact (lid ..).cl
 , add_zero a:=by induction a using induction; exact (rid ..).cl
 , neg_add_cancel a:=by induction a using induction; exact (invMul ..).cl }
end Sch.Pics
namespace Sch
def NatHom.pullCls (u:X ⟶ Y):Y.Pics →+ X.Pics where
 toFun:=Quotient.map (·.pull u) (fun _ _ ⟨e⟩ => ⟨e.pull u⟩)
 map_zero':=rfl
 map_add' x y:=by induction x using Pics.induction; induction y using Pics.induction; rfl
def bcCls (X:Sch R) (a:R →+* S):X.Pics →+ (X.bc a).Pics where
 toFun:=Quotient.map (·.bc a) (fun _ _ ⟨e⟩ => ⟨e.bc a⟩)
 map_zero':=rfl
 map_add' x y:=by induction x using Pics.induction; induction y using Pics.induction; rfl
@[simp] lemma id_pullCls (p:X.Pics):
  (𝟙 X:X ⟶ X).pullCls p=p:=by induction p using Pics.induction; rfl
@[simp] lemma pullCls_pullCls (u:X ⟶ Y) (v:Y ⟶ Z) (p:Z.Pics):
  u.pullCls (v.pullCls p)=(u ≫ v).pullCls p:=by induction p using Pics.induction; rfl
lemma bcCls_bcCls (a:R →+* S) (b:S →+* T) (p:X.Pics):
  (X.bc a).bcCls b (X.bcCls a p)=X.bcCls (b.comp a) p:=by
 induction p using Pics.induction; rfl
@[simp] lemma bcCls_pullCls (u:X ⟶ Y) (a:R →+* S) (p:Y.Pics):
  X.bcCls a (u.pullCls p)=(u.bc a).pullCls (Y.bcCls a p):=by
 induction p using Pics.induction; rfl
end Sch
namespace LineBundle
variable (L M:LineBundle X)
@[simp] lemma cl_one:(1:LineBundle X).cl=0:=rfl
@[simp] lemma cl_mul:(L*M).cl=L.cl+M.cl:=rfl
@[simp] lemma cl_inv:(L⁻¹).cl = - L.cl:=rfl
@[simp] lemma cl_pow (n:ℕ):(L^n).cl=n•L.cl:=by
 induction n <;> simp [LineBundle.pow_zero,LineBundle.pow_succ,add_smul, *]
@[simp] lemma cl_pull (u:Y ⟶ X):(L.pull u).cl=u.pullCls L.cl:=rfl
@[simp] lemma cl_bc (a:R →+* S):(L.bc a).cl=X.bcCls a L.cl:=rfl
lemma cl_eq_zero:L.cl=0 ↔ Nonempty (L.Iso 1):=cl_eq
end LineBundle
namespace GS
structure Var (G:GS R) (X:Sch R) where
 app {S:Type} [CommRing S] (f:R →+* S):X.pt f → G.pt f
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g) (x:X.pt f):
  app g (X.map i h x)=G.map i h (app f x)
namespace Var
variable {G H:GS R} (a b:G.Var X)
lemma ext {a b:G.Var X}
  (h : ∀ {S:Type} [CommRing S] (f:R →+* S) (x:X.pt f),
   a.app f x=b.app f x):a=b:=by
 cases a; cases b; congr; funext S _ f x; exact h _ _
def mor:X ⟶ G.space:=⟨a.app,a.naturality⟩
def ofMor (u:X ⟶ G.space):G.Var X:=⟨u.app,u.naturality⟩
instance:Zero (G.Var X):=⟨⟨fun _ _ => 0,by intros; simp⟩⟩
instance:Add (G.Var X):=⟨fun a b =>
 ⟨fun f x => a.app f x+b.app f x,by intros; simp [naturality]⟩⟩
instance:Neg (G.Var X):=⟨fun b =>
 ⟨fun f x => -b.app f x,by intros; simp [naturality]⟩⟩
instance:Sub (G.Var X):=⟨fun a b =>
 ⟨fun f x => a.app f x-b.app f x,by intros; simp [naturality]⟩⟩
instance:SMul ℕ (G.Var X):=⟨fun a b =>
 ⟨fun f x => a•b.app f x,by intros; simp [naturality]⟩⟩
instance:SMul ℤ (G.Var X):=⟨fun a b =>
 ⟨fun f x => a•b.app f x,by intros; simp [naturality]⟩⟩
instance:AddCommGroup (G.Var X):=Function.Injective.addCommGroup
 (fun (a:G.Var X) (S:Type) (_:CommRing S) => @a.app S _)
 (fun _ _ h => ext (by intro S c f x; exact congrFun (congrFun (congrFun (congrFun h S) c) f) x))
 rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
variable (f:R →+* S) (x:X.pt f)
@[simp] lemma ofMor_mor:ofMor a.mor=a:=rfl
@[simp] lemma mor_ofMor (u:X ⟶ G.space):(ofMor u).mor=u:=rfl
@[simp] lemma zero_app:(0:G.Var X).app f x=0:=rfl
@[simp] lemma add_app:(a+b).app f x=a.app f x+b.app f x:=rfl
@[simp] lemma neg_app:(-a).app f x = - a.app f x:=rfl
@[simp] lemma sub_app:(a-b).app f x=a.app f x-b.app f x:=rfl
@[simp] lemma nsmul_app (n:ℕ):(n•a).app f x=n•a.app f x:=rfl
@[simp] lemma zsmul_app (n:ℤ):(n•a).app f x=n•a.app f x:=rfl
def pullCls:G.space.Pics →+ X.Pics:=a.mor.pullCls
def precomp (u:X ⟶ Y):G.Var Y →+ G.Var X where
 toFun a:=ofMor (u ≫ a.mor)
 map_zero':=rfl
 map_add' _ _:=rfl
@[simp] lemma precomp_app (u:X ⟶ Y) (a:G.Var Y):
  (precomp u a).app f x=a.app f (u.app f x):=rfl
@[simp] lemma pull_pullCls (u:Y ⟶ X) (p:G.space.Pics):
  u.pullCls (a.pullCls p)=(precomp u a).pullCls p:=
 Sch.pullCls_pullCls u a.mor p
@[simp] lemma pullCls_pullCls (v:H.Var G.space) (p:H.space.Pics):
  a.pullCls (v.pullCls p)=(precomp a.mor v).pullCls p:=
 pull_pullCls v _ p
@[simp] lemma pullCls_pull (u:G.space ⟶ Y) (p:Y.Pics):
  a.pullCls (u.pullCls p)=(a.mor ≫ u).pullCls p:=
 Sch.pullCls_pullCls ..
@[simp] lemma precomp_id:precomp (𝟙 X) a=a:=rfl
@[simp] lemma precomp_precomp (u:Y ⟶ X) (v:Z ⟶ Y):
  precomp v (precomp u a)=precomp (v ≫ u) a:=rfl
def baseChange (f:R →+* S):G.Var X →+ (G.bc f).Var (X.bc f) where
 toFun a:=ofMor (a.mor.bc f)
 map_zero':=rfl
 map_add' _ _:=rfl
@[simp] lemma bcCls_pull (p:G.space.Pics):
  X.bcCls f (a.pullCls p) =
   (baseChange f a).pullCls (G.space.bcCls f p):=
 Sch.bcCls_pullCls _ _ _
@[simp] lemma bc_precomp (u:Y ⟶ X):
  baseChange f (precomp u a)=precomp (u.bc f) (baseChange f a):=rfl
def push (u:G ⟶ H):G.Var X →+ H.Var X where
 toFun a:=ofMor (a.mor ≫ u.space)
 map_zero':=ext fun f _ => map_zero (u.app f)
 map_add' _ _:=ext fun f _ => map_add (u.app f) _ _
@[simp] lemma push_app (u:G ⟶ H):(push u a).app f x=u.app f (a.app f x):=rfl
@[simp] lemma precomp_push (u:G ⟶ H) (v:Y ⟶ X):
  precomp v (push u a)=push u (precomp v a):=rfl
@[simp] lemma bc_push (u:G ⟶ H):
  baseChange f (push u a)=push (u.bc f) (baseChange f a):=rfl
def const:G.pts R →+ G.Var X where
 toFun y:={
  app:=fun f _ => G.map f (g:=f) rfl y
  naturality:=by intro _ _ _ _ f g i h x; subst g; rw [G.map_map] }
 map_zero':=ext fun _ _ => map_zero _
 map_add' _ _:=ext fun _ _ => map_add _ _ _
@[simp] lemma const_app (y:G.pts R):(const y).app f x=G.map f rfl y:=rfl
@[simp] lemma precomp_const (u:Y ⟶ X) (y:G.pts R):
  precomp u (const y)=const y:=rfl
@[simp] lemma bc_const (y:G.pts R):
  baseChange (X:=X) f (const y) =
   const (G:=G.bc f) (G.map f rfl y):=
 ext fun g _ => (G.map_map f (g:=f) rfl g rfl y).symm
variable (G X)
def gen:G.Var G.space:=ofMor (𝟙 _)
def fst (G:GS R) (X:Sch R):G.Var (G.space.prod X):=ofMor (Sch.prodFst ..)
def snd:G.Var (X.prod G.space):=ofMor (Sch.prodSnd ..)
variable {G X}
@[simp] lemma gen_app (y:G.pt f):(gen G).app f y=y:=rfl
@[simp] lemma gen_pullCls (p:G.space.Pics):(gen G).pullCls p=p:=
 Sch.id_pullCls p
@[simp] lemma precomp_gen:precomp a.mor (gen G)=a:=rfl
@[simp] lemma fst_app (y:(G.space.prod X).pt f):(fst G X).app f y=y.1:=rfl
@[simp] lemma snd_app (y:(X.prod G.space).pt f):(snd X G).app f y=y.2:=rfl
@[simp] lemma precomp_lift_fst (u:X ⟶ Y):
  precomp (Sch.prodLift a.mor u) (fst G Y)=a:=rfl
@[simp] lemma precomp_lift_snd (u:X ⟶ Y):
  precomp (Sch.prodLift u a.mor) (snd Y G)=a:=rfl
end Var
def Primitive (G:GS R) (p:G.space.Pics):Prop:=
 ∀ {X:Sch R} (a b:G.Var X),(a+b).pullCls p=a.pullCls p+b.pullCls p
namespace Primitive
open Var
variable {G:GS R} {p q:G.space.Pics}
lemma zero_pull (h:G.Primitive p):(0:G.Var X).pullCls p=0:=
 by simpa using (h (0:G.Var X) 0).symm
def eval (h:G.Primitive p) (X:Sch R):G.Var X →+ X.Pics where
 toFun a:=a.pullCls p
 map_zero':=h.zero_pull
 map_add':=h
end Primitive
end GS
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
variable {R S T K:Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
namespace LineMod
variable {M:LineMod S} {N:LineMod T}
def Generates (x:M):Prop := ∀ y:M, ∃ a:S,a•x=y
lemma Frame.generates (e:M.Frame):Generates e.val:=e.spans
namespace Generates
variable {x:M}
def frame (h:Generates x):M.Frame:=⟨x,h⟩
@[simp] theorem frame_val (h:Generates x):h.frame.val=x:=rfl
lemma ne_zero [Nontrivial S] (h:Generates x):x≠0:=by
 intro hz
 have:h.frame.val=0:=hz
 exact one_ne_zero (by rw [← h.frame.coord_val,this,map_zero])
lemma iff_coord (e:M.Frame):Generates x ↔ IsUnit (e.coord x):=by
 constructor
 · intro h; exact (h.frame.ratio e).isUnit
 · rintro ⟨u,hu⟩
   have:(u•e).val=x:=by rw [Frame.val_smul,hu,Frame.coord_smul_val]
   exact this ▸ (u•e).generates
lemma iff_ne_zero {M:LineMod K} {x:M}:Generates x ↔ x≠0:=by
 rw [iff_coord (Classical.ofNonempty:M.Frame)]
 simp
lemma of_map [IsLocalRing S] {i:S →+* T} [IsLocalHom i]
  (f:Trans i M N) (h:Generates (f x)):Generates x:=by
 let e:M.Frame:=Classical.ofNonempty
 rw [iff_coord e]
 apply isUnit_of_map_unit i
 rw [f.coord]
 exact (iff_coord _).mp h
end Generates
lemma tmul_eq_zero {M N:LineMod K} (x:M) (y:N):
  tmul x y=0 ↔ x=0∨y=0:=by
 let e:M.Frame:=Classical.ofNonempty
 let d:N.Frame:=Classical.ofNonempty
 rw [← (e.mul d).coord.injective.eq_iff]
 simp
end LineMod
namespace LineBundle
variable {X:Sch R} {L:LineBundle X}
variable {f:R →+* S} {g:R →+* T}
namespace Section
def SpansAt (s:L.Section) (x:X.pt f):Prop:=LineMod.Generates (s.app x)
lemma spansAt_field {f:R →+* K} (s:L.Section) (x:X.pt f):
  s.SpansAt x ↔ s.app x≠0:=LineMod.Generates.iff_ne_zero
namespace SpansAt
variable {s:L.Section} {x:X.pt f} {y:X.pt g}
def frame (h:s.SpansAt x):(L.fiber x).Frame:=⟨_,h⟩
@[simp] theorem val_frame (h:s.SpansAt x):h.frame.val=s.app x:=rfl
abbrev total (h:s.SpansAt x):L.Total f:=⟨x,h.frame⟩
@[simp] theorem coord (h:s.SpansAt x):h.total.coord s=1:=h.frame.coord_val
lemma of_map [IsLocalRing S] (i:S →+* T) [IsLocalHom i] (hi:i.comp f=g)
  (e:X.map i hi x=y) (h:s.SpansAt y):s.SpansAt x:=by
 apply LineMod.Generates.of_map (L.map i hi e)
 rw [s.naturality]
 exact h
lemma frame_map (h:s.SpansAt x) (h':s.SpansAt y)
  (i:S →+* T) (hi:i.comp f=g) (e:X.map i hi x=y):
  (L.map i hi e).frame h.frame=h'.frame:=
 LineMod.Frame.ext (s.naturality ..)
end SpansAt
end Section
open TensorProduct
variable {ι:Type*}
lemma span_eq_top_of_field (s:ι → L.Section) (x:X.pt f)
  (h : ∀ {K:Type} [Field K] (i:S →+* K), ∃ j,(s j).app (X.map i rfl x)≠0):
  Submodule.span S (Set.range (fun j => (s j).app x))=⊤:=by
 have hl {T:Type} [CommRing T] [IsLocalRing T] (i:S →+* T):
   ∃ j,(s j).SpansAt (X.map i rfl x):=by
  let k:=IsLocalRing.residue T
  obtain ⟨j,hj⟩:=h (k.comp i)
  exact ⟨_,Section.SpansAt.of_map k rfl (X.map_map ..) ((Section.spansAt_field ..).mpr hj)⟩
 refine Submodule.eq_top_of_localization_maximal
  (fun P _ => Localization.AtPrime P) _
  (fun P _ => TensorProduct.mk S (Localization.AtPrime P) _ 1) _ ?_
 intro P _
 rw [eq_top_iff]
 intro z _
 let i:=algebraMap S (Localization.AtPrime P)
 let e:=(L.map i rfl (x:=x) rfl).baseEquiv
 obtain ⟨j,hj⟩:=hl i
 obtain ⟨a,ha⟩:=hj (e z)
 have hz:a•((1:Localization.AtPrime P) ⊗ₜ[S] (s j).app x)=z:=by
  apply e.injective
  rw [map_smul,LineMod.Trans.baseEquiv_tmul,one_smul,(s j).naturality,ha]
 rw [← hz]
 apply Submodule.smul_mem
 rw [Submodule.mem_localized']
 exact ⟨(s j).app x,Submodule.subset_span ⟨j,rfl⟩,1,by rw [IsLocalizedModule.mk'_one]; rfl⟩
lemma Generated.field {s:ι → L.Section} (h:Generated s)
  {f:R →+* K} (x:X.pt f) : ∃ j,(s j).app x≠0:=by
 by_contra! hz
 have le:(⊤:Submodule K (L.fiber x))≤⊥:=by
  rw [← h x,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact hz j
 let e:(L.fiber x).Frame:=Classical.ofNonempty
 exact e.generates.ne_zero (le (Submodule.mem_top (x:=e.val)))
lemma Generated.of_field (s:ι → L.Section)
  (h : ∀ {K:Type} [Field K] {f:R →+* K} (x:X.pt f), ∃ j,(s j).app x≠0):
  Generated s:=fun x => span_eq_top_of_field s x (fun _ => h _)
lemma Generated.exists_spansAt {s:ι → L.Section} (h:Generated s)
  [IsLocalRing S] (x:X.pt f) : ∃ j,(s j).SpansAt x:=by
 obtain ⟨j,hj⟩:=h.field (X.map (IsLocalRing.residue S) rfl x)
 exact ⟨j,Section.SpansAt.of_map _ _ rfl ((Section.spansAt_field ..).mpr hj)⟩
lemma Generated.bc {s:ι → L.Section} (h:Generated s) (f:R →+* S):
  Generated (fun j => (s j).bc f):=
 fun x => h x
open CategoryTheory in
lemma Generated.pull {s:ι → L.Section} (h:Generated s) {Y:Sch R} (u:Y ⟶ X):
  Generated (fun j => (s j).pull u):=
 fun x => h (u.app _ x)
lemma Generated.coords {s:ι → L.Section} (h:Generated s) (u:L.Total f):
  Ideal.span (Set.range fun j => u.coord (s j))=⊤:=by
 have e:=congrArg (Submodule.map u.frame.coord.toLinearMap) (h u.point)
 rw [Submodule.map_span, ← Set.range_comp,Submodule.map_top,
  LinearEquiv.range] at e
 exact e
namespace Section
def Everywhere (s:L.Section):Prop:=
 ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f),s.SpansAt x
def Everywhere.iso {s:L.Section} (h:s.Everywhere):Iso L 1 where
 app x:=(h x).frame.coord
 naturality {_} {_} _ _ {_} {_} {x} {y} i hi e a:=by
  have H:=(L.map i hi e).coord (h x).frame a
  rw [(h x).frame_map (h y)] at H
  exact H
end Section
end LineBundle
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.Common.PS
open TensorProduct
structure Point (ι S:Type) [CommRing S] where
 ker:Submodule S (ι →₀ S)
 inv:Module.Invertible S ((ι →₀ S) ⧸ ker)
lemma Point.ext {ι S:Type} [CommRing S] {a₁ a₂:Point ι S}
  (h1:a₁.ker=a₂.ker):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Point.mk.injEq]
 exact h1
noncomputable instance projection339L24p1:BsdAux.TypeOf (@Point.inv) := @Point.inv
namespace Point
variable {ι S T U:Type} [CommRing S] [CommRing T] [CommRing U]
variable (x:Point ι S)
variable {M:LineMod S} {N:LineMod T}
def line:LineMod S:=LineMod.of S ((ι →₀ S) ⧸ x.ker)
def proj:(ι →₀ S) →ₗ[S] x.line:=x.ker.mkQ
def coord (i:ι):x.line:=x.proj (Finsupp.single i 1)
lemma ker_proj:x.proj.ker=x.ker:=x.ker.ker_mkQ
lemma proj_surjective:Function.Surjective x.proj:=x.ker.mkQ_surjective
lemma linearCombination_coord:
  Finsupp.linearCombination S x.coord=x.proj:=by ext; simp; rfl
lemma proj_eq_sum (v:ι →₀ S):x.proj v=v.sum fun i a => a•x.coord i:=by
 rw [← linearCombination_coord,Finsupp.linearCombination_apply]
lemma span:Submodule.span S (Set.range x.coord)=⊤:=by
 rw [← Finsupp.range_linearCombination,linearCombination_coord]
 exact LinearMap.range_eq_top.mpr x.proj_surjective
lemma ind {P:x.line → Prop} (z:x.line)
  (coord : ∀ i,P (x.coord i))
  (zero:P 0)
  (add : ∀ a b,P a → P b → P (a+b))
  (smul : ∀ (s:S) a,P a → P (s•a)):P z:=
 Submodule.span_induction (p:=fun a _ => P a)
  (by rintro _ ⟨i,rfl⟩; exact coord i)
  zero (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _)
  (show z∈Submodule.span S (Set.range x.coord) by rw [span]; trivial)
lemma eq_of_equiv (y:Point ι S) (e:x.line ≃ₗ[S] y.line)
  (h : ∀ i,e (x.coord i)=y.coord i):x=y:=by
 apply Point.ext
 rw [← ker_proj, ← ker_proj]
 ext v
 simp only [LinearMap.mem_ker,x.proj_eq_sum,y.proj_eq_sum]
 rw [← e.injective.eq_iff]
 simp [Finsupp.sum,h]
variable {x}
def Rep (x:Point ι S) (M:LineMod S) (v:ι → M):Prop:=
 ∃ e:x.line ≃ₗ[S] M, ∀ i,e (x.coord i)=v i
lemma rep_coord (x:Point ι S):x.Rep x.line x.coord:=⟨.refl .., fun _ => rfl⟩
namespace Rep
variable {v:ι → M} (h:x.Rep M v)
include h
def equiv:x.line ≃ₗ[S] M:=h.choose
@[simp] theorem equiv_coord (i:ι):h.equiv (x.coord i)=v i:=h.choose_spec i
lemma span:Submodule.span S (Set.range v)=⊤:=by
 simpa [Submodule.map_span, ← Set.range_comp,Function.comp_def]
  using congrArg (Submodule.map h.equiv.toLinearMap) x.span
lemma unique {y:Point ι S} (hy:y.Rep M v):x=y:=
 x.eq_of_equiv y (h.equiv.trans hy.equiv.symm) fun _ => by
  apply hy.equiv.injective
  simp
end Rep
lemma exists_rep (M:LineMod S) (v:ι → M) (hv:Submodule.span S (Set.range v)=⊤):
  ∃ x:Point ι S,x.Rep M v:=by
 rw [← Finsupp.range_linearCombination,LinearMap.range_eq_top] at hv
 let e:=LinearMap.quotKerEquivOfSurjective _ hv
 refine ⟨⟨_,Module.Invertible.congr e.symm⟩,e,fun i => ?_⟩
 change Finsupp.linearCombination S v (Finsupp.single i 1)=_
 simp
def of (M:LineMod S) (v:ι → M) (hv:Submodule.span S (Set.range v)=⊤):Point ι S:=
 (exists_rep M v hv).choose
lemma rep_of (M:LineMod S) (v:ι → M) (hv:Submodule.span S (Set.range v)=⊤):
  (of M v hv).Rep M v:=(exists_rep M v hv).choose_spec
def mkPts (v:ι → S) (h:Ideal.span (Set.range v)=⊤):Point ι S:=
 of 1 v h
def Maps (x:Point ι S) (f:S →+* T) (y:Point ι T):Prop:=
 ∃ u:x.line →ₛₗ[f] y.line, ∀ i,u (x.coord i)=y.coord i
lemma maps_id (x:Point ι S):x.Maps (.id S) x:=⟨LinearMap.id,fun _ => rfl⟩
variable {f:S →+* T} {y:Point ι T}
namespace Maps
def trans (h:x.Maps f y):LineMod.Trans f x.line y.line where
 linear:=h.choose
 spans:=by
  rw [eq_top_iff, ← y.span]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩; exact ⟨_,h.choose_spec i⟩
@[simp] theorem trans_coord (h:x.Maps f y) (i:ι):
  h.trans (x.coord i)=y.coord i:=h.choose_spec i
lemma comp (h:x.Maps f y) {g:T →+* U} {z:Point ι U} (h':y.Maps g z):
  x.Maps (g.comp f) z:=by
 obtain ⟨u,hu⟩:=h
 obtain ⟨v,hv⟩:=h'
 let:RingHomCompTriple f g (g.comp f):=⟨rfl⟩
 exact ⟨v.comp u,by simp [hu,hv]⟩
lemma rep (h:x.Maps f y) (u:LineMod.Trans f x.line N):
  y.Rep N (fun i => u (x.coord i)):=by
 let:=f.toAlgebra
 change x.Maps (algebraMap S T) y at h
 change LineMod.Trans (algebraMap S T) _ _ at u
 refine ⟨h.trans.baseEquiv.symm.trans u.baseEquiv,fun i => ?_⟩
 have:y.coord i=h.trans.baseEquiv (1 ⊗ₜ[S] x.coord i):=by simp
 rw [this,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
 simp
lemma unique (h:x.Maps f y) {y':Point ι T} (h':x.Maps f y'):y=y':=
 (h.rep h.trans).unique (h'.rep h.trans)
end Maps
lemma maps_of_rep {v:ι → M} {w:ι → N} (hx:x.Rep M v) (hy:y.Rep N w)
  (u:M →ₛₗ[f] N) (hu : ∀ i,u (v i)=w i):x.Maps f y:=
 ⟨hy.equiv.symm.toLinearMap.comp (u.comp hx.equiv.toLinearMap),fun i => by
  apply hy.equiv.injective
  simp [hu]⟩
lemma exists_maps (x:Point ι S) (f:S →+* T) : ∃ y,x.Maps f y:=by
 let:=f.toAlgebra
 let u:x.line →ₛₗ[algebraMap S T] T ⊗[S] x.line:=
  { TensorProduct.mk S T x.line 1 with
    map_smul':=fun r z => by
     rw [algebraMap_smul]
     exact (TensorProduct.mk S T x.line 1).map_smul _ _ }
 have hu:Submodule.span T (Set.range fun i => u (x.coord i))=⊤:=by
  apply top_unique
  rintro z -
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => exact Submodule.add_mem _ a b
  | tmul t a =>
    rw [show t ⊗ₜ[S] a=t•u a by change _=t•(1 ⊗ₜ[S] a); simp [smul_tmul']]
    apply Submodule.smul_mem
    induction a using x.ind with
    | coord i => exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha
 obtain ⟨y,hy⟩:=exists_rep (LineMod.of T (T ⊗[S] x.line)) _ hu
 exact ⟨y,maps_of_rep x.rep_coord hy u (fun _ => rfl)⟩
def map (x:Point ι S) (f:S →+* T):Point ι T:=(exists_maps x f).choose
lemma maps_map (x:Point ι S) (f:S →+* T):
  x.Maps f (x.map f):=(exists_maps x f).choose_spec
lemma map_eq_iff:x.map f=y ↔ x.Maps f y:=
 ⟨by rintro rfl; exact maps_map .., (x.maps_map f).unique⟩
@[simp] theorem map_id (x:Point ι S):x.map (.id S)=x:=
 map_eq_iff.mpr (maps_id x)
lemma map_map (x:Point ι S) (f:S →+* T) (g:T →+* U):
  (x.map f).map g=x.map (g.comp f):=
 ((maps_map x f).comp (maps_map _ g)).unique (maps_map ..)
lemma Rep.map {v:ι → M} (h:x.Rep M v) (u:LineMod.Trans f M N):
  (x.map f).Rep N (fun i => u (v i)):=by
 let g:LineMod.Trans f x.line N:=
  ⟨u.linear.comp h.equiv.toLinearMap,by
   rw [eq_top_iff, ← u.spans]
   apply Submodule.span_mono
   rintro _ ⟨y,rfl⟩
   obtain ⟨a,rfl⟩:=h.equiv.surjective y
   exact ⟨a,rfl⟩⟩
 rw [show (fun i => u (v i))=(fun i => g (x.coord i)) by
  funext i; rw [← h.equiv_coord]; rfl]
 exact (maps_map x f).rep g
variable (x)
def Coords (v:ι → S):Prop:=x.Rep 1 v
lemma coords_mkPts (v:ι → S) (h:Ideal.span (Set.range v)=⊤):
  (mkPts v h).Coords v:=rep_of 1 v h
lemma coords_frame (e:x.line.Frame):x.Coords (fun i => e.coord (x.coord i)):=
 ⟨e.coord,fun _ => rfl⟩
namespace Coords
variable {x} {v:ι → S} (h:x.Coords v)
include h
lemma span:Ideal.span (Set.range v)=⊤:=Rep.span h
lemma unique {x':Point ι S} (h':x'.Coords v):x=x':=Rep.unique h h'
def frame:x.line.Frame:=
 LineMod.Frame.ofEquiv (show x.line ≃ₗ[S] S from Rep.equiv h).symm
@[simp] theorem frame_coord (i:ι):h.frame.coord (x.coord i)=v i:=by
 symm
 rw [LineMod.Frame.eq_coord_iff]
 let e:x.line ≃ₗ[S] S:=Rep.equiv h
 change v i•e.symm 1=_
 apply e.injective
 simpa using (show e (x.coord i)=v i from h.equiv_coord i).symm
lemma map (f:S →+* T):(x.map f).Coords (fun i => f (v i)):=
 Rep.map h (LineMod.Trans.one f)
lemma cross {w:ι → S} (h':x.Coords w) (i j:ι):
  v i*w j=v j*w i:=by
 have H (k:ι):v k=w k*h.frame.coord h'.frame.val:=by
  rw [← smul_eq_mul, ← map_smul, ← h'.frame_coord,
   LineMod.Frame.coord_smul_val,frame_coord]
 rw [H i,H j]
 ring
end Coords
def InChart (i:ι):Prop:=LineMod.Generates (x.coord i)
variable {x}
lemma Coords.inChart_iff {v:ι → S} (h:x.Coords v) (i:ι):
  x.InChart i ↔ IsUnit (v i):=by
 rw [InChart,LineMod.Generates.iff_coord h.frame,h.frame_coord]
namespace InChart
variable {i:ι} (h:x.InChart i)
include h
def frame:x.line.Frame:=⟨_,h⟩
def normed (j:ι):S:=h.frame.coord (x.coord j)
@[simp] theorem self:h.normed i=1:=h.frame.coord_val
lemma coords:x.Coords h.normed:=x.coords_frame h.frame
lemma coords_iff (v:ι → S) (hi:v i=1):
  x.Coords v ↔ h.normed=v:=by
 constructor
 · intro hv
   funext j
   simpa [hi] using h.coords.cross hv j i
 · rintro rfl; exact h.coords
lemma map (f:S →+* T):(x.map f).InChart i:=
 ((h.coords.map f).inChart_iff i).mpr (by simp)
@[simp] theorem map_normed (f:S →+* T) (j:ι):
  (h.map f).normed j=f (h.normed j):=
 congrFun (((h.map f).coords_iff _ (by simp)).mp (h.coords.map f)) j
end InChart
lemma exists_inChart [IsLocalRing S] (x:Point ι S):
  ∃ i,x.InChart i:=by
 let e:x.line.Frame:=Classical.ofNonempty
 by_contra! h
 have le:(⊤:Ideal S)≤IsLocalRing.maximalIdeal S:=by
  rw [← (x.coords_frame e).span,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact mt ((x.coords_frame e).inChart_iff i).mpr (h i)
 exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique le)
lemma dual_extends (u:LineMod.Trans f M N) (d:Module.Dual S M):
  ∃ d':Module.Dual T N, ∀ z,d' (u z)=f (d z):=by
 let:=f.toAlgebra
 change LineMod.Trans (algebraMap S T) _ _ at u
 refine ⟨(((Algebra.linearMap S T).comp d).liftBaseChange T).comp
  u.baseEquiv.symm.toLinearMap,fun z => ?_⟩
 have:u.baseEquiv.symm (u z)=1 ⊗ₜ[S] z:=by
  apply u.baseEquiv.injective; simp
 simp [this]
 rfl
lemma inChart_of_dual_unit (f:S →+* T) (i:ι) (d:Module.Dual S x.line)
  (h:IsUnit (f (d (x.coord i)))):(x.map f).InChart i:=by
 let y:=x.map f
 obtain ⟨e,he⟩:=dual_extends (x.maps_map f).trans d
 specialize he (x.coord i)
 rw [Maps.trans_coord] at he
 rw [← he] at h
 obtain ⟨r,hr⟩:=isUnit_iff_exists_inv'.mp h
 have hh (t:T):e ((t*r)•y.coord i)=t:=by simp [y,mul_assoc,hr]
 have eb:=Module.Invertible.bijective_of_surjective (f:=e) (fun t => ⟨_,hh t⟩)
 exact fun a => ⟨_,eb.1 (hh (e a))⟩
lemma span_chart (x:Point ι S):
  Ideal.span {s:S | ∃ i,(x.map (algebraMap S (Localization.Away s))).InChart i}=⊤:=by
 rw [eq_top_iff]
 rintro a -
 obtain ⟨z,rfl⟩:=(Module.Invertible.bijective (R:=S) (M:=x.line)).2 a
 induction z with
 | add _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
 | tmul d b =>
   change d b∈_
   induction b using x.ind with
   | coord i =>
     exact Ideal.subset_span ⟨i,inChart_of_dual_unit _ i d
      (IsLocalization.Away.algebraMap_isUnit _)⟩
   | zero => simp
   | add _ _ h k => rw [map_add]; exact Ideal.add_mem _ h k
   | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
lemma eq_of_ker_le (x y:Point ι S) (h:x.ker≤y.ker):x=y:=
 (x.maps_id).unique ⟨x.ker.liftQ y.proj (by rw [ker_proj]; exact h),fun _ => rfl⟩
lemma trans_proj (h:x.Maps f y) (a:ι →₀ S):
  h.trans (x.proj a)=y.proj (a.mapRange f (map_zero _)):=by
 rw [proj_eq_sum,proj_eq_sum,Finsupp.sum_mapRange_index (by simp)]
 simp [Finsupp.sum]
lemma eq_of_detection (x y:Point ι S) (h : ∀ a:S,
  (∀ {T:Type} [CommRing T] (f:S →+* T),x.map f=y.map f → f a=0) → a=0):
  x=y:=by
 apply eq_of_ker_le
 rw [← ker_proj, ← ker_proj]
 intro a ha
 rw [LinearMap.mem_ker] at ha ⊢
 apply Module.eval_apply_injective S
 ext d
 change d (y.proj a)=d 0
 rw [map_zero]
 apply h
 intro T _ f e
 obtain ⟨d',hd⟩:=dual_extends (y.maps_map f).trans d
 rw [← hd,trans_proj, ← trans_proj (map_eq_iff.mp e),ha,map_zero,map_zero]
end Point
end PS
section
open TensorProduct
section Invertible
variable {R:Type} [CommRing R]
variable {M:Type} [AddCommGroup M] [Module R M]
private lemma contract_localized [Module.FinitePresentation R M]
  (S:Submonoid R) (A:Type) [CommRing A] [Algebra R A] [IsLocalization S A]
  [Module.Invertible A (A ⊗[R] M)]:
  Function.Bijective
   (IsLocalizedModule.map S (TensorProduct.mk R A _ 1) (Algebra.linearMap R A)
    (contractLeft R M)):=by
 let d:Module.Dual R M →ₗ[R] Module.Dual A (A ⊗[R] M):=
  IsLocalizedModule.mapExtendScalars S (TensorProduct.mk R A M 1) (Algebra.linearMap R A) A
 have hd:=IsLocalizedModule.isBaseChange S A d
 let e:=
  (AlgebraTensorModule.distribBaseChange R A (Module.Dual R M) M).trans
   (TensorProduct.congr hd.equiv (.refl _ _))
 have eq:IsLocalizedModule.map S (TensorProduct.mk R A _ 1) (Algebra.linearMap R A)
    (contractLeft R M) =
   ((contractLeft A (A ⊗[R] M)).comp e.toLinearMap).restrictScalars R:=by
  apply IsLocalizedModule.ext S (TensorProduct.mk R A _ 1)
   (IsLocalizedModule.map_units (Algebra.linearMap R A))
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply,IsLocalizedModule.map_apply,LinearMap.comp_apply]
  simp [e,IsBaseChange.equiv_tmul]
  exact (IsLocalizedModule.map_apply S (TensorProduct.mk R A _ 1) (Algebra.linearMap R A) x y).symm
 rw [eq]
 exact Module.Invertible.bijective.comp e.bijective
lemma invertible_of_localization_span (s:Set R) (hs:Ideal.span s=⊤)
  (h : ∀ r:s,Module.Invertible (Localization.Away r.1) (Localization.Away r.1 ⊗[R] M)):
  Module.Invertible R M:=by
 have:Module.FinitePresentation R M:=by
  refine Module.FinitePresentation.of_localizationSpan' s hs
   (Rₚ:=fun r => Localization.Away r.1)
   (fun r => TensorProduct.mk R (Localization.Away r.1) M 1) ?_
  intro r
  have:=h r
  exact Module.finitePresentation_of_projective _ _
 constructor
 refine bijective_of_isLocalized_span s hs _
  (fun r => TensorProduct.mk R (Localization.Away r.1) _ 1) _
  (fun r => Algebra.linearMap R (Localization.Away r.1)) _ ?_
 intro r
 have:=h r
 exact contract_localized ..
end Invertible
section Localization
variable {R A:Type} [CommRing R] [CommRing A] [Algebra R A]
private lemma inv_of_local {M:Type} [AddCommGroup M] [Module R M] {L:LineMod A}
  (S:Submonoid R) [IsLocalization S A]
  (f:M →ₛₗ[algebraMap R A] L)
  (hspan:Submodule.span A (Set.range f)=⊤)
  (htor : ∀ x,f x=0 → ∃ s∈S,s•x=0):
  Module.Invertible A (A ⊗[R] M):=by
 let:=Module.compHom L (algebraMap R A)
 let:IsScalarTower R A L:=⟨fun r a l =>
  (congrArg (· • l) (Algebra.smul_def r a)).trans (mul_smul _ _ _)⟩
 let f':M →ₗ[R] L:={ f with map_smul':=fun r x => f.map_smulₛₗ r x }
 let m:=TensorProduct.mk R A M 1
 let g:=f'.liftBaseChange A
 have gm (x):g (m x)=f x:=by simp [g,m]; rfl
 refine Module.Invertible.congr (LinearEquiv.ofBijective g ⟨?_,?_⟩).symm
 · rw [injective_iff_map_eq_zero]
   intro z hz
   obtain ⟨⟨x,s⟩,e⟩:=IsLocalizedModule.surj S m z
   change (s:R)•z=m x at e
   have hx:f x=0:=by rw [← gm, ← e,LinearMap.map_smul_of_tower,hz,smul_zero]
   obtain ⟨t,ht,htx⟩:=htor x hx
   apply IsLocalizedModule.smul_injective m s
   change (s:R)•z=(s:R)•0
   rw [smul_zero,e, ← m.map_zero,IsLocalizedModule.eq_iff_exists S m]
   exact ⟨⟨t,ht⟩,by rw [smul_zero]; exact htx⟩
 · rw [← LinearMap.range_eq_top,eq_top_iff, ← hspan,Submodule.span_le]
   rintro _ ⟨x,rfl⟩; exact ⟨_,gm x⟩
lemma LineMod.Trans.away_zero {M:LineMod R} {L:LineMod A}
  (t:Trans (algebraMap R A) M L) (x:M) (hx:t x=0)
  (r:R) [IsLocalization.Away r A] : ∃ n:ℕ,r^n•x=0:=by
 have e:TensorProduct.mk R A M 1 x=TensorProduct.mk R A M 1 0:=by
  apply t.baseEquiv.injective
  simpa using hx
 rw [IsLocalizedModule.eq_iff_exists (.powers r)] at e
 obtain ⟨⟨_,n,rfl⟩,e⟩:=e
 rw [smul_zero] at e
 exact ⟨_,e⟩
end Localization
namespace PS.Point
variable {ι R S T:Type} [CommRing R] [CommRing S] [CommRing T]
def evalLin (x:Point ι S) (f:R →+* S):(ι →₀ R) →ₛₗ[f] x.line:=
 let a:R →ₛₗ[f] S:={ f with map_smul':=f.map_mul }
 x.proj.comp (Finsupp.mapRange.linearMap a)
@[simp] theorem evalLin_single (x:Point ι S) (f:R →+* S) (i:ι):
  x.evalLin f (Finsupp.single i 1)=x.coord i:=by
 change x.proj (Finsupp.mapRange f (map_zero _) _)=_
 simp [coord]
lemma trans_evalLin {x:Point ι S} {y:Point ι T}
  {g:S →+* T} (h:x.Maps g y) (f:R →+* S) (a:ι →₀ R):
  h.trans (x.evalLin f a)=y.evalLin (g.comp f) a:=by
 change h.trans (x.proj _)=y.proj _
 rw [trans_proj]
 apply congrArg; ext; rfl
variable {s:Set R}
def Compatible (p : ∀ r:s,Point ι (Localization.Away r.1)):Prop:=
 ∀ (r t:s) {A:Type} [CommRing A]
  (f:Localization.Away r.1 →+* A)
  (g:Localization.Away t.1 →+* A),
  f.comp (algebraMap R _)=g.comp (algebraMap R _) →
   (p r).map f=(p t).map g
private lemma transfer (r:R) [Algebra R S] [IsLocalization.Away r S] [Algebra R T]
  (x:Point ι S) (y:Point ι T)
  (hc : ∀ {A:Type} [CommRing A] (f:S →+* A) (g:T →+* A),
   f.comp (algebraMap R S)=g.comp (algebraMap R T) → x.map f=y.map g)
  (A:Type) [CommRing A] [Algebra T A] [IsLocalization.Away (algebraMap R T r) A]
  (a:ι →₀ R) (h:x.evalLin (algebraMap R S) a=0):
  ∃ n:ℕ,y.evalLin (algebraMap R T) (r^n•a)=0:=by
 let u:=algebraMap R T r
 let g:=algebraMap T A
 have hu:IsUnit ((g.comp (algebraMap R T)) r):=IsLocalization.Away.algebraMap_isUnit u
 let f:S →+* A:=IsLocalization.Away.lift r hu
 have e:f.comp (algebraMap R _)=g.comp (algebraMap R _):=
  RingHom.ext (IsLocalization.Away.lift_eq r hu)
 have hz:(maps_map y g).trans (y.evalLin (algebraMap R _) a)=0:=by
  calc
   _=_:=trans_evalLin (maps_map y g) _ _
   _=(y.map g).evalLin (f.comp (algebraMap R S)) a:=by rw [e]
   _=_:=(trans_evalLin (map_eq_iff.mp (hc f g e)) _ _).symm
   _=0:=by rw [h,map_zero]
 simp only [map_smulₛₗ,map_pow]
 exact (maps_map y g).trans.away_zero _ hz u
lemma glue [Finite s] (hs:Ideal.span s=⊤)
  (p : ∀ r:s,Point ι (Localization.Away r.1)) (hp:Compatible p):
  ∃ x:Point ι R, ∀ r:s,x.map (algebraMap R _)=p r:=by
 let K := ⨅ r:s,LinearMap.ker ((p r).evalLin (algebraMap R _))
 let M:=(ι →₀ R) ⧸ K
 let g (r:s):M →ₛₗ[algebraMap R _] (p r).line:=
  K.liftQ ((p r).evalLin (algebraMap R _)) (iInf_le _ r)
 have ge (r:s) (i:ι):g r (K.mkQ (Finsupp.single i 1))=(p r).coord i:=
  evalLin_single ..
 refine ⟨⟨K,invertible_of_localization_span s hs (fun r =>
  inv_of_local (.powers r.1) (g r) ?_ ?_)⟩,fun r => map_eq_iff.mpr ⟨g r,ge r⟩⟩
 · rw [eq_top_iff, ← (p r).span]
   apply Submodule.span_mono
   rintro _ ⟨i,rfl⟩
   exact ⟨_,ge r i⟩
 intro x hx
 obtain ⟨a,rfl⟩:=K.mkQ_surjective x
 choose n hn using fun t => transfer r.1 (p r) (p t) (hp r t)
  (Localization.Away (algebraMap R (Localization.Away t.1) r.1)) a hx
 obtain ⟨b,hb⟩:=Finite.exists_le n
 refine ⟨_,⟨b,rfl⟩, ?_⟩
 rw [← map_smul, ← LinearMap.mem_ker,Submodule.ker_mkQ]
 dsimp [K]
 rw [Submodule.mem_iInf]
 intro t
 obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le (hb t)
 rw [e,add_comm,pow_add,mul_smul]
 exact Submodule.smul_mem _ _ (hn t)
lemma eq_of_away (hs:Ideal.span s=⊤) (x y:Point ι R)
  (h : ∀ r:s,x.map (algebraMap R (Localization.Away r.1)) =
   y.map (algebraMap R _)):x=y:=
 eq_of_detection x y fun a ha =>
  Module.eq_zero_of_isLocalized_span s hs _
   (fun r => Algebra.linearMap R (Localization.Away r.1)) a (fun r => ha _ (h r))
lemma patch (P : ∀ {S:Type} [CommRing S],(R →+* S) → Point ι S → Prop)
  (hcomp : ∀ {S T A:Type} [CommRing S] [CommRing T] [CommRing A]
   {i:R →+* S} {j:R →+* T} {x y},
   P i x → P j y → ∀ (f:S →+* A) (g:T →+* A),f.comp i=g.comp j →
    x.map f=y.map g)
  (hspan:Ideal.span {r:R | ∃ x,P (algebraMap R (Localization.Away r)) x}=⊤):
  ∃ x:Point ι R, ∀ {S:Type} [CommRing S] {i:R →+* S} {y},P i y → x.map i=y:=by
 obtain ⟨s,hs,he⟩:=(Ideal.span_eq_top_iff_finite _).mp hspan
 choose p hp using fun r:s =>
  (show ∃ x,P (algebraMap R (Localization.Away r.1)) x from hs r.2)
 obtain ⟨x,hx⟩:=glue he p (fun r t => hcomp (hp r) (hp t))
 refine ⟨x, ?_⟩
 intro S _ i y hy
 have him:Ideal.span (i '' s)=⊤:=by rw [← Ideal.map_span,he,Ideal.map_top]
 apply eq_of_away him
 rintro ⟨_,r,hr,rfl⟩
 suffices ∀ {A:Type} [CommRing A] (g:S →+* A),IsUnit ((g.comp i) r) →
   (x.map i).map g=y.map g from this _ (IsLocalization.Away.algebraMap_isUnit (i r))
 intro A _ g hu
 let f:Localization.Away r →+* _:=IsLocalization.Away.lift r hu
 have e:f.comp (algebraMap R _)=g.comp i:=RingHom.ext (IsLocalization.Away.lift_eq r hu)
 rw [map_map, ← e, ← map_map,hx ⟨r,hr⟩]
 exact hcomp (hp ⟨r,hr⟩) hy f g e
end PS.Point
end
end CurveBSD.BSD.Common
section
open Filter
namespace CurveBSD
open Filter Topology
open scoped ENNReal
namespace BSD.P2.Count
variable {σ:Scale}
private theorem log_mono_nat {n m : ℕ} (h : n ≤ m) : Real.log n ≤ Real.log m := by
 rcases n.eq_zero_or_pos with rfl | hn
 · rcases m.eq_zero_or_pos with rfl | hm
   · exact le_rfl
   · simpa using Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
 exact Real.log_le_log (by positivity) (by exact_mod_cast h)
private lemma log_nonneg_nat (n:ℕ):0≤Real.log n:=by
 simpa using log_mono_nat (Nat.zero_le n)
lemma tendsto_rate (σ:Scale) (a:ℕ → ℕ):
  Tendsto (fun n => ENNReal.ofReal (Real.log (a n)/σ.s n)) σ.f (𝓝 (rate σ a)):=
 (σ.u.map _).le_nhds_lim
lemma rate_mono {a b:ℕ → ℕ} (h:a ≤ᶠ[σ.f] b):rate σ a≤rate σ b:=by
 refine le_of_tendsto_of_tendsto (tendsto_rate σ a) (tendsto_rate σ b) ?_
 exact h.mono fun n hn => ENNReal.ofReal_le_ofReal <|
  div_le_div_of_nonneg_right (log_mono_nat hn) (σ.s_pos n).le
lemma rate_congr {a b:ℕ → ℕ} (h:a =ᶠ[σ.f] b):rate σ a=rate σ b:=
 le_antisymm (rate_mono h.le) (rate_mono h.ge)
lemma rate_const (σ:Scale) (n:ℕ):rate σ (fun _ => n)=0:=by
 apply tendsto_nhds_unique (tendsto_rate σ _)
 simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x:=Real.log n) |>.div_atTop σ.s_top)
lemma rate_of_tendsto {a:ℕ → ℕ} {t:ℝ}
  (h:Tendsto (fun n => Real.log (a n)/σ.s n) σ.f (𝓝 t)):rate σ a=ENNReal.ofReal t:=
 tendsto_nhds_unique (tendsto_rate _ _) (ENNReal.tendsto_ofReal h)
lemma tendsto_rate_real {a:ℕ → ℕ} (h:rate σ a ≠ ∞):
  Tendsto (fun n => Real.log (a n)/σ.s n) σ.f (𝓝 (rate σ a).toReal):=
 ((ENNReal.tendsto_toReal h).comp (tendsto_rate _ _)).congr fun _ =>
  ENNReal.toReal_ofReal (div_nonneg (log_nonneg_nat _) (σ.s_pos _).le)
lemma rate_mul {a b:ℕ → ℕ}
  (ha : ∀ᶠ n in σ.f,0<a n) (hb : ∀ᶠ n in σ.f,0<b n):
  rate σ (fun n => a n*b n)=rate σ a+rate σ b:=by
 apply tendsto_nhds_unique (tendsto_rate _ _)
 apply ((tendsto_rate σ a).add (tendsto_rate σ b)).congr'
 filter_upwards [ha,hb] with n ha' hb'
 rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div,
  ENNReal.ofReal_add (div_nonneg (log_nonneg_nat _) (σ.s_pos _).le)
   (div_nonneg (log_nonneg_nat _) (σ.s_pos _).le)]
lemma rate_max (σ:Scale) (a b:ℕ → ℕ):
  rate σ (fun n => max (a n) (b n))=max (rate σ a) (rate σ b):=by
 apply tendsto_nhds_unique (tendsto_rate _ _)
 refine ((tendsto_rate σ a).max (tendsto_rate σ b)).congr fun n => ?_
 have h:Monotone fun c:ℕ => ENNReal.ofReal (Real.log c/σ.s n):=fun _ _ h =>
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (log_mono_nat h) (σ.s_pos n).le)
 exact (h.map_max).symm
lemma rate_max_one (σ:Scale) (a:ℕ → ℕ):
  rate σ (fun n => max (a n) 1)=rate σ a:=by
 rw [rate_max _ _ (fun _ => 1),rate_const,max_eq_left zero_le]
lemma rate_mul_le (σ:Scale) (a b:ℕ → ℕ):
  rate σ (fun n => a n*b n)≤rate σ a+rate σ b:=by
 rw [← rate_max_one σ a, ← rate_max_one σ b, ← rate_mul]
 · exact rate_mono (Eventually.of_forall fun n =>
    Nat.mul_le_mul (le_max_left ..) (le_max_left ..))
 all_goals exact Eventually.of_forall fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
variable {I J A B C:ℕ → Type}
lemma cost_congr {x y : ∀ n,I n → A n} (h : ∀ᶠ n in σ.f,x n=y n):
  cost σ x=cost σ y:=
 rate_congr (h.mono fun _ hn => congrArg (fun z => (Set.range z).ncard) hn)
lemma cost_le_of_subset [∀ n,Finite (J n)] {x : ∀ n,I n → A n} {y : ∀ n,J n → A n}
  (h : ∀ᶠ n in σ.f,Set.range (x n)⊆Set.range (y n)):cost σ x≤cost σ y:=
 rate_mono (h.mono fun _ hn => Set.ncard_le_ncard hn (Set.finite_range _))
lemma cost_const (σ:Scale) (I:ℕ → Type) (x : ∀ n,A n):
  cost σ (fun n (_:I n) => x n)=0:=by
 refine le_antisymm ((rate_mono (Eventually.of_forall fun n => ?_)).trans
  (rate_const σ 1).le) zero_le
 rw [← Set.ncard_singleton (x n)]
 exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun _ => rfl) (Set.finite_singleton _)
section
variable (σ) [∀ n,Finite (I n)]
lemma cost_map_le (x : ∀ n,I n → A n) (f : ∀ n,A n → B n):
  cost σ (fun n i => f n (x n i))≤cost σ x:=by
 refine rate_mono (Eventually.of_forall fun n => ?_)
 dsimp only
 rw [Set.range_comp']
 exact Set.ncard_image_le (Set.finite_range _)
lemma cost_reindex_le (x : ∀ n,I n → A n) (f : ∀ n,J n → I n):
  cost σ (fun n j => x n (f n j))≤cost σ x:=by
 exact cost_le_of_subset (Eventually.of_forall fun n =>
  Set.range_subset_iff.mpr fun j => ⟨f n j,rfl⟩)
lemma cost_map₂_le (x : ∀ n,I n → A n) (y : ∀ n,I n → B n)
  (f : ∀ n,A n → B n → C n):
  cost σ (fun n i => f n (x n i) (y n i))≤cost σ x+cost σ y:=by
 apply (cost_map_le σ (fun n i => (x n i,y n i)) (fun n z => f n z.1 z.2)).trans
 refine (rate_mono (Eventually.of_forall fun n => ?_)).trans (rate_mul_le σ _ _)
 rw [← Set.ncard_prod]
 exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun i => ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩)
  ((Set.finite_range _).prod (Set.finite_range _))
variable [∀ n,AddGroup (A n)]
omit [∀ n,Finite (I n)] in
@[simp] theorem cost_zero:cost σ (0 : ∀ n,I n → A n)=0:=
 cost_const _ _ (fun _ => 0)
@[simp] theorem cost_neg (x : ∀ n,I n → A n):cost σ (-x)=cost σ x:=by
 have h (y : ∀ n,I n → A n):cost σ (-y)≤cost σ y:=
  cost_map_le _ y (fun _ z => -z)
 exact le_antisymm (h x) (by simpa using h (-x))
lemma cost_add_le (x y : ∀ n,I n → A n):
  cost σ (x+y)≤cost σ x+cost σ y:=
 cost_map₂_le _ x y fun _ => (· + ·)
end
lemma cost_eq_of_sub [∀ n,Finite (I n)] [∀ n,AddGroup (A n)]
  {x y : ∀ n,I n → A n} (h:cost σ (x-y)=0):cost σ x=cost σ y:=by
 apply le_antisymm
 · simpa [h] using cost_add_le σ (x-y) y
 · have:cost σ (y-x)=0:=by rw [← neg_sub,cost_neg,h]
   simpa [this] using cost_add_le σ (y-x) x
end BSD.P2.Count
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace LineMod
variable {M:LineMod S} {N:LineMod T} {i:S →+* T}
def unit:(1:LineMod S):=(1:S)
def tpow (x:M) (n:ℕ):(M^n).carrier:=
 Nat.rec (motive:=fun n => (M^n).carrier) unit (fun _ y => tmul y x) n
@[simp] theorem Frame.val_pow (e:M.Frame) (n:ℕ):(e.pow n).val=tpow e.val n:=by
 induction n with
 | zero => rfl
 | succ n ih => exact congrArg (tmul · e.val) ih
@[simp] theorem Frame.coord_pow (e:M.Frame) (x:M) (n:ℕ):
  (e.pow n).coord (tpow x n)=(e.coord x)^n:=by
 induction n with
 | zero => rw [show (e.coord x)^0=1 by simp]; exact coord_o (1:S)
 | succ n ih =>
   rw [pow_succ',mul_comm (e.coord x), ← ih]
   exact (e.pow n).coord_mul e (tpow x n) x
@[simp] theorem Trans.pow_tpow (f:Trans i M N) (x:M) (n:ℕ):
  f.pow n (tpow x n)=tpow (f x) n:=by
 induction n with
 | zero => exact map_one i
 | succ n ih =>
   exact ((f.pow n).tensor_tmul f _ _).trans (congrArg (tmul · _) ih)
def regrade (M:LineMod S) {m n:ℕ} (h:m=n):(M^m).LEq (M^n):=
 h ▸ LinearEquiv.refl _ _
def powMul (M:LineMod S) (m n:ℕ):((M^m)^n).LEq (M^(m*n)):=
 Nat.rec (motive:=fun n => ((M^m)^n).LEq (M^(m*n))) (.refl _ _)
  (fun n f => (tcongr f (.refl _ _)).trans (powAdd M (m*n) m)) n
@[simp] theorem Frame.map_powMul (e:M.Frame) (m n:ℕ):
  ((e.pow m).pow n).map (powMul M m n)=e.pow (m*n):=by
 induction n with
 | zero => rfl
 | succ n ih =>
   change ((((e.pow m).pow n).mul (e.pow m)).map
    (tcongr (powMul ..) (.refl _ _))).map (powAdd ..)=_
   rw [map_tcongr,ih,map_refl,map_powAdd]
   rfl
lemma Sq.powMul (f:Trans i M N) (m n:ℕ):
  Sq ((f.pow m).pow n) (f.pow (m*n)) (powMul ..) (powMul ..):=by
 induction n with
 | zero => intro; rfl
 | succ n ih => exact (ih.tensor refl).trans (powAdd (m*n) m)
end LineMod
namespace LineBundle
variable {X Y:Sch R} {L M:LineBundle X} {f:R →+* S} {g:R →+* T} {m n:ℕ}
namespace Iso
def regrade (L:LineBundle X) (h:m=n):Iso (L^m) (L^n) where
 app x:=LineMod.regrade (L.fiber x) h
 naturality:=by subst n; intros; rfl
@[simp] theorem regrade_refl:regrade L (rfl:m=m)=refl _:=rfl
def powMul (L:LineBundle X) (m n:ℕ):Iso ((L^m)^n) (L^(m*n)) where
 app x:=LineMod.powMul (L.fiber x) m n
 naturality i h e a:=LineMod.Sq.powMul (L.map i h e) m n a
end Iso
namespace Section
def const (a:R):(1:LineBundle X).Section where
 app {_} _ {f} _:=f a
 naturality _ h _:=DFunLike.congr_fun h a
def one:(1:LineBundle X).Section where
 app _:=LineMod.unit
 naturality i _ _:=map_one i
def pow (s:L.Section) (n:ℕ):(L^n).Section where
 app x:=LineMod.tpow (s.app x) n
 naturality i h e:=(LineMod.Trans.pow_tpow (L.map i h e) ..).trans (by rw [naturality])
def regrade (s:(L^m).Section) (h:m=n):(L^n).Section:=
 (Iso.regrade L h).sections s
def gmul (s:(L^m).Section) (t:(L^n).Section):(L^(m+n)).Section:=
 (Iso.powAdd L m n).sections (s.mul t)
def gpow (s:(L^m).Section) (n:ℕ):(L^(m*n)).Section:=
 (Iso.powMul L m n).sections (s.pow n)
end Section
namespace Total
def pow (u:L.Total f) (n:ℕ):(L^n).Total f:=
 ⟨u.point,u.frame.pow n⟩
@[simp] theorem point_pow (u:L.Total f) (n:ℕ):(u.pow n).point=u.point:=rfl
@[simp] theorem smul_pow (u:L.Total f) (a:Sˣ) (n:ℕ):
  (a•u).pow n=a^n•u.pow n:=
 congrArg (TotalRaw.mk _) (u.frame.smul_pow ..)
lemma map_pow (u:L.Total f) (i:S →+* T) (h:i.comp f=g) (n:ℕ):
  (L^n).mapTotal i h (u.pow n)=(L.mapTotal i h u).pow n:=
 congrArg (TotalRaw.mk _) ((L.map i h rfl).frame_pow ..)
def read (u:L.Total f):(L^n).Section →ₛₗ[f] S where
 toFun:=(u.pow n).coord
 map_add' _ _:=map_add (u.pow n).frame.coord _ _
 map_smul' _ _:=map_smul (u.pow n).frame.coord _ _
lemma read_eq (u:L.Total f) (s:(L^n).Section):
  u.read s=(u.pow n).coord s:=rfl
@[simp] theorem map_read (u:L.Total f) (i:S →+* T) (h:i.comp f=g) (s:(L^n).Section):
  (L.mapTotal i h u).read s=i (u.read s):=by
 rw [read_eq, ← map_pow,mapTotal_coord]
 rfl
@[simp] theorem smul_read (u:L.Total f) (a:Sˣ) (s:(L^n).Section):
  (a•u).read s=(↑(a⁻¹):S)^n*u.read s:=by
 rw [read_eq,smul_pow,smul_coord, ← inv_pow,Units.val_pow_eq_pow_val]
 rfl
@[simp] theorem read_smul (u:L.Total f) (a:R) (s:(L^n).Section):
  u.read (a•s)=f a*u.read s:=u.read.map_smul' ..
@[simp] theorem read_one (u:L.Total f):u.read (n:=0) .one=1:=
 LineMod.Frame.coord_o _
@[simp] theorem read_const (u:L.Total f) (a:R):u.read (n:=0) (.const a)=f a:=
 LineMod.Frame.coord_o _
@[simp] theorem read_regrade (u:L.Total f) (s:(L^m).Section) (h:m=n):
  u.read (s.regrade h)=u.read s:=by subst n; rfl
@[simp] theorem read_pow (u:L.Total f) (s:L.Section) (n:ℕ):
  u.read (s.pow n)=u.coord s^n:=
 u.frame.coord_pow _ _
@[simp] theorem read_mul (u:L.Total f) (s:(L^m).Section) (t:L.Section):
  u.read (n:=m+1) (s.mul t)=u.read s*u.coord t:=
 (u.pow m).frame.coord_mul u.frame _ _
@[simp] theorem read_gmul (u:L.Total f) (s:(L^m).Section) (t:(L^n).Section):
  u.read (s.gmul t)=u.read s*u.read t:=by
 change (u.frame.pow (m+n)).coord
  (LineMod.powAdd _ m n (LineMod.tmul (s.app u.point) (t.app u.point)))=_
 rw [← LineMod.Frame.map_powAdd,LineMod.Frame.coord_map,LineMod.Frame.coord_mul]
 rfl
lemma powMul_total (u:L.Total f) (m n:ℕ):
  (Iso.powMul L m n).total ((u.pow m).pow n)=u.pow (m*n):=
 congrArg (TotalRaw.mk _) (u.frame.map_powMul m n)
lemma read_powMul (u:L.Total f) (s:((L^m)^n).Section):
  u.read ((Iso.powMul L m n).sections s)=(u.pow m).read s:=by
 rw [read_eq, ← powMul_total,Iso.total_coord]
 rfl
@[simp] theorem read_gpow (u:L.Total f) (s:(L^m).Section) (n:ℕ):
  u.read (s.gpow n)=u.read s^n:=
 (u.read_powMul (s.pow n)).trans ((u.pow m).read_pow ..)
lemma iso_pow (e:Iso L M) (u:L.Total f) (n:ℕ):
  (e.pow n).total (u.pow n)=(e.total u).pow n:=
 congrArg (TotalRaw.mk _) (u.frame.map_powCongr ..)
@[simp] theorem iso_read (e:Iso L M) (u:L.Total f) (s:(L^n).Section):
  (e.total u).read ((e.pow n).sections s)=u.read s:=by
 rw [read_eq, ← iso_pow,Iso.total_coord]
 rfl
end Total
namespace Section
lemma ext_read {s t:(L^n).Section}
  (h : ∀ {S:Type} [CommRing S] [IsLocalRing S] {f:R →+* S}
   (u:L.Total f),u.read s=u.read t):
  s=t:=
 ext_local fun x =>
  let e:(L.fiber x).Frame:=Classical.ofNonempty
  (e.pow n).coord.injective (h ⟨x,e⟩)
@[simp] theorem regrade_rfl (s:(L^n).Section):s.regrade rfl=s:=rfl
@[simp] theorem gmul_zero (s:(L^m).Section):
  s.gmul (0:(L^n).Section)=0:=ext_read fun _ => by simp
@[simp] theorem zero_gmul (t:(L^n).Section):
  (0:(L^m).Section).gmul t=0:=ext_read fun _ => by simp
@[simp] theorem gmul_one (s:(L^m).Section):
  s.gmul (n:=0) .one=s:=
 ext_read (n:=m) fun u =>
  (u.read_gmul (n:=0) s .one).trans
   ((congrArg (u.read s * ·) u.read_one).trans (mul_one _))
def gmul' {d:ℕ} (s:(L^m).Section) (t:(L^n).Section) (h:m+n=d):(L^d).Section:=
 (s.gmul t).regrade h
end Section
@[simp] theorem Total.read_gmul' {d:ℕ} (u:L.Total f)
  (s:(L^m).Section) (t:(L^n).Section) (h:m+n=d):
  u.read (s.gmul' t h)=u.read s*u.read t:=
 (u.read_regrade _ _).trans (u.read_gmul _ _)
namespace Total
def coordLinear (u:L.Total f):L.Section →ₛₗ[f] S where
 toFun:=u.coord
 map_add' _ _:=map_add u.frame.coord _ _
 map_smul' _ _:=map_smul u.frame.coord _ _
@[simp] theorem coord_zero (u:L.Total f):u.coord 0=0:=map_zero u.coordLinear
@[simp] theorem coord_add (u:L.Total f) (s t:L.Section):
  u.coord (s+t)=u.coord s+u.coord t:=map_add u.coordLinear ..
@[simp] theorem coord_neg (u:L.Total f) (s:L.Section):
  u.coord (-s) = -u.coord s:=map_neg u.coordLinear ..
@[simp] theorem coord_sub (u:L.Total f) (s t:L.Section):
  u.coord (s-t)=u.coord s-u.coord t:=map_sub u.coordLinear ..
@[simp] theorem coord_smul (u:L.Total f) (a:R) (s:L.Section):
  u.coord (a•s)=f a*u.coord s:=u.coordLinear.map_smul' ..
@[simp] theorem coord_sum (u:L.Total f) {ι:Type*} (s:Finset ι) (v:ι → L.Section):
  u.coord (∑ i∈s,v i) = ∑ i∈s,u.coord (v i):=
 map_sum u.coordLinear v s
def ofPull (a:Y ⟶ X) (u:(L.pull a).Total f):L.Total f:=
 ⟨a.app _ u.point,u.frame⟩
end Total
def Section.mulLinear:L.Section →ₗ[R] M.Section →ₗ[R] (L*M).Section:=
 LinearMap.mk₂ R mul
  (fun _ _ _ => ext fun _ => TensorProduct.add_tmul ..)
  (fun _ _ _ => ext fun _ => (TensorProduct.smul_tmul' ..).symm)
  (fun _ _ _ => ext fun _ => TensorProduct.tmul_add ..)
  (fun _ _ _ => ext fun _ => TensorProduct.tmul_smul ..)
end LineBundle
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology
namespace Count
variable {σ:Scale}
lemma Scale.k_real (σ:Scale):Tendsto (fun n => (σ.k n:ℝ)) σ.f atTop:=
 tendsto_natCast_atTop_atTop.comp σ.k_top
structure Coords (σ:Scale) extends Index where
 fits:toIndex.Fits σ
namespace Coords
instance:CoeFun (Coords σ) (fun _ => ℕ → Type):=⟨fun c => c.val⟩
def volume (c:Coords σ):ℝ:=c.toIndex.volume σ
lemma tendsto (c:Coords σ):
  Tendsto (fun n => (σ.k n:ℝ)*c.card n/σ.s n) σ.f (𝓝 c.volume):=c.fits
lemma volume_nonneg (c:Coords σ):0≤c.volume:=
 ge_of_tendsto' c.tendsto fun n => by have:=σ.s_pos n; positivity
lemma volume_eq (c:Coords σ) {x:ℝ}
  (h:Tendsto (fun n => (σ.k n:ℝ)*c.card n/σ.s n) σ.f (𝓝 x)):
  c.volume=x:=tendsto_nhds_unique c.tendsto h
lemma small (c:Coords σ):
  Tendsto (fun n => (c.card n:ℝ)/σ.s n) σ.f (𝓝 0):=by
 apply (c.tendsto.div_atTop σ.k_real).congr
 intro n
 have:=σ.k_pos n
 rw [div_right_comm,mul_div_cancel_left₀ _ (by positivity)]
end Coords
namespace Index
variable {I:Index}
lemma fits_of_tendsto {x:ℝ}
  (h:Tendsto (fun n => (σ.k n:ℝ)*I.card n/σ.s n) σ.f (𝓝 x)):I.Fits σ:=
 by simpa only [Fits,volume,h.limUnder_eq]
lemma fits_of_bounded {B:ℝ}
  (h : ∀ᶠ n in σ.f,(σ.k n:ℝ)*I.card n/σ.s n≤B):I.Fits σ:=by
 let f (n:ℕ):=(σ.k n:ℝ)*I.card n/σ.s n
 have:Set.Icc 0 B∈(σ.u.map f).toFilter:=
  h.mono fun n hn => ⟨by have:=σ.s_pos n; positivity,hn⟩
 obtain ⟨x,-,hx⟩:=isCompact_Icc.ultrafilter_le_nhds (σ.u.map f) (le_principal_iff.mpr this)
 exact fits_of_tendsto hx
lemma fits_of_le (c:Coords σ) (h:I.card ≤ᶠ[σ.f] c.card):I.Fits σ:=by
 apply fits_of_bounded (B:=c.volume+1)
 filter_upwards [h,c.tendsto.eventually_le_const (show c.volume<c.volume+1 by simp)]
  with n hn hn'
 exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr hn) (by positivity)) (σ.s_pos n).le) hn'
end Index
namespace Scale
variable (σ:Scale)
def rad (n:ℕ) (h:ℝ):ℝ:=Real.exp ((σ.k n:ℝ)*h)
@[simp] theorem rad_zero (n):σ.rad n 0=1:=by simp [rad]
lemma rad_add (n) (x y):σ.rad n (x+y)=σ.rad n x*σ.rad n y:=by
 simp only [rad,mul_add,Real.exp_add]
lemma rad_pos (n) (x):0<σ.rad n x:=Real.exp_pos _
lemma rad_mono (n):Monotone (σ.rad n):=
 fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
lemma rad_top {x} (hx:0<x):Tendsto (fun n => σ.rad n x) σ.f atTop:=
 Real.tendsto_exp_atTop.comp (σ.k_real.atTop_mul_const' hx)
lemma le_rad {x} (hx:0<x) (C:ℝ) : ∀ᶠ n in σ.f,C≤σ.rad n x:=
 σ.rad_top hx |>.eventually (eventually_ge_atTop C)
lemma mul_rad_le {x y} (h:x<y) (C:ℝ):
  ∀ᶠ n in σ.f,C*σ.rad n x≤σ.rad n y:=by
 filter_upwards [σ.le_rad (sub_pos.mpr h) C] with n hn
 exact (mul_le_mul_of_nonneg_right hn (σ.rad_pos n x).le).trans (by
  rw [← rad_add,sub_add_cancel])
end Scale
def Slow (σ:Scale) (m:ℕ → ℕ):Prop:=
 ∀ ε:ℝ,0<ε → ∀ᶠ n in σ.f,(m n:ℝ)≤σ.rad n ε
namespace Slow
variable {a b:ℕ → ℕ}
lemma const (σ:Scale) (c:ℕ):Slow σ (fun _ => c):=
 fun _ h => σ.le_rad h _
lemma mono (h:Slow σ b) (h':a ≤ᶠ[σ.f] b):Slow σ a:=
 fun ε hε => ((h ε hε).and h').mono fun _ ⟨h1,h2⟩ => (Nat.cast_le.mpr h2).trans h1
lemma mul (ha:Slow σ a) (hb:Slow σ b):Slow σ (fun n => a n*b n):=by
 intro ε hε
 filter_upwards [ha _ (half_pos hε),hb _ (half_pos hε)] with n ha' hb'
 rw [Nat.cast_mul]
 exact (mul_le_mul ha' hb' (Nat.cast_nonneg _) (σ.rad_pos ..).le).trans (by
  rw [← Scale.rad_add,add_halves])
lemma iff_tendsto:
  Slow σ a ↔ Tendsto (fun n => Real.log (a n)/σ.k n) σ.f (𝓝 0):=by
 constructor
 · intro h
   apply Metric.tendsto_nhds.mpr
   intro ε hε
   filter_upwards [h _ (half_pos hε)] with n hn
   rcases (a n).eq_zero_or_pos with hz | hp
   · simpa [hz]
   have hk:0<(σ.k n:ℝ):=by exact_mod_cast σ.k_pos n
   rw [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg
    (Real.log_nonneg (by exact_mod_cast hp)) hk.le)]
   apply lt_of_le_of_lt _ (half_lt_self hε)
   rw [div_le_iff₀ hk,mul_comm,Real.log_le_iff_le_exp (by positivity)]
   exact hn
 · intro h ε hε
   filter_upwards [h.eventually_le_const hε] with n hn
   rcases (a n).eq_zero_or_pos with hz | hp
   · simpa [hz] using (σ.rad_pos n ε).le
   rwa [div_le_iff₀ (by exact_mod_cast σ.k_pos n),mul_comm,
    Real.log_le_iff_le_exp (by positivity)] at hn
end Slow
lemma Scale.slow_k (σ:Scale):Slow σ σ.k:=
 Slow.iff_tendsto.mpr (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp σ.k_real)
lemma Coords.slow (c:Coords σ):Slow σ c.card:=by
 intro ε hε
 filter_upwards [c.small.eventually_le_const zero_lt_one,σ.slow.eventually_le_const hε]
  with n hn hn'
 rw [div_le_one (σ.s_pos n)] at hn
 rw [div_le_iff₀ (by exact_mod_cast σ.k_pos n),mul_comm,
  Real.log_le_iff_le_exp (σ.s_pos n)] at hn'
 exact hn.trans hn'
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
def Pole.Valid (p:Pole) (F:Level):Prop:=p.IsPin∧p.AtLevel F
namespace Count
variable (σ:Scale) {I A:ℕ → Type}
structure Bound (F:Level) (p:Pole) (x : ∀ n,I n → Qbar):Prop where
 mem : ∀ᶠ n in σ.f, ∀ i,x n i∈F.toIntermediateField
 point (v:AbsPlace) (ε:ℝ) (hε:0<ε):
  ∀ᶠ n in σ.f, ∀ i,v.abs (x n i)≤σ.rad n (p (.inl v)+ε)
 outside : ∃ s:Finset (Place ℚ), ∀ᶠ n in σ.f, ∀ i (v:AbsPlace),
  v.base∉s → v.abs (x n i)≤1
def LocalBound {K:Type} [Norm K] (h:ℝ) (x : ∀ n,I n → K):Prop:=
 ∀ ε:ℝ,0<ε → ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ σ.rad n (h+ε)
variable {K:Type}
abbrev BB (F:Level) (p:Pole) (x : ∀ n,I n → A n → Qbar):Prop:=
 Bound σ F p (fun n (i:I n×A n) => x n i.1 i.2)
abbrev ScalarBound (F:Level) (p:Pole) (x:ℕ → Qbar):Prop:=
 Bound σ F p (fun n (_:Unit) => x n)
abbrev MatBound (F:Level) (p:Pole) (M : ∀ n,Matrix (I n) (A n) Qbar):Prop:=
 BB σ F p (fun n i j => M n i j)
abbrev LocalBB [Norm K] (h:ℝ) (x : ∀ n,I n → A n → K):Prop:=
 LocalBound σ h (fun n (i:I n×A n) => x n i.1 i.2)
abbrev LocalMatBound [Norm K] (h:ℝ) (M : ∀ n,Matrix (I n) (A n) K):Prop:=
 LocalBB σ h (fun n i j => M n i j)
abbrev Mat {σ:Scale} (c d:Coords σ) (k:Type:=Qbar):=
 ∀ n,Matrix (d n) (c n) k
abbrev Lists (i a:ℕ → Type) (k:Type:=Qbar) := ∀ n,i n → a n → k
def run {B:ℕ → Type} [Semiring K] [∀ n,Fintype (A n)]
  (M : ∀ n,Matrix (B n) (A n) K) (x:Lists I A K):Lists I B K:=
 fun n i => (M n).mulVec (x n i)
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
namespace Count
variable {σ:Scale} {I J A B:ℕ → Type}
namespace LocalBound
section
variable {h h':ℝ} {K:Type} [Norm K] {x : ∀ n,I n → K}
lemma mono (hx:LocalBound σ h x) (hh:h≤h'):LocalBound σ h' x:=by
 intro ε hε
 exact (hx ε hε).mono fun n hxn i =>
  (hxn i).trans (σ.rad_mono n (by gcongr))
lemma of_le {K':Type} [Norm K'] {y : ∀ n,I n → K'} (hx:LocalBound σ h x)
  (hy : ∀ᶠ n in σ.f, ∀ i, ‖y n i‖ ≤ ‖x n i‖):
  LocalBound σ h y:=by
 intro ε hε
 filter_upwards [hy,hx ε hε] with n hy hx i using (hy i).trans (hx i)
lemma reindex (hx:LocalBound σ h x) (f : ∀ n,J n → I n):
  LocalBound σ h (fun n j => x n (f n j)):=
 fun ε hε => (hx ε hε).mono fun _ hx _ => hx _
lemma of_const_mul {C:ℝ}
  (hx : ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ C*σ.rad n h):LocalBound σ h x:=by
 intro ε hε
 filter_upwards [hx,σ.mul_rad_le (show h<h+ε by linarith) C] with n hx hn i
 exact (hx i).trans hn
lemma of_exact (hx : ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ σ.rad n h):
  LocalBound σ h x:=
 of_const_mul (C:=1) (by simpa)
end
variable {h h':ℝ} {K:Type}
section
variable [SeminormedAddCommGroup K] {x y : ∀ n,I n → K}
lemma zero:LocalBound σ h (0 : ∀ n,I n → K):=
 of_exact (Eventually.of_forall fun _ _ => by simpa using (σ.rad_pos ..).le)
lemma neg (hx:LocalBound σ h x):LocalBound σ h (-x):=
 hx.of_le (by simp)
lemma add (hx:LocalBound σ h x) (hy:LocalBound σ h y):
  LocalBound σ h (x+y):=by
 intro ε hε
 filter_upwards [hx _ (half_pos hε),hy _ (half_pos hε),
  σ.mul_rad_le (show h+ε/2<h+ε by linarith) 2] with n hx hy h2 i
 exact (norm_add_le ..).trans ((add_le_add (hx i) (hy i)).trans (by rwa [← two_mul]))
lemma sub (hx:LocalBound σ h x) (hy:LocalBound σ h y):
  LocalBound σ h (x-y):=by rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma sum_inner [∀ n,Fintype (A n)] {z : ∀ n,I n×A n → K}
  (hz:LocalBound σ h z) (hA:Slow σ (fun n => Fintype.card (A n))):
  LocalBound σ h (fun n i => ∑ j,z n (i,j)):=by
 intro ε hε
 filter_upwards [hz _ (half_pos hε),hA _ (half_pos hε)] with n hz hA i
 refine (norm_sum_le_of_le _ (fun j _ => hz (i,j))).trans ?_
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 exact (mul_le_mul_of_nonneg_right hA (σ.rad_pos ..).le).trans (by
  rw [← Scale.rad_add]; apply le_of_eq; congr 1; ring)
lemma of_range (hx:LocalBound σ h x) {z : ∀ n,J n → K}
  (hz : ∀ᶠ n in σ.f, ∀ j,z n j=0∨z n j∈Set.range (x n)):
  LocalBound σ h z:=by
 intro ε hε
 filter_upwards [hx ε hε,hz] with n hx hz j
 rcases hz j with e | ⟨i,e⟩
 · rw [e,norm_zero]; exact (σ.rad_pos ..).le
 · rw [← e]; exact hx _
end
lemma mul [SeminormedRing K] {x y : ∀ n,I n → K}
  (hx:LocalBound σ h x) (hy:LocalBound σ h' y):
  LocalBound σ (h+h') (x*y):=by
 intro ε hε
 filter_upwards [hx _ (half_pos hε),hy _ (half_pos hε)] with n hx hy i
 rw [show h+h'+ε=(h+ε/2)+(h'+ε/2) by ring,Scale.rad_add]
 exact (norm_mul_le ..).trans (mul_le_mul (hx i) (hy i) (norm_nonneg _) (σ.rad_pos ..).le)
end LocalBound
namespace Bound
variable {F L:Level} {p q:Pole} {x y : ∀ n,I n → Qbar}
lemma mono (hx:Bound σ F p x) (h:p≤q):Bound σ F q x:=
 { hx with
   point:=fun v ε hε => (hx.point v ε hε).mono fun n hx i =>
    (hx i).trans (σ.rad_mono n (add_le_add_left (h _) _)) }
lemma extend (hx:Bound σ F p x) (h:F≤L):Bound σ L p x:=
 { hx with mem:=hx.mem.mono fun _ hx i => h (hx i) }
lemma abs_nonarch {v:AbsPlace} (hv:v.base ≠ .infinite ratInf):
  IsNonarchimedean v.abs:=by
 intro a b
 obtain ⟨F,ha⟩:=Level.exists_mem a
 obtain ⟨L,hb⟩:=Level.exists_mem b
 let M:=F⊔L
 let a':M:=⟨a,(show F≤M from le_sup_left) ha⟩
 let b':M:=⟨b,(show L≤M from le_sup_right) hb⟩
 change v.abs ↑(a'+b') ≤ max (v.abs a') (v.abs b')
 rw [v.abs_coe,v.abs_coe,v.abs_coe,map_add]
 rw [← v.below M] at hv
 generalize v.res M=w at *
 cases w with
 | infinite w =>
   exact (hv (congrArg Place.infinite (Subsingleton.elim ..))).elim
 | finite w =>
   exact IsUltrametricDist.norm_add_le_max (S:=w.Completion) _ _
lemma local_abs (hx:Bound σ F p x) (v:AbsPlace):
  letI:=v.abs.toNormedField
  LocalBound σ (p (.inl v)) x:=hx.point v
lemma of_range (hx:Bound σ F p x) {z : ∀ n,J n → Qbar}
  (hz : ∀ᶠ n in σ.f, ∀ j,z n j=0∨z n j∈Set.range (x n)):
  Bound σ F p z where
 mem:=by
  filter_upwards [hx.mem,hz] with n hx hz j
  rcases hz j with e | ⟨i,e⟩
  · rw [e]; exact zero_mem _
  · rw [← e]; exact hx _
 point v:=by
  let:=v.abs.toNormedField
  exact (hx.local_abs v).of_range hz
 outside:=by
  obtain ⟨s,h⟩:=hx.outside
  refine ⟨s, ?_⟩
  filter_upwards [h,hz] with n hx hz j v hv
  rcases hz j with e | ⟨i,e⟩
  · simp [e]
  · rw [← e]; exact hx _ _ hv
lemma congr (hx:Bound σ F p x) (hy : ∀ᶠ n in σ.f,x n=y n):
  Bound σ F p y:=
 hx.of_range (hy.mono fun _ h i => Or.inr ⟨i,congrFun h i⟩)
lemma reindex (hx:Bound σ F p x) (f : ∀ n,J n → I n):
  Bound σ F p (fun n j => x n (f n j)):=
 hx.of_range (Eventually.of_forall fun _ _ => Or.inr ⟨_,rfl⟩)
lemma zero:Bound σ F p (0 : ∀ n,I n → Qbar) where
 mem:=Eventually.of_forall fun _ _ => zero_mem _
 point v:=by let:=v.abs.toNormedField; exact LocalBound.zero (K:=Qbar) (I:=I)
 outside:=⟨∅, by simp⟩
lemma one:Bound σ F 0 (1 : ∀ n,I n → Qbar) where
 mem:=Eventually.of_forall fun _ _ => one_mem _
 point _ ε hε:=by
  filter_upwards [σ.le_rad hε 1] with n hn i
  simpa
 outside:=⟨∅, by simp⟩
lemma neg (hx:Bound σ F p x):Bound σ F p (-x) where
 mem:=hx.mem.mono fun _ h _ => neg_mem (h _)
 point v:=by let:=v.abs.toNormedField; exact (hx.local_abs v).neg
 outside:=by simpa using hx.outside
lemma add (hx:Bound σ F p x) (hy:Bound σ F p y):Bound σ F p (x+y) where
 mem:=(hx.mem.and hy.mem).mono fun _ h _ => add_mem (h.1 _) (h.2 _)
 point v:=by let:=v.abs.toNormedField; exact (hx.local_abs v).add (hy.local_abs v)
 outside:=by
  classical
  obtain ⟨s,hs⟩:=hx.outside
  obtain ⟨t,ht⟩:=hy.outside
  refine ⟨insert (.infinite ratInf) (s∪t), ?_⟩
  filter_upwards [hs,ht] with n hx hy i v hv
  simp only [Finset.mem_insert,Finset.mem_union,not_or] at hv
  exact (abs_nonarch hv.1 _ _).trans (max_le (hx i v hv.2.1) (hy i v hv.2.2))
lemma sub (hx:Bound σ F p x) (hy:Bound σ F p y):Bound σ F p (x-y):=by
 rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma mul (hx:Bound σ F p x) (hy:Bound σ F q y):Bound σ F (p+q) (x*y) where
 mem:=(hx.mem.and hy.mem).mono fun _ h _ => mul_mem (h.1 _) (h.2 _)
 point v:=by let:=v.abs.toNormedField; exact (hx.local_abs v).mul (hy.local_abs v)
 outside:=by
  classical
  obtain ⟨s,hs⟩:=hx.outside
  obtain ⟨t,ht⟩:=hy.outside
  refine ⟨s∪t, ?_⟩
  filter_upwards [hs,ht] with n hx hy i v hv
  simp only [Finset.mem_union,not_or] at hv
  rw [Pi.mul_apply,Pi.mul_apply,map_mul]
  exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (hx i v hv.1)) (hy i v hv.2)
lemma sum_inner [∀ n,Fintype (A n)] {z : ∀ n,I n×A n → Qbar}
  (hz:Bound σ F p z) (hA:Slow σ (fun n => Fintype.card (A n))):
  Bound σ F p (fun n i => ∑ j,z n (i,j)) where
 mem:=hz.mem.mono fun _ h _ => sum_mem fun _ _ => h _
 point v:=by let:=v.abs.toNormedField; exact (hz.local_abs v).sum_inner hA
 outside:=by
  classical
  obtain ⟨s,h⟩:=hz.outside
  refine ⟨insert (.infinite ratInf) s, ?_⟩
  filter_upwards [h] with n hz i v hv
  simp only [Finset.mem_insert,not_or] at hv
  exact Finset.sum_induction _ (fun a => v.abs a≤1)
   (fun _ _ h k => (abs_nonarch hv.1 _ _).trans (max_le h k)) (by simp)
   (fun _ _ => hz _ v hv.2)
end Bound
namespace BB
variable {F:Level} {p q:Pole}
variable {x y : ∀ n,I n → A n → Qbar}
lemma zero:BB σ F p (0 : ∀ n,I n → A n → Qbar):=
 Bound.zero (I:=fun n => I n×A n)
lemma mono (hx:BB σ F p x) (h:p≤q):BB σ F q x:=
 Bound.mono hx h
lemma add (hx:BB σ F p x) (hy:BB σ F p y):BB σ F p (x+y):=
 Bound.add hx hy
lemma sub (hx:BB σ F p x) (hy:BB σ F p y):BB σ F p (x-y):=
 Bound.sub hx hy
lemma reindex (hx:BB σ F p x) (f : ∀ n,J n → I n):
  BB σ F p (fun n j => x n (f n j)):=
 Bound.reindex hx (fun n (j:J n×A n) => (f n j.1,j.2))
end BB
namespace MatBound
variable {F:Level} {p q:Pole}
variable {x y : ∀ n,Matrix (I n) (A n) Qbar}
lemma zero:MatBound σ F p (0 : ∀ n,Matrix (I n) (A n) Qbar):=
 Bound.zero (I:=fun n => I n×A n)
lemma mono (hx:MatBound σ F p x) (h:p≤q):MatBound σ F q x:=
 Bound.mono hx h
lemma congr (hx:MatBound σ F p x) (h : ∀ᶠ n in σ.f,x n=y n):
  MatBound σ F p y:=
 Bound.congr hx (h.mono fun _ hn => by simp only [hn])
lemma add (hx:MatBound σ F p x) (hy:MatBound σ F p y):MatBound σ F p (x+y):=
 Bound.add hx hy
lemma neg (hx:MatBound σ F p x):MatBound σ F p (-x):=
 Bound.neg hx
variable [∀ n,Fintype (A n)]
lemma act {z:Lists J A Qbar} (hx:MatBound σ F p x) (hz:BB σ F q z)
  (hA:Slow σ (fun n => Fintype.card (A n))):
  BB σ F (p+q) (run x z):=
 Bound.sum_inner (Bound.mul
  (Bound.reindex hx (fun n (aji:(J n×I n)×A n) => (aji.1.2,aji.2)))
  (Bound.reindex hz (fun n (aji:(J n×I n)×A n) => (aji.1.1,aji.2)))) hA
lemma mul {z : ∀ n,Matrix (A n) (J n) Qbar} (hx:MatBound σ F p x)
  (hz:MatBound σ F q z) (hA:Slow σ (fun n => Fintype.card (A n))):
  MatBound σ F (p+q) (fun n => x n*z n):=
 Bound.sum_inner (Bound.mul
  (Bound.reindex hx (fun n (aij:(I n×J n)×A n) => (aij.1.1,aij.2)))
  (Bound.reindex hz (fun n (aij:(I n×J n)×A n) => (aij.2,aij.1.2)))) hA
end MatBound
namespace LocalBB
variable {K:Type} [SeminormedRing K] {p q:ℝ}
variable {x y : ∀ n,I n → A n → K}
lemma zero:LocalBB σ p (0 : ∀ n,I n → A n → K):=
 LocalBound.zero (K:=K) (I:=fun n => I n×A n)
lemma mono (hx:LocalBB σ p x) (h:p≤q):LocalBB σ q x:=
 LocalBound.mono hx h
lemma add (hx:LocalBB σ p x) (hy:LocalBB σ p y):LocalBB σ p (x+y):=
 LocalBound.add hx hy
lemma sub (hx:LocalBB σ p x) (hy:LocalBB σ p y):LocalBB σ p (x-y):=
 LocalBound.sub hx hy
lemma reindex (hx:LocalBB σ p x) (f : ∀ n,J n → I n):
  LocalBB σ p (fun n j => x n (f n j)):=
 LocalBound.reindex hx (fun n (j:J n×A n) => (f n j.1,j.2))
end LocalBB
namespace LocalMatBound
variable {K:Type} [SeminormedRing K] {p q:ℝ}
variable {x y : ∀ n,Matrix (I n) (A n) K}
lemma mono (hx:LocalMatBound σ p x) (h:p≤q):LocalMatBound σ q x:=
 LocalBound.mono hx h
variable [∀ n,Fintype (A n)]
lemma act {z:Lists J A K} (hx:LocalMatBound σ p x) (hz:LocalBB σ q z)
  (hA:Slow σ (fun n => Fintype.card (A n))):
  LocalBB σ (p+q) (run x z):=
 LocalBound.sum_inner (LocalBound.mul
  (LocalBound.reindex hx (fun n (aji:(J n×I n)×A n) => (aji.1.2,aji.2)))
  (LocalBound.reindex hz (fun n (aji:(J n×I n)×A n) => (aji.1.1,aji.2)))) hA
end LocalMatBound
section
variable [∀ n,DecidableEq (A n)]
lemma MatBound.one {F:Level}:
  MatBound σ F 0 (1 : ∀ n,Matrix (A n) (A n) Qbar):=
 (Bound.one (I:=fun _ => Unit)).of_range (Eventually.of_forall fun n i => by
  by_cases h:i.1=i.2 <;> simp [Matrix.one_apply,h])
end
section
variable {K:Type} [Ring K] [∀ n,Fintype (A n)] (M N : ∀ n,Matrix (B n) (A n) K)
variable (x y:Lists I A K)
@[simp] theorem run_zero:run M (0:Lists I A K)=0:=by
 funext n i; simp [run]
@[simp] theorem zero_run:run (0 : ∀ n,Matrix (B n) (A n) K) x=0:=by
 funext n i; simp [run]
lemma run_add:run M (x+y)=run M x+run M y:=by
 funext n i; simp [run,Matrix.mulVec_add]
lemma run_sub:run M (x-y)=run M x-run M y:=by
 funext n i; simp [run,Matrix.mulVec_sub]
lemma add_run:run (M+N) x=run M x+run N x:=by
 funext n i; simp [run,Matrix.add_mulVec]
lemma run_run [∀ n,Fintype (B n)] (D : ∀ n,Matrix (J n) (B n) K):
  run D (run M x)=run (fun n => D n*M n) x:=by
 funext n i; simp [run]
@[simp] theorem one_run [∀ n,DecidableEq (A n)]:
  run (1 : ∀ n,Matrix (A n) (A n) K) x=x:=by
 funext n i; simp [run]
end
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
namespace Count
variable (F:Level)
def toLevel:Qbar →ₗ[F] F:=(Algebra.linearMap F Qbar).leftInverse
@[simp] theorem toLevel_coe (x:F):toLevel F (x:Qbar)=x:=
 LinearMap.leftInverse_apply_of_inj (f:=Algebra.linearMap F Qbar)
  (LinearMap.ker_eq_bot.mpr Subtype.val_injective) x
lemma coe_toLevel {x:Qbar} (hx:x∈F.toIntermediateField):
  (toLevel F x:Qbar)=x:=
 congrArg Subtype.val (toLevel_coe F ⟨x,hx⟩)
variable (v:Place F)
def localize:Qbar →ₗ[F] v.Completion:=
 (Algebra.linearMap F v.Completion).comp (toLevel F)
@[simp] theorem localize_coe (x:F):
  localize F v (x:Qbar)=algebraMap F v.Completion x:=
 congrArg (algebraMap F v.Completion) (toLevel_coe F x)
@[simp] theorem localize_one:localize F v 1=1:=
 (localize_coe F v 1).trans (map_one _)
lemma norm_localize (a:AbsPlace) {x:Qbar} (hx:x∈F.toIntermediateField):
  ‖localize F (a.res F) x‖ = a.abs x:=by
 let b:F:=⟨x,hx⟩
 change ‖localize F (a.res F) (b:Qbar)‖ = a.abs (b:Qbar)
 rw [localize_coe,a.abs_coe b]
variable {I A B:ℕ → Type}
def localLists (x:Lists I A):Lists I A v.Completion:=
 fun n i j => localize F v (x n i j)
def localMat (M : ∀ n,Matrix (I n) (A n) Qbar):
  ∀ n,Matrix (I n) (A n) v.Completion:=
 fun n => (M n).map (localize F v)
variable {σ:Scale} {F} {p:Pole}
lemma Bound.loc {x : ∀ n,I n → Qbar} (hx:Bound σ F p x) (v:Place F):
  LocalBound σ (p.down F v) (fun n i => localize F v (x n i)):=by
 intro ε hε
 rw [Pole.down_eq]
 filter_upwards [hx.point (F.above v) ε hε,hx.mem] with n h hn i
 have : ‖localize F v (x n i)‖ = (F.above v).abs (x n i):=by
  have:=norm_localize F (F.above v) (hn i)
  rw [Level.res_above] at this
  exact this
 exact this.trans_le (h i)
lemma BB.loc {x:Lists I A} (hx:BB σ F p x) (v:Place F):
  LocalBB σ (p.down F v) (localLists F v x):=
 Bound.loc hx v
end Count
namespace Pole.Valid
variable {F L:Level} {p q:Pole}
lemma mono (hp:p.Valid F) (h:F≤L):p.Valid L:=
 ⟨hp.1,hp.2.mono h⟩
lemma zero:(0:Pole).Valid F:=⟨fun _ => rfl,AtLevel.zero _⟩
lemma H:Pole.H.Valid F:=⟨isPin_H,atLevel_H _⟩
lemma place (F:Level) (v:Place F):(Cell.place F v).pole.Valid F:=
 ⟨by simp,(Cell.place F v).atLevel⟩
lemma neg (hp:p.Valid F):(-p).Valid F:=
 ⟨fun z => by simp [hp.1 z],hp.2.neg⟩
lemma smul (hp:p.Valid F) (r:ℝ):(r•p).Valid F:=
 ⟨fun z => by simp [hp.1 z],hp.2.smul r⟩
lemma add (hp:p.Valid F) (hq:q.Valid F):(p+q).Valid F:=
 ⟨fun z => by simp [hp.1 z,hq.1 z],hp.2.add hq.2⟩
lemma sub (hp:p.Valid F) (hq:q.Valid F):(p-q).Valid F:=
 ⟨fun z => by simp [hp.1 z,hq.1 z],hp.2.sub hq.2⟩
lemma inf (hp:p.Valid F) (hq:q.Valid F):(p⊓q).Valid F:=
 ⟨fun z => by simp [hp.1 z,hq.1 z],hp.2.inf hq.2⟩
lemma sup (hp:p.Valid F) (hq:q.Valid F):(p⊔q).Valid F:=
 ⟨fun z => by simp [hp.1 z,hq.1 z],hp.2.sup hq.2⟩
end CurveBSD.BSD.P2.Pole.Valid
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Pole
lemma Pole.exists_valid_envelope (p:Pole):
  ∃ b:Pole,(∀ F,b.Valid F)∧0≤b ∧ ∀ v,p (.inl v)≤b (.inl v):=by
 obtain ⟨B,hB,h⟩:=p.exists_bound
 let s:=p.finite_baseSupport.toFinset
 let a := ∑ w∈s,Pole.atBase w
 have ha:0≤a:=Finset.sum_nonneg fun _ _ => atBase_nonneg _
 refine ⟨B•a, ?_,smul_nonneg hB ha, ?_⟩
 · intro F
   exact ⟨(IsPin.sum fun _ _ => isPin_atBase _).smul _,
    (AtLevel.sum fun _ _ => atLevel_atBase _ F).smul _⟩
 · intro v
   by_cases hv:p (.inl v)=0
   · rw [hv]
     exact (smul_nonneg hB ha) _
   · have hv':v.base∈s:=(Set.Finite.mem_toFinset _).mpr (mem_baseSupport hv)
     have hs:a (.inl v)=1:=by
      rw [sum_apply,Finset.sum_eq_single_of_mem v.base hv']
      · simp [atBase_inl]
      · intro w _ hw; simp [atBase_inl,Ne.symm hw]
     rw [smul_apply,hs,mul_one]
     exact le_trans (le_abs_self _) (h (.inl v))
namespace Count
variable (σ:Scale)
def Exact (F:Level) (p:Pole) (n:ℕ) (x:Qbar):Prop:=
 x∈F.toIntermediateField ∧ ∀ v:AbsPlace,v.abs x≤σ.rad n (p (.inl v))
variable {σ} {F:Level} {p q:Pole}
namespace Exact
variable {n:ℕ} {x y:Qbar}
lemma mono (hx:Exact σ F p n x) (h:p≤q):Exact σ F q n x:=
 ⟨hx.1,fun v => (hx.2 v).trans (σ.rad_mono _ (h _))⟩
lemma inf (hx:Exact σ F p n x) (hy:Exact σ F q n x):
  Exact σ F (p⊓q) n x:=by
 refine ⟨hx.1,fun v => ?_⟩
 rw [inf_apply,Monotone.map_min (σ.rad_mono _)]
 exact le_min (hx.2 _) (hy.2 _)
lemma zero:Exact σ F p n 0:=
 ⟨zero_mem _,fun v => by rw [map_zero]; exact (σ.rad_pos ..).le⟩
end Exact
variable {I:ℕ → Type} {x : ∀ n,I n → Qbar}
lemma Bound.of_exact (h : ∀ᶠ n in σ.f, ∀ i,Exact σ F p n (x n i)):
  Bound σ F p x where
 mem:=h.mono fun _ hn i => (hn i).1
 point v ε hε:=h.mono fun _ hn i =>
  ((hn i).2 v).trans (σ.rad_mono _ (le_add_of_nonneg_right hε.le))
 outside:=by
  refine ⟨_,h.mono (fun _ hn i v (hv:v.base∉p.finite_baseSupport.toFinset) => ?_)⟩
  have:p (.inl v)=0:=by_contra fun he =>
   hv ((Set.Finite.mem_toFinset _).mpr (mem_baseSupport he))
  simpa [this] using (hn i).2 v
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Real
open scoped Classical
namespace Pole
variable {ι:Type} [Fintype ι]
lemma vecGrowth_neg (x:ι → Qbar):
  vecGrowth (-x)=vecGrowth x:=by simp [vecGrowth]
lemma pin_vecGrowth (x:ι → Qbar):(vecGrowth x).IsPin:=by
 unfold vecGrowth
 dsimp
 split
 · exact Finset.sup'_induction _ _ (fun _ ha _ hb ↦ ha.sup hb) (fun _ _ ↦ isPin_growth _)
 · intro; rfl
lemma contact_symm (x y:ι → Qbar):
  contact x y=contact y x:=by
 unfold contact
 rw [add_comm _ (vecGrowth y), ← vecGrowth_neg (fun _:ι×ι ↦ _)]
 congr 3
 ext; simp; ring
lemma pin_contact (x y:ι → Qbar):(contact x y).IsPin:=by
 intro z
 rw [contact,posPart_apply,sub_apply,add_apply,pin_vecGrowth _ z,pin_vecGrowth _ z,pin_vecGrowth _ z]
 simp
lemma vecGrowth_max (v:AbsPlace) (x:ι → Qbar) {r:ℝ} (hr:0<r)
  (h : ∀ i,v.abs (x i)≤r) (hm : ∃ i,v.abs (x i)=r):
  vecGrowth x (.inl v)=log r:=by
 obtain ⟨i,hi⟩:=hm
 have mem:i∈Finset.univ.filter (fun j ↦ x j≠0):=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,fun e ↦ hr.ne (by rw [← hi,e,map_zero])⟩
 unfold vecGrowth; dsimp
 rw [dite_eq_left ⟨i,mem⟩]
 apply le_antisymm
 · refine Finset.sup'_induction _ _ (p:=fun p:Pole ↦ p (.inl v)≤log r) ?_ ?_
   · exact fun _ ha _ hb ↦ max_le ha hb
   · intro j hj
     rw [growth_inl]
     exact log_le_log (v.abs.pos (Finset.mem_filter.mp hj).2) (h j)
 · rw [← hi, ← growth_inl]
   exact Finset.le_sup' (f:=fun j ↦ growth (x j)) mem _
end Pole
namespace Pencil
variable (P:Pencil) (v:AbsPlace)
lemma depth_symm (x y:P.Point):P.depth x y=P.depth y x:=by
 rw [depth,depth,eq_comm (a:=x),Pole.contact_symm]
lemma chord_symm (x y:P.Point):P.chord v x y=P.chord v y x:=by
 rw [chord,chord,eq_comm (a:=x),contact,P.depth_symm]; rfl
lemma pin_depth (x y:P.Point):(P.depth x y).IsPin:=by
 unfold depth
 split
 · intro; rfl
 · exact Pole.pin_contact _ _
def coord (x:P.Point) (m:P.HMon P.very):=
 P.nVal v P.very x (P.uMon m.1)
lemma uVal_coord (x m):
  P.uVal x (P.uMon m.1)=P.normalizer v x^P.very*P.coord v x m:=by
 rw [coord,nVal_eq,mul_inv_cancel_left₀ (pow_ne_zero _ (P.normalizer_ne v x))]
lemma embedding_coord (x m):
  P.embeddingVec x m=P.normalizer v x^P.very*P.coord v x m:=by
 rw [embeddingVec_eq, ← uVal_uMon,uVal_coord]
lemma abs_coord (hv : ¬ v.IsArch) (x m):v.abs (P.coord v x m)≤1:=
 P.nVal_le_one v x hv (Grid.uMon_pure m) (P.whole_uMon v _)
def vx:P.HMon P.very:=⟨⟨P.unit,P.very,0⟩,by simp [PencilData.weight]⟩
def vy:P.HMon P.very:=⟨⟨P.unit,0,P.very⟩,by simp [PencilData.weight]⟩
lemma coord_vx (x):P.coord v x P.vx=P.nX v x^P.very:=by
 rw [coord,P.nVal_uMon]; simp [vx]
lemma coord_vy (x):P.coord v x P.vy=P.nY v x^P.very:=by
 rw [coord,P.nVal_uMon]; simp [vy]
lemma coord_one (x) : ∃ m,P.coord v x m=1:=by
 rcases P.chart v x with h | ⟨h,_⟩
 · exact ⟨_,by rw [P.coord_vy,h,one_pow]⟩
 · exact ⟨_,by rw [P.coord_vx,h,one_pow]⟩
namespace NA
variable {v} (hv : ¬ v.IsArch) {a b:Qbar}
lemma flip (v:AbsPlace) (a b:Qbar):v.abs (a-b)=v.abs (b-a):=by
 rw [← neg_sub,AbsoluteValue.map_neg]
include hv
lemma add (a b : Qbar) : v.abs (a+b) ≤ max (v.abs a) (v.abs b) :=
 AbsPlace.nonarch hv ..
lemma sub (a b : Qbar) : v.abs (a-b) ≤ max (v.abs a) (v.abs b) := by
 simpa [sub_eq_add_neg] using add hv a (-b)
lemma sub_eq (h:v.abs b<v.abs a):v.abs (a-b)=v.abs a:=by
 refine ((sub hv ..).trans (max_le le_rfl h.le)).antisymm ?_
 have t:=add hv (a-b) b
 rw [sub_add_cancel,le_max_iff] at t
 exact t.resolve_right (not_le.mpr h)
lemma eq (h:v.abs (a-b)<v.abs a):v.abs b=v.abs a:=by
 simpa using sub_eq hv h
lemma mul_sub {a b c d:Qbar} {M:ℝ} (ha:v.abs a≤1) (hd:v.abs d≤1)
  (hab:v.abs (a-b)≤M) (hcd:v.abs (c-d)≤M):
  v.abs (a*c-b*d)≤M:=by
 rw [show a*c-b*d=a*(c-d)+(a-b)*d by ring]
 refine (add hv ..).trans ?_
 rw [map_mul,map_mul]
 exact max_le ((mul_le_of_le_one_left (v.abs.nonneg _) ha).trans hcd)
  ((mul_le_of_le_one_right (v.abs.nonneg _) hd).trans hab)
lemma pow_sub {M:ℝ} (ha:v.abs a≤1) (hb:v.abs b≤1)
  (hab:v.abs (a-b)≤M) (k:ℕ):v.abs (a^k-b^k)≤M:=by
 induction k with
 | zero => simpa using (v.abs.nonneg _).trans hab
 | succ k ih =>
   rw [pow_succ,pow_succ]
   exact mul_sub hv (by rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) ha) hb ih hab
end NA
def wedge (x y:P.Point) (a b):=
 P.coord v x a*P.coord v y b-P.coord v x b*P.coord v y a
lemma vecGrowth_eq (hv : ¬ v.IsArch) (x):
  Pole.vecGrowth (P.embeddingVec x) (.inl v)=log (v.abs (P.normalizer v x^P.very)):=by
 apply Pole.vecGrowth_max _ _ (v.abs.pos (pow_ne_zero _ (P.normalizer_ne v x)))
 · intro i
   rw [embedding_coord,map_mul]
   exact mul_le_of_le_one_right (v.abs.nonneg _) (P.abs_coord v hv ..)
 · obtain ⟨m,hm⟩:=P.coord_one v x
   exact ⟨m,by rw [embedding_coord,hm,mul_one]⟩
variable {P v}
namespace IsFull
variable (h:P.IsFull) (hv : ¬ v.IsArch)
include h
lemma coord_ext (x y:P.Point) (c:Qbar)
  (he : ∀ m,P.coord v x m=c*P.coord v y m):x=y:=by
 refine h.ext x y ((P.normalizer v x^P.very*c)/(P.normalizer v y^P.very)) fun m ↦ ?_
 rw [P.uVal_coord v x,P.uVal_coord v y,he, ← mul_assoc, ← mul_assoc,
  div_mul_cancel₀ _ (pow_ne_zero _ (P.normalizer_ne v y))]
include hv
lemma chord_formula (x y:P.Point):
  (∀ a b,v.abs (P.wedge v x y a b)≤P.chord v x y) ∧
  ∃ a b,v.abs (P.wedge v x y a b)=P.chord v x y:=by
 obtain ⟨⟨a,b⟩,_,hab⟩:=Finset.exists_max_image Finset.univ
  (fun ab:_×_ ↦ v.abs (P.wedge v x y ab.1 ab.2)) Finset.univ_nonempty
 let r:=v.abs (P.wedge v x y a b)
 have hle (i j):v.abs (P.wedge v x y i j)≤r:=hab (i,j) (Finset.mem_univ _)
 suffices P.chord v x y=r by rw [this]; exact ⟨hle,a,b,rfl⟩
 by_cases hn:x=y
 · unfold r wedge; subst y
   rw [chord_self,mul_comm,sub_self,map_zero]
 have hr:0<r:=by
  by_contra! h0
  obtain ⟨i,hi⟩:=P.coord_one v y
  apply hn
  apply h.coord_ext (v:=v) x y (P.coord v x i)
  intro m
  have e:=(v.abs.eq_zero).mp (((hle m i).trans h0).antisymm (v.abs.nonneg _))
  rwa [wedge,hi,mul_one,sub_eq_zero] at e
 have hu:r≤1:=by
  refine (NA.sub hv ..).trans ?_
  rw [map_mul,map_mul]
  exact max_le (le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (P.abs_coord v hv ..)) (P.abs_coord v hv ..))
   (le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (P.abs_coord v hv ..)) (P.abs_coord v hv ..))
 let A:=v.abs (P.normalizer v x^P.very)
 let B:=v.abs (P.normalizer v y^P.very)
 have ha:0<A:=v.abs.pos (pow_ne_zero _ (P.normalizer_ne v x))
 have hb:0<B:=v.abs.pos (pow_ne_zero _ (P.normalizer_ne v y))
 have ident (i j):
   v.abs (P.embeddingVec x i*P.embeddingVec y j-P.embeddingVec x j*P.embeddingVec y i) =
    A*B*v.abs (P.wedge v x y i j):=by
  unfold A B
  rw [← map_mul, ← map_mul]
  apply congrArg
  simp only [P.embedding_coord v,wedge]
  ring
 rw [chord,ite_eq_right hn,contact,depth,ite_eq_right hn,Pole.contact,Pole.posPart_apply,Pole.sub_apply,
  Pole.add_apply,P.vecGrowth_eq v hv,P.vecGrowth_eq v hv,
  Pole.vecGrowth_max _ _ (mul_pos (mul_pos ha hb) hr)]
 · change exp (-(log A+log B-log (A*B*r))⁺)=r
   rw [log_mul (mul_pos ha hb).ne' hr.ne',log_mul ha.ne' hb.ne',
    sub_add_cancel_left,posPart_of_nonneg (neg_nonneg.mpr (log_nonpos hr.le hu)),
    neg_neg,exp_log hr]
 · intro ij
   rw [ident]
   exact mul_le_mul_of_nonneg_left (hle ..) (mul_pos ha hb).le
 · exact ⟨(a,b),ident a b⟩
lemma common_chart {x y} (hn:P.chord v x y<1):
  (P.nX v x=1∧P.nX v y=1)∨(P.nY v x=1∧P.nY v y=1):=by
 have cross (x y) (hn:P.chord v x y<1)
   (hx:P.nX v x=1) (hx':v.abs (P.nY v x)<1) (hy:P.nY v y=1):False:=by
  have hw:=((h.chord_formula hv x y).1 P.vx P.vy).trans_lt hn
  rw [wedge,P.coord_vx,P.coord_vy,P.coord_vy,P.coord_vx,hx,hy,one_pow,mul_one] at hw
  rw [NA.sub_eq hv,map_one] at hw
  · exact (lt_irrefl _ hw)
  rw [map_mul,map_pow,map_pow,map_one]
  exact (mul_le_of_le_one_right (pow_nonneg (v.abs.nonneg _) _)
   (pow_le_one₀ (v.abs.nonneg _) (P.abs_nX v y))).trans_lt
   (pow_lt_one₀ (v.abs.nonneg _) hx' P.very_pos.ne')
 rcases P.chart v x with hx | ⟨hx,hx'⟩ <;>
  rcases P.chart v y with hy | ⟨hy,hy'⟩
 · exact .inr ⟨hx,hy⟩
 · exact (cross y x (by rwa [chord_symm]) hy hy' hx).elim
 · exact (cross x y hn hx hx' hy).elim
 · exact .inl ⟨hx,hy⟩
lemma lip_coord (x y m):
  v.abs (P.coord v x m-P.coord v y m)≤P.chord v x y:=by
 by_cases hn:P.chord v x y<1
 · obtain ⟨i,hi,hj⟩ : ∃ i,P.coord v x i=1∧P.coord v y i=1:=by
    rcases h.common_chart hv hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨P.vx,by simp [P.coord_vx,hx,hy]⟩
    · exact ⟨P.vy,by simp [P.coord_vy,hx,hy]⟩
   simpa [wedge,hi,hj] using (h.chord_formula hv x y).1 m i
 · exact (NA.sub hv ..).trans ((max_le (P.abs_coord v hv ..)
    (P.abs_coord v hv ..)).trans (not_lt.mp hn))
lemma pad {x y} (hn:P.chord v x y<1) (j:ℕ):
  ∃ s,P.At j s∧P.WholeAt v s∧P.nVal v j x s=1∧P.nVal v j y s=1:=by
 rcases h.common_chart hv hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
 · exact ⟨_,P.at_X_pow j,(P.whole_uMon v _).pow hv _,
    by simp [nVal_X_pow,hx,hy]⟩
 · exact ⟨_,P.at_Y_pow j,(P.whole_uMon v _).pow hv _,
    by simp [nVal_Y_pow,hx,hy]⟩
lemma lipschitz {k:ℕ} {s:P.USec} (hs:P.At k s) (hw:P.WholeAt v s)
  (x y):v.abs (P.nVal v k x s-P.nVal v k y s)≤P.chord v x y:=by
 by_cases hn:P.chord v x y<1
 swap
 · exact (NA.sub hv ..).trans ((max_le (P.nVal_le_one v x hv hs hw)
    (P.nVal_le_one v y hv hs hw)).trans (not_lt.mp hn))
 let f (k):=P.nVal v k x-P.nVal v k y
 let d:=P.chord v x y
 have d0:0≤d:=P.chord_nonneg ..
 have lift {k} {s:P.USec} (hs:P.At k s) (hw:P.WholeAt v s)
   (hm : ∀ m:P.HMon k,v.abs (f k (P.uMon m.1))≤d):
   v.abs (f k s)≤d:=
  (hs.linear_le _ _ d0 hm).trans (mul_le_of_le_one_right d0 (hw.l1_le hv))
 have small {k} (hk:k≤P.very) {s:P.USec} (hs:P.At k s) (hw:P.WholeAt v s):
   v.abs (f k s)≤d:=by
  let j:=P.very-k
  obtain ⟨r,hr,hrw,hx,hy⟩:=h.pad hv hn j
  have eq:P.very=k+j:=by unfold j; omega
  have at':P.At P.very (s*r):=by rw [eq]; exact hs.times hr
  have g:=lift at' (hw.mul hv hrw) (h.lip_coord hv x y)
  unfold f at g
  rwa [eq,LinearMap.sub_apply,nVal_mul,nVal_mul,hx,hy,mul_one,mul_one] at g
 have hx:v.abs (P.nX v x-P.nX v y)≤d:=
  small P.very_pos P.pure_uX (P.whole_uMon v _)
 have hy:v.abs (P.nY v x-P.nY v y)≤d:=
  small P.very_pos P.pure_uY (P.whole_uMon v _)
 have hg (g):v.abs (P.nG v x g-P.nG v y g)≤d:=
  small (le_trans (Finset.le_sup (Finset.mem_univ _)) (by unfold very; omega))
   (P.pure_uGen g) (P.whole_uMon v _)
 apply lift hs hw
 intro m
 rw [LinearMap.sub_apply,nVal_uMon,nVal_uMon,mul_assoc,mul_assoc]
 apply NA.mul_sub hv (P.abs_nG v x hv _) _ (hg _)
 · refine NA.mul_sub hv ?_ ?_ (NA.pow_sub hv (P.abs_nX ..) (P.abs_nX ..) hx _)
    (NA.pow_sub hv (P.abs_nY ..) (P.abs_nY ..) hy _)
   · rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) (P.abs_nX ..)
   · rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) (P.abs_nY ..)
 · rw [map_mul,map_pow,map_pow]
   exact (mul_le_of_le_one_left (pow_nonneg (v.abs.nonneg _) _)
    (pow_le_one₀ (v.abs.nonneg _) (P.abs_nX ..))).trans (pow_le_one₀ (v.abs.nonneg _) (P.abs_nY ..))
lemma tight (x y:P.Point):
  ∃ s:P.USec,P.At P.very s∧P.WholeAt v s∧P.uVal x s=0 ∧
   v.abs (P.nVal v P.very y s)=P.chord v x y:=by
 obtain ⟨a,b,e⟩:=(h.chord_formula hv x y).2
 refine ⟨_,((Grid.uMon_pure b).smul (P.coord v x a)).sub ((Grid.uMon_pure a).smul (P.coord v x b)),
  ((P.whole_uMon v _).smul (P.abs_coord v hv ..)).sub hv
   ((P.whole_uMon v _).smul (P.abs_coord v hv ..)), ?_, ?_⟩
 · rw [← P.nVal_eq_zero v P.very,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← coord, ← coord,mul_comm,sub_self]
 · rw [map_sub,map_smul,map_smul]
   exact e
lemma metricLaws:P.MetricLaws v where
 nonarch:=hv
 symm x y:=by rw [contact,depth_symm]; rfl
 ultra x y z:=by
  obtain ⟨s,hs,hw,h0,e⟩:=h.tight hv x z
  have hx:=h.lipschitz hv hs hw x y
  have hz:=h.lipschitz hv hs hw y z
  rw [NA.flip,(P.nVal_eq_zero ..).mpr h0,sub_zero] at hx
  rw [← e, ← sub_sub_cancel (P.nVal v P.very y s) (P.nVal v P.very z s)]
  exact (NA.sub hv ..).trans (max_le_max hx hz)
 whole hs hw x:=P.nVal_le_one v x hv hs hw
 lip:=h.lipschitz hv
 separate:=h.tight hv
 pad x k:=by
  obtain ⟨s,hs,hw,h0,_⟩:=h.pad hv (x:=x) (y:=x) (by simp) k
  exact ⟨s,hs,hw,h0⟩
end IsFull
end Pencil
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open PowerSeries Filter Real
open scoped Classical
variable (P:Pencil)
inductive Lens (P:Pencil)
| x0
| y0
deriving DecidableEq,Fintype
abbrev Ray:=P.HMon P.very
def star (i:P.Ray):=P.uMon i.1
lemma at_star (i):P.At P.very (P.star i):=Grid.uMon_pure i
namespace Lens
variable {P} (e:P.Lens)
def m:P.HMon 1:=
 match e with
 | .x0 => ⟨P.mX,by simp⟩
 | .y0 => ⟨P.mY,by simp⟩
def edge:=P.uMon e.m.1
lemma at_edge:P.At 1 e.edge:=Grid.uMon_pure _
lemma at_pow (k):P.At k (e.edge^k):=e.at_edge.power_one _
abbrev FieldOfView:={x:P.Point // P.uVal x e.edge≠0}
def other:P.Lens:=match e with
 | .x0 => .y0
 | .y0 => .x0
variable (x:e.FieldOfView)
def unit:=P.uExpansion x e.edge
def scale:=P.uVal x e.edge
lemma constant_unit:constantCoeff (e.unit x)=e.scale x:=by
 rw [scale,uVal_eq]; rfl
lemma ne_scale:e.scale x≠0:=x.2
def raw (k:ℕ):P.USec →ₗ[Qbar] Qbar⟦X⟧:=
 LinearMap.mulLeft Qbar ((e.unit x)⁻¹^k) ∘ₗ (P.uExpansion x).toLinearMap
lemma raw_eq (k s):
  e.raw x k s=(e.unit x)⁻¹^k*P.uExpansion x s:=rfl
lemma raw_pow_mul (k s):
  (e.unit x)^k*e.raw x k s=P.uExpansion x s:=by
 rw [raw_eq, ← mul_assoc, ← mul_pow,
  PowerSeries.mul_inv_cancel _ (by rw [constant_unit]; exact e.ne_scale x),
  one_pow,one_mul]
lemma raw_pow (k:ℕ):e.raw x k (e.edge^k)=1:=by
 rw [raw_eq,map_pow, ← unit, ← mul_pow,
  PowerSeries.inv_mul_cancel _ (by rw [constant_unit]; exact e.ne_scale x),one_pow]
lemma raw_edge:e.raw x 1 e.edge=1:=by simpa using e.raw_pow x 1
lemma raw_mul (k n s t):
  e.raw x (k+n) (s*t)=e.raw x k s*e.raw x n t:=by
 rw [raw_eq,raw_eq,raw_eq,pow_add,map_mul]; ring
lemma constant_raw (k s):
  constantCoeff (e.raw x k s)=(e.scale x^k)⁻¹*P.uVal x s:=by
 rw [raw_eq,map_mul,map_pow,constantCoeff_inv,constant_unit,inv_pow,uVal_eq]
lemma constant_raw_zero (k s):
  constantCoeff (e.raw x k s)=0 ↔ P.uVal x s=0:=by
 simp [constant_raw,pow_ne_zero _ (e.ne_scale x)]
lemma order_raw (k s):(e.raw x k s).order=s.order () x:=by
 have h:(e.unit x^k).order=0:=by
  by_contra h
  rw [← Ne.eq_def,order_ne_zero_iff_constCoeff_eq_zero,map_pow,constant_unit] at h
  exact pow_ne_zero _ (e.ne_scale x) h
 rw [P.order_unit, ← raw_pow_mul e x k,order_mul,h,zero_add]
def beam (i):=e.raw x P.very (P.star i)
def c (i):=constantCoeff (e.beam x i)
lemma raw_mon {k} (i:P.HMon k):
  e.raw x k (P.uMon i.1) =
   e.raw x (P.start i.1.gen) (P.uGen i.1.gen) *
   (e.raw x 1 P.uX)^i.1.x*(e.raw x 1 P.uY)^i.1.y:=by
 obtain ⟨i,rfl⟩:=i
 simp only [raw_eq,uX,uY,uGen,uExpansion_uMon,
  term_mX,term_mY,PencilData.term_mGen,pow_one,mul_pow,PencilData.weight,pow_add]
 unfold PencilData.term
 ring
lemma raw_short {k} (hk:k≤P.very) (i:P.HMon k):
  ∃ j, ∀ y,e.raw y k (P.uMon i.1)=e.beam y j:=by
 obtain ⟨n,hn⟩:=Nat.le.dest hk
 obtain ⟨j,hj,hj'⟩:
   ∃ j:P.Mon,P.weight j=P.very ∧
   ∀ y,P.uExpansion y (P.uMon i.1*e.edge^n)=P.uExpansion y (P.uMon j):=by
  cases e with
  | x0 =>
    refine ⟨PencilMon.shift n 0 i.1,by rw [P.weight_shift,i.2,hn,add_zero],fun y ↦ ?_⟩
    simp [edge,m,P.term_shift]
  | y0 =>
    refine ⟨PencilMon.shift 0 n i.1,by rw [P.weight_shift,i.2,add_zero,hn],fun y ↦ ?_⟩
    simp [edge,m,P.term_shift]
 refine ⟨⟨j,hj⟩,fun y ↦ ?_⟩
 unfold beam star
 rw [raw_eq (k:=P.very), ← hj', ← raw_eq, ← hn,raw_mul,raw_pow,mul_one]
lemma beam_one : ∃ i, ∀ y,e.beam y i=1:=by
 obtain ⟨i,hi⟩:=e.raw_short P.very_pos e.m
 exact ⟨i,fun y ↦ by rw [← hi, ← edge,raw_edge]⟩
def binary:P.Ray:=(e.raw_short P.very_pos e.other.m).choose
lemma beam_binary:e.beam x e.binary=e.raw x 1 e.other.edge:=
 ((e.raw_short P.very_pos e.other.m).choose_spec x).symm
lemma decompose {k} (i:P.HMon k):
  ∃ j, ∃ n≤k, ∀ y,e.raw y k (P.uMon i.1)=e.beam y j*e.beam y e.binary^n:=by
 let g:=i.1.gen
 obtain ⟨j,hj⟩:=e.raw_short (k:=P.start g)
  (le_trans (Finset.le_sup (Finset.mem_univ _)) (by unfold very; omega)) ⟨P.mGen g,rfl⟩
 have:=i.2
 unfold PencilData.weight at this
 cases e with
 | x0 =>
   refine ⟨j,i.1.y,by omega,fun y ↦ ?_⟩
   have h:x0.raw y 1 P.uX=1:=x0.raw_edge y
   rw [← hj,beam_binary,raw_mon,h,one_pow,mul_one]
   rfl
 | y0 =>
   refine ⟨j,i.1.x,by omega,fun y ↦ ?_⟩
   have h:y0.raw y 1 P.uY=1:=y0.raw_edge y
   rw [← hj,beam_binary,raw_mon,h,one_pow,mul_one]
   rfl
def Normal (v:AbsPlace):Prop:=e.scale x=P.normalizer v x
lemma normal_iff (v:AbsPlace):
  e.Normal x v ↔ P.nVal v 1 x e.edge=1:=by
 rw [nVal_eq,pow_one,inv_mul_eq_one₀ (P.normalizer_ne v x),eq_comm]; rfl
lemma exists_normal (v:AbsPlace) (y:P.Point):
  ∃ (d:P.Lens) (hy:P.uVal y d.edge≠0),d.Normal ⟨y,hy⟩ v:=by
 obtain ⟨d,hd⟩ : ∃ d:P.Lens,P.nVal v 1 y d.edge=1:=
  (P.chart v y).elim (fun h ↦ ⟨y0,h⟩) (fun h ↦ ⟨x0,h.1⟩)
 refine ⟨d, ?_,(d.normal_iff ..).mpr hd⟩
 rw [Ne, ← P.nVal_eq_zero v 1,hd]
 exact one_ne_zero
lemma normal_near (full:P.IsFull) {v:AbsPlace} (hv : ¬ v.IsArch) (y:P.Point):
  ∃ d:P.Lens, ∀ z,P.chord v y z<1 →
   ∃ hz:P.uVal z d.edge≠0,d.Normal ⟨z,hz⟩ v:=by
 have iff (z) (h:P.chord v y z<1):
   (v.abs (P.nY v y)<1 ↔ v.abs (P.nY v z)<1):=by
  have dif:v.abs (P.nY v y-P.nY v z)<1:=
   (full.lipschitz hv P.pure_uY (P.whole_uMon v _) y z).trans_lt h
  constructor
  · intro a
    rw [← sub_sub_cancel (P.nY v y) (P.nY v z)]
    exact (NA.sub hv ..).trans_lt (max_lt a dif)
  · intro a
    rw [← sub_add_cancel (P.nY v y) (P.nY v z)]
    exact (NA.add hv ..).trans_lt (max_lt dif a)
 let d:P.Lens:=if v.abs (P.nY v y)<1 then x0 else y0
 refine ⟨d,fun z hz ↦ ?_⟩
 have hn:P.nVal v 1 z d.edge=1:=by
  unfold d
  simp only [iff z hz]
  rcases P.chart v z with h|⟨h,h'⟩
  · rw [ite_eq_right (by simp [h])]
    exact h
  · rw [ite_eq_left h']
    exact h
 exact ⟨by rw [Ne, ← P.nVal_eq_zero v 1,hn]; exact one_ne_zero,
  (d.normal_iff ..).mpr hn⟩
namespace Normal
variable {e x} {v:AbsPlace} (hx:e.Normal x v)
include hx
lemma constant (k s):
  constantCoeff (e.raw x k s)=P.nVal v k x s:=by
 rw [constant_raw,hx,nVal_eq]
lemma c_eq (i):e.c x i=P.coord v x i:=hx.constant ..
lemma c_le (i):v.abs (e.c x i)≤exp (P.lFee (.inl v)):=by
 rw [hx.c_eq]
 exact (P.nVal_uMon_le ..).trans (P.nG_le ..)
lemma binary_le:v.abs (e.c x e.binary)≤1:=by
 rw [c,beam_binary,hx.constant]
 generalize e.other=d
 cases d
 · exact P.abs_nX ..
 · exact P.abs_nY ..
end Normal
def deriv (i):=coeff 1 (e.beam x i)
def diff (i):=P.star i-e.c x i•e.edge^P.very
lemma at_diff (i):P.At P.very (e.diff x i):=
 (P.at_star i).sub ((e.at_pow _).smul _)
def T (i):=e.beam x i-C (e.c x i)
lemma raw_diff (y i):e.raw y P.very (e.diff x i)=e.beam y i-C (e.c x i):=by
 rw [diff,map_sub,map_smul,raw_pow,Algebra.smul_def,mul_one]
 rfl
lemma constant_T (i):constantCoeff (e.T x i)=0:=by simp [T,c]
lemma coeff_one_T (i):coeff 1 (e.T x i)=e.deriv x i:=by
 simp [T,deriv]
lemma diff_zero (i):P.uVal x (e.diff x i)=0:=by
 rw [← e.constant_raw_zero x P.very,raw_diff]
 exact e.constant_T ..
lemma order_diff {i} (hi:e.deriv x i≠0):
  (e.diff x i).order () x=1:=by
 rw [← order_raw e x P.very,raw_diff, ← T, ← Nat.cast_one,order_eq_nat,coeff_one_T]
 exact ⟨hi,by simpa using e.constant_T x i⟩
lemma exists_regular (full:P.IsFull) : ∃ i,e.deriv x i≠0:=by
 obtain ⟨s,hs,h0,h1⟩:=full.jet x 0 1
 have h:(e.raw x P.very s).order=1:=by
  rw [order_raw,P.order_one_iff,h1]
  exact ⟨h0,one_ne_zero⟩
 rw [← Nat.cast_one,order_eq_nat] at h
 by_contra! hn
 exact h.1 (hs.zero (coeff 1 ∘ₗ e.raw x _) hn)
end Lens
def wr (x:P.Point) (ij:P.Ray×P.Ray):=
 P.uVal x (P.star ij.1)*P.uJet x 1 (P.star ij.2) -
 P.uVal x (P.star ij.2)*P.uJet x 1 (P.star ij.1)
def beta (x:P.Point):=
 Pole.vecGrowth (P.wr x)-(2*P.very:ℝ)•P.baseGrow x
def omegaHt (x:P.Point):=(P.beta x).width
lemma pin_beta (x):(P.beta x).IsPin:=by
 intro z
 rw [beta,Pole.sub_apply,Pole.smul_apply,
  Pole.pin_vecGrowth _ z,P.baseGrow_pin x z,mul_zero,sub_self]
namespace Lens
variable {P} (e:P.Lens) (x:e.FieldOfView)
lemma wr (i j):
  P.wr x (i,j)=e.scale x^(2*P.very) *
   (e.c x i*e.deriv x j-e.c x j*e.deriv x i):=by
 change constantCoeff (P.uExpansion x (P.star i))*coeff 1 (P.uExpansion x (P.star j)) -
  constantCoeff (P.uExpansion x (P.star j))*coeff 1 (P.uExpansion x (P.star i))=_
 simp only [← raw_pow_mul e x P.very,coeff_one_mul,map_mul,map_pow,
  constant_unit,c,deriv,beam]
 ring
lemma deriv_wr (i) : ∃ j,P.wr x (j,i)=e.scale x^(2*P.very)*e.deriv x i:=by
 obtain ⟨j,hj⟩:=e.beam_one
 exact ⟨j,by simp [wr,c,deriv,hj]⟩
private lemma abs_vec {ι:Type} [Fintype ι] (f:ι → Qbar) (i) (v:AbsPlace):
  v.abs (f i)≤exp (Pole.vecGrowth f (.inl v)):=by
 by_cases h:f i=0
 · rw [h,map_zero]; exact exp_nonneg _
 have hi:i∈Finset.univ.filter (fun j ↦ f j≠0):=by simp [h]
 rw [← log_le_iff_le_exp (v.abs.pos h), ← Pole.growth_inl]
 unfold Pole.vecGrowth; dsimp
 rw [dite_eq_left ⟨i,hi⟩]
 exact Finset.le_sup' (f:=fun j ↦ Pole.growth (f j)) hi _
lemma Normal.deriv_le {e:P.Lens} {x} {v} (hx:e.Normal x v) (i):
  v.abs (e.deriv x i)≤exp (P.beta x (.inl v)):=by
 obtain ⟨j,hj⟩:=e.deriv_wr x i
 rw [beta,Pole.sub_apply,Pole.smul_apply,P.baseGrow_inl,
  ← hx, ← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul,
  exp_sub,le_div_iff₀' (exp_pos _),exp_nat_mul,exp_log (v.abs.pos (e.ne_scale x)),
  ← map_pow, ← map_mul, ← hj]
 exact abs_vec ..
end Lens
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil.Lens
open PowerSeries Filter Real
open scoped Classical
variable {P:Pencil} (e:P.Lens)
abbrev Plane:=e.FieldOfView → e.FieldOfView → Qbar⟦X⟧
def rightGen (i:P.Ray):e.Plane:=fun _ y ↦ e.beam y i
def leftGen (i:P.Ray):e.Plane:=fun x _ ↦ C (e.c x i)
def ring:Subalgebra Qbar e.Plane:=
 Algebra.adjoin Qbar (Set.range e.rightGen∪Set.range e.leftGen)
abbrev R := ↥e.ring
def right (i:P.Ray):e.R:=⟨e.rightGen i,Algebra.subset_adjoin (.inl ⟨_,rfl⟩)⟩
def left (i:P.Ray):e.R:=⟨e.leftGen i,Algebra.subset_adjoin (.inr ⟨_,rfl⟩)⟩
def delta (i:P.Ray):=e.right i-e.left i
def J:Ideal e.R:=Ideal.span (Set.range e.delta)
lemma delta_mem (i):e.delta i∈e.J:=Ideal.subset_span ⟨_,rfl⟩
def eval (x y:e.FieldOfView):e.R →ₐ[Qbar] Qbar⟦X⟧ where
 toFun f:=f.val x y
 map_zero':=rfl
 map_one':=rfl
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
 commutes' _:=rfl
def value (x y:e.FieldOfView):e.R →ₐ[Qbar] Qbar where
 __:=constantCoeff.comp (e.eval x y).toRingHom
 commutes' r:=show constantCoeff (C r)=r by simp
lemma constant_eval (x y f):constantCoeff (e.eval x y f)=e.value x y f:=rfl
lemma ext {f g:e.R} (h : ∀ x y,e.eval x y f=e.eval x y g):f=g:=
 Subtype.ext (funext fun x ↦ funext (h x))
lemma eval_right (x y i):e.eval x y (e.right i)=e.beam y i:=rfl
lemma eval_left (x y i):e.eval x y (e.left i)=C (e.c x i):=rfl
lemma value_right (x y i):e.value x y (e.right i)=e.c y i:=rfl
lemma value_left (x y i):e.value x y (e.left i)=e.c x i:=by
 simp [← constant_eval,eval_left]
lemma value_delta (x y i):e.value x y (e.delta i)=e.c y i-e.c x i:=by
 rw [delta,map_sub,value_right,value_left]
lemma eval_T (x i):e.eval x x (e.delta i)=e.T x i:=rfl
lemma R_induction {p:e.R → Prop}
  (right : ∀ i,p (e.right i)) (left : ∀ i,p (e.left i))
  (scalar : ∀ a,p (algebraMap Qbar _ a))
  (add : ∀ f g,p f → p g → p (f+g)) (mul : ∀ f g,p f → p g → p (f*g))
  (f:e.R):p f:=by
 refine Algebra.adjoin_induction (p:=fun x hx ↦ p ⟨x,hx⟩)
  ?_ scalar (fun _ _ _ _ ↦ add _ _) (fun _ _ _ _ ↦ mul _ _) f.2
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · exact right i
 · exact left i
lemma retract (f:e.R):
  ∃ g,f-g∈e.J ∧ ∀ x y,e.eval x y g=C (e.value x x f):=by
 induction f using e.R_induction with
 | right i => exact ⟨_,e.delta_mem i,fun _ _ ↦ rfl⟩
 | left i => exact ⟨e.left i,by simp,fun _ _ ↦ by rw [value_left]; rfl⟩
 | scalar a => exact ⟨algebraMap Qbar _ a,by simp,fun _ _ ↦ by rw [AlgHom.commutes]; rfl⟩
 | add f g hf hg =>
   obtain ⟨a,ha,ea⟩:=hf
   obtain ⟨b,hb,eb⟩:=hg
   exact ⟨a+b,by rw [add_sub_add_comm]; exact e.J.add_mem ha hb,
    fun _ _ ↦ by rw [map_add,ea,eb,map_add,map_add]⟩
 | mul f g hf hg =>
   obtain ⟨a,ha,ea⟩:=hf
   obtain ⟨b,hb,eb⟩:=hg
   exact ⟨a*b,e.J.mul_sub_mul_mem ha hb,fun _ _ ↦ by rw [map_mul,ea,eb,map_mul,map_mul]⟩
lemma vanishes (f:e.R) (h : ∀ x,e.value x x f=0):f∈e.J:=by
 obtain ⟨g,hg,eg⟩:=e.retract f
 have:g=0:=e.ext fun _ _ ↦ by rw [eg,h,map_zero,map_zero]
 rwa [this,sub_zero] at hg
lemma obtain_right {k} {s} (hs:P.At k s):
  ∃ f, ∀ x y,e.eval x y f=e.raw y k s:=by
 choose j n _ hd using (e.decompose (k:=k))
 refine ⟨∑ i:P.HMon k,(s.uni i.1)•(e.right (j i)*e.right e.binary^n i),fun x y ↦ ?_⟩
 conv_rhs => rw [← hs.sum]
 simp_rw [map_sum,map_smul,map_mul,map_pow,eval_right,hd]
lemma repr (f:e.R):
  ∃ k s,P.At k s ∧ ∀ x,constantCoeff (e.raw x k s)=e.value x x f:=by
 induction f using e.R_induction with
 | right i => exact ⟨_,_,P.at_star i,fun _ ↦ rfl⟩
 | left i => exact ⟨_,_,P.at_star i,fun _ ↦ by rw [value_left]; rfl⟩
 | scalar a =>
   refine ⟨_,_,(e.at_pow 0).smul a,fun x ↦ ?_⟩
   rw [map_smul,raw_pow,Algebra.smul_def,mul_one,AlgHom.commutes]
   change constantCoeff (C a)=a
   simp
 | add f g hf hg =>
   obtain ⟨k,s,hs,es⟩:=hf
   obtain ⟨l,t,ht,et⟩:=hg
   exact ⟨_,_,(hs.times (e.at_pow l)).add ((e.at_pow k).times ht),
    fun x ↦ by rw [map_add,raw_mul,raw_mul,raw_pow,raw_pow,mul_one,
     one_mul,map_add,es,et,map_add]⟩
 | mul f g hf hg =>
   obtain ⟨k,s,hs,es⟩:=hf
   obtain ⟨l,t,ht,et⟩:=hg
   exact ⟨_,_,hs.times ht,fun x ↦ by rw [raw_mul,map_mul,es,et,map_mul]⟩
lemma constant_pow (x:e.FieldOfView) (k s n):
  constantCoeff (e.raw x (n*k) (s^n))=constantCoeff (e.raw x k s)^n:=by
 simp [constant_raw,mul_pow,mul_comm n k,pow_mul]
lemma patch (full:P.IsFull) (I:Ideal e.R) (hI:e.J≤I)
  (h : ∀ x, ∃ f∈I,e.value x x f=1):1∈I:=by
 rcases isEmpty_or_nonempty e.FieldOfView with empty|⟨⟨z⟩⟩
 · exact hI (e.vanishes _ (fun x ↦ isEmptyElim x))
 obtain ⟨f,hf,hz⟩:=h z
 obtain ⟨k,s,hs,es⟩:=e.repr f
 have sne:s≠0:=by
  intro he
  rw [← es,he,map_zero,map_zero] at hz
  exact zero_ne_one hz
 have avoid (A:Finset P.Point):
   ∃ g,g-1∈I ∧ ∀ x:e.FieldOfView,x.1∈A → e.value x x g=0:=by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert a A _ ih =>
    obtain ⟨g,hg,eg⟩:=ih
    by_cases ha:P.uVal a e.edge=0
    · refine ⟨g,hg, ?_⟩
      rintro ⟨x,hx⟩ hxa
      rcases Finset.mem_insert.mp hxa with rfl|hxA
      · exact (hx ha).elim
      · exact eg _ hxA
    obtain ⟨j,hj,ej⟩:=h ⟨a,ha⟩
    have:1-j-1∈I:=by rw [sub_sub_cancel_left]; exact I.neg_mem hj
    refine ⟨(1-j)*g,by simpa using I.mul_sub_mul_mem this hg, ?_⟩
    rintro ⟨x,hx⟩ hxa
    rcases Finset.mem_insert.mp hxa with rfl|hxA
    · rw [map_mul,map_sub,map_one,ej,sub_self,zero_mul]
    · rw [map_mul,eg _ hxA,mul_zero]
 obtain ⟨g,hg,eg⟩:=avoid s.zeros.support
 obtain ⟨l,t,ht,et⟩:=e.repr g
 let r:=t*e.edge
 have van (x) (hx:x∈s.zeros.support):1≤r.order () x:=by
  rw [Order.one_le_iff_ne_zero,P.order_ne_zero_iff]
  unfold r
  rw [map_mul,mul_eq_zero]
  refine or_iff_not_imp_right.mpr (fun hh ↦ ?_)
  apply (e.constant_raw_zero ⟨x,hh⟩ l t).mp
  rw [et,eg _ hx]
 let n:=k+s.zeros.support.sup s.zeros
 obtain ⟨m,hm⟩ : ∃ m,n*(l+1)=m+k:=by
  refine ⟨n*(l+1)-k,(Nat.sub_add_cancel ?_).symm⟩
  rw [mul_add,mul_one]
  omega
 have hr:P.At (m+k) (r^n):=by rw [← hm]; exact (ht.times e.at_edge).power n
 have ge (x):s.order () x≤(r^n).order () x:=by
  rw [← hs.zeros_eq sne,Sec.order_pow,nsmul_eq_mul]
  by_cases hx:s.zeros x=0
  · rw [hx,Nat.cast_zero]; exact zero_le
  replace hx:=Finsupp.mem_support_iff.mpr hx
  refine (Nat.cast_le.mpr ((Finset.le_sup hx).trans (Nat.le_add_left _ k))).trans ?_
  exact le_mul_of_one_le_right' (van x hx)
 simp_rw [P.order_unit] at ge
 obtain ⟨u,hu,eu⟩:=full m k s _ hs hr sne ge
 obtain ⟨v,ev⟩:=e.obtain_right hu
 have hd:g^n-v*f∈I:=by
  refine hI (e.vanishes _ (fun x ↦ ?_))
  rw [map_sub,sub_eq_zero,map_pow,map_mul, ← es,
   ← e.constant_eval x x v,ev, ← map_mul, ← raw_mul,
   ← eu, ← hm,constant_pow]
  unfold r
  rw [raw_mul,raw_edge,mul_one,et]
 have hw:g^n∈I:=by
  simpa using I.add_mem hd (I.mul_mem_left v hf)
 obtain ⟨a,ha⟩:g-1∣g^n-1:=by simpa using sub_dvd_pow_sub_pow g 1 n
 have hm':g^n-1∈I:=by rw [ha,mul_comm]; exact I.mul_mem_left _ hg
 simpa using I.sub_mem hw hm'
def shifted (x:e.FieldOfView) (j:P.Ray):e.R:=
 e.right j-algebraMap Qbar _ (e.c x j)
lemma eval_shifted (x j y z):
  e.eval y z (e.shifted x j)=e.raw z P.very (e.diff x j):=by
 rw [raw_diff]
 rfl
lemma local_relation (full:P.IsFull) (x:e.FieldOfView) {i}
  (hi:e.deriv x i≠0) (j):
  ∃ H U,e.value x x H=1∧H*e.shifted x j=U*e.shifted x i:=by
 let s:=e.diff x i
 have hs:=e.at_diff x i
 have ord:s.order () x=1:=e.order_diff x hi
 have sne:s≠0:=by
  intro he
  rw [P.order_unit,he,map_zero,order_zero] at ord
  exact (by simp:(⊤:ℕ∞)≠1) ord
 let n:=s.zeros.sum (fun _ l ↦ l)+P.jetCost
 obtain ⟨h,hh,vh⟩:=full.interpolate n s.zeros (Nat.le_mul_of_pos_right _ P.deg_pos)
  (fun y _ ↦ if y=x then e.scale x^n else 0)
 have ge (y):s.order () y≤(h*e.diff x j).order () y:=by
  rw [Sec.order_mul]
  by_cases hy:y=x
  · rw [hy,ord]
    refine le_add_left ?_
    rw [Order.one_le_iff_ne_zero,P.order_ne_zero_iff]
    exact e.diff_zero ..
  · refine le_add_right ?_
    rw [← hs.zeros_eq sne,P.le_order_iff]
    exact fun l hl ↦ (vh y l hl).trans (ite_eq_right hy)
 simp_rw [P.order_unit] at ge
 obtain ⟨u,hu,hu'⟩:=full n P.very s _ hs (hh.times (e.at_diff x j)) sne ge
 obtain ⟨H,eH⟩:=e.obtain_right hh
 obtain ⟨U,eU⟩:=e.obtain_right hu
 refine ⟨H,U, ?_,e.ext (fun y z ↦ ?_)⟩
 · have hx:s.zeros x=1:=by exact_mod_cast (hs.zeros_eq sne x).trans ord
   rw [← constant_eval,eH,constant_raw, ← P.uJet_zero,
    vh x 0 (by rw [hx]; decide),ite_eq_left rfl]
   exact inv_mul_cancel₀ (pow_ne_zero _ (e.ne_scale x))
 · rw [map_mul,map_mul,eH,eU,eval_shifted,eval_shifted,
    ← raw_mul, ← raw_mul,hu']
def center (x:e.FieldOfView):Ideal e.R:=RingHom.ker (e.value x x)
private lemma combine {A:Type} [CommRing A] (dj di lj li H U H' U':A)
  (r:H*(dj+lj)=U*(di+li)) (r':H'*lj=U'*li):
  U*di+((li*(U-U')-lj*(H-H'))-(H-1)*dj)=dj:=by
 linear_combination -r+r'
lemma cotangent (full:P.IsFull) (x:e.FieldOfView) {i}
  (hi:e.deriv x i≠0):
  e.J≤Ideal.span {e.delta i}⊔e.center x*e.J:=by
 refine Ideal.span_le.mpr ?_
 rintro _ ⟨j,rfl⟩
 obtain ⟨H,U,hH,r⟩:=e.local_relation full x hi j
 obtain ⟨H',hH',eH⟩:=e.retract H
 obtain ⟨U',hU',eU⟩:=e.retract U
 let l (k):=e.left k-algebraMap Qbar _ (e.c x k)
 have eq (k):e.shifted x k=e.delta k+l k:=
  (sub_add_sub_cancel ..).symm
 have ml (k):l k∈e.center x:=by
  change e.value x x _=0
  simp [l,value_left]
 have mH:H-1∈e.center x:=by
  change e.value x x _=0
  rw [map_sub,hH,map_one,sub_self]
 have r':H'*l j=U'*l i:=by
  refine e.ext fun y z ↦ ?_
  have cl (k):e.eval y z (l k)=C (e.value y y (e.shifted x k)):=by
   conv_rhs => rw [shifted,map_sub,value_right,AlgHom.commutes,map_sub]
   rfl
  rw [map_mul,map_mul,eH,eU,cl,cl, ← map_mul, ← map_mul,r,
   map_mul,map_mul]
 rw [eq,eq] at r
 exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr (dvd_mul_left ..),_,
  sub_mem (sub_mem (Ideal.mul_mem_mul (ml i) hU') (Ideal.mul_mem_mul (ml j) hH'))
   (Ideal.mul_mem_mul mH (e.delta_mem j)),
  combine _ _ _ _ _ _ _ _ r r'⟩
end CurveBSD.BSD.P2.Pencil.Lens
end
end
