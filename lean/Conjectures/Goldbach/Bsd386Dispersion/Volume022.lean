import Conjectures.Goldbach.Bsd386Dispersion.Volume000
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.CategoryTheory
open CurveBSD
open CategoryTheory
open Limits
variable {C D:Type*} [Category* C] [Category* D]
 {X Y Z X' Y' Z':C}
section
variable [HasZeroMorphisms C] [HasZeroMorphisms D]
structure ExactPair (f:X ⟶ Y) (g:Y ⟶ Z):Prop where
 zero:f ≫ g=0
 exact:(ShortComplex.mk f g zero).Exact
lemma ExactPair.zero_assoc {f:X ⟶ Y} {g:Y ⟶ Z} (h:ExactPair f g)
  {BXZ:C} (BXw:Z ⟶ BXZ):f ≫ g ≫ BXw=0 ≫ BXw:=
 BX.Follow.one h.zero BXw
structure IsSES (f:X ⟶ Y) (g:Y ⟶ Z):Prop extends ExactPair f g where
 mono:Mono f
 epi:Epi g
variable {f:X ⟶ Y} {g:Y ⟶ Z}
abbrev ExactPair.sc (h:ExactPair f g):=ShortComplex.mk f g h.zero
lemma IsSES.shortExact (h:IsSES f g):h.sc.ShortExact:=
 .mk' h.exact h.mono h.epi
lemma ShortComplex.Exact.pair {S:ShortComplex C} (h:S.Exact):ExactPair S.f S.g:=
 ⟨S.zero,h⟩
lemma ShortComplex.ShortExact.ses {S:ShortComplex C} (h:S.ShortExact):
  IsSES S.f S.g:=
 ⟨h.exact.pair,h.mono_f,h.epi_g⟩
lemma IsSES.map (h:IsSES f g) (F:C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]:
  IsSES (F.map f) (F.map g):=
 (h.shortExact.map_of_exact F).ses
lemma IsSES.op (h:IsSES f g):IsSES g.op f.op:=
 h.shortExact.op.ses
variable {f':X' ⟶ Y'} {g':Y' ⟶ Z'}
lemma ExactPair.of_iso (h:ExactPair f g) (a:X ≅ X') (b:Y ≅ Y') (c:Z ≅ Z')
  (hf:a.hom ≫ f'=f ≫ b.hom) (hg:b.hom ≫ g'=g ≫ c.hom):
  ExactPair f' g':=by
 refine ⟨?_,ShortComplex.exact_of_iso (by exact ShortComplex.isoMk a b c hf hg) h.exact⟩
 rw [← cancel_epi a.hom, ← Category.assoc,hf,Category.assoc,hg,h.zero_assoc,comp_zero,zero_comp]
lemma IsSES.of_iso (h:IsSES f g) (a:X ≅ X') (b:Y ≅ Y') (c:Z ≅ Z')
  (hf:a.hom ≫ f'=f ≫ b.hom) (hg:b.hom ≫ g'=g ≫ c.hom):
  IsSES f' g':=by
 have e:h.sc ≅ (h.toExactPair.of_iso a b c hf hg).sc:=
  ShortComplex.isoMk a b c hf hg
 exact (ShortComplex.shortExact_of_iso e h.shortExact).ses
abbrev ExactPair.hom (h:ExactPair f g) (h':ExactPair f' g')
  (a:X ⟶ X') (b:Y ⟶ Y') (c:Z ⟶ Z')
  (hf:a ≫ f'=f ≫ b) (hg:b ≫ g'=g ≫ c):
  h.sc ⟶ h'.sc:=
 ShortComplex.homMk a b c hf hg
end
variable [Abelian C] {f:X ⟶ Y} {g:Y ⟶ Z}
namespace ExactPair
lemma of_isKernel (w:f ≫ g=0) (h:IsLimit (KernelFork.ofι f w)):
  ExactPair f g:=
 ⟨w,ShortComplex.exact_of_f_is_kernel _ h⟩
lemma of_isCokernel (w:f ≫ g=0) (h:IsColimit (CokernelCofork.ofπ g w)):
  ExactPair f g:=
 ⟨w,ShortComplex.exact_of_g_is_cokernel _ h⟩
lemma kernel (g:Y ⟶ Z):ExactPair (kernel.ι g) g:=
 .of_isKernel (kernel.condition g) (kernelIsKernel g)
lemma cokernel (f:X ⟶ Y):ExactPair f (cokernel.π f):=
 .of_isCokernel (cokernel.condition f) (cokernelIsCokernel f)
variable (h:ExactPair f g)
include h
def isKernel [Mono f]:IsLimit (KernelFork.ofι f h.zero):=
 h.exact.fIsKernel
def isCokernel [Epi g]:IsColimit (CokernelCofork.ofπ g h.zero):=
 h.exact.gIsCokernel
def lift [Mono f] (k:X' ⟶ Y) (hk:k ≫ g=0):X' ⟶ X:=
 h.exact.lift k hk
lemma lift_f [Mono f] (k:X' ⟶ Y) (hk:k ≫ g=0):
  h.lift k hk ≫ f=k:=
 h.exact.lift_f k hk
lemma lift_f_assoc [Mono f] (k:X' ⟶ Y) (hk:k ≫ g=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  h.lift k hk ≫ f ≫ BXw=k ≫ BXw:=by
 apply BX.Follow.one
 apply lift_f <;> assumption
def desc [Epi g] (k:Y ⟶ X') (hk:f ≫ k=0):Z ⟶ X':=
 h.exact.desc k hk
lemma g_desc [Epi g] (k:Y ⟶ X') (hk:f ≫ k=0):
  g ≫ h.desc k hk=k:=
 h.exact.g_desc k hk
lemma g_desc_assoc [Epi g] (k:Y ⟶ X') (hk:f ≫ k=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  g ≫ h.desc k hk ≫ BXw=k ≫ BXw:=by
 apply BX.Follow.one
 apply g_desc <;> assumption
end ExactPair
lemma exactPair_iff {f':X' ⟶ Y'} {g':Y' ⟶ Z'}
  (a:X ⟶ X') (b:Y ⟶ Y') (c:Z ⟶ Z')
  [Epi a] [IsIso b] [Mono c]
  (hf:a ≫ f'=f ≫ b) (hg:b ≫ g'=g ≫ c):
  ExactPair f g ↔ ExactPair f' g':=by
 have z:f ≫ g=0 ↔ f' ≫ g'=0:=by
  rw [← cancel_mono c, ← cancel_epi a (g:=f' ≫ g'),Category.assoc,
   ← Category.assoc a,hf,Category.assoc,hg,zero_comp,comp_zero]
 by_cases h:f ≫ g=0
 · have h':=z.mp h
   let φ:ShortComplex.mk f g h ⟶ ShortComplex.mk f' g' h':=
    ShortComplex.homMk a b c hf hg
   have:Epi φ.τ₁:=inferInstanceAs (Epi a)
   have:IsIso φ.τ₂:=inferInstanceAs (IsIso b)
   have:Mono φ.τ₃:=inferInstanceAs (Mono c)
   have e:=ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ
   exact ⟨fun t ↦ ⟨h',e.mp t.exact⟩,fun t ↦ ⟨h,e.mpr t.exact⟩⟩
 · exact iff_of_false (fun w ↦ h w.zero) (fun w ↦ h (z.mpr w.zero))
lemma exactPair_epi_comp_iff (a:X' ⟶ X) [Epi a]:
  ExactPair (a ≫ f) g ↔ ExactPair f g:=
 exactPair_iff a (𝟙 _) (𝟙 _) (by simp) (by simp)
namespace IsSES
lemma kernel (g:Y ⟶ Z) [Epi g]:IsSES (kernel.ι g) g:=
 ⟨.kernel g,inferInstance,inferInstance⟩
lemma cokernel (f:X ⟶ Y) [Mono f]:IsSES f (cokernel.π f):=
 ⟨.cokernel f,inferInstance,inferInstance⟩
variable (h:IsSES f g)
def isKernel:IsLimit (KernelFork.ofι f h.zero):=
 letI:=h.mono
 h.toExactPair.isKernel
def isCokernel:IsColimit (CokernelCofork.ofπ g h.zero):=
 letI:=h.epi
 h.toExactPair.isCokernel
def lift (k:X' ⟶ Y) (hk:k ≫ g=0):X' ⟶ X:=
 letI:=h.mono
 h.toExactPair.lift k hk
lemma lift_f (k:X' ⟶ Y) (hk:k ≫ g=0):
  h.lift k hk ≫ f=k:=
 letI:=h.mono
 h.toExactPair.lift_f k hk
lemma lift_f_assoc (k:X' ⟶ Y) (hk:k ≫ g=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  h.lift k hk ≫ f ≫ BXw=k ≫ BXw:=by
 apply BX.Follow.one
 apply lift_f <;> assumption
def desc (k:Y ⟶ X') (hk:f ≫ k=0):Z ⟶ X':=
 letI:=h.epi
 h.toExactPair.desc k hk
lemma g_desc (k:Y ⟶ X') (hk:f ≫ k=0):
  g ≫ h.desc k hk=k:=
 letI:=h.epi
 h.toExactPair.g_desc k hk
lemma g_desc_assoc (k:Y ⟶ X') (hk:f ≫ k=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  g ≫ h.desc k hk ≫ BXw=k ≫ BXw:=by
 apply BX.Follow.one
 apply g_desc <;> assumption
include h
end IsSES
section
variable [Abelian D] (F:C ⥤ D)
 [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]
end
section
variable {J:Type*} [Category* J] {A B E:J ⥤ C} {i:A ⟶ B} {p:B ⟶ E}
end
namespace ExactPair
open ComposableArrows
variable {W W':C} {k:Z ⟶ W} {f':X' ⟶ Y'} {g':Y' ⟶ Z'} {k':Z' ⟶ W'}
section
variable (e₁:ExactPair f g) (e₂:ExactPair g k)
 (e₁':ExactPair f' g') (e₂':ExactPair g' k')
 (a:X ⟶ X') (b:Y ⟶ Y') (c:Z ⟶ Z') (d:W ⟶ W')
 (hf:a ≫ f'=f ≫ b) (hg:b ≫ g'=g ≫ c) (hk:c ≫ k'=k ≫ d)
include e₁ e₂ e₁' e₂' hf hg hk
end
end ExactPair
end CurveBSD.CategoryTheory
end
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Functor CategoryTheory.Functor.Monoidal
namespace CurveBSD.CategoryTheory.Functor
open CurveBSD
open CategoryTheory CategoryTheory.Functor
open Category MonoidalCategory
open LaxMonoidal OplaxMonoidal CategoryTheory.Functor.Monoidal
variable {C D E:Type*} [Category* C] [Category* D] [Category* E]
section
variable [MonoidalCategory C] [MonoidalCategory D]
 [BraidedCategory C] [BraidedCategory D]
def BraidedLaw (F:C ⥤ D) [F.Monoidal]:Prop:=
 ∀ X Y,μ F X Y ≫ F.map (β_ X Y).hom=(β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
lemma braidedLaw (F:C ⥤ D) [F.Braided]:F.BraidedLaw:=
 fun X Y => LaxBraided.braided X Y
end
section Lift
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
 (F:C ⥤ D) (G:D ⥤ E) [G.Monoidal] [(F ⋙ G).Monoidal]
structure MonoidalLift where
 unit:𝟙_ D ≅ F.obj (𝟙_ C)
 tensor (X Y:C):F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
 comm_unit:ε G ≫ G.map unit.hom=ε (F ⋙ G)
 comm_tensor (X Y:C):μ G _ _ ≫ G.map (tensor X Y).hom=μ (F ⋙ G) X Y
namespace MonoidalLift
variable {F G} (l:MonoidalLift F G)
lemma comm_unit_assoc {BXZ:E} (BXw:G.obj (F.obj (𝟙_ C)) ⟶ BXZ):
  ε G ≫ G.map l.unit.hom ≫ BXw=ε (F ⋙ G) ≫ BXw:=
 BX.Follow.one l.comm_unit BXw
lemma comm_tensor_assoc (X Y:C) {BXZ:E} (BXw:G.obj (F.obj (X ⊗ Y)) ⟶ BXZ):
  μ G _ _ ≫ G.map (l.tensor X Y).hom ≫ BXw=μ (F ⋙ G) X Y ≫ BXw:=
 BX.Follow.one (l.comm_tensor X Y) BXw
variable [G.Faithful]
abbrev monoidal:F.Monoidal:=CoreMonoidal.toMonoidal {
 εIso:=l.unit
 μIso:=l.tensor
 μIso_hom_natural_left {X Y} f X':=by
  apply G.map_injective
  rw [G.map_comp,G.map_comp, ← cancel_epi (μ G _ _),
   ← μ_natural_left_assoc,l.comm_tensor,l.comm_tensor_assoc]
  exact μ_natural_left (F ⋙ G) f X'
 μIso_hom_natural_right {X Y} X' f:=by
  apply G.map_injective
  rw [G.map_comp,G.map_comp, ← cancel_epi (μ G _ _),
   ← μ_natural_right_assoc,l.comm_tensor,l.comm_tensor_assoc]
  exact μ_natural_right (F ⋙ G) X' f
 associativity X Y Z:=by
  apply G.map_injective
  rw [G.map_comp,G.map_comp,G.map_comp,G.map_comp,
   ← cancel_epi (μ G _ _), ← cancel_epi (μ G _ _ ▷ _),
   LaxMonoidal.associativity_assoc G, ← μ_natural_left_assoc,
   ← μ_natural_right_assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
   l.comm_tensor,l.comm_tensor_assoc,l.comm_tensor,l.comm_tensor]
  exact LaxMonoidal.associativity (F ⋙ G) X Y Z
 left_unitality X:=by
  apply G.map_injective
  rw [G.map_comp,G.map_comp, ← cancel_epi (μ G _ _), ← cancel_epi (ε G ▷ _),
   ← LaxMonoidal.left_unitality G, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
   l.comm_unit,l.comm_tensor_assoc]
  exact LaxMonoidal.left_unitality (F ⋙ G) X
 right_unitality X:=by
  apply G.map_injective
  rw [G.map_comp,G.map_comp, ← cancel_epi (μ G _ _), ← cancel_epi (_ ◁ ε G),
   ← LaxMonoidal.right_unitality G, ← μ_natural_right_assoc,
   ← MonoidalCategory.whiskerLeft_comp_assoc,l.comm_unit,l.comm_tensor_assoc]
  exact LaxMonoidal.right_unitality (F ⋙ G) X
}
lemma braidedLaw [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (hG:G.BraidedLaw) (h:(F ⋙ G).BraidedLaw):
  letI:=l.monoidal
  F.BraidedLaw:=by
 intro X Y
 change (l.tensor X Y).hom ≫ _=_ ≫ (l.tensor Y X).hom
 apply G.map_injective
 rw [G.map_comp,G.map_comp, ← cancel_epi (μ G _ _),
  l.comm_tensor_assoc,BX.Follow.two (hG (F.obj X) (F.obj Y)),l.comm_tensor]
 exact h X Y
variable (F G)
noncomputable def ofFullyFaithful [G.Full]:F.MonoidalLift G where
 unit:=G.preimageIso ((εIso G).symm ≪≫ εIso (F ⋙ G))
 tensor X Y:=G.preimageIso ((μIso G _ _).symm ≪≫ μIso (F ⋙ G) X Y)
 comm_unit:=by simp
 comm_tensor X Y:=by simp
end MonoidalLift
end Lift
section Pullback
variable [MonoidalCategory E] (G:D ⥤ E)
structure MonoidalPullback where
 unit:D
 tensor:D → D → D
 unitIso:𝟙_ E ≅ G.obj unit
 tensorIso (X Y:D):G.obj X ⊗ G.obj Y ≅ G.obj (tensor X Y)
namespace MonoidalPullback
noncomputable section
variable {G} [G.Faithful] [G.Full] (p:G.MonoidalPullback)
abbrev struct:MonoidalCategoryStruct D where
 tensorUnit:=p.unit
 tensorObj:=p.tensor
 whiskerLeft X _ _ g:=G.preimage ((p.tensorIso _ _).inv ≫ G.obj X ◁ G.map g ≫
  (p.tensorIso _ _).hom)
 whiskerRight f Y:=G.preimage ((p.tensorIso _ _).inv ≫ G.map f ▷ G.obj Y ≫
  (p.tensorIso _ _).hom)
 tensorHom f g:=G.preimage ((p.tensorIso _ _).inv ≫ (G.map f ⊗ₘ G.map g) ≫
  (p.tensorIso _ _).hom)
 associator X Y Z:=G.preimageIso (
  ((p.tensorIso _ _).symm ≪≫ ((p.tensorIso _ _).symm ⊗ᵢ .refl _)) ≪≫
   α_ (G.obj X) (G.obj Y) (G.obj Z) ≪≫
   ((.refl _ ⊗ᵢ p.tensorIso _ _) ≪≫ p.tensorIso _ _))
 leftUnitor X:=G.preimageIso (((p.tensorIso _ _).symm ≪≫ (p.unitIso.symm ⊗ᵢ .refl _))
  ≪≫ λ_ (G.obj X))
 rightUnitor X:=G.preimageIso (((p.tensorIso _ _).symm ≪≫ (.refl _ ⊗ᵢ p.unitIso.symm))
  ≪≫ ρ_ (G.obj X))
open CategoryTheory.Monoidal
def data:letI:=p.struct; InducingFunctorData G:=
 letI:=p.struct
 { μIso:=p.tensorIso
   εIso:=p.unitIso
   whiskerLeft_eq:=by intros; exact G.map_preimage _
   whiskerRight_eq:=by intros; exact G.map_preimage _
   tensorHom_eq:=by intros; exact G.map_preimage _
   associator_eq:=by intros; exact G.map_preimage _
   leftUnitor_eq:=by intros; exact G.map_preimage _
   rightUnitor_eq:=by intros; exact G.map_preimage _ }
abbrev monoidalCategory:MonoidalCategory D:=
 letI:=p.struct
 induced G p.data
abbrev monoidal:letI:=p.monoidalCategory; G.Monoidal:=
 letI:=p.struct
 fromInducedMonoidal G p.data
end
end MonoidalPullback
end Pullback
lemma braidedLaw_ofFullyFaithful [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory E]
  (G:D ⥤ E) [G.Monoidal] [G.Faithful] [G.Full]:
  letI:=BraidedCategory.ofFullyFaithful G
  G.BraidedLaw:=by
 intro X Y
 change μ G _ _ ≫ G.map (G.preimage
  ((μIso G _ _).symm ≪≫ β_ (G.obj X) (G.obj Y) ≪≫ μIso G _ _).hom)=_
 simp
open BraidedCategory SymmetricCategory
end Functor
section
open CurveBSD.CategoryTheory.Functor
open CurveBSD
open CategoryTheory CategoryTheory.Functor
open Category MonoidalCategory
open LaxMonoidal OplaxMonoidal CategoryTheory.Functor.Monoidal
variable {C D E:Type*} [Category* C] [Category* D] [Category* E]
open BraidedCategory SymmetricCategory
abbrev SymmetricCategory.ofEssSurj
  [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [BraidedCategory D]
  (F:C ⥤ D) [F.Braided] [F.EssSurj]:SymmetricCategory D where
 symmetry X Y:=by
  have h (X Y:C):
    (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom=𝟙 _:=by
   rw [← cancel_mono (μ F _ _),assoc, ← LaxBraided.braided, ← LaxBraided.braided_assoc,
    ← F.map_comp,symmetry,F.map_id,comp_id,id_comp]
  rw [← cancel_epi ((F.objObjPreimageIso X).hom ⊗ₘ (F.objObjPreimageIso Y).hom),
   braiding_naturality_assoc,braiding_naturality, ← assoc,h,id_comp,comp_id]
end
namespace Functor
open CurveBSD
open CategoryTheory CategoryTheory.Functor
open Category MonoidalCategory
open LaxMonoidal OplaxMonoidal CategoryTheory.Functor.Monoidal
variable {C D E:Type*} [Category* C] [Category* D] [Category* E]
open BraidedCategory SymmetricCategory
section Comparisons
variable [MonoidalCategory C] [MonoidalCategory D]
structure Comparisons (F:C ⥤ D) where
 unit:𝟙_ D ≅ F.obj (𝟙_ C)
 tensor (X Y:C):F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
def comparisons (F:C ⥤ D) [F.Monoidal]:F.Comparisons:=
 ⟨εIso F,μIso F⟩
namespace Comparisons
variable {F:C ⥤ D} (p:F.Comparisons)
def Lawful:Prop:=
 ∃ _:F.Monoidal,F.comparisons=p
lemma ext {p q:F.Comparisons}
  (hu:p.unit.hom=q.unit.hom) (ht : ∀ X Y,(p.tensor X Y).hom=(q.tensor X Y).hom):
  p=q:=by
 have hu':p.unit=q.unit:=Iso.ext hu
 have ht':p.tensor=q.tensor:=funext₂ fun _ _ => Iso.ext (ht _ _)
 cases p; cases q
 congr
lemma lawful_of_monoidal [F.Monoidal] (hu:ε F=p.unit.hom)
  (ht : ∀ X Y,μ F X Y=(p.tensor X Y).hom):p.Lawful:=
 ⟨inferInstance,ext hu ht⟩
abbrev monoidal (h:p.Lawful):F.Monoidal:=CoreMonoidal.toMonoidal {
 εIso:=p.unit
 μIso:=p.tensor
 μIso_hom_natural_left:=by
  obtain ⟨_,rfl⟩:=h
  exact μ_natural_left F
 μIso_hom_natural_right:=by
  obtain ⟨_,rfl⟩:=h
  exact μ_natural_right F
 associativity:=by
  obtain ⟨_,rfl⟩:=h
  exact LaxMonoidal.associativity F
 left_unitality:=by
  obtain ⟨_,rfl⟩:=h
  exact LaxMonoidal.left_unitality F
 right_unitality:=by
  obtain ⟨_,rfl⟩:=h
  exact LaxMonoidal.right_unitality F
}
end Comparisons
end Comparisons
end CurveBSD.CategoryTheory.Functor
end
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Localization CategoryTheory.Functor CategoryTheory.MorphismProperty CategoryTheory.Localization.Construction
namespace CurveBSD
open CurveBSD
namespace CategoryTheory.Localization
open CategoryTheory CategoryTheory.Localization
open Category CurveBSD.CategoryTheory.Functor CategoryTheory.Functor MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
universe v u
variable {C:Type*} [Category* C] [MonoidalCategory C]
 {D:Type u} [Category.{v} D] (Q:C ⥤ D)
structure StrictTensor where
 bij:Function.Bijective Q.obj
 tensor:D → D → D
 eqn (X Y:C):tensor (Q.obj X) (Q.obj Y)=Q.obj (X ⊗ Y)
namespace StrictTensor
structure Reference where
 E:Type u
 [cat:Category.{v} E]
 [mc:MonoidalCategory E]
 G:D ⥤ E
 [faithful:G.Faithful]
 [full:G.Full]
 monoidal:(Q ⋙ G).Monoidal
 braid [BraidedCategory C]:BraidedCategory E
 law [BraidedCategory C]:letI:=braid; letI:=monoidal; (Q ⋙ G).BraidedLaw
open Localization.Monoidal in
noncomputable def reference (W:MorphismProperty C) [W.IsMonoidal] [Q.IsLocalization W]:
  Reference Q:=
 { E:=LocalizedMonoidal Q W (Iso.refl _)
   cat:=inferInstance
   mc:=inferInstance
   G:=𝟭 D
   faithful:=(inferInstance:(𝟭 D).Faithful)
   full:=(inferInstance:(𝟭 D).Full)
   monoidal:=(inferInstance:(toMonoidalCategory Q W (Iso.refl _)).Monoidal)
   braid:=inferInstance
   law:=(toMonoidalCategory Q W (Iso.refl _)).braidedLaw }
namespace Reference
noncomputable local instance projection1629L78p1:BsdAux.TypeOf (@cat) := @cat
noncomputable local instance projection1629L78p2:BsdAux.TypeOf (@mc) := @mc
noncomputable local instance projection1629L78p3:BsdAux.TypeOf (@faithful) := @faithful
noncomputable local instance projection1629L78p4:BsdAux.TypeOf (@full) := @full
noncomputable local instance projection1629L78p5:BsdAux.TypeOf (@monoidal) := @monoidal
noncomputable local instance projection1629L78p6:BsdAux.TypeOf (@braid) := @braid
variable {Q} (R:Reference Q) (p:StrictTensor Q)
lemma exists_tensorIso:
  ∃ e:(X Y:D) → (R.G.obj X ⊗ R.G.obj Y ≅ R.G.obj (p.tensor X Y)),
   ∀ X Y:C,e (Q.obj X) (Q.obj Y) =
    μIso (Q ⋙ R.G) X Y ≪≫ R.G.mapIso (eqToIso (p.eqn X Y).symm):=by
 let P (xy:D×D):=
  R.G.obj xy.1 ⊗ R.G.obj xy.2 ≅ R.G.obj (p.tensor xy.1 xy.2)
 let b:=Equiv.ofBijective Q.obj p.bij
 let e:=b.prodCongr b
 let f:(xy:C×C) → P (e xy):=fun xy =>
  μIso (Q ⋙ R.G) xy.1 xy.2 ≪≫ R.G.mapIso (eqToIso (p.eqn xy.1 xy.2).symm)
 exact ⟨fun X Y => e.piCongrLeft P f (X,Y),
  fun X Y => e.piCongrLeft_apply_apply P f (X,Y)⟩
abbrev pullback:R.G.MonoidalPullback where
 unit:=Q.obj (𝟙_ C)
 tensor:=p.tensor
 unitIso:=εIso (Q ⋙ R.G)
 tensorIso:=(R.exists_tensorIso p).choose
abbrev lift:
  letI:=(R.pullback p).monoidalCategory
  letI:=(R.pullback p).monoidal
  Q.MonoidalLift R.G:=
 letI:=(R.pullback p).monoidalCategory
 letI:=(R.pullback p).monoidal
 { unit:=Iso.refl _
   tensor:=fun X Y => eqToIso (p.eqn X Y)
   comm_unit:=by rw [Iso.refl_hom,R.G.map_id,comp_id]; rfl
   comm_tensor:=by
    intro X Y
    change ((R.exists_tensorIso p).choose (Q.obj X) (Q.obj Y)).hom ≫ _=_
    erw [(R.exists_tensorIso p).choose_spec,Iso.trans_hom,mapIso_hom,
     assoc, ← R.G.map_comp]
    simp }
abbrev qMonoidal:
  letI:=(R.pullback p).monoidalCategory
  Q.Monoidal:=
 letI:=(R.pullback p).monoidalCategory
 letI:=(R.pullback p).monoidal
 (R.lift p).monoidal
variable [BraidedCategory C]
abbrev braidedCategory:
  letI:=(R.pullback p).monoidalCategory
  BraidedCategory D:=
 letI:=(R.pullback p).monoidalCategory
 letI:=(R.pullback p).monoidal
 BraidedCategory.ofFullyFaithful R.G
abbrev braided:
  letI:=(R.pullback p).monoidalCategory
  letI:=R.braidedCategory p
  Q.Braided:=
 letI:=(R.pullback p).monoidalCategory
 letI:=(R.pullback p).monoidal
 letI:=R.braidedCategory p
 let h:=(R.lift p).braidedLaw R.G.braidedLaw_ofFullyFaithful R.law
 letI:=R.qMonoidal p
 ⟨h⟩
end Reference
variable {Q} (p:StrictTensor Q)
 (W:MorphismProperty C) [W.IsMonoidal] [Q.IsLocalization W]
noncomputable local instance projection1629L154p1:BsdAux.TypeOf (@Reference.cat) := @Reference.cat
noncomputable local instance projection1629L154p2:BsdAux.TypeOf (@Reference.mc) := @Reference.mc
noncomputable local instance projection1629L154p3:BsdAux.TypeOf (@Reference.faithful) := @Reference.faithful
noncomputable local instance projection1629L154p4:BsdAux.TypeOf (@Reference.full) := @Reference.full
abbrev monoidalCategory:MonoidalCategory D:=
 ((reference Q W).pullback p).monoidalCategory
abbrev monoidal:letI:=p.monoidalCategory W; Q.Monoidal:=
 (reference Q W).qMonoidal p
abbrev braidedCategory [BraidedCategory C]:
  letI:=p.monoidalCategory W
  BraidedCategory D:=
 (reference Q W).braidedCategory p
abbrev braided [BraidedCategory C]:
  letI:=p.monoidalCategory W
  letI:=p.braidedCategory W
  Q.Braided:=
 (reference Q W).braided p
abbrev symmetricCategory [SymmetricCategory C]:
  letI:=p.monoidalCategory W
  SymmetricCategory D:=
 letI:=p.monoidalCategory W
 letI:=p.braidedCategory W
 letI:=p.braided W
 letI:=Localization.essSurj Q W
 SymmetricCategory.ofEssSurj Q
end StrictTensor
end CategoryTheory.Localization
namespace CategoryTheory.MorphismProperty
open CategoryTheory CategoryTheory.MorphismProperty
open Category CurveBSD.CategoryTheory.Functor CategoryTheory.Functor MonoidalCategory Localization
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable {C:Type*} [Category* C] [MonoidalCategory C] (W:MorphismProperty C)
abbrev strictTensor:StrictTensor W.Q where
 bij:=(Construction.objEquiv W).bijective
 tensor X Y:=W.Q.obj (X.as.obj ⊗ Y.as.obj)
 eqn _ _:=rfl
variable [W.IsMonoidal]
instance:MonoidalCategory W.Localization:=W.strictTensor.monoidalCategory W
instance:W.Q.Monoidal:=W.strictTensor.monoidal W
instance [BraidedCategory C]:BraidedCategory W.Localization:=
 W.strictTensor.braidedCategory W
instance [BraidedCategory C]:W.Q.Braided:=W.strictTensor.braided W
instance [SymmetricCategory C]:SymmetricCategory W.Localization:=
 W.strictTensor.symmetricCategory W
lemma ε_Q:ε W.Q=𝟙 _:=rfl
lemma μ_Q (X Y):μ W.Q X Y=𝟙 _:=rfl
lemma δ_Q (X Y):δ W.Q X Y=𝟙 _:=rfl
lemma Q_map_braiding [BraidedCategory C] (X Y:C):
  W.Q.map (β_ X Y).hom =
   (β_ (W.Q.obj X) (W.Q.obj Y)).hom:=by
 erw [map_braiding,δ_Q,μ_Q,id_comp,comp_id]
end CategoryTheory.MorphismProperty
namespace CategoryTheory
open CategoryTheory
open Category CurveBSD.CategoryTheory.Functor CategoryTheory.Functor Localization MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable {C D E:Type*} [Category* C] [Category* D] [Category* E]
 [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
namespace Functor.Comparisons
variable {F:D ⥤ E} (p:F.Comparisons)
 (Q:C ⥤ D) [Q.Monoidal] (G:C ⥤ E) [G.Monoidal] (e:Q ⋙ F ≅ G)
lemma lawful_of_localization (W:MorphismProperty C)
  [W.ContainsIdentities] [Q.IsLocalization W] (hs:Function.Surjective Q.obj)
  (hu:(p.unit.hom ≫ F.map (ε Q)) ≫ e.hom.app _=ε G)
  (ht : ∀ X Y,
   ((p.tensor (Q.obj X) (Q.obj Y)).hom ≫ F.map (μ Q X Y)) ≫ e.hom.app _ =
   (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y):p.Lawful:=by
 let:Lifting Q W G F:=⟨e⟩
 let:=Localization.Monoidal.functorMonoidalOfComp Q W F G
 have:e.hom.IsMonoidal:=Localization.Monoidal.lifting_isMonoidal Q W F G
 apply p.lawful_of_monoidal
 · erw [← cancel_mono (F.map (ε Q)), ← cancel_mono (e.hom.app _),hu]
   exact NatTrans.IsMonoidal.unit (τ:=e.hom)
 · intro X Y
   obtain ⟨X,rfl⟩:=hs X
   obtain ⟨Y,rfl⟩:=hs Y
   erw [← cancel_mono (F.map (μ Q X Y)), ← cancel_mono (e.hom.app _),ht]
   exact NatTrans.IsMonoidal.tensor (τ:=e.hom) X Y
end Functor.Comparisons
namespace Localization.Construction
open CategoryTheory.Localization.Construction
variable {W:MorphismProperty C} (F:C ⥤ D) (h:W.IsInvertedBy F)
def liftIso:W.Q ⋙ lift F h ≅ F:=
 NatIso.ofComponents (fun X => Iso.refl _) (by
  intro X Y f
  erw [Iso.refl_hom,Iso.refl_hom,comp_id,id_comp]
  have e:=Functor.congr_hom (fac F h) f
  change _=𝟙 (F.obj X) ≫ F.map f ≫ 𝟙 (F.obj Y) at e
  erw [comp_id,id_comp] at e
  exact e)
omit [MonoidalCategory C] [MonoidalCategory D] in
lemma liftIso_hom_app (X:C):(liftIso F h).hom.app X=𝟙 (F.obj X):=rfl
omit [MonoidalCategory C] [MonoidalCategory D] in
lemma lift_map_Q {X Y:C} (f:X ⟶ Y):
  (lift F h).map (W.Q.map f)=F.map f:=by
 have e:=(liftIso F h).hom.naturality f
 erw [liftIso_hom_app,liftIso_hom_app,comp_id,id_comp] at e
 exact e
variable [W.IsMonoidal]
section
variable [F.Monoidal]
abbrev liftComparisons:(lift F h).Comparisons where
 unit:=εIso F
 tensor X Y:=μIso F X.as.obj Y.as.obj
instance:(lift F h).Monoidal:=
 (liftComparisons F h).monoidal (Comparisons.lawful_of_localization _ W.Q F (liftIso F h) W
  (objEquiv W).surjective
  (by erw [liftIso_hom_app,W.ε_Q,CategoryTheory.Functor.map_id,comp_id,comp_id]; rfl)
  (by
   intro X Y
   erw [liftIso_hom_app,liftIso_hom_app,liftIso_hom_app,W.μ_Q,CategoryTheory.Functor.map_id,
    comp_id,comp_id,id_tensorHom_id,id_comp]
   rfl))
lemma lift_ε:ε (lift F h)=ε F:=rfl
lemma lift_μ (X Y):μ (lift F h) (W.Q.obj X) (W.Q.obj Y)=μ F X Y:=rfl
instance:(liftIso F h).hom.IsMonoidal where
 unit:=by erw [comp_ε,liftIso_hom_app,comp_id,W.ε_Q,CategoryTheory.Functor.map_id,comp_id,lift_ε]
 tensor X Y:=by
  erw [comp_μ,liftIso_hom_app,liftIso_hom_app,liftIso_hom_app,comp_id,
   id_tensorHom_id,id_comp,W.μ_Q,CategoryTheory.Functor.map_id,comp_id,lift_μ]
end
instance [BraidedCategory C] [BraidedCategory D] [F.Braided]:(lift F h).Braided where
 braided X Y:=by
  obtain ⟨X,rfl⟩:=W.strictTensor.bij.surjective X
  obtain ⟨Y,rfl⟩:=W.strictTensor.bij.surjective Y
  erw [← W.Q_map_braiding,lift_map_Q]
  exact F.braidedLaw X Y
end Localization.Construction
end CategoryTheory
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.CategoryTheory
open CategoryTheory
variable {C:Type*} [Category* C] [Preadditive C] {R:Type*} [Semiring R] [Linear R C]
instance (priority:=low):Linear R Cᵒᵖ where
 homModule X Y:=AddEquiv.module R
  { opEquiv X Y with map_add':=unop_add C }
 smul_comp _ _ _ r f g:=Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
 comp_smul _ _ _ f r g:=Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)
@[simp] theorem unop_smul {X Y:Cᵒᵖ} (r:R) (f:X ⟶ Y):
  (r•f).unop=r•f.unop:=rfl
@[simp] theorem op_smul {X Y:C} (r:R) (f:X ⟶ Y):
  (r•f).op=r•f.op:=rfl
end CurveBSD.CategoryTheory
end
section
universe u v
open CategoryTheory
open CurveBSD CochainComplex CategoryTheory.ShortComplex CategoryTheory.ShortComplex.ShortExact
namespace CurveBSD
open CurveBSD
open CategoryTheory HomologicalComplex
namespace CochainComplex
open CochainComplex
variable {R:Type u} [Ring R] (K:CochainComplex (ModuleCat.{v} R) ℤ) (i:ℤ)
def cyc (x:K.X i) (hx:K.d i (i+1) x=0):K.cycles i:=
 cyclesMk K x _ (by simp) hx
@[simp] lemma iCycles_cyc (x:K.X i) (hx:K.d i (i+1) x=0):
  K.iCycles i (K.cyc i x hx)=x:=
 i_cyclesMk K x _ (by simp) hx
def cls (x:K.X i) (hx:K.d i (i+1) x=0):K.homology i:=
 K.homologyπ i (K.cyc i x hx)
lemma iCycles_injective:Function.Injective (K.iCycles i):=
 (ModuleCat.mono_iff_injective _).mp inferInstance
lemma d_iCycles_zero (x:K.cycles i):K.d i (i+1) (K.iCycles i x)=0:=
 ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) x
@[simp] lemma cyc_iCycles (x:K.cycles i):
  K.cyc i (K.iCycles i x) (K.d_iCycles_zero i x)=x:=
 K.iCycles_injective i (K.iCycles_cyc ..)
@[simp] lemma cls_iCycles (x:K.cycles i):
  K.cls i (K.iCycles i x) (K.d_iCycles_zero i x)=K.homologyπ i x:=by
 rw [cls,cyc_iCycles]
lemma exists_cls (c:K.homology i) : ∃ x hx,K.cls i x hx=c:=by
 obtain ⟨x,rfl⟩:=(ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance c
 exact ⟨_,_,K.cls_iCycles i x⟩
lemma cls_congr {x y:K.X i} {hx hy} (h:x=y):
  K.cls i x hx=K.cls i y hy:=by cases h; rfl
lemma d_d_apply (j k:ℤ) (x:K.X i):K.d j k (K.d i j x)=0:=
 ConcreteCategory.congr_hom (K.d_comp_d i j k) x
lemma cyc_d (j:ℤ) (y:K.X j):
  K.cyc i (K.d j i y) (K.d_d_apply ..)=K.toCycles j i y:=by
 apply K.iCycles_injective i
 rw [iCycles_cyc, ← ModuleCat.comp_apply,HomologicalComplex.toCycles_i]
@[simp] lemma cls_d (j:ℤ) (y:K.X j):
  K.cls i (K.d j i y) (K.d_d_apply ..)=0:=by
 rw [cls,cyc_d]
 exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ j i) y
lemma cls_eq_zero_iff' (j:ℤ) (h:j+1=i) (x:K.X i) (hx:K.d i (i+1) x=0):
  K.cls i x hx=0 ↔ ∃ y:K.X j,K.d j i y=x:=by
 constructor
 · intro H
   let S:=ShortComplex.mk (K.toCycles j i) (K.homologyπ i) (K.toCycles_comp_homologyπ j i)
   have hS:S.Exact:=
    S.exact_of_g_is_cokernel (K.homologyIsCokernel j i (by simpa [sub_eq_iff_eq_add] using h.symm))
   obtain ⟨y,hy⟩:=S.moduleCat_exact_iff.mp hS (K.cyc i x hx) H
   refine ⟨y, ?_⟩
   change K.toCycles j i y=_ at hy
   rw [← K.toCycles_i j i,ModuleCat.comp_apply,hy,iCycles_cyc]
 · rintro ⟨y,rfl⟩
   exact K.cls_d i j y
lemma cls_eq_zero_iff (x:K.X i) (hx:K.d i (i+1) x=0):
  K.cls i x hx=0 ↔ ∃ y:K.X (i-1),K.d (i-1) i y=x:=
 K.cls_eq_zero_iff' i _ (sub_add_cancel ..) x hx
def cyclesEquivKer:K.cycles i ≃ₗ[R] LinearMap.ker (K.d i (i+1)).hom:=
 { (K.iCycles i).hom.codRestrict _ (K.d_iCycles_zero i) with
   invFun:=fun x ↦ K.cyc i x x.prop
   left_inv:=K.cyc_iCycles i
   right_inv:=fun _ ↦ Subtype.ext (K.iCycles_cyc ..) }
def clsMap:LinearMap.ker (K.d i (i+1)).hom →ₗ[R] K.homology i:=
 (K.homologyπ i).hom.comp (K.cyclesEquivKer i).symm.toLinearMap
@[simp] lemma cls_zero:K.cls i 0 (map_zero _)=0:=
 (K.clsMap i).map_zero
section
variable {x y:K.X i} (hx:K.d i (i+1) x=0) (hy:K.d i (i+1) y=0)
lemma cls_add:K.cls i (x+y) (by rw [map_add,hx,hy,add_zero]) =
  K.cls i x hx+K.cls i y hy:=
 (K.clsMap i).map_add ⟨x,hx⟩ ⟨y,hy⟩
lemma cls_sub:K.cls i (x-y) (by rw [map_sub,hx,hy,sub_zero]) =
  K.cls i x hx-K.cls i y hy:=
 map_sub (K.clsMap i) ⟨x,hx⟩ ⟨y,hy⟩
end
variable {K i} {L:CochainComplex (ModuleCat.{v} R) ℤ}
lemma d_f_apply (f:K ⟶ L) (i j:ℤ) (x:K.X i):
  L.d i j (f.f i x)=f.f j (K.d i j x):=
 ConcreteCategory.congr_hom (f.comm i j) x
lemma d_f_zero (f:K ⟶ L) (i:ℤ) (x:K.X i) (hx:K.d i (i+1) x=0):
  L.d i (i+1) (f.f i x)=0:=by
 rw [d_f_apply,hx,map_zero]
lemma cyclesMap_cyc (f:K ⟶ L) (i:ℤ) (x:K.X i) (hx:K.d i (i+1) x=0):
  cyclesMap f i (K.cyc i x hx)=L.cyc i (f.f i x) (d_f_zero f i x hx):=by
 apply L.iCycles_injective i
 rw [← ModuleCat.comp_apply,HomologicalComplex.cyclesMap_i,ModuleCat.comp_apply,iCycles_cyc,iCycles_cyc]
lemma homologyMap_cls (f:K ⟶ L) (i:ℤ) (x:K.X i) (hx:K.d i (i+1) x=0):
  homologyMap f i (K.cls i x hx)=L.cls i (f.f i x) (d_f_zero f i x hx):=by
 rw [cls, ← ModuleCat.comp_apply,HomologicalComplex.homologyπ_naturality,ModuleCat.comp_apply,cyclesMap_cyc]
 rfl
end CochainComplex
namespace CategoryTheory.ShortComplex.ShortExact
open CategoryTheory.ShortComplex CategoryTheory.ShortComplex.ShortExact
variable {R:Type u} [Ring R] {S:ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)}
 (hS:S.ShortExact) (i j:ℤ)
lemma δ_cls (hij:i+1=j)
  (x:S.X₃.X i) (hx:S.X₃.d i (i+1) x=0)
  (y:S.X₂.X i) (hy:S.g.f i y=x)
  (z:S.X₁.X j) (hz:S.f.f j z=S.X₂.d i j y):
  hS.δ i j hij (S.X₃.cls i x hx)=S.X₁.cls j z
   (d_eq_zero_of_f_eq_d_apply hS i j y z hz (j+1)):=by
 subst j
 exact hS.δ_apply i (i+1) rfl x hx y hy z hz _ (by simp)
end CategoryTheory.ShortComplex.ShortExact
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory HomologicalComplex CategoryTheory.Functor
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory
namespace HomologicalComplex
open HomologicalComplex
variable {R:Type*} [Semiring R] {C:Type*} [Category* C] [Preadditive C] [Linear R C]
 {ι:Type*} {c:ComplexShape ι}
 {K L:HomologicalComplex C c}
section
variable (a:R) (φ:K ⟶ L) (i:ι) [K.HasHomology i] [L.HasHomology i]
lemma homologyMap_smul:homologyMap (a•φ) i=a•homologyMap φ i:=
 ShortComplex.homologyMap_smul ((shortComplexFunctor C c i).map φ) a
lemma cyclesMap_smul:cyclesMap (a•φ) i=a•cyclesMap φ i:=
 ShortComplex.cyclesMap_smul ((shortComplexFunctor C c i).map φ) a
lemma opcyclesMap_smul:opcyclesMap (a•φ) i=a•opcyclesMap φ i:=
 ShortComplex.opcyclesMap_smul ((shortComplexFunctor C c i).map φ) a
end
variable [CategoryWithHomology C]
instance (i:ι):Functor.Linear R (homologyFunctor C c i) where
 map_smul f a:=homologyMap_smul a f i
instance (i:ι):Functor.Linear R (cyclesFunctor C c i) where
 map_smul f a:=cyclesMap_smul a f i
instance (i:ι):Functor.Linear R (opcyclesFunctor C c i) where
 map_smul f a:=opcyclesMap_smul a f i
end HomologicalComplex
open HomologicalComplex HomologicalComplex in
lemma HomologicalComplex.homologyMap_square
  {D:Type*} [Category* D] [Abelian D]
  {ι:Type*} {s:ComplexShape ι}
  {A B C E:HomologicalComplex D s}
  {a:A ⟶ B} {b:B ⟶ E} {c:A ⟶ C} {d:C ⟶ E}
  (h:a ≫ b=c ≫ d) (i:ι):
  homologyMap a i ≫ homologyMap b i=homologyMap c i ≫ homologyMap d i:=by
 rw [← homologyMap_comp, ← homologyMap_comp,h]
namespace CategoryTheory
open HomologicalComplex HomologicalComplex
section
variable {D:Type*} [Category* D] [Abelian D]
 {ι:Type*} {s:ComplexShape ι}
 {A B C:HomologicalComplex D s} {u:A ⟶ B} {v:B ⟶ C}
lemma IsSES.of_f (h : ∀ i,IsSES (u.f i) (v.f i)):IsSES u v:=by
 have w:u ≫ v=0:=by ext i; exact (h i).zero
 exact (shortExact_of_degreewise_shortExact (ShortComplex.mk u v w)
  (fun i ↦ (h i).shortExact)).ses
end
namespace IsSES
section
variable {D:Type*} [Category* D] [Abelian D]
 {A B C:CochainComplex D ℤ}
 {f:A ⟶ B} {g:B ⟶ C} (h:IsSES f g)
def δ' (i j:ℤ) (hij:i+1=j):C.homology i ⟶ A.homology j:=
 h.shortExact.δ i j hij
abbrev δ (i:ℤ):C.homology i ⟶ A.homology (i+1):=h.δ' i (i+1) rfl
lemma exact₁' (i j:ℤ) (hij:i+1=j):ExactPair (h.δ' i j hij) (homologyMap f j):=
 (h.shortExact.homology_exact₁ i j hij).pair
include h in
lemma exact₂ (i:ℤ):ExactPair (homologyMap f i) (homologyMap g i):=
 (h.shortExact.homology_exact₂ i).pair
lemma exact₃' (i j:ℤ) (hij:i+1=j):ExactPair (homologyMap g i) (h.δ' i j hij):=
 (h.shortExact.homology_exact₃ i j hij).pair
lemma exact₁ (i:ℤ):ExactPair (h.δ i) (homologyMap f (i+1)):=
 h.exact₁' i _ rfl
lemma exact₃ (i:ℤ):ExactPair (homologyMap g i) (h.δ i):=
 h.exact₃' i _ rfl
variable {A' B' C':CochainComplex D ℤ}
 {f':A' ⟶ B'} {g':B' ⟶ C'} (h':IsSES f' g')
 (a:A ⟶ A') (b:B ⟶ B') (c:C ⟶ C')
 (hf:a ≫ f'=f ≫ b) (hg:b ≫ g'=g ≫ c)
include b hf hg
end
section
variable {D:Type*} [Category* D] [Abelian D]
 {J:Type*} [Category* J]
 {A B C:J ⥤ CochainComplex D ℤ}
 {f:A ⟶ B} {g:B ⟶ C} (h:IsSES f g)
open CategoryTheory.Functor
end
end IsSES
universe u v
variable {R:Type u} [Ring R]
section
variable {A B C:ModuleCat.{v} R}
 {f:A ⟶ B} {g:B ⟶ C}
open ShortComplex.ShortExact
lemma ExactPair.ex (h:ExactPair f g):Function.Exact f g:=
 (moduleCat_exact_iff_function_exact _).mp h.exact
lemma ExactPair.of_module (h:Function.Exact f g):ExactPair f g:=
 ⟨by ext x; exact h.apply_apply_eq_zero x,
  (moduleCat_exact_iff_function_exact _).mpr h⟩
lemma IsSES.of_module (hf:Function.Injective f)
  (he:Function.Exact f g) (hg:Function.Surjective g):IsSES f g:=
 ⟨.of_module he,(ModuleCat.mono_iff_injective f).mpr hf,
  (ModuleCat.epi_iff_surjective g).mpr hg⟩
end
namespace IsSES
open ShortComplex.ShortExact
variable {A B C:CochainComplex (ModuleCat.{v} R) ℤ}
 {f:A ⟶ B} {g:B ⟶ C} (h:IsSES f g)
include h in
lemma cycle_of_lift (i j:ℤ) (y:B.X i)
  (z:A.X j) (hz:f.f j z=B.d i j y):
  A.d j (j+1) z=0:=
 d_eq_zero_of_f_eq_d_apply h.shortExact i j y z hz (j+1)
lemma δ'_cls (i j:ℤ) (hij:i+1=j)
  (x:C.X i) (hx:C.d i (i+1) x=0)
  (y:B.X i) (hy:g.f i y=x)
  (z:A.X j) (hz:f.f j z=B.d i j y):
  h.δ' i j hij (C.cls i x hx)=A.cls j z (h.cycle_of_lift i j y z hz):=
 h.shortExact.δ_cls i j hij x hx y hy z hz
lemma δ_cls (i:ℤ)
  (x:C.X i) (hx:C.d i (i+1) x=0)
  (y:B.X i) (hy:g.f i y=x)
  (z:A.X (i+1)) (hz:f.f (i+1) z=B.d i (i+1) y):
  h.δ i (C.cls i x hx)=A.cls (i+1) z (h.cycle_of_lift i (i+1) y z hz):=
 h.δ'_cls i (i+1) rfl x hx y hy z hz
variable {A' B' C':CochainComplex (ModuleCat.{v} R) ℤ}
 {f':A' ⟶ B'} {g':B' ⟶ C'} (h':IsSES f' g')
 (a:A ⟶ A') (b:B ⟶ B') (c:C ⟶ C')
 (hf:a ≫ f'=f ≫ b) (hg:b ≫ g'=g ≫ c)
include b hf hg
end IsSES
end CategoryTheory
end CurveBSD
end
end
section
open Representation
namespace CurveBSD
variable {H G:Type*} [Group H] [Group G]
namespace BSD.Common
variable {ι:Type*}
structure IsTransversal (φ:H →* G) (t:ι → G):Prop where
 cover (g:G) : ∃ h i,g=φ h*t i
 disjoint (h:H) (i j:ι):φ h*t i=t j → i=j
namespace IsTransversal
lemma standard (φ:H →* G):IsTransversal φ (fun i:G ⧸ φ.range => i.out⁻¹) where
 cover g:=by
  let i:G ⧸ φ.range := ↑(g⁻¹)
  have he:(↑(g⁻¹):G ⧸ φ.range) = ↑i.out:=i.out_eq.symm
  obtain ⟨h,hh⟩:=QuotientGroup.eq.mp he
  exact ⟨h,i,by simp [hh]⟩
 disjoint h i j he:=by
  change φ h*i.out⁻¹=j.out⁻¹ at he
  have hi:(↑(j.out):G ⧸ φ.range) = ↑(i.out):=
   QuotientGroup.eq.mpr ⟨h,by rw [← he,inv_mul_cancel_right]⟩
  exact j.out_eq.symm.trans (hi.trans i.out_eq) |>.symm
open Representation
variable {k V:Type*} [Semiring k] [AddCommMonoid V] [Module k V]
  {φ:H →* G} {t:ι → G} (ht:IsTransversal φ t) (ρ:Representation k H V)
def restrictLinear (φ:H →* G) (t:ι → G) (ρ:Representation k H V):
  coindV φ ρ →ₗ[k] (ι → V) where
 toFun f i:=f.1 (t i)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
include ht
lemma injective:Function.Injective (restrictLinear φ t ρ):=by
 intro f f' he
 ext g
 obtain ⟨h,i,rfl⟩:=ht.cover g
 rw [f.2,f'.2]
 exact congrArg (ρ h) (congrFun he i)
lemma surjective (hinj:Function.Injective φ):
  Function.Surjective (restrictLinear φ t ρ):=by
 intro v
 choose hn j eqn using ht.cover
 let f:G → V:=fun g ↦ ρ (hn g) (v (j g))
 have hf (g h i) (he:g=φ h*t i):f g=ρ h (v i):=by
  have hji:j g=i:=ht.disjoint (h⁻¹*hn g) _ _ (by
   rw [map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul, ← eqn,he])
  have hhn:hn g=h:=hinj (mul_right_cancel (b:=t i) (by rw [← he, ← hji, ← eqn]))
  simp [f,hji,hhn]
 refine ⟨⟨f, ?_⟩, ?_⟩
 · intro h g
   obtain ⟨h',i,rfl⟩:=ht.cover g
   rw [hf _ (h*h') i (by simp [mul_assoc]),hf _ h' i rfl,map_mul,Module.End.mul_apply]
 · ext i
   change f (t i)=_
   rw [hf _ 1 i (by simp),map_one,Module.End.one_apply]
noncomputable def equiv (hinj:Function.Injective φ):coindV φ ρ ≃ₗ[k] (ι → V):=
 LinearEquiv.ofBijective (restrictLinear φ t ρ) ⟨ht.injective ρ,ht.surjective ρ hinj⟩
lemma equiv_apply (hinj:Function.Injective φ) (f:coindV φ ρ) (i):
  ht.equiv ρ hinj f i=f.1 (t i):=rfl
lemma equiv_symm_apply (hinj:Function.Injective φ) (v) (h i):
  ((ht.equiv ρ hinj).symm v).1 (φ h*t i)=ρ h (v i):=by
 rw [((ht.equiv ρ hinj).symm v).2, ← ht.equiv_apply ρ hinj,LinearEquiv.apply_symm_apply]
end IsTransversal
end BSD.Common
namespace Representation
open Representation
open BSD.Common
section Module
variable {k V:Type*} [Ring k] [AddCommGroup V] [Module k V]
  (φ:H →* G) (ρ:Representation k H V) [Module.Finite k V] [φ.range.FiniteIndex]
instance [IsNoetherianRing k]:Module.Finite k (coindV φ ρ):=
 Module.Finite.of_injective _ ((IsTransversal.standard φ).injective ρ)
lemma finrank_coindV [StrongRankCondition k] [Module.Free k V] (hinj:Function.Injective φ):
  Module.finrank k (coindV φ ρ)=φ.range.index*Module.finrank k V:=by
 let:=Fintype.ofFinite (G ⧸ φ.range)
 rw [((IsTransversal.standard φ).equiv ρ hinj).finrank_eq,Module.finrank_pi_fintype]
 simp [Subgroup.index,Nat.card_eq_fintype_card]
end Module
variable {k V:Type*} [CommRing k] [AddCommGroup V] [Module k V]
  (φ:H →* G) (ρ:Representation k H V)
def coindInvariantsEquiv:(coind φ ρ).invariants ≃ₗ[k] ρ.invariants where
 toFun f:=⟨f.1.1 1,fun h ↦ by
  rw [← f.1.2,mul_one, ← one_mul (φ h)]
  exact congrFun (congrArg Subtype.val (f.2 (φ h))) 1⟩
 invFun v:=⟨⟨fun _ ↦ v.1,fun h _ ↦ (v.2 h).symm⟩,fun _ ↦ rfl⟩
 left_inv f:=by
  ext g
  have hh:f.1.1 (1*g)=f.1.1 1:=congrFun (congrArg Subtype.val (f.2 g)) 1
  rw [one_mul] at hh
  exact hh.symm
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
end Representation
end CurveBSD
end
noncomputable section
open CurveBSD Representation TensorProduct
namespace CurveBSD
open CurveBSD
namespace RepNotation
end RepNotation
namespace Representation
open Representation
variable {G H:Type*} [Monoid G] [Monoid H]
section Semiring
variable {R V:Type*} [Semiring R] [AddCommMonoid V] [Module R V]
abbrev pull (φ:H →* G) (ρ:Representation R G V):Representation R H V:=
 ρ.comp φ
@[simp] lemma pull_apply (φ:H →* G) (ρ:Representation R G V) (h:H):
  ρ.pull φ h=ρ (φ h):=rfl
section Pi
variable {ι:Type*} {X:ι → Type*} [∀ i,AddCommMonoid (X i)] [∀ i,Module R (X i)]
 (ρ : ∀ i,Representation R G (X i))
def pi:Representation R G (∀ i,X i) where
 toFun g:=LinearMap.piMap (fun i => ρ i g)
 map_one':=by ext; simp
 map_mul' _ _:=by ext; simp
@[simp] lemma pi_apply_apply (g:G) (x : ∀ i,X i) (i:ι):
  pi ρ g x i=ρ i g (x i):=rfl
end Pi
section Restrict
variable (S:Type*) [Semiring S] [SMul S R] [Module S V] [IsScalarTower S R V]
def restrictScalars (ρ:Representation R G V):Representation S G V where
 toFun g:=(ρ g).restrictScalars S
 map_one':=by rw [map_one]; rfl
 map_mul' _ _:=by rw [map_mul]; rfl
@[simp] lemma restrictScalars_apply (ρ:Representation R G V) (g:G) (v:V):
  ρ.restrictScalars S g v=ρ g v:=rfl
end Restrict
end Semiring
section CommSemiring
variable {R V:Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
section BaseChange
open scoped TensorProduct
variable (S:Type*) [Semiring S] [Algebra R S]
def baseChange (ρ:Representation R G V):Representation S G (S ⊗[R] V) where
 toFun g:=(ρ g).baseChange S
 map_one':=by rw [map_one,LinearMap.baseChange_one]
 map_mul' _ _:=by rw [map_mul,LinearMap.baseChange_mul]
lemma baseChange_apply (ρ:Representation R G V) (g:G):
  ρ.baseChange S g=(ρ g).baseChange S:=rfl
@[simp] lemma baseChange_tmul (ρ:Representation R G V) (g:G) (s:S) (v:V):
  ρ.baseChange S g (s ⊗ₜ v)=s ⊗ₜ ρ g v:=rfl
end BaseChange
def twist (χ:G →* R) (ρ:Representation R G V):Representation R G V where
 toFun g:=χ g•(ρ g)
 map_one':=by simp
 map_mul' _ _:=by rw [map_mul,map_mul,smul_mul_smul_comm]
@[simp] lemma twist_apply (χ:G →* R) (ρ:Representation R G V) (g:G):
  ρ.twist χ g=χ g•(ρ g):=rfl
def line (χ:G →* R):Representation R G R:=
 twist χ (trivial R G R)
@[simp] lemma line_apply (χ:G →* R) (g:G) (r:R):
  line χ g r=χ g*r:=rfl
end CommSemiring
section Maps
open scoped RepNotation
variable {R V W:Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] {ρ:Representation R G V} {σ:Representation R G W}
def IntertwiningMap.ofLinearMap (f:V →ₗ[R] W)
  (h : ∀ g v,f (ρ g v)=σ g (f v)):(Representation.IntertwiningMap ρ σ):=
 ⟨f,fun g => LinearMap.ext (h g)⟩
@[simp] lemma IntertwiningMap.ofLinearMap_apply (f:V →ₗ[R] W)
  (h : ∀ g v,f (ρ g v)=σ g (f v)) (v:V):
  IntertwiningMap.ofLinearMap f h v=f v:=rfl
def Equiv.ofLinearEquiv (e:V ≃ₗ[R] W)
  (h : ∀ g v,e (ρ g v)=σ g (e v)):(Representation.Equiv ρ σ):=
 .mk e fun g => LinearMap.ext (h g)
@[simp] lemma Equiv.ofLinearEquiv_apply (e:V ≃ₗ[R] W)
  (h : ∀ g v,e (ρ g v)=σ g (e v)) (v:V):
  Equiv.ofLinearEquiv e h v=e v:=rfl
lemma IntertwiningMap.comm (f:(Representation.IntertwiningMap ρ σ)) (g:G) (v:V):
  f (ρ g v)=σ g (f v):=f.isIntertwining _ _ _ _
lemma Equiv.comm (e:(Representation.Equiv ρ σ)) (g:G) (v:V):
  e (ρ g v)=σ g (e v):=e.toIntertwiningMap.comm _ _
@[simp] lemma Equiv.coe_toLinearEquiv (e:(Representation.Equiv ρ σ)):
  ⇑e.toLinearEquiv=e:=rfl
end Maps
abbrev perm (R:Type*) [Semiring R] {G:Type*} [Group G] (H:Subgroup G):
  Representation R G (MonoidAlgebra R (G ⧸ H)):=
 ofMulAction R G (G ⧸ H)
end Representation
end CurveBSD
end
section
open Representation
namespace CurveBSD
open Module
open scoped RepNotation MonoidAlgebra
namespace Representation
open Representation
private lemma simple_of_semisimple_end_dim_one
  {k A V:Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [IsSemisimpleModule A V] (h:finrank k (Module.End A V)=1):
  IsSimpleModule A V:=by
 cases subsingleton_or_nontrivial V
 · rw [finrank_zero_of_subsingleton] at h
   contradiction
 rw [isSimpleModule_iff]
 constructor
 intro p
 obtain ⟨q,hpq⟩:=exists_isCompl p
 obtain ⟨c,hc⟩:=
  (finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp h (p.projection q hpq)
 rw [← Submodule.range_projection hpq, ← hc]
 by_cases hc0:c=0
 · left; simp [hc0]
 · right
   rw [LinearMap.range_eq_top]
   intro v
   exact ⟨c⁻¹•v,by simp [hc0]⟩
variable {k G V:Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ:Representation k G V)
lemma irreducible_of_finrank_intertwiningMap_self
  [Finite G] [NeZero (Nat.card G:k)] (h:finrank k ((Representation.IntertwiningMap ρ ρ))=1):
  ρ.IsIrreducible:=by
 rw [irreducible_iff_isSimpleModule_asModule]
 apply simple_of_semisimple_end_dim_one (k:=k)
 exact (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm.finrank_eq.trans h
section CharZero
variable [CharZero k] [FiniteDimensional k V]
lemma character_hom_dim {W:Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [Fintype G] (σ:Representation k G W):
  (Nat.card G:k)⁻¹ * ∑ g,σ.character g*ρ.character g⁻¹ =
   finrank k ((Representation.IntertwiningMap ρ σ)):=by
 let:Invertible (Nat.card G:k):=invertibleOfNonzero (NeZero.ne _)
 exact card_inv_mul_sum_char_mul_char_eq_finrank _ _
lemma character_invariants_dim [Fintype G]:
  (Nat.card G:k)⁻¹ * ∑ g,ρ.character g =
   finrank k ρ.invariants:=by
 let:Invertible (Nat.card G:k):=invertibleOfNonzero (NeZero.ne _)
 exact card_inv_mul_sum_char_eq_finrank _
variable [IsAlgClosed k]
lemma irreducible_iff [Fintype G]:
  ρ.IsIrreducible ↔
   (Nat.card G:k)⁻¹ * ∑ g,ρ.character g*ρ.character g⁻¹=1:=by
 rw [character_hom_dim]
 norm_cast
 exact ⟨fun h => IsIrreducible.finrank_intertwiningMap_self ρ,
  irreducible_of_finrank_intertwiningMap_self ρ⟩
variable [Finite G]
lemma dual_irreducible_iff:
  ρ.dual.IsIrreducible ↔ ρ.IsIrreducible:=by
 let:=Fintype.ofFinite G
 simp_rw [irreducible_iff,char_dual,inv_inv]
 simp [mul_comm]
lemma irreducible_of_character_eq {W:Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] {σ:Representation k G W}
  (h:σ.IsIrreducible) (h':ρ.character=σ.character):ρ.IsIrreducible:=by
 let:=Fintype.ofFinite G
 rw [irreducible_iff,h']
 exact (irreducible_iff σ).mp h
end CharZero
@[simp] lemma character_line (χ:G →* k) (g:G):(line χ).character g=χ g:=by
 have:line χ g=χ g•(1:Module.End k k):=rfl
 simp [character,this,LinearMap.trace_one]
lemma line_irreducible [IsAlgClosed k] [CharZero k] [Finite G] (χ:G →* k):
  (line χ).IsIrreducible:=by
 let:=Fintype.ofFinite G
 rw [irreducible_iff]
 simp_rw [character_line, ← map_mul,mul_inv_cancel,map_one]
 simp [← Nat.card_eq_fintype_card,NeZero.ne]
end Representation
end CurveBSD
end
noncomputable section
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open scoped RepNotation TensorProduct
namespace Representation
open Representation
variable {R G H V W:Type*} [Monoid H]
  [AddCommMonoid V] [AddCommMonoid W]
section Semiring
variable [Semiring R] [Monoid G] [Module R V] [Module R W]
  {ρ:Representation R G V} {σ:Representation R G W}
  (f:(Representation.IntertwiningMap ρ σ)) (e:(Representation.Equiv ρ σ)) (φ:H →* G)
def IntertwiningMap.pullMap:(Representation.IntertwiningMap (ρ.pull φ) (σ.pull φ)):=
 .ofLinearMap f.toLinearMap (fun g => f.comm (φ g))
@[simp] theorem IntertwiningMap.pullMap_apply (v:V):
  f.pullMap φ v=f v:=rfl
def Equiv.pullEquiv:(Representation.Equiv (ρ.pull φ) (σ.pull φ)):=
 .ofLinearEquiv e.toLinearEquiv (fun g => e.comm (φ g))
@[simp] theorem Equiv.pullEquiv_apply (v:V):
  e.pullEquiv φ v=e v:=rfl
def Equiv.ofEq {ρ':Representation R G V} (h:ρ=ρ'):
  (Representation.Equiv ρ ρ'):=
 .ofLinearEquiv (.refl _ _) (by subst h; intros; rfl)
@[simp] theorem Equiv.ofEq_apply {ρ':Representation R G V} (h:ρ=ρ') (v:V):
  Equiv.ofEq h v=v:=rfl
section
variable {V' W':Type*} [AddCommMonoid V'] [AddCommMonoid W']
  [Module R V'] [Module R W'] {ρ':Representation R G V'} {σ':Representation R G W'}
  (e':(Representation.Equiv ρ' σ'))
def Equiv.prodEquiv:(Representation.Equiv (ρ.prod ρ') (σ.prod σ')):=
 .ofLinearEquiv (e.toLinearEquiv.prodCongr e'.toLinearEquiv)
  (fun g x => Prod.ext (e.comm g x.1) (e'.comm g x.2))
@[simp] theorem Equiv.prodEquiv_apply (x:V×V'):
  e.prodEquiv e' x=(e x.1,e' x.2):=rfl
end
section Pi
variable {ι:Type*} {V' W':ι → Type*}
  [∀ i,AddCommMonoid (V' i)] [∀ i,AddCommMonoid (W' i)]
  [∀ i,Module R (V' i)] [∀ i,Module R (W' i)]
  {ρ' : ∀ i,Representation R G (V' i)} {σ' : ∀ i,Representation R G (W' i)}
def IntertwiningMap.piMap (f' : ∀ i,(Representation.IntertwiningMap (ρ' i) (σ' i))):(Representation.IntertwiningMap (pi ρ') (pi σ')):=
 .ofLinearMap (LinearMap.piMap fun i => (f' i).toLinearMap)
  (fun _ x => funext fun i => (f' i).comm _ (x i))
@[simp] theorem IntertwiningMap.piMap_apply (f' : ∀ i,(Representation.IntertwiningMap (ρ' i) (σ' i)))
  (x : ∀ i,V' i) (i:ι):
  piMap f' x i=f' i (x i):=rfl
def Equiv.piEquiv (e' : ∀ i,(Representation.Equiv (ρ' i) (σ' i))):(Representation.Equiv (pi ρ') (pi σ')):=
 .ofLinearEquiv (LinearEquiv.piCongrRight fun i => (e' i).toLinearEquiv)
  (fun _ x => funext fun i => (e' i).comm _ (x i))
@[simp] theorem Equiv.piEquiv_apply (e' : ∀ i,(Representation.Equiv (ρ' i) (σ' i)))
  (x : ∀ i,V' i) (i:ι):
  piEquiv e' x i=e' i (x i):=rfl
end Pi
end Semiring
variable [CommSemiring R] [Module R V] [Module R W]
section
variable [Monoid G]
  {ρ:Representation R G V} {σ:Representation R G W}
  (f:(Representation.IntertwiningMap ρ σ)) (e:(Representation.Equiv ρ σ)) (χ:G →* R)
section
variable {V' W':Type*} [AddCommMonoid V'] [AddCommMonoid W']
  [Module R V'] [Module R W'] {ρ':Representation R G V'} {σ':Representation R G W'}
  (e':(Representation.Equiv ρ' σ'))
def Equiv.tensorEquiv:(Representation.Equiv (ρ.tprod ρ') (σ.tprod σ')):=
 .ofLinearEquiv (TensorProduct.congr e.toLinearEquiv e'.toLinearEquiv)
  (e.toIntertwiningMap.tensor e'.toIntertwiningMap).comm
@[simp] theorem Equiv.tensorEquiv_tmul (x:V) (y:V'):
  e.tensorEquiv e' (x ⊗ₜ y)=e x ⊗ₜ e' y:=rfl
@[simp] theorem Equiv.symm_tensorEquiv:
  (e.tensorEquiv e').symm=e.symm.tensorEquiv e'.symm:=rfl
end
def IntertwiningMap.twistMap:(Representation.IntertwiningMap (ρ.twist χ) (σ.twist χ)):=
 .ofLinearMap f.toLinearMap (by simp [f.comm])
def Equiv.twistEquiv:(Representation.Equiv (ρ.twist χ) (σ.twist χ)):=
 .ofLinearEquiv e.toLinearEquiv (e.toIntertwiningMap.twistMap χ).comm
@[simp] theorem Equiv.twistEquiv_apply (x:V):
  e.twistEquiv χ x=e x:=rfl
variable (ρ) in
def tprodLine:(Representation.Equiv (ρ.tprod (line χ)) (ρ.twist χ)):=
 .mk (TensorProduct.rid R V) (by
  intro g
  ext
  simp)
variable (ρ) in
@[simp] theorem tprodLine_tmul (x:V) (a:R):
  tprodLine ρ χ (x ⊗ₜ a)=a•x:=rfl
variable (S:Type*) [Semiring S] [Algebra R S]
def IntertwiningMap.baseChangeMap:(Representation.IntertwiningMap (ρ.baseChange S) (σ.baseChange S)):=
 ⟨f.toLinearMap.baseChange S,fun g => by
  rw [baseChange_apply,baseChange_apply, ← LinearMap.baseChange_comp,
   ← LinearMap.baseChange_comp,f.isIntertwining']⟩
@[simp] theorem IntertwiningMap.baseChangeMap_tmul (s:S) (x:V):
  f.baseChangeMap S (s ⊗ₜ x)=s ⊗ₜ f x:=rfl
def Equiv.baseChangeEquiv:(Representation.Equiv (ρ.baseChange S) (σ.baseChange S)):=
 .ofLinearEquiv (LinearEquiv.baseChange R S V W e.toLinearEquiv) (e.toIntertwiningMap.baseChangeMap S).comm
@[simp] theorem Equiv.baseChangeEquiv_tmul (s:S) (x:V):
  e.baseChangeEquiv S (s ⊗ₜ x)=s ⊗ₜ e x:=rfl
@[simp] theorem Equiv.symm_baseChangeEquiv:
  (e.baseChangeEquiv S).symm=e.symm.baseChangeEquiv S:=rfl
end
variable [Group G]
  {ρ:Representation R G V} {σ:Representation R G W}
  (f:(Representation.IntertwiningMap ρ σ)) (e:(Representation.Equiv ρ σ))
def IntertwiningMap.dualIntertwining:(Representation.IntertwiningMap σ.dual ρ.dual):=
 .ofLinearMap f.toLinearMap.dualMap (fun g x => LinearMap.ext fun y =>
  congrArg x (f.comm g⁻¹ y).symm)
@[simp] theorem IntertwiningMap.dualIntertwining_apply (x:Module.Dual R W) (y:V):
  f.dualIntertwining x y=x (f y):=rfl
def Equiv.dualEquiv:(Representation.Equiv σ.dual ρ.dual):=
 .ofLinearEquiv e.toLinearEquiv.dualMap e.toIntertwiningMap.dualIntertwining.comm
@[simp] theorem Equiv.dualEquiv_apply (x:Module.Dual R W) (y:V):
  e.dualEquiv x y=x (e y):=rfl
end Representation
namespace Representation
open Representation
variable {R G V W:Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {ρ:Representation R G V} {σ:Representation R G W}
  (f:(Representation.IntertwiningMap ρ σ)) (e:(Representation.Equiv ρ σ))
def IntertwiningMap.invariantsMap:ρ.invariants →ₗ[R] σ.invariants:=
 f.toLinearMap.restrict (fun _ h g => (f.comm g _).symm.trans (congrArg f (h g)))
@[simp] theorem IntertwiningMap.invariantsMap_coe (x:ρ.invariants):
  (f.invariantsMap x:W)=f x:=rfl
def Equiv.invariantsEquiv:ρ.invariants ≃ₗ[R] σ.invariants where
 __:=e.toIntertwiningMap.invariantsMap
 invFun:=e.symm.toIntertwiningMap.invariantsMap
 left_inv _:=Subtype.ext (e.symm_apply_apply _)
 right_inv _:=Subtype.ext (e.apply_symm_apply _)
@[simp] theorem Equiv.invariantsEquiv_coe (x:ρ.invariants):
  (e.invariantsEquiv x:W)=e x:=rfl
@[simp] theorem Equiv.symm_invariantsEquiv:
  e.invariantsEquiv.symm=e.symm.invariantsEquiv:=rfl
end Representation
open TensorProduct.AlgebraTensorModule
namespace Representation
open Representation
variable {R G V W:Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
  (S:Type*) [CommSemiring S] [Algebra R S]
section
variable (T:Type*) [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  (ρ:Representation R G V)
def baseChangeBaseChange:
  (Representation.Equiv ((ρ.baseChange S).baseChange T) (ρ.baseChange T)):=
 .ofLinearEquiv (cancelBaseChange R S T T V) (by
  intro g x
  induction x with
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]
  | tmul t y =>
    induction y with
    | add _ _ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add]
      simp only [map_add,ih₁,ih₂]
    | tmul => simp)
@[simp] theorem baseChangeBaseChange_tmul (t:T) (s:S) (x:V):
  ρ.baseChangeBaseChange S T (t ⊗ₜ (s ⊗ₜ x))=(s•t) ⊗ₜ x:=
 cancelBaseChange_tmul ..
@[simp] theorem baseChangeBaseChange_symm_tmul (t:T) (x:V):
  (ρ.baseChangeBaseChange S T).symm (t ⊗ₜ x)=t ⊗ₜ (1 ⊗ₜ x):=
 cancelBaseChange_symm_tmul ..
end
variable (ρ:Representation R G V) (σ:Representation R G W)
def baseChangeTprod:
  (Representation.Equiv ((ρ.tprod σ).baseChange S) ((ρ.baseChange S).tprod (σ.baseChange S))):=
 .ofLinearEquiv (distribBaseChange R S V W) (by
  intro g x
  induction x with
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]
  | tmul s y =>
    induction y with
    | add _ _ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add]
      simp only [map_add,ih₁,ih₂]
    | tmul => simp)
@[simp] theorem baseChangeTprod_tmul (s:S) (x:V) (y:W):
  baseChangeTprod S ρ σ (s ⊗ₜ (x ⊗ₜ y))=(s ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y):=
 distribBaseChange_tmul ..
@[simp] theorem baseChangeTprod_symm_tmul (s t:S) (x:V) (y:W):
  (baseChangeTprod S ρ σ).symm ((s ⊗ₜ x) ⊗ₜ (t ⊗ₜ y))=(s*t) ⊗ₜ (x ⊗ₜ y):=
 distribBaseChange_symm_tmul ..
end Representation
end CurveBSD
end
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open scoped RepNotation TensorProduct
namespace Representation
open Representation
section Semiring
variable (R G X V:Type*) [Semiring R] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module R V]
def permFun:Representation R G (X → V) where
 toFun g:=LinearMap.pi fun x => LinearMap.proj (g⁻¹•x)
 map_one':=by ext; simp
 map_mul' _ _:=by ext; simp [mul_smul]
variable {V}
@[simp] lemma permFun_apply (g:G) (f:X → V) (x:X):
  permFun R G X V g f x=f (g⁻¹•x):=rfl
variable [Finite X]
def permFunEquiv:(Representation.Equiv (permFun R G X R) (ofMulAction R G X)):=
 (Equiv.ofLinearEquiv
  (MonoidAlgebra.coeffLinearEquiv R ≪≫ₗ Finsupp.linearEquivFunOnFinite R R X)
  (fun g f => funext fun x => coeff_ofMulAction g f x)).symm
@[simp] lemma permFunEquiv_symm_apply (f) (x:X):
  (permFunEquiv R G X).symm f x=f.coeff x:=rfl
@[simp] lemma permFunEquiv_apply (f) (x:X):
  (permFunEquiv R G X f).coeff x=f x:=by
 exact congrFun ((permFunEquiv R G X).symm_apply_apply f) x
end Semiring
section
variable {R G X V:Type*} [CommSemiring R] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module R V] {I:Type*}
  {H:I → Type*} [∀ i,Group (H i)] (φ : ∀ i,H i →* G) (x:I → X)
structure IsPermDecomp:Prop where
 cover (y:X) : ∃ i, ∃ g:G,g•x i=y
 unique (i j:I) (g:G):g•x i=x j → i=j
 stab (i:I) (g:G):g•x i=x i ↔ g∈(φ i).range
variable {φ x}
def IsPermDecomp.map (d:IsPermDecomp φ x):
  (Representation.IntertwiningMap (permFun R G X V) (pi (fun i => coind (φ i) (trivial R _ V)))) where
 toFun f i:=⟨fun g => f (g⁻¹•x i),fun h g => by
  have:(φ i h)⁻¹•x i=x i:=
   (d.stab _ _).mpr ((φ i).range.inv_mem ⟨_,rfl⟩)
  simp [mul_smul,this]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 isIntertwining' g:=LinearMap.ext fun f => funext fun i =>
  Subtype.ext (funext fun a => by
   change f (g⁻¹•a⁻¹•x i)=f ((a*g)⁻¹•x i)
   rw [mul_inv_rev,mul_smul])
variable (R V)
def IsPermDecomp.equiv (d:IsPermDecomp φ x):
  (Representation.Equiv (permFun R G X V) (pi (fun i => coind (φ i) (trivial R _ V)))):=
 (d.map (R:=R) (V:=V)).ofBijective (by
  constructor
  · intro f f' h
    funext y
    obtain ⟨i,g,rfl⟩:=d.cover y
    rw [← inv_inv g]
    exact congrArg (fun v => (v i).1 g⁻¹) h
  · intro F
    choose j t ht using d.cover
    refine ⟨fun y => (F (j y)).1 (t y)⁻¹,funext fun i => Subtype.ext (funext fun g => ?_)⟩
    let y:=g⁻¹•x i
    change (F (j y)).1 (t y)⁻¹=(F i).1 g
    have he:(g*t y)•x (j y)=x i:=by
     rw [mul_smul,ht]
     exact smul_inv_smul _ _
    have hj:=d.unique _ _ _ he
    rw [hj] at he ⊢
    obtain ⟨h,hh⟩:=(d.stab _ _).mp he
    simpa [hh] using ((F i).2 h (t y)⁻¹).symm)
@[simp] lemma IsPermDecomp.equiv_apply (d:IsPermDecomp φ x) (f) (i) (g):
  (d.equiv R V f i).1 g=f (g⁻¹•x i):=rfl
end
section
variable (R:Type*) {G:Type*} [CommSemiring R] [Group G] (H:Subgroup G)
lemma cosetDecomp:
  IsPermDecomp (fun _:Unit => H.subtype)
   (fun _ => QuotientGroup.mk (1:G):Unit → G ⧸ H) where
 cover y:=by
  obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective y
  refine ⟨(),g, ?_⟩
  exact congrArg QuotientGroup.mk (mul_one g)
 unique _ _ _ _:=Subsingleton.elim _ _
 stab _ g:=by
  change QuotientGroup.mk (g*1)=_ ↔ _
  simp [QuotientGroup.eq]
variable (V:Type*) [AddCommMonoid V] [Module R V]
def permFunCoind:
  (Representation.Equiv (permFun R G (G ⧸ H) V) (coind H.subtype (trivial R H V))):=
 ((cosetDecomp H).equiv R V).trans (.ofLinearEquiv (.funUnique Unit _ _) (by intros; rfl))
@[simp] lemma permFunCoind_apply (f) (g):
  (permFunCoind R H V f).1 g=f (g⁻¹:G):=
 congrArg (fun x:G => f x) (mul_one _)
variable [Finite (G ⧸ H)]
def permCoind:
  (Representation.Equiv (perm R H) (coind H.subtype (trivial R H R))):=
 (permFunEquiv R G (G ⧸ H)).symm.trans (permFunCoind R H R)
@[simp] lemma permCoind_apply (f) (g):
  (permCoind R H f).1 g=f.coeff (g⁻¹:G):=
 permFunCoind_apply ..
end
end Representation
end CurveBSD
end
section
open Representation
namespace CurveBSD
open scoped RepNotation
open MonoidAlgebra
namespace Representation
open Representation
variable {G:Type*} [Group G]
lemma trace_ofMulAction (R:Type*) [CommSemiring R]
  (X:Type*) [MulAction G X] [Finite X] (g:G):
  LinearMap.trace R _ (ofMulAction R G X g) =
   Nat.card {x:X // g•x=x}:=by
 classical
 let:=Fintype.ofFinite X
 rw [LinearMap.trace_eq_matrix_trace R (basis X R),Matrix.trace,
  Nat.card_eq_fintype_card,Fintype.card_subtype, ← Finset.sum_boole]
 apply Finset.sum_congr rfl
 intro x _
 simp [LinearMap.toMatrix_apply,ofMulAction_single]
 rw [← basis_apply,Module.Basis.repr_self,Finsupp.single_apply]
def permCount (H:Subgroup G) (g:G):=
 Nat.card {x:G ⧸ H // g•x=x}
lemma character_perm (k:Type*) [Field k] (H:Subgroup G) [H.FiniteIndex] (g:G):
  (perm k H).character g=permCount H g:=
 trace_ofMulAction k (G ⧸ H) g
open Classical in
lemma card_mul_permCount [Fintype G] (H:Subgroup G) (g:G):
  permCount H g*Nat.card H =
   ∑ x:G,if x⁻¹*g*x∈H then 1 else 0:=by
 let:=Fintype.ofFinite (G ⧸ H)
 symm
 refine (Fintype.sum_equiv (Subgroup.groupEquivQuotientProdSubgroup (s:=H)) _
  (fun p => if g•p.1=p.1 then 1 else 0) ?_).trans ?_
 · intro x
   change (if _ then _ else _)=(if ((g*x:G):G ⧸ H)=x then 1 else 0)
   simp_rw [eq_comm (a:=((g*x:G):G ⧸ H)),QuotientGroup.eq,mul_assoc]
 · rw [Fintype.sum_prod_type_right]
   simp [permCount,Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm]
variable {A:Type*} [AddCommGroup A]
open Module Module.End Polynomial
section
variable {k V:Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable [CharZero k] [Finite G]
  {W:Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (ρ:Representation k G V) (σ:Representation k G W)
end
end Representation
end CurveBSD
end
end
section
open Representation
namespace CurveBSD
open Matrix ComplexConjugate
variable {G n:Type*} [Group G] [Finite G] [Fintype n] [DecidableEq n]
open scoped MatrixOrder ComplexOrder in
private lemma unitarize (M:G →* Matrix n n ℂ):
  ∃ U:G →* Matrix n n ℂ,(∀ g,U g⁻¹=(U g)ᴴ) ∧ ∀ g,(U g).trace=(M g).trace:=by
 let:=Fintype.ofFinite G
 let H := ∑ g,(M g)ᴴ*M g
 have hH:H.PosDef:=by
  refine posDef_sum Finset.univ_nonempty (fun g _ => ?_)
  change (star (M g)*M g).PosDef
  simpa using (Matrix.IsUnit.posDef_star_left_conjugate_iff ((Group.isUnit g).map M)).mpr
   PosDef.one
 obtain ⟨_,⟨B,rfl⟩,hB⟩:=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hH.isStrictlyPositive
 change H=(B:Matrix n n ℂ)ᴴ*B at hB
 let U:G →* Matrix n n ℂ:=
  { toFun g:=B*M g * ↑B⁻¹
    map_one':=by simp
    map_mul':=by intros; simp [mul_assoc] }
 refine ⟨U,fun g => ?_,fun g => trace_units_conj _ _⟩
 have h:(M g)ᴴ*H*M g=H:=by
  simpa [H,Finset.sum_mul,Finset.mul_sum,mul_assoc] using
   Equiv.sum_comp (Equiv.mulRight g) (fun x => (M x)ᴴ*M x)
 have hu:(U g)ᴴ*U g=1:=by
  dsimp [U]
  rw [conjTranspose_mul,conjTranspose_mul]
  calc
   _=(↑B⁻¹:Matrix n n ℂ)ᴴ*((M g)ᴴ*H*M g) * ↑B⁻¹:=by
      simp only [hB,mul_assoc]
   _=1:=by
    rw [h,hB, ← mul_assoc _ _ (↑B:Matrix n n ℂ), ← conjTranspose_mul]
    simp
 exact (left_inv_eq_right_inv hu (by rw [← map_mul,mul_inv_cancel,map_one])).symm
section
namespace Representation
open Representation
variable {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Representation ℂ G V)
lemma exists_unitary_model:
  ∃ U:G →* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ,
   (∀ g,U g⁻¹=(U g)ᴴ) ∧ ∀ g,(U g).trace=ρ.character g:=by
 let b:=Module.finBasis ℂ V
 let M:=(LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ
 obtain ⟨U,hs,hu⟩:=unitarize M
 exact ⟨U,hs,fun g => (hu g).trans (LinearMap.trace_eq_matrix_trace ℂ b (ρ g)).symm⟩
lemma character_inv (g:G):ρ.character g⁻¹=conj (ρ.character g):=by
 obtain ⟨U,hs,hu⟩:=exists_unitary_model ρ
 rw [← hu, ← hu,hs,trace_conjTranspose]
 rfl
end Representation
end
end CurveBSD
end
noncomputable section
section
open CurveBSD
namespace CurveBSD.BSD.Common
open CurveBSD
structure FiniteRep (k G:Type) [Field k] [Monoid G] where
 carrier:Type
 [addCommGroup:AddCommGroup carrier]
 [module:Module k carrier]
 [finite:FiniteDimensional k carrier]
 ρ:Representation k G carrier
namespace FiniteRep
variable {k G H:Type} [Field k]
section Monoid
variable [Monoid G] [Monoid H]
instance:CoeSort (FiniteRep k G) Type:=⟨carrier⟩
noncomputable instance projection287L38p1:BsdAux.TypeOf (@addCommGroup) := @addCommGroup
noncomputable instance projection287L38p2:BsdAux.TypeOf (@module) := @module
noncomputable instance projection287L38p3:BsdAux.TypeOf (@finite) := @finite
abbrev of {V:Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ:Representation k G V):FiniteRep k G where
 carrier:=V
 ρ:=ρ
variable (U V:FiniteRep k G)
abbrev dim:ℕ:=Module.finrank k U
abbrev character:G → k:=U.ρ.character
abbrev prod:FiniteRep k G:=of (U.ρ.prod V.ρ)
abbrev pi {ι:Type} [Finite ι] (V:ι → FiniteRep k G):FiniteRep k G:=
 of (Representation.pi (fun i => (V i).ρ))
abbrev tprod:FiniteRep k G:=of (U.ρ.tprod V.ρ)
abbrev pull (φ:H →* G):FiniteRep k H:=of (U.ρ.pull φ)
end Monoid
variable [Group G] (U:FiniteRep k G)
abbrev dual:FiniteRep k G:=of U.ρ.dual
abbrev invDim:ℕ:=Module.finrank k U.ρ.invariants
end FiniteRep
end CurveBSD.BSD.Common
end
section
open CurveBSD
namespace CurveBSD
open CurveBSD
open Matrix
open scoped ComplexConjugate RepNotation
namespace BSD.Common
structure Irr (G:Type) [Group G] where
 char:G → ℂ
 exists_rep : ∃ A:FiniteRep ℂ G,A.ρ.IsIrreducible∧A.character=char
lemma Irr.ext {G:Type} [Group G] {a₁ a₂:Irr G}
  (h1:a₁.char=a₂.char):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Irr.mk.injEq]
 exact h1
namespace Irr
variable {G:Type} [Group G]
def of {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Representation ℂ G V) (h:ρ.IsIrreducible):Irr G:=
 ⟨ρ.character,FiniteRep.of ρ,h,rfl⟩
@[simp] lemma char_of {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Representation ℂ G V) (h:ρ.IsIrreducible):
  (of ρ h).char=ρ.character:=rfl
def d (r:Irr G):ℕ:=r.exists_rep.choose.dim
abbrev Mat (r:Irr G):=Matrix (Fin r.d) (Fin r.d) ℂ
@[simp] theorem char_one (r:Irr G):r.char 1=r.d:=by
 rw [← r.exists_rep.choose_spec.2]
 exact Representation.char_one _
lemma d_pos (r:Irr G):0<r.d:=by
 let A:=r.exists_rep.choose
 have hA:A.ρ.IsIrreducible:=r.exists_rep.choose_spec.1
 let:Nontrivial A.ρ.asModule:=
  IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
 let:Nontrivial A:=A.ρ.asModuleEquiv.injective.nontrivial
 exact Module.finrank_pos (R:=ℂ) (M:=A)
instance (r:Irr G):NeZero r.d:=⟨r.d_pos.ne'⟩
variable [Finite G]
lemma exists_unitary (r:Irr G):
  ∃ U:G →* r.Mat,(∀ g,U g⁻¹=(U g)ᴴ) ∧ ∀ g,(U g).trace=r.char g:=by
 rw [← r.exists_rep.choose_spec.2]
 exact Representation.exists_unitary_model _
def matrix (r:Irr G):G →* r.Mat:=r.exists_unitary.choose
lemma matrix_inv (r:Irr G) (g:G):r.matrix g⁻¹=(r.matrix g)ᴴ:=
 r.exists_unitary.choose_spec.1 _
@[simp] theorem trace_matrix (r:Irr G) (g:G):(r.matrix g).trace=r.char g:=
 r.exists_unitary.choose_spec.2 _
def rep (r:Irr G):Representation ℂ G (Fin r.d → ℂ):=
 Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp r.matrix
@[simp] theorem character_rep (r:Irr G):r.rep.character=r.char:=by
 funext g
 unfold Representation.character
 change LinearMap.trace ℂ _ ((r.matrix g).toLin')=_
 simp
instance rep_irreducible (r:Irr G):r.rep.IsIrreducible:=
 r.rep.irreducible_of_character_eq r.exists_rep.choose_spec.1
  (r.character_rep.trans r.exists_rep.choose_spec.2.symm)
lemma char_inv (r:Irr G) (g:G):r.char g⁻¹=conj (r.char g):=by
 rw [← character_rep]
 exact Representation.character_inv _ _
instance:One (Irr G) where
 one:=of (Representation.line 1) (Representation.line_irreducible _)
@[simp] theorem one_char (g:G):(1:Irr G).char g=1:=
 Representation.character_line (k:=ℂ) 1 _
@[simp] theorem d_one:(1:Irr G).d=1:=by
 have:((1:Irr G).d:ℂ)=1:=by rw [← char_one,one_char]
 exact_mod_cast this
instance:Star (Irr G) where
 star r:=of r.rep.dual ((r.rep.dual_irreducible_iff).mpr inferInstance)
@[simp] theorem star_char (r:Irr G) (g:G):(star r).char g=conj (r.char g):=by
 change r.rep.dual.character g=_
 rw [Representation.char_dual,character_rep,char_inv]
instance:InvolutiveStar (Irr G) where
 star_involutive r:=by apply Irr.ext; funext g; simp
@[simp] theorem d_star (r:Irr G):(star r).d=r.d:=by
 have:((star r).d:ℂ)=r.d:=by rw [← char_one,star_char,char_one,map_natCast]
 exact_mod_cast this
lemma nonempty_equiv_rep (r s:Irr G):Nonempty ((Representation.Equiv r.rep s.rep)) ↔ r=s:=by
 constructor
 · rintro ⟨e⟩
   apply Irr.ext
   rw [← character_rep, ← character_rep,Representation.char_iso e]
 · rintro rfl
   exact ⟨.refl _⟩
end Irr
namespace Irr
variable {G:Type} [Group G]
open scoped Classical in
lemma orthogonality [Fintype G] (r s:Irr G):
  (Nat.card G:ℂ)⁻¹ * ∑ g,r.char g*s.char g⁻¹ =
   if r=s then 1 else 0:=by
 let:Invertible (Nat.card G:ℂ):=invertibleOfNonzero (NeZero.ne _)
 simpa only [character_rep,nonempty_equiv_rep,eq_comm (a:=s) (b:=r)] using
  Representation.char_orthonormal (ρ:=r.rep) (σ:=s.rep)
def coeff [Finite G] (r:Irr G):(G → ℂ) →ₗ[ℂ] ℂ:=
 letI:=Fintype.ofFinite G
 { toFun:=fun f => (Nat.card G:ℂ)⁻¹ * ∑ g,f g*r.char g⁻¹
   map_add':=by intros; simp [add_mul,Finset.sum_add_distrib,mul_add]
   map_smul':=by
    intro x f
    simp [mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _ }
lemma coeff_apply [inst:Fintype G] (r:Irr G) (f:G → ℂ):
  r.coeff f=(Nat.card G:ℂ)⁻¹ * ∑ g,f g*r.char g⁻¹:=by
 rw [show inst=Fintype.ofFinite G from Subsingleton.elim ..]
 rfl
open scoped Classical in
lemma coeff_char [Finite G] (s r:Irr G):
  s.coeff r.char=if r=s then 1 else 0:=by
 let:=Fintype.ofFinite G
 rw [coeff_apply,orthogonality]
lemma linearIndependent_char [Finite G]:
  LinearIndependent ℂ (char (G:=G)):=by
 classical
 rw [linearIndependent_iff']
 intro s a h i hi
 simpa [map_sum,coeff_char,hi] using congrArg i.coeff h
instance [Finite G]:Fintype (Irr G):=
 letI:=linearIndependent_char (G:=G) |>.finite
 Fintype.ofFinite _
def fourier [Finite G] (r:Irr G):(G → ℂ) →ₗ[ℂ] r.Mat:=
 letI:=Fintype.ofFinite G
 { toFun:=fun f => (Nat.card G:ℂ)⁻¹ • ∑ g,f g•r.matrix g⁻¹
   map_add':=by intros; simp [add_smul,Finset.sum_add_distrib,smul_add]
   map_smul':=by
    intro x f
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul, ← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _ }
lemma fourier_apply [inst:Fintype G] (r:Irr G) (f:G → ℂ):
  r.fourier f=(Nat.card G:ℂ)⁻¹ • ∑ g,f g•r.matrix g⁻¹:=by
 rw [show inst=Fintype.ofFinite G from Subsingleton.elim ..]
 rfl
end Irr
end BSD.Common
end CurveBSD
end
section
open CurveBSD Subrepresentation Representation
namespace CurveBSD
open CurveBSD
open Module
open scoped RepNotation
namespace Subrepresentation
open Subrepresentation
variable {k G V:Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ:Representation k G V}
def split (P Q:Subrepresentation ρ) (h:IsCompl P.toSubmodule Q.toSubmodule):
  (Representation.Equiv (P.toRepresentation.prod Q.toRepresentation) ρ):=
 .ofLinearEquiv (Submodule.prodEquivOfIsCompl _ _ h) <| by
  rintro g ⟨x,y⟩
  exact (map_add (ρ g) (x:V) (y:V)).symm
end Subrepresentation
namespace Representation
open Representation
section Monoid
variable {k G V:Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] (ρ:Representation k G V)
lemma character_subsingleton [Subsingleton V]:ρ.character=0:=by
 funext g
 rw [character,Subsingleton.elim (ρ g) 0,map_zero]; rfl
lemma character_prod {W:Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W] (σ:Representation k G W):
  (ρ.prod σ).character=ρ.character+σ.character:=by
 funext g
 exact DFunLike.congr_fun (LinearMap.trace_prodMap k V W) (ρ g,σ g)
end Monoid
lemma exists_complement {k G V:Type*} [Field k] [Group G] [Finite G]
  [NeZero (Nat.card G:k)] [AddCommGroup V] [Module k V]
  {ρ:Representation k G V} (P:Subrepresentation ρ):
  ∃ Q:Subrepresentation ρ,IsCompl P.toSubmodule Q.toSubmodule:=by
 have:ComplementedLattice (Subrepresentation ρ):=
  Subrepresentation.subrepresentationSubmoduleOrderIso.symm.complementedLattice
 obtain ⟨Q,h⟩:=exists_isCompl P
 exact ⟨Q,IsCompl.of_eq
  (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
  (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
end Representation
namespace BSD.Common
namespace FiniteRep
variable {k G:Type} [Field k] [Group G] [Finite G] [NeZero (Nat.card G:k)]
lemma induction {motive:FiniteRep k G → Prop} (A:FiniteRep k G)
  (zero : ∀ A,Subsingleton A.carrier → motive A)
  (irr : ∀ A,A.ρ.IsIrreducible → motive A)
  (prod : ∀ A B C,((Representation.Equiv (A.ρ.prod B.ρ) C.ρ)) → motive A → motive B → motive C):
  motive A:=by
 induction hdim:A.dim using Nat.strong_induction_on generalizing A with
 | ind n ih =>
   subst n
   cases subsingleton_or_nontrivial A
   · exact zero _ ‹_›
   by_cases h : ∃ P:Subrepresentation A.ρ,P≠⊥∧P≠⊤
   · obtain ⟨P,hp₁,hp₂⟩:=h
     obtain ⟨Q,hc⟩:=Representation.exists_complement P
     have hp:P.toSubmodule≠⊤:=
      fun h => hp₂ (Subrepresentation.toSubmodule_injective h)
     have hq:Q.toSubmodule≠⊤:=by
      intro h
      apply hp₁
      apply Subrepresentation.toSubmodule_injective
      change _=(⊥:Submodule k A)
      simpa [h] using hc.inf_eq_bot
     apply prod (of P.toRepresentation) (of Q.toRepresentation) A (P.split Q hc)
     · exact ih _ (Submodule.finrank_lt hp) _ rfl
     · exact ih _ (Submodule.finrank_lt hq) _ rfl
   · apply irr
     refine (isSimpleOrder_iff _).mpr ⟨⟨⊥,⊤,fun he => ?_⟩,fun P => ?_⟩
     · exact (bot_ne_top (α:=Submodule k A)) (congrArg Subrepresentation.toSubmodule he)
     · by_contra! he; exact h ⟨P,he⟩
end FiniteRep
namespace Irr
variable {G:Type} [Group G] [Finite G]
variable {V:Type} [AddCommGroup V] [Module ℂ V]
def mult (r:Irr G) (ρ:Representation ℂ G V):ℕ:=
 finrank ℂ ((Representation.IntertwiningMap r.rep ρ))
variable [FiniteDimensional ℂ V]
lemma coeff_character (r:Irr G) (ρ:Representation ℂ G V):
  r.coeff ρ.character=r.mult ρ:=by
 let:=Fintype.ofFinite G
 rw [coeff_apply, ← character_rep,Representation.character_hom_dim]
 rfl
private lemma decompose_aux (A:FiniteRep ℂ G):
  A.character = ∑ r:Irr G,r.coeff A.character•r.char:=by
 classical
 induction A using FiniteRep.induction with
 | zero A _ =>
   rw [show A.character=0 from A.ρ.character_subsingleton]
   simp
 | irr A h =>
   let r:=of A.ρ h
   rw [show A.character=r.char from rfl]
   simp [coeff_char]
 | prod A B C e hA hB =>
   have:C.character=A.character+B.character:=
    (Representation.char_iso e.symm).trans (Representation.character_prod ..)
   rw [this]
   simp_rw [map_add,add_smul,Finset.sum_add_distrib, ← hA, ← hB]
lemma decompose (ρ:Representation ℂ G V) (g:G):
  ρ.character g = ∑ r:Irr G,(r.mult ρ:ℂ)*r.char g:=by
 have h:ρ.character = ∑ r:Irr G,r.coeff ρ.character•r.char:=
  decompose_aux (FiniteRep.of ρ)
 simpa [coeff_character] using congrFun h g
end Irr
end BSD.Common
namespace Representation
open Representation
lemma character_ofMulAction (k:Type*) [Field k] {G:Type*} [Monoid G]
  (X:Type*) [MulAction G X] [Finite X] (g:G):
  (ofMulAction k G X).character g=Nat.card {x:X // g•x=x}:=by
 classical
 let:=Fintype.ofFinite X
 let b:=MonoidAlgebra.basis X k
 have h (x:X):ofMulAction k G X g (b x)=b (g•x):=
  ofMulAction_single g x 1
 rw [character,LinearMap.trace_eq_matrix_trace k b,Matrix.trace]
 simp_rw [Matrix.diag_apply,LinearMap.toMatrix_apply,h,b.repr_self_apply]
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
 simp
lemma character_leftRegular (k:Type*) [Field k] {G:Type*} [Group G]
  [Finite G] (g:G) [Decidable (g=1)]:
  (leftRegular k G).character g=if g=1 then (Nat.card G:k) else 0:=by
 classical
 let:=Fintype.ofFinite G
 rw [leftRegular,character_ofMulAction,Nat.card_eq_fintype_card,Fintype.card_subtype]
 by_cases h:g=1 <;> simp [smul_eq_mul,h,Nat.card_eq_fintype_card]
end Representation
namespace BSD.Common.Irr
variable {G:Type} [Group G] [Finite G]
lemma mult_regular (r:Irr G):
  r.mult (Representation.leftRegular ℂ G)=r.d:=by
 classical
 let:=Fintype.ofFinite G
 apply Nat.cast_injective (R:=ℂ)
 rw [← coeff_character,coeff_apply]
 simp [Representation.character_leftRegular,NeZero.ne]
lemma sum_d_mul_char (g:G) [Decidable (g=1)]:
  ∑ r:Irr G,(r.d:ℂ)*r.char g=if g=1 then (Nat.card G:ℂ) else 0:=by
 rw [← Representation.character_leftRegular,decompose]
 simp_rw [mult_regular]
lemma sum_d_sq : ∑ r:Irr G,r.d^2=Nat.card G:=by
 classical
 have : ∑ r:Irr G,(r.d:ℂ)^2=Nat.card G:=by
  simpa [sq] using sum_d_mul_char (1:G)
 exact_mod_cast this
end BSD.Common.Irr
end CurveBSD
end
end
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open Module
open scoped RepNotation
namespace Representation
open Representation
variable {k G V W:Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
section
variable [Monoid G] (ρ:Representation k G V)
@[simp] lemma character_baseChange [FiniteDimensional k V] (K:Type*) [Field K] [Algebra k K]
  (g:G):
  (ρ.baseChange K).character g=algebraMap k K (ρ.character g):=
 LinearMap.trace_baseChange ..
@[simp] lemma character_twist (χ:G →* k) (g:G):
  (ρ.twist χ).character g=χ g*ρ.character g:=by
 simp [character]
end
variable [Group G] [Finite G] [CharZero k]
  [FiniteDimensional k V] [FiniteDimensional k W]
  {ρ:Representation k G V} {σ:Representation k G W}
end Representation
namespace Representation
open Representation
variable {k G ι:Type*} [Field k] [Monoid G] [Fintype ι]
  {V:ι → Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module k (V i)]
  [∀ i,FiniteDimensional k (V i)]
open LinearMap
lemma trace_pi [DecidableEq ι] (T:Module.End k (∀ i,V i)):
  trace k _ T = ∑ i,trace k _ ((proj i ∘ₗ T) ∘ₗ single k V i):=by
 have ht:T = ∑ i,single k V i ∘ₗ proj i ∘ₗ T:=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply,Finset.univ_sum_single]
 conv_lhs => rw [ht,map_sum]
 exact Finset.sum_congr rfl (fun _ _ => trace_comp_comm' ..)
end Representation
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.P1
open MeasureTheory
structure BVTest {J E:Type*} [NormedAddCommGroup E] (f:J → ℝ → E):Prop where
 compact (j:J):HasCompactSupport (f j)
 bv (j:J):BoundedVariationOn (f j) Set.univ
def mass {J:Type*} [Finite J] (f:J → ℝ → ℝ) (a:ℝ):ℝ:=
 letI:=Fintype.ofFinite J
 (Nat.card J:ℝ)⁻¹ * ∑ j, ∫ x,Real.exp (a*x)*f j x
lemma mass_def {J:Type*} [inst:Fintype J] (f:J → ℝ → ℝ) (a:ℝ):
  mass f a=(Nat.card J:ℝ)⁻¹ * ∑ j, ∫ x,Real.exp (a*x)*f j x:=by
 rw [show inst=Fintype.ofFinite J from Subsingleton.elim ..]
 rfl
section
variable {J E:Type*} [NormedAddCommGroup E]
def l2Sq [Finite J] (f:J → ℝ → E):ℝ:=
 letI:=Fintype.ofFinite J
 (Nat.card J:ℝ)⁻¹ * ∑ j, ∫ x, ‖f j x‖ ^ 2
lemma l2Sq_def [inst:Fintype J] (f:J → ℝ → E):
  l2Sq f=(Nat.card J:ℝ)⁻¹ * ∑ j, ∫ x, ‖f j x‖ ^ 2:=by
 rw [show inst=Fintype.ofFinite J from Subsingleton.elim ..]
 rfl
lemma l2Sq_def_real [Fintype J] (f:J → ℝ → ℝ):
  l2Sq f=(Nat.card J:ℝ)⁻¹ * ∑ j, ∫ x,(f j x)^2:=by
 simp [l2Sq_def]
lemma l2Sq_nonneg [Finite J] (f:J → ℝ → E):0≤l2Sq f:=by
 let:=Fintype.ofFinite J
 rw [l2Sq_def]
 exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
  integral_nonneg fun _ ↦ sq_nonneg _)
end
end CurveBSD.BSD.P1
section
open Filter
open CurveBSD BoundedVariationOn
namespace CurveBSD
open CurveBSD
open Set Filter
open scoped ENNReal NNReal
variable {α β:Type*} [LinearOrder α] [LinearOrder β] {E F:Type*}
variable {s t:Set α} {a b C D:ℝ}
structure VariationBound [PseudoMetricSpace E] (f:α → E) (s:Set α) (C:ℝ):Prop where
 nonneg:0≤C
 le:eVariationOn f s≤ENNReal.ofReal C
section Metric
variable [PseudoMetricSpace E] [PseudoMetricSpace F] {f g:α → E}
namespace VariationBound
lemma bv (h:VariationBound f s C):BoundedVariationOn f s:=
 ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.le
lemma mono (h:VariationBound f s C) (le:C≤D):VariationBound f s D:=
 ⟨h.nonneg.trans le,h.le.trans (ENNReal.ofReal_le_ofReal le)⟩
lemma mono_set (h:VariationBound f s C) (hst:t⊆s):VariationBound f t C:=
 ⟨h.nonneg,(eVariationOn.mono f hst).trans h.le⟩
lemma congr (h:VariationBound f s C) (he:EqOn f g s):VariationBound g s C:=
 ⟨h.nonneg,(eVariationOn.congr he.symm).trans_le h.le⟩
lemma toReal_le (h:VariationBound f s C):(eVariationOn f s).toReal≤C:=by
 simpa only [ENNReal.toReal_ofReal h.nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
end VariationBound
section
open CurveBSD.VariationBound
lemma BoundedVariationOn.variationBound (h:BoundedVariationOn f s):
  VariationBound f s (eVariationOn f s).toReal:=
 ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal h).symm.le⟩
end
namespace VariationBound
end VariationBound
section
open CurveBSD.VariationBound
lemma BoundedVariationOn.exists_variationBound (h:BoundedVariationOn f s):
  ∃ C,VariationBound f s C:=⟨_,h.variationBound⟩
end
namespace VariationBound
lemma dist_le (h:VariationBound f s C) {x y:α} (hx:x∈s) (hy:y∈s):
  dist (f x) (f y)≤C:=
 (h.bv.dist_le hx hy).trans h.toReal_le
lemma sum_dist_le_of_monotoneOn (h:VariationBound f s C) {n:ℕ} {u:ℕ → α}
  (hu:MonotoneOn u (Iic n)) (hus : ∀ i≤n,u i∈s):
  ∑ i∈Finset.range n,dist (f (u (i+1))) (f (u i))≤C:=by
 apply (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp
 rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
 simp only [← edist_dist]
 exact (eVariationOn.sum_le_of_monotoneOn_Iic hu hus).trans h.le
lemma sum_dist_le (h:VariationBound f s C) (n:ℕ) {u:ℕ → α}
  (hu:Monotone u) (hus : ∀ i,u i∈s):
  ∑ i∈Finset.range n,dist (f (u (i+1))) (f (u i))≤C:=
 h.sum_dist_le_of_monotoneOn (hu.monotoneOn _) fun i _ ↦ hus i
lemma of_forall_sum_le (hC:0≤C) (h : ∀ (n:ℕ) (u:ℕ → α),Monotone u → (∀ i,u i∈s) →
  ∑ i∈Finset.range n,dist (f (u (i+1))) (f (u i))≤C):
  VariationBound f s C:=by
 refine ⟨hC,iSup_le ?_⟩
 rintro ⟨n,u,hu,hus⟩
 simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg), ← edist_dist]
  using ENNReal.ofReal_le_ofReal (h n u hu hus)
lemma const (x:E) (s:Set α):VariationBound (fun _ ↦ x) s 0:=by
 apply of_forall_sum_le le_rfl
 simp
lemma of_dist_le (h:VariationBound f s C) {g:α → F}
  (hgf : ∀ x∈s, ∀ y∈s,dist (g x) (g y)≤dist (f x) (f y)):
  VariationBound g s C:=by
 refine of_forall_sum_le h.nonneg fun n u hu hus ↦ le_trans ?_ (h.sum_dist_le n hu hus)
 exact Finset.sum_le_sum fun _ _ ↦ hgf _ (hus _) _ (hus _)
lemma of_dist_le_mul (h:VariationBound f s C) {g:α → F} {K:ℝ} (hK:0≤K)
  (hgf : ∀ x∈s, ∀ y∈s,dist (g x) (g y)≤K * dist (f x) (f y)):
  VariationBound g s (K * C):=by
 refine of_forall_sum_le (mul_nonneg hK h.nonneg) fun n u hu hus ↦
  le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_dist_le n hu hus) hK)
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _ ↦ hgf _ (hus _) _ (hus _)
variable {G:Type*} [PseudoMetricSpace G]
lemma of_dist_le_add (hf:VariationBound f s C) {g:α → F} (hg:VariationBound g s D)
  {h:α → G} (hh : ∀ x∈s, ∀ y∈s,
   dist (h x) (h y)≤dist (f x) (f y)+dist (g x) (g y)):
  VariationBound h s (C+D):=by
 refine of_forall_sum_le (add_nonneg hf.nonneg hg.nonneg) fun n u hu hus ↦
  le_trans ?_ (add_le_add (hf.sum_dist_le n hu hus) (hg.sum_dist_le n hu hus))
 rw [← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun _ _ ↦ hh _ (hus _) _ (hus _)
lemma of_dist_le_mul_add_mul (hf:VariationBound f s C) {g:α → F}
  (hg:VariationBound g s D) (ha:0≤a) (hb:0≤b)
  {h:α → G} (hh : ∀ x∈s, ∀ y∈s,
   dist (h x) (h y)≤a*dist (f x) (f y)+b*dist (g x) (g y)):
  VariationBound h s (a*C+b*D):=by
 apply of_forall_sum_le (add_nonneg (mul_nonneg ha hf.nonneg) (mul_nonneg hb hg.nonneg))
 intro n u hu hus
 refine le_trans ?_ (add_le_add
  (mul_le_mul_of_nonneg_left (hf.sum_dist_le n hu hus) ha)
  (mul_le_mul_of_nonneg_left (hg.sum_dist_le n hu hus) hb))
 rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun _ _ ↦ hh _ (hus _) _ (hus _)
lemma comp_monoOn (hf:VariationBound f s C) {φ:β → α} {t:Set β}
  (hm:MonotoneOn φ t) (hφ:MapsTo φ t s):
  VariationBound (fun x ↦ f (φ x)) t C:=
 ⟨hf.nonneg,(eVariationOn.comp_le_of_monotoneOn f φ hm hφ).trans hf.le⟩
lemma comp_mono (hf:VariationBound f univ C) {φ:β → α} (hm:Monotone φ):
  VariationBound (fun x ↦ f (φ x)) univ C:=
 hf.comp_monoOn (hm.monotoneOn _) (mapsTo_univ _ _)
lemma comp_antiOn (hf:VariationBound f s C) {φ:β → α} {t:Set β}
  (hm:AntitoneOn φ t) (hφ:MapsTo φ t s):
  VariationBound (fun x ↦ f (φ x)) t C:=
 ⟨hf.nonneg,(eVariationOn.comp_le_of_antitoneOn f φ hm hφ).trans hf.le⟩
lemma comp_anti (hf:VariationBound f univ C) {φ:β → α} (hm:Antitone φ):
  VariationBound (fun x ↦ f (φ x)) univ C:=
 hf.comp_antiOn (hm.antitoneOn _) (mapsTo_univ _ _)
end VariationBound
namespace BoundedVariationOn
open BoundedVariationOn
lemma congr (hf:BoundedVariationOn f s) (he:EqOn f g s):
  BoundedVariationOn g s:=
 (hf.variationBound.congr he).bv
lemma const (x:E) (s:Set α):BoundedVariationOn (fun _ ↦ x) s:=
 (VariationBound.const x s).bv
lemma comp_mono (hf:BoundedVariationOn f univ) {φ:β → α} (hm:Monotone φ):
  BoundedVariationOn (fun x ↦ f (φ x)) univ:=
 (hf.variationBound.comp_mono hm).bv
end BoundedVariationOn
end Metric
section Add
variable [SeminormedAddCommGroup E] {f g:α → E}
namespace VariationBound
lemma add (hf:VariationBound f s C) (hg:VariationBound g s D):
  VariationBound (fun x ↦ f x+g x) s (C+D):=
 hf.of_dist_le_add hg fun _ _ _ _ ↦ dist_add_add_le _ _ _ _
lemma neg (hf:VariationBound f s C):
  VariationBound (fun x ↦ -f x) s C:=
 hf.of_dist_le fun _ _ _ _ ↦ (dist_neg_neg _ _).le
lemma sub (hf:VariationBound f s C) (hg:VariationBound g s D):
  VariationBound (fun x ↦ f x-g x) s (C+D):=
 hf.of_dist_le_add hg fun _ _ _ _ ↦ dist_sub_sub_le _ _ _ _
lemma norm (hf:VariationBound f s C):
  VariationBound (fun x ↦ ‖f x‖) s C:=
 hf.of_dist_le fun _ _ _ _ ↦ by simpa only [← dist_eq_norm] using dist_norm_norm_le _ _
lemma ofReal {f:α → ℝ} (hf:VariationBound f s C):
  VariationBound (fun x ↦ (f x:ℂ)) s C:=
 hf.of_dist_le fun _ _ _ _ ↦ (Complex.isometry_ofReal.dist_eq _ _).le
lemma sup {f g:α → ℝ} (hf:VariationBound f s C) (hg:VariationBound g s D):
  VariationBound (fun x ↦ max (f x) (g x)) s (C+D):=
 hf.of_dist_le_add hg fun _ _ _ _ ↦ by
  simp only [Real.dist_eq]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
   (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
lemma inf {f g:α → ℝ} (hf:VariationBound f s C) (hg:VariationBound g s D):
  VariationBound (fun x ↦ min (f x) (g x)) s (C+D):=
 hf.of_dist_le_add hg fun _ _ _ _ ↦ by
  simp only [Real.dist_eq]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
   (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
end VariationBound
namespace BoundedVariationOn
open BoundedVariationOn
lemma add (hf:BoundedVariationOn f s) (hg:BoundedVariationOn g s):
  BoundedVariationOn (fun x ↦ f x+g x) s:=
 (hf.variationBound.add hg.variationBound).bv
lemma neg (hf:BoundedVariationOn f s):
  BoundedVariationOn (fun x ↦ -f x) s:=
 hf.variationBound.neg.bv
lemma sub (hf:BoundedVariationOn f s) (hg:BoundedVariationOn g s):
  BoundedVariationOn (fun x ↦ f x-g x) s:=
 (hf.variationBound.sub hg.variationBound).bv
lemma norm (hf:BoundedVariationOn f s):
  BoundedVariationOn (fun x ↦ ‖f x‖) s:=
 hf.variationBound.norm.bv
lemma ofReal {f:α → ℝ} (hf:BoundedVariationOn f s):
  BoundedVariationOn (fun x ↦ (f x:ℂ)) s:=
 hf.variationBound.ofReal.bv
lemma sup {f g:α → ℝ} (hf:BoundedVariationOn f s) (hg:BoundedVariationOn g s):
  BoundedVariationOn (fun x ↦ max (f x) (g x)) s:=
 (hf.variationBound.sup hg.variationBound).bv
lemma inf {f g:α → ℝ} (hf:BoundedVariationOn f s) (hg:BoundedVariationOn g s):
  BoundedVariationOn (fun x ↦ min (f x) (g x)) s:=
 (hf.variationBound.inf hg.variationBound).bv
end BoundedVariationOn
lemma BoundedVariationOn.exists_bound (hf:BoundedVariationOn f s):
  ∃ C,0≤C ∧ ∀ x∈s, ‖f x‖ ≤ C:=by
 rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
 · exact ⟨0,le_rfl,by simp [h]⟩
 obtain ⟨D,hD⟩:=hf.exists_variationBound
 refine ⟨‖f x‖ + D,add_nonneg (norm_nonneg _) hD.nonneg,fun y hy ↦ ?_⟩
 apply (norm_le_norm_add_norm_sub (f x) _).trans
 rw [← dist_eq_norm]
 gcongr
 exact hD.dist_le hx hy
variable {ι:Type*} {S:Finset ι} {F:ι → α → E}
end Add
section SMul
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [SMul E F] [IsBoundedSMul E F] {f:α → E} {g:α → F}
lemma VariationBound.smul (hf:VariationBound f s C) (hg:VariationBound g s D)
  (ha:0≤a) (hb:0≤b) (hf' : ∀ x∈s, ‖f x‖ ≤ a) (hg' : ∀ x∈s, ‖g x‖ ≤ b):
  VariationBound (fun x ↦ f x•g x) s (b*C+a*D):=by
 apply hf.of_dist_le_mul_add_mul hg hb ha
 intro x hx y hy
 apply (dist_triangle _ (f y•g x) _).trans
 apply add_le_add
 · apply (IsBoundedSMul.dist_pair_smul' ..).trans
   rw [dist_zero_right,mul_comm]
   gcongr
   exact hg' _ hx
 · apply (IsBoundedSMul.dist_smul_pair' ..).trans
   rw [dist_zero_right]
   gcongr
   exact hf' _ hy
lemma BoundedVariationOn.smul (hf:BoundedVariationOn f s) (hg:BoundedVariationOn g s):
  BoundedVariationOn (fun x ↦ f x•g x) s:=by
 obtain ⟨a,ha,hf'⟩:=hf.exists_bound
 obtain ⟨b,hb,hg'⟩:=hg.exists_bound
 exact (hf.variationBound.smul hg.variationBound ha hb hf' hg').bv
lemma VariationBound.const_smul (hg:VariationBound g s D) (c:E):
  VariationBound (fun x ↦ c•g x) s (‖c‖ * D):=
 hg.of_dist_le_mul (norm_nonneg _) fun _ _ _ _ ↦ by
  rw [← dist_zero_right]
  exact IsBoundedSMul.dist_smul_pair' ..
lemma BoundedVariationOn.const_smul (hg:BoundedVariationOn g s) (c:E):
  BoundedVariationOn (fun x ↦ c•g x) s:=
 (hg.variationBound.const_smul c).bv
end SMul
section Mul
variable [SeminormedRing E] {f g:α → E}
lemma VariationBound.mul (hf:VariationBound f s C) (hg:VariationBound g s D)
  (ha:0≤a) (hb:0≤b) (hf' : ∀ x∈s, ‖f x‖ ≤ a) (hg' : ∀ x∈s, ‖g x‖ ≤ b):
  VariationBound (fun x ↦ f x*g x) s (b*C+a*D):=
 hf.smul hg ha hb hf' hg'
lemma BoundedVariationOn.mul (hf:BoundedVariationOn f s) (hg:BoundedVariationOn g s):
  BoundedVariationOn (fun x ↦ f x*g x) s:=
 CurveBSD.BoundedVariationOn.smul hf hg
lemma VariationBound.const_mul (hf:VariationBound f s C) (c:E):
  VariationBound (fun x ↦ c*f x) s (‖c‖ * C):=
 hf.const_smul c
end Mul
section Control
variable [PseudoMetricSpace E] {f:α → E}
lemma VariationBound.of_control (v:α → ℝ) (hC:0≤C)
  (hinc : ∀ x∈s, ∀ y∈s,x≤y → dist (f y) (f x)≤v y-v x)
  (htot : ∀ x∈s, ∀ y∈s,x≤y → v y-v x≤C):
  VariationBound f s C:=by
 apply of_forall_sum_le hC
 intro n u hu hus
 calc
  _ ≤ ∑ i∈Finset.range n,(v (u (i+1))-v (u i)):=
   Finset.sum_le_sum fun i _ ↦ hinc _ (hus _) _ (hus _) (hu (Nat.le_succ _))
  _=v (u n)-v (u 0):=Finset.sum_range_sub (v∘u) n
  _≤C:=htot _ (hus _) _ (hus _) (hu (Nat.zero_le _))
lemma MonotoneOn.variationBound {f:α → ℝ} (hf:MonotoneOn f s)
  (hab:a≤b) (ha : ∀ x∈s,a≤f x) (hb : ∀ x∈s,f x≤b):
  VariationBound f s (b-a):=by
 refine VariationBound.of_control f (sub_nonneg.mpr hab) ?_ ?_
 · intro x hx y hy hxy
   rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hf hx hy hxy))]
 · intro x hx y hy _
   exact sub_le_sub (hb y hy) (ha x hx)
lemma AntitoneOn.variationBound {f:α → ℝ} (hf:AntitoneOn f s)
  (hab:a≤b) (ha : ∀ x∈s,a≤f x) (hb : ∀ x∈s,f x≤b):
  VariationBound f s (b-a):=by
 simpa [sub_eq_add_neg,add_comm] using (hf.neg.variationBound (neg_le_neg hab)
  (fun x hx ↦ neg_le_neg (hb x hx)) (fun x hx ↦ neg_le_neg (ha x hx))).neg
lemma VariationBound.exists_control (h:VariationBound f s C):
  ∃ v:α → ℝ,Monotone v∧(∀ x,v x∈Icc 0 C) ∧
   ∀ x∈s, ∀ y∈s,x≤y → dist (f y) (f x)≤v y-v x:=by
 refine ⟨fun x ↦ (eVariationOn f (s∩Iic x)).toReal, ?_, ?_, ?_⟩
 · intro x y hxy
   exact ENNReal.toReal_mono (h.bv.mono inter_subset_left)
    (eVariationOn.mono _ (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)))
 · exact fun _ ↦ ⟨ENNReal.toReal_nonneg,(h.mono_set inter_subset_left).toReal_le⟩
 intro x hx y hy hxy
 let t:=s∩Icc x y
 have ht:BoundedVariationOn f t:=h.bv.mono inter_subset_left
 apply (ht.dist_le (show y∈t from ⟨hy,hxy,le_rfl⟩) ⟨hx,le_rfl,hxy⟩).trans
 rw [le_sub_iff_add_le,add_comm, ← ENNReal.toReal_add (h.bv.mono inter_subset_left) ht]
 apply ENNReal.toReal_mono (h.bv.mono inter_subset_left)
 refine (eVariationOn.add_le_union f (s:=s∩Iic x) (t:=t) fun _ hi _ hj ↦ le_trans hi.2 hj.2.1).trans ?_
 apply eVariationOn.mono
 exact union_subset (fun _ hi ↦ ⟨hi.1,le_trans hi.2 hxy⟩) (fun _ hi ↦ ⟨hi.1,hi.2.2⟩)
end Control
section Indicator
variable [SeminormedAddCommGroup E] {f:α → E}
lemma VariationBound.indicator (hf:VariationBound f s C) (hs:s.OrdConnected)
  (ha:0≤a) (hb : ∀ x∈s, ‖f x‖ ≤ a):
  VariationBound (s.indicator f) univ (C+2*a):=by
 classical
 obtain ⟨v,_,hv,hinc⟩:=hf.exists_control
 have hC:=hf.nonneg
 let w:=fun x => if x∈s then v x else if ∃ y∈s,y≤x then C+a else -a
 have hw (x) : -a≤w x∧w x≤C+a:=by
  obtain ⟨hx,hx'⟩:=hv x
  unfold w
  split_ifs <;> constructor <;> linarith
 refine of_control w (by positivity) ?_ (fun x _ y _ _ ↦ by linarith [(hw x).1,(hw y).2])
 intro x _ y _ hxy
 dsimp [w]
 by_cases hx:x∈s
 · rw [indicator_of_mem hx,ite_eq_left hx]
   by_cases hy:y∈s
   · rw [indicator_of_mem hy,ite_eq_left hy]
     exact hinc x hx y hy hxy
   · rw [indicator_of_notMem hy,dist_zero_left,ite_eq_right hy,ite_eq_left ⟨x,hx,hxy⟩]
     linarith [hb x hx,(hv x).2]
 rw [indicator_of_notMem hx,ite_eq_right hx]
 by_cases hy:y∈s
 · have hn : ¬∃ z∈s,z≤x:=by
    rintro ⟨z,hz,hzx⟩
    exact hx (hs.out hz hy ⟨hzx,hxy⟩)
   rw [indicator_of_mem hy,dist_zero_right,ite_eq_left hy,ite_eq_right hn]
   linarith [hb y hy,(hv y).1]
 rw [indicator_of_notMem hy,dist_self,ite_eq_right hy]
 by_cases h : ∃ z∈s,z≤x
 · rw [ite_eq_left h]
   obtain ⟨z,hz,hzx⟩:=h
   rw [ite_eq_left ⟨z,hz,hzx.trans hxy⟩,sub_self]
 · rw [ite_eq_right h]
   split <;> linarith
lemma VariationBound.indicator_const (hs:s.OrdConnected) (x:E):
  VariationBound (s.indicator fun _ ↦ x) univ (2 * ‖x‖):=by
 simpa using (const x s).indicator hs (norm_nonneg x) (fun _ _ ↦ le_rfl)
lemma BoundedVariationOn.indicator (hf:BoundedVariationOn f s) (hs:s.OrdConnected):
  BoundedVariationOn (s.indicator f) univ:=by
 obtain ⟨a,ha,hb⟩:=hf.exists_bound
 exact (hf.variationBound.indicator hs ha hb).bv
lemma BoundedVariationOn.indicator_const (hs:s.OrdConnected) (x:E):
  BoundedVariationOn (s.indicator fun _ ↦ x) univ:=
 (VariationBound.indicator_const hs x).bv
end Indicator
end CurveBSD
end
section
open Filter
open CurveBSD BoundedVariationOn
namespace CurveBSD
open CurveBSD
open MeasureTheory Set Filter
open scoped Topology
variable {E F:Type*} {a b C D:ℝ}
section Measurable
variable [PseudoMetricSpace E] {f:ℝ → E} {s:Set ℝ}
namespace BoundedVariationOn
open BoundedVariationOn
lemma countable_not_continuousWithinAt (hf:BoundedVariationOn f s):
  {x∈s | ¬ContinuousWithinAt f s x}.Countable:=by
 obtain ⟨v,hm,_,hi⟩:=hf.variationBound.exists_control
 apply hm.countable_not_continuousAt.mono
 rintro x ⟨hx,hn⟩ hv
 apply hn
 rw [Metric.continuousWithinAt_iff]
 intro ε hε
 obtain ⟨δ,hδ,h⟩:=Metric.continuousAt_iff.mp hv ε hε
 refine ⟨δ,hδ, ?_⟩
 intro y hy d
 apply lt_of_le_of_lt _ (h d)
 rcases le_total x y with hxy | hyx
 · rw [Real.dist_eq]
   exact (hi _ hx _ hy hxy).trans (le_abs_self _)
 · rw [dist_comm,dist_comm (v y),Real.dist_eq]
   exact (hi _ hy _ hx hyx).trans (le_abs_self _)
lemma countable_not_continuousAt (hf:BoundedVariationOn f univ):
  {x | ¬ContinuousAt f x}.Countable:=by
 simpa [continuousWithinAt_univ] using hf.countable_not_continuousWithinAt
lemma stronglyMeasurable (hf:BoundedVariationOn f univ):StronglyMeasurable f:=
 StronglyMeasurable.of_countable_not_continuousAt hf.countable_not_continuousAt
end BoundedVariationOn
end Measurable
section Integrable
variable [NormedAddCommGroup E] {f:ℝ → E} {μ:Measure ℝ}
lemma BoundedVariationOn.integrableOn (hf:BoundedVariationOn f univ)
  {s:Set ℝ} (hs:μ s<⊤):IntegrableOn f s μ:=by
 obtain ⟨B,_,h⟩:=hf.exists_bound
 exact IntegrableOn.of_bound hs hf.stronglyMeasurable.aestronglyMeasurable B
  (.of_forall fun x ↦ h x (mem_univ x))
lemma BoundedVariationOn.integrable [IsFiniteMeasureOnCompacts μ]
  (hf:BoundedVariationOn f univ) (hc:HasCompactSupport f):Integrable f μ:=
 (hf.integrableOn hc.measure_lt_top).integrable_of_forall_notMem_eq_zero
  (fun _ hx ↦ by_contra fun hn ↦ hx (subset_tsupport _ hn))
lemma VariationBound.norm_le_of_integrable (hf:VariationBound f univ C)
  (hi:Integrable f) (x:ℝ) : ‖f x‖ ≤ C:=by
 by_contra! hx
 have hpos:=sub_pos.mpr hx
 have h:Integrable (fun _:ℝ => ‖f x‖ - C):=by
  refine hi.norm.mono' aestronglyMeasurable_const (.of_forall fun y ↦ ?_)
  simp only [Real.norm_eq_abs,abs_of_pos hpos]
  rw [sub_le_iff_le_add]
  apply (norm_le_norm_add_norm_sub (f y) _).trans
  rw [← dist_eq_norm]
  exact add_le_add le_rfl (hf.dist_le (mem_univ _) (mem_univ _))
 have:=(integrable_const_iff.mp h).resolve_left hpos.ne'
 simpa using measure_lt_top volume (univ:Set ℝ)
lemma VariationBound.norm_le_of_compact (hf:VariationBound f univ C)
  (hc:HasCompactSupport f) (x:ℝ) : ‖f x‖ ≤ C:=
 hf.norm_le_of_integrable (CurveBSD.BoundedVariationOn.integrable hf.bv hc) x
end Integrable
section Deriv
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f f':ℝ → E} {s:Set ℝ}
lemma VariationBound.of_setIntegral_deriv (hs:s.OrdConnected)
  (hf : ∀ x∈s,HasDerivAt f (f' x) x) (hi:IntegrableOn f' s):
  VariationBound f s (∫ x in s, ‖f' x‖):=by
 have hint:Integrable (fun x ↦ ‖f' x‖) (volume.restrict s):=hi.norm
 apply of_control (fun x ↦ ∫ t in Iic x, ‖f' t‖ ∂volume.restrict s)
 · positivity
 · intro x hx y hy hxy
   have hss:Ioc x y⊆s:=Ioc_subset_Icc_self.trans (hs.out hx hy)
   rw [← setIntegral_sdiff measurableSet_Iic hint.integrableOn (Iic_subset_Iic.mpr hxy),
    Iic_sdiff_Iic,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hss, ← intervalIntegral.integral_of_le hxy,dist_eq_norm]
   have hderiv : ∀ t∈uIcc x y,HasDerivAt f (f' t) t:=by
    rw [uIcc_of_le hxy]
    exact fun t ht ↦ hf t (hs.out hx hy ht)
   rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hi.mono_set hss))]
   exact intervalIntegral.norm_integral_le_integral_norm hxy
 · intro x _ y _ _
   exact (sub_le_self _ (by positivity)).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ norm_nonneg _))
lemma VariationBound.of_integral_deriv (hf : ∀ x,HasDerivAt f (f' x) x)
  (hi:Integrable f'):VariationBound f univ (∫ x, ‖f' x‖):=by
 simpa using of_setIntegral_deriv (s:=univ) (by infer_instance)
  (fun x _ ↦ hf x) hi.integrableOn
variable {n:WithTop ℕ∞}
lemma ContDiff.variationBound_Icc (hf:ContDiff ℝ n f) (hn:1≤n) (a b:ℝ):
  VariationBound f (Icc a b) (∫ x in Icc a b, ‖deriv f x‖):=
 .of_setIntegral_deriv (by infer_instance)
  (fun x _ ↦ (hf.differentiable (lt_of_lt_of_le zero_lt_one hn).ne' x).hasDerivAt)
  (hf.continuous_deriv hn).integrableOn_Icc
lemma ContDiff.boundedVariationOn_Icc (hf:ContDiff ℝ n f) (hn:1≤n) (a b:ℝ):
  BoundedVariationOn f (Icc a b):=
 (hf.variationBound_Icc hn a b).bv
end Deriv
section Compact
variable {n:WithTop ℕ∞}
lemma BoundedVariationOn.of_compact [NormedAddCommGroup E] {f:ℝ → E}
  (hc:HasCompactSupport f) (h : ∀ a b,BoundedVariationOn f (Icc a b)):
  BoundedVariationOn f univ:=by
 obtain ⟨a,ha⟩:=hc.bddBelow
 obtain ⟨b,hb⟩:=hc.bddAbove
 have hs:Function.support f⊆Icc a b:=
  (subset_tsupport f).trans fun _ hx ↦ ⟨ha hx,hb hx⟩
 rw [← indicator_eq_self.mpr hs]
 exact (h a b).indicator (by infer_instance)
lemma BoundedVariationOn.contDiff_mul [NormedRing E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g:ℝ → E} (hf:BoundedVariationOn f univ) (hc:HasCompactSupport f)
  (hg:ContDiff ℝ n g) (hn:1≤n):
  BoundedVariationOn (fun x ↦ g x*f x) univ:=
 .of_compact (hc.mul_left (f:=g)) fun a b ↦
  CurveBSD.BoundedVariationOn.mul (hg.boundedVariationOn_Icc hn a b) (hf.mono (subset_univ _))
end Compact
namespace VariationBound
variable [PseudoMetricSpace E] {f:ℝ → E}
lemma integral_dist_add_add_le (hf:VariationBound f univ C) (u v:ℝ):
  ∫ x,dist (f (x+u)) (f (x+v)) ≤ |u-v| * C:=by
 wlog huv:v≤u generalizing u v
 · simpa only [dist_comm (f (_+u)),abs_sub_comm u v] using this v u (le_of_not_ge huv)
 rw [abs_of_nonneg (sub_nonneg.mpr huv)]
 by_cases hi:Integrable (fun x ↦ dist (f (x+u)) (f (x+v)))
 swap
 · rw [integral_undef hi]
   exact mul_nonneg (sub_nonneg.mpr huv) hf.nonneg
 obtain ⟨w,hm,hw,hd⟩:=hf.exists_control
 have hwt (d:ℝ):Monotone fun x ↦ w (x+d):=
  fun _ _ h ↦ hm (by gcongr)
 apply le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
 filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
 calc
  _ ≤ ∫ x in -b..b,(w (x+u)-w (x+v)):=by
   refine intervalIntegral.integral_mono_on (show -b≤b by linarith) hi.intervalIntegrable
    ((hwt u).intervalIntegrable.sub (hwt v).intervalIntegrable) ?_
   exact fun x _ ↦ hd _ (mem_univ _) _ (mem_univ _) (by gcongr)
  _=(∫ x in (b+v)..(b+u),w x) - ∫ x in (-b+v)..(-b+u),w x:=by
   rw [intervalIntegral.integral_sub (hwt u).intervalIntegrable (hwt v).intervalIntegrable,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm hm.intervalIntegrable
     hm.intervalIntegrable hm.intervalIntegrable,
    intervalIntegral.integral_symm (-b+u),intervalIntegral.integral_symm (b+u)]
   ring
  _ ≤ ∫ x in (b+v)..(b+u),C:=by
   apply le_trans (sub_le_self _ (intervalIntegral.integral_nonneg
    (by gcongr) (fun x _ ↦ (hw x).1)))
   exact intervalIntegral.integral_mono_on (by gcongr) hm.intervalIntegrable
    intervalIntegrable_const (fun x _ ↦ (hw x).2)
  _=(u-v)*C:=by simp
lemma integral_dist_add_le (hf:VariationBound f univ C) (u:ℝ):
  ∫ x,dist (f (x+u)) (f x) ≤ |u| * C:=by
 simpa using hf.integral_dist_add_add_le u 0
end VariationBound
end CurveBSD
end
section
open Filter
namespace CurveBSD
section
open Set Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Edges.Opp
open BSD.P1
structure StairGrid where
 n:ℕ
 pt:ℕ → ℝ
 strict:StrictMonoOn pt (Iic n)
namespace StairGrid
variable (G:StairGrid) {i j k:ℕ} {x y a b:ℝ}
def cell (i:ℕ):Set ℝ:=Ico (G.pt i) (G.pt (i+1))
def span:Set ℝ:=Ico (G.pt 0) (G.pt G.n)
lemma pt_lt (hij:i<j) (hj:j≤G.n):G.pt i<G.pt j:=
 G.strict (hij.le.trans hj) hj hij
lemma pt_le (hij:i≤j) (hj:j≤G.n):G.pt i≤G.pt j:=
 G.strict.monotoneOn (hij.trans hj) hj hij
lemma pt_mem (hi:i<G.n):G.pt i∈G.cell i:=
 ⟨le_rfl,G.pt_lt (Nat.lt_succ_self i) hi⟩
lemma cell_subset (hi:i<G.n):G.cell i⊆G.span:=
 Ico_subset_Ico (G.pt_le (Nat.zero_le _) hi.le) (G.pt_le hi le_rfl)
lemma index_le (hi:i<G.n) (hx:x∈G.cell i) (hy:y∈G.cell j) (hxy:x≤y):
  i≤j:=by
 by_contra! h
 exact ((hy.2.trans_le (G.pt_le h hi.le)).trans_le hx.1).not_ge hxy
lemma disjoint_cell (hi:i<G.n) (hj:j<G.n) (h:i≠j):
  Disjoint (G.cell i) (G.cell j):=
 disjoint_left.mpr fun _ hx hy ↦
  h ((G.index_le hi hx hy le_rfl).antisymm (G.index_le hj hy hx le_rfl))
lemma exists_cell_Ico (hx:x∈Ico (G.pt i) (G.pt j)) (hij:i≤j):
  ∃ k,i≤k∧k<j∧x∈G.cell k:=by
 induction j,hij using Nat.le_induction with
 | base => exact absurd hx.1 hx.2.not_ge
 | succ j hij ih =>
   rcases lt_or_ge x (G.pt j) with h | h
   · obtain ⟨k,h₁,h₂,h₃⟩:=ih ⟨hx.1,h⟩
     exact ⟨k,h₁,by omega,h₃⟩
   · exact ⟨j,hij,by omega,h,hx.2⟩
lemma exists_cell (hx:x∈G.span) : ∃ i<G.n,x∈G.cell i:=by
 obtain ⟨i,_,hi,h⟩:=G.exists_cell_Ico hx (Nat.zero_le _)
 exact ⟨i,hi,h⟩
variable {E:Type*}
section
variable [AddCommMonoid E]
def step (c:ℕ → E) (x:ℝ):E:=
 ∑ i∈Finset.range G.n,(G.cell i).indicator (fun _ ↦ c i) x
lemma step_eq_zero (c:ℕ → E) (hx:x∉G.span):G.step c x=0:=
 Finset.sum_eq_zero fun _ hi ↦ indicator_of_notMem
  (fun h ↦ hx (G.cell_subset (Finset.mem_range.mp hi) h)) _
lemma step_eq (c:ℕ → E) (hi:i<G.n) (hx:x∈G.cell i):G.step c x=c i:=by
 unfold step
 rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
 · exact indicator_of_mem hx _
 · intro j hj h
   exact indicator_of_notMem
    (fun hx' ↦ disjoint_left.mp (G.disjoint_cell (Finset.mem_range.mp hj) hi h) hx' hx) _
lemma support_step (c:ℕ → E):Function.support (G.step c)⊆G.span:=
 fun _ hx ↦ by_contra fun h ↦ hx (G.step_eq_zero c h)
lemma compact_step (c:ℕ → E):HasCompactSupport (G.step c):=
 HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  ((G.support_step c).trans Ico_subset_Icc_self)
end
lemma step_nonneg {c:ℕ → ℝ} (hc : ∀ i<G.n,0≤c i) (x:ℝ):0≤G.step c x:=
 Finset.sum_nonneg fun i hi ↦ indicator_nonneg (fun _ _ ↦ hc i (Finset.mem_range.mp hi)) _
lemma variationBound_step_sample [NormedAddCommGroup E] {f:ℝ → E} {C:ℝ}
  (hf:VariationBound f univ C) (hs:Function.support f⊆G.span)
  (p:ℕ → ℝ) (hp : ∀ i<G.n,p i∈Icc (G.pt i) (G.pt (i+1))):
  VariationBound (G.step (fun i ↦ f (p i))) univ C:=by
 classical
 choose idx hi hcell using fun x ↦ G.exists_cell (x:=x)
 let u:=fun x ↦ if h:x∈G.span then p (idx x h) else x
 have hm:Monotone u:=by
  intro x y hxy
  unfold u
  split_ifs with hx hy hy
  · rcases (G.index_le (hi x hx) (hcell x hx) (hcell y hy) hxy).eq_or_lt with h | h
    · exact (congrArg p h).le
    · exact (hp _ (hi x hx)).2.trans
       ((G.pt_le h (hi y hy).le).trans (hp _ (hi y hy)).1)
  · have:G.pt G.n≤y:=le_of_not_gt (fun h ↦ hy ⟨hx.1.trans hxy,h⟩)
    exact (hp _ (hi x hx)).2.trans ((G.pt_le (hi x hx) le_rfl).trans this)
  · have:x≤G.pt 0:=le_of_not_gt (fun h ↦ hx ⟨h.le,hxy.trans_lt hy.2⟩)
    exact this.trans ((G.pt_le (Nat.zero_le _) (hi y hy).le).trans (hp _ (hi y hy)).1)
  · exact hxy
 refine (hf.comp_mono hm).congr ?_
 intro x _
 dsimp [u]
 split_ifs with hx
 · exact (G.step_eq (fun i ↦ f (p i)) (hi x hx) (hcell x hx)).symm
 · rw [G.step_eq_zero _ hx]
   exact by_contra fun h ↦ hx (hs h)
def uniform (hab:a<b) (n:ℕ):StairGrid where
 n:=n+1
 pt i:=a+(i:ℝ)*((b-a)/(n+1:ℝ))
 strict:=by
  intro i _ j _ hij
  have:=sub_pos.mpr hab
  dsimp
  gcongr
variable (hab:a<b) (n:ℕ)
@[simp] lemma n_uniform:(uniform hab n).n=n+1:=rfl
@[simp] lemma pt_zero_uniform:(uniform hab n).pt 0=a:=by simp [uniform]
@[simp] lemma pt_last_uniform:(uniform hab n).pt (n+1)=b:=by
 simp [uniform]
 field_simp
 ring
@[simp] lemma span_uniform:(uniform hab n).span=Ico a b:=by simp [span]
lemma mesh_uniform (i:ℕ):
  (uniform hab n).pt (i+1)-(uniform hab n).pt i=(b-a)/(n+1:ℝ):=by
 simp only [uniform,Nat.cast_add,Nat.cast_one]
 ring
lemma tendsto_mesh_uniform (a b:ℝ):
  Tendsto (fun n:ℕ ↦ (b-a)/(n+1:ℝ)) atTop (𝓝 0):=by
 simpa only [← mul_div_assoc,mul_one,mul_zero] using
  (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b-a))
end StairGrid
end BSD.P2.Edges.Opp
end
open Finset
open Set (univ mem_univ)
namespace BSD.P2.Edges.Opp.StairGrid
open BSD.P1
variable (G:StairGrid) {C:ℝ}
def jump (c:ℕ → ℝ):ℕ → ℝ
 | 0 => c 0^2
 | k+1 => (c (k+1)^2-c k^2)⁺
def ascent (c:ℕ → ℝ):ℝ:=
 ∑ k∈range G.n,jump c k
lemma ascent_le (c:ℕ → ℝ)
  (h:VariationBound (fun x => G.step c x^2) univ C):G.ascent c≤C:=by
 obtain ⟨v,hm,hv,hd⟩:=h.exists_control
 obtain ⟨x,hx⟩:=exists_lt (G.pt 0)
 let p:ℕ → ℝ:=fun | 0 => x | k+1 => G.pt k
 refine le_trans (b := ∑ k∈range G.n,(v (p (k+1))-v (p k))) ?_ ?_
 · refine sum_le_sum fun k hk => ?_
   rw [mem_range] at hk
   have hi:p k≤G.pt k:=by
    cases k
    · exact hx.le
    · exact (G.pt_lt (Nat.lt_succ_self _) hk.le).le
   have e:jump c k=(G.step c (G.pt k)^2-G.step c (p k)^2)⁺ := by
    rw [G.step_eq c hk (G.pt_mem hk)]
    cases k with
    | zero =>
      rw [jump,G.step_eq_zero c (fun h => hx.not_ge h.1)]
      simp [posPart_of_nonneg (sq_nonneg (c 0))]
    | succ k =>
      have hl:k<G.n:=by omega
      rw [jump,show p (k+1)=G.pt k from rfl,G.step_eq c hl (G.pt_mem hl)]
   rw [e]
   exact max_le ((le_abs_self _).trans (hd _ (mem_univ _) _ (mem_univ _) hi))
    (sub_nonneg.mpr (hm hi))
 · rw [Finset.sum_range_sub (fun i => v (p i))]
   exact (sub_le_self _ (hv _).1).trans (hv _).2
private lemma ascent_diff (c d:ℕ → ℝ) (hc : ∀ k<G.n,0≤c k)
  {i j : ℕ} (hij : i < j) (hj : j ≤ G.n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
  (run : ∀ k,i≤k → k<j → c k=t)
  (start : ∀ k < i, c k ≤ s) (stop : j < G.n → c j ≤ s)
  (hd : ∀ k,d k=if i≤k∧k<j then s else c k):
  G.ascent c-G.ascent d=t^2-s^2:=by
 have hi:=hij.trans_le hj
 have L k (hk : k < i) : c k^2 ≤ s^2 := pow_le_pow_left₀ (hc k (hk.trans hi)) (start k hk) _
 have R (hk : j < G.n) : c j^2 ≤ s^2 := pow_le_pow_left₀ (hc j hk) (stop hk) _
 have M k (h:i≤k∧k<j):c k^2=t^2:=by rw [run k h.1 h.2]
 have st:=pow_le_pow_left₀ hs hst 2
 rw [ascent,ascent,← sum_sub_distrib]
 calc
  _ = ∑ k∈range G.n,if k=i then t^2-s^2 else 0:=by
   refine sum_congr rfl fun k hk => ?_
   rw [mem_range] at hk
   cases k <;> simp only [jump,hd,ite_pow,posPart_def] <;> grind
  _=_:=by simp [hi]
lemma layers (c:ℕ → ℝ) (hc : ∀ k<G.n,0≤c k)
  (P:(ℝ → ℝ) → ℝ → Prop) (zero:P 0 0)
  (more : ∀ f w,P f w →
   ∀ i j, i < j → j ≤ G.n → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
   (∀ x∈Set.Ico (G.pt i) (G.pt j),f x=s) →
   P (f⊔(Set.Ico (G.pt i) (G.pt j)).indicator (fun _ ↦ t)) (w+(t^2-s^2))):
  P (G.step c) (G.ascent c):=by
 suffices ∀ L:Finset ℝ,0∈L → ∀ m, ∀ c:ℕ → ℝ,
   (∀ k<G.n,0≤c k) → (∀ k<G.n,c k∈L) →
   (∑ k∈range G.n, #{s∈L | s<c k})≤m →
   P (G.step c) (G.ascent c) by
  exact this (insert 0 ((range G.n).image c)) (by simp) _ c hc
   (fun k hk => mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hk))) le_rfl
 clear c hc
 intro L hL m
 induction m using Nat.strong_induction_on with | ind m ih =>
 intro c hc mem hm
 by_cases z : ∀ k<G.n,c k=0
 · have e:G.step c=0:=by
    funext x
    by_cases h:x∈G.span
    · obtain ⟨i,hi,h⟩:=G.exists_cell h
      exact (G.step_eq c hi h).trans (z i hi)
    exact G.step_eq_zero _ h
   have w:G.ascent c=0:=by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    cases k
    · simp [jump,z _ hk]
    · simp [jump,z _ hk,z _ (Nat.lt_of_succ_lt hk)]
   rwa [e,w]
 push Not at z
 obtain ⟨k,hk,zk⟩:=z
 obtain ⟨l,hl,max⟩:=(range G.n).exists_max_image c ⟨k,mem_range.mpr hk⟩
 let t:=c l
 have pos:0<t:=((hc _ hk).lt_of_ne zk.symm).trans_le (max _ (mem_range.mpr hk))
 obtain ⟨s,Ls,hLs⟩:={s∈L | s<t}.exists_max_image id ⟨0,mem_filter.mpr ⟨hL,pos⟩⟩
 obtain ⟨sL,hst⟩:=mem_filter.mp Ls
 have hs:0≤s:=hLs _ (mem_filter.mpr ⟨hL,pos⟩)
 have small k (hk:k<G.n) (h:c k≠t):c k≤s:=
  hLs _ (mem_filter.mpr ⟨mem k hk,(max _ (mem_range.mpr hk)).lt_of_ne h⟩)
 have ei : ∃ k,c k=t:=⟨l,rfl⟩
 let i:=Nat.find ei
 have ci:c i=t:=Nat.find_spec ei
 have hi:i<G.n:=(Nat.find_min' ei (m:=l) rfl).trans_lt (mem_range.mp hl)
 have ej : ∃ k,i<k∧(k<G.n → c k≠t):=
  ⟨G.n,hi,fun h => (lt_irrefl _ h).elim⟩
 let j:=Nat.find ej
 have hij:i<j:=(Nat.find_spec ej).1
 have hj:j≤G.n:=Nat.find_min' ej ⟨hi,fun h => (lt_irrefl _ h).elim⟩
 have run k (f:i≤k) (g:k<j):c k=t:=by
  rcases f.eq_or_lt with rfl|f
  · exact ci
  by_contra h
  exact Nat.find_min ej g ⟨f,fun _ => h⟩
 let d k:=if i≤k∧k<j then s else c k
 have hd k (hk:k<G.n):0≤d k:=by unfold d; split; exact hs; exact hc _ hk
 have dw:G.ascent c-G.ascent d=t^2-s^2:=
  G.ascent_diff c d hc hij hj hs hst.le run
   (fun k hk => small k (hk.trans hi) (Nat.find_min ei hk))
   (fun h => small j h ((Nat.find_spec ej).2 h)) (fun _ => rfl)
 have sub k:{x∈L | x<d k}⊆{x∈L | x<c k}:=by
  intro x hx
  obtain ⟨a,b⟩:=mem_filter.mp hx
  refine mem_filter.mpr ⟨a,b.trans_le ?_⟩
  unfold d
  split
  · rename_i h
    rw [run k h.1 h.2]
    exact hst.le
  · exact le_rfl
 have g:P (G.step d) (G.ascent d):=by
  refine ih _ ?_ d hd ?_ le_rfl
  · refine (sum_lt_sum (fun k _ => card_le_card (sub k)) ⟨i,mem_range.mpr hi,?_⟩).trans_le hm
    refine card_lt_card ⟨sub i,fun e => ?_⟩
    have w:s∈{x∈L | x<c i}:=by simp [ci,sL,hst]
    simpa [d,hij] using e w
  · intro k hk; unfold d; split; exact sL; exact mem k hk
 have plateau (x) (hx:x∈Set.Ico (G.pt i) (G.pt j)):
   G.step c x=t∧G.step d x=s:=by
  obtain ⟨k,f,e,w⟩:=G.exists_cell_Ico hx hij.le
  have h:=e.trans_le hj
  rw [G.step_eq _ h w,G.step_eq _ h w]
  exact ⟨run k f e,ite_eq_left ⟨f,e⟩⟩
 have e:G.step c=G.step d⊔(Set.Ico (G.pt i) (G.pt j)).indicator (fun _ => t):=by
  funext x
  rw [Pi.sup_apply]
  by_cases hx:x∈Set.Ico (G.pt i) (G.pt j)
  · rw [Set.indicator_of_mem hx,(plateau _ hx).1,(plateau _ hx).2,max_eq_right hst.le]
  rw [Set.indicator_of_notMem hx,max_eq_left (G.step_nonneg hd x)]
  by_cases w:x∈G.span
  · obtain ⟨k,hk,y⟩:=G.exists_cell w
    rw [G.step_eq _ hk y,G.step_eq _ hk y]
    exact (ite_eq_right (fun h => hx ((Set.Ico_subset_Ico
     (G.pt_le h.1 hk.le) (G.pt_le h.2 hj)) y))).symm
  · rw [G.step_eq_zero _ w,G.step_eq_zero _ w]
 rw [e,sub_eq_iff_eq_add'.mp dw]
 exact more _ _ g _ _ hij hj _ _ hs hst.le (fun x h => (plateau x h).2)
end BSD.P2.Edges.Opp.StairGrid
end CurveBSD
end
end
section
open Filter
namespace CurveBSD.BSD.P2
open MeasureTheory Set Filter
open scoped Topology
lemma incr_le_incr (f g d:ℝ → ℝ) {a b:ℝ} (hab:a≤b)
  (h : ∀ x y:ℝ,a≤x → x<y → y≤b →
   f y-f x≤g y-g x+(y-x)*(d y-d x)):
  f b-f a≤g b-g a:=by
 rcases eq_or_lt_of_le hab with rfl | hab'
 · simp
 have finer (n:ℕ) (x y:ℝ) (hx:a≤x) (hxy:x<y) (hy:y≤b):
   f y-f x≤g y-g x+(y-x)*(d y-d x)*(1/2)^n:=by
  induction n generalizing x y with
  | zero => simpa using h x y hx hxy hy
  | succ n ih =>
    rw [pow_succ]
    have h₁:=ih x ((x+y)/2) hx (by linarith) (by linarith)
    have h₂:=ih ((x+y)/2) y (by linarith) (by linarith) hy
    linarith only [h₁,h₂]
 have lim:Tendsto (fun n ↦ (1/2:ℝ)^n) atTop (𝓝 0):=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 simpa using ge_of_tendsto'
  ((lim.const_mul ((b-a)*(d b-d a))).const_add (g b-g a))
  (fun n ↦ finer n a b le_rfl hab' le_rfl)
lemma incr_eq_incr (f g d:ℝ → ℝ)
  (hf : ∀ x y,(y-x)*d x≤f y-f x)
  (hg : ∀ x y,(y-x)*d x≤g y-g x)
  {a b:ℝ} (hab:a≤b):
  f b-f a=g b-g a:=by
 refine le_antisymm (incr_le_incr f g d hab fun x y _ _ _ ↦ ?_)
  (incr_le_incr g f d hab fun x y _ _ _ ↦ ?_)
 · linarith only [hf y x,hg x y]
 · linarith only [hg y x,hf x y]
section
variable {α:Type*} [MeasurableSpace α] {μ:Measure α}
lemma integral_eq_of_monotone {f:ℕ → α → ℝ} {g:α → ℝ} {c:ℝ}
  (hf : ∀ n,Integrable (f n) μ)
  (h0 : ∀ n,0 ≤ᵐ[μ] f n)
  (hm : ∀ᵐ x ∂μ,Monotone (fun n ↦ f n x))
  (hg : ∀ᵐ x ∂μ,Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
  (hc:Tendsto (fun n ↦ ∫ x,f n x ∂μ) atTop (𝓝 c)):
  Integrable g μ ∧ ∫ x,g x ∂μ=c:=by
 have hg0:0 ≤ᵐ[μ] g:=by
  filter_upwards [ae_all_iff.mpr h0,hg] with x hL ht
  exact ge_of_tendsto' ht hL
 have hgc : ∫⁻ x,ENNReal.ofReal (g x) ∂μ=ENNReal.ofReal c:=by
  have t:Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (f n x) ∂μ)
    atTop (𝓝 (∫⁻ x,ENNReal.ofReal (g x) ∂μ)):=by
   refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) ?_
    (hg.mono fun _ ↦ ENNReal.tendsto_ofReal)
   filter_upwards [hm] with x hx
   exact fun i j hij ↦ ENNReal.ofReal_le_ofReal (hx hij)
  exact tendsto_nhds_unique t <| (ENNReal.tendsto_ofReal hc).congr fun n ↦
   ofReal_integral_eq_lintegral_ofReal (hf n) (h0 n)
 have hm':=aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hf n).aestronglyMeasurable) hg
 refine ⟨⟨hm', ?_⟩, ?_⟩
 · rw [hasFiniteIntegral_iff_ofReal hg0,hgc]
   exact ENNReal.ofReal_lt_top
 · rw [integral_eq_lintegral_of_nonneg_ae hg0 hm',hgc,ENNReal.toReal_ofReal]
   exact ge_of_tendsto' hc fun n ↦ integral_nonneg_of_ae (h0 n)
variable [IsFiniteMeasure μ] {S:α → ℝ}
private lemma subgradient_centered_call (hS:Measurable S) (b:α → ℝ)
  (hi : ∀ x:ℝ,Integrable (fun t ↦ max (S t-x) 0-b t) μ)
  (x y:ℝ):
  (y-x) * -μ.real {t | x≤S t} ≤
   ∫ t,(max (S t-y) 0-b t) ∂μ - ∫ t,(max (S t-x) 0-b t) ∂μ:=by
 have hm:=measurableSet_le (measurable_const (a:=x)) hS
 calc
  _ = ∫ t,{t | x≤S t}.indicator (fun _ ↦ x-y) t ∂μ:=by
   rw [integral_indicator_const _ hm,smul_eq_mul]
   ring
  _≤_:=by
   rw [← integral_sub (hi y) (hi x)]
   refine integral_mono ((integrable_const _).indicator hm) ((hi y).sub (hi x)) ?_
   intro t
   dsimp only
   by_cases h:x≤S t
   · rw [indicator_of_mem (show t∈{t | x≤S t} from h),
       max_eq_left (sub_nonneg.mpr h)]
     linarith only [le_max_left (S t-y) 0]
   · rw [indicator_of_notMem (show t∉{t | x≤S t} from h),
       max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
     linarith only [le_max_right (S t-y) 0]
lemma integrable_call (h:Integrable S μ) (x:ℝ):
  Integrable (fun t ↦ max (S t-x) 0) μ:=
 (h.sub (integrable_const x)).sup (integrable_const 0)
lemma subgradient_call (hS:Measurable S) (hi:Integrable S μ)
  (x y:ℝ):
  (y-x) * -μ.real {t | x≤S t} ≤
   ∫ t,max (S t-y) 0 ∂μ - ∫ t,max (S t-x) 0 ∂μ:=by
 simpa using subgradient_centered_call hS (fun _ ↦ 0)
  (fun x ↦ (integrable_call hi x).sub (integrable_const 0)) x y
lemma integral_call_eq (hS:Measurable S) {f:ℝ → ℝ}
  (hf : ∀ x y,(y-x) * -μ.real {t | x≤S t}≤f y-f x)
  (ht:Tendsto f atTop (𝓝 0))
  (x:ℝ):
  Integrable (fun t ↦ max (S t-x) 0) μ ∧
  ∫ t,max (S t-x) 0 ∂μ=f x:=by
 have hi (y z:ℝ):
   Integrable (fun t ↦ max (S t-z) 0-max (S t-y) 0) μ:=by
  refine Integrable.of_bound ?_ |y-z| (Eventually.of_forall fun t ↦ ?_)
  · apply Measurable.aestronglyMeasurable; fun_prop
  · rw [Real.norm_eq_abs]
    exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by ring_nf)
 have H (y:ℝ) (h:x≤y):
   ∫ t,(max (S t-x) 0-max (S t-y) 0) ∂μ=f x-f y:=by
  have:=incr_eq_incr f
   (fun z ↦ ∫ t,(max (S t-z) 0-max (S t-y) 0) ∂μ)
   (fun z ↦ -μ.real {t | z≤S t}) hf
   (subgradient_centered_call hS _ (hi y)) h
  simp only [sub_self,integral_zero] at this
  linarith only [this]
 let Y:ℕ → ℝ:=fun n ↦ x+n
 have xub n:x≤Y n:=le_add_of_nonneg_right (Nat.cast_nonneg _)
 have mo:Monotone Y:=fun i j h ↦ by
  exact add_le_add le_rfl (Nat.cast_le.mpr h)
 have hY:Tendsto Y atTop atTop:=
  tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
 have ht':Tendsto (fun n ↦ f x-f (Y n)) atTop (𝓝 (f x)):=by
  simpa using ((ht.comp hY).const_sub (f x))
 refine integral_eq_of_monotone (fun n ↦ hi (Y n) x) ?_ ?_ ?_
  (ht'.congr (fun n ↦ (H _ (xub n)).symm))
 · exact fun n ↦ .of_forall fun _ ↦
    sub_nonneg.mpr (max_le_max (sub_le_sub le_rfl (xub n)) le_rfl)
 · exact Eventually.of_forall fun _ i j h ↦
    sub_le_sub le_rfl (max_le_max (sub_le_sub le_rfl (mo h)) le_rfl)
 · refine Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' ?_
   filter_upwards [hY.eventually (eventually_ge_atTop (S t))] with n hn
   simp only [max_eq_right (sub_nonpos.mpr hn),sub_zero]
end
section
variable {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
private lemma tail_le
  (hi:Integrable (fun x ↦ x) μ)
  (hj:Integrable (fun x ↦ x) ν)
  (h : ∀ t, ∫ x,max (x-t) 0 ∂μ = ∫ x,max (x-t) 0 ∂ν)
  (t:ℝ):
  μ (Ici t)≤ν (Ici t):=by
 obtain ⟨u,hum,hlt,htu⟩:=exists_seq_strictMono_tendsto t
 have hi':Ici t = ⋂ n,Ici (u n):=by
  ext x
  simp only [mem_Ici,mem_iInter]
  exact ⟨fun hx n ↦ (hlt n).le.trans hx,fun hx ↦ le_of_tendsto' htu hx⟩
 have he:ν (Ici t) = ⨅ n,ν (Ici (u n)):=by
  rw [hi']
  exact Antitone.measure_iInter (fun _ _ h ↦ Ici_subset_Ici.mpr (hum.monotone h))
   (fun _ ↦ measurableSet_Ici.nullMeasurableSet) ⟨0,measure_ne_top _ _⟩
 rw [he]
 refine le_iInf fun n ↦ (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  (le_of_mul_le_mul_left ?_ (sub_pos.mpr (hlt n)))
 change (t-u n)*μ.real {x | t≤x}≤(t-u n)*ν.real {x | u n≤x}
 linarith only [subgradient_call measurable_id' hi t (u n),h (u n),h t,
         subgradient_call measurable_id' hj (u n) t]
lemma ext_of_integral_call
  (hi:Integrable (fun x ↦ x) μ)
  (hj:Integrable (fun x ↦ x) ν)
  (h : ∀ t, ∫ x,max (x-t) 0 ∂μ = ∫ x,max (x-t) 0 ∂ν):μ=ν:=
 μ.ext_of_Ici ν fun _ ↦ le_antisymm (tail_le hi hj h _) (tail_le hj hi (fun t ↦ (h t).symm) _)
end
lemma exists_law_of_tail {ge gt:ℝ → ℝ} {mass:ℝ}
  (anti:Antitone gt) (limTop:Tendsto gt atTop (𝓝 0))
  (limBot:Tendsto gt atBot (𝓝 mass))
  (left : ∀ s,Tendsto gt (𝓝[<] s) (𝓝 (ge s)))
  (right : ∀ s,Tendsto gt (𝓝[>] s) (𝓝 (gt s))):
  ∃ μ:Measure ℝ,IsFiniteMeasure μ∧μ.real univ=mass ∧
   (∀ s,μ.real (Ici s)=ge s)∧(∀ s,μ.real (Ioi s)=gt s):=by
 let F:StieltjesFunction ℝ:={
  toFun:=fun x ↦ -gt x
  mono':=fun _ _ h ↦ neg_le_neg (anti h)
  right_continuous':=fun x ↦ continuousWithinAt_Ioi_iff_Ici.mp (right x).neg }
 have gt0 s:0≤gt s:=
  le_of_tendsto limTop ((eventually_ge_atTop s).mono fun _ h ↦ anti h)
 have hi:Tendsto F atTop (𝓝 0):=by simpa using limTop.neg
 have lo:Tendsto F atBot (𝓝 (-mass)):=limBot.neg
 have hu:F.measure univ=ENNReal.ofReal mass:=by
  rw [F.measure_univ lo hi,sub_neg_eq_add,zero_add]
 refine ⟨F.measure,⟨hu.trans_lt ENNReal.ofReal_lt_top⟩, ?_, ?_, ?_⟩
 · rw [Measure.real,hu,ENNReal.toReal_ofReal]
   exact ge_of_tendsto' limBot gt0
 · intro s
   have hl:Function.leftLim F s = -ge s:=leftLim_eq_of_tendsto (left s).neg
   rw [Measure.real,F.measure_Ici hi,hl,sub_neg_eq_add,zero_add,ENNReal.toReal_ofReal]
   exact ge_of_tendsto' (left s) gt0
 · intro s
   rw [Measure.real,F.measure_Ioi hi,show F s = -gt s from rfl,sub_neg_eq_add,zero_add,
     ENNReal.toReal_ofReal (gt0 s)]
end CurveBSD.BSD.P2
end
noncomputable section
namespace CurveBSD.BSD.P2.Layer
open MeasureTheory Set
variable {α:Type*} [MeasurableSpace α] {μ:Measure α} {X:α → ℝ}
def tail (μ:Measure α) (X:α → ℝ) (r:ℝ):ℝ := ∫ x,(|X x| - r)⁺ ∂μ
@[simp] theorem tail_zero:tail μ X 0 = ∫ x, |X x| ∂μ:=by
 simp [tail]
lemma triangle_integral {x:ℝ} (hx:0≤x):
  IntegrableOn (fun r => (x-r)⁺) (Ioi 0) ∧
  (∫ r in Ioi 0,(x-r)⁺)=x^2/2:=by
 have h:(Ioi 0).indicator (fun r => (x-r)⁺) =
   (Ioc 0 x).indicator (fun r => x-r):=by
  ext r
  simp only [indicator_apply,mem_Ioi,mem_Ioc,posPart_def]
  split_ifs <;> grind
 rw [← integrable_indicator_iff measurableSet_Ioi,
  ← integral_indicator measurableSet_Ioi,h,
  integrable_indicator_iff measurableSet_Ioc,
  ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx,integral_indicator measurableSet_Ioc,
  ← intervalIntegral.integral_of_le hx]
 constructor
 · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
 · rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _),integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
   ring
variable [IsFiniteMeasure μ]
lemma tail_bounds (h:Integrable X μ) {r:ℝ} (hr:0≤r):
  tail μ X 0-μ.real univ*r≤tail μ X r∧tail μ X r≤tail μ X 0:=by
 rw [tail_zero,tail]
 have hi:=(h.abs.sub (integrable_const r)).pos_part
 constructor
 · rw [← smul_eq_mul, ← integral_const, ← integral_sub h.abs (integrable_const _)]
   exact integral_mono (h.abs.sub (integrable_const _)) hi (fun _ => le_max_left ..)
 · exact integral_mono hi h.abs
    (fun _ => max_le (sub_le_self _ hr) (abs_nonneg _))
lemma tail_sq (h:MemLp X 2 μ):
  IntegrableOn (tail μ X) (Ioi 0) ∧
  (∫ x,X x^2 ∂μ)=2 * ∫ r in Ioi 0,tail μ X r:=by
 have hi:Integrable (Function.uncurry fun x r => (|X x| - r)⁺)
   (μ.prod (volume.restrict (Ioi 0))):=by
  rw [integrable_prod_iff]
  · refine ⟨Filter.Eventually.of_forall (fun x => (triangle_integral (abs_nonneg (X x))).1), ?_⟩
    simp_rw [Function.uncurry,Real.norm_of_nonneg (posPart_nonneg _),
     (triangle_integral (abs_nonneg _)).2,sq_abs]
    exact h.integrable_sq.div_const _
  · change AEStronglyMeasurable (fun p:α×ℝ => max (‖X p.1‖ - p.2) 0) _
    apply AEStronglyMeasurable.sup
    · apply AEStronglyMeasurable.sub
      · exact h.aestronglyMeasurable.comp_fst.norm
      · fun_prop
    · fun_prop
 refine ⟨hi.integral_prod_right, ?_⟩
 unfold tail
 rw [← integral_integral_swap hi]
 simp_rw [(triangle_integral (abs_nonneg _)).2,sq_abs,integral_div]
 ring
variable {β:Type*} [MeasurableSpace β] {ν:Measure β} [IsFiniteMeasure ν] {Y:β → ℝ}
lemma tail_loss (hx:MemLp X 2 μ) (hy:MemLp Y 2 ν)
  (h : ∀ r:ℝ,0≤r → tail ν Y r≤tail μ X r):
  (tail μ X 0-tail ν Y 0)^2 ≤
   μ.real univ*((∫ x,X x^2 ∂μ) - ∫ y,Y y^2 ∂ν):=by
 by_cases hm:μ=0
 · have ht:tail ν Y 0=tail μ X 0:=
    le_antisymm (h _ le_rfl) (by simp [hm]; positivity)
   simp [ht,hm]
 let m:=μ.real univ
 have hm' : 0 < m := ENNReal.toReal_pos
  (Measure.measure_univ_pos.mpr hm).ne' (measure_ne_top _ _)
 let u:=(tail μ X 0-tail ν Y 0)/m
 have hu:0≤u:=div_nonneg (sub_nonneg.mpr (h _ le_rfl)) hm'.le
 have he:m*u=tail μ X 0-tail ν Y 0:=mul_div_cancel₀ _ hm'.ne'
 have ht:m*(u^2/2) ≤
   (∫ r in Ioi 0,tail μ X r) - ∫ r in Ioi 0,tail ν Y r:=by
  rw [← (triangle_integral hu).2, ← integral_const_mul,
   ← integral_sub (tail_sq hx).1 (tail_sq hy).1]
  refine setIntegral_mono_on ((triangle_integral hu).1.const_mul _)
   ((tail_sq hx).1.sub (tail_sq hy).1) measurableSet_Ioi ?_
  intro r hr
  replace hr:=(mem_Ioi.mp hr).le
  rw [posPart_def,mul_max_of_nonneg _ _ hm'.le,mul_sub,he,mul_zero]
  refine max_le ?_ (sub_nonneg.mpr (h _ hr))
  linarith only [(tail_bounds (hx.integrable (by norm_num)) hr).1,
   (tail_bounds (hy.integrable (by norm_num)) hr).2]
 rw [← he,(tail_sq hx).2,(tail_sq hy).2]
 linarith only [mul_le_mul_of_nonneg_left ht hm'.le]
end CurveBSD.BSD.P2.Layer
end
