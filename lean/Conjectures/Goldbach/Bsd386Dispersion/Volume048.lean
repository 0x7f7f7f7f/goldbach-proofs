import Conjectures.Goldbach.Bsd386Dispersion.Volume041
import Conjectures.Goldbach.Bsd386Dispersion.Volume044
import Conjectures.Goldbach.Bsd386Dispersion.Volume047
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
universe v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Len
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {D:Type u'} [Category.{v'} D] [Abelian D]
variable {M:Type*} [AddCommMonoid M] [PartialOrder M]
variable (L:Len D M) (F:C ⥤ D)
variable {X Y:C}
omit [Abelian C] in
lemma size_fmap [F.PreservesMonomorphisms] (S:Subobject X):
  L.size (S.fmap F)=L (F.obj S):=
 L.rk_of_mono (F.map S.arrow)
lemma rk_map [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] (f:X ⟶ Y):
  L.rk (F.map f)=L (F.obj (imageSubobject f)):=by
 rw [← L.size_imageSubobject, ← Subobject.fmap_image,L.size_fmap]
private lemma kernel_map_proj_left [PreservesFiniteLimits F] (T:Subobject X):
  kernelSubobject (F.map T.proj)=T.fmap F:=by
 rw [← Subobject.fmap_kernel, ← Subobject.pull_bot,Subobject.pull_proj_bot]
lemma defect_fmap_eq_rk_map (S T:Subobject X)
  (h:kernelSubobject (F.map T.proj)=T.fmap F):
  L.defect (S.fmap F) (T.fmap F)=L.rk (F.map (S.arrow ≫ T.proj)):=by
 rw [F.map_comp,L.rk_comp_eq_defect,h]
 rfl
lemma defect_fmap [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (S T:Subobject X):
  L.defect (S.fmap F) (T.fmap F)=L (F.obj (T.grade S)):=by
 rw [L.defect_fmap_eq_rk_map F S T (kernel_map_proj_left ..)]
 exact L.rk_map ..
section Ordered
variable [IsOrderedAddMonoid M]
end Ordered
section Exact
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
lemma rk_map_eq_precomp (f:X ⟶ Y):L.rk (F.map f)=(L.precomp F).rk f:=
 L.rk_map F f
lemma size_fmap_eq_precomp (S:Subobject X):
  L.size (S.fmap F)=(L.precomp F).size S:=
 L.size_fmap F S
lemma defect_fmap_eq_precomp (S T:Subobject X):
  L.defect (S.fmap F) (T.fmap F)=(L.precomp F).defect S T:=
 L.defect_fmap F S T
end Exact
end CurveBSD.BSD.SharedCat.Len
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped ENNReal
variable {C:Type u} [Category.{v} C] [Abelian C]
namespace Len
section OfReal
variable (L:Len C ℝ)
def ofReal:Len C ℝ≥0∞ :=
 L.map ENNReal.ofReal ENNReal.ofReal_zero (fun _ => bot_le)
  (fun _ _ => ENNReal.ofReal_add (L.len_nonneg _) (L.len_nonneg _))
@[simp] theorem ofReal_apply (X):L.ofReal X=ENNReal.ofReal (L X):=rfl
lemma faithful_ofReal (h:L.Faithful):L.ofReal.Faithful:=by
 intro X hX
 rw [ofReal_apply,ENNReal.ofReal_eq_zero] at hX
 exact h (hX.antisymm (L.len_nonneg X))
end OfReal
variable (L:Len C ℝ≥0∞)
def toReal (h : ∀ X,L X ≠ ∞):Len C ℝ:=
 L.map ENNReal.toReal ENNReal.toReal_zero (fun _ => ENNReal.toReal_nonneg)
  (fun _ _ => ENNReal.toReal_add (h _) (h _))
@[simp] theorem toReal_apply (h : ∀ X,L X ≠ ∞) (X):
  L.toReal h X=(L X).toReal:=rfl
lemma faithful_toReal (h : ∀ X,L X ≠ ∞) (hL:L.Faithful):
  (L.toReal h).Faithful:=by
 intro X hX
 rw [toReal_apply,ENNReal.toReal_eq_zero_iff] at hX
 exact hL (hX.resolve_right (h X))
def finite:ObjectProperty C:=fun X => L X ≠ ∞
lemma finite_iff (X):L.finite X ↔ L X ≠ ∞ := Iff.rfl
open scoped ZeroObject in
instance:L.finite.IsSerreClass where
 exists_zero:=⟨0,isZero_zero C,by rw [finite_iff,len_zero]; exact ENNReal.zero_ne_top⟩
 prop_of_mono f _ h:=ne_top_of_le_ne_top h (L.len_le_of_mono f)
 prop_of_epi f _ h:=ne_top_of_le_ne_top h (L.len_le_of_epi f)
 prop_X₂_of_shortExact h h₁ h₂:=by
  rw [finite_iff,L.len_shortExact h]
  exact ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
abbrev Fin:=L.finite.FullSubcategory
def finLen:Len L.Fin ℝ:=
 (L.precomp L.finite.ι).toReal (fun X => X.property)
lemma faithful_finLen (hL:L.Faithful):L.finLen.Faithful:=
 (L.precomp L.finite.ι).faithful_toReal _ (L.faithful_precomp _ hL)
lemma ofReal_finLen (X:L.Fin):ENNReal.ofReal (L.finLen X)=L X.obj:=
 ENNReal.ofReal_toReal X.property
end Len
namespace LengthInf
variable (C) [LengthInf C]
abbrev finite:=(LengthInf.std C).finite
abbrev Fin:=(LengthInf.std C).Fin
instance:Length (Fin C):=
 .ofLen _ ((LengthInf.std C).faithful_finLen LengthInf.faithful)
abbrev incl:Fin C ⥤ C:=(finite C).ι
variable {C}
variable {X Y:Fin C}
end LengthInf
abbrev Length.toInf (C:Type u) [Category.{v} C] [Abelian C] [Length C]:LengthInf C:=
 ⟨_,(Length.std C).faithful_ofReal Length.faithful⟩
abbrev LengthInf.toReal [LengthInf C] (h : ∀ X:C,elen X ≠ ∞):Length C:=
 .ofLen _ ((LengthInf.std C).faithful_toReal h LengthInf.faithful)
end CurveBSD.BSD.SharedCat
end
end
section
section
noncomputable section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal
variable {C:Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y Z:C}
namespace ERankMetric
scoped instance:EMetricSpace (X ⟶ Y) where
 edist f g:=erk (f-g)
 edist_self f:=by simp
 edist_comm:=erk_sub_comm
 edist_triangle:=erk_sub_triangle
 eq_of_edist_eq_zero h:=sub_eq_zero.mp ((erk_eq_zero _).mp h)
scoped instance:EMetricSpace (End X) where
 edist f g:=edist f.asHom g.asHom
 edist_self f:=edist_self f.asHom
 edist_comm f g:=edist_comm f.asHom g.asHom
 edist_triangle f g h:=edist_triangle f.asHom g.asHom h.asHom
 eq_of_edist_eq_zero {f g} h:=(End.homEquiv (X:=X)).injective (edist_eq_zero.mp h)
def endAsHom:End X ≃ᵢ (X ⟶ X) where
 toEquiv:=End.homEquiv
 isometry_toFun:=fun _ _ => rfl
scoped instance:EMetricSpace (Subobject X) where
 edist S T:=edefect S T+edefect T S
 edist_self S:=by simp
 edist_comm _ _:=add_comm ..
 edist_triangle S T U:=by
  rw [add_add_add_comm (edefect S T),add_comm (edefect T S)]
  exact add_le_add (edefect_triangle ..) (edefect_triangle ..)
 eq_of_edist_eq_zero:=by
  intro S T h
  simp only [add_eq_zero,edefect_eq_zero] at h
  exact le_antisymm h.1 h.2
end ERankMetric
open scoped ERankMetric
lemma edist_eq_erk (f g:X ⟶ Y):edist f g=erk (f-g):=rfl
lemma edist_eq_edefect_add (S T:Subobject X):edist S T=edefect S T+edefect T S:=rfl
lemma edefect_le_edist (S T:Subobject X):edefect S T≤edist S T:=
 le_self_add
lemma edist_eq_edefect {S T:Subobject X} (h:T≤S):edist S T=edefect S T:=by
 rw [edist_eq_edefect_add,edefect_of_le h,add_zero]
lemma edist_inf_le_add (S T U V:Subobject X):
  edist (S⊓T) (U⊓V)≤edist S U+edist T V:=by
 simp only [edist_eq_edefect_add]
 rw [add_add_add_comm (edefect S U)]
 exact add_le_add (edefect_inf_le ..) (edefect_inf_le ..)
lemma edist_sup_le_add (S T U V:Subobject X):
  edist (S⊔T) (U⊔V)≤edist S U+edist T V:=by
 simp only [edist_eq_edefect_add]
 rw [add_add_add_comm (edefect S U)]
 exact add_le_add (edefect_sup_le ..) (edefect_sup_le ..)
lemma edist_push_le (f:X ⟶ Y) (S T:Subobject X):
  edist (S.push f) (T.push f)≤edist S T:=by
 rw [edist_eq_edefect_add,edist_eq_edefect_add]
 exact add_le_add (edefect_push_le ..) (edefect_push_le ..)
lemma edist_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  edist (S.pull f) (T.pull f)≤edist S T:=by
 rw [edist_eq_edefect_add,edist_eq_edefect_add]
 exact add_le_add (edefect_pull_le ..) (edefect_pull_le ..)
lemma edist_push_mixed_le (f g:X ⟶ Y) (S T:Subobject X):
  edist (S.push f) (T.push g)≤2*erk (f-g)+edist S T:=by
 rw [edist_eq_edefect_add,edist_eq_edefect_add,two_mul, add_add_add_comm (erk _)]

 exact add_le_add (edefect_push_mixed_le ..)
  (by rw [erk_sub_comm]; exact edefect_push_mixed_le ..)
lemma edist_pull_mixed_le (f g:X ⟶ Y) (S T:Subobject Y):
  edist (S.pull f) (T.pull g)≤2*erk (f-g)+edist S T:=by
 rw [edist_eq_edefect_add,edist_eq_edefect_add,two_mul, add_add_add_comm (erk _)]

 exact add_le_add (edefect_pull_mixed_le ..)
  (by rw [erk_sub_comm]; exact edefect_pull_mixed_le ..)
lemma edist_imageSubobject_le (f g:X ⟶ Y):
  edist (imageSubobject f) (imageSubobject g)≤2*erk (f-g):=by
 simpa only [Subobject.push_top,edist_self,add_zero] using edist_push_mixed_le f g ⊤ ⊤
lemma edist_kernelSubobject_le (f g:X ⟶ Y):
  edist (kernelSubobject f) (kernelSubobject g)≤2*erk (f-g):=by
 simpa only [Subobject.pull_bot,edist_self,add_zero] using edist_pull_mixed_le f g ⊥ ⊥
namespace ERankMetric
private lemma lip_pair {α β γ:Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
  [PseudoEMetricSpace γ] {f:α×β → γ}
  (h : ∀ x y,edist (f x) (f y)≤edist x.1 y.1+edist x.2 y.2):
  LipschitzWith 2 f:=by
 intro x y
 rw [Prod.edist_eq,ENNReal.coe_ofNat,two_mul]
 exact (h x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
lemma lipschitzWith_inf:
  LipschitzWith 2 (fun p:Subobject X×Subobject X => p.1⊓p.2):=
 lip_pair fun _ _ => edist_inf_le_add ..
lemma lipschitzWith_sup:
  LipschitzWith 2 (fun p:Subobject X×Subobject X => p.1⊔p.2):=
 lip_pair fun _ _ => edist_sup_le_add ..
scoped instance:TopologicalLattice (Subobject X) where
 continuous_inf:=lipschitzWith_inf.continuous
 continuous_sup:=lipschitzWith_sup.continuous
scoped instance:OrderClosedTopology (Subobject X) where
 isClosed_le':=by simpa only [inf_eq_left] using (isClosed_eq
  (continuous_inf:Continuous fun p:Subobject X×Subobject X => p.1⊓p.2)
  continuous_fst)
lemma continuous_edefect:
  Continuous (fun p:Subobject X×Subobject X => edefect p.1 p.2):=
 (continuous_fst.edist continuous_inf).congr (fun _ => by
  rw [edist_eq_edefect inf_le_left,edefect_inf_of_le _ le_rfl])
lemma lipschitzWith_push (f:X ⟶ Y):LipschitzWith 1 (Subobject.push f):=
 fun S T => by simpa using edist_push_le f S T
lemma lipschitzWith_pull (f:X ⟶ Y):LipschitzWith 1 (Subobject.pull f):=
 fun S T => by simpa using edist_pull_le f S T
lemma continuous_push (f:X ⟶ Y):Continuous (Subobject.push f):=
 (lipschitzWith_push f).continuous
lemma continuous_pull (f:X ⟶ Y):Continuous (Subobject.pull f):=
 (lipschitzWith_pull f).continuous
scoped instance:IsUniformAddGroup (X ⟶ Y) where
 uniformContinuous_sub:=(lip_pair (f:=fun p => p.1-p.2) (fun f g => by
  rw [edist_eq_erk,sub_sub_sub_comm]
  exact erk_sub_le ..)).uniformContinuous
scoped instance:IsUniformAddGroup (End X):=
 IsUniformInducing.isUniformAddGroup (End.addEquiv (X:=X)) (endAsHom (X:=X)).isometry.isUniformInducing
lemma lipschitzWith_pre (f:X ⟶ Y):LipschitzWith 1 (fun g:Y ⟶ Z => f ≫ g):=
 fun g g' => by
  rw [edist_eq_erk,edist_eq_erk,ENNReal.coe_one,one_mul, ← Preadditive.comp_sub]
  exact erk_comp_le_right ..
lemma lipschitzWith_post (g:Y ⟶ Z):LipschitzWith 1 (fun f:X ⟶ Y => f ≫ g):=
 fun f f' => by
  rw [edist_eq_erk,edist_eq_erk,ENNReal.coe_one,one_mul, ← Preadditive.sub_comp]
  exact erk_comp_le_left ..
lemma lipschitzWith_comp:
  LipschitzWith (1+1) (fun p:(X ⟶ Y)×(Y ⟶ Z) => p.1 ≫ p.2):=
 LipschitzWith.uncurry lipschitzWith_post lipschitzWith_pre
lemma continuous_comp:
  Continuous (fun p:(X ⟶ Y)×(Y ⟶ Z) => p.1 ≫ p.2):=
 lipschitzWith_comp.continuous
scoped instance:IsTopologicalRing (End X) where
 continuous_add:=continuous_add
 continuous_neg:=continuous_neg
 continuous_mul:=
  let e:=endAsHom (X:=X)
  e.symm.continuous.comp ((continuous_comp (X:=X) (Y:=X) (Z:=X)).comp
   ((e.continuous.comp continuous_snd).prodMk (e.continuous.comp continuous_fst)))
lemma lipschitzWith_imageSubobject:
  LipschitzWith 2 (fun f:X ⟶ Y => imageSubobject f):=
 fun f g => by rw [edist_eq_erk,ENNReal.coe_ofNat]; exact edist_imageSubobject_le ..
lemma lipschitzWith_kernelSubobject:
  LipschitzWith 2 (fun f:X ⟶ Y => kernelSubobject f):=
 fun f g => by rw [edist_eq_erk,ENNReal.coe_ofNat]; exact edist_kernelSubobject_le ..
lemma continuous_imageSubobject:
  Continuous (fun f:X ⟶ Y => imageSubobject f):=
 lipschitzWith_imageSubobject.continuous
lemma continuous_kernelSubobject:
  Continuous (fun f:X ⟶ Y => kernelSubobject f):=
 lipschitzWith_kernelSubobject.continuous
lemma lipschitzWith_push_pair:
  LipschitzWith (2+1) (fun p:(X ⟶ Y)×Subobject X => p.2.push p.1):=
 LipschitzWith.uncurry
  (fun S => fun f g => by simpa [edist_eq_erk] using edist_push_mixed_le f g S S)
  lipschitzWith_push
lemma lipschitzWith_pull_pair:
  LipschitzWith (2+1) (fun p:(X ⟶ Y)×Subobject Y => p.2.pull p.1):=
 LipschitzWith.uncurry
  (fun S => fun f g => by simpa [edist_eq_erk] using edist_pull_mixed_le f g S S)
  lipschitzWith_pull
lemma continuous_push_pair:
  Continuous (fun p:(X ⟶ Y)×Subobject X => p.2.push p.1):=
 lipschitzWith_push_pair.continuous
lemma continuous_pull_pair:
  Continuous (fun p:(X ⟶ Y)×Subobject Y => p.2.pull p.1):=
 lipschitzWith_pull_pair.continuous
lemma continuous_imageSubobject_of
  {α:Type*} [TopologicalSpace α] {f:α → (X ⟶ Y)} (h:Continuous f):
  Continuous (fun a => imageSubobject (f a)):=
 continuous_imageSubobject.comp h
lemma continuous_kernelSubobject_of
  {α:Type*} [TopologicalSpace α] {f:α → (X ⟶ Y)} (h:Continuous f):
  Continuous (fun a => kernelSubobject (f a)):=
 continuous_kernelSubobject.comp h
end ERankMetric
lemma edefect_graphSub (f g:X ⟶ Y):
  edefect (graphSub f) (graphSub g)=erk (f-g):=by
 exact (LengthInf.std C).defect_graphSub f g
lemma edist_graphSub (f g:X ⟶ Y):
  edist (graphSub f) (graphSub g)=2*erk (f-g):=by
 rw [edist_eq_edefect_add,edefect_graphSub,edefect_graphSub,erk_sub_comm g,two_mul]
lemma eisClosed_range_graphSub:
  IsClosed (Set.range (graphSub:(X ⟶ Y) → _)):=by
 rw [range_graphSub,Set.ofPred_and]
 exact (isClosed_eq (continuous_id.inf continuous_const) continuous_const).inter
  (isClosed_eq (ERankMetric.continuous_push _) continuous_const)
namespace ERankMetric
lemma lipschitzWith_graphSub:LipschitzWith 2 (graphSub:(X ⟶ Y) → _):=
 fun f g => by rw [edist_graphSub,edist_eq_erk,ENNReal.coe_ofNat]
lemma continuous_graphSub:Continuous (graphSub:(X ⟶ Y) → _):=
 lipschitzWith_graphSub.continuous
lemma isUniformEmbedding_graphSub:IsUniformEmbedding (graphSub:(X ⟶ Y) → _):=
 (show AntilipschitzWith 1 graphSub from fun f g => by
  rw [ENNReal.coe_one,one_mul,edist_eq_erk, ← edefect_graphSub]
  exact edefect_le_edist _ _).isUniformEmbedding lipschitzWith_graphSub.uniformContinuous
scoped instance [CompleteSpace (Subobject (X ⊞ Y))]:CompleteSpace (X ⟶ Y):=
 isUniformEmbedding_graphSub.isUniformInducing.completeSpace eisClosed_range_graphSub.isComplete
scoped instance [CompleteSpace (Subobject (X ⊞ X))]:CompleteSpace (End X):=
 (endAsHom (X:=X)).completeSpace
end ERankMetric
end CurveBSD.BSD.SharedCat
end
end
end
noncomputable section
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {C:Type*} [Category* C] [Abelian C] {X:C}
def adjustProj (p q:X ⟶ X):X ⟶ X:=
 (p ≫ q)+(q ≫ (𝟙 X-p) ≫ q)
section
open Subobject
variable (p:X ⟶ X) {q:X ⟶ X} (hq:q ≫ q=q)
include hq
lemma comp_adjustProj:q ≫ adjustProj p q=q:=by
 rw [adjustProj,Preadditive.comp_add, ← Category.assoc q q,hq,
  Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub,hq, add_sub_cancel]

lemma adjustProj_comp:adjustProj p q ≫ q=adjustProj p q:=by
 simp only [adjustProj,Preadditive.add_comp,Category.assoc,hq]
lemma adjustProj_idem:adjustProj p q ≫ adjustProj p q=adjustProj p q:=
 calc
  _=(adjustProj p q ≫ q) ≫ adjustProj p q:=by rw [adjustProj_comp p hq]
  _=_:=by rw [Category.assoc,comp_adjustProj p hq,adjustProj_comp p hq]
lemma image_adjustProj:imageSubobject (adjustProj p q)=imageSubobject q:=
 le_antisymm
  ((image_le_image_idem_iff _ hq).mpr (adjustProj_comp p hq))
  ((image_le_image_idem_iff _ (adjustProj_idem p hq)).mpr (comp_adjustProj p hq))
end
lemma adjustProj_cross_left {p:X ⟶ X} (hp:p ≫ p=p) (q:X ⟶ X):
  (𝟙 X-p) ≫ adjustProj p q=(𝟙 X-p) ≫ (q ≫ (𝟙 X-p)) ≫ q:=by
 rw [adjustProj,Preadditive.comp_add, ← Category.assoc _ p,
  Preadditive.sub_comp,hp,Category.id_comp,sub_self,zero_comp,zero_add,
  Category.assoc]
namespace Len
open Subobject
variable {M:Type*} [AddCommMonoid M] [PartialOrder M] (L:Len C M)
variable {p q:X ⟶ X}
lemma rk_sub_idem (hp:p ≫ p=p) (hq:q ≫ q=q):
  L.rk (p-q) =
   L.defect (imageSubobject p) (imageSubobject q) +
   L.defect (kernelSubobject p) (kernelSubobject q):=by
 have e:imageSubobject (p-q)⊓kernelSubobject q =
   imageSubobject (p ≫ (𝟙 X-q)):=by
  apply le_antisymm
  · set S:=imageSubobject (p-q)⊓kernelSubobject q
    have hS:S.push (𝟙 X-q)=S:=by
     change imageSubobject (S.arrow ≫ (𝟙 X-q))=S
     rw [Preadditive.comp_sub,Category.comp_id,le_kernel_iff.mp
      (show S≤kernelSubobject q from inf_le_right),sub_zero,image_arrow]
    rw [← hS]
    refine (push_mono _ inf_le_left).trans_eq ?_
    rw [← image_comp,Preadditive.sub_comp,Preadditive.comp_sub q,hq,
     Category.comp_id,sub_self,sub_zero]
  · refine le_inf ?_ ?_
    · have e':p ≫ (𝟙 X-q)=p ≫ (p-q):=by
       rw [Preadditive.comp_sub,Preadditive.comp_sub,Category.comp_id,hp]
      rw [e',image_comp]
      exact push_le_image ..
    · rw [image_le_kernel_iff,Category.assoc,Preadditive.sub_comp,Category.id_comp,
       hq,sub_self,comp_zero]
 have e':(p-q) ≫ q = -((𝟙 X-p) ≫ q):=by
  rw [Preadditive.sub_comp,hq,Preadditive.sub_comp,Category.id_comp,neg_sub]
 rw [← L.size_inf_add_rk_comp (p-q) q,e,size_imageSubobject,e',rk_neg,
  rk_comp_eq_defect,kernel_id_sub_of_idem hq,rk_comp_eq_defect,image_id_sub_of_idem hp]
variable [IsOrderedAddMonoid M]
lemma defect_kernel_adjustProj (hp:p ≫ p=p) (q:X ⟶ X):
  L.defect (kernelSubobject p) (kernelSubobject (adjustProj p q)) ≤
   L.defect (imageSubobject q) (imageSubobject p):=by
 rw [← image_id_sub_of_idem hp, ← rk_comp_eq_defect, ← kernel_id_sub_of_idem hp,
  ← rk_comp_eq_defect,adjustProj_cross_left hp]
 exact (L.rk_comp_le_right ..).trans (L.rk_comp_le_left ..)
lemma rk_sub_adjustProj (hp:p ≫ p=p) (hq:q ≫ q=q):
  L.rk (p-adjustProj p q) ≤
   L.defect (imageSubobject p) (imageSubobject q) +
   L.defect (imageSubobject q) (imageSubobject p):=by
 rw [L.rk_sub_idem hp (adjustProj_idem p hq),image_adjustProj p hq]
 exact add_le_add le_rfl (L.defect_kernel_adjustProj hp q)
end Len
open Filter Topology
open scoped ENNReal
open Subobject
variable {p q:X ⟶ X} {A A' B B':Subobject X}
section Real
variable [Length C]
lemma rk_sub_adjustProj (hp:p ≫ p=p) (hq:q ≫ q=q):
  rk (p-adjustProj p q)≤dist (imageSubobject p) (imageSubobject q):=by
 rw [dist_eq_dirDist_add,dirDist_eq_defect,dirDist_eq_defect]
 exact (Length.std C).rk_sub_adjustProj hp hq
end Real
section Extended
open scoped ERankMetric
variable [LengthInf C]
end Extended
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
namespace LineBundle
variable {R:Type} [CommRing R] {X:Sch R} (L:LineBundle X)
lemma framesRepresentable:
  Nonempty (SchemeModel (fun f => L.Total f) (fun i h => L.mapTotal i h)):=by
 exact L.framesRepresentable_impl
abbrev frames:Sch R where
 pt:=L.Total
 map:=L.mapTotal
 representable:=L.framesRepresentable
abbrev framesProj:L.frames ⟶ X where
 app _ x:=x.point
 naturality _ _ _:=rfl
@[simp] theorem framesProj_app {S:Type} [CommRing S] {f:R →+* S} (x):L.framesProj.app f x=x.point:=rfl
end LineBundle
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.H
namespace Ink
open Twist NumberField
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K] (σ:K →+* CPlus p)
def Unram:Prop:=
 ∀ x:𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ (p:ℝ)⁻¹
variable {σ}
private lemma quo (p:Nat.Primes) {T:Type} [CommRing T] [Algebra (Ink p) T]
  (a b:T):
  ∃ (R:Type) (_:CommRing R) (f:T →+* R),
   Function.Surjective f ∧ ∀ x,f x=0 ↔ x∈pair p a b:=
 ⟨_,_,Ideal.Quotient.mk (Ideal.span {a}⊔Ideal.span {b}),Ideal.Quotient.mk_surjective,
  fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
lemma Unram.scalar_mod (h:Unram σ) (x:Twist (Ink p) K):
  ∃ y:Ink p,x-algebraMap _ _ y∈pair p (1-lamp σ) p:=by
 obtain ⟨R,_,f,hs,hz⟩:=quo p (1-lamp σ) p
 have hf:Lit σ f:=
  ⟨by
   have:=(hz _).mpr (left_mem_pair dvd_rfl)
   rw [map_sub,map_one,sub_eq_zero] at this; exact this.symm,
   (hz _).mpr (right_mem_pair dvd_rfl),hs⟩
 obtain ⟨y,hy⟩:=hf.step (π:=p) (by simpa [Unram,CPlus.norm_p] using h) (f x)
 rw [map_natCast,hf.p,zero_dvd_iff,← map_sub,hz] at hy
 exact ⟨y,hy⟩
lemma Unram.scalar (h:Unram σ) (x:Twist (Ink p) K):
  ∃ y:Ink p,x*lamp σ=y•lamp σ:=by
 let N:=(Algebra.linearMap (Ink p) (Twist (Ink p) K)).range ⊔
  (Ideal.span {1-lamp σ}).restrictScalars (Ink p)
 have hN:⊤≤N:=by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
   (IsAdicComplete.le_jacobson_bot (Ideal.span {(p:Ink p)}))
  intro u _
  obtain ⟨y,hy⟩:=h.scalar_mod u
  obtain ⟨z,t,he⟩:=mem_pair.mp hy
  rw [sub_sub,sub_eq_iff_eq_add',← map_natCast (algebraMap (Ink p) (Twist (Ink p) K)),
   ← smul_eq] at he
  rw [he]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (show _∈LinearMap.range _ from ⟨y,rfl⟩)
   (show _∈(Ideal.span _).restrictScalars (Ink p) from
    Ideal.mem_span_singleton.mpr (dvd_mul_right ..)))
   (Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr dvd_rfl) trivial)
 obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩:=Submodule.mem_sup.mp (hN (show x∈_ from trivial))
 obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp hz
 exact ⟨y,by rw [add_mul,mul_right_comm _ z,sub_mul,one_mul,(light σ).idem.eq,sub_self,
  zero_mul,add_zero,smul_eq,Algebra.linearMap_apply]⟩
variable (σ)
lemma tone_exists (h:Unram σ):
  ∃ t:𝓞 K →+* Ink p, ∀ x,t x•lamp σ=inc _ x*lamp σ:=by
 choose f hf using fun x:𝓞 K => h.scalar (inc _ x)
 have hn:lamp σ≠0:=fun hh =>
  one_ne_zero ((light σ).lit.symm.trans (by rw [hh,map_zero]))
 have inj:=smul_left_injective (Ink p) hn
 exact ⟨{
  toFun:=f
  map_zero':=inj (by beta_reduce; rw [← hf,map_zero,zero_mul,zero_smul])
  map_one':=inj (by beta_reduce; rw [← hf,map_one,one_mul,one_smul])
  map_add':=fun x y => inj (by beta_reduce; rw [← hf,map_add,add_mul,hf,hf,add_smul])
  map_mul':=fun x y => inj (by
   beta_reduce; rw [← hf,map_mul,mul_assoc,hf y,mul_smul_comm,hf,smul_smul,mul_comm])
 },fun x => (hf x).symm⟩
def tone (h:Unram σ):𝓞 K →+* Ink p:=(tone_exists σ h).choose
variable {σ}
lemma tone_lamp (h:Unram σ) (x):tone σ h x•lamp σ=inc _ x*lamp σ:=
 (tone_exists σ h).choose_spec x
@[simp] lemma ghost_tone (h:Unram σ) (x:𝓞 K):
  Font.ghost 0 (tone σ h x)=σ x:=by
 have:=congrArg (eval 0 σ) (tone_lamp h x)
 rwa [eval_smul,map_mul,eval_inc,Algebra.algebraMap_self_apply,(light σ).lit,mul_one,mul_one] at this
lemma tone_unique (h:Unram σ) (t:𝓞 K →+* Ink p)
  (ht : ∀ x:𝓞 K, ‖σ x-Font.ghost 0 (t x)‖ < 1) (x:𝓞 K):
  t x=tone σ h x:=by
 let f:=Twist.lift (RingHom.id _) t
 have hh (y:Twist (Ink p) K) : ‖eval 0 σ y-Font.ghost 0 (f y)‖ < 1:=by
  induction y using induction with
  | zero => simp
  | add _ _ ih jh =>
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih jh)
  | simple a x =>
    rw [eval_smul,eval_inc,Algebra.algebraMap_self_apply,lift_smul,lift_inc,RingHom.id_apply,
     map_mul,← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)).trans_lt (ht x)
 have hu:IsUnit (f (lamp σ)):=
  (unit_iff_ghost _ 0).mpr (norm_one_of_close (by rw [(light σ).lit,norm_one]) (hh _))
 have he:=congrArg f (tone_lamp h x).symm
 rw [map_mul,lift_inc,lift_smul,RingHom.id_apply] at he
 exact hu.mul_right_cancel he
lemma phi_tone {τ:K →+* CPlus p} (h:Unram σ) (h':Unram τ) (k:ℕ)
  (hf : ∀ x:𝓞 K, ‖τ x-σ x^((p:ℕ)^k)‖ < 1) (x:𝓞 K):
  Font.phi k (tone σ h x)=tone τ h' x:=by
 refine tone_unique h' ((Font.phi k).toRingHom.comp _) (fun y => ?_) x
 change ‖τ y-Font.ghost 0 (Font.phi k (tone σ h y))‖ < 1
 obtain ⟨z,hz⟩:(p:Ink p)∣tone σ h y^((p:ℕ)^k)-Font.phi k (tone σ h y):=by
  rw [← Font.lead_zero,map_sub,map_pow,Font.lead_phi,Tilt.phi_nat,sub_self]
 replace hz:=congrArg (Font.ghost 0) hz
 rw [map_sub,map_pow,ghost_tone,map_mul,map_natCast] at hz
 rw [← sub_add_sub_cancel (τ y) (σ y^((p:ℕ)^k)),hz]
 apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
 refine max_lt (hf y) ?_
 rw [norm_mul,CPlus.norm_p]
 exact (mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (Font.norm_ghost_le ..)).trans_lt
  (inv_lt_one_of_one_lt₀ (p_one_lt p))
end Ink
namespace Twist
open Ink NumberField
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
 {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
 {σ τ:K →+* CPlus p} (h:Unram σ) (h':Unram τ)
def unscrew:Twist (Font p A) K →+* Font p A:=
 lift (RingHom.id _) ((algebraMap _ _).comp (tone σ h))
variable (x:Twist (Font p A) K)
lemma unscrew_inc (a:𝓞 K):
  unscrew h (inc (Font p A) a)=algebraMap _ _ (tone σ h a):=
 lift_inc ..
lemma unscrew_left (a:Font p A):
  unscrew h (algebraMap _ _ a)=a:=lift_left ..
lemma unscrew_smul (a:Font p A):
  unscrew h (a•x)=a*unscrew h x:=lift_smul ..
lemma unscrew_ink_smul (a:Ink p):
  unscrew h (a•x)=a•unscrew h x:=by
 rw [← algebraMap_smul (Font p A),unscrew_smul,← Algebra.smul_def]
def unscrewLinear:Twist (Font p A) K →ₗ[Ink p] Font p A where
 __:=unscrew h
 map_smul' _ _:=unscrew_ink_smul ..
lemma unscrew_linear {B:Type} [NormedCommRing B] [WNice B]
  [NormedAlgebra (CPlus p) B] [FontFrame p B] (f:Font p A →ₗ[Ink p] Font p B):
  unscrew h (mapLinear f x)=f (unscrew h x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple a x =>
   rw [mapLinear_simple,unscrew_smul,unscrew_inc,unscrew_smul,unscrew_inc,mul_comm a,
    ← Algebra.smul_def,mul_comm,← Algebra.smul_def,map_smul]
lemma ghost_unscrew:
  Font.ghost 0 (unscrew h x)=eval 0 σ x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple a x =>
   rw [unscrew_smul,unscrew_inc,map_mul,Font.ghost_algebraMap,ghost_tone,eval_smul,eval_inc]
lemma unscrew_lamp:
  unscrew h x•base (Font p A) (lamp σ)=x*base (Font p A) (lamp σ):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => rw [map_add,add_smul,ih,jh,add_mul]
 | simple a x =>
   rw [unscrew_smul,unscrew_inc,mul_smul,algebraMap_smul,← base_smul,tone_lamp,map_mul,
    base_inc,smul_mul_assoc]
lemma tag_compl_lamp (m:ℕ):Tag 0 σ m (1-lamp σ):=by
 have h1:Tag 0 σ 1 (1-lamp σ):=by rw [Tag.one_order,map_sub,map_one,(light σ).lit,sub_self]
 rcases eq_or_ne m 0 with rfl|hm
 · exact Tag.zero_order
 simpa only [one_mul,(light σ).idem.one_sub.pow_eq hm] using h1.pow m
lemma tag_unscrew (m:ℕ):
  Tag 0 σ m x ↔ algebraMap _ _ (xi p 0)^m∣unscrew h x:=by
 constructor
 · intro hx
   apply dvd_trans _ (map_dvd _ hx)
   rw [map_pow]
   apply pow_dvd_pow_of_dvd
   rw [algebraMap_xi_dvd,ghost_unscrew,eval_base,eval_beta,map_zero]
 · rintro ⟨y,hy⟩
   have hx:Tag 0 σ m (x*base _ (lamp σ)):=by
    rw [← unscrew_lamp h,hy,smul_eq,map_mul,map_pow,mul_assoc]
    apply Tag.mul_right
    rw [Tag]
    apply pow_dvd_pow_of_dvd
    rw [base_beta_dvd,eval_left,Font.ghost_algebraMap,ghost_xi,map_zero]
   simpa [mul_sub] using hx.add (((tag_compl_lamp m (σ:=σ)).base).mul_left x)
lemma unscrew_phi (i:ℤ)
  (hf : ∀ y,Font.phi i (tone σ h y)=tone τ h' y):
  unscrew h' (phi i x)=Font.phi i (unscrew h x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple a x =>
   rw [phi_smul,phi_inc,unscrew_smul,unscrew_inc,unscrew_smul,unscrew_inc,map_mul,
    Font.phi_algebraMap,hf]
variable {x} {m:ℕ}
lemma Tag.unscrew (hx:Tag 0 σ m x):
  algebraMap _ _ (xi p 0)^m∣Twist.unscrew h x:=(tag_unscrew ..).mp hx
lemma Tag.shift (i:ℤ)
  (hf : ∀ y,Font.phi i (tone σ h y)=tone τ h' y)
  (hx:Tag 0 σ m x):
  algebraMap _ _ (xi p (-i))^m∣Twist.unscrew h' (Twist.phi i x):=by
 have:=map_dvd (Font.phi i) (hx.unscrew h)
 rwa [map_pow,Font.phi_algebraMap,phi_xi,zero_sub,← unscrew_phi h h' _ _ hf] at this
lemma deep_eval {j:ℤ} (hj:j<0)
  (hx:algebraMap _ _ (xi p j)^m∣unscrew h x):
  Deep (m*Real.log p) (eval 0 σ x):=by
 obtain ⟨y,hy⟩:=hx
 rw [← ghost_unscrew h,hy,map_mul,map_pow,Font.ghost_algebraMap,← map_pow,
  ← Algebra.smul_def,Deep,norm_smul,norm_pow,norm_ghost_xi p hj,← mul_neg,Real.exp_nat_mul]
 exact mul_le_of_le_one_right (by positivity) (Font.norm_ghost_le ..)
end Twist
namespace Ink
open NumberField
variable {K:Type} [Field K] [NumberField K] {F:Type} [Field F] [NumberField F] [Places F]
 (v:FPlace F) (h:v.ramificationIdx ℚ=1)
open WithZero in
include h in
lemma embed_bound (x:F) (hx : ‖CPlus.embed v x‖ < 1):
  ‖CPlus.embed v x‖ ≤ (v.p:ℝ)⁻¹:=by
 have hv:=(v.below ℚ).toPrime.valuation_liesOver F v.toPrime (v.p:ℚ)
 rw [show v.toPrime.asIdeal.ramificationIdx (𝓞 ℚ)=1 from h,pow_one,
  map_natCast (algebraMap ℚ F),← v.val_algebraMap,v.below_rat,← FPlace.val_algebraMap,map_natCast] at hv
 have hp:=hv.symm.trans (LocalFld.val_padic_p v.p)
 rw [CPlus.norm_embed,← LocalFld.val_lt_one] at hx
 rw [CPlus.norm_embed,← v.abs_p,v.abs_apply,← LocalFld.val_le_val,hp]
 generalize LocalFld.val v.Completion _=y at hx ⊢
 rcases eq_or_ne y 0 with rfl|hy
 · exact zero_le
 rw [← exp_log hy, ← exp_zero,exp_lt_exp] at hx
 rw [← exp_log hy,exp_le_exp]; omega
include h in
lemma embed_comp (g:K →ₐ[ℚ] F):Unram ((CPlus.embed v).comp g.toRingHom):=
 fun _ hx => embed_bound v h _ hx
variable [IsGalois ℚ F]
lemma frob_embed_bound (y:𝓞 F):
  ‖CPlus.embed v ((v.frobOver ℚ) y)-(CPlus.embed v y)^(v.p:ℕ)‖ < 1:=by
 have hs:(v.frobOver ℚ)•y-y^(v.below ℚ).q∈v.asIdeal:=by
  rw [FPlace.q_eq,FPlace.asIdeal_below,Ideal.absNorm_apply]
  exact v.frobOver_spec ℚ y
 rw [← v.abs_lt_one_iff_mem,v.below_rat] at hs
 rw [← map_pow,← map_sub,CPlus.norm_embed]; exact hs
lemma phi_tone_embed {g g':K →ₐ[ℚ] F} (k:ℕ)
  (hg : ∀ x,(v.frobOver ℚ ^ k) (g x)=g' x) (x:𝓞 K):
  Font.phi k (tone _ (embed_comp v h g) x)=tone _ (embed_comp v h g') x:=by
 induction k generalizing g' with
 | zero =>
   rw [pow_zero] at hg
   have he:g=g':=AlgHom.ext hg
   simp [he]
 | succ k ih =>
   let g₁:=(v.frobOver ℚ ^ k).toAlgHom.comp g
   rw [Nat.cast_succ,add_comm,Font.phi_add,ih (g':=g₁) (fun _ => rfl)]
   refine phi_tone (embed_comp v h g₁) (embed_comp v h g') 1 (fun y => ?_) x
   rw [pow_one]
   change ‖CPlus.embed v (g' _)-_‖ < 1
   rw [← hg,pow_succ']
   exact frob_embed_bound v ⟨g₁ y,IsIntegral.map g₁ (show IsIntegral ℤ (y:K) from y.property)⟩
end Ink
end CurveBSD.BSD.H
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
lemma dgap_down (S:Subobject X):
  dgap S (d.down X)=size (S.push (d.π X)):=by
 rw [size_push_π,dgap_eq]
lemma dgap_sup_down (S T:Subobject X):
  dgap S (T⊔d.down X)=d.gap S T:=by
 rw [dgap_eq,gap_eq,sup_comm]
lemma gapLE_sup_down (S T:Subobject X) (r:ℝ):
  GapLE S (T⊔d.down X) r ↔ d.gap S T≤r:=by
 rw [gapLE_def,dgap_sup_down,liftCut_sup,liftCut_down]
 simp
lemma dgap_onSub [Bundle X] {S T:Subobject X} (h:liftCut S≤liftCut T):
  dgap (d.onSub S) (d.onSub T)=dgap S T:=by
 unfold dgap
 rw [← onSub_sup,subdeg_onSub,subdeg_onSub,
  ← size_liftCut,liftCut_sup,sup_eq_right.mpr h,size_liftCut]
 ring
lemma gapLE_onSub_iff [Bundle X] {S T:Subobject X} {r:ℝ}:
  GapLE (d.onSub S) (d.onSub T) r ↔ GapLE S T r:=by
 rw [gapLE_def,gapLE_def,liftCut_onSub,liftCut_onSub]
 exact and_congr_right fun h => by rw [d.dgap_onSub h]
lemma dgap_sub_self [Bundle X] (S:Subobject X):
  dgap S (d.onSub S)=mass (S:A.C)*d.cost:=by
 rw [dgap_of_le (onSub_le _ _),subdeg_onSub]
 ring
lemma gap_triangle (S T U:Subobject X):
  d.gap S U≤d.gap S T+d.gap T U:=
 dirDist_triangle ..
lemma gap_push_le (f:X ⟶ Y) (S T:Subobject X):
  d.gap (S.push f) (T.push f)≤d.gap S T:=by
 rw [gap, ← π_push_redMap, ← π_push_redMap]
 exact Torsion.dirDist_push_le ..
end Depth
end BSD.P2.H
end CurveBSD
end
end
namespace CurveBSD.BSD.P1
section
open Common ArtinRep MFunc
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
lemma signedOrder_eq (r:Irr Gal(K/ℚ)) (s:ℂ):
  signedOrder r s=(xi r.artin).ord s:=by
 classical
 unfold signedOrder
 split
 next hs =>
  have h1:s≠1:=by rintro rfl; simp [InStrip] at hs
  change (continuation r.artin.euler.L).ord s=_
  rw [finite_ord (xi_right _) hs.1]
  simp [h1]
 next hs => exact (xi_outside _ hs).symm
namespace Impl
lemma signedOrder_reflect (r:Irr Gal(K/ℚ)) (s:ℂ):
  signedOrder r (1-conj s)=signedOrder r s:=by
 rw [signedOrder_eq,signedOrder_eq]
 exact (xi_fe _).ord_reflect s
lemma signedOrder_star (r:Irr Gal(K/ℚ)) (s:ℂ):
  signedOrder (star r) s=signedOrder r (conj s):=by
 rw [signedOrder_eq,signedOrder_eq,xi_conj r.character_artin_star,ord_conjugate]
lemma signedOrder_summable (r:Irr Gal(K/ℚ)):
  Summable fun s => |(signedOrder r s:ℝ)| / (1 + |s.im|)^2:=by
 simp_rw [signedOrder_eq]
 exact (xi_had _).summable_abs
private lemma trivial (s:ℂ):signedOrder (K:=K) 1 s=(xi (triv ℚ)).ord s:=by
 rw [signedOrder_eq]
 refine congrArg (fun g:MFunc => g.ord s) ?_
 exact xi_eq (by simp)
private lemma nonneg (s:ℂ):0≤(xi (triv ℚ)).ord s:=by
 rw [← xi_coind_self]
 exact xi_triv_nonneg ℚ s
lemma signedOrder_one_nonneg (s:ℂ):
  0 ≤ signedOrder (K := K) 1 s := by
 rw [trivial]; exact nonneg s
lemma signedOrder_one_real (x:ℝ):
  signedOrder (K:=K) 1 x=0:=by
 rw [trivial]
 by_cases hx:InStrip (x:ℂ)
 · rw [Zeta.xi_triv,ord_zero]
   exact Zeta.Z_ne hx.1 hx.2
 exact xi_outside _ hx
lemma signedOrder_character
  {L:Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {r:Irr Gal(K/ℚ)} {r':Irr Gal(L/ℚ)}
  (h : ∀ g,r.artin.character g=r'.artin.character g):
  signedOrder r=signedOrder r':=by
 funext s; rw [signedOrder_eq,signedOrder_eq,xi_eq h]
end Impl
end
section
open Common
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
lemma signedOrder_reflect (r:Irr Gal(K/ℚ)) (s:ℂ):
  signedOrder r (1-conj s)=signedOrder r s:=by
 exact Impl.signedOrder_reflect r s
lemma signedOrder_star (r:Irr Gal(K/ℚ)) (s:ℂ):
  signedOrder (star r) s=signedOrder r (conj s):=by
 exact Impl.signedOrder_star r s
lemma signedOrder_summable (r:Irr Gal(K/ℚ)):
  Summable fun s => |(signedOrder r s:ℝ)| / (1 + |s.im|)^2:=by
 exact Impl.signedOrder_summable r
lemma signedOrder_one_nonneg (s:ℂ):
  0 ≤ signedOrder (K := K) 1 s := by
 exact Impl.signedOrder_one_nonneg s
lemma signedOrder_one_real (x:ℝ):
  signedOrder (K:=K) 1 x=0:=by
 exact Impl.signedOrder_one_real x
lemma mult_star (r:Irr Gal(K/ℚ)) (y:ℝ):
  mult (star r) y=mult r (-y):=by
 rw [mult,mult,signedOrder_star,conj_center]
end
end CurveBSD.BSD.P1
noncomputable section
namespace CurveBSD.BSD.P1
open Common
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
section
variable {G:Type} [Group G] [Finite G]
variable (r:Irr G) (f g:G → ℝ → ℝ)
def weilH (s:ℂ):ℂ:=
 (fourier r f s*(fourier r g (1-conj s))ᴴ).trace
lemma weilH_center (y:ℝ):weilH r f f (center y) =
  ↑(‖fourier r f (center y)‖ ^ 2:ℝ):=by
 simp only [weilH,conj_center,one_sub_center,neg_neg,trace_mul_conjTranspose]
lemma weilH_reflect (s:ℂ):weilH r f g (1-conj s)=conj (weilH r g f s):=by
 simp only [weilH,map_sub,map_one,starRingEnd_self_apply,sub_sub_cancel]
 rw [starRingEnd_apply (Matrix.trace _),
  ← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
lemma weilH_differentiable_of (hf:Differentiable ℂ (fourier r f))
  (hg:Differentiable ℂ (fourier r g)):
  Differentiable ℂ (weilH r f g):=by
 have h:Differentiable ℂ (fun s:ℂ => (fourier r g (1-conj s))ᴴ):=by
  have h':=hg.comp (differentiable_const (1:ℂ) |>.sub differentiable_id)
  intro s
  have hs:=(h' (star s)).star_star
  rw [star_star] at hs
  exact hs
 exact (Matrix.traceLinearMap _ ℂ ℂ).toContinuousLinearMap.differentiable.comp (hf.mul h)
lemma weilH_bound_of
  (hf : ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 →
   ‖fourier r f z‖ ≤ C/(1 + |z.im|))
  (hg : ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 →
   ‖fourier r g z‖ ≤ C/(1 + |z.im|)):
  ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 →
   ‖weilH r f g z‖ ≤ C/(1 + |z.im|)^2:=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 refine ⟨B*A,by positivity,fun z hz ↦ (norm_trace_mul_conjTranspose_le ..).trans ?_⟩
 rw [sq, ← div_mul_div_comm]
 refine mul_le_mul ?_ (hf z hz) (norm_nonneg _) (by positivity)
 simpa using hg (1-conj z) (by simp; constructor <;> linarith [hz.1,hz.2])
end
variable (r:Irr Gal(K/ℚ)) (f g:Gal(K/ℚ) → ℝ → ℝ)
def weilSum:ℂ := ∑' s:ℂ,(signedOrder r s:ℂ)*weilH r f g s
variable (K) in
def weil:ℝ:=(∑ r:Irr Gal(K/ℚ),weilSum r f f).re/2
lemma signedOrder_mul_summable {H:ℂ → ℂ}
  (hb : ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 →
   ‖H z‖ ≤ C/(1 + |z.im|)^2):
  Summable (fun z => (signedOrder r z:ℂ)*H z):=by
 obtain ⟨C,_,hb⟩:=hb
 refine ((signedOrder_summable r).mul_right C).of_norm_bounded (fun z ↦ ?_)
 by_cases hz:signedOrder r z=0
 · simp [hz]
 obtain ⟨h0,h1⟩:=inStrip_of_signedOrder_ne_zero hz
 rw [norm_mul,Complex.norm_intCast,div_mul_eq_mul_div,mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (hb z ⟨by linarith,by linarith⟩) (abs_nonneg _)
lemma weilSum_conj:weilSum r f g=conj (weilSum r g f):=by
 let e:=Function.Involutive.toPerm (fun s:ℂ => 1-conj s) (by intro s; simp)
 rw [weilSum,weilSum,Complex.conj_tsum, ← e.tsum_eq]
 refine tsum_congr fun s ↦ ?_
 rw [show e s=1-conj s from rfl,weilH_reflect,signedOrder_reflect,
  map_mul,map_intCast]
variable (K) in
lemma ofReal_weil:
  (weil K f:ℂ)=(∑ r:Irr Gal(K/ℚ),weilSum r f f)/2:=by
 rw [weil,Complex.ofReal_div,Complex.ofReal_ofNat]
 congr 1
 rw [← Complex.conj_eq_iff_re,map_sum]
 exact Finset.sum_congr rfl fun r _ ↦ (weilSum_conj r f f).symm
variable (K) in
lemma weil_of_location
  (hloc : ∀ (r:Irr Gal(K/ℚ)) (s:ℂ),signedOrder r s≠0 → s.re=1/2):
  weil K f=(∑ r:Irr Gal(K/ℚ), ∑' y:ℝ,(signedOrder r (center y):ℝ) *
   ‖fourier r f (center y)‖ ^ 2)/2:=by
 apply Complex.ofReal_injective
 rw [ofReal_weil,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum]
 congr 1
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 rw [weilSum,Complex.ofReal_tsum, ← center_injective.tsum_eq]
 · exact tsum_congr fun y ↦ by rw [weilH_center,Complex.ofReal_mul,Complex.ofReal_intCast]
 · intro s hs
   exact ⟨s.im,center_im_eq (hloc r s (fun h ↦ hs (by simp [h])))⟩
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.P1.Impl
open LogShift Common MeasureTheory Set
open scoped ComplexConjugate Real
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 (r:Irr Gal(K/ℚ)) {H:ℂ → ℂ}
lemma archLogDeriv_lower:
  ∃ C:ℝ,0<C ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (r:Irr Gal(K/ℚ)) (v:ℝ),
   r.d*(Real.log (2+|v|)/2-C)≤(archLogDeriv r (center v)).re:=by
 obtain ⟨C,hC,h⟩:=archLD_lower
 refine ⟨C,hC,fun K _ _ _ r v => le_trans ?_ (h ..)⟩
 rw [← Nat.cast_add,r.artin.dPlus_add_dMinus,r.dim_artin]
 exact le_add_of_nonneg_left (div_nonneg r.artin.logConductor_nonneg (by norm_num))
lemma integrable_archLogDeriv (hh:Differentiable ℂ H)
  (hb : ∃ C:ℝ,0<C ∧ ∀ z,z.re∈Icc (-1) 2 → ‖H z‖ ≤ C/(1+|z.im|)^2):
  Integrable (fun y => H (center y)*archLogDeriv r (center y)):=by
 exact int_center ⟨hh,hb⟩ (arch_mod ..)
variable [Places K]
private def idx:(FPlace ℚ×ℕ) ≃ (Nat.Primes×ℕ+):=
 (Equiv.refl _).prodCongr Equiv.pnatEquivNat.symm
private lemma primeTerm_idx (j:FPlace ℚ×ℕ):
  primeTerm r (idx j)=r.artin.euler.negDerivTerm j.1 j.2:=by
 obtain ⟨p,n⟩:=j
 funext s
 rw [primeTerm,Euler.negDerivTerm,Euler.q_cpow, ← Complex.exp_nat_mul,
  r.artin.euler_tr,r.expect_frobLaw_zpow]
 rw [zpow_natCast,Complex.ofReal_mul,Complex.ofReal_natCast,
  mul_comm (-s),mul_assoc _ _ (-s)]
 rfl
open scoped Classical in
lemma signedOrder_formula (hh:Differentiable ℂ H)
  (hs : ∀ z,H (1-conj z)=conj (H z))
  (hb : ∃ C:ℝ,0<C ∧ ∀ z,z.re∈Icc (-1) 2 → ‖H z‖ ≤ C/(1+|z.im|)^2):
  HasSum (fun j => (∫ y,H (center y)*primeTerm r j (center y)).re/π)
   ((if r=1 then (H 0+H 1).re else 0) +
    (∫ y,H (center y)*archLogDeriv r (center y)).re/π -
    (∑' s,(signedOrder r s:ℂ)*H s).re):=by
 let e (i:Irr Gal(K/ℚ)):=Classical.choice (Precount.exists_expression i.artin)
 have hl:=MFunc.Light.sum Finset.univ (fun i => Precount.light (e i))
 have hm:(xi r.artin/MFunc.poleFactor r.artin.invDim).mass ≤ ∑ i,Precount.budget (e i):=by
  refine (Precount.mass_le (e r)).trans ?_
  exact Finset.single_le_sum (f:=fun i => Precount.budget (e i))
   (fun _ _ _ => Nat.zero_le _) (Finset.mem_univ r)
 have he:=explicit _ _ _ _ (xi_had r.artin) (xi_fe _) r.artin.euler_good
  (fun _ hs => MFunc.right_ld r.artin.euler_good (xi_right _) hs)
  (Precount.bound _) hl hm ⟨hh,hb⟩ hs
 have hc:(r.artin.invDim:ℝ)*(H 0+H 1).re =
   if r=1 then (H 0+H 1).re else 0:=by
  rw [r.invDim_artin]; split <;> simp
 rw [hc] at he
 apply idx.hasSum_iff.mp
 simp_rw [Function.comp_def,primeTerm_idx,signedOrder_eq]
 exact he
end Impl
section
open Common MeasureTheory Set
open scoped ComplexConjugate Real
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 (r:Irr Gal(K/ℚ)) {H:ℂ → ℂ}
lemma archLogDeriv_lower:
  ∃ C:ℝ,0<C ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (r:Irr Gal(K/ℚ)) (v:ℝ),
   r.d*(Real.log (2+|v|)/2-C)≤(archLogDeriv r (center v)).re:=by
 exact Impl.archLogDeriv_lower
lemma integrable_archLogDeriv (hh:Differentiable ℂ H)
  (hb : ∃ C:ℝ,0<C ∧ ∀ z,z.re∈Icc (-1) 2 → ‖H z‖ ≤ C/(1+|z.im|)^2):
  Integrable (fun y => H (center y)*archLogDeriv r (center y)):=by
 exact Impl.integrable_archLogDeriv r hh hb
variable [Places K]
open scoped Classical in
lemma signedOrder_formula (hh:Differentiable ℂ H)
  (hs : ∀ z,H (1-conj z)=conj (H z))
  (hb : ∃ C:ℝ,0<C ∧ ∀ z,z.re∈Icc (-1) 2 → ‖H z‖ ≤ C/(1+|z.im|)^2):
  HasSum (fun j => (∫ y,H (center y)*primeTerm r j (center y)).re/π)
   ((if r=1 then (H 0+H 1).re else 0) +
    (∫ y,H (center y)*archLogDeriv r (center y)).re/π -
    (∑' s,(signedOrder r s:ℂ)*H s).re):=by
 exact Impl.signedOrder_formula r hh hs hb
end
end CurveBSD.BSD.P1
noncomputable section
namespace CurveBSD.BSD.P1
open Common MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius Real
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {f h:Gal(K/ℚ) → ℝ → ℝ}
variable (K) in
def yTerm (f:Gal(K/ℚ) → ℝ → ℝ):ℝ:=
 ∑ r:Irr Gal(K/ℚ),
  (∫ y, ‖fourier r f (center y)‖ ^ 2*(archLogDeriv r (center y)).re)/(2*π)
section
variable {G:Type} [Group G] [Finite G] (r:Irr G)
  (f h:G → ℝ → ℝ)
lemma weilH_shift (c:ℝ) (s:ℂ):
  weilH r (fun g x ↦ f g (x-c)) (fun g x ↦ h g (x-c)) s=weilH r f h s:=by
 rw [weilH,weilH,fourier_shift,fourier_shift,Matrix.conjTranspose_smul,
  Matrix.smul_mul,Matrix.mul_smul,smul_smul, ← starRingEnd_apply,
  ← Complex.exp_conj, ← Complex.exp_add]
 simp only [map_mul,map_sub,map_one,starRingEnd_self_apply,map_div₀,
  map_ofNat,Complex.conj_ofReal]
 rw [show (s-1/2)*(c:ℂ)+(1-s-1/2)*c=0 by ring,Complex.exp_zero,one_smul]
lemma weilH_star (s:ℂ):weilH (star r) f h (conj s)=conj (weilH r f h s):=by
 rw [weilH,weilH, ← fourier_pair_star,map_sub,map_one]
variable {f h}
lemma weilH_one (f:G → ℝ → ℝ) (a:ℝ):
  weilH 1 f f (a:ℂ)=mass f (a-1/2)*(mass f (1-a-1/2):ℂ):=by
 rw [weilH,fourier_one_eq_mass,Complex.conj_ofReal,
  show 1-(a:ℂ) = ↑(1-a:ℝ) by simp,fourier_one_eq_mass,
  Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,one_mul,
  Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one]
 simp
namespace BVTest
lemma differentiable_weilH (hf:BVTest f) (hh:BVTest h) (r:Irr G):
  Differentiable ℂ (weilH r f h):=
 weilH_differentiable_of _ _ _ (hf.differentiable_fourier _) (hh.differentiable_fourier _)
lemma weilH_bound (hf:BVTest f) (hh:BVTest h) (r:Irr G):
  ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 →
   ‖weilH r f h z‖ ≤ C/(1 + |z.im|)^2:=
 weilH_bound_of _ _ _ (hf.fourier_strip_bound ..) (hh.fourier_strip_bound ..)
end BVTest
end
variable (K) in
lemma weil_shift (f:Gal(K/ℚ) → ℝ → ℝ) (c:ℝ):
  weil K (fun g x ↦ f g (x-c))=weil K f:=by
 simp only [weil,weilSum,weilH_shift]
lemma weilSum_star (r:Irr Gal(K/ℚ)) (f h:Gal(K/ℚ) → ℝ → ℝ):
  weilSum (star r) f h=conj (weilSum r f h):=by
 rw [weilSum,weilSum,Complex.conj_tsum, ← Complex.conjAe.toEquiv.tsum_eq]
 exact tsum_congr fun s ↦ by simp [weilH_star,signedOrder_star]
variable (K) in
lemma sum_weilSum_swap (f h:Gal(K/ℚ) → ℝ → ℝ):
  (∑ r,weilSum r f h) = ∑ r,weilSum r h f:=by
 rw [← Equiv.sum_comp (star_involutive.toPerm _)]
 exact Finset.sum_congr rfl fun r _ ↦ (weilSum_star r ..).trans (weilSum_conj r ..).symm
namespace BVTest
lemma hasSum_weilSum (hf:BVTest f) (hh:BVTest h) (r:Irr Gal(K/ℚ)):
  HasSum (fun s ↦ (signedOrder r s:ℂ)*weilH r f h s) (weilSum r f h):=
 (signedOrder_mul_summable r (hf.weilH_bound hh r)).hasSum
lemma weilSum_add_left {k:Gal(K/ℚ) → ℝ → ℝ}
  (hf:BVTest f) (hh:BVTest h) (hk:BVTest k) (r:Irr Gal(K/ℚ)):
  weilSum r (f+h) k=weilSum r f k+weilSum r h k:=by
 refine HasSum.tsum_eq (HasSum.congr_fun ((hf.hasSum_weilSum hk r).add
  (hh.hasSum_weilSum hk r)) (fun s ↦ ?_))
 rw [weilH,hf.fourier_add hh,add_mul,Matrix.trace_add,mul_add]
 rfl
lemma weilSum_add_right {k:Gal(K/ℚ) → ℝ → ℝ}
  (hf:BVTest f) (hh:BVTest h) (hk:BVTest k) (r:Irr Gal(K/ℚ)):
  weilSum r f (h+k)=weilSum r f h+weilSum r f k:=by
 rw [weilSum_conj,hh.weilSum_add_left hk hf,map_add,
  ← weilSum_conj, ← weilSum_conj]
lemma weil_add (hf:BVTest f) (hh:BVTest h):
  (weil K (f+h):ℂ)=weil K f+weil K h + ∑ r,weilSum r f h:=by
 simp only [ofReal_weil,hf.weilSum_add_left hh (hf.add hh),
  hf.weilSum_add_right hf hh,hh.weilSum_add_right hf hh,Finset.sum_add_distrib]
 rw [sum_weilSum_swap K f h]
 ring
lemma integrable_arch (hf:BVTest f) (hh:BVTest h) (r:Irr Gal(K/ℚ)):
  Integrable (fun y ↦ weilH r f h (center y)*archLogDeriv r (center y)):=
 integrable_archLogDeriv r (hf.differentiable_weilH hh r) (hf.weilH_bound hh r)
lemma integrable_yTerm (hf:BVTest f) (r:Irr Gal(K/ℚ)):
  Integrable (fun y ↦ ‖fourier r f (center y)‖ ^ 2*(archLogDeriv r (center y)).re):=by
 apply (hf.integrable_arch hf r).re.congr
 refine ae_of_all _ fun y ↦ ?_
 simp only [RCLike.re_to_complex,weilH_center,Complex.re_ofReal_mul]
lemma re_integral_arch (hf:BVTest f) (r:Irr Gal(K/ℚ)):
  (∫ y,weilH r f f (center y)*archLogDeriv r (center y)).re =
   ∫ y, ‖fourier r f (center y)‖ ^ 2*(archLogDeriv r (center y)).re:=by
 refine (integral_re (hf.integrable_arch hf r)).symm.trans ?_
 simp only [RCLike.re_to_complex,weilH_center,Complex.re_ofReal_mul]
variable [Places K]
private lemma primeTerm_center (r:Irr Gal(K/ℚ)) (j:PrimeIndex) (y:ℝ):
  primeTerm r j (center y) =
   primeWeight j*(frobLaw K j.1 j.2).expect r.char *
    Complex.exp (-Complex.I*y*primeTime j):=by
 rw [primeWeight,Complex.ofReal_mul,Complex.ofReal_exp,primeTerm]
 change _*Complex.exp (-center y*(primeTime j))*_=_
 rw [show -center y*(primeTime j) =
  ↑(-primeTime j/2:ℝ) + -Complex.I*y*primeTime j by unfold center; push_cast; ring,
  Complex.exp_add]
 ring
lemma ofReal_pCorr (hf:BVTest f) (j:PrimeIndex):
  (pCorr K j f f:ℂ) = ∑ r,
   (∫ y,weilH r f f (center y)*primeTerm r j (center y))/(2*π):=by
 rw [pCorr,Complex.ofReal_mul,hf.corr_formula_diag (isCentral_frobLaw _ _ _),Finset.mul_sum]
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 rw [← mul_div_assoc, ← mul_assoc, ← integral_const_mul]
 congr 1
 exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [weilH_center,primeTerm_center]; ring)
lemma pCorr_formula (hf:BVTest f) (j:PrimeIndex):
  pCorr K j f f = ∑ r,
   (∫ y,weilH r f f (center y)*primeTerm r j (center y)).re/π/2:=by
 rw [← Complex.ofReal_re (pCorr ..),hf.ofReal_pCorr,Complex.re_sum]
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 rw [div_div, ← Complex.div_ofReal_re]
 simp [mul_comm (2:ℂ)]
lemma weil_eq (hf:BVTest f):
  weil K f=mass f (1/2)*mass f (-1/2)+yTerm K f-pTerm K f:=by
 classical
 suffices pTerm K f=mass f (1/2)*mass f (-1/2)+yTerm K f-weil K f by rw [this]; ring
 have h:=hasSum_sum fun r (_:r∈Finset.univ) ↦
  (signedOrder_formula r (hf.differentiable_weilH hf r)
   (weilH_reflect r f f) (hf.weilH_bound hf r)).div_const 2
 refine (hf.hasSum_pTerm.unique (h.congr_fun (hf.pCorr_formula))).trans ?_
 simp only [sub_div,add_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,yTerm]
 congr 1
 · congr 1
   · rw [← Finset.sum_div]
     simp only [Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
     have hz:=weilH_one f 0
     have ho:=weilH_one f 1
     norm_num at hz ho
     rw [hz,ho]
     norm_num
     ring
   · simp only [hf.re_integral_arch,div_div,mul_comm π]
 · rw [← Finset.sum_div,weil,Complex.re_sum]
   rfl
end BVTest
lemma BVTest.yTerm_mono (hf:BVTest f) (hh:BVTest h) {a b:ℝ}
  (hpt : ∀ (r:Irr Gal(K/ℚ)) (y:ℝ),
   ‖fourier r f (center y)‖ ^ 2*(a*r.d-(archLogDeriv r (center y)).re) ≤
    b*r.d * ‖fourier r h (center y)‖ ^ 2):
  a*l2Sq f-b*l2Sq h≤yTerm K f:=by
 rw [hf.plancherel,hh.plancherel,Finset.mul_sum,Finset.mul_sum,
  ← Finset.sum_sub_distrib]
 refine Finset.sum_le_sum (fun r _ ↦ ?_)
 have hi:=(hf.integrable_fourier_norm_sq r).const_mul (a*r.d)
 have hj:=(hh.integrable_fourier_norm_sq r).const_mul (b*r.d)
 rw [← mul_div_assoc, ← mul_div_assoc b, ← sub_div, ← mul_assoc a, ← mul_assoc b,
  ← integral_const_mul, ← integral_const_mul, ← integral_sub hi hj]
 exact div_le_div_of_nonneg_right
  (integral_mono (hi.sub hj) (hf.integrable_yTerm r) (by
   intro y
   dsimp only
   linarith [hpt r y])) (by positivity)
lemma yTerm_lower_low {a:ℝ} (ha:0≤a):
  ∃ C R:ℝ,0<C∧0<R ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (f h:Gal(K/ℚ) → ℝ → ℝ),BVTest f → BVTest h →
   ∀ b:ℝ,0≤b →
   (∀ (r:Irr Gal(K/ℚ)) (y:ℝ), |y| ≤ R →
    ‖fourier r f (center y)‖ ^ 2≤b * ‖fourier r h (center y)‖ ^ 2) →
   a*l2Sq f-C*b*l2Sq h≤yTerm K f:=by
 obtain ⟨C,hC,h⟩:=archLogDeriv_lower
 refine ⟨a+C,Real.exp (2*(a+C)),by positivity,by positivity, ?_⟩
 intro K _ _ _ f g hf hg b hb hbnd
 apply hf.yTerm_mono hg
 intro r y
 have hd:0≤(r.d:ℝ):=Nat.cast_nonneg _
 have hy:0≤Real.log (2 + |y|):=Real.log_nonneg (by linarith [abs_nonneg y])
 rcases le_total |y| (Real.exp (2*(a+C))) with hy' | hy'
 · rw [mul_comm _ (_-_)]
   have hy'':a*r.d-(archLogDeriv r (center y)).re≤(a+C)*r.d:=by
    linarith [h K r y,mul_nonneg hd hy]
   refine (mul_le_mul hy'' (hbnd r y hy') (sq_nonneg _) (by positivity)).trans_eq ?_
   ring
 · have hy'':2*(a+C)≤Real.log (2 + |y|):=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
   exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (by linarith [h K r y,mul_le_mul_of_nonneg_left hy'' hd])) (by positivity)
lemma yTerm_lower:
  ∃ C:ℝ,0<C ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (f:Gal(K/ℚ) → ℝ → ℝ),BVTest f → -C*l2Sq f≤yTerm K f:=by
 obtain ⟨C,_,hC,_,h⟩:=yTerm_lower_low (le_refl 0)
 refine ⟨C,hC,?_⟩
 intro K _ _ _ f hf
 simpa using h K f f hf hf 1 zero_le_one (by simp)
end CurveBSD.BSD.P1
section
open Filter
namespace CurveBSD.BSD.P1
open Common Filter Set MeasureTheory
open scoped Topology Real Matrix Matrix.Norms.Frobenius ComplexConjugate
section
variable {G:Type} [Finite G] {f:G → ℝ → ℝ}
omit [Finite G] in
lemma BVTest.shift_right (hf:BVTest f) (t:ℝ):
  BVTest (fun g x ↦ f g (x-t)):=by
 simpa only [sub_eq_add_neg] using hf.comp_add (-t)
lemma mass_shift_right (f:G → ℝ → ℝ) (t a:ℝ):
  mass (fun g x ↦ f g (x-t)) a=Real.exp (a*t)*mass f a:=by
 let:=Fintype.ofFinite G
 rw [mass_def,mass_def,mul_left_comm _ (Nat.card G:ℝ)⁻¹]
 congr 1
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun g _ ↦ ?_
 rw [← integral_add_right_eq_self _ t, ← integral_const_mul]
 simp only [add_sub_cancel_right, ← mul_assoc, ← Real.exp_add,mul_add,add_comm (a*t)]
variable [Group G] (r:Irr G) (f h:G → ℝ → ℝ)
lemma weilH_shift_first (t:ℝ) (s:ℂ):
  weilH r (fun g x ↦ f g (x-t)) h s =
   Complex.exp ((s-1/2)*t)*weilH r f h s:=by
 rw [weilH,weilH,fourier_shift,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
end
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {f h:Gal(K/ℚ) → ℝ → ℝ}
variable (K) in
def yPair (f h:Gal(K/ℚ) → ℝ → ℝ):ℝ:=
 ∑ r:Irr Gal(K/ℚ),
  (∫ y,weilH r h f (center y)*archLogDeriv r (center y)).re/(2*π)
lemma tendsto_yPair_right (f h:Gal(K/ℚ) → ℝ → ℝ):
  Tendsto (fun t ↦ yPair K f (fun g x ↦ h g (x-t))) (cocompact ℝ) (𝓝 0):=by
 unfold yPair
 rw [← Finset.sum_const_zero (s:=(Finset.univ:Finset (Irr Gal(K/ℚ))))]
 refine tendsto_finsetSum _ fun r _ ↦ ?_
 have lim:=((Complex.continuous_re.tendsto _).comp (tendsto_laplace_cocompact
  (fun y ↦ weilH r h f (center y)*archLogDeriv r (center y)))).div_const (2*π)
 simp only [Complex.zero_re,zero_div] at lim
 apply lim.congr
 intro t
 have he (y:ℝ):(center y-1/2)*t=Complex.I*t*y:=by
  unfold center; ring
 simp only [Function.comp_apply,laplace,weilH_shift_first,he,mul_assoc]
lemma tendsto_yPair_left (f h:Gal(K/ℚ) → ℝ → ℝ):
  Tendsto (fun t ↦ yPair K (fun g x ↦ f g (x-t)) h) (cocompact ℝ) (𝓝 0):=by
 refine ((tendsto_yPair_right f h).comp (show Tendsto Neg.neg _ _ from
  (Homeomorph.neg ℝ).map_cocompact.le)).congr fun t ↦ ?_
 have e (r:Irr Gal(K/ℚ)) (s:ℂ):
   weilH r h (fun g x ↦ f g (x-t)) s =
   weilH r (fun g x ↦ h g (x - -t)) f s:=by
  rw [← weilH_shift _ _ _ (-t)]
  simp
 simp only [Function.comp_apply,yPair,e]
namespace BVTest
lemma yTerm_add (hf:BVTest f) (hh:BVTest h):
  yTerm K (f+h)=yTerm K f+yTerm K h+yPair K f h+yPair K h f:=by
 simp only [yTerm,yPair, ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 have i₁:=hf.integrable_arch hf r
 have i₂:=hh.integrable_arch hh r
 have i₃:=hh.integrable_arch hf r
 have i₄:=hf.integrable_arch hh r
 rw [← (hf.add hh).re_integral_arch, ← hf.re_integral_arch, ← hh.re_integral_arch]
 simp only [← add_div, ← Complex.add_re]
 rw [← integral_add' i₁ i₂, ← integral_add' (i₁.add i₂) i₃,
  ← integral_add' ((i₁.add i₂).add i₃) i₄]
 congr 2
 refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
 simp only [Pi.add_apply,weilH,hf.fourier_add hh,Matrix.conjTranspose_add,add_mul,mul_add,Matrix.trace_add]
 ring
lemma mixed_formula [Places K] (hf:BVTest f) (hh:BVTest h):
  weil K (f+h)-weil K f-weil K h =
   mass f (1/2)*mass h (-1/2)+mass h (1/2)*mass f (-1/2)
    + yPair K f h+yPair K h f-pSum K univ f h-pSum K univ h f:=by
 rw [(hf.add hh).weil_eq,hf.weil_eq,hh.weil_eq,hf.mass_add hh,hf.mass_add hh,
  hf.yTerm_add hh]
 simp only [pTerm, ← pSum_univ,hf.pSum_add_left hh (hf.add hh),
  hf.pSum_add_right hf hh,hh.pSum_add_right hf hh]
 ring
private lemma tendsto_weilSum (hf:BVTest f) (hh:BVTest h) (r:Irr Gal(K/ℚ)):
  Tendsto (fun t ↦ (Real.exp (-t/2):ℂ) *
   weilSum r (fun g x ↦ h g (x-t)) f) atTop (𝓝 0):=by
 let z:=fun s ↦ (signedOrder r s:ℂ)*weilH r h f s
 have hs:Summable z:=(hh.hasSum_weilSum hf r).summable
 suffices lim:Tendsto (fun t:ℝ ↦ ∑' s:ℂ,Complex.exp ((s-1)*t)*z s)
   atTop (𝓝 0) by
  apply lim.congr
  intro t
  rw [weilSum, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [weilH_shift_first,Complex.ofReal_exp,
   show (s-1)*t = ↑(-t/2:ℝ)+(s-1/2)*t by push_cast; ring,Complex.exp_add]
  dsimp only [z]
  ring
 rw [← tsum_zero (α:=ℂ) (β:=ℂ)]
 apply tendsto_tsum_of_dominated_convergence hs.norm
 · intro s
   by_cases hs:signedOrder r s=0
   · simp [z,hs]
   rw [← zero_mul (z s)]
   refine Tendsto.mul_const _ (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
   simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.sub_re,Complex.one_re]
   exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (sub_neg.mpr (inStrip_of_signedOrder_ne_zero hs).2))
 · filter_upwards [eventually_ge_atTop 0] with t ht s
   by_cases hs:signedOrder r s=0
   · simp [z,hs]
   rw [norm_mul,Complex.norm_exp]
   apply mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
   simpa using mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (inStrip_of_signedOrder_ne_zero hs).2.le) ht
private lemma tendsto_mixed_weil (hf:BVTest f) (hh:BVTest h):
  Tendsto (fun t ↦
   let h':=fun g x ↦ h g (x-t)
   Real.exp (-t/2)*(weil K (f+h')-weil K f-weil K h'))
   atTop (𝓝 0):=by
 have lim:=tendsto_finsetSum Finset.univ (fun r _ ↦ hf.tendsto_weilSum hh r)
 rw [Finset.sum_const_zero] at lim
 rw [Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff,Complex.ofReal_zero]
 refine lim.congr fun t ↦ ?_
 simp only [Function.comp_apply, ← Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_sub]
 rw [hf.weil_add (hh.shift_right t),sum_weilSum_swap K f]
 ring
variable [Places K]
lemma tendsto_scaled_pSum (hf:BVTest f) (hh:BVTest h):
  Tendsto (fun t ↦ Real.exp (-t/2)*pSum K univ f (fun g x ↦ h g (x-t)))
   atTop (𝓝 (mass f (-1/2)*mass h (1/2))):=by
 have l:Tendsto (fun t ↦ Real.exp (-t/2)) atTop (𝓝 0):=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
 have main:=((l.mul (
  ((l.mul_const (mass f (1/2)*mass h (-1/2))).add
   ((tendsto_yPair_right f h).mono_left atTop_le_cocompact)).add
   ((tendsto_yPair_left h f).mono_left atTop_le_cocompact))).sub
   (hf.tendsto_mixed_weil hh)).add_const (mass f (-1/2)*mass h (1/2))
 rw [zero_mul,sub_self,zero_add] at main
 obtain ⟨R,hR⟩:=hh.corr_eq_zero_outside hf
 apply main.congr'
 filter_upwards [eventually_ge_atTop R] with t ht
 have hz:pSum K univ (fun g x ↦ h g (x-t)) f=0:=by
  rw [pSum_univ]
  rw [← tsum_zero (α:=ℝ) (β:=PrimeIndex)]
  refine tsum_congr fun j ↦ ?_
  rw [pCorr,corr_shift_left,hR,mul_zero]
  exact lt_of_lt_of_le (by linarith [primeTime_pos j]) (le_abs_self _)
 dsimp only
 rw [hf.mixed_formula (hh.shift_right t),hz,mass_shift_right,mass_shift_right]
 have he:Real.exp (-t/2)*Real.exp (1/2*t)=1:=by
  rw [← Real.exp_add,show -t/2+1/2*t=0 by ring,Real.exp_zero]
 rw [show -1/2*t = -t/2 by ring]
 linear_combination-mass f (-1/2)*mass h (1/2)*he
end BVTest
def firstPrimes (S:Set Nat.Primes):Set PrimeIndex:=
 {j | j.2=1∧j.1∈S}
private lemma summable_scaled_compl {S:Set Nat.Primes} (hS:S∈cofinite):
  Summable (fun j : ↥(firstPrimes S)ᶜ ↦
   Real.exp (-primeTime j/2)*primeWeight j):=by
 let T:Set PrimeIndex:={j | 3≤(j.2:ℕ)∨j.1∉S}
 have hT:=summable_primeWeight_of_finite (S:=T) (p:=Sᶜ) hS
  (fun _ hj h ↦ Or.resolve_left hj (not_le_of_gt h))
 let e (j : ↥(firstPrimes S)ᶜ):T:=
  ⟨(j.val.1,j.val.2+j.val.2),by
   by_cases hj:j.val.2=1
   · exact .inr fun h ↦ j.prop ⟨hj,h⟩
   · left
     have:(j.val.2:ℕ)≠1:=fun h ↦ hj (Subtype.ext h)
     have:=j.val.2.pos
     show 3≤(j.val.2:ℕ)+(j.val.2:ℕ)
     omega⟩
 have inj:Function.Injective e:=by
  intro j k eq
  have h₁:=congrArg (fun t:T ↦ t.val.1) eq
  have h₂:=congrArg (fun t:T ↦ (t.val.2:ℕ)) eq
  change (j.val.2:ℕ)+j.val.2=(k.val.2:ℕ)+k.val.2 at h₂
  have h:(j.val.2:ℕ)=k.val.2:=by omega
  exact Subtype.ext (Prod.ext h₁ (Subtype.ext h))
 refine (hT.comp_injective inj).congr fun j ↦ ?_
 simp only [Function.comp_apply,primeWeight,primeTime,e,PNat.add_coe,Nat.cast_add]
 rw [mul_left_comm (Real.exp _), ← Real.exp_add]
 ring_nf
variable [Places K]
private lemma tendsto_scaled_compl (hf:BVTest f) (hh:BVTest h)
  {S:Set Nat.Primes} (hS:S∈cofinite):
  Tendsto (fun t ↦ Real.exp (-t/2)*pSum K (firstPrimes S)ᶜ f
   (fun g x ↦ h g (x-t))) atTop (𝓝 0):=by
 obtain ⟨R,hR⟩:=hf.corr_eq_zero_outside hh
 let B:=(l2Sq f+l2Sq h)/2
 have hB:0≤B:=div_nonneg (add_nonneg (l2Sq_nonneg _) (l2Sq_nonneg _)) (by norm_num)
 rw [← tsum_zero (α:=ℝ) (β := ↥(firstPrimes S)ᶜ)]
 simp only [pSum,pCorr, ← tsum_mul_left,corr_shift_right]
 apply tendsto_tsum_of_dominated_convergence
  (((summable_scaled_compl hS).mul_left (Real.exp (R/2))).mul_right B)
 · intro j
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_gt_atTop (primeTime j+R)] with t ht
   rw [hR,mul_zero,mul_zero]
   exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
 · filter_upwards with t j
   have hj:=primeWeight_pos j.val
   rw [← mul_assoc (Real.exp (R/2)), ← Real.exp_add, ← mul_assoc]
   by_cases ht:R < |primeTime j-t|
   · rw [hR _ _ ht,mul_zero,norm_zero]
     positivity
   rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos (Real.exp_pos _) hj)]
   gcongr
   · linarith [(abs_le.mp (not_lt.mp ht)).2]
   · exact hf.abs_corr_le hh _ _
lemma BVTest.tendsto_firstPrimes (hf:BVTest f) (hh:BVTest h)
  {S:Set Nat.Primes} (hS:S∈cofinite):
  Tendsto (fun t ↦ Real.exp (-t/2)*pSum K (firstPrimes S) f
   (fun g x ↦ h g (x-t))) atTop (𝓝 (mass f (-1/2)*mass h (1/2))):=by
 have lim:=(hf.tendsto_scaled_pSum hh).sub (tendsto_scaled_compl hf hh hS)
 rw [sub_zero] at lim
 refine lim.congr fun t ↦ ?_
 rw [pSum_univ, ← hf.pSum_add_compl (hh.shift_right t) (firstPrimes S),mul_add,add_sub_cancel_right]
end CurveBSD.BSD.P1
end
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.P1
open CurveBSD
open Common Filter Set
open scoped Topology
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma place_above {p:Nat.Primes} (v:AbovePrime K p):v.val.p=p:=by
 rw [← v.val.p_below ℚ,v.prop]
 rfl
def degWeight (v:FPlace K):ℝ:=v.localDegree/(Module.finrank ℚ K:ℝ)
lemma degWeight_pos (v:FPlace K):0<degWeight v:=by
 have:=v.localDegree_pos
 have:0<Module.finrank ℚ K:=Module.finrank_pos
 unfold degWeight
 positivity
variable (K) in
lemma finite_places_above {S:Set Nat.Primes} (hS:S.Finite):
  {v:FPlace K | v.p∈S}.Finite:=by
 apply (hS.biUnion fun p _ ↦ finite_range fun v:AbovePrime K p ↦ v.val).subset
 intro v hv
 exact mem_biUnion hv (mem_range.mpr ⟨⟨v,v.below_rat⟩,rfl⟩)
variable (K) in
lemma Cheb.finite_place_log_le (b:ℝ):{v:FPlace K | Real.log v.p≤b}.Finite:=
 finite_places_above K (finite_log_prime_le b)
lemma tsum_places {f:FPlace K → ℝ} (hf:Summable f):
  (∑' v,f v) = ∑' p:Nat.Primes, ∑ v:AbovePrime K p,f v:=by
 let e:(Σ p,AbovePrime K p) ≃ FPlace K:=Equiv.ofBijective (fun v ↦ v.2.val) (by
  constructor
  · rintro ⟨p,v⟩ ⟨q,w⟩ h
    change v.val=w.val at h
    have:p=q:=by rw [← place_above v, ← place_above w,h]
    subst q
    rw [Subtype.ext h]
  · intro v
    exact ⟨⟨v.p,v,v.below_rat⟩,rfl⟩)
 rw [← e.tsum_eq f]
 refine (e.summable_iff.mpr hf).tsum_sigma.trans ?_
 exact tsum_congr fun p ↦ tsum_fintype _
variable (K) in
lemma unram_places : ∀ᶠ v:FPlace K in cofinite,v.ramificationIdx ℚ=1:=by
 let d:=NumberField.discr K
 have hd:0<d.natAbs:=Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
 have hs:{p:Nat.Primes | (p:ℕ)≤d.natAbs}.Finite:=
  (finite_Iic d.natAbs).preimage Subtype.val_injective.injOn
 filter_upwards [(finite_places_above K hs).compl_mem_cofinite] with v hv
 refine v.ramificationIdx_eq_one_of_not_dvd_discr fun h ↦ hv (Nat.le_of_dvd hd ?_)
 simpa using Int.natAbs_dvd_natAbs.mpr h
variable [IsGalois ℚ K]
lemma frobDist_unram (v:FPlace K) (h:v.ramificationIdx ℚ=1) (j:ℤ):
  v.frobDist ℚ j=Law.point (v.frobOver ℚ ^ j):=by
 classical
 have hv:=Subgroup.card_eq_one.mp ((v.card_inertiaOver ℚ).trans h)
 apply Law.ext; intro g
 simp [FPlace.frobDist,hv,Law.coset_apply,Law.point_apply,inv_mul_eq_one,eq_comm (a:=g)]
lemma degWeight_above {p:Nat.Primes} (v:AbovePrime K p):
  degWeight v.val=(Nat.card (AbovePrime K p):ℝ)⁻¹:=by
 have h (w:AbovePrime K p):w.val.relDegree ℚ=v.val.localDegree:=by
  obtain ⟨σ,e⟩:=FPlace.exists_smul_eq (v.prop.trans w.prop.symm)
  rw [← e,FPlace.relDegree_smul,FPlace.relDegree_rat]
 rw [degWeight, ← (ratPlace p).sum_relDegree K,
  Finset.sum_congr rfl (fun w _ ↦ h w),Finset.sum_const,Finset.card_univ,smul_eq_mul,
  Nat.cast_mul, ← div_div,Nat.card_eq_fintype_card]
 have hv:0<(v.val.localDegree:ℝ):=by exact_mod_cast v.val.localDegree_pos
 field_simp
lemma frobLaw_places (p:Nat.Primes) (j:ℤ) (F:Gal(K/ℚ) → ℝ):
  (frobLaw K p j).expect F = ∑ v:AbovePrime K p,
   degWeight v.val*(v.val.frobDist ℚ j).expect F:=by
 simp only [degWeight_above,expect_frobLaw,smul_eq_mul,Finset.mul_sum]
variable {f h:Gal(K/ℚ) → ℝ → ℝ}
namespace Cheb
def term (f h:Gal(K/ℚ) → ℝ → ℝ) (t:ℝ) (v:FPlace K)
  (L:Law Gal(K/ℚ)):ℝ:=
 primeWeight (v.p,1)*(degWeight v*corr L f h (Real.log v.p-t))
omit [IsGalois ℚ K] in
lemma summable_term (hf:BVTest f) (hh:BVTest h) (t:ℝ)
  (L:FPlace K → Law Gal(K/ℚ)):Summable (fun v ↦ term f h t v (L v)):=by
 obtain ⟨R,hR⟩:=hf.corr_eq_zero_outside hh
 apply summable_of_hasFiniteSupport
 apply (finite_place_log_le K (R+t)).subset
 intro v hv
 change Real.log v.p≤R+t
 refine le_of_not_gt fun he ↦ hv ?_
 change term f h t v (L v)=0
 rw [term,hR,mul_zero,mul_zero]
 exact lt_of_lt_of_le (by linarith) (le_abs_self _)
lemma pSum_term (hf:BVTest f) (hh:BVTest h) (t:ℝ):
  pSum K (firstPrimes univ) f (fun g x ↦ h g (x-t)) =
   ∑' v:FPlace K,term f h t v (v.frobDist ℚ 1):=by
 let e:Nat.Primes ≃ firstPrimes univ:=
  ⟨fun p ↦ ⟨(p,1),rfl,trivial⟩,fun j ↦ j.val.1,fun _ ↦ rfl,
   fun j ↦ Subtype.ext (Prod.ext rfl j.prop.1.symm)⟩
 rw [pSum, ← e.tsum_eq,tsum_places (summable_term hf hh t (fun v ↦ v.frobDist ℚ 1))]
 refine tsum_congr fun p ↦ ?_
 change pCorr K (p,1) _ _=_
 rw [pCorr,corr_shift_right,corr,frobLaw_places,Finset.mul_sum]
 simp [term,corr,place_above,primeTime]
lemma tendsto_place (hf:BVTest f) (hh:BVTest h) {S:Set (FPlace K)} (hS:S∈cofinite):
  Tendsto (fun t ↦ Real.exp (-t/2) *
   ∑' v,S.indicator (fun u ↦ term f h t u (Law.point (u.frobOver ℚ))) v)
   atTop (𝓝 (mass f (-1/2)*mass h (1/2))):=by
 let T:={v:FPlace K | v.ramificationIdx ℚ=1}∩S
 have hT:Tᶜ.Finite:=(show T∈cofinite from inter_mem (unram_places K) hS)
 obtain ⟨R,hR⟩:=hf.corr_eq_zero_outside hh
 have ev : ∀ᶠ t in atTop, ∀ v∈Tᶜ,Real.log v.p+R<t:=
  hT.eventually_all.mpr fun _ _ ↦ eventually_gt_atTop _
 apply (hf.tendsto_firstPrimes hh univ_mem).congr'
 filter_upwards [ev] with t ht
 rw [pSum_term hf hh]
 congr 1
 refine tsum_congr fun v ↦ ?_
 by_cases hv:v∈T
 · rw [indicator_of_mem hv.2,frobDist_unram v hv.1,zpow_one]
 · have hz (L):term f h t v L=0:=by
    rw [term,hR,mul_zero,mul_zero]
    exact lt_of_lt_of_le (by linarith [ht v hv]) (neg_le_abs _)
   simp [Set.indicator,hz]
open MeasureTheory
section
variable {G:Type}
open Classical in
def box (g:G) (c a b:ℝ) (k:G):ℝ → ℝ:=
 if k=g then (Ioo a b).indicator (fun x ↦ Real.exp (c*x)) else 0
lemma box_BV (g:G) (c a b:ℝ):BVTest (box g c a b):=by
 classical
 let f (k:G):=(Ioo a b).indicator (fun _ ↦ if k=g then (1:ℝ) else 0)
 have hf:BVTest f:=
  ⟨fun _ ↦ HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_indicator_subset.trans Ioo_subset_Icc_self),
   fun _ ↦ .indicator_const inferInstance _⟩
 convert! hf.exp_mul c using 1
 ext k x
 simp only [box,f,apply_ite (fun f:ℝ → ℝ ↦ f x),indicator]
 split_ifs <;> simp
lemma mass_box [Finite G] {a b:ℝ} (hab:a≤b) (g:G) (c s:ℝ):
  mass (box g c a b) s =
   (Nat.card G:ℝ)⁻¹ * ∫ x in a..b,Real.exp ((s+c)*x):=by
 let:=Fintype.ofFinite G
 rw [mass_def,Finset.sum_eq_single g,intervalIntegral.integral_of_le hab,
  integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
 · congr 1
   refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
   simp only [box,indicator, ↓reduceIte]
   split_ifs <;> simp [← Real.exp_add,add_mul]
 · intro k _ h
   simp [box,h]
 · simp
def tent (d l r a b y:ℝ):=
 ∫ x in Ioo l r,(Ioo a b).indicator (fun z ↦ Real.exp (d*(z-y))) (x+y)
open Classical in
lemma corr_box [Group G] [Finite G] (g k:G) (d l r a b y:ℝ):
  corr (Law.point k) (box 1 (1/2) l r) (box g (d-1/2) a b) y =
   if k=g then
    (Nat.card G:ℝ)⁻¹*(Real.exp ((d-1/2)*y)*tent d l r a b y)
   else 0:=by
 let:=Fintype.ofFinite G
 rw [corr_def,Law.expect_point,Finset.sum_eq_single (1:G),mul_one]
 · by_cases h:k=g
   · subst k
     rw [ite_eq_left rfl,tent, ← integral_indicator measurableSet_Ioo]
     congr 1
     rw [← integral_const_mul]
     refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
     simp only [box, ↓reduceIte,indicator]
     split_ifs <;> try simp only [mul_zero,zero_mul]
     rw [← Real.exp_add, ← Real.exp_add]
     congr 1
     ring
   · simp [box,h]
 · intro k' _ h
   simp [box,h]
 · simp
end
def toll (S:Set (FPlace K)) (g:Gal(K/ℚ)) (d t:ℝ) (v:FPlace K):ℝ:=
 {u∈S | u.frobOver ℚ=g}.indicator
  (fun u ↦ degWeight u*Real.log u.p*Real.exp (-Real.log u.p+d*(Real.log u.p-t))) v
lemma toll_nonneg (S:Set (FPlace K)) (g:Gal(K/ℚ)) (d t:ℝ) (v:FPlace K):
  0≤toll S g d t v:=
 indicator_nonneg (fun u _ ↦ mul_nonneg
  (mul_pos (degWeight_pos u) (log_prime_pos _)).le (Real.exp_pos _).le) _
def run (S:Set (FPlace K)) (g:Gal(K/ℚ)) (d:ℝ) (F:ℝ → ℝ) (t:ℝ):ℝ:=
 ∑' v,toll S g d t v*F (Real.log v.p-t)
def smooth (d l r a b y:ℝ):=tent d l r a b y/(r-l)
lemma tendsto_smooth {S:Set (FPlace K)} (hS:S∈cofinite)
  (g:Gal(K/ℚ)) (d:ℝ) {l r a b:ℝ} (hl:l<r) (hab:a≤b):
  Tendsto (run S g d (smooth d l r a b))
   atTop (𝓝 ((∫ x in a..b,Real.exp (d*x))/Module.finrank ℚ K)):=by
 classical
 have hcard:=IsGalois.card_aut_eq_finrank ℚ K
 have hc:0<(Module.finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
 have hp:=sub_pos.mpr hl
 have H:=(tendsto_place (box_BV 1 (1/2) l r) (box_BV g (d-1/2) a b) hS).const_mul
  ((Module.finrank ℚ K:ℝ)/(r-l))
 rw [mass_box hl.le,mass_box hab,hcard,
  show (-1/2:ℝ)+1/2=0 by ring,show 1/2+(d-1/2)=d by ring] at H
 simp only [zero_mul,Real.exp_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one] at H
 have he (I:ℝ):(Module.finrank ℚ K:ℝ)/(r-l) *
   ((Module.finrank ℚ K:ℝ)⁻¹*(r-l)*((Module.finrank ℚ K:ℝ)⁻¹*I)) =
   I/(Module.finrank ℚ K:ℝ):=by field_simp
 rw [he] at H
 refine H.congr fun t ↦ ?_
 rw [← tsum_mul_left, ← tsum_mul_left,run]
 refine tsum_congr fun v ↦ ?_
 simp only [toll,term,indicator,corr_box,hcard,Set.mem_ofPred]
 by_cases hv:v∈S
 · by_cases hg:v.frobOver ℚ=g
   · simp only [hv,hg,and_self, ↓reduceIte,primeWeight,primeTime,smooth]
     norm_num
     rw [show -Real.log v.p+d*(Real.log v.p-t) =
      -t/2+(-Real.log v.p/2)+(d-1/2)*(Real.log v.p-t) by ring,
      Real.exp_add,Real.exp_add]
     field_simp
   · simp [hv,hg]
 · simp [hv]
end Cheb
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P1.Cheb
open Set Filter MeasureTheory
open scoped Topology
private def ind (U:Set ℝ):ℝ → ℝ:=U.indicator (fun _ ↦ 1)
section
variable {a b l r d δ:ℝ} {U:Set ℝ}
private def base (d a b y x:ℝ):=
 (Ioo a b).indicator (fun z ↦ Real.exp (d*(z-y))) (x+y)
private lemma integrable_base (d a b y:ℝ):
  Integrable (base d a b y):=by
 have hc:Continuous (fun z ↦ Real.exp (d*(z-y))):=by fun_prop
 have hi:=(hc.integrableOn_Icc (μ:=volume) (a:=a) (b:=b)).mono_set Ioo_subset_Icc_self
 exact (hi.integrable_indicator measurableSet_Ioo).comp_add_right _
private lemma constant_integral (h:l<r) (c:ℝ):
  (∫ _x in Ioo l r,c)=c*(r-l):=by
 simp [Real.volume_real_Ioo_of_le h.le,mul_comm]
private lemma smooth_lower (hd:0≤d) (hδ:0<δ) (h:Ioo a b⊆U) (y:ℝ):
  smooth d (-δ) 0 a (b-δ) y ≤ ind U y := by
 rw [smooth,div_le_iff₀ (by linarith), ← constant_integral (by linarith)]
 refine setIntegral_mono_on (integrable_base ..).integrableOn (integrable_const _)
  measurableSet_Ioo fun x hx ↦ ?_
 by_cases he:x+y∈Ioo a (b-δ)
 · have hy:y∈U:=h ⟨by linarith [hx.2,he.1],by linarith [hx.1,he.2]⟩
   rw [ind,indicator_of_mem he,indicator_of_mem hy,Real.exp_le_one_iff,add_sub_cancel_right]
   exact mul_nonpos_of_nonneg_of_nonpos hd hx.2.le
 · rw [indicator_of_notMem he]
   exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
private lemma smooth_upper (hd:0≤d) (hδ:0<δ) (h:U⊆Icc a b) (y:ℝ):
  ind U y ≤ smooth d 0 δ a (b+δ) y := by
 rw [smooth,le_div_iff₀ (by linarith), ← constant_integral (by linarith)]
 refine setIntegral_mono_on (integrable_const _) (integrable_base ..).integrableOn
  measurableSet_Ioo fun x hx ↦ ?_
 by_cases hy:y∈U
 · have he:x+y∈Ioo a (b+δ):=
    ⟨by linarith [hx.1,(h hy).1],by linarith [hx.2,(h hy).2]⟩
   rw [ind,indicator_of_mem he,indicator_of_mem hy,Real.one_le_exp_iff,add_sub_cancel_right]
   exact mul_nonneg hd hx.1.le
 · rw [ind,indicator_of_notMem hy]
   exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
private lemma bounded_ind (h:U⊆Icc a b):
  ∃ c, ∀ y,c<y → ind U y=0:=
 ⟨b,fun _ hy ↦ indicator_of_notMem (fun hy' ↦ hy.not_ge (h hy').2) _⟩
private lemma bounded_smooth:
  ∃ c, ∀ y,c<y → smooth d l r a b y=0:=by
 refine ⟨b-l,fun y hy ↦ ?_⟩
 have:tent d l r a b y=0:=by
  unfold tent
  refine Eq.trans ?_ (integral_zero ℝ ℝ (μ:=volume.restrict (Ioo l r)))
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  exact indicator_of_notMem (fun he ↦ by linarith [hx.1,he.2]) _
 rw [smooth,this,zero_div]
end
variable {K:Type} [Field K] [NumberField K] [Places K] [IsGalois ℚ K]
private lemma summable_run {F:ℝ → ℝ} (hF : ∃ c, ∀ y,c<y → F y=0)
  (S:Set (FPlace K)) (g:Gal(K/ℚ)) (d t:ℝ):
  Summable (fun v ↦ toll S g d t v*F (Real.log v.p-t)):=by
 obtain ⟨c,h⟩:=hF
 apply summable_of_hasFiniteSupport
 apply (finite_place_log_le K (c+t)).subset
 intro v hv
 change Real.log v.p≤c+t
 by_contra! he
 exact hv (by simp only [h _ (by linarith:c<Real.log v.p-t),mul_zero])
private lemma run_mono {F G:ℝ → ℝ}
  (hF : ∃ c, ∀ y,c<y → F y=0) (hG : ∃ c, ∀ y,c<y → G y=0)
  {S:Set (FPlace K)} {g:Gal(K/ℚ)} {d t:ℝ} (h:F≤G):
  run S g d F t≤run S g d G t:=
 (summable_run hF S g d t).tsum_le_tsum
  (fun _ ↦ mul_le_mul_of_nonneg_left (h _) (toll_nonneg ..)) (summable_run hG S g d t)
private lemma tendsto_interval {S:Set (FPlace K)} (hS:S∈cofinite)
  (g:Gal(K/ℚ)) {d:ℝ} (hd:0≤d) {a b:ℝ} (hab:a<b)
  {U:Set ℝ} (hL:Ioo a b⊆U) (hU:U⊆Icc a b):
  Tendsto (run S g d (ind U)) atTop
   (𝓝 ((∫ x in a..b,Real.exp (d*x))/Module.finrank ℚ K)):=by
 let I:=fun c ↦ (∫ x in a..c,Real.exp (d*x))/Module.finrank ℚ K
 have hc:Continuous I:=
  (intervalIntegral.continuous_primitive (Continuous.intervalIntegrable (by fun_prop)) _).div_const _
 change Tendsto _ _ (𝓝 (I b))
 rw [tendsto_order]
 constructor
 · intro z hz
   obtain ⟨c,hcb,hac,hzc⟩ : ∃ c,c<b∧a<c∧z<I c:=
    (show ∀ᶠ c in 𝓝[<] b,c<b∧a<c∧z<I c from
     eventually_mem_nhdsWithin.and (((eventually_gt_nhds hab).and
      ((hc.tendsto _).eventually (eventually_gt_nhds hz))).filter_mono
      nhdsWithin_le_nhds)).exists
   let δ:=b-c
   have hδ:0<δ:=sub_pos.mpr hcb
   have he:b-δ=c:=sub_sub_cancel b c
   rw [← he] at hac hzc
   filter_upwards [(tendsto_smooth hS g d (neg_neg_of_pos hδ) hac.le).eventually
    (eventually_gt_nhds hzc)] with t ht
   exact ht.trans_le (run_mono bounded_smooth (bounded_ind hU) (smooth_lower hd hδ hL))
 · intro z hz
   obtain ⟨c,hbc,hcz⟩ : ∃ c,b<c∧I c<z:=
    (show ∀ᶠ c in 𝓝[>] b,b<c∧I c<z from
     eventually_mem_nhdsWithin.and (((hc.tendsto _).eventually
      (eventually_lt_nhds hz)).filter_mono nhdsWithin_le_nhds)).exists
   let δ:=c-b
   have hδ:0<δ:=sub_pos.mpr hbc
   have he:b+δ=c:=add_sub_cancel b c
   rw [← he] at hcz hbc
   filter_upwards [(tendsto_smooth hS g d hδ (hab.trans hbc).le).eventually
    (eventually_lt_nhds hcz)] with t ht
   exact (run_mono (bounded_ind hU) bounded_smooth (smooth_upper hd hδ hU)).trans_lt ht
lemma frequently_frobOver_eq (g:Gal(K/ℚ)):
  ∃ᶠ v:FPlace K in cofinite,v.frobOver ℚ=g:=by
 intro h
 let S:={v:FPlace K | v.frobOver ℚ≠g}
 have lim:=tendsto_interval (S:=S) h g (le_refl 0) zero_lt_one
  Subset.rfl Ioo_subset_Icc_self
 simp only [zero_mul,Real.exp_zero,intervalIntegral.integral_const,sub_zero,one_smul] at lim
 have hc:0<(Module.finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
 obtain ⟨t,ht⟩:=(lim.eventually (eventually_gt_nhds (one_div_pos.mpr hc))).exists
 exact ht.ne' (by simp [run,toll,S])
omit [IsGalois ℚ K] in
private lemma cofinite_places {S:Set Nat.Primes} (hS:S∈cofinite):
  {v:FPlace K | v.p∈S}∈cofinite:=
 finite_places_above K (S:=Sᶜ) hS
omit [IsGalois ℚ K] in
private lemma p_pos (v:FPlace K):0<(v.p:ℝ):=by exact_mod_cast v.p.2.pos
lemma chebotarev_log {S:Set Nat.Primes} (hS:S∈cofinite)
  (g:Gal(K/ℚ)) {a b:ℝ} (hab:a≤b):
  Tendsto (fun t:ℝ => ∑' v:FPlace K,
   {v:FPlace K | v.p∈S∧v.frobOver ℚ=g∧Real.log v.p-t∈Ico a b}.indicator
    (fun v => (v.localDegree/(Module.finrank ℚ K:ℝ))*Real.log v.p/v.p) v)
   atTop (𝓝 ((b-a)/Module.finrank ℚ K)):=by
 rcases hab.eq_or_lt with rfl | h
 · simp
 have lim:=tendsto_interval (cofinite_places hS) g (le_refl 0) h
  Ioo_subset_Ico_self Ico_subset_Icc_self
 simp only [zero_mul,Real.exp_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one] at lim
 refine lim.congr fun t ↦ tsum_congr fun v ↦ ?_
 simp only [toll,ind,indicator,degWeight,Set.mem_ofPred_eq,zero_mul, add_zero,Real.exp_neg,Real.exp_log (p_pos v)]

 split_ifs <;> solve | simp [div_eq_mul_inv] | tauto
lemma chebotarev_mul {S:Set Nat.Primes} (hS:S∈cofinite)
  (g:Gal(K/ℚ)) {a b:ℝ} (ha:0<a) (hab:a≤b):
  Tendsto (fun x:ℝ => (∑' v:FPlace K,
   {v:FPlace K | v.p∈S∧v.frobOver ℚ=g∧(v.p:ℝ)∈Ioo (a*x) (b*x)}.indicator
    (fun v => (v.localDegree/(Module.finrank ℚ K:ℝ))*Real.log v.p) v)/x)
   atTop (𝓝 ((b-a)/Module.finrank ℚ K)):=by
 rcases hab.eq_or_lt with rfl | h
 · simp
 have hb:=ha.trans h
 have lim:=tendsto_interval (cofinite_places hS) g zero_le_one (Real.log_lt_log ha h)
  Subset.rfl Ioo_subset_Icc_self
 simp only [one_mul,integral_exp,Real.exp_log ha,Real.exp_log hb] at lim
 apply (lim.comp Real.tendsto_log_atTop).congr'
 filter_upwards [eventually_gt_atTop 0] with x hx
 rw [Function.comp_apply,run, ← tsum_div_const]
 refine tsum_congr fun v ↦ ?_
 have he:Real.log v.p-Real.log x∈Ioo (Real.log a) (Real.log b) ↔
   (v.p:ℝ)∈Ioo (a*x) (b*x):=by
  rw [mem_Ioo,mem_Ioo,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
   ← Real.log_mul ha.ne' hx.ne', ← Real.log_mul hb.ne' hx.ne',
   Real.log_lt_log_iff (mul_pos ha hx) (p_pos v),Real.log_lt_log_iff (p_pos v) (mul_pos hb hx)]
 have hex : -Real.log v.p+(Real.log v.p-Real.log x) = -Real.log x:=by ring
 simp only [toll,ind,indicator,degWeight,Set.mem_ofPred_eq,one_mul,
  he,hex,Real.exp_neg,Real.exp_log hx]
 split_ifs <;> solve | simp [div_eq_mul_inv] | tauto
end CurveBSD.BSD.P1.Cheb
end
end
section
open Filter
namespace CurveBSD.BSD.P1
open Filter Set
open scoped Topology
variable {K:Type} [Field K] [NumberField K] [Places K] [IsGalois ℚ K]
lemma finite_place_log_le (K:Type) [Field K] [NumberField K] [Places K] (b:ℝ):
  {v:FPlace K | Real.log v.p≤b}.Finite:=by
 exact Cheb.finite_place_log_le K b
lemma chebotarev_log {S:Set Nat.Primes} (hS:S∈cofinite)
  (g:Gal(K/ℚ)) {a b:ℝ} (hab:a≤b):
  Tendsto (fun t:ℝ => ∑' v:FPlace K,
   {v:FPlace K | v.p∈S∧v.frobOver ℚ=g∧Real.log v.p-t∈Ico a b}.indicator
    (fun v => (v.localDegree/(Module.finrank ℚ K:ℝ))*Real.log v.p/v.p) v)
   atTop (𝓝 ((b-a)/Module.finrank ℚ K)):=by
 exact Cheb.chebotarev_log hS g hab
lemma chebotarev_mul {S:Set Nat.Primes} (hS:S∈cofinite)
  (g:Gal(K/ℚ)) {a b:ℝ} (ha:0<a) (hab:a≤b):
  Tendsto (fun x:ℝ => (∑' v:FPlace K,
   {v:FPlace K | v.p∈S∧v.frobOver ℚ=g∧(v.p:ℝ)∈Ioo (a*x) (b*x)}.indicator
    (fun v => (v.localDegree/(Module.finrank ℚ K:ℝ))*Real.log v.p) v)/x)
   atTop (𝓝 ((b-a)/Module.finrank ℚ K)):=by
 exact Cheb.chebotarev_mul hS g ha hab
lemma frequently_frobOver_eq (g:Gal(K/ℚ)):
  ∃ᶠ v:FPlace K in cofinite,v.frobOver ℚ=g:=by
 exact Cheb.frequently_frobOver_eq g
end CurveBSD.BSD.P1
end
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2.Tape
open H SharedCat
structure Rhythm (A:Arith) where
 obj:ℝ → A.C
 bundle (w:ℝ):Bundle (obj w)
 radix:Nat.Primes → (w v:ℝ) → (obj w ⟶ obj v)
 radix_self (p:Nat.Primes) (w):radix p w w=𝟙 _
 radix_comp (p:Nat.Primes) {w v u}:w≤v → v≤u →
  radix p w v ≫ radix p v u=radix p w u
 radix_comm (p q:Nat.Primes) {w v u v'}:w≤v → v≤u → v-w=u-v' →
  radix p w v ≫ radix q v u=radix q w v' ≫ radix p v' u
 mono_radix (p:Nat.Primes) {w v}:w≤v → Mono (radix p w v)
 epi_desc_radix {p q:Nat.Primes} {w v u}:p≠q → w≤u → v≤u → u=w+v →
  Epi (biprod.desc (radix p w u) (radix q v u))
noncomputable instance projection1452L41p1:BsdAux.TypeOf (@Rhythm.bundle) := @Rhythm.bundle
lemma Rhythm.radix_comp_assoc {A:Arith} (R:Rhythm A) (p:Nat.Primes)
  {w v u:ℝ} (h:w≤v) (k:v≤u)
  {BXZ:A.C} (BXw:R.obj u ⟶ BXZ):
  R.radix p w v ≫ R.radix p v u ≫ BXw=R.radix p w u ≫ BXw:=
 BX.Follow.one (R.radix_comp p h k) BXw
lemma Rhythm.radix_comm_assoc {A:Arith} (R:Rhythm A) (p q:Nat.Primes)
  {w v u v':ℝ} (h:w≤v) (k:v≤u) (h':v-w=u-v')
  {BXZ:A.C} (BXw:R.obj u ⟶ BXZ):
  R.radix p w v ≫ R.radix q v u ≫ BXw =
   R.radix q w v' ≫ R.radix p v' u ≫ BXw:=
 BX.Follow.two (R.radix_comm p q h k h') BXw
structure Beat where
 r:Nat.Primes
 t:Nat.Primes
 ne:r≠t
 a:ℝ
 nonneg:0≤a
lemma Beat.le (D:Beat) (w:ℝ):w≤w+D.a:=le_add_of_nonneg_right D.nonneg
variable {A:Arith}
namespace Rhythm
variable (R:Rhythm A) (w:ℝ) (D:Beat)
def koszul:ShortComplex A.C:=
 .mk (biprod.lift (R.radix D.r w (w+D.a)) (R.radix D.t w (w+D.a)))
  (biprod.desc (R.radix D.t _ (w+D.a+D.a)) (-R.radix D.r _ _)) (by
   rw [biprod.lift_desc,Preadditive.comp_neg,R.radix_comm D.r D.t
    (v':=w+D.a) (D.le _) (D.le _) (by ring),add_neg_cancel])
instance:Mono (R.koszul w D).f:=by
 dsimp [koszul]
 refine @mono_of_mono _ _ _ _ _ _ biprod.fst ?_
 rw [biprod.lift_fst]
 exact R.mono_radix D.r (D.le _)
lemma map_desc {X Y X' Y' Z:A.C} (f:X ⟶ X') (g:Y ⟶ Y') (a:X' ⟶ Z) (b:Y' ⟶ Z):
  biprod.map f g ≫ biprod.desc a b=biprod.desc (f ≫ a) (g ≫ b):=by
 ext <;> simp
lemma desc_comp {X Y Z W:A.C} (f:X ⟶ Z) (g:Y ⟶ Z) (h:Z ⟶ W):
  biprod.desc f g ≫ h=biprod.desc (f ≫ h) (g ≫ h):=by
 ext <;> simp
lemma epi_g (hw:0≤w):Epi (R.koszul w D).g:=by
 dsimp [koszul]
 refine @epi_of_epi _ _ _ _ _ (biprod.map (𝟙 _) (-R.radix D.r D.a _)) _ ?_
 rw [map_desc,Category.id_comp,Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,
  R.radix_comp D.r (by linarith) (D.le _)]
 exact R.epi_desc_radix D.ne.symm (D.le _) (by linarith [D.nonneg]) rfl
def V:A.C:=(R.koszul w D).cycles
def unit:R.obj w ⟶ R.V w D:=(R.koszul w D).toCycles
instance:Mono (R.unit w D):=by
 change Mono (R.koszul w D).toCycles
 refine @mono_of_mono _ _ _ _ _ _ (R.koszul w D).iCycles ?_
 rw [ShortComplex.toCycles_i]
 infer_instance
def ι:R.V w D ⟶ R.obj (w+D.a) ⊞ R.obj (w+D.a):=(R.koszul w D).iCycles
instance:Mono (R.ι w D):=by change Mono (R.koszul w D).iCycles; infer_instance
lemma unit_ι:
  R.unit w D ≫ R.ι w D=biprod.lift (R.radix D.r w _) (R.radix D.t w _):=
 (R.koszul w D).toCycles_i
lemma unit_ι_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.unit w D ≫ R.ι w D ≫ BXw=biprod.lift (R.radix D.r w _) (R.radix D.t w _) ≫ BXw:=by
 apply BX.Follow.one
 apply unit_ι <;> assumption
def fst:R.V w D ⟶ R.obj (w+D.a):=R.ι w D ≫ biprod.fst
def snd:R.V w D ⟶ R.obj (w+D.a):=R.ι w D ≫ biprod.snd
lemma unit_fst:R.unit w D ≫ R.fst w D=R.radix D.r _ _:=by
 rw [fst,unit_ι_assoc,biprod.lift_fst]
lemma unit_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.unit w D ≫ R.fst w D ≫ BXw=R.radix D.r _ _ ≫ BXw:=by
 apply BX.Follow.one
 apply unit_fst <;> assumption
lemma unit_snd:R.unit w D ≫ R.snd w D=R.radix D.t _ _:=by
 rw [snd,unit_ι_assoc,biprod.lift_snd]
lemma unit_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.unit w D ≫ R.snd w D ≫ BXw=R.radix D.t _ _ ≫ BXw:=by
 apply BX.Follow.one
 apply unit_snd <;> assumption
lemma condition:
  R.fst w D ≫ R.radix D.t _ (w+D.a+D.a)=R.snd w D ≫ R.radix D.r _ _:=by
 have e:R.ι w D=biprod.lift (R.fst w D) (R.snd w D):=by
  ext <;> simp [fst,snd]
 have z:R.ι w D ≫ biprod.desc (R.radix D.t _ (w+D.a+D.a)) (-R.radix D.r _ _)=0:=
  (R.koszul w D).iCycles_g
 rwa [e,biprod.lift_desc,Preadditive.comp_neg, ← sub_eq_add_neg,sub_eq_zero] at z
lemma condition_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.fst w D ≫ R.radix D.t _ (w+D.a+D.a) ≫ BXw=R.snd w D ≫ R.radix D.r _ _ ≫ BXw:=by
 apply BX.Follow.two
 apply condition <;> assumption
variable {X:A.C} (x y:X ⟶ R.obj (w+D.a))
 (h:x ≫ R.radix D.t _ (w+D.a+D.a)=y ≫ R.radix D.r _ _)
include h in
def lift:X ⟶ R.V w D:=
 (R.koszul w D).liftCycles (biprod.lift x y) (by
  dsimp [koszul]
  rw [biprod.lift_desc,Preadditive.comp_neg,h,add_neg_cancel]
  rfl)
lemma lift_ι:R.lift w D x y h ≫ R.ι w D=biprod.lift x y:=
 (R.koszul w D).liftCycles_i _ _
lemma lift_ι_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.lift w D x y h ≫ R.ι w D ≫ BXw=biprod.lift x y ≫ BXw:=by
 apply BX.Follow.one
 apply lift_ι <;> assumption
lemma lift_fst:R.lift w D x y h ≫ R.fst w D=x:=by
 rw [fst,lift_ι_assoc,biprod.lift_fst]
lemma lift_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.lift w D x y h ≫ R.fst w D ≫ BXw=x ≫ BXw:=by
 apply BX.Follow.one
 apply lift_fst <;> assumption
lemma lift_snd:R.lift w D x y h ≫ R.snd w D=y:=by
 rw [snd,lift_ι_assoc,biprod.lift_snd]
lemma lift_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.lift w D x y h ≫ R.snd w D ≫ BXw=y ≫ BXw:=by
 apply BX.Follow.one
 apply lift_snd <;> assumption
lemma isPullback:
  IsPullback (R.fst w D) (R.snd w D) (R.radix D.t _ (w+D.a+D.a)) (R.radix D.r _ _):=by
 refine .mk' (R.condition w D) ?_ fun _ a b e => ⟨_,R.lift_fst w D a b e,R.lift_snd ..⟩
 intro Y l r h₁ h₂
 rw [← cancel_mono (R.ι w D)]
 ext <;> rw [Category.assoc,Category.assoc]
 · exact h₁
 · exact h₂
instance:Mono (R.fst w D):=
 (R.isPullback w D).mono_fst_of_mono (R.mono_radix _ (D.le _))
instance:Mono (R.snd w D):=
 (R.isPullback w D).mono_snd_of_mono (R.mono_radix _ (D.le _))
variable {w} {v:ℝ}
def shift (p:Nat.Primes) (h:w≤v):R.V w D ⟶ R.V v D:=
 R.lift v D (R.fst w D ≫ R.radix p _ _) (R.snd w D ≫ R.radix p _ _) (by
  have h':w+D.a≤v+D.a:=by gcongr
  have e:(v+D.a)-(w+D.a)=(v+D.a+D.a)-(w+D.a+D.a):=by ring
  rw [Category.assoc,Category.assoc,R.radix_comm p D.t h' (D.le _) e,
   R.radix_comm p D.r h' (D.le _) e,R.condition_assoc])
lemma shift_fst (p:Nat.Primes) (h:w≤v):
  R.shift D p h ≫ R.fst v D=R.fst w D ≫ R.radix p _ _:=
 R.lift_fst ..
lemma shift_fst_assoc (p:Nat.Primes) (h:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  R.shift D p h ≫ R.fst v D ≫ BXw=R.fst w D ≫ R.radix p _ _ ≫ BXw:=by
 apply BX.Follow.two
 apply shift_fst <;> assumption
lemma shift_snd (p:Nat.Primes) (h:w≤v):
  R.shift D p h ≫ R.snd v D=R.snd w D ≫ R.radix p _ _:=
 R.lift_snd ..
lemma shift_snd_assoc (p:Nat.Primes) (h:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  R.shift D p h ≫ R.snd v D ≫ BXw=R.snd w D ≫ R.radix p _ _ ≫ BXw:=by
 apply BX.Follow.two
 apply shift_snd <;> assumption
lemma unit_shift (p:Nat.Primes) (h:w≤v):
  R.unit w D ≫ R.shift D p h=R.radix p _ _ ≫ R.unit v D:=by
 rw [← cancel_mono (R.fst v D),Category.assoc,Category.assoc,
  shift_fst,unit_fst_assoc,unit_fst]
 exact (R.radix_comm p D.r h (D.le _) (by ring)).symm
lemma unit_shift_assoc (p:Nat.Primes) (h:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  R.unit w D ≫ R.shift D p h ≫ BXw=R.radix p _ _ ≫ R.unit v D ≫ BXw:=by
 apply BX.Follow.two
 apply unit_shift <;> assumption
instance:Bundle (R.V w D):=Bundle.of_mono (R.fst w D) inferInstance
lemma vShortExact (hw:0≤w):
  (ShortComplex.mk (R.ι w D) (R.koszul w D).g
   (R.koszul w D).iCycles_g).ShortExact:=
 { exact:=ShortComplex.exact_of_f_is_kernel _ (R.koszul w D).cyclesIsKernel
   mono_f:=inferInstanceAs (Mono (R.ι w D))
   epi_g:=R.epi_g _ _ hw }
lemma mass_V (hw:0≤w):
  P2.H.mass (R.V w D)=2*P2.H.mass (R.obj (w+D.a))-P2.H.mass (R.obj (w+D.a+D.a)):=by
 rw [two_mul, ← mass_biprod,eq_sub_iff_add_eq]
 exact (mass_shortExact (R.vShortExact D hw)).symm
lemma deg_V (hw:0≤w):
  deg (R.V w D)=2*deg (R.obj (w+D.a))-deg (R.obj (w+D.a+D.a)):=by
 rw [two_mul, ← deg_biprod,eq_sub_iff_add_eq]
 exact (deg_shortExact (R.vShortExact D hw)).symm
end Rhythm
variable (T:Tape A) [T.Base]
def rhythm:Rhythm A where
 obj:=T.obj
 bundle _:=by infer_instance
 radix:=T.radix
 radix_self:=by exact T.radix_self
 radix_comp r _ _ _:=by exact T.radix_comp r
 radix_comm p q _ _ _ _:=by exact T.radix_comm p q
 mono_radix r _ _:=by exact T.mono_radix r
 epi_desc_radix n l l' e:=by
  have:=T.iso_desc_radix n (by linarith) (by linarith) e
  infer_instance
structure Tuned (p:Profile):Prop where
 nonneg:0≤p
 rational (w:ℝ):Rational (T.kernel w p)
namespace Tuned
variable {T} {p:Profile} (h:T.Tuned p) {w v:ℝ}
include h in
private lemma sq (r:Nat.Primes) (l:w≤v):
  faceπ (T.kernel w p) ≫ faceMap (T.radix r w v) _ _ =
   T.radix r w v ≫ faceπ (T.kernel v p):=
 faceπ_faceMap (h.rational _) (pushCut_le_iff.mpr (T.pull_radix_kernel r l h.nonneg).ge)
include h in
private lemma sq_assoc (r:Nat.Primes) (l:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  faceπ (T.kernel w p) ≫ faceMap (T.radix r w v) _ _ ≫ BXw=T.radix r w v ≫ faceπ (T.kernel v p) ≫ BXw:=by
 apply BX.Follow.two
 apply sq <;> assumption
def rhythm:Rhythm A where
 obj w:=face (T.kernel w p)
 bundle w:=by exact (h.rational w).bundle_face
 radix r w v:=faceMap (T.radix r w v) _ _
 radix_self r w:=by rw [radix_self,faceMap_id]
 radix_comp r _ _ _ l l':=by
  rw [← cancel_epi (faceπ _),sq_assoc h r l,sq h r l',
   sq h r (l.trans l'), ← Category.assoc,T.radix_comp r l l']
 radix_comm r t _ _ _ _ l l' e:=by
  rw [← cancel_epi (faceπ _),sq_assoc h r l,sq h t l',
   sq_assoc h t,sq h r, ← Category.assoc, ← Category.assoc,
   T.radix_comm r t l l' e] <;> linarith
 mono_radix r _ _ l:=by exact mono_faceMap (h.rational _) (T.pull_radix_kernel r l h.nonneg)
 epi_desc_radix {r t w v u} n l l' e:=by
  refine @epi_of_epi _ _ _ _ _ (biprod.map (faceπ _) (faceπ _)) _ ?_
  rw [Rhythm.map_desc,sq h r l,sq h t l', ← Rhythm.desc_comp]
  have:=T.iso_desc_radix n (by linarith) (by linarith) e
  infer_instance
lemma mass (hw:p.mu≤w):P2.H.mass (h.rhythm.obj w)=p.mu:=by
 dsimp [rhythm]
 rw [(h.rational w).mass_face,T.mass_obj,T.size_kernel w h.nonneg,
  posPart_of_nonneg ((Profile.mu_nonneg h.nonneg).trans hw),
  posPart_of_nonneg (sub_nonneg.mpr hw)]
 ring
def π (w:ℝ):T.obj w ⟶ h.rhythm.obj w:=faceπ (T.kernel w p)
instance:Epi (h.π w):=by change Epi (faceπ (T.kernel w p)); infer_instance
lemma faceπ_radix (r:Nat.Primes) (l:w≤v):
  h.π w ≫ h.rhythm.radix r w v=T.radix r w v ≫ h.π v:=
 sq h r l
lemma faceπ_radix_assoc (r:Nat.Primes) (l:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  h.π w ≫ h.rhythm.radix r w v ≫ BXw=T.radix r w v ≫ h.π v ≫ BXw:=by
 apply BX.Follow.two
 apply faceπ_radix <;> assumption
end Tuned
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2.H.Depth
open SharedCat
variable {A:Arith} {X Y Z:A.C}
variable (d:Depth A)
lemma defect_comp_bound (f:X ⟶ Y) (g:Y ⟶ Z):
  d.defect (f ≫ g)≤d.defect f+d.defect g:=by
 rw [add_comm,defect_eq _ f,defect,defect]
 simp only [redMap_comp,Subobject.kernel_comp]
 rw [size_eq_subdeg,subdeg_pull, ← size_eq_subdeg]
 exact add_le_add (size_mono inf_le_right) le_rfl
lemma defect_eq_zero_mono (f:X ⟶ Y):
  d.defect f=0 ↔ Mono (d.redMap f):=by
 rw [defect,size_eq_zero,Subobject.kernel_eq_bot_iff]
lemma defect_id_zero (X:A.C):d.defect (𝟙 X)=0:=by
 rw [defect_eq_zero_mono,redMap_id]
 infer_instance
section
variable [Bundle X] [Bundle Y] [Bundle Z]
lemma iso_of_defect_nonpos (f:X ⟶ Y) (hm:mass X=mass Y) (h:d.defect f≤0):
  IsIso (d.redMap f):=by
 have:=(d.defect_eq_zero_mono f).mp (h.antisymm (d.defect_nonneg f))
 exact isIso_of_mono_of_deg_le _
  ((mass_eq_zero.mpr inferInstance).trans (mass_eq_zero.mpr inferInstance).symm)
  (by rw [deg_red,deg_red,hm])
lemma defect_le_pair (f:X ⟶ Y) (g:Y ⟶ Z) (hm:mass X=mass Y) (hn:mass Y=mass Z):
  d.defect g≤d.defect (f ≫ g):=by
 rw [defect_eq_colen _ _ hn,defect_eq_colen _ _ (hm.trans hn),redMap_comp,Subobject.image_comp]
 exact colen_anti (Subobject.push_le_image ..)
lemma defect_slide {W:A.C} {f:X ⟶ Y} {g:Y ⟶ Z} {f':X ⟶ W} {g':W ⟶ Z}
  (eq:f ≫ g=f' ≫ g') (hm:mass X=mass Y) (hn:mass Y=mass Z):
  d.defect g≤d.defect f'+d.defect g':=by
 refine (d.defect_le_pair f g hm hn).trans ?_
 rw [eq]
 exact d.defect_comp_bound ..
variable (f:X ⟶ Y)
lemma defect_as_gap (hm:mass X=mass Y):
  d.defect f=d.gap ⊤ (imageSubobject f):=by
 rw [gap_cokernel,defect_eq,kernel_eq_cokernel _ _ hm]
end
section
variable (f:X ⟶ Y) [IsIso (A.η.map f)] [Bundle X]
omit [Bundle X] in
private lemma lift_image_iso:
  liftCut (imageSubobject f)=⊤:=by
 rw [liftCut_image,Subobject.image_eq_top_iff]
 infer_instance
include f
omit [Bundle X] in
private lemma mass_iso':mass X=mass Y:=
 len_iso (asIso (A.η.map f))
private lemma subdeg_image_iso:subdeg (imageSubobject f)=deg X:=by
 have:Mono f:=(mono_generic_iff f).mp inferInstance
 rw [← Subobject.push_top,subdeg_push_mono,subdeg_top]
lemma gap_image_gen_iso:
  GapLE ⊤ (imageSubobject f) (deg Y-deg X):=by
 refine ⟨by rw [lift_image_iso]; exact le_top, ?_⟩
 rw [dgap,top_sup_eq,subdeg_top,subdeg_image_iso]
lemma gapLE_down_image_iff [Bundle Y] {ε:ℝ}:
  GapLE (d.down Y) (imageSubobject f) ε ↔ deg Y-deg X≤d.defect f+ε:=by
 rw [gapLE_iff (by rw [lift_image_iso]; exact le_top),dgap,subdeg_image_iso,
  defect_as_gap _ _ (mass_iso' f),gap_eq,top_inf_eq,subdeg_top]
 constructor <;> intro <;> linarith
end
private lemma gap_top_zero_add (e:Depth A) (S:Subobject X)
  (hd:d.gap ⊤ S=0) (he:e.gap ⊤ S=0):
  (d+e).gap ⊤ S=0:=by
 rw [gap_eq_zero] at *
 rw [add_down]
 refine he.trans (sup_le ?_ le_sup_right)
 rw [← onSub_top]
 refine (e.onSub_mono hd).trans ?_
 rw [onSub_sup]
 exact sup_le_sup le_rfl (e.onSub_le _)
lemma defect_zero_shift [Bundle X] [Bundle Y] (f:X ⟶ Y) (hm:mass X=mass Y)
  (σ:Shift A) {s:ℝ} (hs:0<s) (h:(σ s).defect f=0) (t:ℝ):
  (σ t).defect f=0:=by
 obtain ⟨n,hn⟩:=Archimedean.arch t hs
 rw [defect_as_gap _ _ hm] at *
 refine le_antisymm ((gap_mono _ _ (σ.monotone hn)).trans_eq ?_) (gap_nonneg ..)
 clear hn
 induction n with
 | zero => simp
 | succ n ih =>
   rw [succ_nsmul,σ.map_add (nsmul_nonneg hs.le _) hs.le]
   exact gap_top_zero_add _ _ _ ih h
end BSD.P2.H.Depth
end CurveBSD
end
section
universe u
namespace CurveBSD.BSD.P2.H.Arith
variable (A:Arith.{u}) [Shifts A] {F E:Level} {P Q:Pole} {a:ℝ}
lemma depth_mono (p:0≤P) (hp:P.IsPin) (hq:Q.IsPin) (h:P≤Q):
  A.depth P≤A.depth Q:=by
 have e:=A.depth_inf p hp (p.trans h) hq
 rw [inf_eq_left.mpr h] at e
 exact (Depth.le_def ..).mpr (sup_eq_left.mp e.symm)
lemma depth_le_depth (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin):
  A.depth P≤A.depth Q ↔ P≤Q:=by
 refine ⟨fun h => ?_,A.depth_mono p hp hq⟩
 have e:A.depth (P⊓Q)=A.depth P:=by
  apply Depth.ext
  rw [A.depth_inf p hp q hq,sup_eq_left.mpr ((Depth.le_def ..).mp h)]
 refine inf_eq_left.mp (Pole.eq_of_le_of_width_ge inf_le_left ?_)
 rw [← A.depth_cost p hp, ← A.depth_cost (le_inf p q) (hp.inf hq),e]
lemma depth_coprm (p:0≤P) (hp:P.IsPin) (q:0≤Q) (hq:Q.IsPin) (h:P⊓Q=0):
  (A.depth P).Coprm (A.depth Q):=by
 rw [Depth.Coprm, ← A.depth_inf p hp q hq,h,depth_zero,Depth.zero_sub]
lemma depth_sum {ι:Type*} {s:Finset ι} {f:ι → Pole}
  (p : ∀ i∈s,0≤f i) (hp : ∀ i∈s,(f i).IsPin):
  A.depth (∑ i∈s,f i) = ∑ i∈s,A.depth (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s h ih =>
   rw [Finset.forall_mem_insert] at p hp
   rw [Finset.sum_insert h,Finset.sum_insert h,
     A.depth_add p.1 hp.1 (Finset.sum_nonneg p.2) (Pole.IsPin.sum hp.2),ih p.2 hp.2]
private lemma le_iff (hp:P.IsPin) (hp':P.AtLevel F)
  (hq:Q.IsPin) (hq':Q.AtLevel F):
  P≤Q ↔ ∀ v,P.down F v≤Q.down F v:=by
 refine ⟨fun h v => by rw [Pole.down_eq,Pole.down_eq]; exact h _,fun h => ?_⟩
 rintro (x|z)
 · simpa only [hp'.down_res,hq'.down_res] using h (x.res F)
 · exact le_of_eq ((hp z).trans (hq z).symm)
lemma shiftAt_le_depth (p:0≤P) (hp:P.IsPin) (hp':P.AtLevel F) (v:Place F) (s:ℝ):
  A.shiftAt F v s≤A.depth P ↔ s≤P.down F v:=by
 rcases le_total s 0 with h|h
 · rw [Shift.of_nonpos _ h]
   exact iff_of_true (Depth.nonneg _) (h.trans (Pole.down_nonneg p _))
 have hq:=(Cell.isPin_place F v).smul s
 rw [← A.depth_place F v h,
   A.depth_le_depth (smul_nonneg h (Cell.pole_nonneg _)) hq p hp,
   le_iff (F:=F) hq ((Cell.atLevel _).smul _) hp hp']
 simp only [Pole.down_smul,Pole.down_place]
 constructor
 · intro hf; simpa using hf v
 · intro hf w
   split_ifs with hw
   · simpa [hw] using hf
   · simpa using Pole.down_nonneg p w
lemma shiftAt_coprm_depth (p:0≤P) (hp:P.IsPin) (hp':P.AtLevel F)
  {v:Place F} (h:P.down F v=0) (s:ℝ):
  (A.shiftAt F v s).Coprm (A.depth P):=by
 rcases le_total s 0 with hs|hs
 · rw [Shift.of_nonpos _ hs]; simp
 have q:=smul_nonneg hs (Cell.pole_nonneg (Cell.place F v))
 have hq:=(Cell.isPin_place F v).smul s
 have hq':(s•(Cell.place F v).pole).AtLevel F:=(Cell.atLevel _).smul _
 rw [← A.depth_place F v hs]
 refine A.depth_coprm q hq p hp (le_antisymm ?_ (le_inf q p))
 rw [le_iff (hq.inf hp) (hq'.inf hp') Pole.IsPin.zero (Pole.AtLevel.zero _)]
 intro w
 rw [Pole.down_inf,Pole.down_smul,Pole.down_place,Pole.down_zero]
 split_ifs with hw
 · exact inf_le_of_right_le (le_of_eq (hw ▸ h))
 · rw [mul_zero]; exact inf_le_left
lemma shiftAt_le (h:F≤E) (v:Place E) (s:ℝ):
  A.shiftAt E v s≤A.shiftAt F (Level.below h v) s:=by
 rcases le_total s 0 with hs|hs
 · rw [Shift.of_nonpos _ hs]; exact Depth.nonneg _
 let w:=Level.below h v
 have hp':(Cell.place F w).pole.AtLevel F:=Cell.atLevel _
 rw [← A.depth_place F w hs,
   A.shiftAt_le_depth (smul_nonneg hs (Cell.pole_nonneg _)) ((Cell.isPin_place F w).smul _)
    ((hp'.mono h).smul _),Pole.down_smul,hp'.down_of_le h,Pole.down_place]
 simp [w]
lemma shiftAt_le_shiftBase (F:Level) (v:Place F) (s:ℝ):
  A.shiftAt F v s≤A.shiftBase (v.below ℚ) s:=by
 rcases le_total s 0 with hs|hs
 · rw [Shift.of_nonpos _ hs]; exact Depth.nonneg _
 rw [← A.depth_base _ hs,
   A.shiftAt_le_depth (smul_nonneg hs (Pole.atBase_nonneg _)) ((Pole.isPin_atBase _).smul _)
    ((Pole.atLevel_atBase _ _).smul _),Pole.down_smul,Pole.down_atBase]
 simp
lemma shiftAt_le_shiftP (F:Level) (v:FPlace F) (s:ℝ):
  A.shiftAt F (.finite v) s≤A.shiftP v.p s:=by
 have h:(Place.finite v).below ℚ=Place.finite (ratPlace v.p):=
  congrArg Place.finite v.below_rat
 unfold shiftP
 rw [← h]
 exact A.shiftAt_le_shiftBase ..
lemma shiftAt_coprm (F:Level) {v w:Place F} (h:v≠w):
  (A.shiftAt F v).Coprm (A.shiftAt F w):=by
 intro s t
 rcases le_total t 0 with ht|ht
 · rw [Shift.of_nonpos _ ht]; simp
 rw [← A.depth_place F w ht]
 apply A.shiftAt_coprm_depth (smul_nonneg ht (Cell.pole_nonneg _))
   ((Cell.isPin_place F w).smul _) (F:=F) ((Cell.atLevel _).smul _)
 simp [Pole.down_place,h]
lemma shiftAt_finite_coprm (F:Level) {v w:FPlace F} (h:v≠w):
  (A.shiftAt F (.finite v)).Coprm (A.shiftAt F (.finite w)):=
 A.shiftAt_coprm F (mt Place.finite.inj h)
lemma shiftBase_coprm {v w:Place ℚ} (h:v≠w):
  (A.shiftBase v).Coprm (A.shiftBase w):=by
 intro s t
 rcases le_total s 0 with hs|hs
 · rw [Shift.of_nonpos _ hs]; simp
 rcases le_total t 0 with ht|ht
 · rw [Shift.of_nonpos _ ht]; simp
 have p:=smul_nonneg hs (Pole.atBase_nonneg v)
 have q:=smul_nonneg ht (Pole.atBase_nonneg w)
 rw [← A.depth_base _ hs, ← A.depth_base _ ht]
 refine A.depth_coprm p ((Pole.isPin_atBase _).smul _) q ((Pole.isPin_atBase _).smul _)
   (le_antisymm ?_ (le_inf p q))
 rintro (x|z)
 · simp only [Pole.inf_apply,Pole.smul_apply,Pole.atBase_inl,Pole.zero_apply]
   by_cases hx:x.base=v
   · simp [hx,h]
   · rw [ite_eq_right hx,mul_zero]; exact inf_le_left
 · simp
lemma shiftP_coprm {p q:Nat.Primes} (h:p≠q):
  (A.shiftP p).Coprm (A.shiftP q):=
 A.shiftBase_coprm (fun e => h (Place.finite.inj e))
lemma shiftAt_coprm_shiftP (F:Level) {v:FPlace F} {p:Nat.Primes} (h:v.p≠p):
  (A.shiftAt F (.finite v)).Coprm (A.shiftP p):=
 fun s t => (A.shiftP_coprm h s t).of_le_left (A.shiftAt_le_shiftP F v s)
lemma depth_eq_sum (p:0≤P) (hp:P.IsPin) (hp':P.AtLevel F)
  (S:Finset (Place F)) (hS : ∀ v,v∉S → P.down F v=0):
  A.depth P = ∑ v∈S,A.shiftAt F v (P.down F v):=by
 classical
 let f:=fun v => P.down F v•(Cell.place F v).pole
 have pf : ∀ v∈S,0≤f v:=fun v _ => smul_nonneg (Pole.down_nonneg p v) (Cell.pole_nonneg _)
 have hf : ∀ v∈S,(f v).IsPin:=fun v _ => (Cell.isPin_place F v).smul _
 have hQ:=Pole.IsPin.sum hf
 have hQ':(∑ v∈S,f v).AtLevel F:=Pole.AtLevel.sum fun _ _ => (Cell.atLevel _).smul _
 have e (w):(∑ v∈S,f v).down F w=P.down F w:=by
  simp [f,Pole.down_place,Finset.sum_ite_eq]
  exact fun h => (hS w h).symm
 have eq:P = ∑ v∈S,f v:=by
  rw [le_antisymm_iff,le_iff hp hp' hQ hQ',le_iff hQ hQ' hp hp']
  simp [e]
 calc
  _=A.depth (∑ v∈S,f v):=congrArg A.depth eq
  _=_:=by
   rw [A.depth_sum pf hf]
   exact Finset.sum_congr rfl fun v _ => A.depth_place F v (Pole.down_nonneg p v)
open scoped Classical in
private lemma split {u:Shift A} (S:Finset (Place F)) (hP:P.IsPin) (hP':P.AtLevel F)
  (hS : ∀ v,P.down F v=if v∈S then 1 else 0)
  (hu : ∀ s : ℝ, 0 ≤ s → A.depth (s • P) = u s) (s : ℝ) :
  ∑ v∈S,A.shiftAt F v s=u s:=by
 classical
 rcases le_total s 0 with hs|hs
 · simp [Shift.of_nonpos _ hs]
 have hp:0≤P:=by
  rw [le_iff Pole.IsPin.zero (Pole.AtLevel.zero _) hP hP']
  simp only [Pole.down_zero,hS]
  intro
  split <;> simp
 rw [← hu s hs,A.depth_eq_sum (smul_nonneg hs hp) (hP.smul s) (hP'.smul s) S]
 · refine Finset.sum_congr rfl fun v hv => ?_
   simp [hS,hv]
 · intro v hv; simp [hS,hv]
lemma sum_shiftAt_eq_shiftBase (F:Level) (v:Place ℚ) (S:Finset (Place F))
  (hS : ∀ w,w∈S ↔ w.below ℚ=v) (s:ℝ):
  ∑ w∈S,A.shiftAt F w s=A.shiftBase v s:=by
 classical
 apply split A S (Pole.isPin_atBase v) (Pole.atLevel_atBase ..) _ (fun _ => A.depth_base v)
 intro w; rw [Pole.down_atBase]
 exact if_congr (hS w).symm rfl rfl
lemma sum_shiftAt_eq_shiftP (F:Level) (p:Nat.Primes) (S:Finset (FPlace F))
  (hS : ∀ v,v∈S ↔ v.p=p) (s:ℝ):
  ∑ v∈S,A.shiftAt F (.finite v) s=A.shiftP p s:=by
 classical
 rw [shiftP, ← A.sum_shiftAt_eq_shiftBase F _ (S.image Place.finite),Finset.sum_image]
 · exact fun _ _ _ _ => Place.finite.inj
 · rintro (v|v)
   · change _ ↔ Place.finite (v.below ℚ)=_
     rw [v.below_rat]
     simp [hS]
   · change _ ↔ Place.infinite _=_
     simp
end CurveBSD.BSD.P2.H.Arith
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H
variable {A:Arith}
variable (T:Tape A)
structure Echo (p:Profile):Prop extends T.Tuned p where
 limit : ∃ ξ,Tendsto (fun w => -cutDeg (T.kernel w p)-w*p.nu) atTop (𝓝 ξ)
def overtone (p:Profile):ℝ:=
 limUnder atTop (fun w => -cutDeg (T.kernel w p)-w*p.nu)
lemma Echo.tendsto {T:Tape A} {p} (hp:T.Echo p):
  Tendsto (fun w => -cutDeg (T.kernel w p)-w*p.nu)
   atTop (𝓝 (T.overtone p)):=by
 obtain ⟨ξ,h⟩:=hp.limit
 rw [overtone,h.limUnder_eq]
 exact h
namespace Choir
structure Arrangement where
 X (w:ℝ) (p:Profile):A.C
 bundle (w p):Bundle (X w p)
 ι (w p):face (T.kernel w p) ⟶ X w p
 φ (r:Nat.Primes) (w v p):X w p ⟶ X v p
 restrict (w p q):X w p ⟶ X w q
variable {T} (S:Arrangement T)
structure Laws (p:Profile):Prop where
 rank (w):P2.H.mass (S.X w p)=p.mu
 degree_ge (w):w*p.nu+T.overtone p≤deg (S.X w p)
 degree {w} (hw:0≤w):deg (S.X w p)=w*p.nu+T.overtone p
 mono_ι (w):Mono (S.ι w p)
 mono_φ (r) {w v} (h:w≤v):Mono (S.φ r w v p)
 self (r w):S.φ r w w p=𝟙 _
 comp (r) {w v u} (h:w≤v) (k:v≤u):
  S.φ r w v p ≫ S.φ r v u p=S.φ r w u p
 commute (r s) {w v u v'} (h:w≤v) (k:v≤u) (e:v-w=u-v'):
  S.φ r w v p ≫ S.φ s v u p=S.φ s w v' p ≫ S.φ r v' u p
 face (r) {w v} (h:w≤v):
  S.ι w p ≫ S.φ r w v p=faceMap (T.radix r w v) _ _ ≫ S.ι v p
 res_self (w):S.restrict w p p=𝟙 _
 res_comp {q t} (hq:T.Echo q) (ht:T.Echo t)
   (le1:q ≤ᵐ[volume] p) (le2:t ≤ᵐ[volume] q) (w):
  S.restrict w p q ≫ S.restrict w q t=S.restrict w p t
 res_φ {q} (hq:T.Echo q) (le:q ≤ᵐ[volume] p)
   (r) {w v} (h:w≤v):
  S.restrict w p q ≫ S.φ r w v q=S.φ r w v p ≫ S.restrict v p q
 res_face {q} (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (w):
  S.ι w p ≫ S.restrict w p q=faceMap (𝟙 _) _ _ ≫ S.ι w q
variable (T)
instance:Nonempty (Arrangement T):=by
 open MonoidalCategory in
 exact ⟨⟨fun _ _ => 𝟙_ _,fun _ _ => inferInstance,
  fun _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ => 0⟩⟩
def arrangement:Arrangement T:=
 Classical.epsilon fun S => ∀ p,T.Echo p → Laws S p
end Choir
open Choir
def slot (w:ℝ) (p:Profile):A.C:=
 (arrangement T).X w p
instance (w p):Bundle (T.slot w p):=
 (arrangement T).bundle w p
def toSlot (w p):face (T.kernel w p) ⟶ T.slot w p:=
 (arrangement T).ι w p
def eval (w p):T.obj w ⟶ T.slot w p:=
 faceπ _ ≫ T.toSlot w p
def slotRadix (r:Nat.Primes) (w v p):T.slot w p ⟶ T.slot v p:=
 (arrangement T).φ r w v p
def slotRestrict (w p q):T.slot w p ⟶ T.slot w q:=
 (arrangement T).restrict w p q
structure Spoken (T:Tape A) (p:Profile):Prop extends T.Echo p where
 small : ∃ x:ℝ, ∀ᵐ z ∂volume,p z≠0 → z.t∈Set.Icc x (x+0.54)
end BSD.P2.Tape
end CurveBSD
end
namespace CurveBSD.BSD.H.Packet
open scoped RealInnerProductSpace
open Real Module Metric Set MeasureTheory WithLp
namespace Slice
abbrev E:=EuclideanSpace ℝ (Fin 3)
abbrev D:=EuclideanSpace ℝ (Fin 2)
abbrev V:=WithLp 2 (ℝ×D)
private lemma coord {u:E} (hu : ‖u‖ = 1):
  ∃ f:E → ℝ×D,MeasurePreserving f volume (volume.prod volume) ∧
   ∀ x,(f x).1=⟪x,u⟫ ∧ ‖x‖^2=(f x).1^2 + ‖(f x).2‖^2:=by
 have dim:finrank ℝ V=3:=by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ×D)).finrank_eq]
  simp [D,finrank_prod]
 let g:=(((stdOrthonormalBasis ℝ V).reindex (finCongr dim)).repr).symm
 let e:V:=toLp 2 (1,0)
 have eq : ‖g u‖ = ‖e‖ := by
  rw [g.norm_map,hu,prod_norm_eq_of_L2]
  simp [e]
 let h:=g.trans (ℝ ∙ (g u-e))ᗮ.reflection
 have hu:h u=e:=Submodule.reflection_sub eq
 refine ⟨ofLp∘h,(volume_preserving_ofLp _ _).comp h.measurePreserving, ?_⟩
 intro x
 refine ⟨?_,?_⟩
 · rw [← h.inner_map_map,hu,prod_inner_apply]
   simp [e]
 · rw [← h.norm_map x,prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
   rfl
def shell (η:ℝ):=closedBall (0:E) (1+η) \ ball 0 1
lemma mem {η x}:x∈shell η ↔ ‖x‖ ∈ Icc 1 (1+η):=by simp [shell,and_comm]
lemma compact (η):IsCompact (shell η):=(isCompact_closedBall ..).diff isOpen_ball
lemma shell_volume {η} (h:0<η):η≤volume.real (shell η):=by
 rw [shell,measureReal_sdiff (ball_subset_closedBall.trans
  (closedBall_subset_closedBall (by linarith))) measurableSet_ball
  (isCompact_closedBall ..).measure_ne_top]
 simp [Measure.real,E,ENNReal.toReal_ofReal (by positivity:(0:ℝ)≤1+η),
  ENNReal.toReal_ofReal (by positivity:0≤π*4/3)]
 have c:1≤π*4/3:=by linarith [two_le_pi]
 linear_combination η*c+π*(8/3)*h.le +
  (4*π)*sq_nonneg η+(π*(4/3))*pow_nonneg h.le 3
private lemma annulus {a b:ℝ} (h:a≤b):
  ∃ s:Set D,IsCompact s∧volume.real s≤(b-a)*4 ∧
   ∀ x, ‖x‖^2∈Icc a b → x∈s:=by
 refine ⟨closedBall 0 (√b) \ ball 0 (√a),(isCompact_closedBall ..).diff isOpen_ball, ?_, ?_⟩
 · rw [measureReal_sdiff (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (sqrt_le_sqrt h))) measurableSet_ball
    (isCompact_closedBall ..).measure_ne_top]
   simp [Measure.real,D,ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt',
    ENNReal.toReal_ofReal pi_pos.le]
   rw [← sub_le_iff_le_add, ← sub_mul]
   apply mul_le_mul _ pi_le_four pi_pos.le (sub_nonneg.mpr h)
   rw [sub_le_iff_le_add]
   exact max_le (by linarith [le_max_left a 0]) (by linarith [le_max_right a 0])
 · intro x hx
   simpa using And.intro (le_sqrt_of_sq_le hx.2) ((sqrt_le_iff).mpr ⟨norm_nonneg _,hx.1⟩)
lemma slice {η} (h:0<η) (h1:η≤1) {a} (ha : |a| ≤ 1)
  {u:E} (hu : ‖u‖ = 1) (s:Set E)
  (sub : ∀ x∈s,x∈shell η ∧ |⟪x,u⟫-a| ≤ 3*η):
  volume.real s≤1000*η^2:=by
 obtain ⟨f,mp,hf⟩:=coord hu
 let I:=Icc (a-3*η) (a+3*η)
 obtain ⟨t,ct,vt,st⟩:=annulus (show 1-a^2-15*η≤1-a^2+18*η by linarith)
 have inc:s⊆f ⁻¹' (I ×ˢ t):=by
  intro x hx
  obtain ⟨m,d⟩:=sub x hx
  rw [← (hf x).1] at d
  rw [mem] at m
  have bound : |(f x).1+a| ≤ 5:=by
   rw [abs_le] at d ha ⊢
   constructor <;> linarith
  have sq : |(f x).1^2-a^2| ≤ 5*(3*η):=by
   rw [sq_sub_sq,abs_mul]
   exact mul_le_mul bound d (abs_nonneg _) (by norm_num)
  refine ⟨?_,st _ ?_⟩
  · rw [abs_le] at d
    constructor <;> linarith
  · have sqx:1 ≤ ‖x‖^2 ∧ ‖x‖^2≤1+3*η:=by
     constructor <;> nlinarith only [m.1,m.2,h,h1]
    constructor <;> linarith only [abs_le.mp sq,sqx,(hf x).2]
 have c:IsCompact (I ×ˢ t):=isCompact_Icc.prod ct
 refine (measureReal_mono inc (by
  rw [mp.measure_preimage c.measurableSet.nullMeasurableSet]
  exact c.measure_ne_top)).trans ?_
 rw [mp.measureReal_preimage c.measurableSet.nullMeasurableSet,measureReal_prod_prod,
  volume_real_Icc_of_le (by linarith)]
 linear_combination 6*η*vt+208*sq_nonneg η
lemma cover {η} (h:0<η):
  ∃ k, ∃ n:Fin k → E,(∀ i, ‖n i‖ = 1)∧shell η ⊆ ⋃ i,ball (n i) (2*η):=by
 let f (u:{u:E // ‖u‖ = 1}):=ball u.val (2*η)
 have sub:shell η ⊆ ⋃ u,f u:=by
  intro x hx
  obtain ⟨l,r⟩:=mem.mp hx
  have p:0 < ‖x‖ := by linarith
  let n := ‖x‖⁻¹•x
  have eq : ‖n‖ = 1:=by
   rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ p.ne']
  refine mem_iUnion.mpr ⟨⟨n,eq⟩,?_⟩
  change dist x n<2*η
  have e:(‖x‖-1)•n=x-n:=by
   rw [sub_smul,one_smul,smul_inv_smul₀ p.ne']
  rw [dist_eq_norm, ← e,norm_smul,eq,Real.norm_of_nonneg (sub_nonneg.mpr l)]
  linarith
 obtain ⟨t,ct⟩:=(compact η).elim_finite_subcover f (fun _ => isOpen_ball) sub
 let e:=Fintype.equivFin t
 refine ⟨_,fun i => (e.symm i).val.val,fun i => (e.symm i).val.prop,?_⟩
 intro x hx
 obtain ⟨u,hu,b⟩:=mem_iUnion₂.mp (ct hx)
 exact mem_iUnion.mpr ⟨e ⟨u,hu⟩,by simpa [f] using b⟩
lemma weights {η} (h:0<η) (h1:η≤1):
  ∃ k, ∃ n:Fin k → E, ∃ w:Fin k → ℝ,(∀ i, ‖n i‖ = 1) ∧
   (∀ i,0≤w i) ∧ ∑ i,w i=1 ∧
   ∀ (S:Finset (Fin k)) (u:E), ‖u‖ = 1 →
    (∀ i∈S, ∀ j∈S,⟪n i,u⟫-⟪n j,u⟫≤η) →
    ∑ i∈S,w i≤1000*η:=by
 obtain ⟨k,n,unit,cov⟩:=cover h
 let f i:=shell η∩ball (n i) (2*η)
 let g:=disjointed f
 have gm (i):MeasurableSet (g i):=by
  have fm (j):MeasurableSet (f j):=(compact η).measurableSet.inter measurableSet_ball
  unfold g
  rw [disjointed_eq_inter_compl]
  exact (fm i).inter (.iInter fun j => .iInter fun _ => (fm j).compl)
 have sub (i):g i⊆f i:=disjointed_le f i
 have fin (i):volume (g i)≠⊤:=measure_ne_top_of_subset
  ((sub i).trans inter_subset_left) (compact η).measure_ne_top
 have vol:=shell_volume h
 have pos:=h.trans_le vol
 refine ⟨k,n,fun i => volume.real (g i)/volume.real (shell η),unit,fun _ =>
  div_nonneg measureReal_nonneg pos.le, ?_, ?_⟩
 · rw [← Finset.sum_div, ← measureReal_iUnion_fintype (disjoint_disjointed f) gm fin,
    iUnion_disjointed, ← inter_iUnion,inter_eq_self_of_subset_left cov,div_self pos.ne']
 · intro S u hu narrow
   rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
   · rw [Finset.sum_empty]; positivity
   dsimp only
   rw [← Finset.sum_div,div_le_iff₀ pos, ← measureReal_biUnion_finset
    (fun _ _ _ _ ne => disjoint_disjointed f ne) (fun i _ => gm i) (fun i _ => fin i)]
   have cs (x) : |⟪x,u⟫| ≤ ‖x‖ := by simpa [hu] using abs_real_inner_le_norm x u
   refine (slice h h1 ((cs (n j)).trans_eq (unit j)) hu _ ?_).trans ?_
   · intro x hx
     obtain ⟨i,hi,b⟩:=mem_iUnion₂.mp hx
     obtain ⟨m,l⟩:=sub i b
     rw [mem_ball,dist_eq_norm] at l
     have d:=(cs _).trans l.le
     rw [inner_sub_left,abs_le] at d
     exact ⟨m,abs_le.mpr (by
      constructor <;> linarith only [d,narrow i hi j hj,narrow j hj i hi])⟩
   · linear_combination (1000*η)*vol
end Slice
open scoped Classical in
structure Spread (e:Axis) (η:ℝ) where
 k:ℕ
 n:Fin k → Axis
 perp (i):⟪e.val,(n i).val⟫=0
 w:Fin k → ℝ
 nn : ∀ i,0≤w i
 one : ∑ i,w i=1
 incidence (u:Frame) {t:ℝ} (ht:1≤t) (q:Plane):
  (∑ i,if q∈(Sector.slab (u.turn e) (u.turn (n i)) t (t+η)).region then w i else 0)
   ≤ 1000*η
lemma spread (e:Axis) {η:ℝ} (h:0<η) (h1:η≤1):
  Nonempty (Spread e η):=by
 classical
 obtain ⟨k,n,w,unit,nn,one,spread⟩:=Slice.weights h h1
 have ne:e.val≠0:=norm_ne_zero_iff.mp (by rw [e.prop]; norm_num)
 let P:=(ℝ ∙ e.val)ᗮ
 have:Fact (finrank ℝ Base=3+1):=⟨finrank_euclideanSpace_fin⟩
 let f:Slice.E ≃ₗᵢ[ℝ] P:=
  (OrthonormalBasis.fromOrthogonalSpanSingleton _ ne).repr.symm
 let g:=P.subtypeₗᵢ.comp f.toLinearIsometry
 let N (i):Axis:=⟨g (n i),(g.norm_map _).trans (unit i)⟩
 have perp (i):⟪e.val,(N i).val⟫=0:=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (f (n i)).prop
 refine ⟨⟨k,N,perp,w,nn,one,?_⟩⟩
 intro u t ht q
 rw [← Finset.sum_filter]
 let S:=Finset.univ.filter fun i =>
  q∈(Sector.slab (u.turn e) (u.turn (N i)) t (t+η)).region
 change ∑ i∈S,w i≤_
 let v:=(horizontal (u.turn e) q)⁻¹•adj
  (Base.plane.comp (u.toLinearIsometry.comp g)) q
 have bound i (hi:i∈S):⟪n i,v⟫∈Icc t (t+η):=by
  rw [real_inner_smul_right,inner_adj,mul_comm, ← div_eq_mul_inv]
  exact (Sector.mem_slab.mp (Finset.mem_filter.mp hi).2).2
 rcases S.eq_empty_or_nonempty with empty|⟨k,hk⟩
 · rw [empty,Finset.sum_empty]; positivity
 have large:1 ≤ ‖v‖ := calc
  1≤⟪n k,v⟫:=ht.trans (bound k hk).1
  _ ≤ ‖v‖ := by simpa [unit] using real_inner_le_norm (n k) v
 have pos:=one_pos.trans_le large
 refine spread S (‖v‖⁻¹•v) (by
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pos.ne']) ?_
 intro i hi j hj
 simp only [real_inner_smul_right]
 rw [← mul_sub,inv_mul_le_iff₀ pos]
 linear_combination (bound i hi).2+(bound j hj).1+η*large
end H.Packet
namespace P7
open SharedCat
universe u
inductive Rich : ∀ (Z:Type u) [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z],Prop
 | sub (C:Type u) [CategoryTheory.SmallCategory C] [CategoryTheory.Abelian C]
    [Length C] [Length.Complete C] (V:C):Rich (CategoryTheory.Subobject V)
structure Plane (X:Type u) [CompleteLattice X] [MetricSpace X] [LengthLattice X] where
 Y:Type u
 [latticeY:CompleteLattice Y]
 [metricY:MetricSpace Y]
 [lengthY:LengthLattice Y]
 [completeY:CompleteSpace Y]
 Z:Type u
 [latticeZ:CompleteLattice Z]
 [metricZ:MetricSpace Z]
 [lengthZ:LengthLattice Z]
 [completeZ:CompleteSpace Z]
 topX:size (⊤:X)=1
 topY:size (⊤:Y)=1
 topZ:size (⊤:Z)=1
 cylX:BoundedLatticeHom X Z
 cylY:BoundedLatticeHom Y Z
 independent (x:X) (y:Y):size (cylX x⊓cylY y)=size x*size y
 rich:Rich Z
namespace Plane
noncomputable instance projection2751L48p1:BsdAux.TypeOf (@latticeY) := @latticeY
noncomputable instance projection2751L48p2:BsdAux.TypeOf (@metricY) := @metricY
noncomputable instance projection2751L48p3:BsdAux.TypeOf (@lengthY) := @lengthY
noncomputable instance projection2751L48p4:BsdAux.TypeOf (@completeY) := @completeY
noncomputable instance projection2751L48p5:BsdAux.TypeOf (@latticeZ) := @latticeZ
noncomputable instance projection2751L48p6:BsdAux.TypeOf (@metricZ) := @metricZ
noncomputable instance projection2751L48p7:BsdAux.TypeOf (@lengthZ) := @lengthZ
noncomputable instance projection2751L48p8:BsdAux.TypeOf (@completeZ) := @completeZ
variable {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X] (P:Plane X)
def block (x:X) (y:P.Y):P.Z:=P.cylX x⊔P.cylY y
end Plane
structure Arena (X:Type u) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (α:Type) (n:ℝ) extends Plane X where
 level (h:ℝ) (o:Obs α) (s:ℝ):Y
 level_antitone (h:ℝ) (o:Obs α):Antitone (level h o)
 level_int (h:ℝ) (hh:0≤h) (o:Obs α):
  ∫ s in -h..h,size (level h o s)=h
 level_error (h:ℝ) (hh:0≤h) (o p:Obs α) (d:ℕ)
  (h₁:o.ListBound p d) (h₂:p.ListBound o d):
  (∫ s in -h..h,dist (level h o s) (level h p s))
   ≤ 2*Real.sqrt (Real.log d/Real.log 2/n)
 action (e:Equiv.Perm α):Z ≃o Z
 action_size (e:Equiv.Perm α) (z:Z):size (action e z)=size z
 action_block (e:Equiv.Perm α) (x:X) (h:ℝ) (o:Obs α) (s:ℝ):
  action e (toPlane.block x (level h o s))=toPlane.block x (level h (o.comap e) s)
namespace Arena
variable {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {α:Type} {n:ℝ} (A:Arena X α n)
def reading (h:ℝ) {ι:Type*} [Fintype ι] (S:ι → X) (o:ι → Obs α) (s:ℝ):A.Z:=
 Finset.univ.inf (fun i => A.block (S i) (A.level h (o i) s))
end Arena
end CurveBSD.BSD.P7
section
open CategoryTheory
namespace CurveBSD.BSD.SharedCat.TensorOpposite
open CategoryTheory Limits MonoidalCategory BraidedCategory Functor
 LaxMonoidal OplaxMonoidal Monoidal
variable {C D:Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
instance [SymmetricCategory C]:SymmetricCategory Cᵒᵖ where
 symmetry X Y:=congrArg Quiver.Hom.op (SymmetricCategory.symmetry X.unop Y.unop)
instance [TensorExact C]:TensorExact Cᵒᵖ where
 leftColim X:=preservesFiniteColimits_op (tensorLeft X.unop)
 rightColim X:=preservesFiniteColimits_op (tensorRight X.unop)
 flat X:={
  leftLim:=preservesFiniteLimits_op (tensorLeft X.unop)
  rightLim:=preservesFiniteLimits_op (tensorRight X.unop) }
instance [BraidedCategory C]:(opOp C).Braided where
 braided _ _:=(Category.id_comp _).trans (Category.comp_id _).symm
instance [BraidedCategory C]:(unopUnop C).Braided where
 braided _ _:=(Category.id_comp _).trans (Category.comp_id _).symm
omit [MonoidalCategory D] in
lemma reassoc₃ {A B C' B' C'' Z:D}
  {f:A ⟶ B} {g:B ⟶ C'} {h:C' ⟶ Z}
  {i:A ⟶ B'} {j:B' ⟶ C''} {k:C'' ⟶ Z}
  (e:f ≫ g ≫ h=i ≫ j ≫ k):
  (f ≫ g) ≫ h=(i ≫ j) ≫ k:=by simpa
omit [MonoidalCategory D] in
lemma reassoc₁ {A B C' Z:D} {s:A ⟶ Z}
  {f:A ⟶ B} {g:B ⟶ C'} {h:C' ⟶ Z}
  (e:s=f ≫ g ≫ h):
  s=(f ≫ g) ≫ h:=by simpa
variable (F:C ⥤ D)
instance [F.OplaxMonoidal]:F.op.LaxMonoidal where
 ε:=(η F).op
 μ X Y:=(δ F X.unop Y.unop).op
 μ_natural_left f Z:=congrArg Quiver.Hom.op (δ_natural_left F f.unop Z.unop)
 μ_natural_right Z f:=congrArg Quiver.Hom.op (δ_natural_right F Z.unop f.unop)
 associativity X Y Z:=congrArg Quiver.Hom.op (reassoc₃
  (OplaxMonoidal.associativity_inv F X.unop Y.unop Z.unop).symm)
 left_unitality X:=congrArg Quiver.Hom.op (reassoc₁ (oplax_left_unitality F X.unop))
 right_unitality X:=congrArg Quiver.Hom.op (reassoc₁ (oplax_right_unitality F X.unop))
instance [F.LaxMonoidal]:F.op.OplaxMonoidal where
 η:=(ε F).op
 δ X Y:=(μ F X.unop Y.unop).op
 δ_natural_left f Z:=congrArg Quiver.Hom.op (μ_natural_left F f.unop Z.unop)
 δ_natural_right Z f:=congrArg Quiver.Hom.op (μ_natural_right F Z.unop f.unop)
 oplax_associativity X Y Z:=congrArg Quiver.Hom.op (reassoc₃
  (LaxMonoidal.associativity_inv F X.unop Y.unop Z.unop).symm)
 oplax_left_unitality X:=congrArg Quiver.Hom.op (reassoc₁ (LaxMonoidal.left_unitality F X.unop))
 oplax_right_unitality X:=
  congrArg Quiver.Hom.op (reassoc₁ (LaxMonoidal.right_unitality F X.unop))
instance [F.Monoidal]:F.op.Monoidal where
 ε_η:=congrArg Quiver.Hom.op (ε_η F)
 η_ε:=congrArg Quiver.Hom.op (η_ε F)
 μ_δ X Y:=congrArg Quiver.Hom.op (μ_δ F X.unop Y.unop)
 δ_μ X Y:=congrArg Quiver.Hom.op (δ_μ F X.unop Y.unop)
lemma braid_δ [BraidedCategory C] [BraidedCategory D] [F.Braided] (X Y:C):
  F.map (β_ X Y).hom ≫ δ F Y X=δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom:=by
 rw [F.map_braiding,Category.assoc,Category.assoc,μ_δ,Category.comp_id]
instance [BraidedCategory C] [BraidedCategory D] [F.Braided]:F.op.Braided where
 braided X Y:=congrArg Quiver.Hom.op (braid_δ F Y.unop X.unop)
end CurveBSD.BSD.SharedCat.TensorOpposite
end
section
universe v v' v'' u u' u''
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Functor
namespace CurveBSD
open CurveBSD
namespace CategoryTheory.Functor
open CategoryTheory CategoryTheory.Functor
open Limits Subobject
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {D:Type u'} [Category.{v'} D] [Abelian D]
variable {E:Type u''} [Category.{v''} E] [Abelian E]
variable {X Y:C}
def SubobjectSurjective (F:C ⥤ D):Prop:=
 ∀ X:C,Function.Surjective (fmap (X:=X) F)
namespace SubobjectSurjective
variable {F:C ⥤ D}
omit [Abelian C] in
lemma comp {G:D ⥤ E} [G.PreservesEpimorphisms]
  (h:F.SubobjectSurjective) (h':G.SubobjectSurjective):
  (F ⋙ G).SubobjectSurjective:=by
 intro X S
 obtain ⟨T,rfl⟩:=h' (F.obj X) S
 obtain ⟨S,rfl⟩:=h X T
 exact ⟨S,fmap_comp ..⟩
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
private lemma extend {S T:ShortComplex D} (hS:S.ShortExact) (hT:T.ShortExact)
  (a:S.X₁ ≅ T.X₁) (b:S.X₂ ≅ T.X₂) (w:a.hom ≫ T.f=S.f ≫ b.hom):
  ∃ c:S.X₃ ≅ T.X₃,b.hom ≫ T.g=S.g ≫ c.hom:=by
 have:=hS.epi_g
 have:=hT.epi_g
 have w':a.inv ≫ S.f=T.f ≫ b.inv:=by
  rw [← cancel_epi a.hom,Iso.hom_inv_id_assoc, ← Category.assoc,w]
  simp
 let h:=hS.exact.desc (b.hom ≫ T.g) (by rw [← Category.assoc, ← w]; simp)
 let i:=hT.exact.desc (b.inv ≫ S.g) (by rw [← Category.assoc, ← w']; simp)
 have hh:S.g ≫ h=b.hom ≫ T.g:=hS.exact.g_desc _ _
 have hi:T.g ≫ i=b.inv ≫ S.g:=hT.exact.g_desc _ _
 refine ⟨⟨h,i, ?_, ?_⟩,hh.symm⟩
 · rw [← cancel_epi S.g, ← Category.assoc,hh,Category.assoc,hi]
   simp
 · rw [← cancel_epi T.g, ← Category.assoc,hi,Category.assoc,hh]
   simp
omit [Abelian C] [PreservesFiniteColimits F] in
lemma of_mono (h:F.SubobjectSurjective) {A:D}
  (f:A ⟶ F.obj X) [Mono f]:
  ∃ (S:Subobject X) (e:F.obj S ≅ A),e.hom ≫ f=F.map S.arrow:=by
 obtain ⟨S,hS⟩:=h X (Subobject.mk f)
 rw [fmap_eq_mk] at hS
 exact ⟨S,isoOfMkEqMk _ _ hS,ofMkLEMk_comp hS.le⟩
lemma exists_subobject_shortExact (h:F.SubobjectSurjective)
  {T:ShortComplex D} (hT:T.ShortExact) (b:F.obj X ≅ T.X₂):
  ∃ (S:Subobject X) (a:F.obj S ≅ T.X₁) (c:F.obj S.quot ≅ T.X₃),
   a.hom ≫ T.f=F.map S.arrow ≫ b.hom ∧
   b.hom ≫ T.g=F.map S.proj ≫ c.hom:=by
 have:=hT.mono_f
 obtain ⟨S,a,ha⟩:=h.of_mono (T.f ≫ b.inv)
 have w:a.hom ≫ T.f=F.map S.arrow ≫ b.hom:=by rw [← ha]; simp
 obtain ⟨c,hc⟩:=extend ((ShortComplex.ShortExact.mk'
  (ShortComplex.exact_cokernel S.arrow)
  (inferInstanceAs (Mono S.arrow)) (inferInstanceAs (Epi S.proj))).map_of_exact F)
  hT a b w
 exact ⟨S,a,c,w,hc⟩
omit [PreservesFiniteColimits F] in
lemma exists_graph (h:F.SubobjectSurjective) (f:F.obj X ⟶ F.obj Y):
  ∃ S:Subobject (X ⊞ Y),IsIso (F.map (S.arrow ≫ biprod.fst)) ∧
   F.map (S.arrow ≫ biprod.fst) ≫ f=F.map (S.arrow ≫ biprod.snd):=by
 let g:F.obj X ⟶ F.obj (X ⊞ Y):=F.map biprod.inl+f ≫ F.map biprod.inr
 have h₁:g ≫ F.map biprod.fst=𝟙 _:=by simp [g, ← F.map_comp]
 have h₂:g ≫ F.map biprod.snd=f:=by simp [g, ← F.map_comp]
 have:=mono_of_mono_fac h₁
 obtain ⟨S,a,ha⟩:=h.of_mono g
 refine ⟨S, ?_⟩
 rw [F.map_comp,F.map_comp, ← ha,Category.assoc,h₁,Category.comp_id,
  Category.assoc,h₂]
 exact ⟨inferInstance,rfl⟩
omit [PreservesFiniteColimits F] in
lemma exists_roof (h:F.SubobjectSurjective) (f:F.obj X ⟶ F.obj Y):
  ∃ (Z:C) (s:Z ⟶ X) (g:Z ⟶ Y),IsIso (F.map s)∧F.map s ≫ f=F.map g:=by
 obtain ⟨_,h'⟩:=h.exists_graph f
 exact ⟨_,_,_,h'⟩
omit [PreservesFiniteColimits F] in
lemma full (h:F.SubobjectSurjective) [F.ReflectsIsomorphisms]:F.Full where
 map_surjective f:=by
  obtain ⟨Z,s,g,hs,hsg⟩:=h.exists_roof f
  have:IsIso s:=isIso_of_reflects_iso s F
  exact ⟨CategoryTheory.inv s ≫ g,by rw [F.map_comp, ← hsg, ← Category.assoc, ← F.map_comp]; simp⟩
omit [PreservesFiniteLimits F] in
lemma of_exists_roof [F.EssSurj]
  (h : ∀ {X Y:C} (f:F.obj X ⟶ F.obj Y),
   ∃ (Z:C) (s:Z ⟶ X) (g:Z ⟶ Y),IsIso (F.map s)∧F.map s ≫ f=F.map g):
  F.SubobjectSurjective:=by
 intro X S
 obtain ⟨_,s,g,hs,hsg⟩:=h ((F.objObjPreimageIso S).hom ≫ S.arrow)
 use imageSubobject g
 rw [fmap_image, ← hsg,image_comp_epi,image_comp_epi,imageSubobject_mono,mk_arrow]
omit [PreservesFiniteColimits F] in
lemma full_of_faithful (h:F.SubobjectSurjective) [F.Faithful]:F.Full:=by
 have:F.ReflectsIsomorphisms:=
  ⟨fun f _ => (isIso_iff_mono_and_epi f).mpr
   ⟨F.mono_of_mono_map inferInstance,F.epi_of_epi_map inferInstance⟩⟩
 exact h.full
omit [PreservesFiniteLimits F] in
lemma of_isLocalization (W:MorphismProperty C) [W.HasRightCalculusOfFractions]
  [F.IsLocalization W]:F.SubobjectSurjective:=by
 have:=Localization.essSurj F W
 apply of_exists_roof
 intro _ _ f
 obtain ⟨φ,rfl⟩:=Localization.exists_rightFraction F W f
 exact ⟨_,φ.s,φ.f,Localization.inverts F W _ φ.hs,φ.map_s_comp_map _ _⟩
end SubobjectSurjective
namespace SubobjectSurjective
omit [Abelian C] in
lemma of_comp (F:C ⥤ D) [F.EssSurj] {G:D ⥤ E} [G.PreservesEpimorphisms]
  (h:(F ⋙ G).SubobjectSurjective):G.SubobjectSurjective:=by
 intro Y S
 let e:=F.objObjPreimageIso Y
 obtain ⟨T,hT⟩:=h (F.objPreimage Y) (S.pull (G.map e.hom))
 rw [fmap_comp] at hT
 refine ⟨(T.fmap F).push e.hom, ?_⟩
 rw [fmap_push,hT]
 exact push_pull_of_epi (G.map e.hom) S
end SubobjectSurjective
end CategoryTheory.Functor
namespace BSD.SharedCat.Serre
open CategoryTheory CategoryTheory Limits
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {D:Type u'} [Category.{v'} D] [Abelian D]
variable (F:C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
lemma faithful_of_detects_zero (h : ∀ X,IsZero (F.obj X) → IsZero X):F.Faithful where
 map_injective {X Y f g} e:=by
  have:=F.additive_of_preserves_binary_products
  let i:=image.ι (f-g)
  have hi:F.map i=0:=by
   rw [← cancel_epi (F.map (factorThruImage (f-g))), ← F.map_comp,comp_zero]
   simp [i,e]
  have hz:IsZero (F.obj (image (f-g))):=(IsZero.iff_id_eq_zero _).mpr
   ((cancel_mono (F.map i)).mp (by rw [hi]; simp))
  exact sub_eq_zero.mp ((image.fac (f-g)).symm.trans (by
   rw [(h _ hz).eq_of_src (image.ι _) 0,comp_zero]))
variable (P:ObjectProperty C) [P.IsSerreClass]
open Localization.Construction ObjectProperty.SerreClassLocalization
lemma subobjectSurjective:(P.isoModSerre.Q).SubobjectSurjective:=
 .of_isLocalization (P.isoModSerre)
lemma lift_faithful (hF:(P.isoModSerre).IsInvertedBy F) (h : ∀ X,IsZero (F.obj X) → P X):
  (lift F hF).Faithful:=by
 apply faithful_of_detects_zero
 intro X
 induction X using Serre.ind with | obj X =>
  exact fun hx => (isZero_obj_iff (P.isoModSerre.Q) P X).mpr (h X hx)
omit [PreservesFiniteLimits F] in
lemma lift_subobjectSurjective (hF:(P.isoModSerre).IsInvertedBy F) (h:F.SubobjectSurjective):
  (lift F hF).SubobjectSurjective:=by
 apply Functor.SubobjectSurjective.of_comp (P.isoModSerre.Q)
 rwa [fac]
lemma lift_full (hF:(P.isoModSerre).IsInvertedBy F) (h : ∀ X,IsZero (F.obj X) → P X)
  (hs:F.SubobjectSurjective):(lift F hF).Full:=by
 have:=lift_faithful F P hF h
 exact (lift_subobjectSurjective F P hF hs).full_of_faithful
lemma isLocalization_iff:
  F.IsLocalization (P.isoModSerre) ↔ F.EssSurj∧F.SubobjectSurjective ∧
   ∀ X,IsZero (F.obj X) ↔ P X:=by
 constructor
 · intro _
   have:=F.additive_of_preserves_binary_products
   exact ⟨Localization.essSurj F (P.isoModSerre), .of_isLocalization (P.isoModSerre),isZero_obj_iff F P⟩
 · rintro ⟨_,hs,hk⟩
   have h:=inverts_of_kills P F fun X => (hk X).mpr
   have:=lift_faithful F P h fun X => (hk X).mp
   have:=lift_full F P h (fun X => (hk X).mp) hs
   have:(lift F h).EssSurj:=
    ⟨fun Y => ⟨(P.isoModSerre.Q).obj (F.objPreimage Y),⟨F.objObjPreimageIso Y⟩⟩⟩
   exact ⟨h,{}⟩
end BSD.SharedCat.Serre
end CurveBSD
end
end
