import Conjectures.Goldbach.Bsd386Dispersion.Volume012
import Conjectures.Goldbach.Bsd386Dispersion.Volume017
import Conjectures.Goldbach.Bsd386Dispersion.Volume024
import Conjectures.Goldbach.Bsd386Dispersion.Volume026
import Conjectures.Goldbach.Bsd386Dispersion.Volume028
import Conjectures.Goldbach.Bsd386Dispersion.Volume029
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Algebra.Polynomial.Expand
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CurveBSD
namespace CurveBSD
open CurveBSD
open Set Filter MeasureTheory
variable {E F J:Type*}
namespace VariationBound
section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma exp_smul {f:ℝ → E} {a K C:ℝ}
  (hf:VariationBound f univ C) (hi:Integrable f)
  (hK:0≤K) (hs : ∀ x,f x≠0 → Real.exp (a*x)≤K):
  VariationBound (fun x ↦ Real.exp (a*x)•f x) univ (2*K * C):=by
 let g:=fun x ↦ min (Real.exp (a*x)) K
 have h0 (x):0≤g x:=le_min (Real.exp_pos _).le hK
 have hg:VariationBound g univ K:=by
  rw [← sub_zero K]
  rcases le_total 0 a with ha | ha
  · refine MonotoneOn.variationBound ?_ hK (fun x _ ↦ h0 x) (fun _ _ ↦ min_le_right ..)
    intro x _ y _ hxy
    unfold g
    gcongr
  · refine AntitoneOn.variationBound ?_ hK (fun x _ ↦ h0 x) (fun _ _ ↦ min_le_right ..)
    intro x _ y _ hxy
    exact min_le_min (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy ha)) le_rfl
 have hbd (x) (_:x ∈ @univ ℝ) : ‖g x‖ ≤ K:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (h0 x)]
  exact min_le_right ..
 rw [show 2*K * C=C*K+K * C by ring]
 refine (hg.smul hf hK hf.nonneg hbd (fun _ _ ↦ hf.norm_le_of_integrable hi _)).congr ?_
 intro x _
 by_cases hx:f x=0
 · simp [hx]
 · simp only [g,min_eq_left (hs x hx)]
end
lemma exp_mul {f:ℝ → ℝ} {a K C:ℝ}
  (hf:VariationBound f univ C) (hi:Integrable f)
  (hK:0≤K) (hs : ∀ x,f x≠0 → Real.exp (a*x)≤K):
  VariationBound (fun x ↦ Real.exp (a*x)*f x) univ (2*K * C):=
 hf.exp_smul hi hK hs
end VariationBound
lemma BoundedVariationOn.exp_mul {f:ℝ → ℝ} (hf:BoundedVariationOn f univ)
  (hc:HasCompactSupport f) (a:ℝ):
  BoundedVariationOn (fun x ↦ Real.exp (a*x)*f x) univ:=
 hf.contDiff_mul hc (by fun_prop) le_rfl
lemma BoundedVariationOn.cexp_mul {f:ℝ → ℂ} (hf:BoundedVariationOn f univ)
  (hc:HasCompactSupport f) (z:ℂ):
  BoundedVariationOn (fun x:ℝ ↦ Complex.exp (z*x)*f x) univ:=
 hf.contDiff_mul hc ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp) le_rfl
namespace BSD.P1
namespace BVTest
section
variable [NormedAddCommGroup E] {f h:J → ℝ → E}
lemma zero:BVTest (0:J → ℝ → E):=
 ⟨fun _ ↦ HasCompactSupport.zero,fun _ ↦ BoundedVariationOn.const 0 _⟩
lemma add (hf:BVTest f) (hh:BVTest h):BVTest (f+h):=
 ⟨fun j ↦ (hf.compact j).add (hh.compact j),fun j ↦ (hf.bv j).add (hh.bv j)⟩
lemma sub (hf:BVTest f) (hh:BVTest h):BVTest (f-h):=
 ⟨fun j ↦ (hf.compact j).sub (hh.compact j),fun j ↦ (hf.bv j).sub (hh.bv j)⟩
lemma smul [NormedAddCommGroup F] [SMulZeroClass F E] [IsBoundedSMul F E]
  (hf:BVTest f) (c:F):BVTest (c•f):=
 ⟨fun j ↦ (hf.compact j).smul_left (f:=fun _ ↦ c),fun j ↦ (hf.bv j).const_smul c⟩
lemma sum {ι:Type*} {s:Finset ι} {f:ι → J → ℝ → E}
  (hf : ∀ i∈s,BVTest (f i)):BVTest (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact zero
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]
   exact (hf _ (Finset.mem_insert_self _ _)).add
    (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
lemma reindex {J':Type*} (hf:BVTest f) (φ:J' → J):BVTest (fun j ↦ f (φ j)):=
 ⟨fun _ ↦ hf.compact _,fun _ ↦ hf.bv _⟩
lemma comp_add (hf:BVTest f) (a:ℝ):BVTest (fun j x ↦ f j (x+a)):=
 ⟨fun j ↦ (hf.compact j).comp_homeomorph (.addRight a),
  fun j ↦ (hf.bv j).comp_mono (fun _ _ h ↦ by gcongr)⟩
lemma integrable (hf:BVTest f) (j:J):Integrable (f j):=
 CurveBSD.BoundedVariationOn.integrable (hf.bv j) (hf.compact j)
lemma norm (hf:BVTest f):BVTest (fun j x ↦ ‖f j x‖):=
 ⟨fun j ↦ (hf.compact j).comp_left (g:=fun x ↦ ‖x‖) (by simp),fun j ↦ (hf.bv j).norm⟩
lemma exists_variationBound [Finite J] (hf:BVTest f):
  ∃ C,0≤C ∧ ∀ j,VariationBound (f j) univ C:=by
 choose c hc using fun j ↦ (hf.bv j).exists_variationBound
 obtain ⟨a,ha⟩:=(finite_range c).bddAbove
 exact ⟨max a 0,le_max_right .., fun j ↦
  (hc j).mono (le_trans (ha (mem_range_self j)) (le_max_left ..))⟩
lemma exists_bound [Finite J] (hf:BVTest f):
  ∃ C,0≤C ∧ ∀ j x, ‖f j x‖ ≤ C:=by
 obtain ⟨C,hC,h⟩:=hf.exists_variationBound
 exact ⟨C,hC,fun j ↦ (h j).norm_le_of_compact (hf.compact j)⟩
lemma exists_support [Finite J] (hf:BVTest f):
  ∃ R,0≤R ∧ ∀ j x,f j x≠0 → |x| ≤ R:=by
 obtain ⟨r,hr⟩:=(Metric.isBounded_iff_subset_closedBall 0).mp
  (isCompact_iUnion hf.compact).isBounded
 exact ⟨max r 0,le_max_right .., fun j x h ↦ le_trans
  (by simpa using hr (mem_iUnion.mpr ⟨j,subset_tsupport _ h⟩))
  (le_max_left _ _)⟩
end
lemma mul [NormedRing E] {f h:J → ℝ → E} (hf:BVTest f) (hh:BVTest h):
  BVTest (f*h):=
 ⟨fun j ↦ (hf.compact j).mul_right,fun j ↦ CurveBSD.BoundedVariationOn.mul (hf.bv j) (hh.bv j)⟩
lemma integrable_norm_sq [NormedAddCommGroup E] {f:J → ℝ → E} (hf:BVTest f) (j:J):
  Integrable (fun x ↦ ‖f j x‖ ^ 2):=by
 simp only [sq]
 exact (hf.norm.mul hf.norm).integrable j
lemma ofReal {f:J → ℝ → ℝ} (hf:BVTest f):
  BVTest (fun j x ↦ (f j x:ℂ)):=
 ⟨fun j ↦ (hf.compact j).comp_left Complex.ofReal_zero,fun j ↦ (hf.bv j).ofReal⟩
lemma exp_mul {f:J → ℝ → ℝ} (hf:BVTest f) (a:ℝ):
  BVTest (fun j x ↦ Real.exp (a*x)*f j x):=
 ⟨fun j ↦ (hf.compact j).mul_left (f:=fun x ↦ Real.exp (a*x)),
  fun j ↦ (hf.bv j).exp_mul (hf.compact j) a⟩
lemma cexp_mul {f:J → ℝ → ℂ} (hf:BVTest f) (z:ℂ):
  BVTest (fun j (x:ℝ) ↦ Complex.exp (z*x)*f j x):=
 ⟨fun j ↦ (hf.compact j).mul_left (f:=fun x:ℝ ↦ Complex.exp (z*x)),
  fun j ↦ (hf.bv j).cexp_mul (hf.compact j) z⟩
end BVTest
variable [Finite J] {f h:J → ℝ → ℝ}
@[simp]
lemma mass_zero (a:ℝ):mass (0:J → ℝ → ℝ) a=0:=by
 let:=Fintype.ofFinite J
 simp [mass_def]
lemma mass_smul (c:ℝ) (f:J → ℝ → ℝ) (a:ℝ):mass (c•f) a=c*mass f a:=by
 let:=Fintype.ofFinite J
 simp only [mass_def,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul,
  ← Finset.mul_sum]
lemma BVTest.mass_add (hf:BVTest f) (hh:BVTest h) (a:ℝ):
  mass (f+h) a=mass f a+mass h a:=by
 let:=Fintype.ofFinite J
 simp only [mass_def,Pi.add_apply,mul_add]
 rw [← mul_add, ← Finset.sum_add_distrib]
 exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦
  integral_add ((hf.exp_mul a).integrable j) ((hh.exp_mul a).integrable j))
lemma BVTest.mass_sum {ι:Type*} {s:Finset ι} {f:ι → J → ℝ → ℝ}
  (hf : ∀ i∈s,BVTest (f i)) (a:ℝ):
  mass (∑ i∈s,f i) a = ∑ i∈s,mass (f i) a:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   have hs : ∀ j∈s,BVTest (f j):=fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
   rw [Finset.sum_insert hi,Finset.sum_insert hi,
    (hf _ (Finset.mem_insert_self _ _)).mass_add (sum hs),ih hs]
end BSD.P1
end CurveBSD
end
section
open CurveBSD
namespace CurveBSD.BSD.Common
open CurveBSD
open scoped RepNotation
variable {k G V W:Type*} [Field k] [Group G]
 [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {ρ:Representation k G V} {σ:Representation k G W}
variable {ι:Type*} {X:ι → Type*} [∀ i,AddCommGroup (X i)] [∀ i,Module k (X i)]
lemma charpoly_eq_intertwine
  [FiniteDimensional k V] [FiniteDimensional k W]
  (e:V ≃ₗ[k] W) {f:Module.End k V} {g:Module.End k W}
  (h : ∀ x,e (f x)=g (e x)):
  f.charpoly=g.charpoly:=by
 rw [← e.charpoly_conj f]
 congr 1
 ext x
 change e (f (e.symm x))=_
 rw [h,e.apply_symm_apply]
lemma charpoly_piMap
    [Fintype ι] [∀ i,FiniteDimensional k (X i)] (f : ∀ i,Module.End k (X i)):
    (LinearMap.piMap f).charpoly = ∏ i,(f i).charpoly:=by
  classical
  induction hn:Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl h =>
      rw [Fintype.prod_empty]
      refine (LinearMap.charpoly_monic _).natDegree_eq_zero.mp ?_
      rw [LinearMap.charpoly_natDegree,Module.finrank_zero_of_subsingleton]
    | inr h =>
      let i:=h.some
      have lt:Fintype.card {j // j≠i}<n:=by
        rw [← hn]
        exact Fintype.card_subtype_lt (x:=i) (by simp)
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
        ← ih _ lt (X:=fun j:{j // j≠i} => X j.1) (fun j => f j.1) rfl,
        ← LinearMap.charpoly_prodMap]
      exact charpoly_eq_intertwine
        { Equiv.piSplitAt i X with map_add':=by intros; rfl
                                   map_smul':=by intros; rfl } fun _ => rfl
lemma charpoly_rep_equiv [FiniteDimensional k V] [FiniteDimensional k W]
  (e:(Representation.Equiv ρ σ)) (g:G):(ρ g).charpoly=(σ g).charpoly:=
 charpoly_eq_intertwine e.toLinearEquiv (e.comm g)
lemma inertia_mem (e:(Representation.Equiv ρ σ)) (I:Subgroup G) {x:V}
  (h:x∈inertiaSpace ρ I):e x∈inertiaSpace σ I:=by
 rw [mem_inertiaSpace] at *
 intro i hi
 rw [← e.comm i x,h i hi]
def inertiaEquiv (e:(Representation.Equiv ρ σ)) (I:Subgroup G):
  (Representation.Equiv (inertiaRep ρ I) (inertiaRep σ I)):=
 .ofLinearEquiv
  { toFun x:=⟨e x,inertia_mem e I x.property⟩
    invFun y:=⟨e.symm y,inertia_mem e.symm I y.property⟩
    left_inv _:=Subtype.ext (e.symm_apply_apply _)
    right_inv _:=Subtype.ext (e.apply_symm_apply _)
    map_add' _ _:=Subtype.ext (map_add e _ _)
    map_smul' _ _:=Subtype.ext (map_smul e _ _) }
  (fun g x => Subtype.ext (e.comm g x))
@[simp] theorem inertiaEquiv_apply (e:(Representation.Equiv ρ σ)) (I:Subgroup G)
  (x:inertiaSpace ρ I):(inertiaEquiv e I x:W)=e x:=rfl
lemma charpoly_inertiaRep_equiv [FiniteDimensional k V] [FiniteDimensional k W]
  (e:(Representation.Equiv ρ σ)) (I:Subgroup G) (g):
  (inertiaRep ρ I g).charpoly=(inertiaRep σ I g).charpoly:=
 charpoly_rep_equiv (inertiaEquiv e I) g
variable (ρ σ)
variable (τ : ∀ i,Representation k G (X i))
lemma inertia_mem_pi (I:Subgroup G) (x : ∀ i,X i):
  x∈inertiaSpace (Representation.pi τ) I ↔ ∀ i,x i∈inertiaSpace (τ i) I:=by
 simp only [mem_inertiaSpace]
 exact ⟨fun h i g hg => congrFun (h g hg) i,fun h g hg => funext fun i => h i g hg⟩
def inertiaPi (I:Subgroup G):
  (Representation.Equiv (inertiaRep (Representation.pi τ) I) (Representation.pi (fun i => inertiaRep (τ i) I))):=
 .ofLinearEquiv
  { toFun x i:=⟨x.val i,(inertia_mem_pi τ I _).mp x.property i⟩
    invFun y:=⟨fun i => (y i).val,(inertia_mem_pi τ I _).mpr (fun i => (y i).property)⟩
    map_add' _ _:=rfl
    map_smul' _ _:=rfl }
  (fun _ _ => rfl)
lemma charpoly_inertiaRep_pi [Fintype ι] [∀ i,FiniteDimensional k (X i)]
  (I:Subgroup G) (g):
  (inertiaRep (Representation.pi τ) I g).charpoly = ∏ i,(inertiaRep (τ i) I g).charpoly:=
 (charpoly_rep_equiv (inertiaPi τ I) g).trans
  (charpoly_piMap (fun i => inertiaRep (τ i) I g))
end CurveBSD.BSD.Common
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
instance:Membership (El X) (Subobject X) where
 mem S x := ∃ s,ap S.arrow s=x
variable {S T:Subobject X} {x:El X}
lemma mem_iff:x∈S ↔ ∃ s,ap S.arrow s=x:=
 Iff.rfl
@[simp] lemma arrow_mem (S:Subobject X) (s:El (S:C)):ap S.arrow s∈S:=
 ⟨s,rfl⟩
lemma ap_proj_eq_zero:ap S.proj x=0 ↔ x∈S:=
 cokernel_iff _ _
@[simp] lemma ap_ofLE (h:S≤T) (s:El (S:C)):
  ap T.arrow (ap (S.ofLE T h) s)=ap S.arrow s:=by
 rw [← ap_comp,Subobject.ofLE_arrow]
@[simp] lemma ap_factorThru (S:Subobject Y) (f:X ⟶ Y) (h:S.Factors f) (x:El X):
  ap S.arrow (ap (S.factorThru f h) x)=ap f x:=by
 rw [← ap_comp,Subobject.factorThru_arrow]
lemma factors_iff (S:Subobject Y) (f:X ⟶ Y):
  S.Factors f ↔ ∀ x,ap f x∈S:=by
 refine ⟨fun h x => ⟨_,ap_factorThru S f h x⟩,fun h => ?_⟩
 have hg:f ≫ cokernel.π S.arrow=0:=by
  apply ap_ext
  intro x
  rw [ap_comp,ap_zero]
  exact ap_proj_eq_zero.mpr (h x)
 exact Abelian.monoLift_comp S.arrow f hg ▸
  (Subobject.factors_comp_arrow (Abelian.monoLift S.arrow f hg))
lemma mem_of_le (h:S≤T) (hx:x∈S):x∈T:=by
 obtain ⟨s,rfl⟩:=hx
 exact ⟨_,ap_ofLE h s⟩
lemma le_iff:S≤T ↔ ∀ {x:El X},x∈S → x∈T:=
 ⟨fun h _ => mem_of_le h,fun h =>
  Subobject.le_of_factors ((factors_iff T S.arrow).mpr fun s => h (arrow_mem S s))⟩
lemma ext_iff:S=T ↔ ∀ x:El X,x∈S ↔ x∈T:=by
 rw [le_antisymm_iff,le_iff,le_iff]
 exact ⟨fun h x => ⟨h.1,h.2⟩,fun h => ⟨fun {x} => (h x).mp,fun {x} => (h x).mpr⟩⟩
def submodule:Subobject X ↪o Submodule (R C) (El X):=
 OrderEmbedding.ofMapLEIff (fun S => LinearMap.range (ap S.arrow)) (fun a b => (le_iff (S:=a) (T:=b)).symm)
@[simp] lemma mem_submodule:x∈submodule S ↔ x∈S:=Iff.rfl
end BSD.SharedCat.FM
namespace CategoryTheory.Subobject
open CategoryTheory.Subobject
open BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
@[simp] lemma zero_mem (S:Subobject X):(0:El X)∈S:=
 (submodule S).zero_mem
lemma add_mem (S:Subobject X) {x y:El X} (hx:x∈S) (hy:y∈S):
  x+y∈S:=
 (submodule S).add_mem (x:=x) (y:=y) hx hy
lemma neg_mem (S:Subobject X) {x:El X} (hx:x∈S) : -x∈S:=
 (submodule S).neg_mem (x:=x) hx
lemma sum_mem (S:Subobject X) {ι:Type*} {s:Finset ι} {f:ι → El X}
  (h : ∀ i∈s,f i∈S):(∑ i∈s,f i)∈S:=by
 exact (submodule S).sum_mem h
end CategoryTheory.Subobject
namespace BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
lemma mem_mk (f:X ⟶ Y) [Mono f] (y:El Y):
  y∈Subobject.mk f ↔ ∃ x,ap f x=y:=by
 constructor
 · rintro ⟨s,rfl⟩
   exact ⟨ap (Subobject.underlyingIso f).hom s,by
    rw [← ap_comp,Subobject.underlyingIso_hom_comp_eq_mk]⟩
 · rintro ⟨x,rfl⟩
   exact ⟨ap (Subobject.underlyingIso f).inv x,by
    rw [← ap_comp,Subobject.underlyingIso_arrow]⟩
@[simp] lemma mem_imageSubobject (f:X ⟶ Y) (y:El Y):
  y∈imageSubobject f ↔ ∃ x,ap f x=y:=
 (mem_mk (image.ι f) y).trans (image_iff f y)
@[simp] lemma mem_kernelSubobject (f:X ⟶ Y) (x:El X):
  x∈kernelSubobject f ↔ ap f x=0:=
 (mem_mk (kernel.ι f) x).trans (kernel_iff f x).symm
@[simp] lemma mem_top (x:El X):x∈(⊤:Subobject X):=by
 rw [Subobject.top_eq_id,mem_mk]
 exact ⟨x,ap_id x⟩
@[simp] lemma mem_bot (x:El X):x∈(⊥:Subobject X) ↔ x=0:=by
 rw [mem_iff,Subobject.bot_arrow]
 simp [eq_comm]
@[simp] lemma mem_push (f:X ⟶ Y) (S:Subobject X) (y:El Y):
  y∈S.push f ↔ ∃ x∈S,ap f x=y:=by
 rw [Subobject.push,mem_imageSubobject]
 simp only [ap_comp]
 constructor
 · rintro ⟨s,h⟩
   exact ⟨_,arrow_mem S s,h⟩
 · rintro ⟨_,⟨s,rfl⟩,h⟩
   exact ⟨s,h⟩
@[simp] lemma mem_pull (f:X ⟶ Y) (S:Subobject Y) (x:El X):
  x∈S.pull f ↔ ap f x∈S:=by
 have pb:=Subobject.isPullback f S
 change x∈(Subobject.pullback f).obj S ↔ _
 constructor
 · rintro ⟨p,rfl⟩
   rw [← ap_comp, ← pb.w,ap_comp]
   exact arrow_mem _ _
 · rintro ⟨s,h⟩
   obtain ⟨p,_,hp⟩:=pb.ex_el s x h
   exact ⟨p,hp⟩
@[simp] lemma mem_pullback (f:X ⟶ Y) (S:Subobject Y) (x:El X):
  x∈(Subobject.pullback f).obj S ↔ ap f x∈S:=
 mem_pull f S x
end FM
end SharedCat
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.SharedCat
open CurveBSD.BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
lemma CategoryTheory.Subobject.map_obj_eq_push (f:X ⟶ Y) [Mono f]
  (S:Subobject X):(Subobject.map f).obj S=S.push f:=by
 rw [Subobject.push,imageSubobject_mono, ← Subobject.map_mk,Subobject.mk_arrow]
end
namespace BSD
namespace SharedCat
namespace FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
@[simp] lemma mem_map (f:X ⟶ Y) [Mono f] (S:Subobject X) (y:El Y):
  y∈(Subobject.map f).obj S ↔ ∃ x∈S,ap f x=y:=by
 rw [Subobject.map_obj_eq_push,mem_push]
variable {S T:Subobject X} {x:El X}
@[simp] lemma mem_inf:x∈S⊓T ↔ x∈S∧x∈T:=by
 rw [Subobject.inf_eq_map_pullback,mem_map]
 simp only [mem_pullback]
 constructor
 · rintro ⟨s,hs,rfl⟩
   exact ⟨arrow_mem S s,hs⟩
 · rintro ⟨⟨s,rfl⟩,hs⟩
   exact ⟨s,hs,rfl⟩
end FM
end SharedCat
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.SharedCat
open CurveBSD.BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
variable {S T:Subobject X} {x:El X}
lemma CategoryTheory.Subobject.sup_eq_image_desc (S T:Subobject X):
  S⊔T=imageSubobject (biprod.desc S.arrow T.arrow):=by
 apply le_antisymm
 · apply sup_le <;> rw [le_iff]
   · rintro _ ⟨s,rfl⟩
     rw [mem_imageSubobject]
     exact ⟨biPair s 0,by simp⟩
   · rintro _ ⟨t,rfl⟩
     rw [mem_imageSubobject]
     exact ⟨biPair 0 t,by simp⟩
 · rw [le_iff]
   intro x hx
   rw [mem_imageSubobject] at hx
   obtain ⟨p,rfl⟩:=hx
   rw [ap_biprod_desc]
   exact (S⊔T).add_mem (mem_of_le le_sup_left (arrow_mem S _))
    (mem_of_le le_sup_right (arrow_mem T _))
end
namespace BSD
namespace SharedCat
namespace FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
variable {S T:Subobject X} {x:El X}
@[simp] lemma mem_sup:x∈S⊔T ↔ ∃ y∈S, ∃ z∈T,y+z=x:=by
 rw [Subobject.sup_eq_image_desc,mem_imageSubobject]
 constructor
 · rintro ⟨p,rfl⟩
   rw [ap_biprod_desc]
   exact ⟨_,arrow_mem S _,_,arrow_mem T _,rfl⟩
 · rintro ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,rfl⟩
   exact ⟨biPair s t,by simp⟩
@[simp] lemma submodule_sup (S T:Subobject X):
  submodule (S⊔T)=submodule S⊔submodule T:=by
 ext
 simp [Submodule.mem_sup]
@[simp] lemma submodule_inf (S T:Subobject X):
  submodule (S⊓T)=submodule S⊓submodule T:=by
 ext
 simp
@[simp] lemma submodule_top:submodule (⊤:Subobject X)=⊤:=by
 ext
 simp
@[simp] lemma submodule_bot:submodule (⊥:Subobject X)=⊥:=by
 ext
 simp
instance:IsModularLattice (Subobject X):=by
 constructor
 intro S T U h
 rw [← submodule.le_iff_le]
 simp only [submodule_sup,submodule_inf]
 exact IsModularLattice.sup_inf_le_assoc_of_le _ (submodule.le_iff_le.mpr h)
@[simp] lemma mem_finset_inf {ι:Type*} (s:Finset ι) (S:ι → Subobject X):
  x∈s.inf S ↔ ∀ i∈s,x∈S i:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s _ ih => simp [ih]
end BSD.SharedCat.FM
end CurveBSD
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits BSD.SharedCat
open FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
section Adjunction
lemma push_le_iff_le_pull {f:X ⟶ Y} {S:Subobject X} {T:Subobject Y}:
  S.push f≤T ↔ S≤T.pull f:=by
 simp only [FM.le_iff,mem_push,mem_pull]
 constructor
 · exact fun h _ hx => h ⟨_,hx,rfl⟩
 · rintro h _ ⟨_,hx,rfl⟩
   exact h hx
lemma gc_push_pull (f:X ⟶ Y):GaloisConnection (push f) (pull f):=
 fun _ _ => push_le_iff_le_pull
lemma push_mono {S T:Subobject X} (f:X ⟶ Y) (h:S≤T):
  S.push f≤T.push f:=
 (gc_push_pull f).monotone_l h
lemma pull_mono {S T:Subobject Y} (f:X ⟶ Y) (h:S≤T):
  S.pull f≤T.pull f:=
 (gc_push_pull f).monotone_u h
lemma le_pull_push (f:X ⟶ Y) (S:Subobject X):S≤(S.push f).pull f:=
 push_le_iff_le_pull.mp le_rfl
lemma push_pull_le (f:X ⟶ Y) (T:Subobject Y):(T.pull f).push f≤T:=
 push_le_iff_le_pull.mpr le_rfl
@[simp] lemma push_bot (f:X ⟶ Y):push f ⊥=⊥:=
 (gc_push_pull f).l_bot
@[simp] lemma pull_top (f:X ⟶ Y):pull f ⊤=⊤:=
 (gc_push_pull f).u_top
lemma push_sup (f:X ⟶ Y) (S T:Subobject X):
  push f (S⊔T)=push f S⊔push f T:=
 (gc_push_pull f).l_sup
lemma pull_inf (f:X ⟶ Y) (S T:Subobject Y):
  pull f (S⊓T)=pull f S⊓pull f T:=
 (gc_push_pull f).u_inf
lemma pull_iInf [SubobjectComplete C] {ι:Sort*} (f:X ⟶ Y)
  (S:ι → Subobject Y):pull f (⨅ i,S i) = ⨅ i,pull f (S i):=
 (gc_push_pull f).u_iInf
end Adjunction
section Composition
@[simp] lemma push_id (S:Subobject X):push (𝟙 X) S=S:=by
 rw [ext_iff]
 simp
@[simp] lemma pull_id (S:Subobject X):pull (𝟙 X) S=S:=by
 rw [ext_iff]
 simp
lemma pull_comp (f:X ⟶ Y) (g:Y ⟶ Z) (S:Subobject Z):
  pull (f ≫ g) S=pull f (pull g S):=by
 rw [ext_iff]
 simp
lemma push_comp (f:X ⟶ Y) (g:Y ⟶ Z) (S:Subobject X):
  push (f ≫ g) S=push g (push f S):=by
 apply eq_of_forall_ge_iff
 intro
 simp only [push_le_iff_le_pull,pull_comp]
@[simp] lemma pull_zero (S:Subobject Y):pull (0:X ⟶ Y) S=⊤:=by
 rw [ext_iff]
 simp
@[simp] lemma push_zero (S:Subobject X):push (0:X ⟶ Y) S=⊥:=by
 rw [← le_bot_iff,push_le_iff_le_pull,pull_zero]
 exact le_top
end Composition
section ImageKernel
lemma push_top (f:X ⟶ Y):push f ⊤=imageSubobject f:=by
 rw [ext_iff]
 simp only [mem_push,mem_top,true_and,mem_imageSubobject]
 intro; trivial
lemma pull_bot (f:X ⟶ Y):pull f ⊥=kernelSubobject f:=by
 rw [ext_iff]
 simp only [mem_pull,mem_bot,mem_kernelSubobject]
 intro; trivial
@[simp] lemma push_arrow_top (S:Subobject X):push S.arrow ⊤=S:=by
 rw [push_top,imageSubobject_mono,mk_arrow]
@[simp] lemma pull_proj_bot (S:Subobject X):pull S.proj ⊥=S:=by
 rw [ext_iff]
 intro x
 rw [mem_pull,mem_bot,ap_proj_eq_zero]
lemma image_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  imageSubobject (f ≫ g)=push g (imageSubobject f):=by
 rw [← push_top, ← push_top,push_comp]
lemma kernel_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  kernelSubobject (f ≫ g)=pull f (kernelSubobject g):=by
 rw [← pull_bot, ← pull_bot,pull_comp]
lemma push_le_image (f : X ⟶ Y) (S : Subobject X) : push f S ≤ imageSubobject f :=
 (push_mono f le_top).trans_eq (push_top f)
lemma kernel_le_pull (f:X ⟶ Y) (T:Subobject Y):kernelSubobject f≤pull f T:=by
 rw [← pull_bot]
 exact pull_mono _ bot_le
lemma push_eq_bot_iff {f:X ⟶ Y} {S:Subobject X}:
  push f S=⊥ ↔ S≤kernelSubobject f:=by
 rw [← le_bot_iff,push_le_iff_le_pull,pull_bot]
lemma pull_eq_top_iff {f:X ⟶ Y} {T:Subobject Y}:
  pull f T=⊤ ↔ imageSubobject f≤T:=by
 rw [← top_le_iff, ← push_le_iff_le_pull,push_top]
lemma image_le_iff {f:X ⟶ Y} {T:Subobject Y}:
  imageSubobject f≤T ↔ T.Factors f:=by
 rw [FM.le_iff,FM.factors_iff]
 simp only [mem_imageSubobject]
 exact ⟨fun h x => h ⟨_,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩
lemma image_le_kernel_iff {f:X ⟶ Y} {g:Y ⟶ Z}:
  imageSubobject f≤kernelSubobject g ↔ f ≫ g=0:=by
 rw [image_le_iff]
 exact kernelSubobject_factors_iff _ _
lemma le_kernel_iff {f:X ⟶ Y} {S:Subobject X}:
  S≤kernelSubobject f ↔ S.arrow ≫ f=0:=by
 rw [← image_le_kernel_iff,imageSubobject_mono,mk_arrow]
lemma push_le_iff {f:X ⟶ Y} {S:Subobject X} {T:Subobject Y}:
  push f S≤T ↔ S.arrow ≫ f ≫ T.proj=0:=by
 rw [← Category.assoc, ← image_le_kernel_iff, ← pull_bot,pull_proj_bot,push]
lemma image_eq_top_iff {f:X ⟶ Y}:imageSubobject f=⊤ ↔ Epi f:=by
 rw [← top_le_iff,FM.le_iff,FM.epi_iff_surjective]
 simp only [mem_top,mem_imageSubobject,true_implies]
 rfl
lemma kernel_eq_bot_iff {f:X ⟶ Y}:kernelSubobject f=⊥ ↔ Mono f:=by
 rw [← le_bot_iff,FM.le_iff,FM.mono_iff_injective]
 simp only [mem_kernelSubobject,mem_bot]
 constructor
 · intro h x y he
   exact sub_eq_zero.mp (h (by rw [map_sub,he,sub_self]))
 · intro h x hx
   exact h (by rw [map_zero,hx])
lemma image_eq_bot_iff {f:X ⟶ Y}:imageSubobject f=⊥ ↔ f=0:=by
 rw [← le_bot_iff,image_le_iff,bot_factors_iff_zero]
lemma kernel_eq_top_iff {f:X ⟶ Y}:kernelSubobject f=⊤ ↔ f=0:=by
 rw [← pull_bot,pull_eq_top_iff,le_bot_iff,image_eq_bot_iff]
end ImageKernel
section Exchange
lemma push_inf_pull (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  push f (S⊓pull f T)=push f S⊓T:=by
 rw [ext_iff]
 intro y
 simp only [mem_push,mem_inf,mem_pull]
 constructor
 · rintro ⟨x,⟨hx,ht⟩,rfl⟩
   exact ⟨⟨x,hx,rfl⟩,ht⟩
 · rintro ⟨⟨x,hx,rfl⟩,ht⟩
   exact ⟨x,⟨hx,ht⟩,rfl⟩
lemma pull_sup_push (f:X ⟶ Y) (T:Subobject Y) (S:Subobject X):
  pull f (T⊔push f S)=pull f T⊔S:=by
 rw [ext_iff]
 intro x
 simp only [mem_push,mem_sup,mem_pull]
 constructor
 · rintro ⟨y,hy,_,⟨z,hz,rfl⟩,he⟩
   exact ⟨x-z,by rw [map_sub, ← he,add_sub_cancel_right]; exact hy,z,hz,sub_add_cancel _ _⟩
 · rintro ⟨w,hw,z,hz,rfl⟩
   exact ⟨ap f w,hw,ap f z,⟨_,hz,rfl⟩,(map_add _ _ _).symm⟩
lemma push_pull (f:X ⟶ Y) (T:Subobject Y):
  push f (pull f T)=imageSubobject f⊓T:=by
 rw [← push_top, ← push_inf_pull,top_inf_eq]
lemma pull_push (f:X ⟶ Y) (S:Subobject X):
  pull f (push f S)=kernelSubobject f⊔S:=by
 rw [← pull_bot, ← pull_sup_push,bot_sup_eq]
lemma push_pull_of_le {f : X ⟶ Y} {T : Subobject Y} (h : T ≤ imageSubobject f) :
  push f (pull f T)=T:=by rw [push_pull,inf_eq_right.mpr h]
lemma pull_push_of_le {f:X ⟶ Y} {S:Subobject X} (h:kernelSubobject f≤S):
  pull f (push f S)=S:=by rw [pull_push,sup_eq_right.mpr h]
@[simp] lemma pull_push_of_mono (f:X ⟶ Y) [Mono f] (S:Subobject X):
  pull f (push f S)=S:=by
 rw [pull_push,kernel_eq_bot_iff.mpr inferInstance,bot_sup_eq]
@[simp] lemma push_pull_of_epi (f:X ⟶ Y) [Epi f] (T:Subobject Y):
  push f (pull f T)=T:=by
 rw [push_pull,image_eq_top_iff.mpr inferInstance,top_inf_eq]
@[simp] lemma push_le_push_iff (f:X ⟶ Y) [Mono f] {S T:Subobject X}:
  push f S≤push f T ↔ S≤T:=by
 rw [push_le_iff_le_pull,pull_push_of_mono]
@[simp] lemma pull_le_pull_iff (f:X ⟶ Y) [Epi f] {S T:Subobject Y}:
  pull f S≤pull f T ↔ S≤T:=by
 rw [← push_le_iff_le_pull,push_pull_of_epi]
lemma push_injective (f:X ⟶ Y) [Mono f]:Function.Injective (push f):=
 Function.LeftInverse.injective (pull_push_of_mono f)
lemma pull_injective (f:X ⟶ Y) [Epi f]:Function.Injective (pull f):=
 Function.LeftInverse.injective (push_pull_of_epi f)
lemma push_inf_of_le {f:X ⟶ Y} (S:Subobject X) {T:Subobject X}
  (h:kernelSubobject f≤T):push f (S⊓T)=push f S⊓push f T:=by
 rw [← push_inf_pull,pull_push_of_le h]
lemma push_inf (f:X ⟶ Y) [Mono f] (S T:Subobject X):
  push f (S⊓T)=push f S⊓push f T:=by
 rw [← push_inf_pull,pull_push_of_mono]
lemma pull_sup (f:X ⟶ Y) [Epi f] (S T:Subobject Y):
  pull f (S⊔T)=pull f S⊔pull f T:=by
 rw [← pull_sup_push,push_pull_of_epi]
end Exchange
section Square
variable {W:C} {t:W ⟶ X} {l:W ⟶ Y} {r:X ⟶ Z} {b:Y ⟶ Z}
lemma push_pull_le_pull_push (h:t ≫ r=l ≫ b) (S:Subobject X):
  (S.pull t).push l≤(S.push r).pull b:=by
 rw [← push_le_iff_le_pull, ← push_comp, ← h,push_comp]
 exact push_mono _ (push_pull_le _ _)
lemma push_pull_of_isPullback (h:IsPullback t l r b) (S:Subobject X):
  (S.pull t).push l=(S.push r).pull b:=by
 apply le_antisymm (push_pull_le_pull_push h.w S)
 rw [FM.le_iff]
 simp only [mem_push,mem_pull]
 rintro y ⟨x,hx,hxy⟩
 obtain ⟨z,rfl,rfl⟩:=h.ex_el x y hxy
 exact ⟨z,hx,rfl⟩
end Square
section Iso
lemma push_iso (e:X ≅ Y) (S:Subobject X):push e.hom S=pull e.inv S:=by
 apply push_injective e.inv
 rw [push_pull_of_epi, ← push_comp,e.hom_inv_id,push_id]
def pushOrderIso (f:X ⟶ Y) [IsIso f]:Subobject X ≃o Subobject Y where
 toFun:=push f
 invFun:=pull f
 left_inv:=pull_push_of_mono _
 right_inv:=push_pull_of_epi _
 map_rel_iff':=push_le_push_iff _
@[simp] lemma pushOrderIso_apply (f:X ⟶ Y) [IsIso f] (S:Subobject X):
  pushOrderIso f S=S.push f:=rfl
@[simp] lemma pushOrderIso_symm_apply (f:X ⟶ Y) [IsIso f] (T:Subobject Y):
  (pushOrderIso f).symm T=T.pull f:=rfl
end Iso
section Arithmetic
lemma push_add_le (f g:X ⟶ Y) (S:Subobject X):
  push (f+g) S≤push f S⊔push g S:=by
 rw [FM.le_iff]
 simp only [mem_push,mem_sup,ap_add]
 rintro _ ⟨x,hx,rfl⟩
 exact ⟨_,⟨x,hx,rfl⟩,_,⟨x,hx,rfl⟩,rfl⟩
lemma inf_le_pull_add (f g:X ⟶ Y) (T:Subobject Y):
  pull f T⊓pull g T≤pull (f+g) T:=by
 rw [FM.le_iff]
 simp only [mem_pull,mem_inf,ap_add]
 exact fun h => T.add_mem h.1 h.2
@[simp] lemma pull_neg (f:X ⟶ Y) (T:Subobject Y):
  pull (-f) T=pull f T:=by
 rw [ext_iff]
 intro x
 simp only [mem_pull,ap_neg]
 exact ⟨fun h => by simpa using T.neg_mem h,fun h => T.neg_mem h⟩
@[simp] lemma push_neg (f:X ⟶ Y) (S:Subobject X):
  push (-f) S=push f S:=by
 apply eq_of_forall_ge_iff
 intro
 simp only [push_le_iff_le_pull,pull_neg]
end Arithmetic
end CurveBSD.CategoryTheory.Subobject
end
section
universe v u v' u' v'' u''
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits BSD.SharedCat FM
variable {C:Type u} [Category.{v} C]
variable {D:Type u'} [Category.{v'} D] [Abelian D]
variable {E:Type u''} [Category.{v''} E] [Abelian E]
variable {X Y:C}
lemma image_comp_epi {Y Z W:D} (e:Y ⟶ Z) [Epi e] (f:Z ⟶ W):
  imageSubobject (e ≫ f)=imageSubobject f:=by
 rw [image_comp,image_eq_top_iff.mpr inferInstance,push_top]
lemma fmap_def (F:C ⥤ D) (S:Subobject X):
  fmap F S=imageSubobject (F.map S.arrow):=rfl
lemma fmap_mono (F:C ⥤ D) {S T:Subobject X} (h:S≤T):
  fmap F S≤fmap F T:=by
 rw [fmap_def,fmap_def]
 rw [← ofLE_arrow h,F.map_comp]
 exact imageSubobject_comp_le _ _
lemma fmap_mk (F:C ⥤ D) (i:X ⟶ Y) [Mono i]:
  fmap F (mk i)=imageSubobject (F.map i):=by
 rw [fmap_def, ← underlyingIso_hom_comp_eq_mk,F.map_comp]
 exact image_comp_epi _ _
@[simp] lemma fmap_top (F:C ⥤ D):
  fmap F (⊤:Subobject X)=⊤:=by
 rw [top_eq_id,fmap_mk,F.map_id,image_eq_top_iff]
 infer_instance
lemma push_fmap_of_natTrans {F G:C ⥤ D} (η:F ⟶ G) (S:Subobject X)
  [Epi (η.app (S:C))]:push (η.app X) (fmap F S)=fmap G S:=by
 rw [fmap_def,fmap_def, ← image_comp,η.naturality,image_comp_epi]
section Lax
variable [Abelian C]
@[simp] lemma fmap_id (S:Subobject X):fmap (𝟭 C) S=S:=by
 change imageSubobject S.arrow=S
 rw [imageSubobject_mono,mk_arrow]
lemma image_le_fmap (F:C ⥤ D) (f:X ⟶ Y):
  imageSubobject (F.map f)≤fmap F (imageSubobject f):=by
 change _≤fmap F (mk (image.ι f))
 rw [fmap_mk]
 exact (by simpa only [← F.map_comp,image.fac] using
  imageSubobject_comp_le (F.map (factorThruImage f)) (F.map (image.ι f)))
lemma push_fmap_le (F:C ⥤ D) (f:X ⟶ Y) (S:Subobject X):
  push (F.map f) (fmap F S)≤fmap F (push f S):=by
 rw [fmap_def, ← image_comp, ← F.map_comp]
 exact image_le_fmap F _
lemma fmap_pull_le (F:C ⥤ D) (f:X ⟶ Y) (T:Subobject Y):
  fmap F (pull f T)≤pull (F.map f) (fmap F T):=
 push_le_iff_le_pull.mp
  ((push_fmap_le F f _).trans (fmap_mono F (push_pull_le _ _)))
@[simp] lemma fmap_bot (F:C ⥤ D) [F.PreservesZeroMorphisms]:
  fmap F (⊥:Subobject X)=⊥:=by
 rw [Subobject.bot_eq_zero,fmap_mk,F.map_zero,imageSubobject_zero]
end Lax
section Right
variable [Abelian C] (F:C ⥤ D) [F.PreservesEpimorphisms]
lemma fmap_image (f:X ⟶ Y):
  fmap F (imageSubobject f)=imageSubobject (F.map f):=by
 change fmap F (mk (image.ι f))=_
 rw [fmap_mk]
 symm
 simpa only [← F.map_comp,image.fac] using
  image_comp_epi (F.map (factorThruImage f)) (F.map (image.ι f))
lemma fmap_push (f:X ⟶ Y) (S:Subobject X):
  fmap F (push f S)=push (F.map f) (fmap F S):=by
 rw [push,fmap_image,F.map_comp,image_comp,fmap_def]
variable [F.Additive]
lemma fmap_sup (S T:Subobject X):
  fmap F (S⊔T)=fmap F S⊔fmap F T:=by
 apply le_antisymm _ (sup_le (fmap_mono F le_sup_left) (fmap_mono F le_sup_right))
 have e:biprod.desc S.arrow T.arrow=biprod.fst ≫ S.arrow+biprod.snd ≫ T.arrow:=by
  ext <;> simp
 rw [sup_eq_image_desc,fmap_image,e,F.map_add,F.map_comp,F.map_comp, ← push_top]
 refine (push_add_le _ _ _).trans (sup_le_sup ?_ ?_)
 · rw [push_comp]
   exact push_le_image _ _
 · rw [push_comp]
   exact push_le_image _ _
end Right
lemma fmap_comp (F:C ⥤ D) (G:D ⥤ E) [G.PreservesEpimorphisms]
  (S:Subobject X):fmap (F ⋙ G) S=fmap G (fmap F S):=
 (fmap_image G (F.map S.arrow)).symm
section Left
section Mono
variable (F:C ⥤ D) [F.PreservesMonomorphisms]
lemma fmap_eq_mk (S:Subobject X):
  fmap F S=mk (F.map S.arrow):=
 imageSubobject_mono _
end Mono
variable [Abelian C] (F:C ⥤ D) [PreservesFiniteLimits F]
lemma fmap_pull (f:X ⟶ Y) (T:Subobject Y):
  fmap F (pull f T)=pull (F.map f) (fmap F T):=by
 apply le_antisymm (fmap_pull_le _ _ _)
 have pb:=(Subobject.isPullback f T).map F
 rw [FM.le_iff]
 simp only [fmap_eq_mk F,mem_pull,mem_mk]
 rintro x ⟨y,h⟩
 obtain ⟨z,_,hz⟩:=pb.ex_el y x h
 exact ⟨z,hz⟩
lemma fmap_kernel (f:X ⟶ Y):
  fmap F (kernelSubobject f)=kernelSubobject (F.map f):=by
 rw [← pull_bot,fmap_pull,fmap_bot,pull_bot]
lemma fmap_inf (S T:Subobject X):
  fmap F (S⊓T)=fmap F S⊓fmap F T:=by
 apply le_antisymm (le_inf (fmap_mono F inf_le_left)
  (fmap_mono F inf_le_right))
 have pb:=(inf_isPullback S T).map F
 rw [FM.le_iff]
 simp only [fmap_eq_mk F,mem_inf,mem_mk]
 rintro _ ⟨⟨s,rfl⟩,t,h⟩
 obtain ⟨p,rfl,_⟩:=pb.ex_el s t h.symm
 exact ⟨p,by rw [← ap_comp, ← F.map_comp,ofLE_arrow]⟩
end Left
section Faithful
variable [Abelian C] (F:C ⥤ D) [F.PreservesZeroMorphisms] [F.Faithful]
lemma fmap_le_fmap_iff (S T:Subobject X):
  fmap F S≤fmap F T ↔ S≤T:=by
 refine ⟨fun h => ?_,fmap_mono F⟩
 rw [← pull_proj_bot T,pull_bot,le_kernel_iff]
 apply F.map_injective
 rw [F.map_comp,F.map_zero, ← image_le_kernel_iff]
 exact h.trans (image_le_kernel_iff.mpr (by rw [← F.map_comp,cokernel.condition,F.map_zero]))
lemma fmap_injective:Function.Injective (fmap (X:=X) F):=
 fun _ _ h => le_antisymm ((fmap_le_fmap_iff F _ _).mp h.le)
  ((fmap_le_fmap_iff F _ _).mp h.ge)
end Faithful
section Finite
variable [Abelian C]
lemma fmap_finset_sup (F:C ⥤ D) [F.PreservesEpimorphisms] [F.Additive]
  {ι:Type*} (s:Finset ι) (S:ι → Subobject X):
  fmap F (s.sup S)=s.sup (fun i => fmap F (S i)):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ _ ih => simp only [Finset.sup_insert,fmap_sup,ih]
end Finite
end CurveBSD.CategoryTheory.Subobject
end
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open CategoryTheory Limits MonoidalCategory
open BSD.SharedCat
variable {C:Type*} [Category* C] [MonoidalCategory C] [Abelian C] {X X' Y Y' Z:C}
lemma tensor_def (A:Subobject X) (B:Subobject Y):
  A.tensor B=imageSubobject (A.arrow ⊗ₘ B.arrow):=rfl
lemma tensor_mk (f:X ⟶ X') (g:Y ⟶ Y') [Mono f] [Mono g]:
  (mk f).tensor (mk g)=imageSubobject (f ⊗ₘ g):=by
 rw [tensor_def, ← underlyingIso_hom_comp_eq_mk, ← underlyingIso_hom_comp_eq_mk g,
  ← tensorHom_comp_tensorHom,image_comp_epi]
lemma tensor_top (A:Subobject X) (Y:C):
  A.tensor (⊤:Subobject Y)=fmap (tensorRight Y) A:=by
 rw [top_eq_id, ← mk_arrow A,tensor_mk,tensorHom_id,fmap_mk]
 rfl
lemma top_tensor (X:C) (B:Subobject Y):
  (⊤:Subobject X).tensor B=fmap (tensorLeft X) B:=by
 rw [top_eq_id, ← mk_arrow B,tensor_mk,id_tensorHom,fmap_mk]
 rfl
@[simp] lemma tensor_top_top (X Y:C):
  (⊤:Subobject X).tensor (⊤:Subobject Y)=⊤:=by
 rw [tensor_top,fmap_top]
lemma tensor_via_right (A:Subobject X) (B:Subobject Y):
  A.tensor B=push (X ◁ B.arrow) (fmap (tensorRight (B:C)) A):=by
 rw [tensor_def,tensorHom_def,image_comp]
 rfl
lemma tensor_via_left (A:Subobject X) (B:Subobject Y):
  A.tensor B=push (A.arrow ▷ Y) (fmap (tensorLeft (A:C)) B):=by
 rw [tensor_def,tensorHom_def',image_comp]
 rfl
lemma push_tensor_braiding [BraidedCategory C] (A:Subobject X) (B:Subobject Y):
  push (β_ X Y).hom (A.tensor B)=B.tensor A:=by
 rw [tensor_def, ← image_comp,BraidedCategory.braiding_naturality,image_comp_epi,tensor_def]
lemma push_top_tensor_leftUnitor (A:Subobject X):
  push (λ_ X).hom ((⊤:Subobject (𝟙_ C)).tensor A)=A:=by
 rw [top_tensor]
 exact (push_fmap_of_natTrans (leftUnitorNatIso C).hom A).trans (fmap_id _)
lemma push_tensor_top_rightUnitor (A:Subobject X):
  push (ρ_ X).hom (A.tensor (⊤:Subobject (𝟙_ C)))=A:=by
 rw [tensor_top]
 exact (push_fmap_of_natTrans (rightUnitorNatIso C).hom A).trans (fmap_id _)
section Right
variable [TensorRightExact C]
lemma tensor_image (f:X ⟶ X') (g:Y ⟶ Y'):
  (imageSubobject f).tensor (imageSubobject g)=imageSubobject (f ⊗ₘ g):=by
 rw [imageSubobject,imageSubobject,tensor_mk,
  ← image_comp_epi (factorThruImage f ⊗ₘ factorThruImage g),
  tensorHom_comp_tensorHom,image.fac,image.fac]
lemma push_tensor (f:X ⟶ X') (g:Y ⟶ Y') (A:Subobject X) (B:Subobject Y):
  push (f ⊗ₘ g) (A.tensor B)=(A.push f).tensor (B.push g):=by
 rw [tensor_def, ← image_comp,tensorHom_comp_tensorHom, ← tensor_image]
 rfl
lemma push_tensor_whiskerRight (f:X ⟶ X') (A:Subobject X) (B:Subobject Y):
  push (f ▷ Y) (A.tensor B)=(A.push f).tensor B:=by
 rw [← tensorHom_id,push_tensor,push_id]
lemma push_tensor_whiskerLeft (g:Y ⟶ Y') (A:Subobject X) (B:Subobject Y):
  push (X ◁ g) (A.tensor B)=A.tensor (B.push g):=by
 rw [← id_tensorHom,push_tensor,push_id]
lemma push_tensor_associator (A:Subobject X) (B:Subobject Y) (D:Subobject Z):
  push (α_ X Y Z).hom ((A.tensor B).tensor D)=A.tensor (B.tensor D):=by
 have h {W:C} (S:Subobject W):S=imageSubobject S.arrow:=by
  rw [imageSubobject_mono,mk_arrow]
 rw [h A,h B,h D]
 simp only [tensor_image, ← image_comp,associator_naturality,image_comp_epi]
@[simp] lemma tensor_bot (A:Subobject X) (Y:C):A.tensor (⊥:Subobject Y)=⊥:=by
 rw [tensor_via_left,fmap_bot]
 exact push_bot _
@[simp] lemma bot_tensor (X:C) (B:Subobject Y):(⊥:Subobject X).tensor B=⊥:=by
 rw [tensor_via_right,fmap_bot]
 exact push_bot _
lemma tensor_sup (A:Subobject X) (B B':Subobject Y):
  A.tensor (B⊔B')=A.tensor B⊔A.tensor B':=by
 simp only [tensor_via_left,fmap_sup]
 exact push_sup _ _ _
lemma sup_tensor (A A':Subobject X) (B:Subobject Y):
  (A⊔A').tensor B=A.tensor B⊔A'.tensor B:=by
 simp only [tensor_via_right,fmap_sup]
 exact push_sup _ _ _
end Right
lemma kernel_whiskerRight (f:X ⟶ X') (Y:C) [TensorFlat Y]:
  kernelSubobject (f ▷ Y)=(kernelSubobject f).tensor (⊤:Subobject Y):=by
 rw [tensor_top,fmap_kernel]
 rfl
lemma kernel_whiskerLeft (X:C) [TensorFlat X] (g:Y ⟶ Y'):
  kernelSubobject (X ◁ g)=(⊤:Subobject X).tensor (kernelSubobject g):=by
 rw [top_tensor,fmap_kernel]
 rfl
section Exact
variable [TensorExact C]
lemma tensor_eq_inf (A:Subobject X) (B:Subobject Y):
  A.tensor B=A.tensor (⊤:Subobject Y)⊓(⊤:Subobject X).tensor B:=by
 suffices h:pull (A.arrow ▷ Y) ((⊤:Subobject X).tensor B) =
   (⊤:Subobject (A:C)).tensor B by
  have w:imageSubobject (A.arrow ▷ Y)=A.tensor (⊤:Subobject Y):=by
   rw [tensor_top]; rfl
  rw [← w, ← push_pull,h,push_tensor_whiskerRight,push_arrow_top]
 rw [← pull_proj_bot B,pull_bot, ← kernel_whiskerLeft, ← kernel_whiskerLeft, ← kernel_comp,
  ← tensorHom_def,tensorHom_def',kernel_comp,kernel_eq_bot_iff.mpr inferInstance,pull_bot]
lemma tensor_inf (A:Subobject X) (B B':Subobject Y):
  A.tensor (B⊓B')=A.tensor B⊓A.tensor B':=by
 simp only [tensor_via_left,fmap_inf]
 exact push_inf _ _ _
lemma inf_tensor (A A':Subobject X) (B:Subobject Y):
  (A⊓A').tensor B=A.tensor B⊓A'.tensor B:=by
 simp only [tensor_via_right,fmap_inf]
 exact push_inf _ _ _
lemma tensor_inf_inf (A A':Subobject X) (B B':Subobject Y):
  (A⊓A').tensor (B⊓B')=A.tensor B⊓A'.tensor B':=by
 rw [tensor_eq_inf,inf_tensor,tensor_inf,tensor_eq_inf A B,tensor_eq_inf A' B',
  inf_inf_inf_comm]
lemma pull_tensor (f:X ⟶ X') (g:Y ⟶ Y') (A:Subobject X') (B:Subobject Y'):
  pull (f ⊗ₘ g) (A.tensor B) =
  kernelSubobject (f ⊗ₘ g)⊔(A.pull f).tensor (B.pull g):=by
 rw [← pull_push,push_tensor,push_pull,push_pull,tensor_inf_inf,tensor_image,
  ← push_pull,pull_push_of_le (kernel_le_pull _ _)]
lemma pull_tensor_mono (f:X ⟶ X') (g:Y ⟶ Y') [Mono f] [Mono g]
  (A:Subobject X') (B:Subobject Y'):
  pull (f ⊗ₘ g) (A.tensor B)=(A.pull f).tensor (B.pull g):=by
 rw [pull_tensor,kernel_eq_bot_iff.mpr inferInstance,bot_sup_eq]
lemma kernel_tensor (f:X ⟶ X') (g:Y ⟶ Y'):
  kernelSubobject (f ⊗ₘ g) =
  (kernelSubobject f).tensor (⊤:Subobject Y)⊔(⊤:Subobject X).tensor (kernelSubobject g):=by
 rw [tensorHom_def,kernel_comp,kernel_whiskerLeft, ← tensorHom_id,pull_tensor,tensorHom_id,
  kernel_whiskerRight,pull_top,pull_id]
end Exact
section Monoidal
open Functor.LaxMonoidal
variable {D:Type*} [Category* D] [MonoidalCategory D] [Abelian D] [TensorRightExact D]
variable (F:C ⥤ D)
lemma fmap_tensor [F.Monoidal] [F.PreservesEpimorphisms] (A:Subobject X) (B:Subobject Y):
  fmap F (A.tensor B)=push (μ F X Y) ((fmap F A).tensor (fmap F B)):=by
 rw [fmap_def F A,fmap_def F B,tensor_image, ← image_comp,μ_natural,tensor_def,
  image_comp_epi,fmap_image]
end Monoidal
def tensorπ (A:Subobject X) (B:Subobject Y):
  (A:C) ⊗ (B:C) ⟶ (A.tensor B:C):=
 factorThruImageSubobject (A.arrow ⊗ₘ B.arrow)
@[simp] lemma tensorπ_arrow (A:Subobject X) (B:Subobject Y):
  tensorπ A B ≫ (A.tensor B).arrow=A.arrow ⊗ₘ B.arrow:=
 imageSubobject_arrow_comp _
@[simp] lemma tensorπ_arrow_assoc (A:Subobject X) (B:Subobject Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  tensorπ A B ≫ (A.tensor B).arrow ≫ BXw=(A.arrow ⊗ₘ B.arrow) ≫ BXw:=by
 apply BX.Follow.one
 apply tensorπ_arrow <;> assumption
instance (A:Subobject X) (B:Subobject Y):Epi (tensorπ A B):=
 show Epi (factorThruImageSubobject (A.arrow ⊗ₘ B.arrow)) from inferInstance
instance (A:Subobject X) (B:Subobject Y) [Mono (A.arrow ⊗ₘ B.arrow)]:
  IsIso (tensorπ A B):=by
 have:Mono (tensorπ A B ≫ (A.tensor B).arrow):=by rw [tensorπ_arrow]; infer_instance
 have:=mono_of_mono (tensorπ A B) (A.tensor B).arrow
 exact isIso_of_mono_of_epi _
end CurveBSD.CategoryTheory.Subobject
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
abbrev subSC (S:Subobject X):ShortComplex C:=
 ShortComplex.mk _ _ (cokernel.condition S.arrow)
lemma subSC_shortExact (S:Subobject X):S.subSC.ShortExact where
 exact:=ShortComplex.cokernelSequence_exact S.arrow
 mono_f:=inferInstanceAs (Mono S.arrow)
 epi_g:=inferInstanceAs (Epi S.proj)
lemma image_arrow (S:Subobject X):imageSubobject S.arrow=S:=by
 rw [← push_top,push_arrow_top]
lemma kernel_proj (S:Subobject X):kernelSubobject S.proj=S:=by
 rw [← pull_bot,pull_proj_bot]
variable {S:Subobject X} {T:Subobject Y} {U:Subobject Z}
def subRestrict (f:X ⟶ Y) (h:S.push f≤T):(S:C) ⟶ (T:C):=
 T.factorThru (S.arrow ≫ f) (image_le_iff.mp h)
@[simp]
lemma subRestrict_arrow (f:X ⟶ Y) (h:S.push f≤T):
  subRestrict f h ≫ T.arrow=S.arrow ≫ f:=
 T.factorThru_arrow ..
@[simp] lemma subRestrict_arrow_assoc (f:X ⟶ Y) (h:S.push f≤T)
  {BXZ} (BXw:_ ⟶ BXZ):
  subRestrict f h ≫ T.arrow ≫ BXw=S.arrow ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply subRestrict_arrow <;> assumption
def quotMap (f:X ⟶ Y) (h:S.push f≤T):S.quot ⟶ T.quot:=
 cokernel.desc _ (f ≫ T.proj) (push_le_iff.mp h)
@[simp]
lemma proj_quotMap (f:X ⟶ Y) (h:S.push f≤T):
  S.proj ≫ quotMap f h=f ≫ T.proj:=
 cokernel.π_desc ..
@[simp] lemma proj_quotMap_assoc (f:X ⟶ Y) (h:S.push f≤T)
  {BXZ} (BXw:_ ⟶ BXZ):
  S.proj ≫ quotMap f h ≫ BXw=f ≫ T.proj ≫ BXw:=by
 apply BX.Follow.two
 apply proj_quotMap <;> assumption
lemma push_comp_le {f:X ⟶ Y} {g:Y ⟶ Z}
  (h:S.push f≤T) (k:T.push g≤U):
  S.push (f ≫ g)≤U:=by
 rw [push_comp]
 exact (push_mono g h).trans k
lemma push_id_le {S S':Subobject X} (h:S≤S'):S.push (𝟙 X)≤S':=by
 rwa [push_id]
lemma quotMap_comp (f:X ⟶ Y) (g:Y ⟶ Z) (h:S.push f≤T) (k:T.push g≤U):
  quotMap (f ≫ g) (push_comp_le h k)=quotMap f h ≫ quotMap g k:=by
 rw [← cancel_epi S.proj,proj_quotMap,proj_quotMap_assoc,Category.assoc,proj_quotMap]
@[simp]
lemma subRestrict_id (S:Subobject X):
  subRestrict (𝟙 X) (push_id_le (le_refl S))=𝟙 _:=by
 rw [← cancel_mono S.arrow]; simp
@[simp]
lemma quotMap_id (S:Subobject X):
  quotMap (𝟙 X) (push_id_le (le_refl S))=𝟙 _:=by
 rw [← cancel_epi S.proj,proj_quotMap,Category.id_comp,Category.comp_id]
def quotOfLE {S T:Subobject X} (h:S≤T):S.quot ⟶ T.quot:=
 quotMap (𝟙 X) (push_id_le h)
@[simp]
lemma proj_quotOfLE {S T:Subobject X} (h:S≤T):S.proj ≫ quotOfLE h=T.proj:=by
 rw [quotOfLE,proj_quotMap,Category.id_comp]
@[simp] lemma proj_quotOfLE_assoc {S T:Subobject X} (h:S≤T)
  {BXZ} (BXw:_ ⟶ BXZ):
  S.proj ≫ quotOfLE h ≫ BXw=T.proj ≫ BXw:=by
 apply BX.Follow.one
 apply proj_quotOfLE <;> assumption
lemma subRestrict_ofLE {S T:Subobject X} (h:S≤T):
  subRestrict (𝟙 X) (push_id_le h)=ofLE S T h:=by
 rw [← cancel_mono T.arrow]; simp
variable (f:X ⟶ Y) (h:S.push f≤T)
lemma kernel_quotMap_pull:
  (kernelSubobject (quotMap f h)).pull S.proj=T.pull f:=by
 rw [← kernel_comp,proj_quotMap,kernel_comp,kernel_proj]
lemma kernel_subRestrict:
  kernelSubobject (subRestrict f h)=(kernelSubobject f).pull S.arrow:=by
 rw [← kernel_comp, ← subRestrict_arrow f h,kernel_comp,
  (kernel_eq_bot_iff (f:=T.arrow)).mpr (by infer_instance),pull_bot]
lemma image_quotMap:
  imageSubobject (quotMap f h)=(imageSubobject f).push T.proj:=by
 rw [← image_comp, ← proj_quotMap f h,image_comp,
  (image_eq_top_iff (f:=S.proj)).mpr (by infer_instance),push_top]
lemma mono_quotMap_iff:Mono (quotMap f h) ↔ T.pull f=S:=by
 rw [← kernel_eq_bot_iff, ← (pull_injective S.proj).eq_iff,
  kernel_quotMap_pull,pull_proj_bot]
lemma mono_subRestrict_iff:
  Mono (subRestrict f h) ↔ S⊓kernelSubobject f=⊥:=by
 rw [← kernel_eq_bot_iff,kernel_subRestrict, ← (push_injective S.arrow).eq_iff,
  push_pull,image_arrow,push_bot]
lemma epi_quotMap_iff:
  Epi (quotMap f h) ↔ T⊔imageSubobject f=⊤:=by
 rw [← image_eq_top_iff,image_quotMap, ← (pull_injective T.proj).eq_iff,
  pull_push,kernel_proj,pull_top]
instance [Mono f]:Mono (subRestrict f h):=by
 rw [mono_subRestrict_iff,kernel_eq_bot_iff.mpr inferInstance,inf_bot_eq]
instance [Epi f]:Epi (quotMap f h):=by
 rw [epi_quotMap_iff,image_eq_top_iff.mpr inferInstance,sup_top_eq]
instance {S T:Subobject X} (h:S≤T):Epi (quotOfLE h):=by
 unfold quotOfLE; infer_instance
end CurveBSD.CategoryTheory.Subobject
end
namespace CurveBSD.BSD.P1
open Common Complex
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
def archLogDeriv (r:Irr Gal(K/ℚ)):ℂ → ℂ:=
 archLD r.artin.dPlus r.artin.dMinus r.artin.logConductor
def primeTerm [Places K] (r:Irr Gal(K/ℚ)) (j:Nat.Primes×ℕ+) (s:ℂ):ℂ:=
 (frobLaw K j.1 j.2).expect r.char *
  exp (-s*((j.2:ℝ)*Real.log j.1:ℝ))*Real.log j.1
end CurveBSD.BSD.P1
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.Common
open CurveBSD
open Function Filter Topology
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma eventually_outside {P:FPlace K → Prop} (h : ∀ᶠ v in cofinite,P v):
  ∀ᶠ (S:Finset Nat.Primes) in atTop, ∀ v:FPlace K,v.p∉S → P v:=by
 have hf:Set.Finite {v | ¬ P v}:=mem_cofinite.1 h
 filter_upwards [eventually_ge_atTop (hf.image FPlace.p).toFinset] with S hS
 intro v hv
 by_contra hp
 exact hv (hS ((Set.Finite.mem_toFinset _).mpr ⟨v,hp,rfl⟩))
namespace GalS
variable {H:Type*} [Monoid H] [TopologicalSpace H] [DiscreteTopology H]
lemma eventually_factor_hom (f:GalAbs K →ₜ* H):
  ∀ᶠ S in atTop, ∃ g:GalS K S →ₜ* H,g.comp (proj K S)=f:=by
 have ho:IsOpen (f.ker:Set (GalAbs K)):=
  (isOpen_discrete {1}).preimage f.continuous
 filter_upwards [eventually_outside (FPlace.eventually_inertia_le ho)] with S h
 exact ⟨GalRam.lift f h,rfl⟩
lemma eventually_factor_tuple {ι X:Type*} [Finite ι] [TopologicalSpace X]
  [DiscreteTopology X] (f:C(ι → GalAbs K,X)):
  ∀ᶠ S in atTop, ∃ g:C(ι → GalS K S,X), ∀ x,f x=g (proj K S∘x):=by
 obtain ⟨N,g,hg⟩:=(OpenNormalSubgroup.eventually_factor_tuple f.continuous).exists
 filter_upwards [eventually_factor_hom N.quotient] with S hS
 obtain ⟨q,hq⟩:=hS
 refine ⟨⟨fun y => g (q∘y),by fun_prop⟩,fun x => ?_⟩
 rw [hg, ← hq]
 rfl
end GalS
namespace CRep
variable {R:Type} [CommRing R]
lemma eventually_unramOutside (M:CRep R (GalAbs K)) [Finite M] [DiscreteTopology M]:
  ∀ᶠ (S:Finset Nat.Primes) in atTop,M.UnramOutside S:=
 eventually_outside (FPlace.eventually_inertia_le M.isOpen_ker)
lemma exists_unramOutside (M:CRep R (GalAbs K)) [Finite M] [DiscreteTopology M]:
  ∃ S:Finset Nat.Primes,M.UnramOutside S:=
 M.eventually_unramOutside.exists
end CRep
end CurveBSD.BSD.Common
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.Common.Br
open CategoryTheory CategoryTheory Function Topology
variable {F E:Type} [Field F] [Field E]
section Restriction
open GalAbs unitsRep
variable [Algebra F E] (i i':AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
lemma res_mapH (b:Br F):
  res i b=CRep.mapH (restrict i) (along i) 2 b:=
 ConcreteCategory.congr_hom
  ((CRep.mapH_post (restrict i) (𝟙 _) (along i) 2).symm.trans (by rw [Category.id_comp])) b
lemma res_independent:res i=res i':=by
 obtain ⟨g,hg⟩:=exists_gal_precomp i' i
 ext b
 rw [res_mapH,res_mapH,
  CRep.mapH_conjugate (restrict i) (restrict i') g _ (along i) (along i') _]
 · intro a
   rw [restrict_conj i i' g hg,inv_mul_cancel_right]
 · intro x
   exact unitsRep.ext (hg _)
variable {L:Type} [Field L] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
 (j:AlgebraicClosure E →ₐ[E] AlgebraicClosure L)
private def compProlong:AlgebraicClosure F →ₐ[F] AlgebraicClosure L:=
 (j.restrictScalars F).comp i
private lemma restrict_comp (g:GalAbs L):
  restrict (compProlong i j) g=restrict i (restrict j g):=by
 ext x
 apply (compProlong i j).injective
 change compProlong i j _=j (i _)
 rw [restrict_apply,restrict_apply,restrict_apply]
 rfl
lemma res_trans (k:AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (b:Br F):
  res j (res i b)=res k b:=by
 rw [res_independent k (compProlong i j),res_mapH,res_mapH,res_mapH,
   ← ConcreteCategory.comp_apply, ← CRep.mapH_comp]
 refine ConcreteCategory.congr_hom (CRep.mapH_conjugate _ _ 1 ?_ _ _ ?_ 2) b
 · intro a
   rw [one_mul,mul_one,restrict_comp]
   rfl
 · intro x
   rw [map_one]
   rfl
lemma Char.restrict_independent (χ:Char F):
  χ.restrict i=χ.restrict i':=by
 obtain ⟨g,hg⟩:=exists_gal_precomp i' i
 refine Char.ext fun a => ?_
 rw [Char.val_restrict,Char.val_restrict,restrict_conj i i' g hg]
 unfold Char.val
 apply congrArg Multiplicative.toAdd
 rw [map_mul,map_mul,map_inv,mul_comm (χ.hom g),mul_inv_cancel_right]
lemma Char.restrict_trans (k:AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (χ:Char F):
  (χ.restrict i).restrict j=χ.restrict k:=by
 rw [Char.restrict_independent k (compProlong i j)]
 exact Char.ext fun g => congrArg χ.val (restrict_comp i j g).symm
lemma smul_res_kernel [FiniteDimensional F E] [CharZero F]
  (b:Br F) (h:res i b=0):Module.finrank F E•b=0:=by
 have:CharZero E:=charZero_of_injective_algebraMap (algebraMap F E).injective
 have hb:(unitsRep F).restH (restrict i) 2 b=0:=
  (ConcreteCategory.bijective_of_isIso ((CRep.HFunctor _ _ 2).map (along i))).1
   (h.trans (map_zero _).symm)
 rw [← index_range_restrict i,
   ← CRep.cores_restH _ _ (restrict_isOpenEmbedding i),hb,map_zero]
end Restriction
variable [CharZero F]
lemma exists_prolong_fixed (H:Subgroup (GalAbs F)) (h:IsOpen (H:Set (GalAbs F))):
  ∃ i:AlgebraicClosure F →ₐ[F] AlgebraicClosure (IntermediateField.fixedField H),
   (GalAbs.restrict i).range=H:=by
 obtain ⟨i,hi⟩:=GalAbs.embedding_surjective (IntermediateField.fixedField H).val
 refine ⟨i, ?_⟩
 rw [GalAbs.range_restrict,hi,IntermediateField.fieldRange_val,
  GalAbs.fixingSubgroup_fixedField H h]
namespace Char
variable (χ:Char F)
abbrev extField:=IntermediateField.fixedField χ.hom.ker
lemma finite_ext:FiniteDimensional F χ.extField:=
 GalAbs.finite_fixedField _ χ.open_ker
noncomputable local instance projection613L120p1:BsdAux.TypeOf (@finite_ext) := @finite_ext
lemma galois_ext:IsGalois F χ.extField:=by
 unfold extField
 infer_instance
lemma finrank_of_cut [Algebra F E] [FiniteDimensional F E]
  (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
  (hi:(GalAbs.restrict i).range=χ.hom.ker):
  Module.finrank F E=χ.order:=by
 rw [← GalAbs.index_range_restrict i,hi]
 exact Nat.card_congr (QuotientGroup.quotientKerEquivRange χ.hom).toEquiv
lemma finrank_ext:Module.finrank F χ.extField=χ.order:=by
 obtain ⟨i,hi⟩:=exists_prolong_fixed _ χ.open_ker
 exact χ.finrank_of_cut i hi
lemma symbol_zero (x:Fˣ):χ.symbol x=0 ↔ NormFrom χ.hom x:=by
 obtain ⟨i,hi⟩:=exists_prolong_fixed _ χ.open_ker
 exact χ.symbol_eq_zero_iff_norm i hi x
lemma cyclic_range:IsCyclic χ.hom.range:=by
 refine ⟨⟨⟨Multiplicative.ofAdd (QModZ.generator χ.order),
  (χ.mem_range _).mpr (by rw [← addOrderOf_dvd_iff_nsmul_eq_zero,
   QModZ.order_generator])⟩, ?_⟩⟩
 intro t
 have ht:t.val.toAdd∈QModZ.torsion χ.order:=(χ.mem_range _).mp t.2
 rw [QModZ.torsion_eq] at ht
 obtain ⟨n,hn⟩:=AddSubgroup.mem_zmultiples_iff.mp ht
 exact ⟨n,Subtype.ext (congrArg Multiplicative.ofAdd hn)⟩
lemma cyclic_ext:IsCyclic (χ.extField ≃ₐ[F] χ.extField):=by
 have:=χ.galois_ext
 let q:=(GalAbs.quotient χ.extField.val).toMonoidHom
 have hq:q.ker=χ.hom.ker:=
  (GalAbs.quotient_ker_val _).trans (GalAbs.fixingSubgroup_fixedField _ χ.open_ker)
 apply (QuotientGroup.quotientKerEquivOfSurjective q
  (GalAbs.quotient_surjective _)).isCyclic.mp
 apply (QuotientGroup.quotientMulEquivOfEq hq).isCyclic.mpr
 exact (QuotientGroup.quotientKerEquivRange χ.hom).isCyclic.mpr χ.cyclic_range
end Char
def Cost (b:Br F) (n:ℕ):Prop:=
 ∃ (D:Type) (_:Group D) (_:Finite D) (q:GalAbs F →* D),Nat.card D=n ∧
  Surjective q∧IsOpen (q.ker:Set (GalAbs F)) ∧
  ∀ {H:Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
   (f:H →ₜ* GalAbs F),f.range≤q.ker → (unitsRep F).restH f 2 b=0
lemma exists_cost (b:Br F) : ∃ n,Cost b n:=by
 obtain ⟨N,hN⟩:=((unitsRep F).eventually_restH_zero (by decide:(0:ℤ)<2) b).exists
 have ho:IsOpen (N.toSubgroup:Set (GalAbs F)):=N.toOpenSubgroup.isOpen
 refine ⟨_,_,inferInstance,N.toSubgroup.quotient_finite_of_isOpen ho,
  QuotientGroup.mk' N.toSubgroup,rfl,QuotientGroup.mk'_surjective _, ?_⟩
 rw [QuotientGroup.ker_mk']
 exact ⟨ho,hN⟩
variable {b:Br F} {n:ℕ}
omit [CharZero F] in
lemma Cost.pos (h:Cost b n):0<n:=by
 obtain ⟨D,_,_,_,rfl,_⟩:=h
 exact Nat.card_pos
lemma Cost.smul (h:Cost b n):n•b=0:=by
 obtain ⟨D,_,_,q,rfl,qs,qo,h⟩:=h
 obtain ⟨i,hi⟩:=exists_prolong_fixed _ qo
 have:=GalAbs.finite_fixedField _ qo
 have hb:res i b=0:=by rw [res_apply,h _ hi.le,map_zero]
 rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q qs).toEquiv]
 change q.ker.index•b=0
 exact (congrArg (fun m:ℕ => m•b)
   ((congrArg Subgroup.index hi).symm.trans (GalAbs.index_range_restrict i))).trans
  (smul_res_kernel _ _ hb)
lemma finite_order (b:Br F):0<addOrderOf b:=by
 obtain ⟨n,h⟩:=exists_cost b
 exact Nat.pos_of_dvd_of_pos
  (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.smul) h.pos
variable (p:ℕ) [Fact p.Prime]
private lemma smaller (D:Type) [Group D] [Finite D] [Nontrivial D]:
  ∃ S:Subgroup D,S≠⊤ ∧
   (¬ p∣S.index ∨ ∃ c:D →* Multiplicative QModZ,S=c.ker):=by
 let P:Sylow p D:=Classical.arbitrary _
 by_cases h:(P:Subgroup D)=⊤
 swap
 · exact ⟨P,h, .inl P.not_dvd_index⟩
 have hp:IsPGroup p D:=by
  intro x
  obtain ⟨n,hn⟩:=P.isPGroup' ⟨x,by rw [h]; trivial⟩
  exact ⟨n,congrArg Subtype.val hn⟩
 have:=hp.isNilpotent
 by_contra hno
 apply (Group.IsSolvable.commutator_lt_top_of_nontrivial D).not_ge
 intro x _
 refine (QuotientGroup.eq_one_iff x).mp ?_
 change Additive.ofMul (Abelianization.of x)=0
 refine QModZ.eq_zero fun f => ?_
 let c:D →* Multiplicative QModZ:=
  (AddMonoidHom.toMultiplicative f).comp Abelianization.of
 have ht:c.ker=⊤:=by
  by_contra h
  exact hno ⟨_,h, .inr ⟨c,rfl⟩⟩
 change x∈c.ker
 rw [ht]
 trivial
lemma Cost.decrease (h:Cost b n) (hb:b≠0):
  ∃ (m:ℕ) (_:m<n) (L:IntermediateField F (AlgebraicClosure F))
   (_:FiniteDimensional F L)
   (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure L),
   Cost (res i b) m ∧
   (¬ p∣Module.finrank F L ∨ ∃ χ:Char F,(GalAbs.restrict i).range=χ.hom.ker):=by
 have hn:1<n:=by
  apply lt_of_le_of_ne h.pos
  intro hn
  subst n
  exact hb (by simpa using h.smul)
 obtain ⟨D,_,_,q,rfl,qs,qo,h⟩:=h
 have:=Finite.one_lt_card_iff_nontrivial.mp hn
 obtain ⟨S,hS,hp⟩:=smaller p D
 have hlt:Nat.card S<Nat.card D:=by
  by_contra! ht
  exact hS (Subgroup.eq_of_le_of_card_ge le_top (by simpa using ht))
 let H:=S.comap q
 have ho:IsOpen (H:Set (GalAbs F)):=by
  apply H.isOpen_of_mem_nhds
  filter_upwards [qo.mem_nhds q.ker.one_mem] with g hg
  exact show q g∈S from (show q g=1 from hg).symm ▸ S.one_mem
 let L:=IntermediateField.fixedField H
 have:=GalAbs.finite_fixedField _ ho
 obtain ⟨i,hi⟩:=exists_prolong_fixed H ho
 refine ⟨_,hlt,L,this,i,?_,?_⟩
 · let φ:=GalAbs.restrict i
   let r:GalAbs L →* S:=
    (q.comp φ.toMonoidHom).codRestrict S fun g => hi.le ⟨g,rfl⟩
   refine ⟨S,inferInstance,inferInstance,r,rfl, ?_, ?_, ?_⟩
   · rintro ⟨x,hx⟩
     obtain ⟨g,rfl⟩:=qs x
     obtain ⟨g',rfl⟩:=hi.ge hx
     exact ⟨g',rfl⟩
   · have hk:(r.ker:Set (GalAbs L))=φ ⁻¹' (q.ker:Set (GalAbs F)):=
      Set.ext fun _ => Subtype.ext_iff
     rw [hk]
     exact qo.preimage φ.continuous
   · intro G _ _ _ f hf
     have hh:=h (φ.comp f) (by
      rintro _ ⟨g,rfl⟩
      exact congrArg Subtype.val (show r (f g)=1 from hf ⟨g,rfl⟩))
     rw [CRep.restH_comp] at hh
     change ((unitsRep F).res φ).restH f 2 ((unitsRep F).restH φ 2 b)=0 at hh
     rw [res_apply, ← ConcreteCategory.comp_apply (CRep.Hom.H _ 2),
      ← CRep.restH_naturality,ConcreteCategory.comp_apply,
      hh,map_zero]
 · rcases hp with hp|⟨c,rfl⟩
   · left
     rw [← GalAbs.index_range_restrict i,hi]
     rwa [show H.index=S.index from S.index_comap_of_surjective qs]
   · exact .inr ⟨⟨c.comp q,ho⟩,hi⟩
lemma eq_zero_of_forall_prime {A:Type*} [AddCommGroup A] (x:A)
  (h : ∀ p:ℕ,p.Prime → ∃ m:ℕ, ¬ p∣m∧m•x=0):x=0:=by
 suffices hz:addOrderOf x=1 by
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hz)
 by_contra hx
 obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hx
 obtain ⟨m,hm,hx⟩:=h p hp
 exact hm (dvd_trans hd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx))
lemma mem_of_forall_prime {A:Type*} [AddCommGroup A] (B:AddSubgroup A) (x:A)
  (h : ∀ p:ℕ,p.Prime → ∃ m:ℕ, ¬ p∣m∧m•x∈B):x∈B:=by
 refine (QuotientAddGroup.eq_zero_iff x).mp (eq_zero_of_forall_prime _ fun p hp => ?_)
 obtain ⟨m,hm,hx⟩:=h p hp
 exact ⟨m,hm,(QuotientAddGroup.eq_zero_iff _).mpr hx⟩
end CurveBSD.BSD.Common.Br
end
namespace CurveBSD
open MeasureTheory Real
namespace BSD.P2
namespace TimeType
variable {G:Type*}
lemma R_pos (z:TimeType G):0<z.R:=exp_pos _
@[simp] lemma R_ne_zero (z:TimeType G):z.R≠0:=(R_pos z).ne'
lemma continuous_R [TopologicalSpace G]:Continuous (@R G):=
 continuous_exp.comp continuous_t
lemma measurable_t [TopologicalSpace G]:Measurable (@t G):=
 continuous_t.measurable
lemma measurable_g [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]:
  Measurable (@g G):=continuous_g.measurable
lemma measurable_R [TopologicalSpace G]:Measurable (@R G):=
 continuous_R.measurable
variable [Group G]
@[simp] lemma one_R:(1:TimeType G).R=1:=exp_zero
@[simp] lemma mul_R (x y:TimeType G):(x*y).R=x.R*y.R:=exp_add _ _
@[simp] lemma inv_R (x:TimeType G):(x⁻¹).R=x.R⁻¹:=exp_neg _
@[simp] lemma div_R (x y:TimeType G):(x/y).R=x.R/y.R:=exp_sub _ _
end TimeType
@[simp] lemma Level.resTime_R (F:Level) (z):(F.resTime z).R=z.R:=rfl
@[simp] lemma Level.restrTime_R {F K:Level} (h:F≤K) (z):
  (Level.restrTime h z).R=z.R:=rfl
namespace Level
variable (F:Level)
def liftTime (z:F.Time):TimeAxis:=
 ⟨z.t,(F.surjective_res z.g).choose⟩
@[simp] lemma liftTime_t (z):(F.liftTime z).t=z.t:=rfl
@[simp] lemma resTime_liftTime (z):F.resTime (F.liftTime z)=z:=
 TimeType.ext rfl (F.surjective_res z.g).choose_spec
lemma continuous_liftTime:Continuous F.liftTime:=
 TimeType.continuous_mk TimeType.continuous_t
  ((continuous_of_discreteTopology (f:=fun g => (F.surjective_res g).choose)).comp
   TimeType.continuous_g)
@[simp] lemma liftTime_R (z):(F.liftTime z).R=z.R:=rfl
end Level
namespace Profile
variable {G:Type*}
def Bound (a C:ℝ) (f:TimeType G → ℝ):Prop:=
 ∀ z,exp (a * |z.t|) * |exp (z.t/2)*f z| ≤ C
def Tail (f:TimeType G → ℝ):Prop:=
 ∃ a>(1/2:ℝ), ∃ C,Bound a C f
lemma Bound.iff' {a C:ℝ} {f:TimeType G → ℝ}:
  Bound a C f ↔ ∀ z,exp (a * |z.t| + z.t/2) * |f z| ≤ C:=by
 simp [Bound,exp_add,mul_assoc,abs_of_pos (exp_pos _)]
variable {a a' C C':ℝ} {f g:TimeType G → ℝ}
lemma Bound.mono (h:Bound a C f) (ha:a'≤a) (hc:C≤C'):
  Bound a' C' f:=by
 intro z
 exact le_trans (by gcongr) ((h z).trans hc)
lemma Bound.mono_fun (h:Bound a C f) (hg : ∀ z, |g z| ≤ |f z|):
  Bound a C g:=by
 rw [Bound.iff'] at *
 intro z
 exact le_trans (mul_le_mul_of_nonneg_left (hg z) (exp_pos _).le) (h z)
lemma Tail.mono (h:Tail f) (hg : ∀ z, |g z| ≤ |f z|):Tail g:=
 let ⟨a,ha,C,hC⟩:=h
 ⟨a,ha,C,hC.mono_fun hg⟩
lemma Bound.add (hf:Bound a C f) (hg:Bound a C' g):
  Bound a (C+C') (f+g):=by
 rw [Bound.iff'] at *
 intro z
 refine le_trans ?_ (add_le_add (hf z) (hg z))
 rw [← mul_add]
 exact mul_le_mul_of_nonneg_left (abs_add_le ..) (exp_pos _).le
lemma Tail.add (hf:Tail f) (hg:Tail g):Tail (f+g):=
 let ⟨a,ha,_,hC⟩:=hf
 let ⟨b,hb,_,hD⟩:=hg
 ⟨min a b,lt_min ha hb,_,(hC.mono (min_le_left ..) le_rfl).add
  (hD.mono (min_le_right ..) le_rfl)⟩
lemma Tail.abs (hf:Tail f):Tail |f| :=
 hf.mono fun _ => (abs_abs _).le
lemma Bound.smul (hf:Bound a C f) (r:ℝ):Bound a (|r| * C) (r•f):=by
 rw [Bound.iff'] at *
 intro z
 rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm]
 exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)
lemma Tail.smul (hf:Tail f) (r:ℝ):Tail (r•f):=
 let ⟨a,ha,_,hC⟩:=hf
 ⟨a,ha,_,hC.smul r⟩
lemma Tail.of_compact
  (hs : ∃ L, ∀ z,f z≠0 → |z.t| ≤ L)
  (hb : ∃ C:ℝ, ∀ z, |f z| ≤ C):Tail f:=by
 obtain ⟨L,hL⟩:=hs
 obtain ⟨C,hC⟩:=hb
 refine ⟨1,by norm_num,exp (L+L/2) * |C|, ?_⟩
 rw [Bound.iff']
 intro z
 by_cases h:f z=0
 · simp only [h,abs_zero,mul_zero]
   positivity
 refine mul_le_mul ?_ ((hC z).trans (le_abs_self _)) (abs_nonneg _) (exp_pos _).le
 have ht:=hL z h
 rw [one_mul]
 gcongr
 exact (le_abs_self _).trans ht
end Profile
structure Profile where
 toFun:TimeAxis → ℝ
 level' : ∃ F:Level,Function.FactorsThrough toFun F.resTime
 meas : ∀ g,Measurable fun t => toFun ⟨t,g⟩
 tail:Profile.Tail toFun
namespace Profile
instance:CoeFun Profile (fun _ => TimeAxis → ℝ):=⟨toFun⟩
lemma coe_injective:Function.Injective toFun:=by
 rintro ⟨⟩ ⟨⟩ rfl
 rfl
lemma ext {p q:Profile} (h : ∀ z,p z=q z):p=q:=coe_injective (funext h)
variable (p q:Profile) (F K:Level)
def bal (z:TimeAxis):ℝ:=exp (z.t/2)*p z
def Compact:Prop := ∃ L, ∀ z,p z≠0 → |z.t| ≤ L
def BV:Prop := ∀ g,BoundedVariationOn (fun t => p.bal ⟨t,g⟩) Set.univ
def mu:ℝ := ∫ z,p z
def nu:ℝ := ∫ z,z.R*p z
def AtLevel:Prop:=Function.FactorsThrough p F.resTime
def down (z:F.Time):ℝ:=p (F.liftTime z)
lemma level : ∃ F,p.AtLevel F:=p.level'
variable {p q F K}
lemma AtLevel.mono (hp:p.AtLevel F) (h:F≤K):p.AtLevel K:=by
 intro x y hxy
 apply hp
 simpa using congrArg (Level.restrTime h) hxy
lemma AtLevel.down_resTime (hp:p.AtLevel F) (z):p.down F (F.resTime z)=p z:=
 hp (F.resTime_liftTime _)
lemma AtLevel.down_restrTime (hp:p.AtLevel F) (h:F≤K) (x):
  p.down F (Level.restrTime h x)=p.down K x:=by
 obtain ⟨z,rfl⟩:=K.surjective_resTime x
 rw [Level.restrTime_resTime,hp.down_resTime,(hp.mono h).down_resTime]
def ofLevel (F:Level) (f:F.Time → ℝ)
  (hm : ∀ g,Measurable fun t => f ⟨t,g⟩) (ht:Tail f):Profile where
 toFun z:=f (F.resTime z)
 level':=⟨F,fun _ _ => congrArg f⟩
 meas g:=hm (F.res g)
 tail:=by
  obtain ⟨a,ha,C,hC⟩:=ht
  exact ⟨a,ha,C,fun z => hC (F.resTime z)⟩
@[simp] lemma ofLevel_apply (f:F.Time → ℝ) (hm ht z):
  ofLevel F f hm ht z=f (F.resTime z):=rfl
lemma atLevel_ofLevel (f:F.Time → ℝ) (hm ht):
  (ofLevel F f hm ht).AtLevel F:=fun _ _ => congrArg f
@[simp] lemma down_ofLevel (f:F.Time → ℝ) (hm ht):
  (ofLevel F f hm ht).down F=f:=by ext; simp [down]
variable (p q)
lemma measurable_down (F:Level):Measurable (p.down F):=by
 have hm:Measurable fun z:ℝ×F.G => p.down F ⟨z.1,z.2⟩:=
  measurable_from_prod_countable_left (fun g => p.meas (F.surjective_res g).choose)
 exact hm.comp TimeType.homeo.measurable
lemma measurable:Measurable p:=by
 obtain ⟨F,hF⟩:=p.level
 rw [← show p.down F∘F.resTime=p from funext hF.down_resTime]
 exact (p.measurable_down F).comp F.continuous_resTime.measurable
lemma measurable_bal:Measurable p.bal:=by
 exact ((TimeType.continuous_t.measurable.div_const _).exp).mul p.measurable
lemma common_level : ∃ F,p.AtLevel F∧q.AtLevel F:=by
 obtain ⟨F,hF⟩:=p.level
 obtain ⟨K,hK⟩:=q.level
 exact ⟨F⊔K,hF.mono le_sup_left,hK.mono le_sup_right⟩
instance:Zero Profile:=⟨{
 toFun:=0
 level':=⟨Classical.ofNonempty,fun _ _ _ => rfl⟩
 meas _:=measurable_const
 tail:=⟨1,by norm_num,0,by simp [Bound]⟩
}⟩
instance:Add Profile:=⟨fun p q => {
 toFun:=p.toFun+q.toFun
 level':=by
  obtain ⟨F,hp,hq⟩:=p.common_level q
  exact ⟨F,fun _ _ e => congrArg₂ (· + ·) (hp e) (hq e)⟩
 meas g:=(p.meas g).add (q.meas g)
 tail:=p.tail.add q.tail
}⟩
instance:Neg Profile:=⟨fun p => {
 toFun := -p.toFun
 level':=by
  obtain ⟨F,hp⟩:=p.level
  exact ⟨F,fun _ _ e => congrArg Neg.neg (hp e)⟩
 meas g:=(p.meas g).neg
 tail:=p.tail.mono (fun _ => (abs_neg _).le)
}⟩
instance:Sub Profile:=⟨fun p q => p + -q⟩
instance:SMul ℝ Profile:=⟨fun r p => {
 toFun:=r•p.toFun
 level':=by
  obtain ⟨F,hp⟩:=p.level
  exact ⟨F,fun _ _ e => congrArg (r * ·) (hp e)⟩
 meas g:=(p.meas g).const_mul r
 tail:=p.tail.smul r
}⟩
def copy (f:TimeAxis → ℝ) (h:p.toFun=f):Profile where
 toFun:=f
 level':=h ▸ p.level'
 meas:=h ▸ p.meas
 tail:=h ▸ p.tail
instance:SMul ℕ Profile:=
 ⟨fun n p => ((n:ℝ)•p).copy (n•p.toFun) (Nat.cast_smul_eq_nsmul ..)⟩
instance:SMul ℤ Profile:=
 ⟨fun n p => ((n:ℝ)•p).copy (n•p.toFun) (Int.cast_smul_eq_zsmul ..)⟩
instance:AddCommGroup Profile:=
 coe_injective.addCommGroup toFun rfl (fun _ _ => rfl) (fun _ => rfl)
  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:Module ℝ Profile:=
 Function.Injective.module ℝ ⟨⟨toFun,rfl⟩,fun _ _ => rfl⟩ coe_injective (fun _ _ => rfl)
instance:PartialOrder Profile:=PartialOrder.lift toFun coe_injective
instance:IsOrderedAddMonoid Profile :=
 { add_le_add_left _ _ h _ z:=add_le_add_left (h z) _ }
instance:PosSMulMono ℝ Profile where
 smul_le_smul_of_nonneg_left _ hr _ _ h z:=mul_le_mul_of_nonneg_left (h z) hr
instance:Max Profile:=⟨fun p q => {
 toFun:=p.toFun⊔q.toFun
 level':=by
  obtain ⟨F,hp,hq⟩:=p.common_level q
  exact ⟨F,fun _ _ e => congrArg₂ max (hp e) (hq e)⟩
 meas g:=(p.meas g).sup (q.meas g)
 tail:=(p.tail.abs.add q.tail.abs).mono fun z => by
  change |max (p z) (q z)| ≤ abs (|p z| + |q z|)
  refine le_trans ?_ (le_abs_self _)
  rcases max_choice (p z) (q z) with h|h <;> simp [h]
}⟩
instance:Min Profile:=
 ⟨fun p q => (-( -p ⊔ -q)).copy (p.toFun⊓q.toFun) (by
  change -( -p.toFun ⊔ -q.toFun)=_
  rw [neg_sup,neg_neg,neg_neg])⟩
instance:DistribLattice Profile:=
 coe_injective.distribLattice toFun Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance:IsOrderedModule ℝ Profile:=⟨⟩
lemma le_def:p≤q ↔ ∀ z,p z≤q z:=Iff.rfl
def eval (z:TimeAxis):Profile →ₗ[ℝ] ℝ:=⟨⟨fun p => p z,fun _ _ => rfl⟩,fun _ _ => rfl⟩
@[simp] lemma eval_apply (z):eval z p=p z:=rfl
@[simp] lemma zero_apply (z):(0:Profile) z=0:=rfl
@[simp] lemma add_apply (z):(p+q) z=(p z)+(q z):=rfl
@[simp] lemma neg_apply (z):(-p) z = -(p z):=rfl
@[simp] lemma sub_apply (z):(p-q) z=(p z)-(q z):=rfl
@[simp] lemma smul_apply (r:ℝ) (z):(r•p) z=r*(p z):=rfl
@[simp] lemma nsmul_apply (n:ℕ) (z):(n•p) z=n•(p z):=rfl
@[simp] lemma zsmul_apply (n:ℤ) (z):(n•p) z=n•(p z):=rfl
@[simp] lemma sup_apply (z):(p⊔q) z=max (p z) (q z):=rfl
@[simp] lemma inf_apply (z):(p⊓q) z=min (p z) (q z):=rfl
@[simp] lemma abs_apply (z):(|p|) z = |(p z)| := rfl
@[simp] lemma posPart_apply (z):(p⁺) z=(p z)⁺ := rfl
@[simp] lemma negPart_apply (z):(p⁻) z=(p z)⁻:=rfl
@[simp] lemma sum_apply {ι:Type*} (s:Finset ι) (f:ι → Profile) (z):
  (∑ i∈s,f i) z = ∑ i∈s,f i z:=map_sum (eval z) _ _
variable {p q}
namespace AtLevel
@[simp] lemma zero:AtLevel 0 F:=fun _ _ _ => rfl
lemma add (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p+q).AtLevel F:=fun _ _ h => by simp only [add_apply,hp h,hq h]
lemma neg (hp:p.AtLevel F):
  (-p).AtLevel F:=fun _ _ h => by simp only [neg_apply,hp h]
lemma sub (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p-q).AtLevel F:=fun _ _ h => by simp only [sub_apply,hp h,hq h]
lemma smul (hp:p.AtLevel F) (r:ℝ):
  (r•p).AtLevel F:=fun _ _ h => by simp only [smul_apply,hp h]
lemma sup (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p⊔q).AtLevel F:=fun _ _ h => by simp only [sup_apply,hp h,hq h]
lemma inf (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p⊓q).AtLevel F:=fun _ _ h => by simp only [inf_apply,hp h,hq h]
lemma abs (hp:p.AtLevel F):
  (|p|).AtLevel F:=fun _ _ h => by simp only [abs_apply,hp h]
lemma posPart (hp:p.AtLevel F):
  (p⁺).AtLevel F:=fun _ _ h => by simp only [posPart_apply,hp h]
lemma negPart (hp:p.AtLevel F):
  (p⁻).AtLevel F:=fun _ _ h => by simp only [negPart_apply,hp h]
end AtLevel
def atLevelModule (F:Level):Submodule ℝ Profile :=
 { carrier:={p | p.AtLevel F}
 , zero_mem':=AtLevel.zero
 , add_mem':=AtLevel.add
 , smul_mem' r _ hp:=AtLevel.smul hp r }
@[simp] lemma mem_atLevelModule:p∈atLevelModule F ↔ p.AtLevel F:=Iff.rfl
lemma AtLevel.sum {ι:Type*} {s:Finset ι} {f:ι → Profile}
  (h : ∀ i∈s,(f i).AtLevel F):
  (∑ i∈s,f i).AtLevel F:=(atLevelModule F).sum_mem h
lemma Bound.shift {f:TimeAxis → ℝ} {a C:ℝ}
  (h:Bound a C f) (ha:0≤a) (c:ℝ) (φ:TimeAxis → TimeAxis)
  (ht : ∀ z,(φ z).t=z.t-c):
  Bound a (exp (a * |c| + c/2)*C) (fun z => f (φ z)):=by
 rw [Bound.iff'] at h ⊢
 intro z
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (φ z)) (exp_pos _).le)
 rw [← mul_assoc, ← exp_add,ht]
 refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
 have hz : |z.t| ≤ |z.t-c| + |c| := by simpa using abs_add_le (z.t-c) c
 linarith [mul_le_mul_of_nonneg_left hz ha]
lemma Tail.shift {f:TimeAxis → ℝ} (h:Tail f) (c:ℝ) (φ:TimeAxis → TimeAxis)
  (ht : ∀ z,(φ z).t=z.t-c):Tail (fun z => f (φ z)):=by
 obtain ⟨a,ha,_,h⟩:=h
 exact ⟨a,ha,_,h.shift (by linarith) c φ ht⟩
lemma Bound.transpose {f:TimeAxis → ℝ} {a C:ℝ} (h:Bound a C f):
  Bound a C (fun z => z⁻¹.R*f z⁻¹):=by
 intro z
 specialize h z⁻¹
 rw [TimeType.inv_t,abs_neg] at h
 rwa [← mul_assoc,TimeType.R,TimeType.inv_t, ← exp_add,
  show z.t/2 + -z.t = -z.t/2 by ring]
lemma AtLevel.transpose_fun (hF:p.AtLevel F):
  Function.FactorsThrough (fun z:TimeAxis => z⁻¹.R*p z⁻¹) F.resTime:=by
 intro x y h
 dsimp only
 have e:x.t=y.t:=by simpa using congrArg TimeType.t h
 rw [hF (a:=x⁻¹) (b:=y⁻¹) (by rw [map_inv,map_inv,h])]
 simp [TimeType.R,e]
variable (p)
def transpose:Profile where
 toFun z:=z⁻¹.R*p z⁻¹
 level':=by
  obtain ⟨F,hF⟩:=p.level
  exact ⟨F,hF.transpose_fun⟩
 meas g:=by
  exact (measurable_id.neg.exp).mul ((p.meas g⁻¹).comp measurable_id.neg)
 tail:=by
  obtain ⟨a,ha,C,h⟩:=p.tail
  exact ⟨a,ha,C,h.transpose⟩
@[simp] lemma transpose_apply (z):p.transpose z=z.R⁻¹*p z⁻¹:=by
 change z⁻¹.R*_=_
 rw [TimeType.inv_R]
lemma transpose_inv (z:TimeAxis):p.transpose z⁻¹=z.R*p z:=by simp
@[simp] lemma transpose_transpose:p.transpose.transpose=p:=by
 apply Profile.ext; intro z
 rw [transpose_apply,transpose_inv,inv_mul_cancel_left₀ (TimeType.R_ne_zero _)]
lemma AtLevel.transpose {p} (h:AtLevel p F):p.transpose.AtLevel F:=
 h.transpose_fun
variable (z:TimeAxis)
lemma AtLevel.left_fun {p} (hp:AtLevel p F) (z:TimeAxis):
  Function.FactorsThrough (fun x => p (z⁻¹*x)) F.resTime:=by
 intro x y h
 exact hp (by rw [map_mul,map_mul,h])
def left (z:TimeAxis):Profile where
 toFun x:=p (z⁻¹*x)
 level':=by
  obtain ⟨F,hF⟩:=p.level
  exact ⟨F,hF.left_fun z⟩
 meas g:=p.measurable.comp (by have := @TimeType.continuous_mk; fun_prop)
 tail:=p.tail.shift z.t (fun x => z⁻¹*x) (fun x => by simp [sub_eq_add_neg,add_comm])
@[simp] lemma left_apply (x):p.left z x=p (z⁻¹*x):=rfl
lemma AtLevel.left {p} (hp:AtLevel p F) (z):(p.left z).AtLevel F:=hp.left_fun _
lemma AtLevel.right_fun {p} (hp:AtLevel p F) (z:TimeAxis):
  Function.FactorsThrough (fun x => p (x*z⁻¹)) F.resTime:=by
 intro x y h
 exact hp (by rw [map_mul,map_mul,h])
def right (z:TimeAxis):Profile where
 toFun x:=p (x*z⁻¹)
 level':=by
  obtain ⟨F,hF⟩:=p.level
  exact ⟨F,hF.right_fun z⟩
 meas g:=p.measurable.comp (by have := @TimeType.continuous_mk; fun_prop)
 tail:=p.tail.shift z.t (fun x => x*z⁻¹) (fun x => by simp [sub_eq_add_neg])
@[simp] lemma right_apply (x):p.right z x=p (x*z⁻¹):=rfl
lemma AtLevel.right {p} (hp:AtLevel p F) (z):(p.right z).AtLevel F:=hp.right_fun _
def U:Profile:=exp (-z.t/2)•p.right z
@[simp] lemma U_apply (x):p.U z x=exp (-z.t/2)*p (x*z⁻¹):=rfl
lemma AtLevel.U {p} (hp:AtLevel p F) (z):(p.U z).AtLevel F:=(hp.right z).smul _
@[simp] lemma bal_transpose:p.transpose.bal z=p.bal z⁻¹:=by
 rw [bal,transpose_apply,TimeType.R, ← mul_assoc, ← exp_neg, ← exp_add,bal,
  TimeType.inv_t,show z.t/2 + -z.t = -z.t/2 by ring]
@[simp] lemma bal_U (x):(p.U z).bal x=p.bal (x*z⁻¹):=by
 rw [bal,U_apply, ← mul_assoc, ← exp_add,bal,TimeType.mul_t,TimeType.inv_t,add_div]
end Profile
end BSD.P2
end CurveBSD
section
open Filter
namespace CurveBSD
open MeasureTheory Real Set Filter
open scoped Topology
namespace BSD.P2.Profile
variable (p q:Profile) (z w:TimeAxis) (F K:Level)
def balDown (x:F.Time):ℝ:=exp (x.t/2)*p.down F x
lemma balDown_eq (x):p.balDown F x=p.bal (F.liftTime x):=rfl
lemma measurable_balDown:Measurable (p.balDown F):=
 by
  have E:p.balDown F=p.bal∘F.liftTime:=funext (p.balDown_eq F)
  rw [E]
  exact p.measurable_bal.comp F.continuous_liftTime.measurable
def balEval:Profile →ₗ[ℝ] ℝ:=
 exp (z.t/2)•eval z
@[simp] lemma balEval_apply:balEval z p=p.bal z:=rfl
lemma bal_le_bal:p.bal z≤q.bal z ↔ p z≤q z:=
 mul_le_mul_iff_right₀ (exp_pos _)
@[simp] lemma bal_eq_bal:p.bal z=q.bal z ↔ p z=q z:=
 mul_right_inj' (exp_ne_zero _)
@[simp] lemma bal_eq_zero:p.bal z=0 ↔ p z=0:=by simp [bal]
@[simp] lemma down_zero (x):
  (0:Profile).down F x=0:=rfl
@[simp] lemma down_add (x):
  (p+q).down F x=p.down F x+q.down F x:=rfl
@[simp] lemma down_neg (x):
  (-p).down F x = -p.down F x:=rfl
@[simp] lemma down_sub (x):
  (p-q).down F x=p.down F x-q.down F x:=rfl
@[simp] lemma down_smul (r:ℝ) (x):
  (r•p).down F x=r*p.down F x:=rfl
@[simp] lemma down_nsmul (n:ℕ) (x):
  (n•p).down F x=n•p.down F x:=rfl
@[simp] lemma down_zsmul (n:ℤ) (x):
  (n•p).down F x=n•p.down F x:=rfl
@[simp] lemma down_sup (x):
  (p⊔q).down F x=max (p.down F x) (q.down F x):=rfl
@[simp] lemma down_inf (x):
  (p⊓q).down F x=min (p.down F x) (q.down F x):=rfl
@[simp] lemma down_abs (x):
  (|p|).down F x = |p.down F x| := rfl
@[simp] lemma down_posPart (x):
  (p⁺).down F x=(p.down F x)⁺ := rfl
@[simp] lemma down_negPart (x):
  (p⁻).down F x=(p.down F x)⁻:=rfl
@[simp] lemma bal_zero:
  (0:Profile).bal z=0:=map_zero (balEval z)
@[simp] lemma bal_add:
  (p+q).bal z=p.bal z+q.bal z:=map_add (balEval z) _ _
@[simp] lemma bal_neg:
  (-p).bal z = -p.bal z:=map_neg (balEval z) p
@[simp] lemma bal_sub:
  (p-q).bal z=p.bal z-q.bal z:=map_sub (balEval z) _ _
@[simp] lemma bal_smul (r:ℝ):
  (r•p).bal z=r*p.bal z:=map_smul (balEval z) _ _
@[simp] lemma bal_nsmul (n:ℕ):
  (n•p).bal z=n•p.bal z:=map_nsmul (balEval z) _ _
@[simp] lemma bal_zsmul (n:ℤ):
  (n•p).bal z=n•p.bal z:=map_zsmul (balEval z) _ _
@[simp] lemma bal_sup:
  (p⊔q).bal z=max (p.bal z) (q.bal z):=mul_max_of_nonneg _ _ (exp_pos _).le
@[simp] lemma bal_inf:
  (p⊓q).bal z=min (p.bal z) (q.bal z):=mul_min_of_nonneg _ _ (exp_pos _).le
@[simp] lemma bal_abs:
  (|p|).bal z = |p.bal z| := by simp [bal]
@[simp] lemma bal_posPart:
  (p⁺).bal z=(p.bal z)⁺ := by simp [posPart_def]
@[simp] lemma bal_negPart:
  (p⁻).bal z=(p.bal z)⁻:=by simp [negPart_def]
@[simp] lemma balDown_zero (x):
  (0:Profile).balDown F x=0:=by simp only [balDown_eq,bal_zero]
@[simp] lemma balDown_add (x):
  (p+q).balDown F x=p.balDown F x+q.balDown F x:=by simp only [balDown_eq,bal_add]
@[simp] lemma balDown_neg (x):
  (-p).balDown F x = -p.balDown F x:=by simp only [balDown_eq,bal_neg]
@[simp] lemma balDown_sub (x):
  (p-q).balDown F x=p.balDown F x-q.balDown F x:=by simp only [balDown_eq,bal_sub]
@[simp] lemma balDown_smul (r:ℝ) (x):
  (r•p).balDown F x=r*p.balDown F x:=by simp only [balDown_eq,bal_smul]
@[simp] lemma balDown_nsmul (n:ℕ) (x):
  (n•p).balDown F x=n•p.balDown F x:=by simp only [balDown_eq,bal_nsmul]
@[simp] lemma balDown_zsmul (n:ℤ) (x):
  (n•p).balDown F x=n•p.balDown F x:=by simp only [balDown_eq,bal_zsmul]
@[simp] lemma balDown_sup (x):
  (p⊔q).balDown F x=max (p.balDown F x) (q.balDown F x):=by simp only [balDown_eq,bal_sup]
@[simp] lemma balDown_inf (x):
  (p⊓q).balDown F x=min (p.balDown F x) (q.balDown F x):=by simp only [balDown_eq,bal_inf]
@[simp] lemma balDown_abs (x):
  (|p|).balDown F x = |p.balDown F x| := by simp only [balDown_eq,bal_abs]
@[simp] lemma balDown_posPart (x):
  (p⁺).balDown F x=(p.balDown F x)⁺ := by simp only [balDown_eq,bal_posPart]
@[simp] lemma balDown_negPart (x):
  (p⁻).balDown F x=(p.balDown F x)⁻:=by simp only [balDown_eq,bal_negPart]
lemma le_iff_bal:p≤q ↔ ∀ z,p.bal z≤q.bal z:=by
 simp only [bal_le_bal]
 rfl
lemma ext_bal {p q:Profile} (h : ∀ z,p.bal z=q.bal z):p=q:=
 ext fun z => (bal_eq_bal ..).mp (h z)
@[simp] lemma transpose_zero:
  (0:Profile).transpose=0:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_zero]
@[simp] lemma transpose_add:
  (p+q).transpose=p.transpose+q.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_add]
@[simp] lemma transpose_neg:
  (-p).transpose = -p.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_neg]
@[simp] lemma transpose_sub:
  (p-q).transpose=p.transpose-q.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_sub]
@[simp] lemma transpose_smul (r:ℝ):
  (r•p).transpose=r•p.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_smul]
@[simp] lemma transpose_nsmul (n:ℕ):
  (n•p).transpose=n•p.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_nsmul]
@[simp] lemma transpose_zsmul (n:ℤ):
  (n•p).transpose=n•p.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_zsmul]
@[simp] lemma transpose_sup:
  (p⊔q).transpose=p.transpose⊔q.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_sup]
@[simp] lemma transpose_inf:
  (p⊓q).transpose=p.transpose⊓q.transpose:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_inf]
@[simp] lemma transpose_abs:
  (|p|).transpose = |p.transpose| := by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_abs]
@[simp] lemma transpose_posPart:
  (p⁺).transpose=p.transpose⁺ := by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_posPart]
@[simp] lemma transpose_negPart:
  (p⁻).transpose=p.transpose⁻:=by
 exact ext_bal fun _ => by simp only [bal_transpose,bal_negPart]
@[simp] lemma left_zero:
  (0:Profile).left z=0:=rfl
@[simp] lemma left_add:
  (p+q).left z=p.left z+q.left z:=rfl
@[simp] lemma left_neg:
  (-p).left z = -p.left z:=rfl
@[simp] lemma left_sub:
  (p-q).left z=p.left z-q.left z:=rfl
@[simp] lemma left_smul (r:ℝ):
  (r•p).left z=r•p.left z:=rfl
@[simp] lemma left_nsmul (n:ℕ):
  (n•p).left z=n•p.left z:=rfl
@[simp] lemma left_zsmul (n:ℤ):
  (n•p).left z=n•p.left z:=rfl
@[simp] lemma left_sup:
  (p⊔q).left z=(p.left z)⊔(q.left z):=rfl
@[simp] lemma left_inf:
  (p⊓q).left z=(p.left z)⊓(q.left z):=rfl
@[simp] lemma left_abs:
  (|p|).left z = |p.left z| := rfl
@[simp] lemma left_posPart:
  (p⁺).left z=(p.left z)⁺ := rfl
@[simp] lemma left_negPart:
  (p⁻).left z=(p.left z)⁻:=rfl
@[simp] lemma right_zero:
  (0:Profile).right z=0:=rfl
@[simp] lemma right_add:
  (p+q).right z=p.right z+q.right z:=rfl
@[simp] lemma right_neg:
  (-p).right z = -p.right z:=rfl
@[simp] lemma right_sub:
  (p-q).right z=p.right z-q.right z:=rfl
@[simp] lemma right_smul (r:ℝ):
  (r•p).right z=r•p.right z:=rfl
@[simp] lemma right_nsmul (n:ℕ):
  (n•p).right z=n•p.right z:=rfl
@[simp] lemma right_zsmul (n:ℤ):
  (n•p).right z=n•p.right z:=rfl
@[simp] lemma right_sup:
  (p⊔q).right z=(p.right z)⊔(q.right z):=rfl
@[simp] lemma right_inf:
  (p⊓q).right z=(p.right z)⊓(q.right z):=rfl
@[simp] lemma right_abs:
  (|p|).right z = |p.right z| := rfl
@[simp] lemma right_posPart:
  (p⁺).right z=(p.right z)⁺ := rfl
@[simp] lemma right_negPart:
  (p⁻).right z=(p.right z)⁻:=rfl
@[simp] lemma U_zero:
  (0:Profile).U z=0:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_zero]
@[simp] lemma U_add:
  (p+q).U z=p.U z+q.U z:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_add]
@[simp] lemma U_neg:
  (-p).U z = -p.U z:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_neg]
@[simp] lemma U_sub:
  (p-q).U z=p.U z-q.U z:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_sub]
@[simp] lemma U_smul (r:ℝ):
  (r•p).U z=r•p.U z:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_smul]
@[simp] lemma U_nsmul (n:ℕ):
  (n•p).U z=n•p.U z:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_nsmul]
@[simp] lemma U_zsmul (n:ℤ):
  (n•p).U z=n•p.U z:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_zsmul]
@[simp] lemma U_sup:
  (p⊔q).U z=(p.U z)⊔(q.U z):=by
 exact ext_bal fun _ => by simp only [bal_U,bal_sup]
@[simp] lemma U_inf:
  (p⊓q).U z=(p.U z)⊓(q.U z):=by
 exact ext_bal fun _ => by simp only [bal_U,bal_inf]
@[simp] lemma U_abs:
  (|p|).U z = |p.U z| := by
 exact ext_bal fun _ => by simp only [bal_U,bal_abs]
@[simp] lemma U_posPart:
  (p⁺).U z=(p.U z)⁺ := by
 exact ext_bal fun _ => by simp only [bal_U,bal_posPart]
@[simp] lemma U_negPart:
  (p⁻).U z=(p.U z)⁻:=by
 exact ext_bal fun _ => by simp only [bal_U,bal_negPart]
@[simp] lemma left_one:p.left 1=p:=by apply Profile.ext; intro u; simp
@[simp] lemma right_one:p.right 1=p:=by apply Profile.ext; intro u; simp
@[simp] lemma U_one:p.U 1=p:=by apply Profile.ext; intro u; simp
lemma left_left:(p.left z).left w=p.left (w*z):=by apply Profile.ext; intro u; simp [mul_assoc]
lemma right_right:(p.right z).right w=p.right (z*w):=by apply Profile.ext; intro u; simp [mul_assoc]
lemma U_U:(p.U z).U w=p.U (z*w):=
 ext_bal fun _ => by simp [mul_assoc]
@[simp] lemma transpose_le_transpose:p.transpose≤q.transpose ↔ p≤q:=by
 rw [le_iff_bal,le_iff_bal]
 simp only [bal_transpose]
 symm
 exact inv_surjective.forall
@[simp] lemma left_le_left:p.left z≤q.left z ↔ p≤q:=by
 symm
 rw [le_def]
 exact (mul_left_surjective z⁻¹).forall
@[simp] lemma right_le_right:p.right z≤q.right z ↔ p≤q:=by
 symm
 rw [le_def]
 exact (mul_right_surjective z⁻¹).forall
@[simp] lemma U_le_U:p.U z≤q.U z ↔ p≤q:=by
 rw [le_iff_bal,le_iff_bal]
 simp only [bal_U]
 symm
 exact (mul_right_surjective z⁻¹).forall
variable {ι:Type*}
@[simp] lemma down_sum (s:Finset ι) (f:ι → Profile) (x):
  (∑ i∈s,f i).down F x = ∑ i∈s,(f i).down F x:=sum_apply ..
@[simp] lemma bal_sum (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).bal z = ∑ i∈s,(f i).bal z:=map_sum (balEval z) _ _
@[simp] lemma balDown_sum (s:Finset ι) (f:ι → Profile) (x):
  (∑ i∈s,f i).balDown F x = ∑ i∈s,(f i).balDown F x:=
 bal_sum (F.liftTime x) s f
def transposeEquiv:Profile ≃+o Profile where
 toFun p:=p.transpose
 invFun p:=p.transpose
 left_inv _:=by simp [transpose_transpose]
 right_inv _:=by simp [transpose_transpose]
 map_add' _ _:=transpose_add ..
 map_le_map_iff':=transpose_le_transpose ..
@[simp] lemma transposeEquiv_apply:transposeEquiv p=p.transpose:=rfl
@[simp] lemma transpose_nonneg:0≤p.transpose ↔ 0≤p:=by
 simpa only [transpose_zero] using transpose_le_transpose 0 p
@[simp] lemma transpose_sum (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).transpose = ∑ i∈s,(f i).transpose:=map_sum (transposeEquiv) _ _
def leftEquiv:Profile ≃+o Profile where
 toFun p:=p.left z
 invFun p:=p.left z⁻¹
 left_inv _:=by simp [left_left]
 right_inv _:=by simp [left_left]
 map_add' _ _:=left_add ..
 map_le_map_iff':=left_le_left ..
@[simp] lemma leftEquiv_apply:leftEquiv z p=p.left z:=rfl
@[simp] lemma left_nonneg:0≤p.left z ↔ 0≤p:=by
 simpa only [left_zero] using left_le_left 0 p z
@[simp] lemma left_sum (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).left z = ∑ i∈s,(f i).left z:=map_sum (leftEquiv z) _ _
def rightEquiv:Profile ≃+o Profile where
 toFun p:=p.right z
 invFun p:=p.right z⁻¹
 left_inv _:=by simp [right_right]
 right_inv _:=by simp [right_right]
 map_add' _ _:=right_add ..
 map_le_map_iff':=right_le_right ..
@[simp] lemma rightEquiv_apply:rightEquiv z p=p.right z:=rfl
@[simp] lemma right_nonneg:0≤p.right z ↔ 0≤p:=by
 simpa only [right_zero] using right_le_right 0 p z
@[simp] lemma right_sum (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).right z = ∑ i∈s,(f i).right z:=map_sum (rightEquiv z) _ _
def UEquiv:Profile ≃+o Profile where
 toFun p:=p.U z
 invFun p:=p.U z⁻¹
 left_inv _:=by simp [U_U]
 right_inv _:=by simp [U_U]
 map_add' _ _:=U_add ..
 map_le_map_iff':=U_le_U ..
@[simp] lemma UEquiv_apply:UEquiv z p=p.U z:=rfl
@[simp] lemma U_nonneg:0≤p.U z ↔ 0≤p:=by
 simpa only [U_zero] using U_le_U 0 p z
@[simp] lemma U_sum (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).U z = ∑ i∈s,(f i).U z:=map_sum (UEquiv z) _ _
lemma transpose_right:(p.right z).transpose=z.R•(p.transpose.left z⁻¹):=by
 apply Profile.ext; intro x
 rw [transpose_apply,right_apply,smul_apply,left_apply,inv_inv,transpose_apply,
  TimeType.mul_R,mul_inv,mul_inv_rev,mul_assoc,mul_inv_cancel_left₀ z.R_ne_zero]
lemma transpose_left:(p.left z).transpose=z.R•(p.transpose.right z⁻¹):=by
 apply Profile.ext; intro x
 rw [transpose_apply,left_apply,smul_apply,right_apply,inv_inv,transpose_apply,
  TimeType.mul_R,mul_inv_rev,mul_inv_rev,mul_assoc,mul_inv_cancel_left₀ z.R_ne_zero]
lemma bal_left:(p.left z).bal w=exp (z.t/2)*p.bal (z⁻¹*w):=by
 rw [bal,left_apply,bal,TimeType.mul_t,TimeType.inv_t, ← mul_assoc, ← exp_add,
  show z.t/2+(-z.t+w.t)/2=w.t/2 by ring]
lemma bal_right:(p.right z).bal w=exp (z.t/2)*p.bal (w*z⁻¹):=by
 rw [bal,right_apply,bal,TimeType.mul_t,TimeType.inv_t, ← mul_assoc, ← exp_add,
  show z.t/2+(w.t+ -z.t)/2=w.t/2 by ring]
lemma down_mono {p q:Profile} (h:p≤q):p.down F≤q.down F:=
 fun _ => h _
variable {p q F K}
namespace AtLevel
lemma balDown_resTime (hp:p.AtLevel F) (x):p.balDown F (F.resTime x)=p.bal x:=by
 simp only [balDown,hp.down_resTime,bal,Level.resTime_t]
lemma le_iff_down (hp:p.AtLevel F) (hq:q.AtLevel F):
  p≤q ↔ p.down F≤q.down F:=
 ⟨down_mono F,fun h z => by
  rw [← hp.down_resTime z, ← hq.down_resTime z]; exact h _⟩
lemma balDown_transpose (hp:p.AtLevel F) (x):
  p.transpose.balDown F x=p.balDown F x⁻¹:=by
 obtain ⟨z,rfl⟩:=F.surjective_resTime x
 rw [hp.transpose.balDown_resTime, ← map_inv,hp.balDown_resTime,bal_transpose]
lemma balDown_left (hp:p.AtLevel F) (z x):
  (p.left z).balDown F x=exp (z.t/2)*p.balDown F ((F.resTime z)⁻¹*x):=by
 obtain ⟨w,rfl⟩:=F.surjective_resTime x
 rw [(hp.left z).balDown_resTime, ← map_inv, ← map_mul,hp.balDown_resTime,bal_left]
lemma down_right (hp:p.AtLevel F) (z x):
  (p.right z).down F x=p.down F (x*(F.resTime z)⁻¹):=by
 obtain ⟨w,rfl⟩:=F.surjective_resTime x
 rw [(hp.right z).down_resTime, ← map_inv, ← map_mul,hp.down_resTime,right_apply]
lemma balDown_right (hp:p.AtLevel F) (z x):
  (p.right z).balDown F x=exp (z.t/2)*p.balDown F (x*(F.resTime z)⁻¹):=by
 obtain ⟨w,rfl⟩:=F.surjective_resTime x
 rw [(hp.right z).balDown_resTime, ← map_inv, ← map_mul,hp.balDown_resTime,bal_right]
end AtLevel
end BSD.P2.Profile
namespace BSD.P2.TimeType
variable {G:Type*} [TopologicalSpace G]
variable [CompactSpace G]
lemma isCompact_preimage_t {s:Set ℝ} (h:IsCompact s):
  IsCompact ((@t G) ⁻¹' s):=by
 have he:(@t G) ⁻¹' s=homeo ⁻¹' (s ×ˢ univ):=by ext z; exact (and_iff_left trivial).symm
 rw [he]
 exact homeo.isCompact_preimage.mpr (h.prod isCompact_univ)
lemma hasCompactSupport_iff [T2Space G] {E:Type*} [Zero E] {f:TimeType G → E}:
  HasCompactSupport f ↔ ∃ L, ∀ z,f z≠0 → |z.t| ≤ L:=by
 constructor
 · intro h
   obtain ⟨L,hL⟩:=h.bddAbove_image continuous_t.abs.continuousOn
   exact ⟨L,fun z hz => hL ⟨z,subset_closure hz,rfl⟩⟩
 · rintro ⟨L,h⟩
   exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_preimage_t (s:=Icc (-L) L) isCompact_Icc)
    (fun z hz => abs_le.mp (h z hz))
end BSD.P2.TimeType
namespace BSD.P2.Profile
variable {p q:Profile} {F K:Level}
lemma unbal (p:Profile) (z):exp (-z.t/2)*p.bal z=p z:=by
 rw [bal, ←mul_assoc, ←exp_add,neg_div,neg_add_cancel,exp_zero,one_mul]
lemma hasCompactSupport_iff:HasCompactSupport p ↔ p.Compact:=
 TimeType.hasCompactSupport_iff
namespace Compact
lemma hasCompactSupport (hp:p.Compact):HasCompactSupport p:=hasCompactSupport_iff.mpr hp
lemma hasCompactSupport_down (hp:p.Compact) (F:Level):
  HasCompactSupport (p.down F):=
 TimeType.hasCompactSupport_iff.mpr (hp.imp fun _ h x => h (F.liftTime x))
lemma mono (hp:p.Compact) (h : ∀ z,p z=0 → q z=0):q.Compact:=
 hp.imp fun _ h' z hz => h' z (mt (h z) hz)
lemma mono₂ (hp:p.Compact) (hq:q.Compact) {r:Profile}
  (h : ∀ z,p z=0 → q z=0 → r z=0):r.Compact:=by
 obtain ⟨L,hL⟩:=hp
 obtain ⟨M,hM⟩:=hq
 refine ⟨max L M,fun z hz => ?_⟩
 by_cases hpz:p z=0
 · exact le_max_of_le_right (hM z (mt (h z hpz) hz))
 · exact le_max_of_le_left (hL z hpz)
@[simp] lemma zero:(0:Profile).Compact:=⟨0,by simp⟩
lemma add (hp:p.Compact) (hq:q.Compact):(p+q).Compact:=
 hp.mono₂ hq fun z h k => by simp [h,k]
lemma sub (hp:p.Compact) (hq:q.Compact):(p-q).Compact:=
 hp.mono₂ hq fun z h k => by simp [h,k]
lemma smul (hp:p.Compact) (r:ℝ):(r•p).Compact:=
 hp.mono fun z h => by simp [h]
lemma sup (hp:p.Compact) (hq:q.Compact):(p⊔q).Compact:=
 hp.mono₂ hq fun z h k => by simp [h,k]
lemma inf (hp:p.Compact) (hq:q.Compact):(p⊓q).Compact:=
 hp.mono₂ hq fun z h k => by simp [h,k]
lemma posPart (hp:p.Compact):(p⁺).Compact:=
 hp.mono fun z h => by simp [h]
lemma negPart (hp:p.Compact):(p⁻).Compact:=
 hp.mono fun z h => by simp [h]
lemma left (hp:p.Compact) (z):(p.left z).Compact:=
 hasCompactSupport_iff.mp (hp.hasCompactSupport.comp_homeomorph (.mulLeft z⁻¹))
lemma right (hp:p.Compact) (z):(p.right z).Compact:=
 hasCompactSupport_iff.mp (hp.hasCompactSupport.comp_homeomorph (.mulRight z⁻¹))
lemma U (hp:p.Compact) (z):(p.U z).Compact:=(hp.right z).smul _
lemma transpose (hp:p.Compact):p.transpose.Compact:=by
 obtain ⟨L,h⟩:=hp
 refine ⟨L,fun z hz => ?_⟩
 simp at hz
 simpa using h z⁻¹ hz
end Compact
def compactModule:Submodule ℝ Profile :=
 { carrier:={p | p.Compact}
 , zero_mem':=Compact.zero
 , add_mem':=Compact.add
 , smul_mem' _ _ hp:=Compact.smul hp _ }
lemma Compact.sum {ι:Type*} {s:Finset ι} {f:ι → Profile}
  (h : ∀ i∈s,(f i).Compact):
  (∑ i∈s,f i).Compact:=compactModule.sum_mem h
lemma Compact.hasCompactSupport_slice (hp:p.Compact) (g:GQ):
  HasCompactSupport (fun t => p ⟨t,g⟩):=
 let ⟨L,h⟩:=hp
 .of_support_subset_isCompact (K:=Icc (-L) L) isCompact_Icc
  fun t ht => abs_le.mp (h ⟨t,g⟩ ht)
variable {a C:ℝ}
lemma Bound.down (h:Bound a C p) (F):Bound a C (p.down F):=
 fun x => h (F.liftTime x)
lemma tail_down (p:Profile) (F):Tail (p.down F):=
 let ⟨a,ha,C,h⟩:=p.tail
 ⟨a,ha,C,h.down F⟩
lemma Bound.nonneg (h:Bound a C p):0≤C:=
 le_trans (by positivity) (h 1)
lemma Bound.abs_bal_le (h:Bound a C p) (z):
  |p.bal z| ≤ C*exp (-a * |z.t|):=by
 rw [neg_mul,exp_neg,mul_comm C]
 exact (le_inv_mul_iff₀ (exp_pos _)).mpr (h z)
lemma Bound.abs_le (h:Bound a C p) (z):
  |p z| ≤ C*exp (-(a-1/2) * |z.t|):=by
 rw [neg_mul,exp_neg,mul_comm C]
 apply (le_inv_mul_iff₀ (exp_pos _)).mpr
 refine le_trans ?_ (Bound.iff'.mp h z)
 gcongr
 linarith [neg_le_abs z.t]
lemma Bound.abs_R_le (h:Bound a C p) (z):
  |z.R*p z| ≤ C*exp (-(a-1/2) * |z.t|):=by
 have ht:Bound a C p.transpose:=h.transpose
 simpa only [transpose_inv,TimeType.inv_t,abs_neg] using ht.abs_le z⁻¹
variable (p)
variable {G:Type*}
def ExpBounded (f:TimeType G → ℝ):Prop:=
 ∃ a>(0:ℝ), ∃ C≥(0:ℝ), ∀ z, |f z| ≤ C*exp (-a * |z.t|)
lemma ExpBounded.bounded {f:TimeType G → ℝ} (h:ExpBounded f):
  ∃ C, ∀ z, |f z| ≤ C:=by
 obtain ⟨a,ha,C,hC,h⟩:=h
 exact ⟨C,fun z => (h z).trans (mul_le_of_le_one_right hC
  (exp_le_one_iff.mpr (by rw [neg_mul,neg_nonpos]; positivity)))⟩
lemma ExpBounded.liftTime {f:TimeAxis → ℝ} (h:ExpBounded f) (F:Level):
  ExpBounded (f∘F.liftTime):=
 let ⟨a,ha,C,hC,h⟩:=h
 ⟨a,ha,C,hC,fun x => h (F.liftTime x)⟩
lemma expBounded:ExpBounded p:=
 let ⟨a,ha,C,h⟩:=p.tail
 ⟨a-1/2,sub_pos.mpr ha,C,h.nonneg,h.abs_le⟩
lemma expBounded_bal:ExpBounded p.bal:=
 let ⟨a,ha,C,h⟩:=p.tail
 ⟨a,(by norm_num:(0:ℝ)<1/2).trans ha,C,h.nonneg,h.abs_bal_le⟩
lemma expBounded_R:ExpBounded (fun z => z.R*p z):=
 let ⟨a,ha,C,h⟩:=p.tail
 ⟨a-1/2,sub_pos.mpr ha,C,h.nonneg,h.abs_R_le⟩
lemma bounded : ∃ C, ∀ z, |p z| ≤ C:=p.expBounded.bounded
lemma bounded_bal : ∃ C, ∀ z, |p.bal z| ≤ C:=p.expBounded_bal.bounded
lemma bounded_R : ∃ C, ∀ z:TimeAxis, |z.R*p z| ≤ C:=p.expBounded_R.bounded
lemma expBounded_down (F):ExpBounded (p.down F):=p.expBounded.liftTime F
lemma expBounded_balDown (F):ExpBounded (p.balDown F):=p.expBounded_bal.liftTime F
lemma expBounded_R_down (F):ExpBounded (fun x => x.R*p.down F x):=
 p.expBounded_R.liftTime F
end BSD.P2.Profile
end CurveBSD
end
section
open Filter
namespace CurveBSD
open MeasureTheory Real Set Filter
namespace BSD.P2
namespace Profile
variable {a:ℝ}
lemma integrable_exp_abs (ha:0<a):
  Integrable (fun t:ℝ => exp (-a * |t|)):=by
 rw [← integrableOn_univ, ← (show Iic (0:ℝ)∪Ioi 0=univ from Iic_union_Ioi)]
 refine IntegrableOn.union ?_ ?_
 · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
   intro t ht; dsimp; rw [abs_of_nonpos ht,neg_mul_neg]
 · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun ?_ measurableSet_Ioi
   intro t ht; dsimp; rw [abs_of_pos ht]
lemma integral_exp_abs (ha:0<a) : ∫ t:ℝ,exp (-a * |t|)=2/a:=by
 rw [← integral_add_compl measurableSet_Iic (integrable_exp_abs ha) (s:=Iic 0),
  compl_Iic]
 rw [setIntegral_congr_fun measurableSet_Iic (g:=fun t => exp (a*t)),
  setIntegral_congr_fun measurableSet_Ioi (g:=fun t => exp (-a*t)),
  integral_exp_mul_Iic ha,integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
 · simp; ring
 · intro t ht; dsimp; rw [abs_of_pos ht]
 · intro t ht; dsimp; rw [abs_of_nonpos ht,neg_mul_neg]
lemma integral_comp_of_mp {α β E:Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure α} {ν:Measure β}
  {φ:α → β} (hφ:MeasurePreserving φ μ ν) {f:β → E}
  (hf:AEStronglyMeasurable f ν):
  ∫ x,f (φ x) ∂μ = ∫ y,f y ∂ν:=by
 rw [← hφ.map_eq] at hf ⊢
 exact (integral_map hφ.measurable.aemeasurable hf).symm
section Exp
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
lemma integrable_time_exp (ha:0<a):
  Integrable (fun z:TimeType G => exp (-a * |z.t|)):=
 TimeType.measurePreserving_t.integrable_comp_of_integrable (integrable_exp_abs ha)
lemma integral_time_exp (ha:0<a):
  ∫ z:TimeType G,exp (-a * |z.t|)=2/a:=
 (integral_comp_of_mp TimeType.measurePreserving_t
  (integrable_exp_abs ha).aestronglyMeasurable).trans (integral_exp_abs ha)
lemma ExpBounded.integrable {f:TimeType G → ℝ} (h:ExpBounded f) (hm:Measurable f):
  Integrable f:=by
 obtain ⟨a,ha,C,_,h⟩:=h
 exact ((integrable_time_exp ha).const_mul C).mono' hm.aestronglyMeasurable
  (Eventually.of_forall h)
lemma integral_abs_le_of_bound {f:TimeType G → ℝ} (hf:Integrable f)
  {C:ℝ} (ha:0<a) (h : ∀ z, |f z| ≤ C*exp (-a * |z.t|)):
  ∫ z, |f z| ≤ C*(2/a):=by
 rw [← integral_time_exp (G:=G) ha, ← integral_const_mul]
 exact integral_mono hf.abs ((integrable_time_exp ha).const_mul C) h
end Exp
lemma ExpBounded.integrable_slice {G:Type*} [TopologicalSpace G] {f:TimeType G → ℝ}
  (h:ExpBounded f) (hm:Measurable f) (g:G):Integrable fun t => f ⟨t,g⟩:=by
 obtain ⟨a,ha,C,_,h⟩:=h
 have m:=hm.comp
  (TimeType.continuous_mk continuous_id (continuous_const (y:=g))).measurable
 exact ((integrable_exp_abs ha).const_mul C).mono' m.aestronglyMeasurable
  (Eventually.of_forall fun t => h ⟨t,g⟩)
variable (p q:Profile) (F:Level)
lemma integrable:Integrable p:=
 p.expBounded.integrable p.measurable
lemma integrable_slice (g:GQ):
  Integrable (fun t => p ⟨t,g⟩):=
 p.expBounded.integrable_slice p.measurable g
lemma integrable_bal:Integrable p.bal:=
 p.expBounded_bal.integrable p.measurable_bal
lemma integrable_bal_slice (g:GQ):
  Integrable (fun t => p.bal ⟨t,g⟩):=
 p.expBounded_bal.integrable_slice p.measurable_bal g
lemma integrable_R:Integrable (fun z:TimeAxis => z.R*p z):=
 p.expBounded_R.integrable (TimeType.measurable_R.mul p.measurable)
lemma integrable_down:Integrable (p.down F):=
 (p.expBounded_down F).integrable (p.measurable_down F)
lemma integrable_balDown:Integrable (p.balDown F):=
 (p.expBounded_balDown F).integrable (p.measurable_balDown F)
lemma integrable_balDown_slice (g:F.G):
  Integrable (fun t => (p.balDown F) ⟨t,g⟩):=
 (p.expBounded_balDown F).integrable_slice (p.measurable_balDown F) g
lemma integrable_R_down:Integrable (fun x:F.Time => x.R*p.down F x):=
 (p.expBounded_R_down F).integrable (TimeType.measurable_R.mul (p.measurable_down F))
lemma integral_res {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f:F.Time → E} (hf:AEStronglyMeasurable f):
  ∫ z,f (F.resTime z) = ∫ x,f x:=
 integral_comp_of_mp
  (TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res) hf
variable {F p q}
lemma AtLevel.mu_eq (hp:p.AtLevel F):p.mu = ∫ x,p.down F x:=by
 rw [← integral_res F (p.integrable_down F).aestronglyMeasurable]
 simp only [hp.down_resTime,mu]
lemma AtLevel.nu_eq (hp:p.AtLevel F):p.nu = ∫ x:F.Time,x.R*p.down F x:=by
 rw [← integral_res F (p.integrable_R_down F).aestronglyMeasurable]
 simp only [hp.down_resTime,nu,Level.resTime_R]
@[simp] lemma mu_transpose (p:Profile):p.transpose.mu=p.nu:=by
 unfold mu nu
 rw [← integral_inv_eq_self]
 simp only [transpose_inv]
@[simp] lemma nu_transpose (p:Profile):p.transpose.nu=p.mu:=by
 rw [← mu_transpose,transpose_transpose]
lemma mu_mono (h:p≤q):p.mu≤q.mu:=
 integral_mono p.integrable q.integrable h
lemma nu_mono (h:p≤q):p.nu≤q.nu:=by
 simpa using mu_mono ((transpose_le_transpose ..).mpr h)
def muLinear:Profile →ₗ[ℝ] ℝ where
 toFun:=mu
 map_add' p q:=integral_add p.integrable q.integrable
 map_smul' r p:=integral_const_mul r p
def nuLinear:Profile →ₗ[ℝ] ℝ where
 toFun:=nu
 map_add' p q:=by
  simp only [← mu_transpose,transpose_add]
  exact map_add muLinear _ _
 map_smul' r p:=by
  simp only [← mu_transpose,transpose_smul]
  exact map_smul muLinear _ _
variable (p q)
@[simp] lemma muLinear_apply:muLinear p=p.mu:=rfl
@[simp] lemma mu_zero:
  (0:Profile).mu=0:=map_zero muLinear
@[simp] lemma mu_add:
  (p+q).mu=p.mu+q.mu:=map_add muLinear ..
@[simp] lemma mu_neg:
  (-p).mu = -p.mu:=map_neg muLinear ..
@[simp] lemma mu_sub:
  (p-q).mu=p.mu-q.mu:=map_sub muLinear ..
@[simp] lemma mu_smul (r:ℝ):
  (r•p).mu=r*p.mu:=map_smul muLinear ..
@[simp] lemma mu_nsmul (n:ℕ):
  (n•p).mu=n•p.mu:=map_nsmul muLinear ..
@[simp] lemma mu_zsmul (n:ℤ):
  (n•p).mu=n•p.mu:=map_zsmul muLinear ..
@[simp] lemma mu_sum {ι:Type*} (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).mu = ∑ i∈s,(f i).mu:=map_sum muLinear _ _
lemma mu_nonneg {p:Profile} (h:0≤p):0≤p.mu:=
 mu_zero ▸ mu_mono h
lemma abs_mu_le : |p.mu| ≤ (|p|).mu:=by
 rw [abs_le, ← mu_neg]
 exact ⟨mu_mono (fun _ => neg_abs_le _),mu_mono (le_abs_self _)⟩
@[simp] lemma nuLinear_apply:nuLinear p=p.nu:=rfl
@[simp] lemma nu_zero:
  (0:Profile).nu=0:=map_zero nuLinear
@[simp] lemma nu_add:
  (p+q).nu=p.nu+q.nu:=map_add nuLinear ..
@[simp] lemma nu_neg:
  (-p).nu = -p.nu:=map_neg nuLinear ..
@[simp] lemma nu_sub:
  (p-q).nu=p.nu-q.nu:=map_sub nuLinear ..
@[simp] lemma nu_smul (r:ℝ):
  (r•p).nu=r*p.nu:=map_smul nuLinear ..
@[simp] lemma nu_nsmul (n:ℕ):
  (n•p).nu=n•p.nu:=map_nsmul nuLinear ..
@[simp] lemma nu_zsmul (n:ℤ):
  (n•p).nu=n•p.nu:=map_zsmul nuLinear ..
@[simp] lemma nu_sum {ι:Type*} (s:Finset ι) (f:ι → Profile):
  (∑ i∈s,f i).nu = ∑ i∈s,(f i).nu:=map_sum nuLinear _ _
lemma nu_nonneg {p:Profile} (h:0≤p):0≤p.nu:=
 nu_zero ▸ nu_mono h
lemma abs_nu_le : |p.nu| ≤ (|p|).nu:=by
 rw [abs_le, ← nu_neg]
 exact ⟨nu_mono (fun _ => neg_abs_le _),nu_mono (le_abs_self _)⟩
variable (z:TimeAxis)
@[simp] lemma mu_right:(p.right z).mu=p.mu:=integral_mul_right_eq_self p z⁻¹
@[simp] lemma mu_left:(p.left z).mu=p.mu:=integral_mul_left_eq_self p z⁻¹
@[simp] lemma nu_right:(p.right z).nu=z.R*p.nu:=by
 rw [← mu_transpose,transpose_right,mu_smul,mu_left,mu_transpose]
@[simp] lemma nu_left:(p.left z).nu=z.R*p.nu:=by
 rw [← mu_transpose,transpose_left,mu_smul,mu_right,mu_transpose]
@[simp] lemma mu_U:(p.U z).mu=exp (-z.t/2)*p.mu:=by simp [U]
@[simp] lemma nu_U:(p.U z).nu=exp (z.t/2)*p.nu:=by
 rw [U,nu_smul,nu_right,TimeType.R, ← mul_assoc, ← exp_add,
   show -z.t/2+z.t=z.t/2 by ring]
lemma nu_abs:(|p|).nu = ∫ z:TimeAxis, |z.R*p z| := by
 simp [nu,abs_mul,abs_of_pos (TimeType.R_pos _)]
variable {p q}
lemma Bound.mu_abs_le {C} (h:Bound a C p) (ha:1/2<a):
  (|p|).mu≤C*(2/(a-1/2)):=
 integral_abs_le_of_bound p.integrable (sub_pos.mpr ha) h.abs_le
lemma Bound.nu_abs_le {C} (h:Bound a C p) (ha:1/2<a):
  (|p|).nu≤C*(2/(a-1/2)):=by
 rw [nu_abs]
 exact integral_abs_le_of_bound p.integrable_R (sub_pos.mpr ha) h.abs_R_le
lemma Bound.integral_abs_bal_le {C} (h:Bound a C p) (ha:0<a):
  ∫ z, |p.bal z| ≤ C*(2/a):=
 integral_abs_le_of_bound p.integrable_bal ha h.abs_bal_le
lemma mu_eq_zero_iff (h:0≤p):p.mu=0 ↔ p.toFun =ᵐ[volume] 0:=
 integral_eq_zero_iff_of_nonneg h p.integrable
lemma nu_eq_zero_iff (h:0≤p):p.nu=0 ↔ p.toFun =ᵐ[volume] 0:=by
 rw [nu,integral_eq_zero_iff_of_nonneg _ p.integrable_R]
 · simp [EventuallyEq]
 · exact fun z => mul_nonneg z.R_pos.le (h z)
lemma nu_le_of_support {T:ℝ} (h:0≤p) (hs : ∀ z,p z≠0 → z.t≤T):
  p.nu≤exp T*p.mu:=by
 rw [mu, ← integral_const_mul]
 apply integral_mono p.integrable_R (p.integrable.const_mul _)
 intro z
 by_cases hz:p z=0
 · simp [hz]
 · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hs z hz)) (h z)
lemma mu_le_of_support {T:ℝ} (h:0≤p) (hs : ∀ z,p z≠0 → T≤z.t):
  p.mu≤exp (-T)*p.nu:=by
 rw [← nu_transpose, ←mu_transpose p]
 apply nu_le_of_support ((transpose_nonneg _).mpr h)
 intro z hz
 simp at hz
 simpa using neg_le_neg (hs _ hz)
end Profile
end BSD.P2
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Profile
structure Basic (p:Profile):Prop where
 nonneg:0≤p
 compact:p.Compact
structure Lsc (p:Profile):Prop extends Basic p where
 lsc:LowerSemicontinuous p
def StrictlyInside (p q:Profile):Prop:=
 ∃ δ>0, ∀ᶠ u:TimeAxis in 𝓝 1, ∀ z,0<p z → p z+δ≤q (z*u)
structure Within (p:Profile) (F:Level) (z:TimeAxis) (δ:ℝ):Prop where
 height (x):p x≤δ
 radius (x):p x≠0 → |x.t-z.t| ≤ δ
 colour (x):p x≠0 → F.res x.g=F.res z.g
def TestPair (p f g:Profile):Prop:=
 ∀ x y:TimeAxis,0<f x → 0<g y →
  x.R*f x+y.R*g y≤y.R*p (y*x⁻¹)
def StrictPair (p f g:Profile):Prop:=
 ∀ x y:TimeAxis,0<f x → 0<g y →
  x.R*f x+y.R*g y<y.R*p (y*x⁻¹)
structure IsPacket (p:Profile):Prop where
 height : ∃ h>0, ∀ z,p z≠0 → p z=h
 compact:IsCompact {z | p z≠0}
variable {p q f g:Profile}
lemma StrictPair.testPair (h:StrictPair p f g):TestPair p f g:=
 fun x y hx hy => (h x y hx hy).le
lemma StrictlyInside.le (h:p.StrictlyInside q) (hq:0≤q):p≤q:=by
 obtain ⟨δ,hδ,he⟩:=h
 intro z
 by_cases hz:0<p z
 · exact (le_add_of_nonneg_right hδ.le).trans (by
    simpa using he.self_of_nhds z hz)
 · exact (not_lt.mp hz).trans (hq z)
lemma IsPacket.basic (h:IsPacket p):Basic p where
 nonneg z:=by
  obtain ⟨_,ht,he⟩:=h.height
  by_cases hz:p z=0
  · exact hz.symm.le
  · exact ht.le.trans (he z hz).ge
 compact:=by
  obtain ⟨b,hb⟩:=h.compact.bddAbove_image TimeType.continuous_t.abs.continuousOn
  exact ⟨b,fun z hz => hb (Set.mem_image_of_mem _ hz)⟩
variable {F:Level} {z:TimeAxis} {δ:ℝ}
lemma Within.basic (h:p.Within F z δ) (hp:0≤p):Basic p where
 nonneg:=hp
 compact:=⟨δ + |z.t|, fun x hx => calc
  |x.t| ≤ |x.t-z.t| + |z.t| := by simpa using abs_add_le (x.t-z.t) z.t
  _≤_:=by gcongr; exact h.radius x hx⟩
lemma Within.mono (h:p.Within F z δ) {δ'} (hδ:δ≤δ'):p.Within F z δ' where
 height x:=(h.height x).trans hδ
 radius x hx:=(h.radius x hx).trans hδ
 colour:=h.colour
lemma Within.right (h:p.Within F z δ) (u):(p.right u).Within F (z*u) δ where
 height _:=h.height _
 radius x hx:=by
  convert h.radius (x*u⁻¹) hx using 2
  simp
  ring
 colour x hx:=by
  simpa using congrArg (· * F.res u.g) (h.colour (x*u⁻¹) hx)
end BSD.P2.Profile
end CurveBSD
end
noncomputable section
section
open Filter
open CurveBSD
namespace CurveBSD
open CurveBSD
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BSD.P2
namespace TimeCell
variable (c:TimeCell)
inductive Cut where
 | left | right | open | closed
def span:Cut → Set ℝ
 | .left => Ico c.a c.b
 | .right => Ioc c.a c.b
 | .open => Ioo c.a c.b
 | .closed => Icc c.a c.b
def window (e:Cut):=c.band (c.span e)
variable (e:Cut)
lemma Ioo_subset_span:Ioo c.a c.b⊆c.span e:=by
 cases e
 · exact Ioo_subset_Ico_self
 · exact Ioo_subset_Ioc_self
 · exact subset_rfl
 · exact Ioo_subset_Icc_self
lemma span_subset_Icc:c.span e⊆Icc c.a c.b:=by
 cases e
 · exact Ico_subset_Icc_self
 · exact Ioc_subset_Icc_self
 · exact Ioo_subset_Icc_self
 · exact subset_rfl
lemma measurableSet_span:MeasurableSet (c.span e):=by
 cases e
 · exact measurableSet_Ico
 · exact measurableSet_Ioc
 · exact measurableSet_Ioo
 · exact measurableSet_Icc
lemma interior_subset_window:interior c.set⊆c.window e:=by
 rw [c.interior_set]
 exact fun _ hx => ⟨c.Ioo_subset_span e hx.1,hx.2⟩
lemma window_subset_closure:c.window e⊆closure c.set:=by
 rw [c.closure_set]
 exact fun _ hx => ⟨c.span_subset_Icc e hx.1,hx.2⟩
lemma window_left:c.window .left=c.set:=rfl
lemma window_open:c.window .open=interior c.set:=c.interior_set.symm
lemma window_closed:c.window .closed=closure c.set:=c.closure_set.symm
lemma window_ae_eq:c.window e =ᵐ[volume] c.set:=by
 rw [Filter.eventuallyEqSet_iff]
 filter_upwards [Filter.eventuallyEqSet_iff.mp c.interior_ae_eq,Filter.eventuallyEqSet_iff.mp c.closure_ae_eq]
  with _ hi hc using ⟨fun h => hc.mp (c.window_subset_closure e h),
   fun h => c.interior_subset_window e (hi.mpr h)⟩
lemma prof_level:
  Function.FactorsThrough ((c.window e).indicator (1:TimeAxis → ℝ)) c.F.resTime:=by
 intro x y h
 have ht:=congrArg TimeType.t h
 have hg:=congrArg TimeType.g h
 simp only [Level.resTime_t,Level.resTime_g] at ht hg
 have iff:x∈c.window e ↔ y∈c.window e:=by
  rw [window,mem_band,mem_band,ht,hg]
 by_cases hx:x∈c.window e
 · rw [indicator_of_mem hx,indicator_of_mem (iff.mp hx)]; rfl
 · rw [indicator_of_notMem hx,indicator_of_notMem (mt iff.mpr hx)]
lemma prof_compact:
  ∃ L, ∀ z,((c.window e).indicator (1:TimeAxis → ℝ)) z≠0 → |z.t| ≤ L:=by
 refine ⟨max |c.a| |c.b|, fun z hz => ?_⟩
 have hz':=c.span_subset_Icc e (mem_of_indicator_ne_zero hz).1
 exact abs_le_max_abs_abs hz'.1 hz'.2
def cutProfile:Profile where
 toFun:=(c.window e).indicator 1
 level':=⟨_,prof_level c e⟩
 meas g:=by
  have hm:MeasurableSet (c.window e):=c.measurableSet_band (c.measurableSet_span e)
  exact (measurable_const.indicator hm).comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable
 tail:=Profile.Tail.of_compact (prof_compact c e) ⟨1,by
  intro z
  by_cases hz:z∈c.window e
  · rw [indicator_of_mem hz,Pi.one_apply,abs_one]
  · rw [indicator_of_notMem hz,abs_zero]
    exact zero_le_one⟩
lemma cutProfile_apply (z):c.cutProfile e z=(c.window e).indicator 1 z:=rfl
lemma cutProfile_nonneg:0≤c.cutProfile e:=
 indicator_nonneg (fun _ _ => zero_le_one)
lemma atLevel_cutProfile:(c.cutProfile e).AtLevel c.F:=prof_level c e
lemma compact_cutProfile:(c.cutProfile e).Compact:=prof_compact c e
lemma cutProfile_ae_eq:(c.cutProfile e) =ᵐ[volume] (c.cutProfile .left):=by
 filter_upwards [Filter.eventuallyEqSet_iff.mp (c.window_ae_eq e)] with z hz
 rw [cutProfile_apply,cutProfile_apply,window_left]
 by_cases hz':z∈c.set
 · rw [indicator_of_mem hz',indicator_of_mem (hz.mpr hz')]
 · rw [indicator_of_notMem hz',indicator_of_notMem (mt hz.mp hz')]
lemma mu_cutProfile:(c.cutProfile e).mu=c.mass:=by
 rw [Profile.mu,integral_congr_ae (c.cutProfile_ae_eq e)]
 exact (integral_indicator_one c.measurableSet_set).trans c.volumeReal_set
lemma nu_cutProfile:
  (c.cutProfile e).nu=(Real.exp c.b-Real.exp c.a)/c.F.degree:=by
 rw [Profile.nu]
 have he:(fun z => z.R*c.cutProfile e z) =ᵐ[volume] c.set.indicator (fun z => z.R):=by
  filter_upwards [c.cutProfile_ae_eq e] with z hz
  rw [hz,cutProfile_apply,window_left]
  by_cases hz:z∈c.set
  · rw [indicator_of_mem hz,indicator_of_mem hz,Pi.one_apply,mul_one]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
 rw [integral_congr_ae he,integral_indicator c.measurableSet_set,set_eq_band]
 simp only [TimeType.R]
 rw [c.integral_band Real.continuous_exp.aestronglyMeasurable,
  integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le c.lt.le,integral_exp,
  smul_eq_mul,div_eq_inv_mul]
lemma bv_cutProfile:(c.cutProfile e).BV:=by
 intro g
 let f:=fun t => Real.exp (t/2)
 by_cases hg:c.F.res g=c.g
 · have he:(fun t => (c.cutProfile e).bal ⟨t,g⟩)=(c.span e).indicator f:=by
    ext t
    rw [Profile.bal,cutProfile_apply]
    by_cases ht:t∈c.span e
    · rw [indicator_of_mem ht,indicator_of_mem (show (⟨t,g⟩:TimeAxis)∈c.window e from ⟨ht,hg⟩),
       Pi.one_apply,mul_one]
    · rw [indicator_of_notMem ht,indicator_of_notMem (fun h:(⟨t,g⟩:TimeAxis)∈c.window e => ht h.1),mul_zero]
   rw [he]
   have hm:Monotone f:=by intro x y h; dsimp [f]; gcongr
   exact ((hm.monotoneOn _).variationBound (Real.exp_pos (c.b/2)).le
    (fun _ _ => (Real.exp_pos _).le) (fun _ ht => hm (c.span_subset_Icc e ht).2)).bv.indicator
    (by cases e <;> simp [span] <;> infer_instance)
 · have he:(fun t => (c.cutProfile e).bal ⟨t,g⟩)=fun _ => 0:=by
    ext t
    rw [Profile.bal,cutProfile_apply,indicator_of_notMem (fun h:(⟨t,g⟩:TimeAxis)∈c.window e => hg h.2),mul_zero]
   rw [he]
   exact (VariationBound.const _ _).bv
lemma exp_mass_le_nu:Real.exp c.a*c.mass≤(c.cutProfile e).nu:=by
 rw [nu_cutProfile,mass,dur, ← mul_div_assoc]
 refine div_le_div_of_nonneg_right ?_ (by positivity)
 have h:=Real.add_one_le_exp (c.b-c.a)
 rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
 linarith
lemma nu_le_exp_mass:(c.cutProfile e).nu≤Real.exp c.b*c.mass:=by
 rw [nu_cutProfile,mass,dur, ← mul_div_assoc]
 refine div_le_div_of_nonneg_right ?_ (by positivity)
 have h:=Real.add_one_le_exp (c.a-c.b)
 rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
 linarith
lemma cutProfile_translate (u:TimeAxis):
  (c.translate u).cutProfile e=(c.cutProfile e).right u:=by
 apply Profile.ext; intro z
 obtain ⟨z,rfl⟩ : ∃ x,z=x*u:=⟨z/u,(div_mul_cancel ..).symm⟩
 rw [Profile.right_apply,mul_inv_cancel_right,cutProfile_apply,cutProfile_apply]
 have he:z*u∈(c.translate u).window e ↔ z∈c.window e:=by
  rw [window,window,mem_band,mem_band,TimeType.mul_t,TimeType.mul_g]
  refine and_congr ?_ ?_
  · cases e <;> simp [translate,span]
  · change c.F.res (z.g*u.g)=c.g*c.F.res u.g ↔ _
    rw [map_mul,mul_left_inj]
 by_cases hz:z∈c.window e
 · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz)]; rfl
 · rw [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]
def profile:=c.cutProfile .left
lemma profile_apply (z):c.profile z=c.set.indicator 1 z:=
 rfl
lemma profile_apply_of_mem {z:TimeAxis} (h:z∈c.set):
  c.profile z=1:=by rw [profile_apply,indicator_of_mem h]; rfl
lemma profile_apply_of_notMem {z:TimeAxis} (h:z∉c.set):
  c.profile z=0:=by rw [profile_apply,indicator_of_notMem h]
lemma profile_nonneg:0≤c.profile:=c.cutProfile_nonneg _
lemma atLevel_profile:c.profile.AtLevel c.F:=c.atLevel_cutProfile _
lemma compact_profile:c.profile.Compact:=c.compact_cutProfile _
lemma bv_profile:c.profile.BV:=c.bv_cutProfile _
lemma mu_profile:c.profile.mu=c.mass:=c.mu_cutProfile _
lemma nu_profile:c.profile.nu=(Real.exp c.b-Real.exp c.a)/c.F.degree:=
 c.nu_cutProfile _
def openProfile:=c.cutProfile .open
lemma openProfile_apply (z):c.openProfile z=(interior c.set).indicator 1 z:=
 by rw [openProfile,cutProfile_apply,window_open]
lemma openProfile_apply_of_mem {z:TimeAxis} (h:z∈(interior c.set)):
  c.openProfile z=1:=by rw [openProfile_apply,indicator_of_mem h]; rfl
lemma openProfile_apply_of_notMem {z:TimeAxis} (h:z∉(interior c.set)):
  c.openProfile z=0:=by rw [openProfile_apply,indicator_of_notMem h]
lemma openProfile_nonneg:0≤c.openProfile:=c.cutProfile_nonneg _
lemma atLevel_openProfile:c.openProfile.AtLevel c.F:=c.atLevel_cutProfile _
lemma compact_openProfile:c.openProfile.Compact:=c.compact_cutProfile _
lemma bv_openProfile:c.openProfile.BV:=c.bv_cutProfile _
lemma mu_openProfile:c.openProfile.mu=c.mass:=c.mu_cutProfile _
lemma nu_openProfile:c.openProfile.nu=(Real.exp c.b-Real.exp c.a)/c.F.degree:=
 c.nu_cutProfile _
def closedProfile:=c.cutProfile .closed
lemma closedProfile_apply (z):c.closedProfile z=(closure c.set).indicator 1 z:=
 by rw [closedProfile,cutProfile_apply,window_closed]
lemma closedProfile_nonneg:0≤c.closedProfile:=c.cutProfile_nonneg _
lemma lowerSemicontinuous_openProfile:LowerSemicontinuous c.openProfile:=by
 rw [show c.openProfile.toFun=_ from funext c.openProfile_apply]
 exact isOpen_interior.lowerSemicontinuous_indicator zero_le_one
lemma openProfile_le:c.openProfile≤c.cutProfile e:=by
 intro z
 rw [openProfile_apply,cutProfile_apply]
 exact indicator_le_indicator_of_subset (c.interior_subset_window e) (fun _ => zero_le_one) _
lemma profile_translate (u:TimeAxis):(c.translate u).profile=c.profile.right u:=
 c.cutProfile_translate _ _
def reflect:TimeCell:=
 ⟨c.F,c.g⁻¹, -c.b, -c.a,neg_lt_neg c.lt⟩
def Cut.reflect:Cut → Cut
 | .left => .right
 | .right => .left
 | .open => .open
 | .closed => .closed
@[simp] lemma reflect_dur:c.reflect.dur=c.dur:=by simp [dur,reflect]; ring
@[simp] lemma reflect_mass:c.reflect.mass=c.mass:=by
 rw [mass,reflect_dur]
 rfl
lemma reflect_window (z:TimeAxis):
  z⁻¹∈c.reflect.window e.reflect ↔ z∈c.window e:=by
 rw [window,window,mem_band,mem_band,TimeType.inv_t,TimeType.inv_g]
 refine and_congr ?_ ?_
 · cases e <;> simp [reflect,Cut.reflect,span,and_comm]
 · change c.F.res z.g⁻¹=c.g⁻¹ ↔ _
   rw [map_inv,inv_inj]
lemma reflect_cutProfile_transpose_apply (z:TimeAxis):
  (c.reflect.cutProfile e.reflect).transpose z=z.R⁻¹*c.cutProfile e z:=by
 rw [Profile.transpose_apply,cutProfile_apply,cutProfile_apply]
 by_cases hz:z∈c.window e
 · rw [indicator_of_mem hz,indicator_of_mem ((c.reflect_window e z).mpr hz)]
   rfl
 · rw [indicator_of_notMem hz,indicator_of_notMem (mt (c.reflect_window e z).mp hz)]
lemma reflect_openProfile_transpose_apply (z:TimeAxis):
  c.reflect.openProfile.transpose z=z.R⁻¹*c.openProfile z:=
 c.reflect_cutProfile_transpose_apply .open z
end TimeCell
end BSD.P2
end CurveBSD
end
section
open Representation
namespace CurveBSD
namespace Representation
open Representation
variable {H G R V:Type*} [Group H] [Group G] [Semiring R]
  [AddCommMonoid V] [Module R V] (φ:H →* G) (ρ:Representation R H V)
lemma normalCore_le_ker_coind:
  (ρ.ker.map φ).normalCore≤(coind φ ρ).ker:=by
 intro g hg
 change coind φ ρ g=1
 ext f x
 change f.1 (x*g)=f.1 x
 obtain ⟨h,hh,hx⟩:=hg x
 change ρ h=1 at hh
 rw [← inv_mul_cancel_right (x*g) x, ← hx,f.2,hh]
 rfl
lemma isOpen_ker_coind [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (hφ:IsOpenMap φ) (h:IsOpen (ρ.ker:Set H)):
  IsOpen ((coind φ ρ).ker:Set G):=by
 have h':IsOpen ((ρ.ker.map φ:Subgroup G):Set G):=hφ _ h
 have:=(ρ.ker.map φ).quotient_finite_of_isOpen h'
 have:(ρ.ker.map φ).FiniteIndex:=
  Subgroup.finiteIndex_iff.mpr (Nat.card_pos.ne')
 apply Subgroup.isOpen_mono (normalCore_le_ker_coind _ _)
 exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
  (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ h'))
end Representation
namespace BSD.Common.ArtinRep
variable {K L:Type} [Field K] [CharZero K] [Field L] [Algebra K L]
  [FiniteDimensional K L]
lemma restrict_finiteIndex (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  (GalAbs.restrict i).toMonoidHom.range.FiniteIndex:=
 Subgroup.finiteIndex_iff.mpr <| by
  rw [GalAbs.index_range_restrict]
  exact Module.finrank_pos.ne'
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (A:ArtinRep L)
def coindWith:ArtinRep K where
 carrier:=Representation.coindV (GalAbs.restrict i).toMonoidHom A.ρ
 ρ:=Representation.coind _ _
 finite:=by
  have:=restrict_finiteIndex i
  infer_instance
 openKer:=by
  have:CharZero L:=charZero_of_injective_algebraMap (algebraMap K L).injective
  exact Representation.isOpen_ker_coind _ _ (GalAbs.restrict_isOpenEmbedding i).isOpenMap A.openKer
@[simp] lemma dim_coindWith:
  (A.coindWith i).dim=Module.finrank K L*A.dim:=by
 have:=restrict_finiteIndex i
 refine (Representation.finrank_coindV (GalAbs.restrict i).toMonoidHom A.ρ
  (GalAbs.restrict_injective i)).trans ?_
 rw [← GalAbs.index_range_restrict i]
@[simp] lemma invDim_coindWith:(A.coindWith i).invDim=A.invDim:=
 (Representation.coindInvariantsEquiv _ _).finrank_eq
variable (K)
abbrev coind:ArtinRep K:=A.coindWith (GalAbs.lift K L)
@[simp] lemma dim_coind:(A.coind K).dim=Module.finrank K L*A.dim:=
 dim_coindWith _ _
@[simp] lemma invDim_coind:(A.coind K).invDim=A.invDim:=
 invDim_coindWith _ _
end BSD.Common.ArtinRep
end CurveBSD
end
section
open CurveBSD Representation TensorProduct
namespace CurveBSD
open CurveBSD
namespace Representation
open Representation
open TensorProduct
variable {R G V:Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
variable (S:Type*) [CommRing S] [Algebra R S] (ρ:Representation R G V)
def baseChangeInvariantsMap:
  S ⊗[R] ρ.invariants →ₗ[S] (ρ.baseChange S).invariants:=
 (ρ.invariants.subtype.baseChange S).codRestrict _
  (by
   intro x g
   induction x with
   | tmul s v => simpa using congrArg (fun z:V => s ⊗ₜ[R] z) (v.property g)
   | add x y hx hy => rw [map_add,map_add,hx,hy])
@[simp]
lemma baseChangeInvariantsMap_tmul (s:S) (x:ρ.invariants):
  (ρ.baseChangeInvariantsMap S (s ⊗ₜ x)).val=s ⊗ₜ x.val:=rfl
private lemma coord_map {W ι:Type*} [AddCommGroup W] [Module R W] [DecidableEq ι]
  (b:Module.Basis ι R S) (f:V →ₗ[R] W) (x:S ⊗[R] V) (i:ι):
  equivFinsuppOfBasisLeft b (f.baseChange S x) i=f (equivFinsuppOfBasisLeft b x i):=by
 induction x <;> simp_all
variable [Module.Free R S]
lemma baseChangeInvariantsMap_bijective:
  Function.Bijective (ρ.baseChangeInvariantsMap S):=by
 classical
 let b:=Module.Free.chooseBasis R S
 constructor
 · intro x y h
   have he:ρ.invariants.subtype.baseChange S x=ρ.invariants.subtype.baseChange S y:=
    congrArg Subtype.val h
   apply (equivFinsuppOfBasisLeft b).injective
   refine Finsupp.ext fun i => ρ.invariants.injective_subtype ?_
   rw [← coord_map, ← coord_map,he]
 · rintro ⟨x,hx⟩
   let y:=equivFinsuppOfBasisLeft b x
   have hy (i):y i∈ρ.invariants:=by
    intro g
    have e:=coord_map S b (ρ g) x i
    rw [← baseChange_apply,hx g] at e
    exact e.symm
   let z:_ →₀ ρ.invariants:=⟨y.support,fun i => ⟨y i,hy i⟩,by simp [Subtype.ext_iff]⟩
   refine ⟨(equivFinsuppOfBasisLeft b).symm z,Subtype.ext ?_⟩
   change ρ.invariants.subtype.baseChange S _=x
   apply (equivFinsuppOfBasisLeft b).injective
   refine Finsupp.ext fun i => ?_
   rw [coord_map,LinearEquiv.apply_symm_apply]
   rfl
def baseChangeInvariants:
  S ⊗[R] ρ.invariants ≃ₗ[S] (ρ.baseChange S).invariants:=
 LinearEquiv.ofBijective _ (ρ.baseChangeInvariantsMap_bijective S)
@[simp]
lemma baseChangeInvariants_tmul (s:S) (x:ρ.invariants):
  (ρ.baseChangeInvariants S (s ⊗ₜ x)).val=s ⊗ₜ x.val:=rfl
end Representation
namespace BSD.Common
open TensorProduct
open scoped RepNotation
variable {R G V:Type*} [Field R] [Group G] [AddCommGroup V] [Module R V]
variable (S:Type*) [Field S] [Algebra R S] (ρ:Representation R G V) (I:Subgroup G)
def inertiaBaseChange:
  (Representation.Equiv ((inertiaRep ρ I).baseChange S) (inertiaRep (ρ.baseChange S) I)):=
 .ofLinearEquiv ((ρ.pull I.subtype).baseChangeInvariants S)
  (by
   intro g x
   induction x with
   | tmul s v => rfl
   | add x y hx hy => erw [map_add,map_add,hx,hy, ← map_add, ← map_add])
abbrev inertiaCharpoly [FiniteDimensional R V] (g:Subgroup.normalizer (I:Set G)):Polynomial R:=
 (inertiaRep ρ I g).charpoly
end BSD.Common
end CurveBSD
end
section
open CurveBSD Representation
namespace CurveBSD.BSD.Common
open CurveBSD
variable {G H:Type*} [Group G] [Group H]
variable {k V:Type*} [Field k] [AddCommGroup V] [Module k V]
open Representation Representation
lemma inertiaCharpoly_pull (τ:Representation k G V) [FiniteDimensional k V]
  (φ:H →* G) (I:Subgroup G) (J:Subgroup H)
  (g:Subgroup.normalizer (I:Set G)) (h:Subgroup.normalizer (J:Set H))
  (hI:J.map φ=I) (hφ:(φ h.val)⁻¹*g.val∈I):
  inertiaCharpoly (τ.pull φ) J h=inertiaCharpoly τ I g:=by
 have hs:inertiaSpace (τ.pull φ) J=inertiaSpace τ I:=by
  ext x
  simp only [mem_inertiaSpace, ← hI]
  exact ⟨fun hx _ ⟨a,ha,e⟩ => e ▸ hx a ha,fun hx a ha => hx _ ⟨a,ha,rfl⟩⟩
 symm
 refine charpoly_eq_intertwine (LinearEquiv.ofEq _ _ hs.symm) (fun x => Subtype.ext ?_)
 change τ g x.val=τ (φ h.val) x.val
 simpa using congrArg (τ (φ h.val)) (x.property ⟨_,hφ⟩)
namespace InertiaCoind
variable (ρ:Representation k H V) (φ:H →* G)
  (I:Subgroup G) [I.Normal] (J:Subgroup H)
variable (hJ:J=I.comap φ)
variable {ι:Type*} (t:ι → G)
lemma eval_quot (f:inertiaSpace (coind φ ρ) I) {x y:G} (e:(QuotientGroup.mk' I) x=(QuotientGroup.mk' I) y):
  f.val.val x=f.val.val y:=by
 have hxy:f.val.val (y*(y⁻¹*x))=f.val.val y:=
  congrFun (congrArg Subtype.val (f.property ⟨y⁻¹*x,QuotientGroup.eq.mp e.symm⟩)) y
 simpa using hxy
lemma eval_quot' (f:inertiaSpace (coind φ ρ) I) {x y:G} {a:H}
  (e:(QuotientGroup.mk' I) x=(QuotientGroup.mk' I) (φ a*y)):
  f.val.val x=ρ a (f.val.val y):=
 (eval_quot ρ φ I f e).trans (f.val.property _ _)
def evalMap (hJ:J=I.comap φ):
  inertiaSpace (coind φ ρ) I →ₗ[k] (ι → inertiaSpace ρ J) where
 toFun f i:=⟨f.val.val (t i),by
  rw [mem_inertiaSpace,hJ]
  intro a ha
  have h:(QuotientGroup.mk' I) (φ a)=1:=(QuotientGroup.eq_one_iff _).mpr ha
  exact (eval_quot' ρ φ I f (by rw [map_mul,h,one_mul])).symm⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma evalMap_bijective (ht : ∀ x, ∃! i, ∃ a,(QuotientGroup.mk' I) x=(QuotientGroup.mk' I) (φ a*t i)):
  Function.Bijective (evalMap ρ φ I J t hJ):=by
 constructor
 · intro f₁ f₂ he
   ext x
   obtain ⟨i,a,e⟩:=(ht x).exists
   rw [eval_quot' ρ φ I f₁ e,eval_quot' ρ φ I f₂ e]
   exact congr(ρ a ($he i).val)
 intro v
 choose j r hj using fun x => (ht x).exists
 let f (x:G):=ρ (r x) (v (j x)).val
 have hf (x) (i) (a) (e:(QuotientGroup.mk' I) x=(QuotientGroup.mk' I) (φ a*t i)):f x=ρ a (v i).val:=by
  have eji:j x=i:=(ht x).unique ⟨_,hj x⟩ ⟨_,e⟩
  subst i
  have he:=(hj x).symm.trans e
  rw [map_mul,map_mul] at he
  have hm:a⁻¹*r x∈J:=by
   rw [hJ,Subgroup.mem_comap,map_mul,map_inv]
   exact QuotientGroup.eq.mp (mul_right_cancel he).symm
  simpa [f] using congrArg (ρ a) ((v (j x)).property ⟨_,hm⟩)
 have hm (a:H) (x:G):f (φ a*x)=ρ a (f x):=by
  rw [hf _ (j x) (a*r x),map_mul]
  · rfl
  · rw [map_mul φ,mul_assoc,map_mul,map_mul,hj x]
 refine ⟨⟨⟨f,hm⟩, ?_⟩, ?_⟩
 · intro u
   ext x
   exact hf (x*u.val) (j x) (r x) (by
    rw [map_mul,show (QuotientGroup.mk' I) u=1 from (QuotientGroup.eq_one_iff _).mpr u.property,mul_one]
    exact hj x)
 · funext i
   apply Subtype.ext
   change f (t i)=(v i).val
   simpa using hf (t i) i 1 (by simp)
end InertiaCoind
open InertiaCoind
lemma inertiaCharpoly_coind [Infinite k] [FiniteDimensional k V]
  (ρ:Representation k H V) (φ:H →* G) [FiniteDimensional k (coindV φ ρ)]
  (I:Subgroup G) [I.Normal] (J:Subgroup H)
  (g:Subgroup.normalizer (I:Set G)) (h:Subgroup.normalizer (J:Set H)) (n:ℕ)
  (hJ:J=I.comap φ) (hφ:(φ h.val)⁻¹*g.val^n∈I)
  (ht : ∀ x, ∃! i:Fin n, ∃ a,(φ a*g.val^i.val)⁻¹*x∈I):
  inertiaCharpoly (coind φ ρ) I g=(inertiaCharpoly ρ J h).expand k n:=by
 obtain _|n:=n
 · exact Fin.elim0 (ht 1).exists.choose
 let t (i:Fin (n+1)):=g.val^i.val
 have he:=evalMap_bijective ρ φ I J hJ t fun x => by
  refine (existsUnique_congr fun i => exists_congr fun a => ?_).mp (ht x)
  exact QuotientGroup.eq.symm.trans eq_comm
 refine Eq.trans ?_ (Cyclic.charpoly_shift n (inertiaRep ρ J h))
 refine charpoly_eq_intertwine (LinearEquiv.ofBijective _ he) ?_
 intro f
 funext i
 cases i using Fin.lastCases with
 | last =>
   rw [Cyclic.shift_last]
   apply Subtype.ext
   change f.val.val (t _*g.val)=ρ h.val (f.val.val (t _))
   apply eval_quot'
   simpa [t,pow_succ] using (QuotientGroup.eq.mpr hφ).symm
 | cast i =>
   rw [Cyclic.shift_castSucc]
   apply Subtype.ext
   change f.val.val (t _*g.val)=f.val.val (t _)
   simp [t,pow_succ]
end CurveBSD.BSD.Common
end
section
open Representation
namespace CurveBSD.BSD.Common
open Multiplicative Representation Representation
private lemma unique_residue (n:ℕ+) (z u:ZHat) (hu:u=1∨u = -1):
  ∃! i:Fin n,ZHat.eval n (i.val•u)=ZHat.eval n z:=by
 let e:=ZHat.eval n
 let t:=e z*e u
 have h:e u*e u=1:=by rcases hu with rfl|rfl <;> simp
 refine ⟨⟨t.val,ZMod.val_lt _⟩, ?_, ?_⟩
 · change e (t.val•u)=e z
   rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
   dsimp only [t]
   rw [mul_assoc,h,mul_one]
 · intro i hi
   change e (i.val•u)=e z at hi
   apply Fin.ext
   change i.val=(e z*e u).val
   rw [← hi,map_nsmul,nsmul_eq_mul,mul_assoc,h,mul_one,ZMod.val_natCast_of_lt i.isLt]
lemma inertiaCharpoly_coind_deg
  {G H:Type*} [Group G] [Group H] {k V:Type*} [Field k] [Infinite k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ:Representation k H V) (φ:H →* G) [FiniteDimensional k (coindV φ ρ)]
  (d:G →* Multiplicative ZHat) (e:H →* Multiplicative ZHat)
  (I:Subgroup G) (J:Subgroup H)
  (g:Subgroup.normalizer (I:Set G)) (h:Subgroup.normalizer (J:Set H)) (n:ℕ)
  (hn:0<n) (hI:I=d.ker) (hJ:J=e.ker)
  (hg:d g.val=ZHat.gen∨d g.val=ZHat.gen⁻¹)
  (he:Function.Surjective e) (hh:e h.val=d g.val)
  (hφ : ∀ a,d (φ a)=e a^n):
  inertiaCharpoly (coind φ ρ) I g=(inertiaCharpoly ρ J h).expand k n:=by
 subst I J
 apply inertiaCharpoly_coind
 · ext a
   simp only [Subgroup.mem_comap,MonoidHom.mem_ker,hφ]
   simp [hn.ne']
 · simp [hφ,hh]
 · intro x
   refine (existsUnique_congr ?_).mp (unique_residue ⟨n,hn⟩ (d x).toAdd (d g.val).toAdd hg)
   intro i
   rw [eq_comm, ← sub_eq_zero, ← map_sub]
   erw [ZHat.eval_eq_zero_iff]
   simp only [MonoidHom.mem_ker,map_mul,map_inv,map_pow,hφ,inv_mul_eq_one]
   constructor
   · rintro ⟨z,hz⟩
     obtain ⟨a,ha⟩:=he (ofAdd z)
     refine ⟨a, ?_⟩
     rw [ha]
     rw [← nsmul_eq_mul] at hz
     exact (sub_eq_iff_eq_add.mp hz).symm
   · rintro ⟨a,ha⟩
     refine ⟨(e a).toAdd, ?_⟩
     rw [← nsmul_eq_mul]
     exact sub_eq_iff_eq_add.mpr ha.symm
end CurveBSD.BSD.Common
end
end
