import Conjectures.Goldbach.Bsd386Dispersion.Volume008
import Conjectures.Goldbach.Bsd386Dispersion.Volume009
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.FreydMitchell
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Subobject
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.FPlace
variable (K:Type) [Field K] [NumberField K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
variable (w:FPlace L)
def frobCoset (n:ℤ):Set Gal(L/K):=
 {g | (w.frobOver K ^ n)⁻¹*g∈w.inertiaOver K}
variable {g h:Gal(L/K)} {n m:ℤ}
lemma mem_frobCoset:
  g∈w.frobCoset K n ↔ (w.frobOver K ^ n)⁻¹*g∈w.inertiaOver K:=Iff.rfl
@[simp] theorem frobCoset_zero:w.frobCoset K 0=w.inertiaOver K:=by
 ext; simp [mem_frobCoset]
lemma frobCoset_subset:w.frobCoset K n⊆w.decompOver K:=by
 intro g hg
 have:=(w.decompOver K).mul_mem ((w.decompOver K).zpow_mem (w.frobOver_mem K) n)
  (w.inertiaOver_le K ((w.mem_frobCoset K).1 hg))
 simpa using this
open scoped Pointwise in
omit [IsGalois K L] [NumberField K] in
lemma conj_inertiaOver (hg:g∈w.inertiaOver K) (hh:h∈w.decompOver K):
  h*g*h⁻¹∈w.inertiaOver K:=by
 have hn:((w.inertiaOver K).subgroupOf (w.decompOver K)).Normal:=by
  change (w.asIdeal.inertia (MulAction.stabilizer Gal(L/K) w.asIdeal)).Normal
  infer_instance
 exact (Subgroup.normal_subgroupOf_iff (w.inertiaOver_le K)).mp hn g h hg hh
lemma mem_frobCoset_iff (hg:g∈w.frobCoset K n):
  h∈w.frobCoset K n ↔ g⁻¹*h∈w.inertiaOver K:=by
 rw [mem_frobCoset, ← Subgroup.mul_mem_cancel_left
  (w.inertiaOver K) (y:=g⁻¹*h) ((w.mem_frobCoset K).1 hg)]
 simp [mul_assoc]
lemma mul_mem_frobCoset (hg:g∈w.frobCoset K n) (hh:h∈w.frobCoset K m):
  g*h∈w.frobCoset K (n+m):=by
 rw [mem_frobCoset] at *
 rw [zpow_add,mul_inv_rev]
 have hf:=(w.decompOver K).inv_mem ((w.decompOver K).zpow_mem (w.frobOver_mem K) m)
 simpa only [inv_inv,mul_assoc,mul_inv_cancel_left] using
  (w.inertiaOver K).mul_mem (w.conj_inertiaOver K hg hf) hh
lemma inv_mem_frobCoset (hg:g∈w.frobCoset K n):
  g⁻¹∈w.frobCoset K (-n):=by
 have hz:=w.frobCoset_subset K hg
 rw [mem_frobCoset] at *
 rw [zpow_neg,inv_inv]
 simpa only [mul_inv_rev,inv_inv, ← mul_assoc,mul_inv_cancel,one_mul] using
  w.conj_inertiaOver K ((w.inertiaOver K).inv_mem hg) hz
@[simp] theorem inv_mem_frobCoset_iff:
  g⁻¹∈w.frobCoset K n ↔ g∈w.frobCoset K (-n):=
 ⟨fun h => by simpa using w.inv_mem_frobCoset K h,
  fun h => by simpa using w.inv_mem_frobCoset K h⟩
lemma zpow_mem_frobCoset (hg:g∈w.frobCoset K n) (m:ℤ):
  g^m∈w.frobCoset K (n*m):=by
 induction m using Int.induction_on with
 | zero => simp
 | succ i ih =>
   rw [zpow_add,zpow_one,mul_add,mul_one]
   exact w.mul_mem_frobCoset K ih hg
 | pred i ih =>
   rw [sub_eq_add_neg,zpow_add,zpow_neg _ 1,zpow_one,mul_add,mul_neg _ 1,mul_one]
   exact w.mul_mem_frobCoset K ih (w.inv_mem_frobCoset K hg)
lemma card_frobCoset:Nat.card (w.frobCoset K n)=Nat.card (w.inertiaOver K):=by
 exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft (w.frobOver K ^ n)⁻¹)
  (fun _ => w.mem_frobCoset K))
end FPlace
section
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L]
 {M:Type} [Field M] [NumberField M] [Places M]
 [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
namespace Place
variable (K) in
lemma relDegree_pos (w:Place L):0<w.relDegree K:=by
 let:=w.completionAlg (K:=K) rfl
 have h:=w.isCompletionTower (K:=K) rfl
 have:=h.finiteDimensional
 rw [← h.finrank]
 exact Module.finrank_pos
lemma relDegree_rat (v:Place K):v.relDegree ℚ=v.localDegree:=by
 cases v with
 | finite v => exact v.isCompletionTower_rat.finrank.symm
 | infinite v => exact v.isCompletionTower_rat.finrank.symm
variable (K L) in
lemma relDegree_tower (w:Place M):
  w.relDegree K=(w.below L).relDegree K * w.relDegree L:=by
 let:=w.completionAlg (K:=K) rfl
 have h:=w.isCompletionTower (K:=K) rfl
 let:=w.completionAlg (K:=L) rfl
 have h':=w.isCompletionTower (K:=L) rfl
 let:=(w.below L).completionAlg (w.below_below K L)
 have t:=(w.below L).isCompletionTower (w.below_below K L)
 have:=t.scalarTower_trans h' h
 rw [← h.finrank, ← h'.finrank, ← t.finrank,Module.finrank_mul_finrank]
variable (K) in
lemma localDegree_tower (w:Place L):
  w.localDegree=(w.below K).localDegree*w.relDegree K:=by
 rw [← relDegree_rat, ← relDegree_rat]
 exact w.relDegree_tower ℚ K
namespace IsCompletionTower
variable {v:Place K} {w w':Place L} [NormedAlgebra v.Completion w.Completion]
 [NormedAlgebra v.Completion w'.Completion]
 (h:v.IsCompletionTower w) (h':v.IsCompletionTower w')
include h h'
lemma autCompletionTo_commutes (σ:Gal(L/K)) (e:σ•w=w') (x):
  w.autCompletionTo σ e (algebraMap v.Completion w.Completion x) =
   algebraMap v.Completion w'.Completion x:=by
 refine congrFun (v.dense.equalizer
  ((w.isometry_autCompletionTo σ e).continuous.comp (continuous_algebraMap _ _))
  (continuous_algebraMap _ _) (funext fun y => ?_)) x
 simp only [Function.comp_apply,h.comm,autCompletionTo_algebraMap,
  h'.comm,AlgEquiv.commutes]
end IsCompletionTower
lemma relDegree_smul (w:Place L) (σ:Gal(L/K)):
  (σ•w).relDegree K=w.relDegree K:=by
 let:=w.completionAlg (K:=K) rfl
 have h:=w.isCompletionTower (K:=K) rfl
 let:=(σ•w).completionAlg (w.below_smul σ)
 have h':=(σ•w).isCompletionTower (w.below_smul σ)
 let e:w.Completion ≃ₐ[(w.below K).Completion] (σ•w).Completion:=
  { w.autCompletion σ with commutes':=h.autCompletionTo_commutes h' σ rfl }
 rw [← h.finrank, ← h'.finrank]
 exact e.toLinearEquiv.finrank_eq.symm
omit [NumberField K] [Places K] in
lemma localDegree_smul (w:Place L) (σ:Gal(L/K)):
  (σ•w).localDegree=w.localDegree:=by
 have:CharZero K:=CharZero.of_module L
 rw [← relDegree_rat, ← relDegree_rat, ← restrictScalars_smul (K:=ℚ),relDegree_smul]
variable (L)
lemma sum_relDegree (v:Place K):
  ∑ w:{w:Place L // w.below K=v},w.1.relDegree K=Module.finrank K L:=by
 let f:(L →ₐ[K] AlgebraicClosure K) → {w:Place L // w.below K=v}:=
  fun i => ⟨v.over i,v.below_over i⟩
 have h:=Nat.card_congr (Equiv.sigmaFiberEquiv f)
 rw [Nat.card_sigma,Nat.card_eq_fintype_card,AlgHom.card] at h
 rw [← h]
 apply Finset.sum_congr rfl
 intro w _
 rw [← v.card_fiber_over w.property]
 exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
  (fun _ => ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩))
lemma sum_localDegree (v:Place K):
  ∑ w:{w:Place L // w.below K=v},w.1.localDegree =
   v.localDegree*Module.finrank K L:=by
 rw [← v.sum_relDegree L,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro w _
 rw [localDegree_tower K,w.property]
variable {L} (K)
lemma card_stabilizer [IsGalois K L] (w:Place L):
  Nat.card (MulAction.stabilizer Gal(L/K) w)=w.relDegree K:=by
 let W:={w':Place L // w'.below K=w.below K}
 have e:MulAction.orbit Gal(L/K) w={w' | w'.below K=w.below K}:=by
  ext w'
  constructor
  · rintro ⟨σ,rfl⟩
    exact w.below_smul σ
  · exact fun h => exists_smul_eq (Eq.symm h)
 have idx:(MulAction.stabilizer Gal(L/K) w).index=Fintype.card W:=by
  rw [MulAction.index_stabilizer,e, ← Nat.card_coe_set_eq]
  exact Nat.card_eq_fintype_card (α:=W)
 apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α:=W))
 calc
  _=Module.finrank K L:=by
   rw [← idx,Subgroup.index_mul_card,IsGalois.card_aut_eq_finrank]
  _ = ∑ w':W,w'.1.relDegree K:=(sum_relDegree _ _).symm
  _ = ∑ _:W,w.relDegree K:=by
   apply Finset.sum_congr rfl
   rintro ⟨w',h⟩ -
   obtain ⟨σ,rfl⟩:=exists_smul_eq h.symm
   exact w.relDegree_smul σ
  _=_:=by simp
end Place
namespace FPlace
variable (K) in
lemma relDegree_pos (w:FPlace L):0<w.relDegree K:=
 (Place.finite w).relDegree_pos K
lemma relDegree_rat (v:FPlace K):v.relDegree ℚ=v.localDegree:=
 (Place.finite v).relDegree_rat
variable (K L) in
lemma relDegree_tower (w:FPlace M):
  w.relDegree K=(w.below L).relDegree K * w.relDegree L:=
 (Place.finite w).relDegree_tower K L
lemma relDegree_smul (w:FPlace L) (σ:Gal(L/K)):
  (σ•w).relDegree K=w.relDegree K:=
 (Place.finite w).relDegree_smul σ
variable (L) (v:FPlace K) [Fintype {w:FPlace L // w.below K=v}]
lemma sum_relDegree:
  ∑ w:{w:FPlace L // w.below K=v},w.1.relDegree K=Module.finrank K L:=by
 rw [← (Place.finite v).sum_relDegree L]
 exact Fintype.sum_equiv (Place.finiteFiberEquiv L v) _ _ (fun _ => rfl)
lemma sum_localDegree:
  ∑ w:{w:FPlace L // w.below K=v},w.1.localDegree =
   v.localDegree*Module.finrank K L:=
 (Fintype.sum_equiv (Place.finiteFiberEquiv L v) _ _ (fun _ => rfl)).trans
  ((Place.finite v).sum_localDegree L)
end FPlace
namespace IPlace
lemma relDegree_rat (v:IPlace K):v.relDegree ℚ=v.localDegree:=
 (Place.infinite v).relDegree_rat
lemma relDegree_smul (w:IPlace L) (σ:Gal(L/K)):
  (σ•w).relDegree K=w.relDegree K:=
 (Place.infinite w).relDegree_smul σ
variable (L) (v:IPlace K) [Fintype {w:IPlace L // w.below K=v}]
lemma sum_relDegree:
  ∑ w:{w:IPlace L // w.below K=v},w.1.relDegree K=Module.finrank K L:=by
 rw [← (Place.infinite v).sum_relDegree L]
 exact Fintype.sum_equiv (Place.infiniteFiberEquiv L v) _ _ (fun _ => rfl)
lemma sum_localDegree:
  ∑ w:{w:IPlace L // w.below K=v},w.1.localDegree =
   v.localDegree*Module.finrank K L:=
 (Fintype.sum_equiv (Place.infiniteFiberEquiv L v) _ _ (fun _ => rfl)).trans
  ((Place.infinite v).sum_localDegree L)
end IPlace
namespace FPlace
variable (K)
omit [NumberField K] [Places K] in
lemma decompOver_eq_stabilizer (w:FPlace L):
  w.decompOver K=MulAction.stabilizer Gal(L/K) (Place.finite w):=by
 ext
 rw [mem_decompOver,MulAction.mem_stabilizer_iff,Place.smul_finite,Place.finite.injEq]
private lemma relDegree_galois [IsGalois K L] (w:FPlace L):
  w.relDegree K=w.ramificationIdx K * w.inertiaDeg K:=by
 rw [← card_decompOver,decompOver_eq_stabilizer,Place.card_stabilizer]
variable (M) in
private lemma relDegree_of_tower [IsGalois K M] (w:FPlace L):
  w.relDegree K=w.ramificationIdx K * w.inertiaDeg K:=by
 have:=IsGalois.tower_top_of_isGalois K L M
 obtain ⟨u,rfl⟩:=below_surjective L M w
 apply Nat.eq_of_mul_eq_mul_right (u.relDegree_pos L)
 rw [← relDegree_tower,relDegree_galois,relDegree_galois,
  u.ramificationIdx_tower K L,u.inertiaDeg_tower K L]
 exact mul_mul_mul_comm _ _ _ _
lemma relDegree_eq (w:FPlace L):
  w.relDegree K=w.ramificationIdx K * w.inertiaDeg K:=by
 let E:=IntermediateField.normalClosure K L (AlgebraicClosure L)
 have:=NumberField.of_module_finite K E
 have:IsGalois K E:=⟨⟩
 exact w.relDegree_of_tower K E
lemma localDegree_eq (w:FPlace L):
  w.localDegree=w.ramificationIdx ℚ * w.inertiaDeg ℚ:=
 w.relDegree_rat.symm.trans (w.relDegree_eq ℚ)
end FPlace
lemma Place.IsCompletionTower.finrank_eq {v:FPlace K} {w:FPlace L}
  [NormedAlgebra v.Completion w.Completion] (h:v.IsCompletionTower w):
  Module.finrank v.Completion w.Completion=w.ramificationIdx K * w.inertiaDeg K:=
 h.finrank.trans (w.relDegree_eq K)
end
section
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
namespace Place
section WeakApproximation
open NumberField
private lemma abs_inf (v:IPlace K):
  (Place.infinite v).abs=v.toInfinite.1:=
 DFunLike.ext _ _ v.abs_eq
lemma isNontrivial_abs (v:Place K):v.abs.IsNontrivial:=by
 cases v with
 | finite v =>
   refine ⟨(v.p.val:K),Nat.cast_ne_zero.mpr v.p.property.ne_zero, ?_⟩
   exact ((v.abs_lt_one_iff_mem _).mpr v.p_mem).ne
 | infinite v =>
   rw [abs_inf]
   exact v.toInfinite.isNontrivial
private lemma not_isEquiv_abs (v:FPlace K) (w:IPlace K):
  ¬ v.abs.IsEquiv w.abs:=by
 intro e
 have h:v.abs (v.p.val:K)<1:=(v.abs_lt_one_iff_mem _).mpr v.p_mem
 rw [e.lt_one_iff,w.abs_natCast] at h
 exact (not_lt_of_ge (by exact_mod_cast v.p.property.one_lt.le)) h
lemma isEquiv_abs_iff {v w:Place K}:v.abs.IsEquiv w.abs ↔ v=w:=by
 refine ⟨?_,by rintro rfl; exact .rfl⟩
 cases v <;> cases w <;> intro h
 · rename_i v w
   apply congrArg finite
   apply FPlace.asIdeal_injective
   ext x
   rw [← v.abs_lt_one_iff_mem, ← w.abs_lt_one_iff_mem]
   exact h.lt_one_iff
 · exact (not_isEquiv_abs _ _ h).elim
 · exact (not_isEquiv_abs _ _ h.symm).elim
 · apply congrArg infinite
   rw [← IPlace.toInfinite_inj,InfinitePlace.eq_iff_isEquiv, ← abs_inf, ← abs_inf]
   exact h
lemma denseRange_pi {I:Type*} [Finite I] (v:I → Place K) (hv:Function.Injective v):
  DenseRange (fun x i => algebraMap K (v i).Completion x):=by
 have hd:=AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial_abs)
  (fun _ _ h e => h (hv (isEquiv_abs_iff.mp e)))
 let f (i):WithAbs (v i).abs →+* (v i).Completion:=
  (algebraMap K _).comp (WithAbs.equiv _).toRingHom
 have hc (i):Continuous (f i):=
  (AddMonoidHomClass.isometry_of_norm (f i) (fun _ => rfl)).continuous
 have hf (i):DenseRange (f i):=by
  refine Dense.mono ?_ (v i).dense
  rintro _ ⟨x,h⟩
  exact ⟨(WithAbs.equiv _).symm x,h⟩
 exact (DenseRange.piMap hf).comp hd
  (continuous_pi (fun i => (hc i).comp (continuous_apply i)))
end WeakApproximation
open scoped TensorProduct
variable {v:Place K}
namespace IsCompletionTower
variable {w:Place L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
def tensorMap:v.Completion ⊗[K] L →ₐ[v.Completion] w.Completion:=
 letI:=w.baseAlg K
 have:=w.baseAlg_tower K
 have:=h.scalarTower
 Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom K L _)
  (fun _ _ => Commute.all ..)
lemma tensorMap_tmul (x:v.Completion) (y:L):
  h.tensorMap (x ⊗ₜ[K] y) =
   algebraMap v.Completion _ x*algebraMap L _ y:=by
 let:=w.baseAlg K
 have:=w.baseAlg_tower K
 have:=h.scalarTower
 exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all ..) _ _
end IsCompletionTower
variable {I:Type*} (w:I → Place L)
 [∀ i,NormedAlgebra v.Completion (w i).Completion]
 (h : ∀ i,v.IsCompletionTower (w i))
 (hinj:Function.Injective w)
 (hsur : ∀ w',w'.below K=v → w'∈Set.range w)
include hinj hsur in
lemma bijective_tensorMap:
  Function.Bijective (AlgHom.pi (fun i => (h i).tensorMap)):=by
 let e:I ≃ {w':Place L // w'.below K=v}:=
  Equiv.ofBijective (fun i => ⟨w i,(h i).below⟩) ⟨
   fun _ _ h => hinj (congrArg Subtype.val h),
   by rintro ⟨w',hw'⟩; obtain ⟨i,rfl⟩:=hsur _ hw'; exact ⟨i,rfl⟩⟩
 let:=Fintype.ofEquiv _ e.symm
 have hfd (i):=(h i).finiteDimensional
 let f:=(AlgHom.pi (fun i => (h i).tensorMap)).toLinearMap
 have hs:Function.Surjective f:=by
  intro z
  refine (denseRange_pi w hinj).induction_on (p:=fun z => z∈f.range) z
   f.range.closed_of_finiteDimensional ?_
  intro y
  refine ⟨1 ⊗ₜ[K] y,funext fun i => ?_⟩
  exact ((h i).tensorMap_tmul _ _).trans (by rw [map_one,one_mul])
 refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_ (f:=f)).mpr hs,hs⟩
 rw [Module.finrank_baseChange,Module.finrank_pi_fintype, ← v.sum_relDegree L]
 exact (Fintype.sum_equiv e _ _ (fun i => (h i).finrank)).symm
def tensorEquiv:v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ i,(w i).Completion:=
 AlgEquiv.ofBijective _ (bijective_tensorMap w h hinj hsur)
lemma tensorEquiv_tmul (x:v.Completion) (y:L) (i:I):
  tensorEquiv w h hinj hsur (x ⊗ₜ[K] y) i =
   algebraMap v.Completion _ x*algebraMap L _ y:=
 (h i).tensorMap_tmul x y
end Place
open scoped TensorProduct
namespace FPlace
variable {v:FPlace K} {I:Type*} (w:I → FPlace L)
 [∀ i,NormedAlgebra v.Completion (w i).Completion]
 (h : ∀ i,v.IsCompletionTower (w i))
 (hinj:Function.Injective w)
 (hsur : ∀ w',w'.below K=v → w'∈Set.range w)
def tensorEquiv:v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ i,(w i).Completion:=
 Place.tensorEquiv (v := .finite v) (fun i => .finite (w i)) h
  (fun _ _ e => hinj (Place.finite.inj e))
  (by
   intro z hz
   cases z with
   | finite z => obtain ⟨i,rfl⟩:=hsur z (Place.finite.inj hz); exact ⟨i,rfl⟩
   | _ => cases hz)
end FPlace
namespace IPlace
lemma denseRange_pi {I:Type*} [Finite I] (v:I → IPlace K) (hv:Function.Injective v):
  DenseRange (fun x i => algebraMap K (v i).Completion x):=
 Place.denseRange_pi (fun i => .infinite (v i)) (fun _ _ h => hv (Place.infinite.inj h))
variable {v:IPlace K} {I:Type*} (w:I → IPlace L)
 [∀ i,NormedAlgebra v.Completion (w i).Completion]
 (h : ∀ i,v.IsCompletionTower (w i))
 (hinj:Function.Injective w)
 (hsur : ∀ w',w'.below K=v → w'∈Set.range w)
def tensorEquiv:v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ i,(w i).Completion:=
 Place.tensorEquiv (v := .infinite v) (fun i => .infinite (w i)) h
  (fun _ _ e => hinj (Place.infinite.inj e))
  (by
   intro z hz
   cases z with
   | infinite z => obtain ⟨i,rfl⟩:=hsur z (Place.infinite.inj hz); exact ⟨i,rfl⟩
   | _ => cases hz)
end IPlace
end
section
open scoped LocalNorm
open GalAbs
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable {v:FPlace K} {w:FPlace L}
namespace Place.IsCompletionTower
variable [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
lemma localDeg_eq:localDeg v.Completion w.Completion=w.inertiaDeg K:=by
 rw [localDeg_eq_iff,v.card_localRes,w.card_localRes,w.q_eq_pow K,h.below_fin]
lemma localRam_eq:localRam v.Completion w.Completion=w.ramificationIdx K:=by
 rw [localRam_eq_iff,h.localDeg_eq,h.finrank_eq]
variable (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
lemma localDegreeMap_restrict (σ:GalAbs w.Completion):
  localDegreeMap v.Completion (restrict j σ) =
   localDegreeMap w.Completion σ^w.inertiaDeg K:=by
 rw [BSD.localDegreeMap_restrict,h.localDeg_eq]
lemma localInertia_le_iff:
  localInertia v.Completion≤(restrict j).range ↔ w.ramificationIdx K=1:=by
 rw [BSD.localInertia_le_iff,h.localRam_eq]
end Place.IsCompletionTower
namespace FPlace
variable (v)
lemma isClosed_inertia:IsClosed (v.inertia:Set (GalAbs K)):=
 v.loc.continuous.isClosedMap _ (isClosed_localInertia _)
instance:CompactSpace v.inertia:=
 isCompact_iff_compactSpace.mp v.isClosed_inertia.isCompact
lemma loc_mem_inertia (τ:GalAbs v.Completion):
  v.loc τ∈v.inertia ↔ τ∈localInertia v.Completion:=by
 refine ⟨?_,fun h => ⟨τ,h,rfl⟩⟩
 rintro ⟨τ,h,e⟩
 exact v.loc_injective e ▸ h
private lemma loc_degree_pow_iff (τ:GalAbs v.Completion) (n:ℕ):
  localDegreeMap v.Completion τ=ZHat.gen^n ↔
   ∀ x,v.absClosure x≤1 →
    v.absClosure (v.loc τ x-x^(v.q^n))<1:=by
 rw [localDegreeMap_eq_pow_iff,v.card_localRes]
 simp only [absClosure_apply,map_sub,loc_apply,map_pow]
 refine ⟨fun h x => h _,fun h x => v.denseRange_prolong.induction_on x ?_ h⟩
 refine isClosed_imp (LocalInt.isOpen _) ?_
 have hc:Continuous τ:=
  (AddMonoidHomClass.isometry_of_norm _ τ.norm_apply).continuous
 simp only [← dist_zero_right, ← Metric.mem_ball]
 exact (IsUltrametricDist.isClosed_ball _ _).preimage
  (hc.sub (continuous_id.pow _))
lemma mul_arithFrob_pow_inv_mem_iff (σ:GalAbs K) (n:ℕ):
  σ*(v.arithFrob^n)⁻¹∈v.inertia ↔
   σ∈v.decomp ∧ ∀ x,v.absClosure x≤1 →
    v.absClosure (σ x-x^(v.q^n))<1:=by
 by_cases h:σ∈v.decomp
 · rw [and_iff_right h]
   obtain ⟨τ,rfl⟩:=h
   change v.loc τ*((v.loc _)^_)⁻¹∈v.inertia ↔ _
   rw [← map_pow, ← map_inv, ← map_mul,loc_mem_inertia,
    ← localDegreeMap_eq_one_iff,map_mul,map_inv,mul_inv_eq_one,map_pow,
    localDegreeMap_frob]
   exact v.loc_degree_pow_iff τ n
 · refine iff_of_false (fun hm => h ?_) (fun hc => h hc.1)
   simpa using v.decomp.mul_mem (v.inertia_le_decomp hm)
    (v.decomp.pow_mem v.arithFrob_mem_decomp n)
lemma mem_inertia_iff {σ:GalAbs K}:
  σ∈v.inertia ↔
   σ∈v.decomp ∧ ∀ x,v.absClosure x≤1 → v.absClosure (σ x-x)<1:=by
 simpa using v.mul_arithFrob_pow_inv_mem_iff σ 0
lemma arithFrob_spec:
  ∀ x,v.absClosure x≤1 → v.absClosure (v.arithFrob x-x^v.q)<1:=by
 simpa using ((v.mul_arithFrob_pow_inv_mem_iff v.arithFrob 1).mp (by simp)).2
end FPlace
variable {i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L}
namespace Place.Square
variable [NormedAlgebra v.Completion w.Completion]
variable {j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion}
section
variable {σ:GalAbs K} (s:v.Square w i j σ)
include s
end
variable (s:v.Square w i j 1)
include s
lemma inertia_le_range_iff:
  v.inertia≤(restrict i).range ↔ w.ramificationIdx K=1:=by
 rw [← s.tower.localInertia_le_iff j]
 exact ⟨fun h τ hτ => (s.mem_range_one τ).mp (h ⟨τ,hτ,rfl⟩),
  fun h => by rintro _ ⟨τ,hτ,rfl⟩; exact (s.mem_range_one τ).mpr (h hτ)⟩
end Place.Square
namespace FPlace
variable (v i)
lemma inertia_le_fixingSubgroup_iff (a:L →ₐ[K] AlgebraicClosure K):
  v.inertia≤a.fieldRange.fixingSubgroup ↔ (v.over a).ramificationIdx K=1:=by
 let:=(v.over a).completionAlg (v.below_over a)
 obtain ⟨i,j,s,e⟩:=((v.over a).isCompletionTower (v.below_over a))
  |>.exists_square_of_over_fin a rfl
 have h:=s.inertia_le_range_iff
 rw [range_restrict,e] at h
 exact h
lemma inertia_le_range_iff:
  v.inertia≤(restrict i).range ↔ (v.over (embedding i)).ramificationIdx K=1:=by
 rw [range_restrict]
 exact v.inertia_le_fixingSubgroup_iff _
end FPlace
end
namespace P7
open NumberField
variable (E:Type) [Field E] [NumberField E] [Places E]
abbrev deg:ℕ:=Module.finrank ℚ E
abbrev PlaceField {E:Type} [Field E] [NumberField E] [Places E]
  (j:InfinitePlace E):=(IPlace.equivInfinite.symm j).Completion
abbrev Arch := ∀ j:InfinitePlace E,PlaceField j
namespace Arch
variable {E}
def embed:𝓞 E →+* Arch E:=
 (algebraMap E (Arch E)).comp (algebraMap (𝓞 E) E)
lemma embed_norm (x:𝓞 E) (j:InfinitePlace E):
  ‖embed x j‖ = j (x:E):=by
 let v:=IPlace.equivInfinite.symm j
 have e:v.toInfinite=j:=IPlace.equivInfinite.apply_symm_apply j
 exact (v.norm_eq x).trans (by rw [e])
lemma embed_ne {x:𝓞 E} (hx:x≠0) (j:InfinitePlace E):
  embed x j≠0:=by
 let v:=IPlace.equivInfinite.symm j
 exact (map_ne_zero (algebraMap E v.Completion)).mpr
  (RingOfIntegers.coe_eq_zero_iff.not.mpr hx)
lemma arch_lift (j:InfinitePlace E) (ι:E →+* ℂ) (h:InfinitePlace.mk ι=j):
  ∃ f:PlaceField j →ₐ[ℝ] ℂ,
   (∀ x:𝓞 E,f (embed x j)=ι x) ∧
   (∀ x, ‖f x‖ = ‖x‖) ∧
   ∀ z:ℂ,z∈Set.range f ↔ (j.IsReal → z.im=0):=by
 let v:=IPlace.equivInfinite.symm j
 have e:v.toInfinite=j:=IPlace.equivInfinite.apply_symm_apply j
 obtain ⟨f,hf⟩ : ∃ f:PlaceField j →ₐ[ℝ] ℂ, ∀ x:𝓞 E,f (embed x j)=ι x:=by
  have eq:InfinitePlace.mk v.complexEmbedding=InfinitePlace.mk ι:=
   v.mk_complexEmbedding.trans (e.trans h.symm)
  rcases InfinitePlace.mk_eq_iff.mp eq with rfl | rfl
  · exact ⟨v.complexCompletion,fun _ => rfl⟩
  · exact ⟨Complex.conjAe.toAlgHom.comp v.complexCompletion,fun _ => rfl⟩
 refine ⟨f,hf,norm_algHom_of_finite _,fun z => ?_⟩
 have hr:j.IsReal ↔ v.IsReal:=by rw [← e]
 rw [hr]
 by_cases h:v.IsReal
 · rw [imp_iff_right h]
   constructor
   · rintro ⟨x,rfl⟩
     obtain ⟨x,rfl⟩:=(v.isReal_iff_bijective.mp h).2 x
     rw [f.commutes]
     rfl
   · intro hi
     exact ⟨_,(f.commutes z.re).trans (Complex.ext rfl hi.symm)⟩
 · simp only [h,false_implies,iff_true]
   exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=f.toLinearMap) ((v.localDegree_eq_two_iff.mpr h).trans
     Complex.finrank_real_complex.symm)).mp f.injective) z
lemma one_le_norm_embed {x:𝓞 E} (hx:x≠0):1 ≤ ‖embed x‖ := by
 by_contra! h
 have l (w:InfinitePlace E):w x<1:=by
  rw [← embed_norm]
  exact lt_of_le_of_lt (norm_le_pi_norm _ _) h
 let w:=Classical.ofNonempty (α:=InfinitePlace E)
 exact (l w).not_ge (InfinitePlace.one_le_of_lt_one hx (fun {_} _ => l _))
variable (E)
structure Coordinates where
 coords:Arch E ≃L[ℝ] (Fin (deg E) → ℝ)
 ints:𝓞 E ≃+ (Fin (deg E) → ℤ)
 agrees (x:𝓞 E) (i):coords (embed x) i=ints x i
open Module
lemma finrank_arch:Module.finrank ℝ (Arch E)=deg E:=by
 rw [Module.finrank_pi_fintype,deg, ← InfinitePlace.sum_mult_eq]
 refine Finset.sum_congr rfl fun j _ => ?_
 let v:=IPlace.equivInfinite.symm j
 have e:v.toInfinite=j:=IPlace.equivInfinite.apply_symm_apply j
 exact v.localDegree_eq_mult.trans (congrArg InfinitePlace.mult e)
instance:Nonempty (Coordinates E):=by
 let b:=Module.finBasisOfFinrankEq ℤ (𝓞 E) (RingOfIntegers.rank E)
 let L:(Fin (deg E) → ℝ) →ₗ[ℝ] Arch E:=
  Fintype.linearCombination ℝ (embed∘b)
 have int (x:𝓞 E):L (fun i => b.equivFun x i)=embed x:=by
  rw [Fintype.linearCombination_apply]
  simp only [Function.comp_apply,Basis.equivFun_apply,Int.cast_smul_eq_zsmul,
   ← map_zsmul, ← map_sum,Basis.sum_repr]
 have sur:Function.Surjective L:=by
  intro y
  have dense:DenseRange (algebraMap E (Arch E)):=
   IPlace.denseRange_pi _ IPlace.equivInfinite.symm.injective
  refine dense.induction_on (p:=fun y => y∈L.range) y
   L.range.closed_of_finiteDimensional ?_
  intro x
  rw [← (integralBasis E).sum_repr x,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [integralBasis_apply,map_rat_smul]
  exact ((L.range.restrictScalars ℚ).smul_mem _ (show embed _∈L.range from ⟨_,int _⟩))
 have inj:Function.Injective L:=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
   (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_arch])).mpr sur
 let e:=(LinearEquiv.ofBijective L ⟨inj,sur⟩).toContinuousLinearEquiv
 refine ⟨e.symm,b.equivFun.toAddEquiv,fun x i => ?_⟩
 exact congrFun (e.symm_apply_eq.mpr (int x).symm) i
def basis:Coordinates E:=Classical.ofNonempty
def coords:=(basis E).coords
def intBasis (i:Fin (deg E)):𝓞 E:=
 (basis E).ints.symm (Pi.single i 1)
lemma expansion (x:Arch E):
  ∑ i,coords E x i•embed (intBasis E i)=x:=by
 apply (basis E).coords.injective
 rw [map_sum]
 ext i
 simp [map_smul,Finset.sum_apply,Coordinates.agrees,intBasis,Pi.single_apply,coords]
variable {E}
def cut (x:Arch E):𝓞 E:=
 (basis E).ints.symm (fun i => ⌊coords E x i⌋)
@[simp] lemma cut_zero:cut (0:Arch E)=0:=by
 simp [cut]
 rfl
lemma cut_add (x:Arch E) (y:𝓞 E):
  cut (x+embed y)=cut x+y:=by
 apply (basis E).ints.injective
 ext
 simp only [cut,AddEquiv.apply_symm_apply,map_add,coords,Pi.add_apply,Coordinates.agrees,
  Int.floor_add_intCast]
lemma cut_measurable [MeasurableSpace (Arch E)] [OpensMeasurableSpace (Arch E)] (s:Set (𝓞 E)):
  MeasurableSet (cut ⁻¹' s):=by
 let c:Arch E → Fin (deg E) → ℤ:=fun x i => ⌊coords E x i⌋
 have m:Measurable c := .of_eval fun i =>
  Int.floor_mono.measurable.comp
   ((continuous_apply i).comp (coords E).continuous).measurable
 exact m (MeasurableSet.of_discrete (s:=(basis E).ints.symm ⁻¹' s))
variable (E)
def apron:ℝ:=
 4*(1 + ‖(coords E).toContinuousLinearMap‖ + ‖(coords E).symm.toContinuousLinearMap‖)
private lemma coords_op:
  ‖(coords E).toContinuousLinearMap‖ ≤ apron E/4:=by
 unfold apron
 linarith [norm_nonneg (coords E).symm.toContinuousLinearMap]
lemma apron_ge:2≤apron E:=by
 unfold apron
 linarith [norm_nonneg (coords E).toContinuousLinearMap,
  norm_nonneg (coords E).symm.toContinuousLinearMap]
lemma coords_symm_le (x:Fin (deg E) → ℝ):
  ‖(coords E).symm x‖ ≤ apron E * ‖x‖ := by
 refine ((coords E).symm.toContinuousLinearMap.le_opNorm x).trans
  (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
 unfold apron
 linarith [norm_nonneg (coords E).toContinuousLinearMap,
  norm_nonneg (coords E).symm.toContinuousLinearMap]
lemma cut_le (x:Arch E) : ‖embed (cut x)-x‖ ≤ apron E:=by
 have h:=coords_symm_le E (coords E (embed (cut x)-x))
 rw [ContinuousLinearEquiv.symm_apply_apply] at h
 refine h.trans (mul_le_of_le_one_right (by linarith [apron_ge E]) ?_)
 rw [map_sub,pi_norm_le_iff_of_nonneg zero_le_one]
 intro i
 rw [Pi.sub_apply,coords,Coordinates.agrees,cut,AddEquiv.apply_symm_apply]
 let t:=coords E x i
 change |(⌊t⌋ : ℝ)-t| ≤ 1
 rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
 linarith [Int.lt_floor_add_one t]
private lemma small {r:ℝ} {x:𝓞 E} (hx : ‖embed x‖ ≤ r):
  (basis E).ints x∈Fintype.piFinset (fun _:Fin (deg E) =>
   Finset.Icc (-⌊apron E/4*r⌋) ⌊apron E/4*r⌋):=by
 rw [Fintype.mem_piFinset]
 intro i
 rw [Finset.mem_Icc, ← abs_le,Int.le_floor,Int.cast_abs, ← Coordinates.agrees]
 exact (norm_le_pi_norm _ _).trans
  (((coords E).toContinuousLinearMap.le_opNorm _).trans
   (mul_le_mul (coords_op E) hx (norm_nonneg _) (by linarith [apron_ge E])))
lemma finite_box (r:ℝ):Set.Finite {x:𝓞 E | ‖embed x‖ ≤ r}:=by
 refine ((Finset.finite_toSet _).preimage (basis E).ints.injective.injOn).subset
  (fun x hx => small E hx)
def box (r:ℝ):Finset (𝓞 E):=(finite_box E r).toFinset
variable {E}
lemma mem_box {r:ℝ} {x:𝓞 E}:x∈box E r ↔ ‖embed x‖ ≤ r:=
 Set.Finite.mem_toFinset _
variable (E)
lemma box_card {r:ℝ} (hr:1≤r):
  (box E r).card≤(apron E*r)^deg E:=by
 let N := ⌊apron E/4*r⌋
 have hN:0≤N:=Int.floor_nonneg.mpr (mul_nonneg (by linarith [apron_ge E]) (by linarith))
 have h:=Finset.card_le_card_of_injOn (s:=box E r) (basis E).ints
  (fun x hx => small E (mem_box.mp hx)) (basis E).ints.injective.injOn
 rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
  Fintype.card_fin,Int.card_Icc] at h
 refine ((Nat.cast_le (α:=ℝ)).mpr h).trans ?_
 rw [Nat.cast_pow]
 apply pow_le_pow_left₀ (by positivity)
 rw [← Int.cast_natCast,Int.toNat_of_nonneg (by change 0≤N+1 - -N; omega)]
 push_cast
 nlinarith [Int.floor_le (apron E/4*r),apron_ge E]
end Arch
end CurveBSD.BSD.P7
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.P7.Transport.Cube
open Filter Finset MeasureTheory
open scoped Topology
def rep (p:UnitAddCircle):ℝ:=AddCircle.measurableEquivIco 1 0 p
lemma rep_mem (p:UnitAddCircle):rep p∈Set.Ico 0 1:=by
 simpa [rep] using (AddCircle.measurableEquivIco 1 0 p).property
lemma measurable_rep:Measurable rep:=(AddCircle.measurableEquivIco 1 0).measurable.subtype_val
lemma coe_rep (p:UnitAddCircle):(↑(rep p):UnitAddCircle)=p:=
 (AddCircle.measurableEquivIco 1 0).left_inv p
lemma rep_coe {t:ℝ} (ht:t∈Set.Ico 0 1):rep t=t:=
 congrArg Subtype.val ((AddCircle.measurableEquivIco 1 0).right_inv ⟨t,by simpa⟩)
scoped instance:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
 ⟨UnitAddCircle.measure_univ⟩
local instance:NullSingletonClass (volume:Measure UnitAddCircle):=
 ⟨fun p => by simpa using AddCircle.volume_closedBall 1 (x:=p) 0⟩
private lemma prod_diff {ι:Type*} (s:Finset ι) (x y:ι → ℝ)
  (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1):
  |∏ i∈s,x i - ∏ i∈s,y i| ≤ ∑ i∈s, |x i-y i| := by
 induction s using Finset.cons_induction with
 | empty => simp
 | cons i s _ ih =>
   rw [prod_cons,prod_cons,sum_cons]
   apply (abs_sub_le _ (y i * ∏ j∈s,x j) _).trans
   rw [← sub_mul, ← mul_sub,abs_mul,abs_mul,abs_prod]
   exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hx i)))
    ((mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans ih)
structure Grid (M d:Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d] where
 e:M ≃L[ℝ] (d → ℝ)
 n:ℕ
 pos:0<n
namespace Grid
variable {M d:Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d] (g:Grid M d)
def shape (t:ℝ):=1-(2*t-1)^(2*g.n)
private lemma shape_zero:g.shape 0=0:=by simp [shape,(even_two_mul g.n).neg_one_pow]
private lemma shape_one:g.shape 1=0:=by norm_num [shape]
private lemma unit_abs {t:ℝ} (ht:t∈Set.Icc 0 1) : |2*t-1| ≤ 1:=by
 rw [abs_le]
 constructor <;> linarith [ht.1,ht.2]
private lemma shape_mem {t:ℝ} (ht:t∈Set.Icc 0 1):g.shape t∈Set.Icc 0 1:=by
 unfold shape
 rw [← (even_two_mul g.n).pow_abs]
 exact ⟨sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) (unit_abs ht)),sub_le_self _ (by positivity)⟩
private lemma shape_diff {x y:ℝ} (hx:x∈Set.Icc 0 1) (hy:y∈Set.Icc 0 1):
  |g.shape x-g.shape y| ≤ 4*g.n*|x-y| := by
 rw [abs_sub_comm,shape,shape,sub_sub_sub_cancel_left]
 have h:=prod_diff (range (2*g.n)) (fun _ => 2*x-1) (fun _ => 2*y-1)
  (fun _ => unit_abs hx) (fun _ => unit_abs hy)
 rw [prod_const,prod_const,sum_const,card_range,nsmul_eq_mul,
  sub_sub_sub_cancel_right, ← mul_sub,abs_mul] at h
 push_cast at h
 apply h.trans
 rw [abs_of_pos (by norm_num:(0:ℝ)<2)]
 exact le_of_eq (by ring)
private lemma shape_ae (z:ℝ) : ∀ᵐ p:UnitAddCircle,g.shape (rep p)≠z:=by
 have ae_ne (r:ℝ) : ∀ᵐ p:UnitAddCircle,rep p≠r:=by
  have : ∀ᵐ p:UnitAddCircle,p≠r:=by simp [ae_iff]
  exact this.mono (fun p hp he => hp ((coe_rep p).symm.trans (congrArg _ he)))
 by_cases h : ∃ r,g.shape r=z
 swap
 · exact .of_forall fun _ he => h ⟨_,he⟩
 obtain ⟨r,rfl⟩:=h
 filter_upwards [ae_ne r,ae_ne (1-r)] with p hp hp' he
 have hn:2*g.n≠0:=by have:=g.pos; omega
 rw [shape,shape,sub_right_inj, ← (even_two_mul g.n).pow_abs,
  ← (even_two_mul g.n).pow_abs (2*r-1),pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn,
  abs_eq_abs] at he
 exact he.elim (fun e => hp (by linarith)) (fun e => hp' (by linarith))
private lemma shape_deficit:
  ∫ p:UnitAddCircle,(1-g.shape (rep p))=(1:ℝ)/(2*g.n+1):=by
 rw [← UnitAddCircle.intervalIntegral_preimage 0,zero_add]
 let F (x:ℝ):=(2*x-1)^(2*g.n+1)/(2*(2*g.n+1))
 have der (x:ℝ):HasDerivAt F ((2*x-1)^(2*g.n)) x:=by
  convert! ((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow (2*g.n+1)).div_const (2*(2*g.n+1)) using 1
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
 calc
  _ = ∫ x:ℝ in 0..1,(2*x-1)^(2*g.n):=by
   refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
   rw [Set.uIoo_of_le zero_le_one] at hx
   rw [rep_coe ⟨hx.1.le,hx.2⟩,shape,sub_sub_cancel]
  _=F 1-F 0:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
   (Continuous.intervalIntegrable (by fun_prop) _ _)
  _=_:=by
   norm_num [F,pow_succ,(even_two_mul g.n).neg_one_pow]
   field_simp
   norm_num
variable (p:d → UnitAddCircle) (x:M)
def shift:d → UnitAddCircle:=fun i => -(↑(g.e x i):UnitAddCircle)
def frac:d → ℝ:=fun i => rep (↑(g.e x i)+p i)
def corner:=x-g.e.symm (g.frac p x)
def bump := ∏ i,g.shape (g.frac p x i)
private lemma frac_mem (i:d):g.frac p x i∈Set.Icc 0 1:=Set.Ico_subset_Icc_self (rep_mem _)
lemma measurable_corner [MeasurableSpace M] [BorelSpace M]:
  Measurable (fun q => g.corner q x):=by
 unfold corner frac
 have := @measurable_rep; fun_prop
lemma measurable_bump:Measurable (fun q => g.bump q x):=by
 unfold bump frac shape
 have := @measurable_rep; fun_prop
lemma bump_mem:g.bump p x∈Set.Icc 0 1:=by
 have h i:=g.shape_mem (g.frac_mem p x i)
 exact ⟨prod_nonneg (fun i _ => (h i).1),
  prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩
private lemma frac_shift (c:M):
  g.frac (p+g.shift c) (x+c)=g.frac p x:=by
 funext i
 simp only [frac,shift,map_add,Pi.add_apply,AddCircle.coe_add]
 congr 1
 abel
lemma corner_shift (c:M):g.corner (p+g.shift c) (x+c)=g.corner p x+c:=by
 rw [corner,frac_shift,corner]
 abel
lemma bump_shift (c:M):g.bump (p+g.shift c) (x+c)=g.bump p x:=by
 unfold bump
 rw [frac_shift]
private lemma frac_eq:g.frac p x=g.e (x-g.corner p x):=by
 rw [corner,sub_sub_cancel,g.e.apply_symm_apply]
lemma corner_close : ‖g.corner p x-x‖ ≤ ‖g.e.symm.toContinuousLinearMap‖ := by
 rw [norm_sub_rev,corner,sub_sub_cancel]
 apply (g.e.symm.toContinuousLinearMap.le_opNorm _).trans
 refine mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
 rw [Real.norm_of_nonneg (g.frac_mem p x i).1]
 exact (g.frac_mem p x i).2
private lemma same_corner {y:M} (h : ∀ i,g.e (y-g.corner p x) i∈Set.Ico 0 1):
  g.corner p y=g.corner p x:=by
 have eq:g.frac p y=g.e (y-g.corner p x):=by
  funext i
  rw [frac, ← rep_coe (h i)]
  congr 1
  rw [show y-g.corner p x=y-x+(x-g.corner p x) by abel,map_add, ← frac_eq,
   map_sub,Pi.add_apply,Pi.sub_apply,AddCircle.coe_add,AddCircle.coe_sub,frac,coe_rep]
  abel
 rw [corner,eq,g.e.symm_apply_apply,sub_sub_cancel]
private abbrev clip:=Set.projIcc (0:ℝ) 1 zero_le_one
private lemma shape_abs {t:ℝ} (ht:t∈Set.Icc 0 1) : |g.shape t| ≤ 1:=by
 rw [abs_of_nonneg (g.shape_mem ht).1]
 exact (g.shape_mem ht).2
def lip:ℝ:=(Fintype.card d)*(4*g.n) * ‖g.e.toContinuousLinearMap‖
lemma lip_nonneg:0≤g.lip:=by unfold lip; positivity
lemma cell_lip [DecidableEq M] (y:M):
  g.bump p x-(if g.corner p y=g.corner p x then g.bump p y else 0)
   ≤ g.lip*dist x y:=by
 let c:=g.corner p x
 let t:=g.e (y-c)
 have eq : ∏ i,g.shape (clip (t i)) =
   if g.corner p y=g.corner p x then g.bump p y else 0:=by
  split
  next he =>
   have:t=g.frac p y:=by rw [frac_eq,he]
   rw [this]
   refine prod_congr rfl (fun i _ => ?_)
   rw [clip,Set.projIcc_of_mem _ (g.frac_mem p y i)]
  next he =>
   obtain ⟨i,hi⟩ : ∃ i,t i∉Set.Ico 0 1:=
    not_forall.mp (fun h => he (g.same_corner p x h))
   apply prod_eq_zero (mem_univ i)
   rw [clip]
   rcases lt_or_ge (t i) 0 with lo | lo
   · rw [Set.projIcc_of_le_left _ lo.le]; exact shape_zero g
   · rw [Set.projIcc_of_right_le _ (le_of_not_gt fun up => hi ⟨lo,up⟩)]
     exact shape_one g
 rw [← eq,bump]
 refine (le_abs_self _).trans ((prod_diff _ _ _
  (fun i => g.shape_abs (g.frac_mem p x i))
  (fun i => g.shape_abs (clip (t i)).property)).trans ?_)
 rw [lip,mul_assoc,mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
 refine sum_le_sum (fun i _ => (g.shape_diff (g.frac_mem p x i) (clip (t i)).property).trans
  (mul_le_mul_of_nonneg_left ?_ (by positivity)))
 have h:=(LipschitzWith.projIcc zero_le_one).dist_le_mul (g.frac p x i) (t i)
 rw [Set.projIcc_of_mem _ (g.frac_mem p x i),NNReal.coe_one,one_mul] at h
 rw [← Real.dist_eq]
 apply h.trans
 rw [frac_eq,dist_eq_norm,dist_eq_norm]
 change ‖(g.e (x-c)-g.e (y-c)) i‖ ≤ _
 rw [← map_sub,sub_sub_sub_cancel_right]
 exact (norm_le_pi_norm _ _).trans (g.e.toContinuousLinearMap.le_opNorm _)
lemma bump_lip:LipschitzWith ⟨g.lip,g.lip_nonneg⟩ (g.bump p):=by
 classical
 have h (x y:M):g.bump p x-g.bump p y≤g.lip*dist x y:=
  le_trans (sub_le_sub_left (by split; exact le_rfl; exact (g.bump_mem p y).1) _) (g.cell_lip p x y)
 refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
 rw [Real.dist_eq,abs_sub_le_iff]
 exact ⟨h x y,by rw [dist_comm]; exact h y x⟩
lemma eventually_corner (h:g.bump p x≠0) : ∀ᶠ y in 𝓝 x,g.corner p y=g.corner p x:=by
 classical
 have hc:Continuous (fun y => g.lip*dist x y):=by fun_prop
 have hlt:g.lip*dist x x<g.bump p x:=by simpa using (g.bump_mem p x).1.lt_of_ne h.symm
 filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
 by_contra ne
 have:=g.cell_lip p x y
 rw [ite_eq_right ne,sub_zero] at this
 exact not_lt_of_ge this hy
lemma smoothAt (h:g.bump p x≠0):ContDiffAt ℝ 1 (g.bump p) x:=by
 have hc:ContDiff ℝ 1 (fun y => ∏ i,g.shape (g.e (y-g.corner p x) i)):=by
  unfold shape
  fun_prop
 refine hc.contDiffAt.congr_of_eventuallyEq ?_
 filter_upwards [g.eventually_corner p x h] with y hy
 rw [bump,frac_eq,hy]
private lemma shape_int (i:d):
  Integrable (fun q => g.shape (g.frac q x i)):=by
 refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
  (Eventually.of_forall fun q => g.shape_abs (g.frac_mem q x i))
 unfold shape frac
 have := @measurable_rep; fun_prop
lemma integral_preserving {S T:Type*} [MeasurableSpace S] [MeasurableSpace T]
  {μ:Measure S} {ν:Measure T} {f:S → T} (h:MeasurePreserving f μ ν)
  (v:T → ℝ) (hv:Measurable v):
  ∫ s,v (f s) ∂μ = ∫ t,v t ∂ν:=by
 rw [← h.map_eq,integral_map h.measurable.aemeasurable hv.aestronglyMeasurable]
private lemma phase_law (i:d):MeasurePreserving
  (fun q:d → UnitAddCircle => (↑(g.e x i):UnitAddCircle)+q i):=
 (measurePreserving_add_left _ _).comp (measurePreserving_eval (fun _ => volume) i)
lemma bump_int:Integrable (fun q => g.bump q x):=
 Integrable.of_bound (g.measurable_bump x).aestronglyMeasurable 1
  (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (g.bump_mem q x).1]; exact (g.bump_mem q x).2)
def deficit:ℝ:=(Fintype.card d)/(2*g.n+1)
lemma mean_deficit : ∫ q,(1-g.bump q x)≤g.deficit:=by
 let r i q:=1-g.shape (g.frac q x i)
 have hr i:Integrable (r i):=(integrable_const _).sub (g.shape_int x i)
 have he i : ∫ q,r i q=(1:ℝ)/(2*g.n+1):=
  (integral_preserving (g.phase_law x i) (fun t => 1-g.shape (rep t))
   (by unfold shape; have := @measurable_rep; fun_prop)).trans g.shape_deficit
 calc
  _ ≤ ∫ q, ∑ i,r i q:=by
   refine integral_mono ((integrable_const _).sub (g.bump_int x))
    (integrable_finsetSum _ (fun i _ => hr i)) (fun q => ?_)
   have h:=prod_diff univ (fun _ => 1) _ (by simp)
    (fun i => g.shape_abs (g.frac_mem q x i))
   rw [prod_const_one] at h
   exact (le_abs_self _).trans (h.trans (sum_le_sum fun i _ =>
    (abs_of_nonneg (sub_nonneg.mpr (g.shape_mem (g.frac_mem q x i)).2)).le))
  _=_:=by
   rw [integral_finsetSum _ (fun i _ => hr i)]
   simp [he,deficit,div_eq_mul_inv]
private lemma ae_nonzero : ∀ᵐ q,g.bump q x≠0:=by
 have h : ∀ᵐ q, ∀ i,g.shape (g.frac q x i)≠0:=
  ae_all_iff.mpr fun i => (g.phase_law x i).quasiMeasurePreserving.ae (g.shape_ae 0)
 exact h.mono fun q hq => prod_ne_zero_iff.mpr (fun i _ => hq i)
private lemma vary_ae {ι S:Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup S]
  [MeasureSpace S] [IsProbabilityMeasure (volume:Measure S)] [MeasurableAdd₂ S]
  [Measure.IsAddRightInvariant (volume:Measure S)]
  (i:ι) {P:(ι → S) → Prop} (hm:MeasurableSet {x | P x})
  (h : ∀ x:ι → S, ∀ᵐ t:S,P (x+(Pi.single i t:ι → S))) : ∀ᵐ x:ι → S,P x:=by
 have hs:Measurable (fun b:(ι → S)×S => b.1+(Pi.single i b.2:ι → S)):=by
  refine measurable_fst.add (measurable_pi_iff.mpr fun j => ?_)
  by_cases hj:j=i
  · simpa [hj] using measurable_snd
  simp only [Pi.single_eq_of_ne hj]
  exact measurable_const
 have ht : ∀ᵐ t:S, ∀ᵐ x:ι → S,P (x+(Pi.single i t:ι → S)):=
  (Measure.ae_ae_comm (p:=fun (x:ι → S) t => P (x+(Pi.single i t:ι → S)))
   (hm.preimage hs)).mp (.of_forall h)
 obtain ⟨t,ht⟩:=ht.exists
 have ht':=(measurePreserving_add_right volume (-(Pi.single i t:ι → S))).quasiMeasurePreserving.ae ht
 simpa using ht'
lemma bump_ae [Nonempty d] (z:ℝ) : ∀ᵐ q,g.bump q x≠z:=by
 classical
 by_cases hz:z=0
 · rw [hz]
   exact g.ae_nonzero x
 let i:d:=Classical.ofNonempty
 apply vary_ae i (measurableSet_eq_fun (g.measurable_bump x) measurable_const).compl
 intro q
 let w := ∏ j∈univ.erase i,g.shape (g.frac q x j)
 let c:UnitAddCircle := ↑(g.e x i)+q i
 filter_upwards [(measurePreserving_add_left volume c).quasiMeasurePreserving.ae
  (g.shape_ae (z/w))] with t ht
 let q':d → UnitAddCircle:=q+(Pi.single i t:d → UnitAddCircle)
 have he : ∏ j∈univ.erase i,g.shape (g.frac q' x j)=w:=by
  refine prod_congr rfl (fun j hj => ?_)
  simp only [frac,q',Pi.add_apply,Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero]
 have hi:g.frac q' x i=rep (c+t):=by
  simp [frac,q',c,add_assoc]
 change g.bump q' x≠z
 rw [bump, ← mul_prod_erase _ _ (mem_univ i),hi,he]
 by_cases hw:w=0
 · rw [hw,mul_zero]; exact Ne.symm hz
 exact fun h => ht ((eq_div_iff hw).mpr h)
set_option maxHeartbeats 480000 in
lemma ae_clean [Nonempty d] {α:Type*} [Fintype α] (X:α → M):
  ∀ᵐ q:α → d → UnitAddCircle,
   (∀ y,g.bump (q y) (X y)≠0)∧Function.Injective (fun y => g.bump (q y) (X y)):=by
 classical
 refine Eventually.and (ae_all_iff.mpr fun y =>
  (measurePreserving_eval (α:=fun _:α => d → UnitAddCircle) (fun _ => volume) y).quasiMeasurePreserving.ae
   (g.bump_ae (X y) 0)) ?_
 have h : ∀ᵐ q:α → d → UnitAddCircle, ∀ y z,y≠z → g.bump (q y) (X y)≠g.bump (q z) (X z):=by
  rw [ae_all_iff]
  intro y; rw [ae_all_iff]
  intro z; rw [ae_all_iff]
  intro hyz
  apply vary_ae y
  · have := @measurable_bump; exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  intro q
  simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hyz.symm,add_zero]
  exact (measurePreserving_add_left volume (q y)).quasiMeasurePreserving.ae (g.bump_ae _ _)
 exact h.mono fun q hq y z he => by_contra fun ne => hq y z ne he
end Grid
end CurveBSD.BSD.P7.Transport.Cube
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P7.Transport.Cube
open Filter Finset MeasureTheory
open scoped Topology NNReal
variable {E Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Z]
def Compare (f:E → ℝ) (g:Z → E → ℝ) (v:E) (w:Z → E) (ε:ℝ) (x:E):Prop:=
 |fderiv ℝ f x v - ∑ z,fderiv ℝ (g z) x (w z)| ≤ ε
variable {P:Type*} [MeasurableSpace P]
structure Regular (μ:Measure P) (F:P → E → ℝ):Prop where
 bound : ∃ b, ∀ p x, |F p x| ≤ b
 lip : ∃ K, ∀ p,LipschitzWith K (F p)
 meas : ∀ x,Measurable (fun p => F p x)
 smooth : ∀ x, ∀ᵐ p ∂μ,ContDiffAt ℝ 1 (F p) x
def average (μ:Measure P) (F:P → E → ℝ) (x:E) := ∫ p,F p x ∂μ
structure Nice (f:E → ℝ):Prop where
 bound : ∃ b, ∀ x, |f x| ≤ b
 lip : ∃ K,LipschitzWith K f
 smooth:ContDiff ℝ 1 f
namespace Regular
variable {μ:Measure P} {F:P → E → ℝ}
private lemma meas' [FiniteDimensional ℝ E] (h:Regular μ F) (x:E):
  AEStronglyMeasurable (fun p => fderiv ℝ (F p) x) μ:=by
 have ap (v:E):AEStronglyMeasurable (fun p => fderiv ℝ (F p) x v) μ:=
  aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
   (fun t => ((h.meas (x+t•v)).sub (h.meas x)).aestronglyMeasurable.const_smul (t⁻¹))
   ((h.smooth x).mono fun p hp =>
    ((hp.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero)
 let b:=Module.finBasis ℝ E
 let c i:=(b.coord i).toContinuousLinearMap
 have eq (T:E →L[ℝ] ℝ) : ∑ i,T (b i)•c i=T:=by
  ext x
  rw [sum_apply]
  conv_rhs => rw [← b.sum_repr x,map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul]
  exact mul_comm _ _
 rw [← funext (fun p => eq (fderiv ℝ (F p) x))]
 exact aestronglyMeasurable_fun_sum _ (fun i _ => (ap _).smul aestronglyMeasurable_const)
variable [IsProbabilityMeasure μ]
lemma integrable (h:Regular μ F) (x:E):Integrable (fun p => F p x) μ:=by
 obtain ⟨b,hb⟩:=h.bound
 exact Integrable.of_bound (h.meas x).aestronglyMeasurable b (.of_forall fun p => hb p x)
private lemma abs_mean {f:P → ℝ} {c:ℝ} (h : ∀ᵐ p ∂μ, |f p| ≤ c):
  |∫ p,f p ∂μ| ≤ c:=by
 simpa using norm_integral_le_of_norm_le_const (f:=f) h
lemma endpoint (h:Regular μ F) {x:E} {t c:ℝ} (hc : ∀ p, |F p x-t| ≤ c):
  |average μ F x-t| ≤ c:=by
 simpa [integral_sub (h.integrable x) (integrable_const t),average] using
  (abs_mean (μ:=μ) (f:=fun p => F p x-t) (.of_forall hc))
variable [FiniteDimensional ℝ E]
lemma hasDeriv (h:Regular μ F) (x:E):
  Integrable (fun p => fderiv ℝ (F p) x) μ ∧
  HasFDerivAt (average μ F) (∫ p,fderiv ℝ (F p) x ∂μ) x:=by
 obtain ⟨K,hK⟩:=h.lip
 refine hasFDerivAt_integral_of_dominated_loc_of_lip (F:=fun x p => F p x)
  univ_mem (.of_forall fun y => (h.meas y).aestronglyMeasurable)
  (h.integrable x) (h.meas' x) (.of_forall fun p => ?_) (integrable_const (K:ℝ))
  ((h.smooth x).mono fun _ hp => (hp.differentiableAt (by simp)).hasFDerivAt)
 simpa [lipschitzOnWith_univ] using hK p
lemma nice (h:Regular μ F):Nice (average μ F):=by
 obtain ⟨K,hK⟩:=h.lip
 obtain ⟨b,hb⟩:=h.bound
 refine ⟨⟨b,fun x => abs_mean (.of_forall fun p => hb p x)⟩,
  ⟨K,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩,
  contDiff_one_iff_fderiv.mpr ⟨fun x => (h.hasDeriv x).2.differentiableAt, ?_⟩⟩
 · rw [Real.dist_eq,average,average, ← integral_sub (h.integrable _) (h.integrable _)]
   exact abs_mean (.of_forall fun p => (hK p).dist_le_mul x y)
 rw [funext (fun x => (h.hasDeriv x).2.fderiv)]
 refine continuous_iff_continuousAt.mpr fun x =>
  continuousAt_of_dominated (.of_forall h.meas')
   (.of_forall fun _ => .of_forall fun p => norm_fderiv_le_of_lipschitz ℝ (hK p))
   (integrable_const (K:ℝ)) ((h.smooth x).mono fun _ hp => hp.continuousAt_fderiv (by simp))
lemma along (h:Regular μ F) (x v:E):
  fderiv ℝ (average μ F) x v = ∫ p,fderiv ℝ (F p) x v ∂μ:=by
 rw [(h.hasDeriv x).2.fderiv,ContinuousLinearMap.integral_apply (h.hasDeriv x).1]
private lemma along_int (h:Regular μ F) (x v:E):
  Integrable (fun p => fderiv ℝ (F p) x v) μ:=
 (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (h.hasDeriv x).1
lemma compare (h:Regular μ F) {G:Z → P → E → ℝ} (g : ∀ z,Regular μ (G z))
  {v:E} {w:Z → E} {ε:ℝ} {x:E}
  (hc : ∀ᵐ p ∂μ,Compare (F p) (fun z => G z p) v w ε x):
  Compare (average μ F) (fun z => average μ (G z)) v w ε x:=by
 simp only [Compare,h.along,fun z => (g z).along]
 have gi:=fun z => (g z).along_int x (w z)
 rw [← integral_finsetSum _ (fun z _ => gi z),
  ← integral_sub (h.along_int x v) (integrable_finsetSum _ (fun z _ => gi z))]
 exact abs_mean hc
end Regular
lemma Nice.segment {f:E → ℝ} (h:Nice f) (x v:E):
  ∫ t in (0:ℝ)..1,fderiv ℝ f (x+t•v) v=f (x+v)-f x:=by
 have hseg (t:ℝ):HasDerivAt (fun u:ℝ => x+u•v) v t:=by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x
 have hder (t:ℝ):=(h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hseg t)
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)]
 · simp
 · have:=(contDiff_one_iff_fderiv.mp h.smooth).2
   exact Continuous.intervalIntegrable (by fun_prop) _ _
variable {ι:Type*} [Fintype ι]
def theta (W:ι → E) (s:ι → UnitAddCircle) := ∑ i,rep (s i)•W i
def translate (W:ι → E) (f:E → ℝ) (s:ι → UnitAddCircle) (x:E):=
 f (x+theta W s)
def bar (W:ι → E) (f:E → ℝ):=average volume (translate W f)
private lemma vary_integral [DecidableEq ι] {u:(ι → (UnitAddCircle)) → ℝ}
  (h:Integrable u) (i:ι)
  (hz : ∀ s:ι → (UnitAddCircle), ∫ t:(UnitAddCircle),u (s+(Pi.single i t:ι → (UnitAddCircle)))=0):
  ∫ s,u s=0:=by
 let f (t:(UnitAddCircle)) (s:ι → (UnitAddCircle)):=s+(Pi.single i t:ι → (UnitAddCircle))
 have hf:MeasurePreserving (Function.uncurry f) (volume.prod volume) volume:=
  (measurePreserving_snd (μ:=volume)).comp
   ((MeasurePreserving.id volume).skew_product (g:=f)
    (measurable_snd.add ((continuous_single i).measurable.comp measurable_fst))
    (.of_forall fun _ => (measurePreserving_add_right _ _).map_eq))
 simpa [f,integral_add_right_eq_self,hz] using
  integral_integral_swap (f:=fun t s => u (f t s)) (hf.integrable_comp_of_integrable h)
variable [FiniteDimensional ℝ E] {f:E → ℝ}
lemma Nice.regular (h:Nice f) (W:ι → E):Regular volume (translate W f):=by
 obtain ⟨K,hK⟩:=h.lip
 obtain ⟨b,hb⟩:=h.bound
 refine ⟨⟨b,fun _ _ => hb _⟩,⟨K,fun _ => LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩,
  fun x => ?_,fun _ => .of_forall fun _ => ?_⟩
 · unfold translate
   apply (hK.dist_le_mul ..).trans
   rw [dist_add_right]
 · borelize E
   unfold translate theta
   exact h.smooth.continuous.measurable.comp (by have := @measurable_rep; fun_prop)
 · exact h.smooth.contDiffAt.comp _ (by fun_prop)
omit [FiniteDimensional ℝ E] in
private lemma translate_deriv (W:ι → E) (x:E) (s:ι → (UnitAddCircle)):
  fderiv ℝ (translate W f s) x=fderiv ℝ f (x+theta W s):=fderiv_comp_add_right _
lemma Nice.period (h:Nice f) (W:ι → E) (x:E) (i:ι) (hi:Function.Periodic f (W i)):
  fderiv ℝ (bar W f) x (W i)=0:=by
 classical
 rw [bar,(h.regular W).along]
 apply vary_integral ((h.regular W).along_int _ _) i
 intro s
 let y:=x + ∑ j∈univ.erase i,rep (s j)•W j
 have eq (t:(UnitAddCircle)):x+theta W (s+(Pi.single i t:ι → (UnitAddCircle))) =
   y+rep (s i+t)•W i:=by
  rw [theta, ← sum_erase_add _ _ (mem_univ i),Pi.add_apply,Pi.single_eq_same, ← add_assoc]
  unfold y
  congr 2
  exact sum_congr rfl (fun j hj => by
   rw [Pi.add_apply,Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero])
 simp_rw [translate_deriv,eq]
 rw [integral_add_left_eq_self (fun t => fderiv ℝ f (y+rep t•W i) (W i)),
  ← UnitAddCircle.intervalIntegral_preimage 0,zero_add]
 calc
  _ = ∫ t in (0:ℝ)..1,fderiv ℝ f (y+t•W i) (W i):=by
   refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
   rw [Set.uIoo_of_le zero_le_one] at ht
   rw [rep_coe ⟨ht.1.le,ht.2⟩]
  _=0:=by rw [h.segment,hi,sub_self]
lemma Nice.motion (h:Nice f) {g:Z → E → ℝ} (hg : ∀ z,Nice (g z))
  (W:ι → E) {v:E} {w:Z → E} {ε:ℝ}
  (hc : ∀ x,Compare f g v w ε x)
  (hp : ∀ z,w z∈Submodule.span ℝ (W '' {i | Function.Periodic (g z) (W i)})):
  |bar W f v-bar W f 0| ≤ ε:=by
 have hd (x:E) : |fderiv ℝ (bar W f) x v| ≤ ε:=by
  have hz (z:Z):fderiv ℝ (bar W (g z)) x (w z)=0:=by
   change w z∈(fderiv ℝ (bar W (g z)) x).ker
   refine Submodule.span_le.mpr ?_ (hp z)
   rintro _ ⟨i,hi,rfl⟩
   exact (hg z).period W x i hi
  have hb:Compare (bar W f) (fun z => bar W (g z)) v w ε x:=by
   refine (h.regular W).compare (fun z => (hg z).regular W) (.of_forall fun s => ?_)
   simp only [Compare,translate_deriv]
   exact hc _
  simpa [Compare,hz] using hb
 have hn:Nice (bar W f):=(h.regular W).nice
 have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
  (a:=(0:ℝ)) (b:=1) (f:=fun t => fderiv ℝ (bar W f) (0+t•v) v) (fun t _ => hd _)
 rw [hn.segment] at hb
 simpa using hb
end CurveBSD.BSD.P7.Transport.Cube
end
namespace CurveBSD
namespace BSD.P7.Transport
open Finset
open scoped Classical
section
variable {α κ:Type*}
def increment (C:Finset α → ℝ) (S:Finset α) (x:α):ℝ:=
 C (insert x S)-C S
lemma increment_eq [DecidableEq α] (C:Finset α → ℝ) (S:Finset α) (x:α):
  increment C S x=C (insert x S)-C S:=by
 unfold increment
 congr
 exact Subsingleton.elim _ _
structure Subcost (C:Finset α → ℝ):Prop where
 empty:C ∅ = 0
 mono:Monotone C
 diminishing : ∀ {S T : Finset α}, S ⊆ T → ∀ x, increment C T x ≤ increment C S x
variable [LinearOrder κ] (k:α ↪ κ)
def prior (S:Finset α) (x:α):Finset α:=S.filter (k · < k x)
lemma prior_last [DecidableEq α] (S:Finset α) (x:α) (hx : ∀ y∈S,k y≤k x):
  prior k S x=S.erase x:=by
 ext y
 rw [prior,mem_filter,mem_erase]
 exact ⟨fun ⟨hy,h⟩ => ⟨ne_of_apply_ne _ h.ne,hy⟩,
  fun ⟨h,hy⟩ => ⟨hy,(hx y hy).lt_of_ne (k.injective.ne h)⟩⟩
lemma sum_increment_prior (C:Finset α → ℝ) (S:Finset α):
  ∑ x∈S,increment C (prior k S x) x=C S-C ∅ := by
 induction S using strongInductionOn with
 | _ S ih =>
   obtain h | h:=S.eq_empty_or_nonempty
   · simp [h]
   obtain ⟨x,hx,hmax⟩:=S.exists_max_image k h
   rw [← sum_erase_add _ _ hx,prior_last k S x hmax,increment_eq C (S.erase x),
    insert_erase hx, ← sub_add_sub_cancel (C S) (C (S.erase x)) (C ∅)]
   rw [← ih _ (erase_ssubset hx),add_comm]
   congr 1
   refine sum_congr rfl (fun y hy => ?_)
   have hyn:=not_lt_of_ge (hmax y (mem_of_mem_erase hy))
   have:prior k (S.erase x) y=prior k S y:=by
    ext z
    simp only [prior,mem_filter,mem_erase]
    by_cases hzx:z=x <;> simp [hzx,hyn]
   rw [this]
variable [Fintype α]
abbrev before:=prior k univ
def marginal (C:Finset α → ℝ) (x:α):=increment C (before k x) x
variable {C:Finset α → ℝ}
theorem Subcost.marginal_nonneg (h : Subcost C) (x : α) : 0 ≤ marginal k C x :=
 sub_nonneg.mpr (h.mono (subset_insert ..))
lemma Subcost.sum_marginal_le (h:Subcost C) (S:Finset α):
  ∑ x∈S,marginal k C x≤C S:=by
 have hsum:=sum_increment_prior k C S
 rw [h.empty,sub_zero] at hsum
 rw [← hsum]
 apply sum_le_sum
 intro x _
 exact h.diminishing (filter_subset_filter _ (subset_univ S)) x
lemma Subcost.sum_marginal (h:Subcost C):
  ∑ x,marginal k C x=C univ:=by
 simpa [h.empty,marginal] using sum_increment_prior k C univ
lemma Subcost.sum_marginal_of_lower (h:Subcost C) (S:Finset α)
  (hlow : ∀ x∈S, ∀ y,k y<k x → y∈S):
  ∑ x∈S,marginal k C x=C S:=by
 have hsum:=sum_increment_prior k C S
 rw [h.empty,sub_zero] at hsum
 rw [← hsum]
 refine sum_congr rfl (fun x hx => ?_)
 have:prior k S x=before k x:=by
  ext y
  simpa [prior,before] using hlow x hx y
 rw [this,marginal]
def increasing (a:α → ℝ):α ↪ ℝ ×ₗ ℕ where
 toFun x:=toLex (a x,(Fintype.equivFin α x).val)
 inj' _ _ h:=(Fintype.equivFin α).injective (Fin.ext (congrArg (fun p => (ofLex p).2) h))
lemma increasing_le {a:α → ℝ} {x y:α}
  (h : increasing a x ≤ increasing a y) : a x ≤ a y := Prod.Lex.monotone_fst _ _ h
def decreasing (a:α → ℝ):α ↪ ℝ ×ₗ ℕ:=increasing (-a)
lemma decreasing_le {a:α → ℝ} {x y:α}
  (h:decreasing a x≤decreasing a y):a y≤a x:=neg_le_neg_iff.mp (increasing_le (a := -a) h)
open MeasureTheory
def threshold (a:α → ℝ) (t:ℝ):=univ.filter (fun x => t≤a x)
def lovasz (C:Finset α → ℝ) (a:α → ℝ):ℝ:=
 ∫ t in (0:ℝ)..1,C (threshold a t)
omit [Fintype α] in
private lemma integral_sum_filter (S:Finset α) (m:α → ℝ) {a:α → ℝ}
  (ha : ∀ x,a x∈Set.Icc 0 1):
  (∫ t in (0:ℝ)..1, ∑ x∈S with t≤a x,m x) = ∑ x∈S,m x*a x:=by
 have hind (t:ℝ) (x:α):(if t≤a x then m x else 0) =
   {r | r≤a x}.indicator (fun _ => m x) t:=by simp [Set.indicator]
 simp only [sum_filter,hind]
 rw [intervalIntegral.integral_finsetSum]
 · refine sum_congr rfl (fun x _ => ?_)
   rw [intervalIntegral.integral_indicator (ha x),intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_comm]
 · intro x _
   rw [intervalIntegrable_iff]
   exact IntegrableOn.indicator (intervalIntegrable_iff.mp intervalIntegrable_const) measurableSet_Iic
lemma Subcost.lovasz_eq (h:Subcost C) {a:α → ℝ} (ha : ∀ x,a x∈Set.Icc 0 1):
  lovasz C a = ∑ x,marginal (decreasing a) C x*a x:=by
 rw [lovasz, ← integral_sum_filter _ _ ha]
 refine intervalIntegral.integral_congr (fun t _ => (h.sum_marginal_of_lower _ _ ?_).symm)
 intro x hx y hy
 exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (decreasing_le hy.le)⟩
lemma Subcost.le_lovasz (h:Subcost C) {D:Finset α → ℝ} (hD:Subcost D)
  (J:Finset α) (hJ : ∀ S⊆J,C S=D S)
  {a:α → ℝ} (ha : ∀ x,a x∈Set.Icc 0 1):
  ∑ x∈J,marginal k C x*a x≤lovasz D a:=by
 rw [lovasz, ← integral_sum_filter _ _ ha]
 apply intervalIntegral.integral_mono_on zero_le_one
 · apply Antitone.intervalIntegrable
   intro s t hst
   apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => h.marginal_nonneg k x)
   exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hst.trans (mem_filter.mp hx).2⟩
 · apply Antitone.intervalIntegrable
   intro s t hst
   apply hD.mono
   exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hst.trans (mem_filter.mp hx).2⟩
 intro t _
 apply (h.sum_marginal_le _ _).trans
 rw [hJ _ (filter_subset _ _)]
 exact hD.mono (filter_subset_filter _ (subset_univ J))
end
structure Activation (α β:Type*) where
 C:(α → β) → Finset α → ℝ
 sub : ∀ o,Subcost (C o)
 congr : ∀ (S:Finset α) {o o'},(∀ y∈S,o y=o' y) → C o S=C o' S
 cap:α → ℝ
 cap_nonneg : ∀ y,0≤cap y
 cap_bound : ∀ o S y,increment (C o) S y≤cap y
variable {α β:Type*}
namespace Activation
variable [Fintype α] (A:Activation α β)
def budget := ∑ y,A.cap y
lemma budget_nonneg:0≤A.budget:=sum_nonneg (fun y _ => A.cap_nonneg y)
end Activation
end BSD.P7.Transport
namespace BSD.P7.Transport
open Finset
variable {α:Type*}
private lemma exists_crossing {κ:Type*} [LinearOrder κ]
  (k:α ↪ κ) (f:α → ℝ) (S:Finset α) {t:ℝ} (ht:0<t) (h:t ≤ ∑ x∈S,f x):
  ∃ x∈S,(∑ y∈prior k S x,f y)≤t∧t≤(∑ y∈prior k S x,f y)+f x:=by
 classical
 induction S using strongInductionOn with
 | _ S ih =>
   obtain hs | hs:=S.eq_empty_or_nonempty
   · simp [hs] at h; exact (ht.not_ge h).elim
   obtain ⟨x,hx,hmax⟩:=S.exists_max_image k hs
   by_cases ha:(∑ y∈S.erase x,f y)≤t
   · exact ⟨x,hx,by rw [prior_last _ _ _ hmax,sum_erase_add _ _ hx]; exact ⟨ha,h⟩⟩
   obtain ⟨y,hy,lo,hi⟩:=ih _ (erase_ssubset hx) (le_of_not_ge ha)
   have hy':=mem_of_mem_erase hy
   have heq:prior k (S.erase x) y=prior k S y:=by
    ext z
    simp only [prior,mem_filter,mem_erase]
    by_cases hzx:z=x <;> simp [hzx,not_lt_of_ge (hmax y hy')]
   exact ⟨y,hy',by rw [← heq]; exact ⟨lo,hi⟩⟩
variable [Fintype α]
private lemma exists_median (f m:α → ℝ) {δ:ℝ}
  (hδ:0≤δ) (hf : ∀ x,0≤f x) (hfδ : ∀ x,f x≤δ)
  (hm : ∀ x, 0 ≤ m x) (hm0 : ∀ x, f x = 0 → m x = 0) :
  ∃ (r:ℝ) (A:Finset α),0≤r ∧
   (∑ x∈A,f x)≤(∑ x,f x)/2∧(∑ x,f x)/2≤(∑ x∈A,f x)+δ ∧
   (∀ x ∈ A, m x ≤ f x * r) ∧ ∀ x ∉ A, f x * r ≤ m x := by
 obtain hz | h:=(sum_nonneg (s:=univ) (fun x _ => hf x)).eq_or_lt
 · exact ⟨0, ∅, by simp [← hz,hδ,hm]⟩
 let ratio x:=m x/f x
 have hratio (x:α):f x*ratio x=m x:=by
  by_cases hx:f x=0
  · rw [hx,hm0 x hx,zero_mul]
  · exact mul_div_cancel₀ _ hx
 obtain ⟨x,_,lo,hi⟩:=exists_crossing (increasing ratio) f univ
  (half_pos h) (half_le_self h.le)
 refine ⟨ratio x,prior (increasing ratio) univ x,div_nonneg (hm x) (hf x),lo,
  hi.trans (by gcongr; apply hfδ), ?_, ?_⟩
 · intro y hy
   rw [← hratio y]
   exact mul_le_mul_of_nonneg_left (increasing_le (mem_filter.mp hy).2.le) (hf y)
 · intro y hy
   simp [prior] at hy
   rw [← hratio y]
   exact mul_le_mul_of_nonneg_left (increasing_le hy) (hf y)
private lemma median_spread (f m:α → ℝ) (A:Finset α) (r:ℝ) (hr:0≤r)
  (hmass:(∑ x∈A,f x)≤(∑ x,f x)/2)
  (hlo : ∀ x ∈ A, m x ≤ f x * r) (hhi : ∀ x ∉ A, f x * r ≤ m x) :
  ∑ x, |m x-f x*r| ≤ (∑ x,m x)-2 * ∑ x∈A,m x:=by
 classical
 have h (x:α) : |m x-f x*r| =
   m x-f x*r-2*(if x∈A then m x-f x*r else 0):=by
  split
  next hx => rw [abs_of_nonpos (sub_nonpos.mpr (hlo x hx))]; ring
  next hx => rw [abs_of_nonneg (sub_nonneg.mpr (hhi x hx))]; ring
 simp_rw [h]
 rw [sum_sub_distrib, ← mul_sum, ← sum_filter,filter_mem_eq_inter,univ_inter,
  sum_sub_distrib,sum_sub_distrib, ← sum_mul, ← sum_mul]
 linarith [mul_le_mul_of_nonneg_right hmass hr]
private lemma recenter (f m:α → ℝ) (r u:ℝ) (hf : ∀ x,0≤f x):
  ∑ x, |m x-f x*u| ≤ 2*(∑ x, |m x-f x*r|) + |(∑ x,m x)-(∑ x,f x)*u| := by
 have h (x:α) : |m x-f x*u| ≤ |m x-f x*r| + f x * |r-u| := by
  simpa [← mul_sub,abs_mul,abs_of_nonneg (hf x)] using abs_sub_le (m x) (f x*r) (f x*u)
 refine (sum_le_sum (fun x _ => h x)).trans ?_
 have heq:(∑ x,f x) * |r-u| = |(∑ x,f x)*r-(∑ x,f x)*u| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sum_nonneg (fun x _ => hf x))]
 rw [sum_add_distrib, ← sum_mul,heq]
 have hd:=abs_sum_le_sum_abs (fun x => m x-f x*r) univ
 rw [sum_sub_distrib, ← sum_mul,abs_sub_comm] at hd
 linarith [abs_sub_le ((∑ x,f x)*r) (∑ x,m x) ((∑ x,f x)*u)]
lemma median_bound (f m:α → ℝ) {δ c u:ℝ}
  (hδ:0≤δ) (hc:0≤c) (hu:0≤u) (hu':u≤2*c)
  (hf : ∀ x,0≤f x) (hfδ : ∀ x,f x≤δ)
  (hm : ∀ x, 0 ≤ m x) (hm0 : ∀ x, f x = 0 → m x = 0)
  (keep : ∀ A:Finset α,u≤(∑ x∈A,m x)+c*(max (1 - ∑ x∈A,f x) 0+δ)):
  ∑ x, |m x-f x*u| ≤
   3*((∑ x,m x)-2*u)+16*c*δ+6*c * |(∑ x,f x)-2| := by
 let s := ∑ x,f x
 let M := ∑ x,m x
 let err:=c*(|s-2| + 4*δ)
 have herr:0≤err:=by unfold err; positivity
 obtain ⟨r,A,hr,lo,hi,hlo,hhi⟩:=exists_median f m hδ hf hfδ hm hm0
 let D := ∑ x, |m x-f x*r|
 have hd:0≤D:=sum_nonneg (fun _ _ => abs_nonneg _)
 have hD:D≤M-2*u+err:=by
  apply (median_spread f m A r hr lo hlo hhi).trans
  have hmass:max (1 - ∑ x∈A,f x) 0 ≤ |s-2| / 2+δ:=
   max_le (by linarith only [hi,neg_le_abs (s-2)]) (by positivity)
  unfold err
  linarith only [keep A,mul_le_mul_of_nonneg_left hmass hc]
 have hM : |M-2*u| ≤ M-2*u+2*err:=by
  rw [abs_le]
  constructor <;> linarith only [hD,hd,herr]
 have hs : |2*u-s*u| ≤ |s-2| * (2*c):=by
  rw [abs_sub_comm, ← sub_mul,abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
 apply (recenter f m r u hf).trans
 unfold err at hD hM
 linarith only [hD,abs_sub_le M (2*u) (s*u),hs,hM]
end BSD.P7.Transport
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P7.Transport.Cube
open Filter Finset MeasureTheory
open scoped Topology
structure Schedule (M d α β ρ K:Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d] where
 grid:Grid M d
 stamp:M → K
 token:α → ρ → K → β
namespace Schedule
abbrev Phase (d α ρ:Type*):=(α → d → UnitAddCircle)×(α → ρ)
variable {M d α β ρ K:Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d]
  (s:Schedule M d α β ρ K)
def weight (p:Phase d α ρ) (x:α → M) (y:α):=
 s.grid.bump (p.1 y) (x y)
def label (p:Phase d α ρ) (x:α → M) (y:α):=
 s.token y (p.2 y) (s.stamp (s.grid.corner (p.1 y) (x y)))
variable [Fintype α] (A:Activation α β)
section Value
variable (p:Phase d α ρ) (x:α → M)
def value:=lovasz (A.C (s.label p x)) (s.weight p x)
def marg:=marginal (decreasing (s.weight p x)) (A.C (s.label p x))
omit [Fintype α] in
lemma weight_mem (y:α):s.weight p x y∈Set.Icc 0 1:=
 s.grid.bump_mem ..
lemma value_eq:s.value A p x = ∑ y,s.marg A p x y*s.weight p x y:=
 (A.sub _).lovasz_eq (s.weight_mem p x)
private lemma marg_nonneg (y : α) : 0 ≤ s.marg A p x y :=
 (A.sub _).marginal_nonneg _ _
private lemma marg_le (y:α):s.marg A p x y≤A.cap y:=
 A.cap_bound _ _ _
private lemma value_bound : |s.value A p x| ≤ A.budget:=by
 rw [value_eq]
 refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
 have hm:=s.marg_nonneg A p x y
 rw [abs_of_nonneg (mul_nonneg hm (s.weight_mem p x y).1)]
 exact (mul_le_of_le_one_right hm (s.weight_mem p x y).2).trans (s.marg_le ..)
lemma value_close:
  |s.value A p x-A.C (s.label p x) univ| ≤ ∑ y,A.cap y*(1-s.weight p x y):=by
 have hm : ∑ y,s.marg A p x y=A.C (s.label p x) univ:=(A.sub _).sum_marginal _
 rw [value_eq, ← hm,abs_sub_comm, ← sum_sub_distrib]
 refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
 have h:=sub_nonneg.mpr (s.weight_mem p x y).2
 rw [← mul_one_sub,abs_of_nonneg (mul_nonneg (s.marg_nonneg A p x y) h)]
 exact mul_le_mul_of_nonneg_right (s.marg_le ..) h
private lemma value_lip (x':α → M):
  s.value A p x-s.value A p x'≤A.budget*s.grid.lip*dist x x':=by
 classical
 let c (t:α → M) y:=s.grid.corner (p.1 y) (t y)
 let J:=univ.filter (fun y => c x' y=c x y)
 have h : ∑ y ∈ J, s.marg A p x y * s.weight p x' y ≤ s.value A p x' := by
  refine (A.sub _).le_lovasz _ (A.sub _) J ?_ (s.weight_mem p x')
  intro S hS
  refine A.congr S (fun y hy => ?_)
  exact congrArg (fun v => s.token y (p.2 y) (s.stamp v)) (mem_filter.mp (hS hy)).2.symm
 apply (sub_le_sub_left h _).trans
 unfold J
 rw [sum_filter,value_eq, ← sum_sub_distrib,Activation.budget,sum_mul,sum_mul]
 refine sum_le_sum fun y _ => ?_
 rw [← mul_ite_zero, ← mul_sub,mul_assoc]
 have hle : s.grid.lip * dist (x y) (x' y) ≤ s.grid.lip * dist x x' :=
  mul_le_mul_of_nonneg_left (dist_le_pi_dist x x' y) s.grid.lip_nonneg
 exact mul_le_mul_of_nonneg (s.marg_le ..) ((s.grid.cell_lip ..).trans hle)
  (s.marg_nonneg ..) (mul_nonneg s.grid.lip_nonneg dist_nonneg)
def Clean:=(∀ y,s.weight p x y≠0)∧Function.Injective (s.weight p x)
private lemma cell_formula (h:s.Clean p x):
  s.value A p =ᶠ[𝓝 x] fun x' => ∑ y,s.marg A p x y*s.weight p x' y:=by
 let k z:=decreasing (s.weight p z)
 have cw (y:α):Continuous fun z => s.weight p z y:=
  (s.grid.bump_lip _).continuous.comp (continuous_apply y)
 have hk (i j:α) : ∀ᶠ z in 𝓝 x,k x i<k x j → k z i<k z j:=by
  by_cases he:k x i<k x j
  · have lt:s.weight p x j<s.weight p x i:=
     (decreasing_le he.le).lt_of_ne (fun eq => he.ne (congrArg _ (h.2 eq.symm)))
    filter_upwards [((cw j).continuousAt.eventually_lt (cw i).continuousAt lt)] with z hz _
    exact lt_of_not_ge (fun hr => hz.not_ge (decreasing_le hr))
  · exact .of_forall fun _ hz => (he hz).elim
 have hl : ∀ᶠ z in 𝓝 x, ∀ y,s.label p z y=s.label p x y:=by
  refine eventually_all.mpr fun y => ?_
  filter_upwards [(continuous_apply y).continuousAt.eventually
   (s.grid.eventually_corner _ _ (h.1 y))] with z hz
  rw [label,label,hz]
 filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hk i)),hl] with z hk hl
 have hb (i:α):before (k z) i=before (k x) i:=by
  refine filter_congr fun j _ => ⟨fun hz => ?_,hk j i⟩
  exact (le_of_not_gt fun hx => hz.asymm (hk i j hx)).lt_of_ne
   (fun he => hz.ne (congrArg _ ((k x).injective he)))
 rw [value_eq]
 refine sum_congr rfl (fun i _ => ?_)
 unfold marg marginal
 rw [funext hl]
 rw [show decreasing (s.weight p z)=k z from rfl,hb]
private lemma smoothAt (h:s.Clean p x):ContDiffAt ℝ 1 (s.value A p) x:=by
 refine ContDiffAt.congr_of_eventuallyEq ?_ (s.cell_formula A p x h)
 refine ContDiffAt.sum (fun i _ => contDiffAt_const.mul ?_)
 exact (s.grid.smoothAt _ _ (h.1 i)).comp (f:=fun z:α → M => z i) _ (by fun_prop)
lemma deriv (h:s.Clean p x) (v:α → M):
  fderiv ℝ (s.value A p) x v =
   ∑ y,s.marg A p x y*fderiv ℝ (s.grid.bump (p.1 y)) (x y) (v y):=by
 let m:=s.marg A p x
 let D i:=fderiv ℝ (s.grid.bump (p.1 i)) (x i)
 let P (i:α):(α → M) →L[ℝ] M:=ContinuousLinearMap.proj i
 have hd:HasFDerivAt (fun z => ∑ i,s.marg A p x i*s.weight p z i)
   (∑ i,m i•(D i).comp (P i)) x:=by
  refine HasFDerivAt.fun_sum (fun i _ => ?_)
  have hi:HasFDerivAt (s.grid.bump (p.1 i)) (D i) (P i x):=
   ((s.grid.smoothAt _ _ (h.1 i)).differentiableAt (by simp)).hasFDerivAt
  exact (hi.comp x (P i).hasFDerivAt).const_smul (m i)
 rw [(s.cell_formula A p x h).fderiv_eq,hd.fderiv,sum_apply]
 rfl
end Value
variable [MeasurableSpace ρ]
private lemma meas [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
  [MeasurableSingletonClass ρ] [Finite ρ]
  (hs:Measurable s.stamp) (x:α → M):Measurable (fun p => s.value A p x):=by
 classical
 let g (r:Phase d α ρ×ℝ) (y:α):ρ×K×Prop:=
  (r.1.2 y, s.stamp (s.grid.corner (r.1.1 y) (x y)), r.2 ≤ s.weight r.1 x y)
 have hg:Measurable g:=by
  refine measurable_pi_iff.mpr fun y => Measurable.prodMk (by fun_prop)
      ((hs.comp (by have := s.grid.measurable_corner (x y); fun_prop)).prodMk (measurableSet_setOfPred.mp (measurableSet_le measurable_snd ?_)))
  unfold weight; exact (s.grid.measurable_bump (x y)).comp (by fun_prop)
 let f (v:α → ρ×K×Prop):=
  A.C (fun y => s.token y (v y).1 (v y).2.1) (univ.filter fun y => (v y).2.2)
 simp only [value,lovasz,intervalIntegral.integral_of_le zero_le_one]
 refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
  (Measurable.stronglyMeasurable ?_))
 exact (measurable_of_countable f).comp hg
def uniform (S:Type*) [MeasurableSpace S]:Measure S:=
 (Measure.count (Set.univ:Set S))⁻¹•Measure.count
instance {S:Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  [Finite S] [Nonempty S]:IsProbabilityMeasure (uniform S) where
 measure_univ:=by
  rw [uniform,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
  · simp
  · exact measure_ne_top _ _
instance {S:Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  [AddCommGroup S] [Finite S]:Measure.IsAddRightInvariant (uniform S):=by
 unfold uniform
 infer_instance
abbrev law (d α ρ:Type*) [Fintype d] [Fintype α] [MeasurableSpace ρ]:Measure (Phase d α ρ):=
 volume.prod (uniform (α → ρ))
def smooth:=average (law d α ρ) (s.value A)
variable [Finite ρ] [MeasurableSingletonClass ρ]
lemma period [AddCommGroup ρ] (c:α → M) (r:α → ρ)
  (h : ∀ (row:α → ρ) (J:α → M),
   A.C (fun y => s.token y (row y+r y) (s.stamp (J y+c y))) =
   A.C (fun y => s.token y (row y) (s.stamp (J y)))):
  Function.Periodic (s.smooth A) c:=by
 intro x
 let q:Phase d α ρ:=(fun y => s.grid.shift (c y),r)
 unfold smooth average
 have:Measure.IsAddRightInvariant (volume:Measure (α → d → UnitAddCircle)):=
  Measure.instIsAddRightInvariantForallVolumeOfMeasurableAddOfSigmaFinite
 have mp (q:Phase d α ρ):MeasurePreserving (· + q) (law d α ρ) (law d α ρ):=
  (measurePreserving_add_right _ q.1).prod (measurePreserving_add_right _ q.2)
 have:MeasurableAdd (Phase d α ρ):=
  ⟨fun z => by simpa [add_comm z] using (mp z).measurable,fun z => (mp z).measurable⟩
 have:Measure.IsAddRightInvariant (law d α ρ):=⟨fun z => (mp z).map_eq⟩
 rw [← integral_add_right_eq_self (fun p => s.value A p (x+c)) q]
 refine integral_congr_ae (.of_forall fun p => ?_)
 have hw:s.weight (p+q) (x+c)=s.weight p x:=
  funext fun y => s.grid.bump_shift (p.1 y) (x y) (c y)
 have hl:s.label (p+q) (x+c)=fun y =>
   s.token y (p.2 y+r y) (s.stamp (s.grid.corner (p.1 y) (x y)+c y)):=by
  funext y; rw [← Grid.corner_shift]; rfl
 change s.value A (p+q) (x+c)=_
 rw [value,hw,hl,h]
 rfl
variable [Nonempty d] [Nonempty ρ]
private lemma clean_ae (x:α → M) : ∀ᵐ p ∂law d α ρ,s.Clean p x:=
 measurePreserving_fst.quasiMeasurePreserving.ae (s.grid.ae_clean x)
variable [MeasurableSpace M] [BorelSpace M]
 [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
lemma regular (hs:Measurable s.stamp):Regular (law d α ρ) (s.value A) where
 bound:=⟨_,s.value_bound A⟩
 lip:=by
  refine ⟨⟨_,mul_nonneg A.budget_nonneg s.grid.lip_nonneg⟩,fun p =>
   LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨s.value_lip A p x y,by rw [dist_comm]; exact s.value_lip ..⟩
 meas:=s.meas A hs
 smooth x:=(s.clean_ae x).mono (fun p => s.smoothAt A p x)
lemma endpoint (hs:Measurable s.stamp) (x:α → M) (u e:ℝ)
  (h : ∀ p, |A.C (s.label p x) univ-u| ≤ e):
  |s.smooth A x-u| ≤ A.budget*s.grid.deficit+e:=by
 let μ:=law d α ρ
 have hy (y:α):MeasurePreserving (fun p:Phase d α ρ => p.1 y) μ volume:=
  (measurePreserving_eval (fun _ => volume) y).comp measurePreserving_fst
 let r y p:=A.cap y*(1-s.weight p x y)
 have ri y:Integrable (r y) μ:=((integrable_const _).sub
  ((hy y).integrable_comp_of_integrable (s.grid.bump_int (x y)))).const_mul _
 have c (t:ℝ) : ∫ _p,t ∂μ=t:=by simp
 calc
  _ = |∫ p,s.value A p x-u ∂μ| := by
   rw [integral_sub ((s.regular A hs).integrable x) (integrable_const _),c]; rfl
  _ ≤ ∫ p,(∑ y,r y p)+e ∂μ:=
   norm_integral_le_of_norm_le (f:=fun p => s.value A p x-u)
    ((integrable_finsetSum univ (fun y _ => ri y)).add (integrable_const e))
    (.of_forall fun p => (abs_sub_le _ _ _).trans (add_le_add (s.value_close A p x) (h p)))
  _≤_:=by
   rw [integral_add (integrable_finsetSum _ (fun y _ => ri y)) (integrable_const _),
    integral_finsetSum _ (fun y _ => ri y),c,Activation.budget,sum_mul]
   refine add_le_add_left (sum_le_sum fun y _ => ?_) _
   unfold r weight
   rw [integral_const_mul,Grid.integral_preserving (hy y)
    (fun q => 1-s.grid.bump q (x y)) (measurable_const.sub (s.grid.measurable_bump (x y)))]
   exact mul_le_mul_of_nonneg_left (s.grid.mean_deficit _) (A.cap_nonneg y)
variable [FiniteDimensional ℝ M]
lemma smooth_nice (hs:Measurable s.stamp):Nice (s.smooth A):=(s.regular A hs).nice
lemma direction (hs:Measurable s.stamp) {Z:Type*} [Fintype Z] (L:Z → Activation α β)
  (f:α → Z → ℝ) (v:α → M) (w:Z → α → M) (B D:ℝ)
  (hv : ∀ y,v y = ∑ z,f y z•w z y) (hB:0≤B) (hw : ∀ z y, ‖w z y‖ ≤ B)
  (hd : ∀ (o:α → β) (k:α ↪ ℝ ×ₗ ℕ),
   ∑ y, ∑ z, |marginal k ((L z).C o) y-f y z*marginal k (A.C o) y| ≤ D)
  (x:α → M):
  Compare (s.smooth A) (fun z => s.smooth (L z)) v w (D*(s.grid.lip*B)) x:=by
 refine (s.regular A hs).compare (fun z => s.regular (L z) hs) ?_
 filter_upwards [s.clean_ae x] with p hp
 unfold Compare
 simp only [fun C => s.deriv C p x hp]
 rw [sum_comm,abs_sub_comm]
 have hdisc : ∑ y, ∑ z, |s.marg (L z) p x y-f y z*s.marg A p x y| ≤ D:=hd _ _
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hdisc (mul_nonneg s.grid.lip_nonneg hB))
 rw [← sum_sub_distrib,sum_mul]
 refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
 rw [hv,map_sum,mul_sum, ← sum_sub_distrib,sum_mul]
 refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
 rw [map_smul,smul_eq_mul, ← mul_assoc,mul_comm _ (f y z), ← sub_mul,abs_mul]
 refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
 rw [← Real.norm_eq_abs]
 exact (ContinuousLinearMap.le_opNorm ..).trans
  (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (s.grid.bump_lip _))
   (hw z y) (norm_nonneg _) s.grid.lip_nonneg)
end Schedule
end CurveBSD.BSD.P7.Transport.Cube
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory Function Topology
variable (K:Type) [Field K]
variable {L:Type} [Field L]
open IntermediateField in
lemma eventually_gal_fixed (x:AlgebraicClosure K):
  ∀ᶠ g in 𝓝 (1:GalAbs K),g x=x:=by
 have:=adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=K) x)
 filter_upwards [K⟮x⟯.fixingSubgroup_isOpen.mem_nhds K⟮x⟯.fixingSubgroup.one_mem] with g hg
 exact (mem_fixingSubgroup_iff K⟮x⟯ _).mp hg x (mem_adjoin_simple_self K x)
def unitsRep:CRep ℤ (GalAbs K):=
 CRep.discrete (W:=Additive (AlgebraicClosure K)ˣ) {
  toFun g:=
   (MonoidHom.toAdditive (Units.map g.toAlgHom.toRingHom.toMonoidHom)).toIntLinearMap
  map_one':=LinearMap.ext fun _ => Units.ext rfl
  map_mul' _ _:=LinearMap.ext fun _ => Units.ext rfl
 } fun x => (eventually_gal_fixed K x.toMul.val).mono fun _ hx => Units.ext hx
namespace unitsRep
instance:DiscreteTopology (unitsRep K):=⟨rfl⟩
variable {K}
def equiv:unitsRep K ≃+ Additive (AlgebraicClosure K)ˣ:=
 AddEquiv.refl _
def val (x:unitsRep K):AlgebraicClosure K:=
 (equiv x).toMul.val
lemma ext {x y:unitsRep K} (h:val x=val y):x=y:=
 Units.ext h
lemma val_injective:Injective (val (K:=K)):=fun _ _ => ext
def mk (x:AlgebraicClosure K) (hx:x≠0):unitsRep K:=
 equiv.symm (Additive.ofMul (Units.mk0 x hx))
@[simp] lemma val_mk (x:AlgebraicClosure K) (hx:x≠0):val (mk x hx)=x:=rfl
@[simp] lemma val_zero:val (0:unitsRep K)=1:=rfl
@[simp] lemma val_add (x y:unitsRep K):val (x+y)=val x*val y:=rfl
@[simp] lemma val_neg (x:unitsRep K):val (-x)=(val x)⁻¹:=Units.val_inv_eq_inv_val _
@[simp] lemma val_sub (x y:unitsRep K):val (x-y)=val x/val y:=
 Units.val_div_eq_div_val ..
@[simp] lemma val_nsmul (x:unitsRep K) (n:ℕ):val (n•x)=val x^n:=
 Units.val_pow_eq_pow_val ..
@[simp] lemma val_ne_zero (x:unitsRep K):val x≠0:=(equiv x).toMul.ne_zero
@[simp] lemma val_ρ (g:GalAbs K) (x:unitsRep K):
  val ((unitsRep K).ρ g x)=g (val x):=rfl
def includeBase:Additive Kˣ →+ unitsRep K:=
 MonoidHom.toAdditive (β:=(AlgebraicClosure K)ˣ) <| Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom
@[simp] lemma val_includeBase (x:Additive Kˣ):
  val (includeBase x)=algebraMap K (AlgebraicClosure K) x.toMul.val:=rfl
lemma includeBase_injective:Injective (includeBase (K:=K)):=by
 intro x y h
 have k:=congrArg val h
 rw [val_includeBase,val_includeBase] at k
 exact Additive.toMul.injective <| Units.ext ((algebraMap _ _).injective k)
lemma fixed_includeBase (x:Additive Kˣ) (g:GalAbs K):
  (unitsRep K).ρ g (includeBase x)=includeBase x:=by
 apply ext
 rw [val_ρ,val_includeBase,g.commutes]
lemma mem_range_includeBase [PerfectField K] (x:unitsRep K):
  x∈Set.range includeBase ↔ ∀ g,(unitsRep K).ρ g x=x:=by
 constructor
 · rintro ⟨y,rfl⟩
   exact fixed_includeBase y
 intro h
 obtain ⟨y,hy⟩:=IntermediateField.mem_bot.mp
  ((InfiniteGalois.mem_bot_iff_fixed (k:=K) (val x)).mpr (fun g => congrArg val (h g)))
 have hy0:y≠0:=by
  rintro rfl
  exact val_ne_zero x (hy.symm.trans (map_zero _))
 exact ⟨Additive.ofMul (Units.mk0 y hy0),ext hy⟩
def map (j:AlgebraicClosure K →+* AlgebraicClosure L):
  unitsRep K →+ unitsRep L:=
 MonoidHom.toAdditive (α:=(AlgebraicClosure K)ˣ) (β:=(AlgebraicClosure L)ˣ)
  (Units.map j.toMonoidHom)
@[simp] lemma val_map (j:AlgebraicClosure K →+* AlgebraicClosure L) (x:unitsRep K):
  val (map j x)=j (val x):=rfl
variable [Algebra K L] (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
def along:(unitsRep K).res (GalAbs.restrict i) ⟶ unitsRep L:=
 CRep.Hom.ofAdd (map i.toRingHom)
  (fun g x => ext (GalAbs.restrict_apply i g (val x))) continuous_of_discreteTopology
@[simp] lemma val_along (x:unitsRep K):
  val (along i x)=i (val x):=rfl
lemma along_includeBase (x:Additive Kˣ):
  along i (includeBase x)=includeBase
   ((MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)) x):=by
 apply ext
 rw [val_along,val_includeBase,val_includeBase,i.commutes,
  IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
 rfl
lemma along_injective:Injective (along i):=
 fun _ _ h => ext (i.injective (congrArg val h))
instance [Algebra.IsAlgebraic K L]:IsIso (along i):=by
 refine (along i).isIso_of_bijective_discrete ⟨along_injective i,fun y => ?_⟩
 obtain ⟨x,hx⟩:=GalAbs.lift_surjective i (val y)
 have h0:x≠0:=by
  rintro rfl
  exact val_ne_zero y (hx.symm.trans (map_zero _))
 exact ⟨mk x h0,ext hx⟩
end unitsRep
variable (n:ℕ)
def muMap {A B:Type} [Field A] [Field B] (j:A →+* B):
  rootsOfUnity n A →* rootsOfUnity n B:=
 ((Units.map j.toMonoidHom).domRestrict (rootsOfUnity n A)).codRestrict _ (fun x =>
  show Units.map j.toMonoidHom x.val^n=1 by
   rw [← map_pow,show x.val^n=1 from x.property,map_one])
def muRep:CRep ℤ (GalAbs K):=
 CRep.discrete (W:=Additive (rootsOfUnity n (AlgebraicClosure K))) {
  toFun g:=
   (MonoidHom.toAdditive (muMap n g.toAlgHom.toRingHom)).toIntLinearMap
  map_one':=LinearMap.ext fun _ => Subtype.ext (Units.ext rfl)
  map_mul' _ _:=LinearMap.ext fun _ => Subtype.ext (Units.ext rfl)
 } fun x => (eventually_gal_fixed K x.toMul.val.val).mono fun _ hx =>
  Subtype.ext (Units.ext hx)
namespace muRep
instance:DiscreteTopology (muRep K n):=⟨rfl⟩
def equiv:muRep K n ≃+ Additive (rootsOfUnity n (AlgebraicClosure K)):=
 AddEquiv.refl _
def toUnits:muRep K n ⟶ unitsRep K:=
 CRep.Hom.ofAdd
  (((unitsRep.equiv).symm.toAddMonoidHom.comp
   (MonoidHom.toAdditive (rootsOfUnity n (AlgebraicClosure K)).subtype)).comp
    (equiv K n).toAddMonoidHom)
  (fun _ _ => rfl) continuous_of_discreteTopology
lemma toUnits_injective:Injective (toUnits K n):=fun _ _ => Subtype.ext
instance [NeZero n]:Finite (muRep K n):=
 inferInstanceAs (Finite (Additive (rootsOfUnity n (AlgebraicClosure K))))
instance [NeZero n]:IsAddCyclic (muRep K n):=
 inferInstanceAs (IsAddCyclic (Additive (rootsOfUnity n (AlgebraicClosure K))))
lemma card [CharZero K] [NeZero n]:Nat.card (muRep K n)=n:=
 (Nat.card_congr ((equiv K n).toEquiv.trans Additive.toMul)).trans
  (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)
lemma killedBy:KilledBy n (muRep K n):=
 fun x => Subtype.ext ((equiv K n x).toMul.property)
variable {K n}
def val (x:muRep K n):AlgebraicClosure K:=
 unitsRep.val (toUnits K n x)
lemma val_injective:Injective (val (K:=K) (n:=n)):=
 unitsRep.val_injective.comp (toUnits_injective K n)
lemma ext {x y:muRep K n} (h:val x=val y):x=y:=val_injective h
def mk [NeZero n] (x:AlgebraicClosure K) (hx:x^n=1):muRep K n:=
 (equiv K n).symm (Additive.ofMul (rootsOfUnity.mkOfPowEq x hx))
@[simp] lemma val_mk [NeZero n] (x:AlgebraicClosure K) (hx:x^n=1):
  val (mk x hx)=x:=rfl
@[simp] lemma val_toUnits (x:muRep K n):unitsRep.val (toUnits K n x)=val x:=rfl
@[simp] lemma val_zero:val (0:muRep K n)=1:=rfl
@[simp] lemma val_add (x y:muRep K n):val (x+y)=val x*val y:=rfl
@[simp] lemma val_neg (x:muRep K n):val (-x)=(val x)⁻¹:=
 unitsRep.val_neg (toUnits K n x)
@[simp] lemma val_sub (x y:muRep K n):val (x-y)=val x/val y:=
 unitsRep.val_sub (toUnits K n x) (toUnits K n y)
@[simp] lemma val_nsmul (x:muRep K n) (m:ℕ):val (m•x)=val x^m:=
 unitsRep.val_nsmul (toUnits K n x) m
@[simp] lemma val_ne_zero (x:muRep K n):val x≠0:=unitsRep.val_ne_zero _
lemma pow_val (x:muRep K n):val x^n=1:=by
 rw [← val_nsmul,killedBy,val_zero]
@[simp] lemma val_ρ (g:GalAbs K) (x:muRep K n):
  val ((muRep K n).ρ g x)=g (val x):=rfl
variable (n)
def map (j:AlgebraicClosure K →+* AlgebraicClosure L):
  muRep K n →+ muRep L n:=
 (equiv L n).symm.toAddMonoidHom.comp
  ((MonoidHom.toAdditive (muMap n j)).comp (equiv K n).toAddMonoidHom)
@[simp] lemma val_map (j:AlgebraicClosure K →+* AlgebraicClosure L) (x:muRep K n):
  val (map n j x)=j (val x):=rfl
lemma map_injective (j:AlgebraicClosure K →+* AlgebraicClosure L):
  Injective (map n j):=
 fun _ _ h => ext (j.injective (congrArg val h))
lemma map_bijective [NeZero n] [CharZero K] [CharZero L]
  (j:AlgebraicClosure K →+* AlgebraicClosure L):
  Bijective (map n j):=
 (Nat.bijective_iff_injective_and_card _).mpr
  ⟨map_injective n j,(card K n).trans (card L n).symm⟩
section Along
variable [Algebra K L] (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
def along:(muRep K n).res (GalAbs.restrict i) ⟶ muRep L n:=
 CRep.Hom.ofAdd (map n i.toRingHom)
  (fun g x => ext (GalAbs.restrict_apply i g (val x))) continuous_of_discreteTopology
@[simp] lemma val_along (x:muRep K n):
  val (along n i x)=i (val x):=rfl
instance [NeZero n] [CharZero K] [CharZero L]:IsIso (along n i):=
 (along n i).isIso_of_bijective_discrete (map_bijective n i.toRingHom)
lemma along_toUnits:along n i ≫ toUnits L n =
  (toUnits K n).res _ ≫ unitsRep.along i:=rfl
end Along
variable (K) {m n:ℕ}
lemma roots_le (h:m∣n):
  rootsOfUnity m (AlgebraicClosure K)≤rootsOfUnity n (AlgebraicClosure K):=by
 rintro x (hx:x^m=1)
 obtain ⟨k,rfl⟩:=h
 show x^(m*k)=1
 rw [pow_mul,hx,one_pow]
def inclusionAdd (h:m∣n):muRep K m →+ muRep K n:=
 (MonoidHom.toAdditive (Subgroup.inclusion (roots_le K h)):_)
private lemma val_def (x:muRep K n):
  val x=(equiv K n x).toMul.val.val:=rfl
lemma val_inclusionAdd (h:m∣n) (x:muRep K m):
  val (inclusionAdd K h x)=val x:=by
 have H:(equiv K n (inclusionAdd K h x)).toMul =
   Subgroup.inclusion (roots_le K h) (equiv K m x).toMul:=rfl
 exact (val_def ..).trans ((congrArg Units.val
  ((congrArg Subtype.val H).trans (Subgroup.coe_inclusion ..))).trans (val_def ..).symm)
def inclusion (h:m∣n):muRep K m ⟶ muRep K n:=
 CRep.Hom.ofAdd (inclusionAdd K h)
  (fun _ _ => ext (by rw [val_inclusionAdd,val_ρ,val_ρ,val_inclusionAdd]))
  continuous_of_discreteTopology
@[simp] lemma val_inclusion (h:m∣n) (x:muRep K m):
  val (inclusion K h x)=val x:=val_inclusionAdd K h x
variable (n)
lemma strictSES [NeZero n]:
  CRep.StrictSES (toUnits K n) (n•𝟙 (unitsRep K)):=by
 apply CRep.StrictSES.of_discrete (toUnits_injective ..)
 · intro y
   show n•y=0 ↔ _
   constructor
   · intro h
     exact ⟨mk (unitsRep.val y) (by rw [← unitsRep.val_nsmul,h,unitsRep.val_zero]),
      unitsRep.ext rfl⟩
   · rintro ⟨x,rfl⟩
     exact unitsRep.ext (by rw [unitsRep.val_nsmul,val_toUnits,pow_val,unitsRep.val_zero])
 · intro y
   obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (unitsRep.val y) (NeZero.pos n)
   have hx0:x≠0:=by
    rintro rfl
    exact unitsRep.val_ne_zero y (hx.symm.trans (zero_pow (NeZero.ne n)))
   exact ⟨unitsRep.mk x hx0,unitsRep.ext ((unitsRep.val_nsmul _ n).trans hx)⟩
end muRep
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory Function Topology CRep
variable (K:Type) [Field K]
namespace unitsRep
variable {K}
private lemma exists_sum {E L:Type} [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Fintype (E →ₐ[K] L)] (w:(E →ₐ[K] L) → L) (j:E →ₐ[K] L) (h:w j≠0):
  ∃ x:E,(∑ i,w i*i x)≠0:=by
 by_contra! h'
 have h0 : ∑ i,w i•i.toLinearMap=0:=LinearMap.ext fun x => by
  rw [LinearMap.sum_apply]
  exact h' x
 exact h (Fintype.linearIndependent_iff.mp
  (linearIndependent_algHom_toLinearMap K E L) w h0 j)
lemma hilbert90 (z:(unitsRep K).Z1):
  ∃ x,(unitsRep K).coboundary x=z:=by
 have hz:{g | z g=0}∈𝓝 1:=
  ((isOpen_discrete ({0}:Set (unitsRep K))).preimage z.continuous).mem_nhds z.one
 obtain ⟨E,hE,h⟩:=(krullTopology_mem_nhds_one_iff _ _ _).mp hz
 have z_eq (g g':GalAbs K) (he : ∀ x:E,g x=g' x):z g=z g':=by
  have k:z (g⁻¹*g')=0:=h <| (E.mem_fixingSubgroup_iff _).mpr fun x hx => by
   rw [AlgEquiv.mul_apply]
   rw [show g' x=g x from (he ⟨x,hx⟩).symm]
   exact g.symm_apply_apply _
  simpa [k] using (z.mul g (g⁻¹*g')).symm
 let:=Fintype.ofFinite (E →ₐ[K] AlgebraicClosure K)
 let rep (i:E →ₐ[K] AlgebraicClosure K):GalAbs K:=
  AlgEquiv.ofBijective (i.liftNormal _) (AlgHom.normal_bijective _ _ _ _)
 have hr (i:E →ₐ[K] AlgebraicClosure K) (x:E):rep i x=i x:=
  i.liftNormal_commutes (AlgebraicClosure K) x
 let w i:=val (z (rep i))
 let perm (g:GalAbs K):Equiv.Perm (E →ₐ[K] AlgebraicClosure K):={
  toFun:=g.toAlgHom.comp
  invFun:=g.symm.toAlgHom.comp
  left_inv _:=AlgHom.ext fun _ => g.symm_apply_apply _
  right_inv _:=AlgHom.ext fun _ => g.apply_symm_apply _
 }
 have hw (g:GalAbs K) i:w (perm g i)=val (z g)*g (w i):=by
  change val (z (rep _))=_
  rw [z_eq _ (g*rep i) (by intro x; rw [hr,AlgEquiv.mul_apply,hr]; rfl),z.mul]
  rfl
 let f (x:E) := ∑ i,w i*i x
 have hf : ∃ x,f x≠0:=exists_sum w E.val (val_ne_zero _)
 obtain ⟨x,hx⟩:=hf
 let y:=mk (f x) hx
 refine ⟨-y,Z1.ext fun g => ?_⟩
 rw [coboundary_apply,map_neg,neg_sub_neg,sub_eq_iff_eq_add]
 apply ext
 show (∑ i,w i*i x)=val (z g)*g (∑ i,w i*i x)
 rw [map_sum,Finset.mul_sum]
 refine (Equiv.sum_comp (perm g) (fun i => w i*i x)).symm.trans ?_
 apply Finset.sum_congr rfl
 intro i _
 rw [map_mul,hw,mul_assoc]
 rfl
instance:Subsingleton (unitsRep K).H1:=by
 have h (c:(unitsRep K).H1):c=0:=by
  cases c using H1.induction_on with | mk z => exact (H1.mk_eq_zero_iff _).mpr (hilbert90 z)
 exact ⟨fun x y => (h x).trans (h y).symm⟩
def baseInv (K:Type) [Field K]:Additive Kˣ →+ (unitsRep K).invariants:=
 includeBase.codRestrict _ fixed_includeBase
lemma baseInv_injective:Injective (baseInv K):=
 fun _ _ h => includeBase_injective (congrArg Subtype.val h)
lemma baseInv_surjective [PerfectField K]:Surjective (baseInv K):=by
 intro y
 obtain ⟨x,hx⟩:=(mem_range_includeBase y.val).mpr y.property
 exact ⟨x,Subtype.ext hx⟩
end unitsRep
namespace muRep
variable (n:ℕ) [NeZero n]
variable {K n}
variable {L:Type} [Field L]
variable {G:Type} [Group G] [TopologicalSpace G]
end muRep
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.Common
open Function
abbrev QModZ:=AddCircle (1:ℚ)
namespace QModZ
abbrev Dual (A:Type*) [AddCommGroup A]:=A →+ QModZ
def torsion (n:ℕ):AddSubgroup QModZ:=(n•AddMonoidHom.id _).ker
variable {n:ℕ}
lemma mem_torsion {x:QModZ}:x∈torsion n ↔ n•x=0:=Iff.rfl
abbrev generator (n:ℕ):QModZ:=((1/(n:ℚ):ℚ):AddCircle (1:ℚ))
lemma order_generator [NeZero n]:addOrderOf (generator n)=n:=
 AddCircle.addOrderOf_period_div (NeZero.pos n)
lemma torsion_eq [NeZero n]:torsion n=AddSubgroup.zmultiples (generator n):=by
 apply le_antisymm
 · intro x hx
   obtain ⟨m,-,hm⟩:=
    (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp (mem_torsion.mp hx)
   rw [AddCircle.natCast_div_mul_eq_nsmul] at hm
   exact ⟨m,(natCast_zsmul _ _).trans hm⟩
 · rw [AddSubgroup.zmultiples_le,mem_torsion, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    order_generator]
lemma card_torsion (n:ℕ) [NeZero n]:Nat.card (torsion n)=n:=by
 rw [torsion_eq,Nat.card_zmultiples,order_generator]
instance [NeZero n]:Finite (torsion n):=
 Nat.finite_of_card_ne_zero (by rw [card_torsion]; exact NeZero.ne n)
instance [NeZero n]:IsAddCyclic (torsion n):=by
 rw [torsion_eq]
 infer_instance
variable {A B C:Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
abbrev dual (f:A →+ B):Dual B →+ Dual A:=f.compHom'
@[simp]
lemma dual_apply (f:A →+ B) (χ:Dual B) (a:A):dual f χ a=χ (f a):=rfl
lemma eq_zero {a:A} (h : ∀ χ:Dual A,χ a=0):a=0:=
 CharacterModule.eq_zero_of_character_apply h
lemma dual_surjective (f:A →+ B) (hf:Injective f):Surjective (dual f):=
 (Module.Baer.of_divisible _).extension_property_addMonoidHom f hf
lemma dual_injective (f:A →+ B) (hf:Surjective f):Injective (dual f):=by
 intro χ ψ h
 ext b
 obtain ⟨a,rfl⟩:=hf b
 exact DFunLike.congr_fun h a
lemma factor (f:A →+ B) (χ:Dual A) (h:f.ker≤χ.ker) : ∃ ψ,dual f ψ=χ:=by
 have h':f.rangeRestrict.ker≤χ.ker:=fun a ha => h (Subtype.ext_iff.mp ha)
 obtain ⟨ψ,hψ⟩:=dual_surjective _ f.range.subtype_injective
  (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ,h'⟩)
 refine ⟨ψ,DFunLike.ext _ _ fun a => (DFunLike.congr_fun hψ (f.rangeRestrict a)).trans ?_⟩
 simp
lemma dual_exact (f:A →+ B) (g:B →+ C) (h:Exact f g):
  Exact (dual g) (dual f):=by
 intro χ
 constructor
 · intro hx
   refine factor _ _ ?_
   intro b hb
   obtain ⟨a,rfl⟩:=(h b).mp hb
   exact DFunLike.congr_fun hx a
 · rintro ⟨ψ,rfl⟩
   ext a
   simp [(h _).mpr ⟨a,rfl⟩]
private lemma card_exact (f:A →+ B) (g:B →+ C)
  (hf:Injective f) (h:Exact f g) (hg:Surjective g):
  Nat.card B=Nat.card A*Nat.card C:=by
 rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
  Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
  h.addMonoidHom_ker_eq, ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv,mul_comm]
variable (A) [Finite A]
private lemma card_dual_cyclic [IsAddCyclic A]:Nat.card (Dual A)=Nat.card A:=by
 obtain ⟨x,hx⟩:=IsAddCyclic.exists_generator (α:=A)
 let f:=fun χ:Dual A => (⟨χ x,mem_torsion.mpr (by
  rw [← map_nsmul,KilledBy.card,map_zero])⟩:torsion (Nat.card A))
 have hf:Bijective f:=by
  have hx':=addOrderOf_eq_card_of_forall_mem_zmultiples hx
  constructor
  · intro χ ψ h
    exact (AddMonoidHom.eq_iff_eq_on_generator hx χ ψ).mpr (Subtype.ext_iff.mp h)
  · rintro ⟨y,hy⟩
    have hy':addOrderOf y∣addOrderOf x:=
     addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [hx']; exact mem_torsion.mp hy)
    exact ⟨addMonoidHomOfForallMemZMultiples hx hy',
     Subtype.ext (addMonoidHomOfForallMemZMultiples_apply_gen hx hy')⟩
 rw [Nat.card_congr (Equiv.ofBijective f hf),card_torsion]
lemma card_dual:Nat.card (Dual A)=Nat.card A:=by
 induction k:Nat.card A using Nat.strong_induction_on generalizing A with
 | ind k ih =>
   subst k
   cases subsingleton_or_nontrivial A
   · simp
   obtain ⟨x,hx⟩:=exists_ne (0:A)
   let U:=AddSubgroup.zmultiples x
   have hm:1<Nat.card U:=by
    rw [AddSubgroup.one_lt_card_iff_ne_bot]
    intro he
    have:x∈U:=AddSubgroup.mem_zmultiples _
    rw [he] at this
    exact hx this
   let q:=QuotientAddGroup.mk' U
   have h:Exact U.subtype q:=by
    intro a
    rw [show q a=0 ↔ a∈U from QuotientAddGroup.eq_zero_iff _]
    exact ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,by rintro ⟨⟨_,ha⟩,rfl⟩; exact ha⟩
   have hu:=U.card_eq_card_quotient_mul_card_addSubgroup
   have hlt:Nat.card (A ⧸ U)<Nat.card A:=
    (lt_mul_of_one_lt_right Nat.card_pos hm).trans_eq hu.symm
   rw [card_exact (dual q) _ (dual_injective q (QuotientAddGroup.mk'_surjective _))
    (dual_exact _ _ h) (dual_surjective _ U.subtype_injective),
    card_dual_cyclic U,ih _ hlt _ rfl, ← hu]
instance:Finite (Dual A):=
 Nat.finite_of_card_ne_zero (by rw [card_dual]; exact Nat.card_pos.ne')
end QModZ
structure CyclicOf (n:ℕ) (A:Type*) [AddCommGroup A]:Prop where
 ne_zero:n≠0
 cyclic:IsAddCyclic A
 card:Nat.card A=n
namespace CyclicOf
variable {n:ℕ} {A B Y:Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
  (h:CyclicOf n Y)
include h
def equiv:Y ≃+ QModZ.torsion n:=by
 have:=h.cyclic
 haveI:=NeZero.mk h.ne_zero
 exact addEquivOfAddCyclicCardEq (h.card.trans (QModZ.card_torsion n).symm)
def embed:Y →+ QModZ:=(QModZ.torsion n).subtype.comp h.equiv.toAddMonoidHom
end CyclicOf
end CurveBSD.BSD.Common
section
open Filter
namespace CurveBSD
open MeasureTheory Filter Set Topology
namespace BSD.Common.Herbrand
variable {G:Type*} [Group G]
structure IsUpper (U:ℝ → Subgroup G):Prop where
 anti:Antitone U
 nonpos {r}:r≤0 → U r=U 0
 locally_left (r:ℝ) : ∃ t<r, ∀ s∈Ioc t r,U s=U r
 eventually_bot : ∀ᶠ r in atTop,U r=⊥
def breakBound (U:ℝ → Subgroup G):=sSup (insert (0:ℝ) {r | U r≠⊥})
namespace IsUpper
variable {U:ℝ → Subgroup G}
private lemma bdd (h:IsUpper U):BddAbove (insert (0:ℝ) {r | U r≠⊥}):=by
 obtain ⟨r,hr⟩:=eventually_atTop.mp h.eventually_bot
 exact bddAbove_insert.mpr ⟨r,fun x hx => le_of_not_gt fun h => hx (hr _ h.le)⟩
lemma zero_le_breakBound (h:IsUpper U):0≤breakBound U:=
 le_csSup h.bdd (mem_insert ..)
lemma eq_bot_of_lt (h:IsUpper U) {r:ℝ} (hr:breakBound U<r):U r=⊥:=by
 by_contra hn
 exact hr.not_ge (le_csSup h.bdd (Or.inr hn))
lemma map (h:IsUpper U) {H:Type*} [Group H] (φ:G →* H):
  IsUpper (fun r => (U r).map φ) where
 anti _ _ hrs:=Subgroup.map_mono (h.anti hrs)
 nonpos hr:=by rw [h.nonpos hr]
 locally_left r:=by
  obtain ⟨t,ht,ht'⟩:=h.locally_left r
  exact ⟨t,ht,fun s hs => by rw [ht' s hs]⟩
 eventually_bot:=by
  filter_upwards [h.eventually_bot] with r hr
  rw [hr,Subgroup.map_bot]
variable [Finite G]
def simpleFunc (h:IsUpper U):SimpleFunc ℝ (Subgroup G):=
 ⟨U,fun _ => OrdConnected.measurableSet ⟨fun _ ha _ hb _ hx =>
  ((h.anti hx.1).trans ha.le).antisymm (hb.ge.trans (h.anti hx.2))⟩,toFinite _⟩
lemma measurable (h:IsUpper U) {X:Type*} [MeasurableSpace X] (f:Subgroup G → X):
  Measurable (fun r => f (U r)):=
 (h.simpleFunc.map f).measurable
variable {E:Type*} [NormedAddCommGroup E]
lemma integrableOn_Ioc (h:IsUpper U) (f:Subgroup G → E) (a b:ℝ):
  IntegrableOn (fun r => f (U r)) (Ioc a b):=by
 obtain ⟨C,hC⟩:=(finite_range (fun g => ‖f g‖)).bddAbove
 exact IntegrableOn.of_bound measure_Ioc_lt_top
  (h.simpleFunc.map f).stronglyMeasurable.aestronglyMeasurable C
  (.of_forall (fun r => hC ⟨U r,rfl⟩))
lemma integrableOn_Ioi (h:IsUpper U) (f:Subgroup G → E) (hf:f ⊥=0) (a:ℝ):
  IntegrableOn (fun r => f (U r)) (Ioi a):=by
 rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a (breakBound U))]
 apply (h.integrableOn_Ioc ..).union
 apply (integrableOn_congr_fun (g:=fun _ => 0) _ measurableSet_Ioi).mpr (by simp)
 intro r hr
 dsimp only
 rw [h.eq_bot_of_lt ((le_max_right ..).trans_lt hr),hf]
end IsUpper
structure IsLower (L:ℕ → Subgroup G):Prop where
 anti:Antitone L
 eventually_bot : ∀ᶠ i in atTop,L i=⊥
section
variable (L:ℕ → Subgroup G)
def psi (r:ℝ):=sInf {i | r≤phi L i}
def endpoint:ℕ → ℝ
 | 0 => -1
 | i+1 => phi L i
@[simp] lemma endpoint_zero:endpoint L 0 = -1:=rfl
@[simp] lemma endpoint_succ (i:ℕ):endpoint L (i+1)=phi L i:=rfl
lemma upper_eq (r:ℝ):upper L r=L (psi L r):=rfl
@[simp] lemma phi_zero:phi L 0=0:=by simp [phi]
lemma phi_succ (i:ℕ):phi L (i+1)=phi L i +
  (Nat.card (L (i+1)):ℝ)/Nat.card (L 0):=
 Finset.sum_range_succ _ _
variable [Finite G]
lemma endpoint_sub (i:ℕ):
  endpoint L (i+1)-endpoint L i=(Nat.card (L i):ℝ)/Nat.card (L 0):=by
 cases i <;> simp [phi_succ,NeZero.ne]
lemma strictMono_endpoint:StrictMono (endpoint L):=
 strictMono_nat_of_lt_succ fun i => by
  rw [← sub_pos,endpoint_sub]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
lemma strictMono_phi:StrictMono (phi L):=
 fun _ _ hij => strictMono_endpoint L (Nat.succ_lt_succ hij)
lemma exists_ge_phi (r:ℝ) : ∃ i,r≤phi L i:=by
 obtain ⟨i,hi⟩:=exists_nat_gt (r*Nat.card (L 0))
 have h0:(0:ℝ)<Nat.card (L 0):=Nat.cast_pos.mpr Nat.card_pos
 refine ⟨i,le_trans ((le_div_iff₀ h0).mpr hi.le) ?_⟩
 rw [phi, ← Finset.sum_div]
 apply div_le_div_of_nonneg_right _ h0.le
 simpa using Finset.sum_le_sum (s:=Finset.range i) (fun j _ =>
  show (1:ℝ)≤Nat.card (L (j+1)) from Nat.one_le_cast.mpr Nat.card_pos)
lemma gc:GaloisConnection (psi L) (phi L):=by
 intro r i
 constructor
 · intro h
   apply le_trans _ ((strictMono_phi L).monotone h)
   exact Nat.sInf_mem (show {j | r≤phi L j}.Nonempty from exists_ge_phi L r)
 · intro h
   exact Nat.sInf_le (show i∈{j | r≤phi L j} from h)
@[simp] lemma psi_phi (i:ℕ):psi L (phi L i)=i:=by
 refine ((gc L).l_u_le _).antisymm ?_
 exact (strictMono_phi L).le_iff_le.mp ((gc L).le_u_l _)
lemma psi_eq_zero {r:ℝ}:psi L r=0 ↔ r≤0:=by
 simpa using gc L r 0
lemma tendsto_psi:Tendsto (psi L) atTop atTop:=
 (gc L).monotone_l.tendsto_atTop_atTop fun i => ⟨_,(psi_phi L i).ge⟩
lemma psi_eq_succ {r:ℝ} {i:ℕ}:
  psi L r=i+1 ↔ phi L i<r∧r≤phi L (i+1):=by
 rw [← not_le, ← gc L _ _, ← gc L _ _]
 omega
lemma upper_nonpos {r:ℝ} (hr:r≤0):upper L r=L 0:=by
 rw [upper_eq,(psi_eq_zero L).mpr hr]
lemma upper_of_mem {r:ℝ} {i:ℕ} (hr:r∈Ioc (endpoint L i) (endpoint L (i+1))):
  upper L r=L i:=by
 cases i with
 | zero => apply upper_nonpos; simpa using hr.2
 | succ i => rw [upper_eq,(psi_eq_succ L).mpr hr]
variable {L}
lemma IsLower.isUpper (h:IsLower L):IsUpper (upper L) where
 anti _ _ hrs:=h.anti ((gc L).monotone_l hrs)
 nonpos hr:=by rw [upper_nonpos L hr,upper_nonpos L le_rfl]
 locally_left r:=by
  simp only [upper_eq]
  cases he:psi L r with
  | zero =>
    obtain ⟨t,ht⟩:=exists_lt r
    exact ⟨t,ht,fun _ hs => congrArg L ((psi_eq_zero L).mpr
     (hs.2.trans ((psi_eq_zero L).mp he)))⟩
  | succ i =>
    obtain ⟨ha,hb⟩:=(psi_eq_succ L).mp he
    exact ⟨_,ha,fun _ hs => congrArg L ((psi_eq_succ L).mpr ⟨hs.1,hs.2.trans hb⟩)⟩
 eventually_bot:=(tendsto_psi L).eventually h.eventually_bot
end
lemma IsLower.integral [Finite G] {L:ℕ → Subgroup G} (h:IsLower L)
  {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f:Subgroup G → E) (hf:f ⊥=0):
  ∫ r in Ioi (-1:ℝ),f (upper L r) =
   ∑' i,((Nat.card (L i):ℝ)/Nat.card (L 0))•f (L i):=by
 let s i:=Ioc (endpoint L i) (endpoint L (i+1))
 have mem (r:ℝ) (i):r∈s i ↔ -1<r∧psi L r=i:=by
  cases i with
  | zero => simp [s,psi_eq_zero]
  | succ i =>
    have hp : -1≤phi L i:=(strictMono_endpoint L (Nat.zero_lt_succ _)).le
    simpa [s,psi_eq_succ] using (fun hr:phi L i<r =>
     fun _:r≤phi L (i+1) => hp.trans_lt hr)
 have e:Ioi (-1:ℝ) = ⋃ i,s i:=by ext; simp [mem]
 rw [e,integral_iUnion (fun _ => measurableSet_Ioc)]
 · refine tsum_congr (fun i => ?_)
   rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => f (L i))
      (fun r hr => congrArg f (upper_of_mem L hr)),
     setIntegral_const,Real.volume_real_Ioc,max_eq_left,endpoint_sub]
   exact sub_nonneg.mpr (strictMono_endpoint L (Nat.lt_succ_self i)).le
 · intro i j hij
   exact disjoint_left.mpr fun _ hi hj =>
    hij (((mem _ _).mp hi).2.symm.trans ((mem _ _).mp hj).2)
 · rw [← e]; exact h.isUpper.integrableOn_Ioi _ hf _
lemma map_upper {H:Type*} [Group H]
  (L:ℕ → Subgroup G) (M:ℕ → Subgroup H)
  (φ:G →* H) (hinj:Function.Injective φ)
  (hm : ∀ i,(L i).map φ=M i) (r:ℝ):
  (upper L r).map φ=upper M r:=by
 have hc (i):Nat.card (L i)=Nat.card (M i):=by
  rw [← hm]
  exact Nat.card_congr ((L i).equivMapOfInjective φ hinj).toEquiv
 have he:psi L r=psi M r:=by simp_rw [psi,phi,hc]
 rw [upper_eq,upper_eq,hm,he]
end BSD.Common.Herbrand
end CurveBSD
end
section
open Filter
namespace CurveBSD
open MeasureTheory Filter Set
open NumberField
open BSD.Common.Herbrand
namespace BSD.Common.Herbrand
lemma isLower_inertia {R G:Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R]
  [Group G] [Finite G] [MulAction G R] (I:Ideal R) (hI:I≠⊤)
  (hf : ∀ g:G,(∀ x:R,g•x=x) → g=1):
  IsLower (fun i => (I^(i+1)).inertia G):=by
 let L (i:ℕ):=(I^(i+1)).inertia G
 have ha:Antitone L:=
  fun _ _ hij _ hx y => Ideal.pow_le_pow_right (Nat.succ_le_succ hij) (hx y)
 have hb : ∀ᶠ i in atTop, ∀ g∈L i,g=1:=by
  rw [eventually_all]
  intro g
  by_cases h : ∀ i,g∈L i
  · suffices g=1 from .of_forall fun _ _ => this
    apply hf
    intro x
    rw [← sub_eq_zero, ← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI]
    rw [Ideal.mem_iInf]
    exact fun i => Ideal.pow_le_pow_right (Nat.le_succ i) (h i x)
  · obtain ⟨i,hi⟩:=not_forall.mp h
    filter_upwards [eventually_ge_atTop i] with j hj hg
    exact False.elim (hi (ha hj hg))
 exact ⟨ha,hb.mono fun i hi => bot_unique (fun g hg => Subgroup.mem_bot.mpr (hi g hg))⟩
end BSD.Common.Herbrand
namespace BSD.FPlace
variable {F:Type} [Field F] [NumberField F] [Places F]
variable (K:Type) [Field K] [NumberField K] [Algebra K F]
variable (w:FPlace F)
lemma isLower:IsLower (w.lower K):=by
 apply isLower_inertia _ Ideal.IsPrime.ne_top'
 intro g hg
 suffices (g:F →+* F)=RingHom.id F by
  ext x
  exact congrArg (fun f:F →+* F => f x) this
 exact IsFractionRing.ringHom_ext (A:=𝓞 F) (fun x => congrArg ((↑):𝓞 F → F) (hg x))
lemma isUpper:IsUpper (w.upper K):=
 (w.isLower K).isUpper
def breakBound:ℝ:=Common.Herbrand.breakBound (w.upper K)
lemma breakBound_nonneg:0≤w.breakBound K:=
 (w.isUpper K).zero_le_breakBound
lemma upper_eq_bot {r:ℝ} (hr:w.breakBound K<r):
  w.upper K r=⊥:=
 (w.isUpper K).eq_bot_of_lt hr
lemma antitone_lower:Antitone (w.lower K):=
 (w.isLower K).anti
lemma antitone_upper:Antitone (w.upper K):=
 (w.isUpper K).anti
omit [NumberField K] in
lemma mem_lower (g:Gal(F/K)) (i:ℕ):
  g∈w.lower K i ↔ ∀ x:𝓞 F,g•x-x∈w.asIdeal^(i+1):=Iff.rfl
omit [NumberField K] in
lemma lower_zero_eq:w.lower K 0=w.asIdeal.inertia _:=by simp [lower]
lemma upper_nonpos_eq {r:ℝ} (hr:r≤0):
  w.upper K r=w.lower K 0:=
 upper_nonpos _ hr
lemma upper_le_lower_zero (r:ℝ):w.upper K r≤w.lower K 0:=
 w.antitone_lower K (Nat.zero_le _)
end BSD.FPlace
end CurveBSD
end
end
namespace CurveBSD.BSD.FPlace
variable (K:Type) [Field K] [NumberField K]
  {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L] (w:FPlace L)
omit [NumberField K] in
lemma lower_zero:w.lower K 0=w.inertiaOver K:=lower_zero_eq ..
lemma upper_nonpos {r:ℝ} (hr:r≤0):
  w.upper K r=w.inertiaOver K:=
 (upper_nonpos_eq K w hr).trans (w.lower_zero K)
lemma upper_le (r:ℝ):w.upper K r≤w.inertiaOver K:=by
 rw [← lower_zero]
 exact upper_le_lower_zero ..
variable {K}
open NumberField
open scoped Pointwise
section
omit [NumberField K]
lemma lower_smul (σ:Gal(L/K)) (i:ℕ):
  (σ•w).lower K i=(w.lower K i).map (MulAut.conj σ).toMonoidHom:=by
 ext g
 obtain ⟨g,rfl⟩:=(MulAut.conj σ).surjective g
 have hI:(σ•w.asIdeal)^(i+1)=σ•(w.asIdeal^(i+1)):=by
  simp [Ideal.pointwise_smul_def]
 change (MulAut.conj σ).toMonoidHom g∈_ ↔ (MulAut.conj σ).toMonoidHom g∈_
 rw [Subgroup.mem_map_iff_mem (by exact (MulAut.conj σ).injective),mem_lower,mem_lower]
 conv_lhs =>
  rw [(MulAction.toPerm σ).surjective.forall]
 refine forall_congr' fun x => ?_
 change (σ*g*σ⁻¹)•σ•x-σ•x∈_ ↔ _
 rw [mul_smul,inv_smul_smul,mul_smul, ← smul_sub,asIdeal_smul,hI,
  Ideal.smul_mem_pointwise_smul_iff]
lemma upper_smul (σ:Gal(L/K)) (r:ℝ):
  (σ•w).upper K r=(w.upper K r).map (MulAut.conj σ).toMonoidHom:=by
 have hi (i):Nat.card ((σ•w).lower K i)=Nat.card (w.lower K i):=by
  rw [lower_smul,Subgroup.card_map_of_injective (by exact (MulAut.conj σ).injective)]
 simp only [upper,Common.Herbrand.upper,Common.Herbrand.phi,hi]
 rw [lower_smul]
lemma inertiaOver_smul (σ:Gal(L/K)):
  (σ•w).inertiaOver K=(w.inertiaOver K).map (MulAut.conj σ).toMonoidHom:=by
 simpa only [lower_zero] using w.lower_smul σ 0
lemma card_inertiaOver_smul (σ:Gal(L/K)):
  Nat.card ((σ•w).inertiaOver K)=Nat.card (w.inertiaOver K):=by
 rw [inertiaOver_smul,Subgroup.card_map_of_injective (by exact (MulAut.conj σ).injective)]
lemma card_upper_smul (σ:Gal(L/K)) (r:ℝ):
  Nat.card ((σ•w).upper K r)=Nat.card (w.upper K r):=by
 rw [upper_smul,Subgroup.card_map_of_injective (by exact (MulAut.conj σ).injective)]
end
variable [IsGalois K L]
lemma mem_frobCoset_of_isArithFrobAt {σ:Gal(L/K)}
  (h:IsArithFrobAt (𝓞 K) σ w.asIdeal):
  σ∈w.frobCoset K 1:=by
 have h':=IsArithFrobAt.mul_inv_mem_inertia h (w.frobOver_spec K)
 rw [mem_frobCoset,zpow_one]
 simpa [mul_assoc] using w.conj_inertiaOver K h'
  ((w.decompOver K).inv_mem (w.frobOver_mem K))
lemma frobCoset_eq_image
  {E:Type} [Field E] [NumberField E] [Places E] [Algebra K E] [IsGalois K E]
  (u:FPlace E) (φ:Gal(L/K) →* Gal(E/K))
  (hi:(w.inertiaOver K).map φ=u.inertiaOver K)
  (hf:φ (w.frobOver K)∈u.frobCoset K 1)
  (n:ℤ):
  u.frobCoset K n=φ '' w.frobCoset K n:=by
 have hn:φ (w.frobOver K ^ n)∈u.frobCoset K n:=by
  simpa using u.zpow_mem_frobCoset K hf n
 ext g
 rw [u.mem_frobCoset_iff K hn, ← hi]
 constructor
 · rintro ⟨x,hx,he⟩
   refine ⟨w.frobOver K ^ n*x,by simpa [mem_frobCoset] using hx, ?_⟩
   rw [map_mul,he,mul_inv_cancel_left]
 · rintro ⟨x,hx,rfl⟩
   exact ⟨_,(w.mem_frobCoset K).mp hx,by rw [map_mul,map_inv]⟩
lemma frobCoset_smul (σ:Gal(L/K)) (n:ℤ):
  (σ•w).frobCoset K n=(MulAut.conj σ) '' w.frobCoset K n:=by
 apply frobCoset_eq_image _ _ (MulAut.conj σ).toMonoidHom (w.inertiaOver_smul σ).symm
 apply mem_frobCoset_of_isArithFrobAt
 rw [asIdeal_smul]
 exact IsArithFrobAt.conj (w.frobOver_spec K) σ
variable (K)
private lemma generates_residue {k l:Type*} [Field k] [Finite k] [Field l] [Finite l]
  [Algebra k l] (g:Gal(l/k)) (h : ∀ x,g x=x^Nat.card k):
  orderOf g=Module.finrank k l∧Subgroup.zpowers g=⊤:=by
 let:=Fintype.ofFinite k
 have ho:orderOf g=Module.finrank k l:=by
  have he:g=FiniteField.frobeniusAlgEquivOfAlgebraic k l:=
   AlgEquiv.ext fun x => by
    rw [h,Nat.card_eq_fintype_card,FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  rw [he,FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
 refine ⟨ho,Subgroup.eq_top_of_card_eq _ ?_⟩
 refine le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective) ?_
 rw [Nat.card_zpowers,ho,Nat.card_eq_fintype_card]
 exact AlgEquiv.card_le
section
noncomputable local instance projection548L126p1:BsdAux.TypeOf (@Ideal.Quotient.field) := @Ideal.Quotient.field
private lemma residue_step:
  (∀ n:ℤ,1∈w.frobCoset K n ↔ (w.inertiaDeg K:ℤ)∣n) ∧
  (∀ g∈w.decompOver K, ∃ n:ℤ,g∈w.frobCoset K n):=by
 let P:=w.asIdeal.under (𝓞 K)
 have:P.IsMaximal:=Ideal.IsMaximal.under _ _
 have:Finite (𝓞 K ⧸ P):=
  Finite.of_injective _ Ideal.algebraMap_quotient_injective
 let f:w.decompOver K:=⟨_,w.frobOver_mem K⟩
 let φ:w.decompOver K →* Gal((𝓞 L ⧸ w.asIdeal)/(𝓞 K ⧸ P)):=
  Ideal.Quotient.stabilizerHom _ _ _
 have hk (g:w.decompOver K):
   (g:Gal(L/K))∈w.inertiaOver K ↔ φ g=1:=by
  change _ ↔ g∈(Ideal.Quotient.stabilizerHom w.asIdeal P Gal(L/K)).ker
  rw [Ideal.Quotient.ker_stabilizerHom]
  rfl
 obtain ⟨ho,hz⟩:=generates_residue (φ f) (by
  intro y
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
  exact AlgHom.IsArithFrobAt.mk_apply (w.frobOver_spec K) x)
 have he (g:w.decompOver K) (n:ℤ):
   (g:Gal(L/K))∈w.frobCoset K n ↔ φ f^n=φ g:=by
  exact (hk ((f^n)⁻¹*g)).trans (by rw [map_mul,map_inv,map_zpow,inv_mul_eq_one])
 constructor
 · intro n
   exact (he 1 n).trans (by
    rw [map_one, ← orderOf_dvd_iff_zpow_eq_one,ho,
     inertiaDeg,Ideal.inertiaDeg_eq_of_isMaximal P])
 · intro g hg
   have:φ ⟨g,hg⟩∈Subgroup.zpowers (φ f):=by rw [hz]; trivial
   obtain ⟨n,hn⟩:=this
   exact ⟨n,(he ⟨g,hg⟩ n).mpr hn⟩
end
lemma one_mem_frobCoset (n:ℤ):
  1∈w.frobCoset K n ↔ (w.inertiaDeg K:ℤ)∣n:=
 (w.residue_step K).1 n
end CurveBSD.BSD.FPlace
noncomputable section
section
universe v u
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD.SharedCat.FM
variable (C:Type u) [Category.{v} C] [Abelian C]
def CanPreserveLimits:Prop:=
 ∃ (T:Type (max u v)) (_:Ring T) (F:C ⥤ ModuleCat.{max u v} T),
  F.Full∧F.Faithful∧PreservesFiniteColimits F∧PreservesLimitsOfSize.{v,v} F
structure EmbeddingData where
 ringType:Type (max u v)
 [ring:Ring ringType]
 F:C ⥤ ModuleCat.{max u v} ringType
 full:F.Full
 faithful:F.Faithful
 leftExact:PreservesFiniteLimits F
 rightExact:PreservesFiniteColimits F
 better:CanPreserveLimits C → PreservesLimitsOfSize.{v,v} F
noncomputable def data:EmbeddingData C:=
 Classical.choice (by
  by_cases h:CanPreserveLimits C
  · obtain ⟨T,r,F,h₁,h₂,h₃,h₄⟩:=h
    exact ⟨⟨T,F,h₁,h₂,PreservesLimitsOfSize.preservesFiniteLimits F,
     h₃,fun _ => h₄⟩⟩
  · obtain ⟨T,r,F,h₁,h₂,h₃,h₄⟩:=Abelian.freyd_mitchell C
    exact ⟨⟨T,F,h₁,h₂,h₃,h₄,fun h' => (h h').elim⟩⟩)
def R:Type (max u v):=(data C).ringType
instance:Ring (R C):=(data C).ring
def embedding:C ⥤ ModuleCat.{max u v} (R C):=(data C).F
instance:(embedding C).Full:=(data C).full
instance:(embedding C).Faithful:=(data C).faithful
instance:PreservesFiniteLimits (embedding C):=(data C).leftExact
instance:PreservesFiniteColimits (embedding C):=(data C).rightExact
instance:(embedding C).Additive:=
 Functor.additive_of_preserves_binary_products _
variable {C} {X Y Z:C}
abbrev El (X:C):Type (max u v):=(embedding C).obj X
instance:AddCommGroup (El X):=((embedding C).obj X).isAddCommGroup
instance:Module (R C) (El X):=((embedding C).obj X).isModule
def ap (f:X ⟶ Y):El X →ₗ[R C] El Y:=
 ((embedding C).map f).hom
def ofEl (f:El X →ₗ[R C] El Y):X ⟶ Y:=
 (embedding C).preimage (ModuleCat.ofHom f)
lemma ap_injective:Function.Injective (ap (X:=X) (Y:=Y)):=
 fun _ _ h => (embedding C).map_injective (ModuleCat.hom_ext h)
lemma ap_ext {f g:X ⟶ Y} (h : ∀ x,ap f x=ap g x):f=g:=
 ap_injective (LinearMap.ext h)
@[simp] lemma ap_ofEl (f:El X →ₗ[R C] El Y):ap (ofEl f)=f:=by
 rw [ap,ofEl,Functor.map_preimage]
 rfl
@[simp] lemma ofEl_ap (f:X ⟶ Y):ofEl (ap f)=f:=
 ap_injective (ap_ofEl _)
@[simp] lemma ap_comp (f:X ⟶ Y) (g:Y ⟶ Z) (x:El X):
  ap (f ≫ g) x=ap g (ap f x):=by
 rw [ap,Functor.map_comp]
 rfl
@[simp] lemma ap_id (x:El X):ap (𝟙 X) x=x:=by
 rw [ap,(embedding C).map_id]
 rfl
@[simp] lemma ap_zero (x:El X):ap (0:X ⟶ Y) x=0:=by
 rw [ap,Functor.map_zero]
 rfl
@[simp] lemma ap_add (f g:X ⟶ Y) (x:El X):
  ap (f+g) x=ap f x+ap g x:=by
 rw [ap,Functor.map_add]
 rfl
@[simp] lemma ap_neg (f:X ⟶ Y) (x:El X):ap (-f) x = -ap f x:=by
 rw [ap,Functor.map_neg]
 rfl
@[simp] lemma ap_sub (f g:X ⟶ Y) (x:El X):
  ap (f-g) x=ap f x-ap g x:=by
 simp only [sub_eq_add_neg,ap_add,ap_neg]
@[simp] lemma ap_sum {ι:Type*} (s:Finset ι) (f:ι → (X ⟶ Y)) (x:El X):
  ap (∑ i∈s,f i) x = ∑ i∈s,ap (f i) x:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ hn ih => simp only [Finset.sum_insert hn,ap_add,ih]
lemma mono_iff_injective (f:X ⟶ Y):
  Mono f ↔ Function.Injective (ap f):=
 ((embedding C).mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective _)
lemma epi_iff_surjective (f:X ⟶ Y):
  Epi f ↔ Function.Surjective (ap f):=
 ((embedding C).epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective _)
lemma injective_ap (f:X ⟶ Y) [Mono f]:Function.Injective (ap f):=
 (mono_iff_injective f).mp inferInstance
lemma surjective_ap (f:X ⟶ Y) [Epi f]:Function.Surjective (ap f):=
 (epi_iff_surjective f).mp inferInstance
@[simp] lemma ap_hom_inv (e:X ≅ Y) (x:El X):
  ap e.inv (ap e.hom x)=x:=by
 rw [← ap_comp,e.hom_inv_id,ap_id]
@[simp] lemma ap_inv_hom (e:X ≅ Y) (y:El Y):
  ap e.hom (ap e.inv y)=y:=by
 rw [← ap_comp,e.inv_hom_id,ap_id]
@[simp] lemma ap_self_inv (f:X ⟶ Y) [IsIso f] (x:El X):
  ap (inv f) (ap f x)=x:=by
 rw [← ap_comp,IsIso.hom_inv_id,ap_id]
@[simp] lemma ap_inv_self (f:X ⟶ Y) [IsIso f] (y:El Y):
  ap f (ap (inv f) y)=y:=by
 rw [← ap_comp,IsIso.inv_hom_id,ap_id]
def elEquiv (e:X ≅ Y):El X ≃ₗ[R C] El Y where
 __:=ap e.hom
 invFun:=ap e.inv
 left_inv:=ap_hom_inv e
 right_inv:=ap_inv_hom e
@[simp] lemma elEquiv_apply (e:X ≅ Y) (x:El X):
  elEquiv e x=ap e.hom x:=rfl
@[simp] lemma elEquiv_symm_apply (e:X ≅ Y) (y:El Y):
  (elEquiv e).symm y=ap e.inv y:=rfl
def isoOfEl (e:El X ≃ₗ[R C] El Y):X ≅ Y where
 hom:=ofEl e.toLinearMap
 inv:=ofEl e.symm.toLinearMap
 hom_inv_id:=by apply ap_ext; simp
 inv_hom_id:=by apply ap_ext; simp
@[simp] lemma ap_isoOfEl_hom (e:El X ≃ₗ[R C] El Y) (x:El X):
  ap (isoOfEl e).hom x=e x:=by simp [isoOfEl]
@[simp] lemma ap_isoOfEl_inv (e:El X ≃ₗ[R C] El Y) (y:El Y):
  ap (isoOfEl e).inv y=e.symm y:=by simp [isoOfEl]
end BSD.SharedCat.FM
end CurveBSD
end
section
universe v u
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C]
 {ι:Type} {X Y:ι → C} {T:C}
noncomputable local instance projection2551L25p1:BsdAux.TypeOf (@Abelian.hasFiniteBiproducts) := @Abelian.hasFiniteBiproducts
lemma sum_el [Fintype ι] (x:El (⨁ X)):
  ∑ i,ap (biproduct.ι X i) (ap (biproduct.π X i) x)=x:=by
 simp only [← ap_comp, ← ap_sum,biproduct.total,ap_id]
section
variable [Finite ι]
@[simp]
lemma ap_π_ι_self (i:ι) (x:El (X i)):
  ap (biproduct.π X i) (ap (biproduct.ι X i) x)=x:=by
 rw [← ap_comp,biproduct.ι_π_self,ap_id]
@[simp]
lemma ap_π_ι_ne {i j:ι} (h:i≠j) (x:El (X i)):
  ap (biproduct.π X j) (ap (biproduct.ι X i) x)=0:=by
 rw [← ap_comp,biproduct.ι_π_ne _ h,ap_zero]
lemma biproduct_ext {x y:El (⨁ X)} (h : ∀ i,ap (biproduct.π X i) x=ap (biproduct.π X i) y):
  x=y:=by
 let:=Fintype.ofFinite ι
 simpa only [h,sum_el] using (sum_el x).symm
end
lemma ap_π_sum [Fintype ι] (x : ∀ i,El (X i)) (i:ι):
  ap (biproduct.π X i) (∑ j,ap (biproduct.ι X j) (x j))=x i:=by
 rw [map_sum,Fintype.sum_eq_single i (fun j h ↦ ap_π_ι_ne h _),ap_π_ι_self]
section
variable [Finite ι]
def tuple (X:ι → C):(∀ i,El (X i)) ≃ₗ[R C] El (⨁ X):=
 letI:=Fintype.ofFinite ι
 LinearEquiv.symm
  { toFun:=fun x i => ap (biproduct.π X i) x
    invFun:=fun y => ∑ i,ap (biproduct.ι X i) (y i)
    left_inv:=sum_el
    right_inv:=fun y => funext (ap_π_sum y)
    map_add':=fun _ _ => funext (fun _ => map_add ..)
    map_smul':=fun _ _ => funext (fun _ => map_smul ..) }
@[simp]
lemma tuple_symm_apply (x:El (⨁ X)) (i:ι):
  (tuple X).symm x i=ap (biproduct.π X i) x:=rfl
@[simp]
lemma ap_π_tuple (x : ∀ i,El (X i)) (i:ι):
  ap (biproduct.π X i) (tuple X x)=x i:=
 congrFun ((tuple X).symm_apply_apply x) i
@[simp]
lemma tuple_eta (x:El (⨁ X)):tuple X (fun i => ap (biproduct.π X i) x)=x:=
 (tuple X).apply_symm_apply x
@[simp]
lemma ap_biproduct_lift (f : ∀ i,T ⟶ X i) (x:El T):
  ap (biproduct.lift f) x=tuple X (fun i => ap (f i) x):=by
 apply biproduct_ext
 intro i
 rw [ap_π_tuple, ← ap_comp,biproduct.lift_π]
@[simp]
lemma ap_π_map (f : ∀ i,X i ⟶ Y i) (x:El (⨁ X)) (i:ι):
  ap (biproduct.π Y i) (ap (biproduct.map f) x)=ap (f i) (ap (biproduct.π X i) x):=by
 rw [← ap_comp,biproduct.map_π,ap_comp]
@[simp]
lemma ap_map_tuple (f : ∀ i,X i ⟶ Y i) (x : ∀ i,El (X i)):
  ap (biproduct.map f) (tuple X x)=tuple Y (fun i => ap (f i) (x i)):=by
 apply biproduct_ext; simp
@[simp]
lemma ap_desc_ι (f : ∀ i,X i ⟶ T) (i:ι) (x:El (X i)):
  ap (biproduct.desc f) (ap (biproduct.ι X i) x)=ap (f i) x:=by
 rw [← ap_comp,biproduct.ι_desc]
end
section
variable [Fintype ι]
variable {κ:Type} [Finite κ] {Z:κ → C}
end
end BSD.SharedCat.FM
end CurveBSD
end
end
section
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory Limits MonoidalCategory
variable (C:Type*) [Category* C] [MonoidalCategory C]
class TensorRightExact:Prop where
 leftColim (X:C):PreservesFiniteColimits (tensorLeft X)
 rightColim (X:C):PreservesFiniteColimits (tensorRight X)
variable {C} in
class TensorFlat (X:C):Prop where
 leftLim:PreservesFiniteLimits (tensorLeft X)
 rightLim:PreservesFiniteLimits (tensorRight X)
class TensorExact:Prop extends TensorRightExact C where
 flat (X:C):TensorFlat X
noncomputable instance projection1347L34p1:BsdAux.TypeOf (@TensorFlat.leftLim) := @TensorFlat.leftLim
noncomputable instance projection1347L34p2:BsdAux.TypeOf (@TensorFlat.rightLim) := @TensorFlat.rightLim
noncomputable instance projection1347L34p3:BsdAux.TypeOf (@TensorRightExact.leftColim) := @TensorRightExact.leftColim
noncomputable instance projection1347L34p4:BsdAux.TypeOf (@TensorRightExact.rightColim) := @TensorRightExact.rightColim
noncomputable instance projection1347L36p1:BsdAux.TypeOf (@TensorExact.flat) := @TensorExact.flat
namespace TensorExact
section
noncomputable local instance projection1347L40p1:BsdAux.TypeOf (@preservesBinaryBiproducts_of_preservesBinaryCoproducts) := @preservesBinaryBiproducts_of_preservesBinaryCoproducts
instance (priority:=low) [TensorRightExact C] [Preadditive C] [HasFiniteProducts C]:
  MonoidalPreadditive C:=
 haveI:HasZeroObject C:=hasZeroObject_of_hasTerminal_object
 haveI:HasBinaryBiproducts C:=HasBinaryBiproducts.of_hasBinaryProducts
 haveI (X:C):(tensorLeft X).Additive:=
  Functor.additive_of_preservesBinaryBiproducts _
 haveI (X:C):(tensorRight X).Additive:=
  Functor.additive_of_preservesBinaryBiproducts _
 { whiskerLeft_zero:=fun {X _ _} => (tensorLeft X).map_zero _ _
   , zero_whiskerRight:=fun {X _ _} => (tensorRight X).map_zero _ _
   , whiskerLeft_add:=fun {X _ _} _ _ => (tensorLeft X).map_add
   , add_whiskerRight:=fun {X _ _} _ _ => (tensorRight X).map_add }
end
variable {C}
instance (X:C) [TensorFlat X] {Y Z:C} (f:Y ⟶ Z) [Mono f]:Mono (X ◁ f):=
 (tensorLeft X).map_mono _
instance (X:C) [TensorFlat X] {Y Z:C} (f:Y ⟶ Z) [Mono f]:Mono (f ▷ X):=
 (tensorRight X).map_mono _
instance {W X Y Z:C} [TensorFlat X] [TensorFlat Y] (f:W ⟶ X) (g:Y ⟶ Z)
  [Mono f] [Mono g]:Mono (f ⊗ₘ g):=by
 rw [tensorHom_def]
 infer_instance
variable [TensorRightExact C]
instance (X:C) {Y Z:C} (f:Y ⟶ Z) [Epi f]:Epi (X ◁ f):=
 (tensorLeft X).map_epi _
instance (X:C) {Y Z:C} (f:Y ⟶ Z) [Epi f]:Epi (f ▷ X):=
 (tensorRight X).map_epi _
instance {W X Y Z:C} (f:W ⟶ X) (g:Y ⟶ Z) [Epi f] [Epi g]:Epi (f ⊗ₘ g):=by
 rw [tensorHom_def]
 infer_instance
end TensorExact
end CurveBSD.BSD.SharedCat
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory MonoidalCategory
variable {C:Type*} [Category* C] [MonoidalCategory C]
 {ι:Type*}
def tensorList (X:ι → C):List ι → C
 | [] => 𝟙_ C
 | i :: s => X i ⊗ tensorList X s
namespace tensorList
variable {X Y Z:ι → C}
def map (f : ∀ i,X i ⟶ Y i):(s:List ι) → tensorList X s ⟶ tensorList Y s
 | [] => 𝟙 (𝟙_ C)
 | i :: s => f i ⊗ₘ map f s
@[simp]
lemma map_id (X:ι → C) (s:List ι):
  map (fun i => 𝟙 (X i)) s=𝟙 _:=by
 induction s with
 | nil => rfl
 | cons i s ih =>
    change 𝟙 (X i) ⊗ₘ map (fun i => 𝟙 (X i)) s=𝟙 _
    rw [ih,id_tensorHom_id]
lemma map_comp (f : ∀ i,X i ⟶ Y i) (g : ∀ i,Y i ⟶ Z i) (s:List ι):
  map (fun i => f i ≫ g i) s=map f s ≫ map g s:=by
 induction s with
 | nil =>
    change 𝟙 (𝟙_ C)=𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp]
 | cons i s ih =>
    change (f i ≫ g i) ⊗ₘ map (fun i => f i ≫ g i) s =
     (f i ⊗ₘ map f s) ≫ (g i ⊗ₘ map g s)
    rw [ih,tensorHom_comp_tensorHom]
lemma map_comp_assoc (f : ∀ i,X i ⟶ Y i) (g : ∀ i,Y i ⟶ Z i) (s:List ι)
  {BXZ} (BXw:_ ⟶ BXZ):
  map (fun i => f i ≫ g i) s ≫ BXw=map f s ≫ map g s ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply map_comp <;> assumption
end tensorList
variable [Finite ι]
namespace tensorPi
variable (ι) in
def indices:List ι:=
 letI:=Fintype.ofFinite ι
 Finset.univ.toList
@[simp]
lemma mem_indices (i:ι):i∈indices ι:=by
 let:=Fintype.ofFinite ι
 simp [indices]
end tensorPi
def tensorPi (X:ι → C):C:=tensorList X (tensorPi.indices ι)
namespace tensorPi
variable {X Y Z:ι → C}
def map (f : ∀ i,X i ⟶ Y i):tensorPi X ⟶ tensorPi Y:=
 tensorList.map f (indices ι)
@[simp]
lemma map_id (X:ι → C):map (fun i => 𝟙 (X i))=𝟙 _:=
 tensorList.map_id _ _
lemma map_comp (f : ∀ i,X i ⟶ Y i) (g : ∀ i,Y i ⟶ Z i):
  map (fun i => f i ≫ g i)=map f ≫ map g:=
 tensorList.map_comp ..
lemma map_comp_assoc (f : ∀ i,X i ⟶ Y i) (g : ∀ i,Y i ⟶ Z i)
  {BXZ} (BXw:_ ⟶ BXZ):
  map (fun i => f i ≫ g i) ≫ BXw=map f ≫ map g ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply map_comp <;> assumption
@[simp]
lemma map_map (f : ∀ i,X i ⟶ Y i) (g : ∀ i,Y i ⟶ Z i):
  map f ≫ map g=map (fun i => f i ≫ g i):=
 (map_comp f g).symm
@[simp] lemma map_map_assoc (f : ∀ i,X i ⟶ Y i) (g : ∀ i,Y i ⟶ Z i)
  {BXZ} (BXw:_ ⟶ BXZ):
  map f ≫ map g ≫ BXw=map (fun i => f i ≫ g i) ≫ BXw:=by
 apply BX.Follow.one
 apply map_map <;> assumption
def mapIso (e : ∀ i,X i ≅ Y i):tensorPi X ≅ tensorPi Y where
 hom:=map (fun i => (e i).hom)
 inv:=map (fun i => (e i).inv)
instance (f : ∀ i,X i ⟶ Y i) [∀ i,IsIso (f i)]:IsIso (map f):=
 (mapIso (fun i => asIso (f i))).isIso_hom
variable (ι C) in
def functor:(ι → C) ⥤ C where
 obj:=tensorPi
 map:=map
 map_id:=map_id
 map_comp:=map_comp
end tensorPi
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.SharedCat.Regular
def Spans {E C:Type*} [Category* E] [Category* C] (J:E ⥤ C):Prop:=
 ∀ ⦃X A⦄ (f:X ⟶ J.obj A), ∃ (B:E) (p:J.obj B ⟶ X) (g:B ⟶ A),
  Epi p∧p ≫ f=J.map g
variable {E C:Type*} [Category* E] [Category* C]
 [Preadditive E] [HasFiniteLimits E]
 [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E]
 [Abelian C]
 (J:E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]
def TensorCondition:Prop:=
 ∀ (X:E) (s:ShortComplex E),(s.map J).ShortExact →
  ((s.map (tensorRight X)).map J).ShortExact
structure Extension where
 [monoidal:MonoidalCategory C]
 [symmetric:SymmetricCategory C]
 [rightExact:TensorRightExact C]
 [braided:J.Braided]
end BSD.SharedCat.Regular
end CurveBSD
end
section
universe w v u
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD.SharedCat
class SubobjectComplete (C:Type u) [Category.{v} C]:Prop where
 exists_isLUB {X:C} (s:Set (Subobject X)) : ∃ t,IsLUB s t
namespace SubobjectComplete
variable {C:Type u} [Category.{v} C]
lemma of_exists_isGLB
  (h : ∀ {X:C} (s:Set (Subobject X)), ∃ t,IsGLB s t):
  SubobjectComplete C where
 exists_isLUB s:=h (upperBounds s) |>.imp fun _ ht =>
  ⟨fun _ hx => ht.2 (fun _ hy => hy hx),ht.1⟩
variable (C)
lemma of_hasLimits [LocallySmall.{w} C] [WellPowered.{w} C] [HasLimitsOfSize.{w,w} C]:
  SubobjectComplete C:=
 of_exists_isGLB fun s => ⟨_, @isGLB_sInf _ (Subobject.completeSemilatticeInf.{w}) s⟩
lemma of_hasColimits [LocallySmall.{w} C] [WellPowered.{w} C] [HasColimitsOfSize.{w,w} C]
  [HasImages C]:SubobjectComplete C where
 exists_isLUB s:=⟨_, @isLUB_sSup _ (Subobject.completeSemilatticeSup.{w}) s⟩
instance (priority:=50) [WellPowered.{v} C] [HasLimits C]:SubobjectComplete C:=
 of_hasLimits.{v} C
instance (priority:=50) [WellPowered.{v} C] [HasColimits C] [HasImages C]:
  SubobjectComplete C:=
 of_hasColimits.{v} C
variable {C} [SubobjectComplete C] {X:C}
lemma exists_isGLB (s:Set (Subobject X)) : ∃ t,IsGLB s t:=
 exists_isLUB (lowerBounds s) |>.imp fun _ ht => ⟨fun _ hx => ht.2 (fun _ hy => hy hx),ht.1⟩
instance (priority:=2000) supSet [Abelian C]:SupSet (Subobject X) where
 sSup s:=(exists_isLUB s).choose
instance (priority:=2000) infSet [Abelian C]:InfSet (Subobject X) where
 sInf s:=(exists_isGLB s).choose
instance (priority:=2000) completeSemilatticeSup [Abelian C]:CompleteSemilatticeSup (Subobject X) where
 toSupSet:=supSet
 isLUB_sSup s:=(exists_isLUB s).choose_spec
instance (priority:=2000) completeSemilatticeInf [Abelian C]:CompleteSemilatticeInf (Subobject X) where
 toInfSet:=infSet
 isGLB_sInf s:=(exists_isGLB s).choose_spec
instance (priority:=2000) completeLattice [Abelian C]:CompleteLattice (Subobject X):=
 { completeSemilatticeInf,completeSemilatticeSup,
   (inferInstance:Lattice (Subobject X)),(inferInstance:BoundedOrder (Subobject X)) with }
variable [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
end SubobjectComplete
end BSD.SharedCat
end CurveBSD
end
end
