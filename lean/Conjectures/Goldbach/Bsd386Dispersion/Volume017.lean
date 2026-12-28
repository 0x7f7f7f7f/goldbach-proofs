import Conjectures.Goldbach.Bsd386Dispersion.Volume011
import Conjectures.Goldbach.Bsd386Dispersion.Volume015
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
noncomputable section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Module
open scoped TensorProduct
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (L)
abbrev Fiber (v:Place K):={w:Place L // w.below K=v}
abbrev Block (v:Place K) := ∀ w:Fiber L v,w.1.Completion
variable {L} {v:Place K}
namespace FiberAlg
scoped instance (w:Fiber L v):NormedAlgebra v.Completion w.1.Completion:=
 w.1.completionAlg w.2
end FiberAlg
open scoped FiberAlg
lemma fiberTower (w:Fiber L v):v.IsCompletionTower w.1:=
 w.1.isCompletionTower w.2
namespace FiberAlg
scoped instance (w:Fiber L v):FiniteDimensional v.Completion w.1.Completion:=
 (fiberTower w).finiteDimensional
end FiberAlg
namespace Block
variable (v)
def d:L →+* Block L v:=
 RingHom.pi fun _ => algebraMap L _
lemma dense:DenseRange (d v (L:=L)):=Place.denseRange_pi _ Subtype.val_injective
lemma d_apply (x:L) (w):d v x w=algebraMap L _ x:=rfl
lemma d_algebraMap (x:K):d v (algebraMap K L x) =
  algebraMap v.Completion _ (algebraMap K _ x):=
 funext fun w => ((fiberTower w).comm x).symm
lemma d_smul (x:K) (y:L):d v (x•y)=algebraMap K v.Completion x•d v y:=by
 rw [Algebra.smul_def,map_mul,d_algebraMap,Algebra.smul_def]
variable (L) in
def tensor:v.Completion ⊗[K] L ≃ₐ[v.Completion] Block L v:=
 Place.tensorEquiv Subtype.val fiberTower Subtype.val_injective (fun w h => ⟨⟨w,h⟩,rfl⟩)
variable {ι:Type}
def basis (b:Basis ι K L):Basis ι v.Completion (Block L v):=
 (b.baseChange v.Completion).map (tensor L v).toLinearEquiv
def normHom:Block L v →* v.Completion where
 toFun x := ∏ w,Algebra.norm v.Completion (x w)
 map_one':=by simp
 map_mul' x y:=by simp [Finset.prod_mul_distrib]
def trace:Block L v →ₗ[v.Completion] v.Completion where
 toFun x := ∑ w,Algebra.trace v.Completion _ (x w)
 map_add' x y:=by simp [Finset.sum_add_distrib]
 map_smul' r x:=by simp [Finset.mul_sum]
private lemma emb_prod {M:Type} [CommMonoid M]
  (x:L) (f:AlgebraicClosure v.Completion → M):
  (∏ w:Fiber L v, ∏ i:w.1.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion,
   f (i (d v x w))) =
  ∏ i:L →ₐ[K] AlgebraicClosure K,f (v.prolong (i x)):=by
 classical
 let g (i:L →ₐ[K] AlgebraicClosure K):Fiber L v:=⟨v.over i,v.below_over i⟩
 rw [← Fintype.prod_fiberwise g]
 refine Finset.prod_congr rfl fun w _ => Eq.symm (Fintype.prod_equiv
  ((Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)).trans (fiberTower w).embeddingEquiv)
  _ _ (fun i => ?_))
 rw [Equiv.trans_apply,d_apply,Place.IsCompletionTower.embeddingEquiv_algebraMap]
 rfl
private lemma emb_sum {M:Type} [AddCommMonoid M]
  (x:L) (f:AlgebraicClosure v.Completion → M):
  (∑ w:Fiber L v, ∑ i:w.1.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion,
   f (i (d v x w))) =
  ∑ i:L →ₐ[K] AlgebraicClosure K,f (v.prolong (i x)):=by
 classical
 let g (i:L →ₐ[K] AlgebraicClosure K):Fiber L v:=⟨v.over i,v.below_over i⟩
 rw [← Fintype.sum_fiberwise g]
 refine Finset.sum_congr rfl fun w _ => Eq.symm (Fintype.sum_equiv
  ((Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)).trans (fiberTower w).embeddingEquiv)
  _ _ (fun i => ?_))
 rw [Equiv.trans_apply,d_apply,Place.IsCompletionTower.embeddingEquiv_algebraMap]
 rfl
lemma norm_d (x:L):normHom v (d v x)=algebraMap K _ (Algebra.norm K x):=by
 apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
 change algebraMap _ _ (∏ w,Algebra.norm _ (d v x w))=_
 rw [map_prod, ← IsScalarTower.algebraMap_apply, ← v.prolong.commutes,
  Algebra.norm_eq_prod_embeddings,map_prod]
 simp_rw [Algebra.norm_eq_prod_embeddings]
 exact emb_prod v x id
lemma trace_d (x:L):trace v (d v x)=algebraMap K _ (Algebra.trace K L x):=by
 apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
 change algebraMap _ _ (∑ w,Algebra.trace _ _ (d v x w))=_
 rw [map_sum, ← IsScalarTower.algebraMap_apply, ← v.prolong.commutes,
  trace_eq_sum_embeddings,map_sum]
 simp_rw [trace_eq_sum_embeddings]
 exact emb_sum v x id
end Block
section tower
variable {w:Place L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
open scoped LocalNorm PlaceNorm
include h
lemma tower_norm_cont:
  Continuous (Algebra.norm v.Completion:w.Completion → v.Completion):=by
 have:=h.finiteDimensional
 have i:Isometry (algebraMap v.Completion (AlgebraicClosure v.Completion)):=
  AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' _)
 apply i.isEmbedding.continuous_iff.mpr
 simp only [Function.comp_def,Algebra.norm_eq_prod_embeddings]
 exact continuous_finsetProd _ fun f _ => (AddMonoidHomClass.isometry_of_norm f
  (norm_algHom f)).continuous
lemma tower_norm_norm (x:w.Completion):
  ‖Algebra.norm v.Completion x‖ = ‖x‖ ^ w.relDegree K:=by
 have:=h.finiteDimensional
 rw [← norm_algebraMap' (AlgebraicClosure v.Completion),Algebra.norm_eq_prod_embeddings,
  norm_prod]
 simp only [norm_algHom,Finset.prod_const,Finset.card_univ,AlgHom.card,h.finrank]
lemma tower_mod_norm (x:w.Completion):
  v.modulus (Algebra.norm v.Completion x)=w.modulus x:=by
 rw [Place.modulus,Place.modulus,tower_norm_norm h, ← pow_mul,
  w.localDegree_tower K,h.below,mul_comm]
lemma tower_O_norm {x:w.Completion} (hx:x∈O w):
  Algebra.norm v.Completion x∈O v:=by
 have p:=h.below
 cases w with
 | finite w =>
   rw [Place.below_finite] at p
   subst v
   change ‖_‖ ≤ 1
   rw [tower_norm_norm h]
   exact pow_le_one₀ (norm_nonneg _) hx
 | infinite => subst v; trivial
lemma tower_O_trace {x:w.Completion} (hx:x∈O w):
  Algebra.trace v.Completion _ x∈O v:=by
 have:=h.finiteDimensional
 have p:=h.below
 cases v with
 | infinite => trivial
 | finite v =>
   have hx' : ‖x‖ ≤ 1:=by cases w with
    | finite => exact hx
    | infinite => cases p
   change ‖Algebra.trace (Place.finite v).Completion _ x‖ ≤ 1
   rw [← norm_algebraMap' (AlgebraicClosure (Place.finite v).Completion),
    trace_eq_sum_embeddings]
   have:Nonempty (w.Completion →ₐ[(Place.finite v).Completion]
     AlgebraicClosure (Place.finite v).Completion):=⟨IsAlgClosed.lift⟩
   exact (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ (fun f _ => (norm_algHom f x).trans_le hx'))
lemma tower_O_map (x:v.Completion):
  algebraMap v.Completion w.Completion x∈O w ↔ x∈O v:=by
 have p:=h.below
 cases v <;> cases w
 · rename_i v w _
   change ‖algebraMap _ (Place.finite w).Completion x‖ ≤ 1 ↔ ‖x‖ ≤ 1
   rw [norm_algebraMap']
 · cases p
 · cases p
 · exact Iff.rfl
end tower
lemma fiber_tail {ι κ:Type*} (g:ι → κ) {P:ι → Prop}
  (h : ∀ᶠ i in cofinite,P i):
  ∀ᶠ j in cofinite, ∀ i:{i // g i=j},P i.val:=by
 apply (Set.Finite.image g h).subset
 intro j hj
 obtain ⟨i,hi⟩:=not_forall.mp hj
 exact ⟨i,hi,i.2⟩
lemma fiber_finprod {ι κ M:Type*} (g:ι → κ) [∀ j,Fintype {i // g i=j}]
  [CommMonoid M] {f:ι → M} (h:Function.HasFiniteMulSupport f):
  (∏ᶠ i,f i) = ∏ᶠ j, ∏ i:{i // g i=j},f i.val:=by
 have t:{j | ¬ ∀ i:{i // g i=j},f i.val=1}.Finite:=
  fiber_tail g (P:=fun i => f i=1) h
 rw [← finprod_comp_equiv (Equiv.sigmaFiberEquiv g),
  finprod_eq_prod_of_mulSupport_subset (s:=t.toFinset.sigma fun _ => Finset.univ),
  finprod_eq_prod_of_mulSupport_subset (s:=t.toFinset),
  Finset.prod_sigma]
 · rfl
 · exact fun j hj => t.mem_toFinset.mpr (fun a => hj (Finset.prod_eq_one fun i _ => a i))
 · exact fun p hp => Finset.mem_sigma.mpr
    ⟨t.mem_toFinset.mpr (fun a => hp (a p.2)),Finset.mem_univ _⟩
variable (v)
def block:Ade L →+* Block L v where
 toFun x w:=x w.1
 map_zero':=rfl
 map_one':=rfl
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
lemma block_diag (x:L):block v (diag L x)=Block.d v x:=rfl
variable (K) in
lemma block_ext {x y:Ade L} (h : ∀ v:Place K,block v x=block v y):x=y:=
 Subtype.ext (funext fun w => congrFun (h (w.below K)) ⟨w,rfl⟩)
variable (K) in
def adeTrace:Ade L →+ Ade K where
 toFun x:=⟨fun v => Block.trace v (block v x),by
  filter_upwards [fiber_tail (Place.below K) x.2] with v hv
  exact (O v).sum_mem (fun w _ => tower_O_trace (fiberTower w) (hv w))⟩
 map_zero':=Subtype.ext (funext fun v => (Block.trace v).map_zero)
 map_add' _ _:=Subtype.ext (funext fun v => (Block.trace v).map_add _ _)
lemma adeTrace_apply (x:Ade L):adeTrace K x v=Block.trace v (block v x):=rfl
variable (K) in
lemma adeTrace_diag (x:L):
  adeTrace K (diag L x)=diag K (Algebra.trace K L x):=
 Subtype.ext (funext fun v => Block.trace_d v x)
lemma completionMap_O {w:Place L} (h:w.below K=v) (x):
  w.completionMap h x∈O w ↔ x∈O v:=
 letI:=w.completionAlg h
 tower_O_map (w.isCompletionTower h) x
variable (L) in
def adeMap:Ade K →+* Ade L where
 toFun x:=⟨fun w => w.completionMap rfl (x (w.below K)),by
  filter_upwards [(Place.tendsto_below K L).eventually x.2] with w hw
  exact (completionMap_O _ _ _).mpr hw⟩
 map_zero':=Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_zero)
 map_one':=Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_one)
 map_add' _ _:=Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_add _ _)
 map_mul' _ _:=Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_mul _ _)
variable (L) in
lemma adeMap_diag (x:K):
  adeMap L (diag K x)=diag L (algebraMap K L x):=
 Subtype.ext (funext fun w => w.completionMap_algebraMap rfl x)
variable (L) in
lemma block_adeMap (x:Ade K):
  block v (adeMap L x)=algebraMap v.Completion _ (x v):=by
 funext ⟨w,h⟩; subst v; rfl
variable (K L) in
lemma adeMap_cont:Continuous (adeMap L (K:=K)):=by
 apply continuous_of_continuousAt_zero
 refine RP.tendsto O_open (fun w => ((w.isometry_completionMap rfl).continuous.comp
  (continuous_eval _)).continuousAt) (Eventually.of_forall fun _ => trivial) ?_
 have:{x:Ade K | ∀ v,x v∈O v}∈𝓝 0:=
  RP.box_nhds O_open (fun v => (O_open v).mem_nhds ((O v).zero_mem))
   (Eventually.of_forall fun _ => le_rfl)
 filter_upwards [this] with x hx w _
 exact (completionMap_O _ _ _).mpr (hx _)
variable (K) in
lemma adeTrace_mul (z:Ade K) (x:Ade L):
  adeTrace K (adeMap L z*x)=z*adeTrace K x:=by
 refine Subtype.ext (funext fun v => ?_)
 change Block.trace v (block v (adeMap L z*x))=z v*Block.trace v (block v x)
 rw [map_mul,
  block_adeMap, ← Algebra.smul_def,map_smul,smul_eq_mul]
variable {ι:Type} [Fintype ι] [DecidableEq ι]
namespace Block
lemma recon (b:Basis ι K L) (x:Block L v):
  ∑ i,trace v (x*d v (b i))•d v (b.traceDual i)=x:=by
 refine (dense v).induction_on x (isClosed_eq ?_ continuous_id') ?_
 · exact continuous_finsetSum _ fun _ _ =>
    Continuous.smul ((trace v (L:=L)).continuous_of_finiteDimensional.comp
     (continuous_id'.mul continuous_const)) continuous_const
 · intro y
   simp only [← map_mul,trace_d, ← d_smul, ← map_sum, ← Algebra.traceForm_apply,
    ← Basis.traceDual_repr_apply,Basis.sum_repr]
end Block
lemma ade_recon (b:Basis ι K L) (x:Ade L):
  ∑ i,adeMap L (adeTrace K (x*diag L (b i)))*diag L (b.traceDual i)=x:=by
 apply block_ext K; intro v
 simp only [map_sum,map_mul,block_adeMap,adeTrace_apply,block_diag,
  ← Algebra.smul_def,Block.recon]
variable (K)
lemma transfer (c:L):
  ∃ f:AQ K →+ AQ L,Continuous f ∧ ∀ x,f (qa x)=qa (adeMap L x*diag L c):=by
 let g:Ade K →+ AQ L:={
  toFun x:=qa (adeMap L x*diag L c)
  map_zero':=by rw [map_zero,zero_mul,map_zero]
  map_add' _ _:=by rw [map_add,add_mul,map_add]
 }
 have h:(diag K).toAddMonoidHom.range≤g.ker:=by
  rintro _ ⟨x,rfl⟩
  change qa (adeMap L (diag K x)*diag L c)=0
  rw [adeMap_diag, ← map_mul,qa_zero]
 refine ⟨QuotientAddGroup.lift _ g h,open_qa.isQuotientMap.continuous_iff.mpr ?_,fun _ => rfl⟩
 exact open_qa.continuous.comp ((adeMap_cont K L).mul continuous_const)
variable {K}
lemma aq_recon (b:Basis ι K L):
  ∃ f:(ι → AQ K) →+ AQ L,Continuous f ∧
   ∀ x,f (fun i => qa (adeTrace K (x*diag L (b i))))=qa x:=by
 choose g gc h using fun i => transfer K (b.traceDual i)
 let f:(ι → AQ K) →+ AQ L:={
  toFun y := ∑ i,g i (y i)
  map_zero':=by simp
  map_add' _ _:=by simp [Finset.sum_add_distrib]
 }
 refine ⟨f,continuous_finsetSum _ (fun i _ => (gc i).comp (continuous_apply i)),fun x => ?_⟩
 change ∑ i,g i (qa _)=qa x
 simp only [h, ← map_sum,ade_recon]
end CurveBSD.BSD.CFT
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Module
open scoped FiberAlg
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace Standard
instance:CompactSpace (AQ K):=by
 obtain ⟨f,c,h⟩:=aq_recon (finBasis ℚ K)
 apply Function.Surjective.compactSpace (f:=f) c
 intro z
 obtain ⟨x,rfl⟩:=open_qa.surjective z
 exact ⟨_,h x⟩
def ψ (w:Place K):AddChar w.Completion ℂ:=
 letI:=w.completionAlg (K:=ℚ) rfl
 (Rational.standard.ψ _).compAddMonoidHom
  (Algebra.trace (w.below ℚ).Completion _).toAddMonoidHom
variable {w:Place K}
lemma ψ_tower {v:Place ℚ} [a:NormedAlgebra v.Completion w.Completion]
  (h:v.IsCompletionTower w) (x):
  ψ w x=Rational.standard.ψ v (Algebra.trace v.Completion _ x):=by
 obtain rfl:=h.below
 rw [h.eq_completionAlg]
 rfl
lemma arch (w:IPlace K) (x:w.Completion):
  ψ (.infinite w) x=wave (Algebra.trace ℝ _ x):=
 ψ_tower w.isCompletionTower_rat x
lemma small (w:FPlace K) (x:w.Completion) (hx : ‖x‖ ≤ 1):
  ψ (.finite w) x=1:=
 (ψ_tower w.isCompletionTower_rat x).trans
  (Rational.standard.small _ _ (tower_O_trace w.isCompletionTower_rat hx))
def phases:Phases K where
 ψ:=ψ
 cont w:=by
  let:=w.completionAlg (K:=ℚ) rfl
  have:=(w.isCompletionTower (K:=ℚ) rfl).finiteDimensional
  exact (Rational.standard.cont _).comp
   (Algebra.trace (w.below ℚ).Completion w.Completion).continuous_of_finiteDimensional
 norm w x:=by
  let:=w.completionAlg (K:=ℚ) rfl
  exact Rational.standard.norm _ (Algebra.trace (w.below ℚ).Completion _ x)
 small:=small
lemma char_sum {A ι:Type*} [AddCommMonoid A] (c:AddChar A ℂ)
  (x:ι → A) (s:Finset ι):
  c (∑ i∈s,x i) = ∏ i∈s,c (x i):=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert _ _ h ih => rw [Finset.sum_insert h,Finset.prod_insert h,
    AddChar.map_add_eq_mul,ih]
lemma ψ_block (v:Place ℚ) (x:Block K v):
  ∏ w,ψ w.1 (x w)=Rational.standard.ψ v (Block.trace v x):=by
 exact (Finset.prod_congr rfl fun w _ => ψ_tower (fiberTower w) _).trans
  (char_sum _ _ _).symm
lemma e_trace (x:Ade K):
  phases.e x=Rational.standard.e (adeTrace ℚ x):=
 (fiber_finprod (Place.below ℚ) (phases.fs x)).trans
  (finprod_congr fun v => ψ_block v (block v x))
lemma exact:(phases (K:=K)).Exact:=by
 intro x; constructor
 · intro h
   have t (y):qa (adeTrace ℚ (x*diag K y))=0:=by
    obtain ⟨z,hz⟩:=(Rational.exact_standard (adeTrace ℚ (x*diag K y))).mp (fun u => by
     rw [mul_comm, ← adeTrace_mul, ← e_trace,adeMap_diag,mul_comm,mul_assoc, ← map_mul]
     exact h _)
    rw [hz,qa_zero]
   have:qa x=0:=by
    obtain ⟨f,_,r⟩:=aq_recon (finBasis ℚ K)
    rw [← r]
    simp_rw [t]
    exact f.map_zero
   obtain ⟨y,h⟩:=(QuotientAddGroup.eq_zero_iff _).mp this
   exact ⟨y,h.symm⟩
 · rintro ⟨y,rfl⟩ z
   rw [e_trace, ← map_mul,adeTrace_diag,Rational.e_diag]
lemma finite_iff (v:FPlace K) (x:K)
  (h : ∀ w:FPlace K,w≠v → ‖algebraMap K w.Completion x‖ ≤ 1):
  ψ (.finite v) (algebraMap K _ x)=1 ↔ ∃ z:ℤ,Algebra.trace ℚ K x=z:=by
 let a:=Place.infinite ratInf
 let e:IPlace K ≃ Fiber K a:=
  (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim ..)).symm.trans
   (Place.infiniteFiberEquiv K ratInf)
 have i:(∏ᶠ w:IPlace K,phases.ψ (.infinite w) (diag K x _)) =
   wave (Algebra.trace ℚ K x):=by
  have p:=ψ_block a (Block.d a x)
  rw [Block.trace_d] at p
  let:=Fintype.ofFinite (IPlace K)
  rw [finprod_eq_prod_of_fintype]
  exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).trans p
 have m:=e_trace (diag K x)
 rw [adeTrace_diag,Rational.e_diag] at m
 have j:=(Place.finprod_split _ (phases.fs (diag K x))).symm.trans m
 rw [i,finprod_eq_single (fun w => phases.ψ (.finite w) (diag K x _)) v (fun w hw => small w _ (h w hw))] at j
 have f:ψ (.finite v) (algebraMap K _ x)=1 ↔ wave (Algebra.trace ℚ K x)=1:=
  ⟨fun e => by change phases.ψ (.finite v) (diag K x _)=1 at e; rwa [e,one_mul] at j,
   fun e => by rwa [e,mul_one] at j⟩
 rw [f,wave_one]
 exact exists_congr fun _ => by norm_cast
open IsDedekindDomain NumberField
private structure Largest (I:Ideal (𝓞 K)) (v:FPlace K) (x:𝓞 K):Prop where
 mem:x∈I
 bound (y:𝓞 K):y∈I → v.abs y≤v.abs x
private lemma largest_self (v:FPlace K) : ∃ x,Largest v.asIdeal v x ∧
  v.abs x^v.localDegree=(v.asIdeal.absNorm:ℝ)⁻¹:=by
 obtain ⟨x,hx⟩:=v.toPrime.valuation_exists_uniformizer' K
 change v.toPrime.valuation K (x:K)=_ at hx
 have iff (y:𝓞 K):v.abs y≤v.abs x ↔ y∈v.asIdeal:=by
  rw [FPlace.abs_apply,FPlace.abs_apply,v.norm_algebraMap_le_iff,hx]
  change v.toPrime.valuation K (algebraMap _ K y)≤_ ↔ _
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  simpa only [pow_one,Nat.cast_one] using v.toPrime.intValuation_le_pow_iff_mem y 1
 refine ⟨x,⟨(iff _).mp le_rfl,fun _ => (iff _).mpr⟩,?_⟩
 rw [FPlace.abs_apply,v.norm_pow_localDegree,FinitePlace.mk_apply,
  FinitePlace.norm_embedding,HeightOneSpectrum.adicAbv_def,hx,
  WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
 simp
private lemma largest_ne {v w:FPlace K} (h:v≠w):
  ∃ x,Largest v.asIdeal w x∧w.abs x=1:=by
 have ne : ¬ v.asIdeal≤w.asIdeal:=fun e =>
  h (FPlace.asIdeal_injective ((inferInstance:v.asIdeal.IsMaximal).eq_of_le
   w.toPrime.isPrime.ne_top e))
 obtain ⟨x,hx,n⟩:=Set.not_subset.mp ne
 have e:w.abs x=1:=le_antisymm (w.norm_algebraMap_int_le x)
  (not_lt.mp (mt (w.norm_algebraMap_int_lt x).mp n))
 exact ⟨x,⟨hx,fun y _ => e.symm ▸ w.norm_algebraMap_int_le y⟩,e⟩
private lemma Largest.mul {v:FPlace K} {I J:Ideal (𝓞 K)} {x y}
  (h:Largest I v x) (g:Largest J v y):Largest (I*J) v (x*y):=by
 refine ⟨Ideal.mul_mem_mul h.mem g.mem,fun z hz => ?_⟩
 refine Submodule.mul_induction_on hz (C:=fun z:𝓞 K => v.abs z≤_) ?_ ?_
 · intro a ha b hb
   change v.abs ((a:K)*b)≤v.abs ((x:K)*y)
   rw [map_mul,map_mul]
   exact mul_le_mul (h.bound a ha) (g.bound b hb) (v.abs.nonneg _) (v.abs.nonneg _)
 · intro a b ha hb
   exact (v.isNonarchimedean_abs _ _).trans (max_le ha hb)
private lemma largest_tail {I:Ideal (𝓞 K)} (h:I≠0) {x:FPlace K → 𝓞 K}
  (hx : ∀ w,Largest I w (x w)):
  ∀ᶠ w:FPlace K in cofinite,w.abs (x w)=1:=by
 obtain ⟨a,ha,n⟩:=Submodule.ne_bot_iff I |>.mp h
 filter_upwards [FPlace.eventually_norm_eq_one (show (a:K)≠0 from fun e => n (Subtype.ext e))]
  with w hw
 exact le_antisymm (w.norm_algebraMap_int_le _) (hw ▸ (hx w).bound a ha)
private lemma largest_fs {I:Ideal (𝓞 K)} (h:I≠0) {x:FPlace K → 𝓞 K}
  (hx : ∀ w,Largest I w (x w)):
  Function.HasFiniteMulSupport (fun w:FPlace K => w.abs (x w)^w.localDegree):=by
 change ∀ᶠ w in cofinite,_
 filter_upwards [largest_tail h hx] with w hw
 rw [hw,one_pow]
private lemma largest_grid (I:Ideal (𝓞 K)) (h:I≠0):
  ∃ x:FPlace K → 𝓞 K,(∀ w:FPlace K,Largest I w (x w)) ∧
   ∏ᶠ w:FPlace K,w.abs (x w)^w.localDegree=(I.absNorm:ℝ)⁻¹:=by
 classical
 induction I using UniqueFactorizationMonoid.induction_on_prime with
 | h₁ => contradiction
 | h₂ I hi =>
   obtain rfl:I=⊤:=Ideal.isUnit_iff.mp hi
   refine ⟨fun _ => 1,fun w => ⟨by simp,fun y _ => ?_⟩,by simp⟩
   change _≤w.abs 1
   rw [map_one]
   exact w.norm_algebraMap_int_le _
 | h₃ I P hi hp ih =>
   obtain ⟨y,hy,ey⟩:=ih hi
   obtain ⟨v,hv⟩:=FPlace.equivPrime.surjective
    ⟨P,(Ideal.prime_iff_isPrime hp.ne_zero).mp hp,hp.ne_zero⟩
   obtain rfl:P=v.asIdeal:=(congrArg HeightOneSpectrum.asIdeal hv).symm
   have a (w:FPlace K) : ∃ x,Largest v.asIdeal w x ∧
     w.abs x^w.localDegree=if w=v then (v.asIdeal.absNorm:ℝ)⁻¹ else 1:=by
    split
    · subst w; exact largest_self v
    · rename_i h
      obtain ⟨x,hx,e⟩:=largest_ne (Ne.symm h)
      exact ⟨x,hx,by rw [e,one_pow]⟩
   choose x hx ex using a
   refine ⟨fun w => x w*y w,fun w => (hx w).mul (hy w), ?_⟩
   change ∏ᶠ w:FPlace K,w.abs ((x w:K)*y w)^w.localDegree=_
   rw [map_mul,Nat.cast_mul,mul_inv]
   simp_rw [map_mul,mul_pow]
   rw [finprod_mul_distrib (largest_fs hp.ne_zero hx) (largest_fs hi hy),ey]
   rw [finprod_eq_single _ v (fun w hw => (ex w).trans (ite_eq_right hw)),ex,ite_eq_left rfl]
open FractionalIdeal
private lemma int_iff (x:K):x∈(1:(FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) ↔ ∀ v:FPlace K,v.abs x≤1:=by
 rw [mem_one_iff]
 refine ⟨by rintro ⟨y,rfl⟩ v; exact v.norm_algebraMap_int_le y,fun h =>
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x (fun p => ?_)⟩
 obtain ⟨v,rfl⟩:=FPlace.equivPrime.surjective p
 exact (v.norm_le_one_iff x).mp (h v)
private lemma trace_iff {v:FPlace K} {z} (hz:Largest (differentIdeal ℤ (𝓞 K)) v z)
  (x:K) (h : ∀ w:FPlace K,w≠v → w.abs x≤1):
  (∀ a:𝓞 K, ∃ m:ℤ,Algebra.trace ℚ K (x*a)=m) ↔ v.abs x*v.abs z≤1:=by
 have ht:x∈((differentIdeal ℤ (𝓞 K)):(FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹ ↔ (∀ a:𝓞 K, ∃ m:ℤ,Algebra.trace ℚ K (x*a)=m):=by
  rw [coeIdeal_differentIdeal ℤ ℚ K,inv_inv,mem_dual (show (1:(FractionalIdeal (nonZeroDivisors (𝓞 K)) K))≠0 from one_ne_zero)]
  simp only [mem_one_iff,Algebra.traceForm_apply]
  constructor
  · intro g a
    obtain ⟨m,e⟩:=g _ ⟨a,rfl⟩
    rw [algebraMap_int_eq] at e
    exact ⟨m,e.symm⟩
  · rintro g _ ⟨a,rfl⟩
    obtain ⟨m,e⟩:=g a
    exact ⟨m,by rw [algebraMap_int_eq]; exact e.symm⟩
 have nz:((differentIdeal ℤ (𝓞 K)):(FractionalIdeal (nonZeroDivisors (𝓞 K)) K))≠0:=by simp [differentIdeal_ne_bot]
 rw [← ht,mem_inv_iff nz]
 simp only [mem_coeIdeal,int_iff,map_mul]
 refine ⟨fun g => g _ ⟨_,hz.mem,rfl⟩ v, ?_⟩
 rintro g _ ⟨a,ha,rfl⟩ w
 by_cases e:w=v
 · subst w; exact (mul_le_mul_of_nonneg_left (hz.bound a ha) (v.abs.nonneg _)).trans g
 · exact le_trans (mul_le_of_le_one_left (w.abs.nonneg _) (h w e)) (w.norm_algebraMap_int_le _)
private lemma clear (v:FPlace K) (x:v.Completion):
  ∃ y:K,v.abs y = ‖x‖ ∧ ∀ w:FPlace K,w≠v → w.abs y≤1:=by
 classical
 by_cases hx:x=0
 · subst x; exact ⟨0,by simp,by simp⟩
 obtain ⟨a,ha⟩:=Metric.denseRange_iff.mp v.dense x _ (norm_pos_iff.mpr hx)
 have e:v.abs a = ‖x‖ := by
  rw [FPlace.abs_apply]
  rw [dist_comm, ← dist_zero_right x] at ha
  rw [← dist_zero_right,IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ x _ ha.ne,
   max_eq_right ha.le,dist_zero_right]
 have f:{w:FPlace K | ¬ w.abs a≤1}.Finite:=FPlace.eventually_norm_le_one a
 suffices ∀ S:Finset (FPlace K), ∀ b:K,v.abs b = ‖x‖ →
   (∀ w:FPlace K,w≠v → w∉S → w.abs b≤1) →
   ∃ y:K,v.abs y = ‖x‖ ∧ ∀ w:FPlace K,w≠v → w.abs y≤1 from
  this f.toFinset a e (fun w _ h => by simpa using h)
 intro S
 induction S using Finset.induction with
 | empty => exact fun b e h => ⟨b,e,fun w hw => h w hw (by simp)⟩
 | @insert w S _ ih =>
   intro b eb h
   by_cases g:w=v
   · subst w; exact ih b eb (fun u hu m => h u hu (by simp [hu,m]))
   obtain ⟨d,hd,ed⟩:=largest_ne g
   have t:w.abs d<1:=(w.norm_algebraMap_int_lt d).mpr hd.mem
   obtain ⟨n,hn⟩:=(((tendsto_pow_atTop_nhds_zero_of_lt_one (w.abs.nonneg _) t).const_mul
    (w.abs b)).eventually (ge_mem_nhds (show _<(1:ℝ) by simp))).exists
   refine ih (b*(d:K)^n) (by rw [map_mul,map_pow,ed,one_pow,mul_one,eb]) (fun u hu m => ?_)
   rw [map_mul,map_pow]
   by_cases k:u=w
   · subst u; exact hn
   exact le_trans (mul_le_of_le_one_left (pow_nonneg (u.abs.nonneg _) _) (h u hu (by simp [k,m])))
    (pow_le_one₀ (u.abs.nonneg _) (u.norm_algebraMap_int_le _))
private def Ann (v:FPlace K) (x:v.Completion):Prop:=
 ∀ t:v.Completion, ‖t‖ ≤ 1 → ψ (.finite v) (x*t)=1
private lemma ann_mono {v:FPlace K} {x y:v.Completion} (e : ‖x‖ = ‖y‖)
    (h:Ann v x):Ann v y:=by
  by_cases k:x=0
  · subst x
    rw [norm_zero] at e
    rw [norm_eq_zero.mp e.symm]
    exact h
  intro t ht
  rw [← mul_div_cancel₀ (y*t) k]
  exact h _ (by rw [norm_div,div_le_one (norm_pos_iff.mpr k),norm_mul,e]
                exact mul_le_of_le_one_right (norm_nonneg _) ht)
private lemma ann {v:FPlace K} {z} (hz:Largest (differentIdeal ℤ (𝓞 K)) v z) (x:v.Completion):
  Ann v x ↔ ‖x‖ * v.abs z≤1:=by
 obtain ⟨y,e,h⟩:=clear v x
 have a (t:𝓞 K):
   ψ (.finite v) (algebraMap K v.Completion y*(v.intMap t:v.Completion))=1 ↔
   ∃ m:ℤ,Algebra.trace ℚ K (y*t)=m:=by
  rw [v.coe_intMap, ← map_mul]
  exact finite_iff v _ (fun w hw => by
   rw [map_mul,norm_mul]
   exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (h w hw)) (w.norm_algebraMap_int_le _))
 rw [← e, ← trace_iff hz y h]
 constructor
 · intro b t
   exact (a t).mp (ann_mono e.symm b _ (v.norm_algebraMap_int_le t))
 · intro b
   refine ann_mono e ?_
   intro t ht
   exact v.denseRange_intMap.induction_on
    (p:=fun t => ψ (.finite v) (algebraMap K v.Completion y*(t:v.Completion))=1)
    ⟨t,ht⟩ (isClosed_eq ((phases.cont _).comp
     (continuous_const.mul continuous_subtype_val)) continuous_const)
    (fun t => (a t).mpr (b t))
variable (K)
structure Differentials where
 d (v:FPlace K):v.Completionˣ
 tail : ∀ᶠ v in cofinite, ‖(d v:v.Completion)‖ = 1
 prod : ∏ᶠ v:FPlace K,modAt (.finite v) (d v) = |(discr K:ℝ)|⁻¹
 iff (v:FPlace K) (x:v.Completion):
  (∀ t:v.Completion, ‖t‖ ≤ 1 → ψ (.finite v) (x*t)=1) ↔ ‖(d v:v.Completion)*x‖ ≤ 1
instance:Nonempty (Differentials K):=by
 obtain ⟨z,hz,p⟩:=largest_grid (differentIdeal ℤ (𝓞 K)) differentIdeal_ne_bot
 have nz (v):algebraMap K v.Completion (z v:K)≠0:=by
  obtain ⟨a,ha,n⟩:=Submodule.ne_bot_iff (differentIdeal ℤ (𝓞 K)) |>.mp differentIdeal_ne_bot
  have t:0<v.abs a:=norm_pos_iff.mpr ((map_ne_zero (algebraMap K v.Completion)).mpr (fun e => n (Subtype.ext e)))
  exact norm_pos_iff.mp (t.trans_le ((hz v).bound a ha))
 refine ⟨⟨fun v => Units.mk0 _ (nz v),largest_tail differentIdeal_ne_bot hz,
  p.trans ?_,fun v x => (ann (hz v) x).trans ?_⟩⟩
 · rw [absNorm_differentIdeal K]
   simp
 · rw [norm_mul,mul_comm]
   rfl
end Standard
end CurveBSD.BSD.CFT
end
namespace CurveBSD
section
namespace BSD.Common.Law
variable {G:Type*} [Group G] [Finite G]
def subgroup (S:Subgroup G):Law G:=coset S 1
lemma subgroup_apply (S:Subgroup G) (x:G) [Decidable (x∈S)]:
  subgroup S x=if x∈S then (Nat.card S:ℝ)⁻¹ else 0:=by
 classical
 simp [subgroup,coset_apply]
@[simp] lemma subgroup_bot:subgroup (⊥:Subgroup G)=point 1:=by
 classical
 apply Law.ext; intro x
 simp [subgroup_apply,point_apply]
end BSD.Common.Law
namespace BSD
open Common
variable {F:Type} [Field F] [NumberField F] [Places F]
namespace FPlace
variable (K:Type) [Field K] [NumberField K] [Algebra K F] (w:FPlace F)
def ramDist (r:ℝ):Law Gal(F/K):=
 Law.subgroup (w.upper K r)
variable [IsGalois K F]
def frobDist (j:ℤ):Law Gal(F/K):=
 Law.coset (w.inertiaOver K) (w.frobOver K ^ j)
@[simp] lemma frobDist_zero:
  w.frobDist K 0=Law.subgroup (w.inertiaOver K):=by
 simp [frobDist,Law.subgroup]
end FPlace
namespace Common
variable (F)
lemma nonempty_iPlace:Nonempty (IPlace F):=
 Nonempty.map IPlace.equivInfinite.symm inferInstance
abbrev AbovePrime (p:Nat.Primes):=
 {w:FPlace F // w.below ℚ=ratPlace p}
def ramLaw (p:Nat.Primes) (r:ℝ):Law Gal(F/ℚ):=
 (Law.uniform (AbovePrime F p)).bind (fun w => w.1.ramDist ℚ r)
def archLaw:Law Gal(F/ℚ):=
 letI:=nonempty_iPlace F
 (Law.uniform (IPlace F)).map (fun w => w.conjOver ℚ)
def frobLaw [IsGalois ℚ F] (p:Nat.Primes) (j:ℤ):Law Gal(F/ℚ):=
 (Law.uniform (AbovePrime F p)).bind (fun w => w.1.frobDist ℚ j)
variable {F}
variable {V:Type*} [AddCommMonoid V] [Module ℝ V]
lemma expect_ramLaw (p:Nat.Primes) (r:ℝ) (f:Gal(F/ℚ) → V):
  (ramLaw F p r).expect f =
   (Nat.card (AbovePrime F p):ℝ)⁻¹ •
    ∑ w:AbovePrime F p,(w.1.ramDist ℚ r).expect f:=by
 rw [ramLaw,Law.expect_bind,Law.expect_uniform]
lemma expect_archLaw [Fintype (IPlace F)] (f:Gal(F/ℚ) → V):
  (archLaw F).expect f =
   (Nat.card (IPlace F):ℝ)⁻¹ • ∑ w:IPlace F,f (w.conjOver ℚ):=by
 let:=nonempty_iPlace F
 simp [archLaw,Law.expect_uniform]
lemma expect_frobLaw [IsGalois ℚ F] (p:Nat.Primes) (j:ℤ) (f:Gal(F/ℚ) → V):
  (frobLaw F p j).expect f =
   (Nat.card (AbovePrime F p):ℝ)⁻¹ •
    ∑ w:AbovePrime F p,(w.1.frobDist ℚ j).expect f:=by
 rw [frobLaw,Law.expect_bind,Law.expect_uniform]
end Common
end BSD
end
section
open MeasureTheory Set
open scoped Classical
namespace BSD.Common
variable {G H:Type*} [Group G] [Group H]
section
variable [Finite G] [Finite H]
lemma Law.map_coset (φ:G →* H) (S:Subgroup G) (g:G):
  (coset S g).map φ=coset (S.map φ) (φ g):=by
 let φ':S →* S.map φ:=φ.subgroupMap S
 have hs:Function.Surjective φ':=by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩
 rw [coset,coset, ← map_uniform_of_surjective φ' hs,map_map,map_map]
 congr 1
 funext x
 exact map_mul φ _ _
lemma Law.map_subgroup (φ:G →* H) (S:Subgroup G):
  (subgroup S).map φ=subgroup (S.map φ):=by
 rw [subgroup,map_coset,map_one]; rfl
lemma Law.subgroup_bot_apply {g:G} (hg:g≠1):
  subgroup ⊥ g=0:=by simp [point_apply,hg]
end
namespace Herbrand
def mass [Finite G] (U:ℝ → Subgroup G) (g:G):ℝ:=
 ∫ r in Ioi (-1:ℝ),Law.subgroup (U r) g
namespace IsUpper
variable {U:ℝ → Subgroup G}
lemma integrable_mass [Finite G] (h:IsUpper U) {g:G} (hg:g≠1):
  IntegrableOn (fun r ↦ Law.subgroup (U r) g) (Ioi (-1:ℝ)):=
 h.integrableOn_Ioi (fun S ↦ Law.subgroup S g) (Law.subgroup_bot_apply hg) _
lemma integral_expect [Fintype G] (h:IsUpper U)
  {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f:G → E) (hf:f 1=0):
  ∫ r in Ioi (-1:ℝ),(Law.subgroup (U r)).expect f =
   ∑ g,mass U g•f g:=by
 simp_rw [Law.expect_eq]
 rw [integral_finsetSum]
 · refine Finset.sum_congr rfl (fun g _ ↦ ?_)
   rw [integral_smul_const]
   rfl
 · intro g _
   by_cases hg:g=1
   · simp [hg,hf]
   · exact (h.integrable_mass hg).smul_const _
lemma mass_map [Fintype G] [Finite H] (h:IsUpper U) (φ:G →* H)
  (g:H) (hg:g≠1) [DecidableEq H]:
  mass (fun r ↦ (U r).map φ) g = ∑ x with φ x=g,mass U x:=by
 simp_rw [mass, ← Law.map_subgroup,Law.map_apply]
 rw [h.integral_expect _ (by simp [hg.symm])]
 simp [Finset.sum_filter,mass]
section
variable [Finite G]
omit [Finite G] in
private lemma comparable (h:IsUpper U) (g x:G):
  (∀ r,g∈U r → x∈U r)∨(∀ r,x∈U r → g∈U r):=by
 by_cases a : ∀ r,g∈U r → x∈U r
 · exact Or.inl a
 push Not at a
 obtain ⟨r,hg,hx⟩:=a
 exact Or.inr fun s hx' ↦ h.anti (le_of_not_ge fun hs ↦ hx (h.anti hs hx')) hg
private lemma mass_le (h:IsUpper U) {g x:G} (hg:g≠1) (hx:x≠1)
  (he : ∀ r,g∈U r → x∈U r):
  mass U g ≤ mass U x := by
 apply integral_mono (h.integrable_mass hg) (h.integrable_mass hx)
 intro r
 by_cases h':g∈U r
 · simp [Law.subgroup_apply,h',he r h']
 · simpa [Law.subgroup_apply,h'] using (Law.subgroup (U r)).nonneg x
private lemma mass_restrict (h:IsUpper U) {g:G} (hg:g≠1) (x:G) [DecidableEq G]:
  ∫ r in Ioi (-1:ℝ),(if g∈U r then Law.subgroup (U r) x else 0) =
   if x=1 then mass U g else min (mass U g) (mass U x):=by
 by_cases a : ∀ r,g∈U r → x∈U r
 · have e (r):(if g∈U r then Law.subgroup (U r) x else 0) =
     Law.subgroup (U r) g:=by
    split
    · rename_i hr; simp [Law.subgroup_apply,hr,a r hr]
    · rename_i hr; simp [Law.subgroup_apply,hr]
   simp_rw [e]
   split
   · rfl
   · rw [min_eq_left (h.mass_le hg ‹_› a)]; rfl
 · have hx:x≠1:=by rintro rfl; exact a (fun _ _ ↦ Subgroup.one_mem _)
   have b:=(h.comparable g x).resolve_left a
   rw [ite_eq_right hx,min_eq_right (h.mass_le hx hg b)]
   apply setIntegral_congr_fun measurableSet_Ioi
   intro r _
   dsimp
   split
   · rfl
   · rename_i hr; simp [Law.subgroup_apply,mt (b r) hr]
private def cut (g:G) (S:Subgroup G):ℝ:=if g∈S then 1 else 0
private lemma integ_cut (h:IsUpper U) {g:G} (hg:g≠1):
  IntegrableOn (cut g∘U) (Ioi (-1:ℝ)):=
 h.integrableOn_Ioi (cut g) (by simp [cut,hg]) _
private lemma length_iff (h:IsUpper U) {g:G} (hg:g≠1)
  {r:ℝ} (hr : -1<r):
  g∈U r ↔ r+1 ≤ ∫ t in Ioi (-1:ℝ),cut g (U t):=by
 let f t:=cut g (U t)
 have split (s : ℝ) (hs : -1 ≤ s) :
   (∫ t in Ioi (-1:ℝ),cut g (U t)) =
   (∫ t in Ioc (-1) s,f t) + ∫ t in Ioi s,f t:=by
  rw [← Ioc_union_Ioi_eq_Ioi hs]
  exact setIntegral_union (by grind) measurableSet_Ioi
   ((h.integ_cut hg).mono_set Ioc_subset_Ioi_self)
   ((h.integ_cut hg).mono_set (Ioi_subset_Ioi hs))
 have length (s : ℝ) (hs : -1 ≤ s) :
   (∫ _t in Ioc (-1) s,(1:ℝ))=s+1:=by
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (by linarith)]
  simp
 constructor
 · intro a
   rw [split r hr.le,setIntegral_congr_fun measurableSet_Ioc
    (g:=fun _ ↦ (1:ℝ)) (show EqOn f _ (Ioc (-1) r) from fun _ ht ↦
     ite_eq_left (h.anti ht.2 a)),length r hr.le]
   refine le_add_of_nonneg_right (integral_nonneg fun _ ↦ ?_)
   simp only [f,cut]; split <;> norm_num
 · contrapose!
   intro a
   obtain ⟨s₀,hs₀,he⟩:=h.locally_left r
   obtain ⟨s,hs,hs'⟩:=exists_between (max_lt hs₀ hr)
   obtain ⟨hs₁,hs₂⟩:=max_lt_iff.mp hs
   have b:g∉U s:=by rw [he s ⟨hs₁,hs'.le⟩]; exact a
   rw [split s hs₂.le,setIntegral_congr_fun measurableSet_Ioi
    (g:=fun _ ↦ (0:ℝ)) (show EqOn f _ (Ioi s) from fun t ht ↦
     ite_eq_right (fun hm ↦ b (h.anti (le_of_lt ht) hm))),integral_zero,add_zero]
   apply lt_of_le_of_lt _ (show s+1<r+1 from by linarith)
   rw [← length s hs₂.le]
   refine integral_mono (h.integrableOn_Ioc (cut g) _ _) (integrable_const _) ?_
   intro
   simp only [f,cut]; split <;> norm_num
end
lemma mem_iff [Fintype G] (h:IsUpper U) {g:G} (hg:g≠1)
  {r:ℝ} (hr : -1<r) [DecidableEq G]:
  g∈U r ↔ r+1 ≤ ∑ x:G,
   if x=1 then mass U g else min (mass U g) (mass U x):=by
 rw [h.length_iff hg hr]
 have e (S:Subgroup G):
   cut g S = ∑ x,if g∈S then Law.subgroup S x else 0:=by
  by_cases hg:g∈S <;> simp [hg,cut]
 simp_rw [e]
 rw [integral_finsetSum]
 · simp_rw [h.mass_restrict hg]
 · exact fun x _ ↦ h.integrableOn_Ioi (fun S ↦ if g∈S then Law.subgroup S x else 0) (by simp [hg]) _
lemma eq_of_mass [Finite G] (h:IsUpper U) {V:ℝ → Subgroup G} (h':IsUpper V)
  (he : ∀ g≠1,mass U g=mass V g):
  U=V:=by
 let:=Fintype.ofFinite G
 have help (r:ℝ) (hr : -1<r):U r=V r:=by
  ext g
  by_cases hg:g=1
  · simp [hg]
  rw [h.mem_iff hg hr,h'.mem_iff hg hr,he g hg]
  apply iff_of_eq; congr 1
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  split
  · rfl
  · rw [he x ‹_›]
 funext r
 by_cases hr:r≤0
 · rw [h.nonpos hr,h'.nonpos hr]; exact help _ (by norm_num)
 exact help _ (by linarith)
end IsUpper
def jump (L:ℕ → Subgroup G) (g:G):ℕ:=sInf {i | g∉L i}
@[simp] lemma jump_one (L:ℕ → Subgroup G):jump L 1=0:=by
 simp [jump]
lemma jump_of_notMem {L:ℕ → Subgroup G} {g:G} (h:g∉L 0):
  jump L g=0:=
 Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0∈{i | g∉L i} from h))
namespace IsLower
variable {L:ℕ → Subgroup G}
lemma lt_jump (h:IsLower L) {g:G} (hg:g≠1) (i:ℕ):
  i<jump L g ↔ g∈L i:=by
 have hn:g∉L (jump L g):=by
  obtain ⟨n,hn⟩:=h.eventually_bot.exists
  exact Nat.sInf_mem (show {i | g∉L i}.Nonempty from ⟨n,by simpa [hn]⟩)
 constructor
 · intro a
   by_contra b
   exact a.not_ge (Nat.sInf_le (show i∈{i | g∉L i} from b))
 · intro a
   exact lt_of_not_ge fun b ↦ hn (h.anti b a)
lemma mass_eq [Finite G] (h:IsLower L) {g:G} (hg:g≠1):
  mass (upper L) g=(jump L g:ℝ)/Nat.card (L 0):=by
 rw [mass,h.integral (fun S ↦ Law.subgroup S g) (Law.subgroup_bot_apply hg),
  tsum_eq_sum (s:=Finset.range (jump L g))]
 · rw [Finset.sum_congr rfl (g:=fun _ ↦ (Nat.card (L 0):ℝ)⁻¹)]
   · simp [div_eq_mul_inv]
   · intro i hi
     rw [Law.subgroup_apply,ite_eq_left ((h.lt_jump hg i).mp (Finset.mem_range.mp hi)),smul_eq_mul]
     have:(Nat.card (L i):ℝ)≠0:=by simp [NeZero.ne]
     field_simp
 · intro i hi
   rw [Law.subgroup_apply,ite_eq_right (by rwa [← h.lt_jump hg, ← Finset.mem_range]),smul_zero]
end IsLower
end Herbrand
end BSD.Common
end
section
open NumberField IsDedekindDomain Module Polynomial
open BSD.Common.Herbrand
namespace BSD.FPlace
variable (K:Type) [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
 (w:FPlace L)
section Total
variable (ht:w.ramificationIdx K=finrank K L)
include ht
lemma total_eq:
  (asIdeal (w.below K)).map (algebraMap (𝓞 K) (𝓞 L))=(w.asIdeal)^finrank K L∧(w.below K).q=w.q:=by
 have he:(asIdeal (w.below K)).ramificationIdx' (w.asIdeal)=finrank K L:=
  (Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.below K).toPrime.ne_bot).trans ht
 have hdvd:(w.asIdeal)^(finrank K L)∣(asIdeal (w.below K)).map (algebraMap (𝓞 K) (𝓞 L)):=
  Ideal.dvd_iff_le.mpr (he ▸ Ideal.le_pow_ramificationIdx')
 obtain ⟨J,hJ⟩:=hdvd
 have hh:=congrArg Ideal.absNorm hJ
 rw [Ideal.absNorm_algebraMap,map_mul,map_pow,
  ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, ← q_eq, ← q_eq] at hh
 have hpos:0<(w.below K).q^finrank K L:=
  pow_pos ((w.below K).one_lt_q.trans' zero_lt_one) _
 have hq:(w.below K).q^finrank K L=w.q^finrank K L:=
  le_antisymm (Nat.pow_le_pow_left (w.q_below_le K) _) (Nat.le_of_dvd hpos ⟨_,hh⟩)
 rw [← hq] at hh
 have:J=⊤:=Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hpos.ne' (hh.symm.trans (mul_one _).symm))
 exact ⟨by rw [hJ,this,← Ideal.one_eq_top,mul_one],(Nat.pow_left_inj Module.finrank_pos.ne').mp hq⟩
private lemma lift_residue (x:𝓞 L):
  ∃ a,x-algebraMap (𝓞 K) (𝓞 L) a∈(w.asIdeal):=by
 let:=Fintype.ofFinite (𝓞 K ⧸ (asIdeal (w.below K)))
 let:=Fintype.ofFinite (𝓞 L ⧸ (w.asIdeal))
 let:=Ideal.Quotient.field (asIdeal (w.below K))
 let f:=algebraMap (𝓞 K ⧸ (asIdeal (w.below K))) (𝓞 L ⧸ (w.asIdeal))
 have hf:Function.Bijective f:=by
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
   ← Nat.card_eq_fintype_card]
  refine ⟨f.injective, ?_⟩
  have h:=(w.total_eq K ht).2
  rw [q_eq,q_eq] at h
  simpa only [Ideal.absNorm_apply,Submodule.cardQuot_apply] using h
 obtain ⟨a,ha⟩:=hf.2 (Ideal.Quotient.mk _ x)
 obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective a
 exact ⟨b,Ideal.Quotient.eq.mp ha.symm⟩
open scoped Algebra
variable {π:𝓞 L} (h₁:π∈w.asIdeal) (h₂:π∉w.asIdeal^2)
include h₁ h₂
private lemma span_total (n:ℕ) (x:𝓞 L):
  ∃ y∈(𝓞 K)[π],x-y∈(w.asIdeal)^n:=by
 induction n generalizing x with
 | zero => exact ⟨0,zero_mem _,by simp⟩
 | succ n ih =>
   obtain ⟨a,ha⟩:=lift_residue K w ht x
   let J:=Ideal.span {π}
   have h:(w.asIdeal)^1∣J:=by rw [pow_one,Ideal.dvd_iff_le]; exact (Ideal.span_singleton_le_iff_mem _).mpr h₁
   have hn : ¬ (w.asIdeal)^(1+1)∣J:=
    (Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem _)).not.mpr h₂
   have hJ:(w.asIdeal)^(n+1)⊔J=(w.asIdeal):=by
    rw [Ideal.irreducible_pow_sup_of_ge w.toPrime.irreducible (n+1),
     multiplicity_eq_of_dvd_of_not_dvd h hn,pow_one]
    · rw [emultiplicity_eq_of_dvd_of_not_dvd h hn]; exact_mod_cast n.succ_pos
   obtain ⟨b,hb,c,hc,e⟩:=Submodule.mem_sup.mp (hJ.symm.le ha)
   obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp hc
   obtain ⟨y,hy,he⟩:=ih z
   refine ⟨algebraMap (𝓞 K) _ a+π*y,add_mem (Subalgebra.algebraMap_mem _ _)
    (mul_mem (Algebra.self_mem_adjoin_singleton _ _) hy), ?_⟩
   rw [← sub_sub, ← e,add_sub_assoc, ← mul_sub]
   apply add_mem hb
   rw [pow_succ']
   exact Ideal.mul_mem_mul h₁ he
open scoped Pointwise in
lemma total_monogenic:
  ∃ a:𝓞 K,algebraMap (𝓞 K) (𝓞 L) a∉(w.asIdeal) ∧
   ∀ x:𝓞 L,algebraMap (𝓞 K) (𝓞 L) a*x∈(𝓞 K)[π]:=by
 have h:⊤≤(𝓞 K)[π].toSubmodule⊔(asIdeal (w.below K))•⊤:=by
  rw [Ideal.smul_top_eq_map,(w.total_eq K ht).1]
  intro x _
  obtain ⟨y,hy,he⟩:=span_total K w ht h₁ h₂ (finrank K L) x
  exact Submodule.mem_sup.mpr ⟨y,hy,_,he,add_sub_cancel _ _⟩
 obtain ⟨a,ha,he⟩:=Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
  Module.Finite.fg_top le_rfl h
 refine ⟨a, ?_,fun x ↦ ?_⟩
 · intro hx
   rw [asIdeal_below] at ha
   change algebraMap _ _ (a-1)∈(w.asIdeal) at ha
   rw [map_sub,map_one] at ha
   exact Ideal.IsPrime.ne_top' (Ideal.eq_top_iff_one _ |>.mpr (by simpa using sub_mem hx ha))
 · rw [← Algebra.smul_def]
   exact he (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
lemma mem_lower_total (σ:Gal(L/K)) (i:ℕ):
  σ∈w.lower K i ↔ π-σ•π∈(w.asIdeal)^(i+1):=by
 constructor
 · intro h
   rw [← neg_sub (σ•π)]
   apply neg_mem
   exact h π
 intro h
 let q:=Ideal.Quotient.mk ((w.asIdeal)^(i+1))
 have hs (a:𝓞 K):σ•algebraMap _ (𝓞 L) a=algebraMap _ _ a:=
  Subtype.ext (σ.commutes (a:K))
 have key (y) (hy:y∈(𝓞 K)[π]):q (σ•y)=q y:=by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl:=Set.mem_singleton_iff.mp hx
    exact (Ideal.Quotient.eq.mpr h).symm
  | algebraMap => rw [hs]
  | add x y _ _ a b => rw [smul_add,map_add,map_add,a,b]
  | mul x y _ _ a b => rw [smul_mul',map_mul,map_mul,a,b]
 obtain ⟨a,ha,he⟩:=w.total_monogenic K ht h₁ h₂
 intro x
 have hx:=Ideal.Quotient.eq.mp (key _ (he x))
 rw [smul_mul',hs, ← mul_sub] at hx
 exact (Ideal.IsPrime.mul_mem_pow _ hx).resolve_left ha
lemma ne_total (σ:Gal(L/K)) (h:σ≠1):π-σ•π≠0:=by
 obtain ⟨i,hi⟩:=(w.isLower K).eventually_bot.exists
 intro he
 have:σ∈w.lower K i:=(w.mem_lower_total K ht h₁ h₂ σ i).mpr (by simp [he])
 exact h (Subgroup.mem_bot.mp (hi.le this))
variable [IsGalois K L]
lemma minpoly_total:
  K[(π:L)]=⊤ ∧
   (minpoly K (π:L)).map (algebraMap K L) =
    ∏ σ:Gal(L/K),(X-C (σ (π:L))):=by
 let r (σ:Gal(L/K)):=σ (π:L)
 have hr:Function.Injective r:=by
  intro σ τ h
  by_contra hne
  apply w.ne_total K ht h₁ h₂ (σ⁻¹*τ) (mt inv_mul_eq_one.mp hne)
  apply sub_eq_zero.mpr
  exact Subtype.ext (σ.injective (by
   change σ π=σ (σ.symm (τ π))
   simpa only [AlgEquiv.apply_symm_apply] using h))
 let f:=(minpoly K (π:L)).map (algebraMap K L)
 have hi:IsIntegral K (π:L):=Algebra.IsIntegral.isIntegral _
 have hm:f.Monic:=(minpoly.monic hi).map _
 have hc:(Finset.univ.val.map r).card=finrank K L:=by
  simp [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
 have hd:f.roots.card≤(minpoly K (π:L)).natDegree:=
  (card_roots' f).trans natDegree_map_le
 have he:f.roots=Finset.univ.val.map r:=by
  symm
  refine Multiset.eq_of_le_of_card_le ?_ ((hd.trans (minpoly.natDegree_le _)).trans_eq hc.symm)
  rw [Multiset.le_iff_subset (Finset.univ.nodup.map hr)]
  intro x hx
  obtain ⟨σ,_,rfl⟩:=Multiset.mem_map.mp hx
  rw [mem_roots hm.ne_zero]
  rw [IsRoot.def]
  unfold f r
  rw [eval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero]
 constructor
 · rw [← IntermediateField.adjoin_toSubalgebra]
   have hh:=IntermediateField.adjoin.finrank hi
   rw [he,hc] at hd
   apply Subalgebra.toSubmodule_injective
   apply Submodule.eq_top_of_finrank_eq
   exact hh.trans (le_antisymm (minpoly.natDegree_le _) hd)
 · have hs:f.Splits:=IsGalois.splits K (π:L)
   calc f=_:=hs.eq_prod_roots_of_monic hm
      _=_:=by rw [he,Multiset.map_map]; rfl
lemma derivative_total [DecidableEq Gal(L/K)]:
  aeval π (derivative (minpoly (𝓞 K) π)) =
   ∏ σ∈(Finset.univ:Finset Gal(L/K)).erase 1,(π-σ•π):=by
 have hh:(minpoly (𝓞 K) π).map (algebraMap (𝓞 K) L) =
   ∏ σ:Gal(L/K),(X-C (σ (π:L))):=by
  have hi:IsIntegral (𝓞 K) π:=Algebra.IsIntegral.isIntegral _
  rw [IsScalarTower.algebraMap_eq _ K L, ← Polynomial.map_map,
   ← minpoly.isIntegrallyClosed_eq_field_fractions K L hi]
  exact (w.minpoly_total K ht h₁ h₂).2
 apply Subtype.ext
 rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1),AlgEquiv.one_apply] at hh
 change (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L) _ =
  algebraMap (𝓞 L) L _
 rw [← aeval_algHom_apply, ← eval_map_algebraMap, ← derivative_map,hh,
  derivative_mul]
 simp [eval_prod]
 rfl
lemma emult_total:
  emultiplicity (w.asIdeal) (differentIdeal (𝓞 K) (𝓞 L))=(↑(∑ σ,jump (w.lower K) σ):ℕ∞):=by
 classical
 have hp:=Ideal.prime_of_isPrime w.toPrime.ne_bot inferInstance
 have hc:emultiplicity (w.asIdeal) (conductor (𝓞 K) π)=0:=by
  obtain ⟨a,ha,he⟩:=w.total_monogenic K ht h₁ h₂
  rw [emultiplicity_eq_zero,Ideal.dvd_iff_le]
  exact fun h ↦ ha (h (mem_conductor_iff.mpr he))
 rw [← zero_add (emultiplicity _ _), ← hc, ← emultiplicity_mul hp,
  conductor_mul_differentIdeal _ K L _ (w.minpoly_total K ht h₁ h₂).1,
  w.derivative_total K ht h₁ h₂, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1),
  jump_one,add_zero]
 generalize hs:Finset.univ.erase (1:Gal(L/K))=s
 have hs':1∉s:=by simp [← hs]
 clear hs
 induction s using Finset.induction_on with
 | empty => simpa using emultiplicity_eq_zero.mpr (mt isUnit_of_dvd_one hp.not_isUnit)
 | @insert σ s h ih =>
   simp only [Finset.mem_insert,not_or] at hs'
   rw [Finset.prod_insert h, ← Ideal.span_singleton_mul_span_singleton,
    emultiplicity_mul hp,Finset.sum_insert h,ih hs'.2,Nat.cast_add]
   congr 1
   apply emultiplicity_eq_of_dvd_of_not_dvd
   · cases hj:jump (w.lower K) σ with
     | zero => simp
     | succ j =>
       rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,
        ← w.mem_lower_total K ht h₁ h₂, ← (w.isLower K).lt_jump (Ne.symm hs'.1),hj]
       exact j.lt_succ_self
   · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,
      ← w.mem_lower_total K ht h₁ h₂, ← (w.isLower K).lt_jump (Ne.symm hs'.1)]
     exact lt_irrefl _
end Total
section Tower
variable (E:Type) [Field E] [NumberField E] [Places E]
 [Algebra K E] [Algebra E L] [IsScalarTower K E L]
omit [Places K] in
lemma emult_tower (he:(w.below E).ramificationIdx K=1):
  emultiplicity (w.asIdeal) (differentIdeal (𝓞 K) (𝓞 L)) =
   emultiplicity (w.asIdeal) (differentIdeal (𝓞 E) (𝓞 L)):=by
 have h:
   emultiplicity (w.asIdeal) ((differentIdeal (𝓞 K) (𝓞 E)).map (algebraMap (𝓞 E) (𝓞 L)))=0:=by
  rw [emultiplicity_eq_zero,Ideal.dvd_iff_le,Ideal.map_le_iff_le_comap]
  change ¬ _≤(w.asIdeal).under _
  rw [← asIdeal_below, ← Ideal.dvd_iff_le,not_dvd_differentIdeal_iff,
   ← Ideal.ramificationIdx_eq_one_iff]
  exact he
 rw [differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 E),
  emultiplicity_mul (Ideal.prime_of_isPrime w.toPrime.ne_bot inferInstance),h,add_zero]
end Tower
omit [NumberField K] [Places K] in
lemma jump_of_not_mem (σ) (h:σ∉w.inertiaOver K):jump (w.lower K) σ=0:=
 jump_of_notMem (by rw [lower]; simp only [Nat.reduceAdd,pow_one]; exact h)
variable [IsGalois K L]
lemma hilbert:
  multiplicity (w.asIdeal) (differentIdeal (𝓞 K) (𝓞 L)) = ∑ σ,jump (w.lower K) σ:=by
 classical
 let E:=IntermediateField.fixedField (w.inertiaOver K)
 have:IsGalois E L:=IsGalois.tower_top_of_isGalois K E L
 have he:E.fixingSubgroup=w.inertiaOver K:=IntermediateField.fixingSubgroup_fixedField _
 let e:=E.fixingSubgroupEquiv
 have ti:w.inertiaOver E=⊤:=by
  apply eq_top_iff.mpr
  intro τ _
  exact he.le (e.symm τ).2
 have hn:w.ramificationIdx K=finrank E L:=by
  rw [← card_inertiaOver, ← he,Nat.card_congr e.toEquiv,IsGalois.card_aut_eq_finrank]
 have ht:w.ramificationIdx E=finrank E L:=by
  rw [← card_inertiaOver,ti,Subgroup.card_top,IsGalois.card_aut_eq_finrank]
 have hu:(w.below E).ramificationIdx K=1:=by
  apply mul_right_cancel₀ (w.ramificationIdx_pos E).ne'
  rw [← ramificationIdx_tower,one_mul,ht,hn]
 obtain ⟨π,h₁,h₂⟩:=Ideal.exists_mem_pow_notMem_pow_succ _
  w.toPrime.ne_bot Ideal.IsPrime.ne_top' 1
 rw [pow_one] at h₁
 rw [multiplicity,w.emult_tower K E hu,w.emult_total E ht h₁ h₂]
 have hz : ∑ σ:{σ // σ∉E.fixingSubgroup},jump (w.lower K) σ=0:=
  Finset.sum_eq_zero fun σ _ ↦ w.jump_of_not_mem K _ (fun h ↦ σ.2 (he.ge h))
 rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ E.fixingSubgroup),hz,add_zero]
 exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ ↦ rfl)
end BSD.FPlace
end
namespace BSD.P2
section
abbrev Qbar:=AlgebraicClosure ℚ
abbrev GQ:=GalAbs ℚ
open NumberField
structure Level where
 field:FiniteGaloisIntermediateField ℚ Qbar
 isTotallyComplex:IsTotallyComplex field
namespace Level
abbrev toIntermediateField (F:Level):IntermediateField ℚ Qbar:=
 F.field.toIntermediateField
instance:CoeSort Level Type:=⟨fun F => F.field⟩
instance (F:Level):IsTotallyComplex F:=F.isTotallyComplex
abbrev G (F:Level):=Gal(F/ℚ)
instance (F:Level):IsGalois ℚ F:=F.field.isGalois
instance (F:Level):NumberField F:=NumberField.of_module_finite ℚ _
def res (F:Level):GQ →* F.G:=AlgEquiv.restrictNormalHom F
lemma surjective_res (F:Level):Function.Surjective F.res:=
 AlgEquiv.restrictNormalHom_surjective Qbar
lemma ext {F L:Level} (h:F.field=L.field):F=L:=by
 cases F; cases L; cases h; rfl
lemma field_injective:Function.Injective field:=fun _ _ => ext
instance:PartialOrder Level:=PartialOrder.lift field field_injective
instance:Max Level where
 max F L:=
  { field:=F.field⊔L.field
    isTotallyComplex:=by
     let:Algebra F (F.field⊔L.field:FiniteGaloisIntermediateField ℚ Qbar):=
      (IntermediateField.inclusion le_sup_left).toAlgebra
     exact isTotallyComplex_of_algebra F _ }
instance:SemilatticeSup Level:=
 field_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)
lemma le_iff {F L:Level}:F≤L ↔ F.toIntermediateField≤L.toIntermediateField:=
 Iff.rfl
@[simp] lemma field_sup (F L:Level):(F⊔L).field=F.field⊔L.field:=rfl
variable {F L M:Level}
def incl (h:F≤L):F →ₐ[ℚ] L:=IntermediateField.inclusion h
def restr (h:F≤L):L.G →* F.G:=
 letI:Algebra F L:=(incl h).toAlgebra
 AlgEquiv.restrictNormalHom F
@[simp] lemma coe_incl (h:F≤L) (x:F):
  (incl h x:Qbar)=x:=rfl
lemma continuous_res (F:Level):Continuous F.res:=
 InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField
@[simp] lemma coe_res (g:GQ) (x:F):(F.res g x:Qbar)=g x:=
 AlgEquiv.restrictNormalHom_apply F.toIntermediateField g x
lemma incl_restr (h:F≤L) (g:L.G) (x:F):incl h ((restr h g) x)=g (incl h x):=by
 let:Algebra F L:=(incl h).toAlgebra
 exact AlgEquiv.restrictNormal_commutes g F x
lemma coe_restr (h:F≤L) (g:L.G) (x:F):
  ((restr h g) x:Qbar)=(g (incl h x):Qbar):=by
 rw [← incl_restr]; rfl
@[simp] lemma restr_res (h:F≤L) (g:GQ):restr h (L.res g)=F.res g:=by
 ext x; rw [coe_restr,coe_res,coe_res,coe_incl]
lemma surjective_restr (h:F≤L):Function.Surjective (restr h):=by
 rintro x
 obtain ⟨g,rfl⟩:=surjective_res F x
 exact ⟨_,restr_res h g⟩
@[simp] lemma restr_rfl (h:F≤F) (x:F.G):restr h x=x:=by
 obtain ⟨g,rfl⟩:=surjective_res F x; rw [restr_res]
@[simp] lemma restr_trans (h:F≤L) (k:L≤M) (x:M.G):
  restr h (restr k x)=restr (h.trans k) x:=by
 obtain ⟨g,rfl⟩:=surjective_res M x; simp
lemma exists_mem (x:Qbar) : ∃ F:Level,x∈F.toIntermediateField:=by
 obtain ⟨i,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:Qbar) (by decide:0<2)
 let L:=FiniteGaloisIntermediateField.adjoin ℚ ({x,i}:Set Qbar)
 have hin:=FiniteGaloisIntermediateField.subset_adjoin ℚ ({x,i}:Set Qbar)
 have h:IsTotallyComplex L:=by
  let j:L:=⟨i,hin (by simp)⟩
  have hj:j^2 = -1:=Subtype.ext hi
  constructor
  intro w
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  let f:=InfinitePlace.embedding_of_isReal hw
  have hx:f j^2 = -1:=by rw [← map_pow,hj,map_neg,map_one]
  exact not_le.mpr (by norm_num:(-1:ℝ)<0) (hx ▸ sq_nonneg (f j))
 exact ⟨⟨L,h⟩,hin (by simp)⟩
instance:Nonempty Level:=(exists_mem 0).nonempty
end Level
instance (k K:Type*) [Field k] [Field K] [Algebra k K]:
  MeasurableSpace Gal(K/k):=borel _
instance (k K:Type*) [Field k] [Field K] [Algebra k K]:
  BorelSpace Gal(K/k):=⟨rfl⟩
instance:Countable Qbar:=Set.countable_univ_iff.mp <|
 (Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x
instance:SecondCountableTopology GQ:=by
 choose F hF using Level.exists_mem
 let f (g:GQ) (x:Qbar):(F x).G:=(F x).res g
 have hc:Continuous f:=continuous_pi fun x => (F x).continuous_res
 have hj:Function.Injective f:=by
  intro g h he
  ext x
  let y:F x:=⟨x,hF x⟩
  have hres:(F x).res g=(F x).res h:=congrFun he x
  exact (Level.coe_res g y).symm.trans (by rw [hres,Level.coe_res])
 exact (hc.isClosedEmbedding hj).isEmbedding.secondCountableTopology
end
section
abbrev TimeAxis:=TimeType GQ
namespace Level
variable (F:Level)
abbrev degree:=Module.finrank ℚ F
lemma degree_pos:0<F.degree:=Module.finrank_pos
lemma card_G:Nat.card F.G=F.degree:=IsGalois.card_aut_eq_finrank ℚ F
abbrev Time:=TimeType F.G
def resTime:TimeAxis →* F.Time:=TimeType.map F.res
@[simp] lemma resTime_t (z):(F.resTime z).t=z.t:=rfl
@[simp] lemma resTime_g (z):(F.resTime z).g=F.res z.g:=rfl
@[simp] lemma resTime_mk (t g):F.resTime ⟨t,g⟩=⟨t,F.res g⟩:=rfl
lemma continuous_resTime:Continuous F.resTime:=
 TimeType.continuous_map F.continuous_res
lemma surjective_resTime:Function.Surjective F.resTime:=by
 rintro ⟨t,g⟩
 obtain ⟨g,rfl⟩:=F.surjective_res g
 exact ⟨⟨t,g⟩,rfl⟩
variable {F} {L M:Level}
def restrTime (h:F≤L):L.Time →* F.Time:=TimeType.map (restr h)
@[simp] lemma restrTime_t (h:F≤L) (z):(restrTime h z).t=z.t:=rfl
@[simp] lemma restrTime_g (h:F≤L) (z):(restrTime h z).g=restr h z.g:=rfl
@[simp] lemma restrTime_mk (h:F≤L) (t g):restrTime h ⟨t,g⟩=⟨t,restr h g⟩:=rfl
@[simp] lemma restrTime_resTime (h:F≤L) (z):
  restrTime h (L.resTime z)=F.resTime z:=TimeType.ext rfl (restr_res h _)
@[simp] lemma restrTime_rfl (h:F≤F) (z):restrTime h z=z:=
 TimeType.ext rfl (restr_rfl h _)
@[simp] lemma restrTime_trans (h:F≤L) (k:L≤M) (z):
  restrTime h (restrTime k z)=restrTime (h.trans k) z:=
 TimeType.ext rfl (restr_trans h k _)
lemma continuous_restrTime (h:F≤L):Continuous (restrTime h):=
 TimeType.continuous_map continuous_of_discreteTopology
end Level
structure TimeCell where
 F:Level
 g:F.G
 a:ℝ
 b:ℝ
 lt:a<b
namespace TimeCell
variable (c:TimeCell)
def dur:=c.b-c.a
def mass:=c.dur/(c.F.degree:ℝ)
def mid:=(c.a+c.b)/2
def center:TimeAxis:=⟨c.mid,(c.F.surjective_res c.g).choose⟩
def set:Set TimeAxis:={z | z.t∈Set.Ico c.a c.b∧c.F.res z.g=c.g}
def localSet:Set c.F.Time:={z | z.t∈Set.Ico c.a c.b∧z.g=c.g}
def Refines (d:TimeCell):Prop:=d.F≤c.F∧c.set⊆d.set
def translate (u:TimeAxis):TimeCell:=
 ⟨c.F,c.g*c.F.res u.g,c.a+u.t,c.b+u.t,by gcongr; exact c.lt⟩
lemma dur_pos:0<c.dur:=sub_pos.mpr c.lt
lemma mass_pos:0<c.mass:=div_pos c.dur_pos (by exact_mod_cast c.F.degree_pos)
@[simp] lemma center_t:c.center.t=c.mid:=rfl
@[simp] lemma res_center_g:c.F.res c.center.g=c.g:=(c.F.surjective_res _).choose_spec
lemma mem_set (z):z∈c.set ↔ z.t∈Set.Ico c.a c.b∧c.F.res z.g=c.g:=Iff.rfl
end TimeCell
end
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BSD.P2
namespace TimeCell
variable (c:TimeCell)
def band (s:Set ℝ):Set TimeAxis:={z | z.t∈s∧c.F.res z.g=c.g}
lemma mem_band {s:Set ℝ} {z:TimeAxis}:
  z∈c.band s ↔ z.t∈s∧c.F.res z.g=c.g:=Iff.rfl
lemma set_eq_band:c.set=c.band (Ico c.a c.b):=rfl
lemma a_lt_mid:c.a<c.mid:=by unfold mid; linarith [c.lt]
lemma mid_lt_b:c.mid<c.b:=by unfold mid; linarith [c.lt]
@[simp] lemma center_mem:c.center∈c.set:=
 ⟨⟨c.a_lt_mid.le,c.mid_lt_b⟩,c.res_center_g⟩
lemma nonempty_set:c.set.Nonempty:=⟨_,c.center_mem⟩
lemma resTime_mem_iff (z):c.F.resTime z∈c.localSet ↔ z∈c.set:=Iff.rfl
def fiber:Set GQ:=c.F.res ⁻¹' {c.g}
lemma isClopen_fiber:IsClopen c.fiber:=
 (isClopen_discrete _).preimage c.F.continuous_res
lemma band_eq_preimage (s:Set ℝ):
  c.band s=TimeType.homeo ⁻¹' (s ×ˢ c.fiber):=rfl
lemma measurableSet_band {s:Set ℝ} (hs:MeasurableSet s):MeasurableSet (c.band s):=by
 rw [band_eq_preimage]
 exact (hs.prod c.isClopen_fiber.1.measurableSet).preimage TimeType.homeo.measurable
lemma measurableSet_set:MeasurableSet c.set:=c.measurableSet_band measurableSet_Ico
lemma closure_band (s:Set ℝ):closure (c.band s)=c.band (closure s):=by
 rw [band_eq_preimage,band_eq_preimage, ← Homeomorph.preimage_closure,closure_prod_eq,
  c.isClopen_fiber.isClosed.closure_eq]
lemma interior_band (s:Set ℝ):interior (c.band s)=c.band (interior s):=by
 rw [band_eq_preimage,band_eq_preimage, ← Homeomorph.preimage_interior,interior_prod_eq,
  c.isClopen_fiber.isOpen.interior_eq]
lemma isCompact_band {s:Set ℝ} (hs:IsCompact s):IsCompact (c.band s):=by
 rw [band_eq_preimage,Homeomorph.isCompact_preimage]
 exact hs.prod c.isClopen_fiber.isClosed.isCompact
lemma closure_set:closure c.set=c.band (Icc c.a c.b):=by
 rw [set_eq_band,closure_band,closure_Ico c.lt.ne]
lemma interior_set:interior c.set=c.band (Ioo c.a c.b):=by
 rw [set_eq_band,interior_band,interior_Ico]
lemma mem_closure_set (z):z∈closure c.set ↔ z.t∈Icc c.a c.b∧c.F.res z.g=c.g:=by
 rw [closure_set,mem_band]
lemma mem_interior_set (z):z∈interior c.set ↔ z.t∈Ioo c.a c.b∧c.F.res z.g=c.g:=by
 rw [interior_set,mem_band]
lemma isCompact_closure_set:IsCompact (closure c.set):=by
 rw [closure_set]
 exact c.isCompact_band isCompact_Icc
@[simp] lemma center_mem_interior:c.center∈interior c.set:=by
 rw [mem_interior_set]
 exact ⟨⟨c.a_lt_mid,c.mid_lt_b⟩,c.res_center_g⟩
section Translate
variable (u:TimeAxis)
@[simp] lemma translate_F:(c.translate u).F=c.F:=rfl
@[simp] lemma translate_a:(c.translate u).a=c.a+u.t:=rfl
@[simp] lemma translate_b:(c.translate u).b=c.b+u.t:=rfl
@[simp] lemma translate_dur:(c.translate u).dur=c.dur:=by simp [dur]
@[simp] lemma translate_mass:(c.translate u).mass=c.mass:=by simp [mass]
@[simp] lemma translate_mid:(c.translate u).mid=c.mid+u.t:=by
 rw [mid,mid,translate_a,translate_b]
 ring
@[simp] lemma mul_mem_translate_set (z):z*u∈(c.translate u).set ↔ z∈c.set:=by
 simp [mem_set,translate]
@[simp] lemma mul_mem_closure_translate_set (z):
  z*u∈closure (c.translate u).set ↔ z∈closure c.set:=by
 simp [mem_closure_set,translate]
lemma mem_translate_set (z):z∈(c.translate u).set ↔ z/u∈c.set:=by
 rw [← mul_mem_translate_set c u,div_mul_cancel]
@[simp] lemma disjoint_translate_set (d:TimeCell):
  Disjoint (c.translate u).set (d.translate u).set ↔ Disjoint c.set d.set:=by
 constructor
 · intro h
   rw [Set.disjoint_left]
   exact fun z hz hz' => h.notMem_of_mem_left ((c.mul_mem_translate_set u z).mpr hz)
    ((d.mul_mem_translate_set u z).mpr hz')
 · intro h
   rw [Set.disjoint_left]
   exact fun z hz hz' => h.notMem_of_mem_left ((c.mem_translate_set u z).mp hz)
    ((d.mem_translate_set u z).mp hz')
end Translate
@[simp] lemma refines_self:c.Refines c:=⟨le_rfl,subset_rfl⟩
variable {c} {d e:TimeCell}
private lemma ker_eq (F:Level):F.res.ker=F.toIntermediateField.fixingSubgroup:=by
 ext g
 exact (F.field.mem_fixingSubgroup_iff g).symm
lemma refines_iff_subset:c.Refines d ↔ c.set⊆d.set:=by
 refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
 rw [Level.le_iff, ← InfiniteGalois.fixedField_fixingSubgroup c.F.toIntermediateField,
  IntermediateField.le_iff_le, ← ker_eq, ← ker_eq]
 intro g hg
 rw [MonoidHom.mem_ker] at *
 have hx:=h (show c.center*(⟨0,g⟩:TimeAxis)∈c.set by
  rw [mem_set,TimeType.mul_t,add_zero,TimeType.mul_g,map_mul,hg,mul_one]
  exact c.center_mem)
 have he:=(h c.center_mem).2
 rw [mem_set,TimeType.mul_g,map_mul,he] at hx
 exact mul_left_cancel (hx.2.trans (mul_one _).symm)
lemma Refines.le (h:c.Refines d):d.F≤c.F:=h.1
lemma Refines.subset (h:c.Refines d):c.set⊆d.set:=h.2
lemma Refines.bounds (h:c.Refines d):d.a≤c.a∧c.b≤d.b:=by
 rw [← Ico_subset_Ico_iff c.lt]
 intro t ht
 exact (h.2 (show (⟨t,c.center.g⟩:TimeAxis)∈c.set from ⟨ht,c.res_center_g⟩)).1
lemma Refines.color (h:c.Refines d):Level.restr h.le c.g=d.g:=by
 rw [← c.res_center_g,Level.restr_res]
 exact (h.2 c.center_mem).2
lemma refines_of (h:d.F≤c.F) (ha:d.a≤c.a) (hb:c.b≤d.b)
  (hg:Level.restr h c.g=d.g):c.Refines d:=by
 refine ⟨h,fun z hz => ⟨Ico_subset_Ico ha hb hz.1, ?_⟩⟩
 rw [← Level.restr_res h,hz.2,hg]
lemma Refines.antisymm (h:c.Refines d) (k:d.Refines c):c=d:=by
 have hF:=le_antisymm k.le h.le
 have ha:=le_antisymm k.bounds.1 h.bounds.1
 have hb:=le_antisymm h.bounds.2 k.bounds.2
 have hg:=h.color
 obtain ⟨F,g,a,b,l⟩:=c
 obtain ⟨F',g',a',b',l'⟩:=d
 dsimp at hF ha hb hg
 subst F' a' b'
 rw [Level.restr_rfl] at hg
 cases hg
 rfl
lemma set_injective:Function.Injective TimeCell.set:=by
 intro c d h
 exact (refines_iff_subset.mpr h.subset).antisymm (refines_iff_subset.mpr h.symm.subset)
lemma disjoint_of_le (h:c.b≤d.a):Disjoint c.set d.set:=
 Set.disjoint_left.mpr fun _ hc hd => (hc.1.2.trans_le h).not_ge hd.1.1
lemma disjoint_iff (h:d.F≤c.F):Disjoint c.set d.set ↔
  c.b≤d.a∨d.b≤c.a∨Level.restr h c.g≠d.g:=by
 constructor
 · intro hcd
   by_contra! hn
   obtain ⟨h₁,h₂,hg⟩:=hn
   apply hcd.notMem_of_mem_left (a:=⟨max c.a d.a,c.center.g⟩)
   · exact ⟨⟨le_max_left .., max_lt c.lt h₁⟩,c.res_center_g⟩
   · refine ⟨⟨le_max_right .., max_lt h₂ d.lt⟩, ?_⟩
     change d.F.res c.center.g=d.g
     rw [← Level.restr_res h,c.res_center_g,hg]
 · rintro (h₁ | h₂ | hg)
   · exact disjoint_of_le h₁
   · exact (disjoint_of_le h₂).symm
   rw [Set.disjoint_left]
   intro z hc hd
   apply hg
   rw [← hc.2,Level.restr_res,hd.2]
lemma finite_with_ends (F:Level) {E:Set ℝ} (hE:E.Finite):
  {d:TimeCell | d.F=F∧d.a∈E∧d.b∈E}.Finite:=by
 refine Set.Finite.of_finite_image (f:=fun d => (F.res d.center.g,d.a,d.b)) ?_ ?_
 · apply ((Set.finite_univ (α:=F.G)).prod (hE.prod hE)).subset
   rintro _ ⟨d,hd,rfl⟩
   exact ⟨mem_univ _,hd.2⟩
 · rintro ⟨F',g,a,b,l⟩ ⟨hF,_⟩ ⟨F'',g',a',b',l'⟩ ⟨hF',_⟩ he
   dsimp at hF hF'
   subst F' F''
   simp only [Prod.mk.injEq] at he
   have hg:g=g':=(res_center_g ⟨F,g,a,b,l⟩).symm.trans
    (he.1.trans (res_center_g ⟨F,g',a',b',l'⟩))
   rcases he.2 with ⟨ha,hb⟩
   subst g' a' b'
   rfl
private def Adj (E:Finset ℝ) (a b:ℝ):Prop:=
 a∈E∧b∈E ∧ ∀ x∈E,x≤a∨b≤x
private lemma exists_adj {E:Finset ℝ} {a b t:ℝ} (ha:a∈E) (hb:b∈E) (ht:t∈Ico a b):
  ∃ a' b',Adj E a' b'∧t∈Ico a' b':=by
 obtain ⟨a',ha',hmax⟩:=(E.filter (· ≤ t)).exists_max_image id
  ⟨a,Finset.mem_filter.mpr ⟨ha,ht.1⟩⟩
 obtain ⟨b',hb',hmin⟩:=(E.filter (t < ·)).exists_min_image id
  ⟨b,Finset.mem_filter.mpr ⟨hb,ht.2⟩⟩
 rw [Finset.mem_filter] at ha' hb'
 refine ⟨a',b',⟨ha'.1,hb'.1,?_⟩,ha'.2,hb'.2⟩
 intro x hx
 rcases le_or_gt x t with h | h
 · exact .inl (hmax x (Finset.mem_filter.mpr ⟨hx,h⟩))
 · exact .inr (hmin x (Finset.mem_filter.mpr ⟨hx,h⟩))
private lemma refines_adj {E:Finset ℝ} (h:c.F≤d.F) (ha:c.a∈E) (hb:c.b∈E)
  (hd:Adj E d.a d.b) (hn : ¬ Disjoint d.set c.set):d.Refines c:=by
 rw [disjoint_iff h] at hn
 push Not at hn
 exact refines_of h ((hd.2.2 _ ha).resolve_right hn.1.not_ge)
  ((hd.2.2 _ hb).resolve_left hn.2.1.not_ge) hn.2.2
private lemma exists_grid (F:Level) (s:Finset TimeCell)
  (hs : ∀ c∈s,c.F≤F) (E:Finset ℝ) (hE : ∀ c∈s,c.a∈E∧c.b∈E):
  ∃ t:Finset TimeCell,
   (∀ d∈t,d.F=F∧Adj E d.a d.b ∧ ∃ c∈s,d.Refines c) ∧
   Set.PairwiseDisjoint (t:Set TimeCell) TimeCell.set ∧
   (∀ c∈s, ∀ d∈t,Disjoint d.set c.set∨d.Refines c) ∧
   (∀ c∈s,c.set ⊆ ⋃ d∈t,d.set):=by
 let T:={d:TimeCell | d.F=F∧Adj E d.a d.b ∧ ∃ c∈s,d.Refines c}
 have hT:T.Finite:=(finite_with_ends F E.finite_toSet).subset fun d hd =>
  ⟨hd.1,hd.2.1.1,hd.2.1.2.1⟩
 refine ⟨hT.toFinset,fun d hd => hT.mem_toFinset.mp hd, ?_, ?_, ?_⟩
 · intro c hc d hd hne
   change Disjoint c.set d.set
   obtain ⟨hc,hc',_⟩:=hT.mem_toFinset.mp hc
   obtain ⟨hd,hd',_⟩:=hT.mem_toFinset.mp hd
   by_contra hn
   have r:=refines_adj (hd.trans hc.symm).le hd'.1 hd'.2.1 hc' hn
   have r':=refines_adj (hc.trans hd.symm).le hc'.1 hc'.2.1 hd' (fun h => hn h.symm)
   exact hne (r.antisymm r')
 · intro c hc d hd
   obtain ⟨hd,hd',_⟩:=hT.mem_toFinset.mp hd
   exact or_iff_not_imp_left.mpr
    (refines_adj ((hs _ hc).trans hd.ge) (hE _ hc).1 (hE _ hc).2 hd')
 · intro c hc z hz
   obtain ⟨a,b,hadj,hz'⟩:=exists_adj (hE _ hc).1 (hE _ hc).2 hz.1
   let d:TimeCell:=⟨F,F.res z.g,a,b,hz'.1.trans_lt hz'.2⟩
   have hz':z∈d.set:=⟨hz',rfl⟩
   have hn : ¬ Disjoint d.set c.set:=fun h => h.notMem_of_mem_left hz' hz
   have hr:=refines_adj (d:=d) (hs c hc) (hE _ hc).1 (hE _ hc).2 hadj hn
   exact mem_iUnion₂.mpr ⟨d,hT.mem_toFinset.mpr ⟨rfl,hadj,c,hc,hr⟩,hz'⟩
lemma exists_partition (F:Level) (s:Finset TimeCell)
  (hs : ∀ c∈s,c.F≤F) {ε:ℝ} (hε:0<ε):
  ∃ t:Finset TimeCell,
   (∀ d∈t,d.F=F∧d.dur≤ε ∧ ∃ c∈s,d.Refines c) ∧
   Set.PairwiseDisjoint (t:Set TimeCell) TimeCell.set ∧
   (∀ c∈s, ∀ d∈t,Disjoint d.set c.set∨d.Refines c) ∧
   (∀ c∈s,c.set ⊆ ⋃ d∈t,d.set):=by
 have hK:IsCompact (⋃ c∈s,Icc c.a c.b):=s.isCompact_biUnion fun _ _ => isCompact_Icc
 obtain ⟨k,_,hk,hcover⟩:=hK.finite_cover_balls (half_pos hε)
 let E:=s.image TimeCell.a∪s.image TimeCell.b∪hk.toFinset
 obtain ⟨t,ht,ht'⟩:=exists_grid F s hs E (fun c hc =>
  ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)),
   Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))⟩)
 refine ⟨t, ?_,ht'⟩
 intro d hd
 obtain ⟨hF,hA,c,hc,hr⟩:=ht d hd
 refine ⟨hF, ?_,c,hc,hr⟩
 have hm:d.mid∈Icc c.a c.b:=
  ⟨hr.bounds.1.trans d.a_lt_mid.le,d.mid_lt_b.le.trans hr.bounds.2⟩
 obtain ⟨x,hx,hball⟩:=mem_iUnion₂.mp (hcover (mem_iUnion₂.mpr ⟨c,hc,hm⟩))
 rw [Metric.mem_ball,Real.dist_eq,mid,abs_lt] at hball
 rw [dur]
 rcases hA.2.2 _ (Finset.mem_union_right _ (hk.mem_toFinset.mpr hx)) with h | h <;>
  linarith only [hball.1,hball.2,h]
lemma exists_refine (c:TimeCell) {F:Level} (h:c.F≤F) {ε:ℝ} (hε:0<ε):
  ∃ t:Finset TimeCell,
   (∀ d∈t,d.F=F∧d.dur≤ε∧d.Refines c) ∧
   Set.PairwiseDisjoint (t:Set TimeCell) TimeCell.set ∧
   (⋃ d∈t,d.set)=c.set:=by
 obtain ⟨t,ht,hdj,_,hcov⟩:=exists_partition F {c} (by simpa) hε
 simp only [Finset.mem_singleton,exists_eq_left] at ht
 exact ⟨t,ht,hdj,Subset.antisymm
  (iUnion₂_subset fun d hd => (ht d hd).2.2.subset) (hcov c (by simp))⟩
end TimeCell
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BSD.P2
lemma Level.measure_fiber (F:Level) (g:F.G):
  TimeType.haarProb GQ (F.res ⁻¹' {g})=(F.degree:ℝ≥0∞)⁻¹:=by
 let f:F.G → Set GQ:=fun x => F.res ⁻¹' {x}
 let μ:=TimeType.haarProb GQ
 have const (x):μ (f x)=μ (f g):=by
  obtain ⟨h,hh⟩:=F.surjective_res (g*x⁻¹)
  rw [← measure_preimage_mul μ h (f g)]
  congr 1
  ext y
  change F.res y=x ↔ F.res (h*y)=g
  rw [map_mul,hh,mul_assoc,mul_eq_left,inv_mul_eq_one]
  exact eq_comm
 have hunion:(⋃ x,f x)=univ:=eq_univ_of_forall fun y =>
  mem_iUnion.mpr ⟨F.res y,rfl⟩
 have hd:Pairwise (Function.onFun Disjoint f):=by
  intro x y h
  exact Set.disjoint_left.mpr fun z hz hz' =>
   h ((show F.res z=x from hz).symm.trans hz')
 have hm (x):MeasurableSet (f x):=(measurableSet_singleton x).preimage F.continuous_res.measurable
 have h : ∑ x,μ (f x)=1:=by
  suffices ∑' x,μ (f x)=1 by simpa only [tsum_fintype]
  rw [← measure_iUnion hd hm,hunion,measure_univ]
 rw [Finset.sum_congr rfl (fun x _ => const x),Finset.sum_const,Finset.card_univ,
   ← Nat.card_eq_fintype_card,F.card_G,nsmul_eq_mul] at h
 rw [mul_comm] at h
 exact ENNReal.eq_inv_of_mul_eq_one_left h
namespace TimeCell
variable (c:TimeCell)
lemma measure_band (s:Set ℝ):volume (c.band s)=volume s/c.F.degree:=by
 rw [band_eq_preimage,TimeType.measurePreserving_homeo.measure_preimage_emb
   TimeType.homeo.toMeasurableEquiv.measurableEmbedding,
   Measure.prod_prod,fiber,c.F.measure_fiber,div_eq_mul_inv]
lemma measure_set:volume c.set=ENNReal.ofReal c.mass:=by
 rw [set_eq_band,measure_band,Real.volume_Ico,mass,dur,
  ENNReal.ofReal_div_of_pos (by exact_mod_cast c.F.degree_pos),ENNReal.ofReal_natCast]
lemma volumeReal_set:volume.real c.set=c.mass:=by
 rw [measureReal_def,measure_set,ENNReal.toReal_ofReal c.mass_pos.le]
lemma measure_lt_top:volume c.set < ∞ := by rw [measure_set]; exact ENNReal.ofReal_lt_top
lemma measure_closure_set:volume (closure c.set)=volume c.set:=by
 rw [closure_set,set_eq_band,measure_band,measure_band,Real.volume_Icc,Real.volume_Ico]
lemma measure_interior_set:volume (interior c.set)=volume c.set:=by
 rw [interior_set,set_eq_band,measure_band,measure_band,Real.volume_Ioo,Real.volume_Ico]
lemma closure_ae_eq:closure c.set =ᵐ[volume] c.set:=
 (ae_eq_of_subset_of_measure_ge subset_closure c.measure_closure_set.le
  c.measurableSet_set.nullMeasurableSet
  (c.measure_closure_set.trans_lt c.measure_lt_top).ne).symm
lemma interior_ae_eq:interior c.set =ᵐ[volume] c.set:=
 ae_eq_of_subset_of_measure_ge interior_subset c.measure_interior_set.ge
  isOpen_interior.measurableSet.nullMeasurableSet c.measure_lt_top.ne
lemma sum_mass {t:Finset TimeCell} (hd:(t:Set TimeCell).PairwiseDisjoint TimeCell.set)
  (ht:(⋃ d∈t,d.set)=c.set):
  ∑ d∈t,d.mass=c.mass:=by
 simp_rw [← volumeReal_set]
 rw [← ht,measureReal_biUnion_finset hd (fun d _ => d.measurableSet_set)
  (fun d _ => d.measure_lt_top.ne)]
lemma map_t_band (s:Set ℝ):
  (volume.restrict (c.band s)).map TimeType.t =
   (c.F.degree:ℝ≥0∞)⁻¹•volume.restrict s:=by
 ext t ht
 rw [Measure.map_apply TimeType.continuous_t.measurable ht,
  Measure.restrict_apply (ht.preimage TimeType.continuous_t.measurable),
  Measure.smul_apply,Measure.restrict_apply ht]
 have:TimeType.t ⁻¹' t∩c.band s=c.band (t∩s):=by
  ext z; simp [mem_band,and_assoc]
 rw [this,measure_band,smul_eq_mul,div_eq_mul_inv,mul_comm]
lemma integral_band {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set ℝ}
  {f:ℝ → E} (hf:AEStronglyMeasurable f (volume.restrict s)):
  (∫ z in c.band s,f z.t)=(c.F.degree:ℝ)⁻¹ • ∫ t in s,f t:=by
 rw [← integral_map TimeType.continuous_t.measurable.aemeasurable,map_t_band,
  integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast]
 rw [map_t_band]; exact hf.smul_measure _
end TimeCell
end BSD.P2
end CurveBSD
end
namespace CurveBSD.BSD.P2.Level
open NumberField
def Unram (F:Level) (p:Nat.Primes):Prop:=(ratPlace p).inertia≤F.res.ker
def logRootDisc (F:Level):ℝ:=
 Real.log |(discr F:ℝ)| / Module.finrank ℚ F
lemma ker_res (F:Level):F.res.ker=F.toIntermediateField.fixingSubgroup:=by
 ext g
 rw [MonoidHom.mem_ker,IntermediateField.mem_fixingSubgroup_iff]
 constructor
 · intro h x hx
   rw [← F.coe_res g ⟨x,hx⟩,h]; rfl
 · intro h
   ext x
   rw [coe_res,h x x.property]
   rfl
lemma ker_res_sup (F L:Level):(F⊔L).res.ker=F.res.ker⊓L.res.ker:=by
 rw [ker_res,ker_res,ker_res, ← IntermediateField.fixingSubgroup_sup]
 rfl
variable {F L:Level} {p:Nat.Primes}
lemma Unram.res_eq_one (h:F.Unram p) {g:GQ} (hg:g∈(ratPlace p).inertia):
  F.res g=1:=
 h hg
@[simp]
lemma unram_sup:(F⊔L).Unram p ↔ F.Unram p∧L.Unram p:=by
 unfold Unram
 rw [ker_res_sup,le_inf_iff]
end CurveBSD.BSD.P2.Level
section
open Filter
namespace CurveBSD.BSD.P2
open Set Filter Topology
structure CloseTime (F:Level) (δ:ℝ) (x y:TimeAxis):Prop where
 time : |x.t-y.t| ≤ δ
 color:F.res x.g=F.res y.g
namespace CloseTime
variable {F F':Level} {δ ε:ℝ} {x y z w:TimeAxis}
lemma mono (h:CloseTime F δ x y) (hF:F'≤F) (he:δ≤ε):
  CloseTime F' ε x y:=
 ⟨h.time.trans he,by simpa only [Level.restr_res] using congrArg (Level.restr hF) h.color⟩
lemma refl (h:0≤δ):CloseTime F δ x x:=⟨by simpa,rfl⟩
lemma symm (h:CloseTime F δ x y):CloseTime F δ y x:=
 ⟨(abs_sub_comm ..).trans_le h.time,h.color.symm⟩
lemma trans (h:CloseTime F δ x y) (h':CloseTime F ε y z):
  CloseTime F (δ+ε) x z:=
 ⟨(abs_sub_le ..).trans (add_le_add h.time h'.time),h.color.trans h'.color⟩
lemma mul (h:CloseTime F δ x y) (h':CloseTime F ε z w):
  CloseTime F (δ+ε) (x*z) (y*w) where
 time:=by
  rw [TimeType.mul_t,TimeType.mul_t,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h.time h'.time)
 color:=by rw [TimeType.mul_g,TimeType.mul_g,map_mul,map_mul,h.color,h'.color]
lemma res_separates {g g':GQ} (h : ∀ F:Level,F.res g=F.res g'):g=g':=by
 ext x
 obtain ⟨F,hF⟩:=Level.exists_mem x
 let y:F:=⟨x,hF⟩
 exact (Level.coe_res g y).symm.trans (by rw [h F,Level.coe_res])
lemma color_basis {g:GQ} {U:Set GQ} (hU:U∈𝓝 g):
  ∃ F:Level, ∀ g',F.res g=F.res g' → g'∈U:=by
 let K:=(interior U)ᶜ
 have hk:IsCompact K:=isOpen_interior.isClosed_compl.isCompact
 have h : ∃ F:Level, ∀ g'∈K,F.res g≠F.res g':=by
  apply hk.induction_on (p:=fun s => ∃ F:Level, ∀ g'∈s,F.res g≠F.res g')
  · simp
  · rintro _ _ hh ⟨F,h⟩
    exact ⟨F,fun _ hx => h _ (hh hx)⟩
  · rintro S T ⟨F,h⟩ ⟨E,h'⟩
    refine ⟨F⊔E,?_⟩
    rintro g' (hg|hg) he
    · apply h g' hg
      simpa only [Level.restr_res] using congrArg
       (Level.restr (show F≤F⊔E from le_sup_left)) he
    · apply h' g' hg
      simpa only [Level.restr_res] using congrArg
       (Level.restr (show E≤F⊔E from le_sup_right)) he
  · intro g' hg'
    have : ∃ F:Level,F.res g≠F.res g':=by
     by_contra! he
     exact hg' ((res_separates he) ▸ mem_interior_iff_mem_nhds.mpr hU)
    obtain ⟨F,hF⟩:=this
    have hu:=((isOpen_discrete {c | F.res g≠c}).preimage F.continuous_res).mem_nhds hF
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hu,F,fun _ hx => hx⟩
 obtain ⟨F,hF⟩:=h
 exact ⟨F,fun g' he => interior_subset (not_not.mp (fun hn => hF g' hn he))⟩
lemma exists_subset {U:Set TimeAxis} (hU:U∈𝓝 x):
  ∃ (F:Level) (δ:ℝ),0<δ∧{y | CloseTime F δ x y}⊆U:=by
 have h:(TimeType.homeo.symm ⁻¹' U)∈𝓝 (x.t,x.g):=
  TimeType.homeo.symm.continuous.continuousAt hU
 obtain ⟨V,hV,W,hW,h⟩:=mem_nhds_prod_iff.mp h
 obtain ⟨δ,hδ,hd⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hV
 obtain ⟨F,hF⟩:=color_basis hW
 refine ⟨F,δ,hδ,fun y (hy:CloseTime F δ x y) => ?_⟩
 exact h (a:=(y.t,y.g)) ⟨hd (by simpa [Real.dist_eq] using hy.symm.time),hF _ hy.color⟩
variable {Y:Type*} [PseudoMetricSpace Y]
end CloseTime
end CurveBSD.BSD.P2
end
namespace CurveBSD
section
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2.Guard
abbrev Point (F:Level):=Option F.Time
variable {F:Level}
def radius:Point F → ℝ≥0∞
 | none => ⊤
 | some x => .ofReal (Real.exp x.t)
def points (s:Set F.Time):Set (Point F):=
 insert none (some '' s)
variable (w:FPlace F)
def period:ℝ:=Real.log w.p.val
def index:ℕ:=Nat.card (w.inertiaOver ℚ)
def deck:Set F.Time:=
 {x | ∃ k:ℤ,x.t=k*period w∧x.g∈w.frobCoset ℚ k}
def deckGroup:Subgroup F.Time where
 carrier:=deck w
 one_mem':=⟨0,by simp,by simp⟩
 mul_mem':=by
  rintro x y ⟨n,hxn,hx⟩ ⟨m,hym,hy⟩
  exact ⟨n+m,by simp [hxn,hym,add_mul],w.mul_mem_frobCoset ℚ hx hy⟩
 inv_mem':=by
  rintro x ⟨n,hxn,hx⟩
  exact ⟨-n,by simp [hxn],w.inv_mem_frobCoset ℚ hx⟩
def SameOrbit (x y:F.Time):Prop:=x⁻¹*y∈deck w
def orbit (x:F.Time):Set F.Time:={y | SameOrbit w x y}
def indices:Point F → Point F → Set ℝ
 | some x,some y => {u | 0<u∧x.t=y.t∧x.g⁻¹*y.g∈w.upper ℚ u}
 | _,_ => ∅
def density (u:ℝ):ℝ≥0∞ := (Nat.card (w.upper ℚ u):ℝ≥0∞)⁻¹
def M (x y:Point F):ℝ≥0∞ :=
 ENNReal.ofReal (period w)*min (radius x) (radius y) *
  ((index w:ℝ≥0∞)⁻¹ + ∫⁻ u in indices w x y,density w u)
def chart (v:IPlace F) (g:F.G):Set F.Time:=
 {x | x.g=g∨x.g=g*v.conjOver ℚ}
open Classical in
def coord (g:F.G):Point F → ℝ
 | none => 0
 | some x => if x.g=g then Real.exp (-x.t) else -Real.exp (-x.t)
end BSD.P2.Guard
end
section
open Set
open scoped ENNReal
namespace BSD.P2.Guard
variable {F:Level}
@[simp] lemma none_mem_points (s:Set F.Time):none∈points s:=mem_insert _ _
@[simp] lemma some_mem_points {s:Set F.Time} {x}:some x∈points s ↔ x∈s:=by
 simp [points]
section Finite
variable (w:FPlace F)
lemma log_two_le_period:Real.log 2≤period w:=
 Real.log_le_log (by norm_num) (by exact_mod_cast w.p.property.two_le)
lemma period_pos:0<period w:=
 (Real.log_pos (by norm_num)).trans_le (log_two_le_period w)
lemma period_ne_zero:period w≠0:=(period_pos w).ne'
lemma index_pos : 0 < index w := Nat.card_pos
lemma index_ne_zero:index w≠0:=(index_pos w).ne'
@[simp] lemma coe_deckGroup:(deckGroup w:Set F.Time)=deck w:=rfl
variable {x y z:F.Time}
lemma mem_deck:
  x∈deck w ↔ ∃ k:ℤ,x.t=k*period w∧x.g∈w.frobCoset ℚ k:=
 Iff.rfl
lemma mem_orbit:y∈orbit w x ↔ SameOrbit w x y:=Iff.rfl
lemma sameOrbit_def:SameOrbit w x y ↔ x⁻¹*y∈deck w:=Iff.rfl
lemma sameOrbit_iff:
  SameOrbit w x y ↔ ∃ k:ℤ,y.t-x.t=k*period w∧x.g⁻¹*y.g∈w.frobCoset ℚ k:=by
 simp [sameOrbit_def,mem_deck,sub_eq_neg_add]
@[simp] lemma SameOrbit.refl (x):SameOrbit w x x:=by
 simpa only [sameOrbit_def,inv_mul_cancel] using! (deckGroup w).one_mem
@[simp] lemma self_mem_orbit (x):x∈orbit w x:=SameOrbit.refl w x
variable {w}
lemma SameOrbit.symm (h:SameOrbit w x y):SameOrbit w y x:=by
 simpa only [mul_inv_rev,inv_inv] using! (deckGroup w).inv_mem h
lemma SameOrbit.trans (h:SameOrbit w x y) (k:SameOrbit w y z):SameOrbit w x z:=by
 simpa only [mul_assoc,mul_inv_cancel_left] using! (deckGroup w).mul_mem h k
lemma SameOrbit.orbit_eq (h:SameOrbit w x y):orbit w x=orbit w y:=
 ext fun _ => ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩
lemma orbit_eq_of_mem (h:y∈orbit w x):orbit w y=orbit w x:=
 (SameOrbit.orbit_eq h).symm
lemma sameOrbit_iff_of_time {k:ℤ} (ht:y.t-x.t=k*period w):
  SameOrbit w x y ↔ x.g⁻¹*y.g∈w.frobCoset ℚ k:=by
 refine (sameOrbit_iff w).trans ⟨?_,fun h => ⟨k,ht,h⟩⟩
 rintro ⟨m,hm,h⟩
 have:k=m:=by exact_mod_cast mul_right_cancel₀ (period_ne_zero w) (ht.symm.trans hm)
 exact this.symm ▸ h
lemma sameOrbit_iff_of_eq (ht:x.t=y.t):
  SameOrbit w x y ↔ x.g⁻¹*y.g∈w.inertiaOver ℚ:=by
 rw [sameOrbit_iff_of_time (k:=0) (by simp [ht]),FPlace.frobCoset_zero]
 rfl
lemma SameOrbit.t_eq (h:SameOrbit w x y) (hsmall : |y.t-x.t| < period w):
  x.t=y.t:=by
 obtain ⟨k,hk,_⟩:=(sameOrbit_iff w).mp h
 rw [hk,abs_mul,abs_of_pos (period_pos w),mul_lt_iff_lt_one_left (period_pos w)] at hsmall
 have hk' : |k| < 1:=by exact_mod_cast hsmall
 have:k=0:=by rw [abs_lt] at hk'; omega
 subst k
 simpa [sub_eq_zero,eq_comm] using hk
@[simp] lemma sameOrbit_mul_left_iff:
  SameOrbit w (z*x) (z*y) ↔ SameOrbit w x y:=by
 simp [sameOrbit_def,mul_assoc]
variable (w)
def wind (x:F.Time) (k:ℤ) (σ:F.G):F.Time:=
 ⟨x.t+k*period w,x.g*σ⟩
@[simp] lemma wind_t (k:ℤ) (σ):(wind w x k σ).t=x.t+k*period w:=rfl
@[simp] lemma wind_g (k:ℤ) (σ):(wind w x k σ).g=x.g*σ:=rfl
lemma wind_orbit (k:ℤ) {σ} (h:σ∈w.frobCoset ℚ k):
  wind w x k σ∈orbit w x:=by
 rw [mem_orbit,sameOrbit_iff_of_time (k:=k) (by simp),wind_g,inv_mul_cancel_left]
 exact h
lemma wind_inj {k m:ℤ} {σ τ} (h:wind w x k σ=wind w x m τ):k=m∧σ=τ:=by
 constructor
 · simpa [mul_left_inj' (period_ne_zero w)] using congrArg TimeType.t h
 · simpa using congrArg TimeType.g h
lemma mem_orbit_iff:y∈orbit w x ↔ ∃ k, ∃ σ∈w.frobCoset ℚ k,wind w x k σ=y:=by
 constructor
 · rw [mem_orbit,sameOrbit_iff]
   rintro ⟨k,hk,h⟩
   exact ⟨k,_,h,TimeType.ext (by simp [← hk]) (by simp)⟩
 · rintro ⟨k,σ,h,rfl⟩; exact wind_orbit w k h
def windEquiv (x:F.Time):(Σ k:ℤ,w.frobCoset ℚ k) ≃ orbit w x:=
 Equiv.ofBijective (fun p => ⟨wind w x p.1 p.2,wind_orbit w _ p.2.prop⟩) <| by
  constructor
  · rintro ⟨k,σ⟩ ⟨m,τ⟩ h
    obtain ⟨rfl,h⟩:=wind_inj w (congrArg Subtype.val h)
    obtain rfl:=Subtype.ext h
    rfl
  · rintro ⟨y,h⟩
    obtain ⟨k,σ,hσ,rfl⟩:=(mem_orbit_iff w).mp h
    exact ⟨⟨k,σ,hσ⟩,rfl⟩
@[simp] lemma windEquiv_apply_coe (p):
  (windEquiv w x p).val=wind w x p.1 p.2:=rfl
instance:Countable (orbit w x):=(windEquiv w x).symm.injective.countable
lemma tsum_orbit (x:F.Time) (f:F.Time → ℝ≥0∞):
  ∑' y:orbit w x,f y =
  ∑' k:ℤ, ∑' σ:w.frobCoset ℚ k,f (wind w x k σ):=by
 rw [← (windEquiv w x).tsum_eq, ← ENNReal.tsum_sigma]
 rfl
variable {w}
lemma orbit_ncard {A:Set F.Time} (hA:A⊆orbit w x) {m:ℕ}
  (h : ∀ y ∈ A, ∀ z ∈ A, z.t - y.t < m * period w) :
  A.Finite ∧ A.ncard ≤ m * index w := by
 let B:Set ℤ:={k | ∃ σ∈w.frobCoset ℚ k,wind w x k σ∈A}
 have hb {k l} (hk:k∈B) (hl:l∈B):l-k<(m:ℤ):=by
  obtain ⟨_,_,hk'⟩:=hk
  obtain ⟨_,_,hl'⟩:=hl
  specialize h _ hk' _ hl'
  rw [wind_t,wind_t,add_sub_add_left_eq_sub, ← sub_mul,
   mul_lt_mul_iff_left₀ (period_pos w)] at h
  exact_mod_cast h
 let J:=Finset.Ico (sInf B) (sInf B+(m:ℤ))
 have sub {k} (hk:k∈B):k∈J:=by
  have bd:BddBelow B:=⟨k-m,fun l hl => by have:=hb hl hk; omega⟩
  have:=hb (Int.csInf_mem ⟨k,hk⟩ bd) hk
  exact Finset.mem_Ico.mpr ⟨csInf_le bd hk,by omega⟩
 let f:(Σ k:J,w.frobCoset ℚ k) → F.Time:=
  fun p => wind w x p.1 p.2
 have hsub:A⊆range f:=by
  intro y hy
  obtain ⟨k,σ,hσ,rfl⟩:=(mem_orbit_iff w).mp (hA hy)
  exact ⟨⟨⟨k,sub ⟨σ,hσ,hy⟩⟩,σ,hσ⟩,rfl⟩
 refine ⟨(finite_range f).subset hsub,le_trans (ncard_le_ncard hsub) ?_⟩
 rw [← image_univ]
 refine le_trans (ncard_image_le finite_univ) ?_
 rw [ncard_univ,Nat.card_sigma]
 simp only [FPlace.card_frobCoset]
 simp [J,index]
end Finite
section Arch
variable (w:IPlace F) (g:F.G)
lemma conj_ne_one:w.conjOver ℚ≠1:=by
 rw [Ne,IPlace.conjOver_eq_one_iff (IPlace.isReal_rat _)]
 exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
  (NumberField.IsTotallyComplex.isComplex _)
lemma mul_conj_ne:g*w.conjOver ℚ≠g:=
 fun h => conj_ne_one w (mul_left_cancel (h.trans (mul_one g).symm))
lemma mem_chart {x:F.Time}:x∈chart w g ↔ x.g•w=g•w:=by
 rw [eq_comm, ← eq_inv_smul_iff, ← mul_smul,eq_comm,IPlace.smul_eq_iff]
 simp [chart,inv_mul_eq_iff_eq_mul]
@[simp] lemma coord_none:coord g none=0:=rfl
lemma abs_coord_some (x:F.Time) : |coord g (some x)| = Real.exp (-x.t):=by
 rw [coord]
 split <;> simp [abs_of_pos (Real.exp_pos _)]
@[simp] lemma coord_some_mk (t:ℝ):coord g (some ⟨t,g⟩)=Real.exp (-t):=by
 simp [coord]
@[simp] lemma coord_some_conj (t:ℝ):
  coord g (some ⟨t,g*w.conjOver ℚ⟩) = - Real.exp (-t):=by
 simp only [coord,ite_eq_right (mul_conj_ne w g)]
end Arch
end BSD.P2.Guard
end
section
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2.Guard
variable {F:Level}
@[simp] lemma radius_none:radius (F:=F) none=⊤:=rfl
lemma radius_some (x:F.Time):radius (some x)=ENNReal.ofReal x.R:=rfl
lemma radius_pos (x:Point F):0<radius x:=by
 cases x <;> simp [radius,Real.exp_pos]
@[simp] lemma radius_ne_zero (x:Point F):radius x≠0:=(radius_pos x).ne'
@[simp] lemma radius_eq_top {x:Point F}:radius x=⊤ ↔ x=none:=by
 cases x <;> simp [radius]
variable (w:FPlace F)
lemma period_pos':0<ENNReal.ofReal (period w):=ENNReal.ofReal_pos.mpr (period_pos w)
lemma index_pos':0<(index w:ℝ≥0∞):=Nat.cast_pos.mpr (index_pos w)
lemma index_inv_pos:0<(index w:ℝ≥0∞)⁻¹:=ENNReal.inv_pos.mpr (by simp)
@[simp] lemma indices_none (y):indices w none y = ∅ := by cases y <;> rfl
@[simp] lemma indices_none' (x):indices w x none = ∅ := by cases x <;> rfl
@[simp] lemma mem_indices_some {x y:F.Time} {u}:
  u∈indices w (some x) (some y) ↔
  0<u∧x.t=y.t∧x.g⁻¹*y.g∈w.upper ℚ u:=Iff.rfl
@[simp] lemma indices_self (x:F.Time):indices w (some x) (some x)=Ioi 0:=
 ext fun _ => by simp
lemma indices_comm (x y):indices w x y=indices w y x:=by
 rcases x with _|x <;> rcases y with _|y <;> try rfl
 ext
 rw [mem_indices_some,mem_indices_some,eq_comm (a:=x.t), ← Subgroup.inv_mem_iff]
 simp
lemma mem_indices_trans {x y z} {u} (h:u∈indices w x y) (k:u∈indices w y z):
  u∈indices w x z:=by
 rcases x with _|x
 · simp at h
 rcases y with _|y
 · simp at h
 rcases z with _|z
 · simp at k
 rw [mem_indices_some] at h k ⊢
 refine ⟨h.1,h.2.1.trans k.2.1, ?_⟩
 simpa [mul_assoc] using (w.upper ℚ u).mul_mem h.2.2 k.2.2
lemma indices_inter (x y z):
  indices w x y∩indices w x z=indices w y x∩indices w y z:=by
 rw [indices_comm w y x]
 refine ext fun u => ⟨fun h => ⟨h.1,mem_indices_trans w ?_ h.2⟩,
  fun h => ⟨h.1,mem_indices_trans w h.1 h.2⟩⟩
 rw [indices_comm]
 exact h.1
lemma indices_subset (x y):indices w x y⊆Ioi 0:=by
 cases x <;> cases y <;> try simp
 exact fun _ h => h.1
lemma mem_indices_of_le {x y} {u v} (hv:v∈indices w x y) (hu:0<u) (h:u≤v):
  u∈indices w x y:=by
 cases x <;> cases y <;> simp at hv ⊢
 exact ⟨hu,hv.2.1,w.antitone_upper ℚ h hv.2.2⟩
lemma indices_nested (x y z a):indices w x y⊆indices w z a∨indices w z a⊆indices w x y:=by
 by_contra! h
 obtain ⟨u,hu,hu'⟩:=not_subset.mp h.1
 obtain ⟨v,hv,hv'⟩:=not_subset.mp h.2
 rcases le_total u v with huv|hvu
 · exact hu' (mem_indices_of_le w hv (indices_subset w x y hu) huv)
 · exact hv' (mem_indices_of_le w hu (indices_subset w z a hv) hvu)
lemma measurableSet_indices (x y):MeasurableSet (indices w x y):=by
 have:(indices w x y).OrdConnected:=
  ⟨fun _ hu _ hv _ hr => mem_indices_of_le w hv
   (lt_of_lt_of_le (indices_subset w x y hu) hr.1) hr.2⟩
 exact this.measurableSet
lemma radius_eq_of_indices {x y} (h:(indices w x y).Nonempty):radius x=radius y:=by
 obtain ⟨u,hu⟩:=h
 cases x <;> cases y <;> simp at hu
 simp only [radius,hu.2.1]
lemma indices_subset_bound {x y} (h:x≠y):
  indices w x y⊆Ioc 0 (w.breakBound ℚ):=by
 intro u hu
 cases x <;> cases y <;> simp at hu
 refine ⟨hu.1,le_of_not_gt (fun hlt => h ?_)⟩
 rw [FPlace.upper_eq_bot ℚ w hlt,Subgroup.mem_bot,inv_mul_eq_one] at hu
 exact congrArg some (TimeType.ext hu.2.1 hu.2.2)
lemma measurable_density:Measurable (density w):=
 (w.isUpper ℚ).measurable (fun H => (Nat.card H:ℝ≥0∞)⁻¹)
lemma density_le_one (u):density w u≤1:=by
 rw [density,ENNReal.inv_le_one]
 exact_mod_cast (Nat.card_pos (α:=w.upper ℚ u))
lemma density_eq_one {u} (hu:w.breakBound ℚ<u):density w u=1:=by
 simp [density,w.upper_eq_bot ℚ hu]
lemma lintegral_density_lt_top {x y} (h:x≠y):
  (∫⁻ u in indices w x y,density w u)<⊤:=
 calc
  _ ≤ ∫⁻ u in Ioc 0 (w.breakBound ℚ),density w u:=
   lintegral_mono_set (indices_subset_bound w h)
  _ ≤ ∫⁻ _ in Ioc 0 (w.breakBound ℚ),1:=lintegral_mono (density_le_one w)
  _<⊤:=by simp
lemma lintegral_density_Ioi:(∫⁻ u in Ioi 0,density w u)=⊤:=by
 apply top_unique
 calc
  _ = ∫⁻ _ in Ioi (w.breakBound ℚ),1:=by simp
  _ = ∫⁻ u in Ioi (w.breakBound ℚ),density w u:=
   setLIntegral_congr_fun measurableSet_Ioi (fun _ h => (density_eq_one w h).symm)
  _≤_:=lintegral_mono_set (Ioi_subset_Ioi (w.breakBound_nonneg ℚ))
lemma M_pos (x y):0<M w x y:=
 ENNReal.mul_pos
  (ENNReal.mul_pos (period_pos' w).ne' (lt_min (radius_pos x) (radius_pos y)).ne').ne'
  (lt_of_lt_of_le (index_inv_pos w) le_self_add).ne'
lemma M_comm (x y):M w x y=M w y x:=by
 rw [M,M,indices_comm,min_comm]
lemma M_none (y):
  M w none y=ENNReal.ofReal (period w)*radius y*(index w:ℝ≥0∞)⁻¹:=by simp [M]
@[simp] lemma M_self (x):M w x x=⊤:=by
 rcases x with _|x
 · rw [M_none,radius_none,ENNReal.mul_top (period_pos' w).ne',
    ENNReal.top_mul (index_inv_pos w).ne']
 · rw [M,indices_self,lintegral_density_Ioi,add_top,min_self,
    ENNReal.mul_top (mul_ne_zero (period_pos' w).ne' (radius_ne_zero _))]
lemma M_lt_top {x y} (h:x≠y):M w x y<⊤:=by
 rw [M]
 refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  (ENNReal.add_lt_top.mpr ⟨?_,lintegral_density_lt_top w h⟩)
 · by_contra! htop
   rw [le_min_iff,top_le_iff,top_le_iff,radius_eq_top,radius_eq_top] at htop
   exact h (htop.1.trans htop.2.symm)
 · simp [index_pos]
@[simp] lemma M_eq_top {x y}:M w x y=⊤ ↔ x=y:=
 ⟨fun he => by_contradiction fun h => (M_lt_top w h).ne he,fun h => h ▸ M_self w _⟩
private lemma min_M_aux {x y z} (h:indices w x y⊆indices w x z):
  min (M w x y) (M w x z) =
   ENNReal.ofReal (period w)*min (radius x) (min (radius y) (radius z)) *
   ((index w:ℝ≥0∞)⁻¹ + ∫⁻ u in indices w x y∩indices w x z,density w u):=by
 rw [inter_eq_self_of_subset_left h,M,M]
 rcases (indices w x z).eq_empty_or_nonempty with hem|hne
 · have hem':indices w x y = ∅ := subset_empty_iff.mp (hem ▸ h)
   rw [hem,hem', ← min_mul, ← mul_min]
   simp_rw [min_min_min_comm (radius x) (radius y) (radius x) (radius z),min_self]
 · rw [← radius_eq_of_indices w hne,min_self,
    min_comm (radius y), ← min_assoc,min_self,min_eq_left]
   exact mul_le_mul' (mul_le_mul' le_rfl (min_le_left ..))
    (add_le_add le_rfl (lintegral_mono_set h))
lemma min_M (x y z):
  min (M w x y) (M w x z) =
   ENNReal.ofReal (period w)*min (radius x) (min (radius y) (radius z)) *
   ((index w:ℝ≥0∞)⁻¹ + ∫⁻ u in indices w x y∩indices w x z,density w u):=by
 rcases indices_nested w x y x z with h|h
 · exact min_M_aux w h
 · rw [min_comm,min_M_aux w h,inter_comm,min_comm (radius z)]
lemma min_M_comm (x y z):
  min (M w x y) (M w x z)=min (M w y x) (M w y z):=by
 rw [min_M,min_M,indices_inter,min_left_comm]
lemma min_M_le (x y z):min (M w x y) (M w y z)≤M w x z:=by
 rw [M_comm w x y,min_M_comm]
 exact min_le_right ..
lemma lt_M_trans {x y z} {c} (h:c<M w x y) (k:c<M w y z):c<M w x z:=
 (lt_min h k).trans_le (min_M_le w x y z)
lemma indices_mul_left (c x y:F.Time):
  indices w (some (c*x)) (some (c*y))=indices w (some x) (some y):=
 ext fun _ => by simp [mul_assoc]
lemma M_mul_left (c x y:F.Time):
  M w (some (c*x)) (some (c*y))=ENNReal.ofReal c.R*M w (some x) (some y):=by
 have hr (z:F.Time):radius (some (c*z))=ENNReal.ofReal c.R*radius (some z):=by
  simp [radius,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,TimeType.R]
 rw [M,M,indices_mul_left,hr,hr, ← mul_min]
 ac_rfl
lemma M_eq_radius_mul (x y:F.Time):
  M w (some x) (some y)=ENNReal.ofReal x.R*M w (some 1) (some (x⁻¹*y)):=by
 rw [← M_mul_left]; simp
end BSD.P2.Guard
end
section
open Set
open scoped Pointwise
namespace BSD.P2
structure Strip (F:Level) where
 a:ℝ
 b:ℝ
 g:F.G
 le:a≤b
lemma Strip.ext {F:Level} {a₁ a₂:Strip F}
  (h1:a₁.a=a₂.a) (h2:a₁.b=a₂.b) (h3:a₁.g=a₂.g):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Strip.mk.injEq]
 exact ⟨h1,h2,h3⟩
namespace Strip
variable {F:Level} (X Y:Strip F)
def len:ℝ:=X.b-X.a
lemma len_nonneg:0≤X.len:=sub_nonneg.mpr X.le
def set:Set F.Time:={x | x.t∈Icc X.a X.b∧x.g=X.g}
lemma mem_set {x:F.Time}:x∈X.set ↔ x.t∈Icc X.a X.b∧x.g=X.g:=Iff.rfl
@[simp] theorem left_mem:⟨X.a,X.g⟩∈X.set:=⟨⟨le_rfl,X.le⟩,rfl⟩
@[simp] theorem right_mem:⟨X.b,X.g⟩∈X.set:=⟨⟨X.le,le_rfl⟩,rfl⟩
lemma set_image:
  X.set=(fun t => (⟨t,X.g⟩:F.Time)) '' Icc X.a X.b:=by
 ext x
 constructor
 · exact fun h => ⟨_,h.1,TimeType.ext rfl h.2.symm⟩
 · rintro ⟨_,h,rfl⟩
   exact ⟨h,rfl⟩
lemma compact:IsCompact X.set:=by
 rw [set_image]
 exact isCompact_Icc.image (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => X.g) continuous_id continuous_const)
def point (x:F.Time):Strip F:=⟨x.t,x.t,x.g,le_rfl⟩
@[simp] theorem point_a (x:F.Time):(point x).a=x.t:=rfl
@[simp] theorem point_b (x:F.Time):(point x).b=x.t:=rfl
@[simp] theorem point_g (x:F.Time):(point x).g=x.g:=rfl
instance:One (Strip F) where
 one:=⟨0,0,1,le_rfl⟩
@[simp] theorem one_a:(1:Strip F).a=0:=rfl
@[simp] theorem one_b:(1:Strip F).b=0:=rfl
@[simp] theorem one_g:(1:Strip F).g=1:=rfl
instance:Mul (Strip F) where
 mul X Y:=⟨X.a+Y.a,X.b+Y.b,X.g*Y.g,add_le_add X.le Y.le⟩
@[simp] theorem mul_a:(X*Y).a=X.a+Y.a:=rfl
@[simp] theorem mul_b:(X*Y).b=X.b+Y.b:=rfl
@[simp] theorem mul_g:(X*Y).g=X.g*Y.g:=rfl
instance:Inv (Strip F) where
 inv X:=⟨-X.b, -X.a,X.g⁻¹,neg_le_neg X.le⟩
@[simp] theorem inv_a:X⁻¹.a = -X.b:=rfl
@[simp] theorem inv_b:X⁻¹.b = -X.a:=rfl
@[simp] theorem inv_g:X⁻¹.g=X.g⁻¹:=rfl
instance:Monoid (Strip F) where
 one_mul X:=by apply Strip.ext <;> simp
 mul_one X:=by apply Strip.ext <;> simp
 mul_assoc X Y Z:=by apply Strip.ext <;> simp [mul_assoc,add_assoc]
instance:InvolutiveInv (Strip F) where
 inv_inv X:=by apply Strip.ext <;> simp
@[simp] theorem set_point (x:F.Time):(point x).set={x}:=by
 rw [set_image]
 simp
@[simp] theorem set_one:(1:Strip F).set=1:=set_point 1
lemma set_mul:(X*Y).set=X.set*Y.set:=by
 ext z
 rw [mem_set,mul_a,mul_b,mul_g, ← Icc_add_Icc X.le Y.le]
 constructor
 · rintro ⟨⟨a,ha,b,hb,ht⟩,hg⟩
   exact ⟨⟨a,X.g⟩,⟨ha,rfl⟩,⟨b,Y.g⟩,⟨hb,rfl⟩,TimeType.ext ht hg.symm⟩
 · rintro ⟨x,hx,y,hy,rfl⟩
   exact ⟨⟨_,hx.1,_,hy.1,rfl⟩,congrArg₂ (· * ·) hx.2 hy.2⟩
lemma set_inv:X⁻¹.set=X.set⁻¹:=by
 ext z
 change _ ↔ z⁻¹∈X.set
 simp [mem_set,inv_eq_iff_eq_inv,le_neg,neg_le,and_comm]
@[simp] theorem len_mul:(X*Y).len=X.len+Y.len:=by
 simp only [len,mul_a,mul_b]
 ring
@[simp] theorem len_inv:X⁻¹.len=X.len:=by simp [len]; ring
lemma one_notMem_inv_mul:1∉(X⁻¹*Y).set ↔ Disjoint X.set Y.set:=by
 rw [set_mul,set_inv,Set.one_mem_inv_mul_iff,not_not,disjoint_comm]
lemma set_subset_iff:X.set⊆Y.set ↔ Y.a≤X.a∧X.b≤Y.b∧X.g=Y.g:=by
 constructor
 · exact fun h => ⟨(h X.left_mem).1.1,(h X.right_mem).1.2,(h X.left_mem).2⟩
 · rintro ⟨ha,hb,hg⟩ x hx
   exact ⟨⟨ha.trans hx.1.1,hx.1.2.trans hb⟩,hx.2.trans hg⟩
lemma disjoint_set:Disjoint X.set Y.set ↔
  X.g≠Y.g∨X.b<Y.a∨Y.b<X.a:=by
 rw [← one_notMem_inv_mul]
 rw [mem_set,not_and_or,mem_Icc,not_and_or,mul_g,TimeType.one_g,eq_comm (a:=(1:F.G)),
   inv_g,inv_mul_eq_one]
 simp [neg_add_le_iff_le_add,or_comm]
end Strip
end BSD.P2
end
namespace BSD
section
namespace Place
variable {K:Type} [Field K] [NumberField K] [Places K]
instance:TopologicalSpace (Place K):=⊥
instance:DiscreteTopology (Place K):=⟨rfl⟩
instance:MeasurableSpace (Place K):=⊤
instance:BorelSpace (Place K):=⟨borel_eq_top_of_discrete.symm⟩
end Place
namespace P2
namespace Level
def below {F L:Level} (h:F≤L) (w:Place L):Place F:=
 letI:Algebra F L:=(incl h).toAlgebra
 w.below F
end Level
structure AbsPlace where
 base:Place ℚ
 abs:AbsoluteValue Qbar ℝ
 res:(F:Level) → Place F
 below : ∀ F,(res F).below ℚ=base
 abs_coe : ∀ {F:Level} (x:F),abs x = ‖algebraMap F (res F).Completion x‖
namespace AbsPlace
@[simp] theorem rewrite248L47p1:BsdAux.TypeOf (@below) := @below
instance:TopologicalSpace AbsPlace:=TopologicalSpace.induced res inferInstance
instance:MeasurableSpace AbsPlace:=borel _
instance:BorelSpace AbsPlace:=⟨rfl⟩
lemma continuous_res (F:Level):Continuous (fun w:AbsPlace => w.res F):=
 (continuous_apply F).comp continuous_induced_dom
lemma continuous_base:Continuous base:=by
 obtain ⟨F⟩:=(inferInstance:Nonempty Level)
 have h:base=fun w:AbsPlace => (w.res F).below ℚ:=funext fun w => (below w F).symm
 rw [h]
 exact (continuous_of_discreteTopology (f:=Place.below ℚ)).comp (continuous_res F)
lemma ext {x y:AbsPlace} (h : ∀ F,x.res F=y.res F):x=y:=by
 have ha:x.abs=y.abs:=by
  ext t
  obtain ⟨F,hF⟩:=Level.exists_mem t
  let t':F:=⟨t,hF⟩
  change x.abs t'=y.abs t'
  rw [x.abs_coe,y.abs_coe,h]
 obtain ⟨F⟩:=(inferInstance:Nonempty Level)
 have hb:x.base=y.base:=by rw [← x.below F,h,below]
 cases x; cases y
 congr
 exact funext h
lemma isEmbedding_res:Topology.IsEmbedding res:=
 ⟨⟨rfl⟩,fun _ _ h => ext (congrFun h)⟩
instance:T2Space AbsPlace:=isEmbedding_res.t2Space
end AbsPlace
end P2
end
namespace P2
namespace Level
lemma eventually_mem (x:Qbar):
  ∀ᶠ F:Level in Filter.atTop,x∈F.toIntermediateField:=by
 obtain ⟨F,hF⟩:=exists_mem x
 filter_upwards [Filter.eventually_ge_atTop F] with _ h using (le_iff.mp h) hF
lemma eventually_mem_all {ι:Type*} [Finite ι] (x:ι → Qbar):
  ∀ᶠ F:Level in Filter.atTop, ∀ i,x i∈F.toIntermediateField:=
 Filter.eventually_all.mpr (fun _ => eventually_mem _)
lemma exists_coe (x:Qbar) : ∃ F:Level, ∃ a:F,(a:Qbar)=x:=by
 obtain ⟨F,hF⟩:=exists_mem x
 exact ⟨F,⟨x,hF⟩,rfl⟩
lemma exists_coe₂ (x y:Qbar):
  ∃ F:Level, ∃ a b:F,(a:Qbar)=x∧(b:Qbar)=y:=by
 obtain ⟨F,hx,hy⟩:=((eventually_mem x).and (eventually_mem y)).exists
 exact ⟨F,⟨x,hx⟩,⟨y,hy⟩,rfl,rfl⟩
end Level
namespace AbsPlace
def IsArch (x:AbsPlace):Prop:=x.base = .infinite ratInf
variable {x:AbsPlace} {F:Level}
lemma isArch_of_res {v:IPlace F} (h:x.res F = .infinite v):x.IsArch:=by
 rw [IsArch, ← x.below F,h]
 exact congrArg Place.infinite (Subsingleton.elim ..)
lemma not_isArch_of_res {v:FPlace F} (h:x.res F = .finite v) : ¬x.IsArch:=by
 rw [IsArch, ← x.below F,h]; exact nofun
lemma IsArch.res (hx:x.IsArch) (F) : ∃ v,x.res F = .infinite v:=by
 cases hv:x.res F with
 | finite => exact (not_isArch_of_res hv hx).elim
 | infinite => exact ⟨_,rfl⟩
lemma finite_of_not_isArch (hx : ¬x.IsArch) (F) : ∃ v,x.res F = .finite v:=by
 cases hv:x.res F with
 | finite => exact ⟨_,rfl⟩
 | infinite => exact (hx (isArch_of_res hv)).elim
lemma nonarch (hx : ¬x.IsArch):IsNonarchimedean x.abs:=by
 intro a b
 obtain ⟨F,a,b,rfl,rfl⟩:=Level.exists_coe₂ a b
 obtain ⟨v,hv⟩:=finite_of_not_isArch hx F
 change x.abs ((a+b:F):Qbar)≤_
 rw [x.abs_coe,x.abs_coe,x.abs_coe,hv,map_add]
 exact IsUltrametricDist.norm_add_le_max (algebraMap F v.Completion a) (algebraMap F v.Completion b)
lemma abs_sum_le_of_not_isArch (hx : ¬x.IsArch) {ι:Type*} {s:Finset ι}
  {f:ι → Qbar} {B:ℝ} (hB:0≤B) (h : ∀ i∈s,x.abs (f i)≤B):
  x.abs (∑ i∈s,f i)≤B:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · simpa
 exact ((nonarch hx).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma IsArch.abs_ratCast (hx:x.IsArch) (q:ℚ):x.abs q = |(q:ℝ)| := by
 obtain ⟨F⟩:Nonempty Level:=inferInstance
 obtain ⟨v,hv⟩:=hx.res F
 have h:((q:F):Qbar)=(q:Qbar):=map_ratCast F.toIntermediateField.val q
 rw [← h,x.abs_coe,hv,map_ratCast]
 change ‖(q:v.Completion)‖ = _
 let:=v.rclike
 rw [← map_ratCast (algebraMap ℝ v.Completion),norm_algebraMap,norm_one,mul_one,Real.norm_eq_abs]
lemma IsArch.abs_natCast (hx:x.IsArch) (n:ℕ):x.abs n=n:=by
 simpa using hx.abs_ratCast n
lemma IsArch.abs_intCast (hx:x.IsArch) (n:ℤ):x.abs n = |(n:ℝ)| := by
 simpa using hx.abs_ratCast n
lemma abs_natCast_le_one (hx : ¬x.IsArch) (n:ℕ):x.abs n≤1:=
 (nonarch hx).apply_natCast_le_one (by simp) (map_one _)
lemma abs_intCast_le_one (hx : ¬x.IsArch) (n:ℤ):x.abs n≤1:=
 (nonarch hx).apply_intCast_le_one (by simp) (map_one _) x.abs.map_neg
lemma locallyConstant_abs (a:Qbar):IsLocallyConstant (fun x:AbsPlace => x.abs a):=by
 obtain ⟨F,a,rfl⟩:=Level.exists_coe a
 simp_rw [abs_coe]
 exact fun s => (isOpen_discrete {v:Place F | ‖algebraMap F v.Completion a‖ ∈ s}).preimage
  (continuous_res F)
lemma continuous_abs (a:Qbar):Continuous (fun x:AbsPlace => x.abs a):=
 (locallyConstant_abs a).continuous
lemma abs_le_one (hx : ¬x.IsArch) {a:Qbar} (ha:IsIntegral ℤ a):x.abs a≤1:=by
 obtain ⟨F,a,rfl⟩:=Level.exists_coe a
 obtain ⟨v,hv⟩:=finite_of_not_isArch hx F
 rw [abs_coe,hv]
 have h:IsIntegral ℤ a:=
  (isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mp ha
 exact (v.norm_le_one_iff a).mpr (v.toPrime.valuation_le_one ⟨a,h⟩)
end AbsPlace
end BSD.P2
section
open MeasureTheory
namespace BSD.P2
def Level.mass (F:Level) (v:Place F):ℝ:=
 v.localDegree/(F.degree:ℝ)
namespace AbsPlace
structure MassSpec (μ:Measure AbsPlace):Prop where
 measure_base (v:Place ℚ):μ {x | x.base=v}=1
 measure_res (F:Level) (v:Place F):
  μ {x | x.res F=v}=ENNReal.ofReal (F.mass v)
open Classical in
def μ:Measure AbsPlace:=
 if h : ∃ μ,MassSpec μ then h.choose else 0
end AbsPlace
abbrev Label:=AbsPlace⊕TimeAxis
def Label.μ:Measure Label:=
 AbsPlace.μ.map Sum.inl+volume.map Sum.inr
inductive Cell where
 | place (F:Level) (v:Place F)
 | time (c:TimeCell)
namespace Cell
def F:Cell → Level
 | place F _ => F
 | time c => c.F
def set:Cell → Set Label
 | place F v => Sum.inl '' {x | x.res F=v}
 | time c => Sum.inr '' c.set
def mass:Cell → ℝ
 | place F v => F.mass v
 | time c => c.mass
def dur:Cell → ℝ
 | place _ _ => 0
 | time c => c.dur
def IsPlace:Cell → Prop
 | place .. => True
 | time .. => False
def IsTime:Cell → Prop
 | place .. => False
 | time .. => True
def Refines (c d:Cell):Prop:=d.F≤c.F∧c.set⊆d.set
end Cell
def Label.baseSet (v:Place ℚ):Set Label:=Sum.inl '' {x | x.base=v}
inductive Pole.Generated:(Label → ℝ) → Prop
 | zero:Generated 0
 | cell (c:Cell):Generated (c.set.indicator 1)
 | base (v:Place ℚ):Generated ((Label.baseSet v).indicator 1)
 | pin {p}:Generated p → Generated (Sum.elim (p∘Sum.inl) 0)
 | anchor {p}:Generated p → Generated (Sum.elim 0 (p∘Sum.inr))
 | map₂ (f:ℝ → ℝ → ℝ) (hf:f 0 0=0) {p q}:
    Generated p → Generated q → Generated (fun x => f (p x) (q x))
structure Pole where
 toFun:Label → ℝ
 generated:Pole.Generated toFun
def Cell.pole (c:Cell):Pole:=⟨c.set.indicator 1, .cell c⟩
def TimeCell.pole (c:TimeCell):Pole:=(Cell.time c).pole
namespace Pole
instance:CoeFun Pole (fun _ => Label → ℝ):=⟨toFun⟩
lemma ext {p q:Pole} (h : ∀ x,p x=q x):p=q:=by
 cases p; cases q
 congr
 exact funext h
lemma toFun_injective:Function.Injective toFun:=
 fun _ _ h => ext (congrFun h)
def map₂ (f:ℝ → ℝ → ℝ) (hf:f 0 0=0) (p q:Pole):Pole:=
 ⟨_, .map₂ f hf p.generated q.generated⟩
def map (f:ℝ → ℝ) (hf:f 0=0) (p:Pole):Pole:=
 map₂ (fun x _ => f x) hf p p
instance:Zero Pole:=⟨⟨0, .zero⟩⟩
instance:Neg Pole:=⟨map (- ·) neg_zero⟩
instance:Add Pole:=⟨map₂ (· + ·) (add_zero _)⟩
instance:Sub Pole:=⟨map₂ (· - ·) (sub_zero _)⟩
instance:Mul Pole:=⟨map₂ (· * ·) (mul_zero _)⟩
instance:Min Pole:=⟨map₂ min (min_self _)⟩
instance:Max Pole:=⟨map₂ max (max_self _)⟩
instance:SMul ℕ Pole:=⟨fun a => map (a • ·) (smul_zero _)⟩
instance:SMul ℤ Pole:=⟨fun a => map (a • ·) (smul_zero _)⟩
instance:SMul ℝ Pole:=⟨fun a => map (a • ·) (smul_zero _)⟩
instance:NonUnitalCommRing Pole:=
 toFun_injective.nonUnitalCommRing _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:Module ℝ Pole:=
 Function.Injective.module ℝ ⟨⟨toFun,rfl⟩,fun _ _ => rfl⟩ toFun_injective
  (fun _ _ => rfl)
instance:LE Pole:=⟨fun p q => ∀ x,p x≤q x⟩
instance:LT Pole:=⟨fun p q => p.toFun<q.toFun⟩
instance:DistribLattice Pole:=
 toFun_injective.distribLattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance:IsOrderedAddMonoid Pole :=
 { add_le_add_left _ _ h r x:=add_le_add_left (h x) (r x) }
instance:IsOrderedModule ℝ Pole where
 smul_le_smul_of_nonneg_left _ ha _ _ h x:=mul_le_mul_of_nonneg_left (h x) ha
 smul_le_smul_of_nonneg_right _ hp _ _ h x:=mul_le_mul_of_nonneg_right h (hp x)
variable (p q:Pole)
lemma le_iff:p≤q ↔ ∀ x,p x≤q x:=Iff.rfl
def eval (x:Label):Pole →ₗ[ℝ] ℝ where
 toFun p:=p x
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
@[simp] lemma eval_apply (x:Label):eval x p=p x:=rfl
@[simp] lemma mk_apply (f hf x):mk f hf x=f x:=rfl
@[simp] lemma map₂_apply (f hf x):map₂ f hf p q x=f (p x) (q x):=rfl
@[simp] lemma map_apply (f hf x):map f hf p x=f (p x):=rfl
@[simp] lemma zero_apply (x):(0:Pole) x=0:=rfl
@[simp] lemma neg_apply (x):(-p) x = -p x:=rfl
@[simp] lemma add_apply (x):(p+q) x=p x+q x:=rfl
@[simp] lemma sub_apply (x):(p-q) x=p x-q x:=rfl
@[simp] lemma mul_apply (x):(p*q) x=p x*q x:=rfl
@[simp] lemma inf_apply (x):(p⊓q) x=p x⊓q x:=rfl
@[simp] lemma sup_apply (x):(p⊔q) x=p x⊔q x:=rfl
@[simp] lemma abs_apply (x) : |p| x = |p x| := rfl
@[simp] lemma posPart_apply (x):p⁺ x=(p x)⁺ := rfl
@[simp] lemma negPart_apply (x):p⁻ x=(p x)⁻:=rfl
@[simp] lemma smul_apply (a:ℝ) (x):(a•p) x=a*p x:=rfl
@[simp] lemma nsmul_apply (a:ℕ) (x):(a•p) x=a•p x:=rfl
@[simp] lemma zsmul_apply (a:ℤ) (x):(a•p) x=a•p x:=rfl
@[simp] lemma sum_apply {ι:Type*} (s:Finset ι) (f:ι → Pole) (x:Label):
  (∑ i∈s,f i) x = ∑ i∈s,f i x:=
 map_sum (eval x) _ _
def IsPin:Prop := ∀ z,p (.inr z)=0
def IsAnchor:Prop := ∀ x,p (.inl x)=0
def pin:Pole:=⟨_, .pin p.generated⟩
def anchor:Pole:=⟨_, .anchor p.generated⟩
@[simp] lemma pin_inl (x):p.pin (.inl x)=p (.inl x):=rfl
@[simp] lemma pin_inr (z):p.pin (.inr z)=0:=rfl
@[simp] lemma anchor_inl (x):p.anchor (.inl x)=0:=rfl
@[simp] lemma anchor_inr (z):p.anchor (.inr z)=p (.inr z):=rfl
structure AtLevel (p:Pole) (F:Level):Prop where
 place : ∀ ⦃x y:AbsPlace⦄,x.res F=y.res F → p (.inl x)=p (.inl y)
 time : ∀ ⦃z t⦄,F.resTime z=F.resTime t → p (.inr z)=p (.inr t)
open Classical in
def down (F:Level) (v:Place F):ℝ:=
 if h : ∃ x:AbsPlace,x.res F=v then p (.inl h.choose) else 0
def downTime (F:Level) (z:F.Time):ℝ:=
 p (.inr <| (F.surjective_resTime z).choose)
def width:ℝ := ∫ x,p x ∂Label.μ
def atBase (v:Place ℚ):Pole:=
 ⟨_, .base v⟩
def H:Pole:=atBase (.infinite ratInf)
def uniform (f:Place ℚ →₀ ℝ):Pole:=
 f.sum (fun v r => r•atBase v)
def ofPlaces (F:Level) (f:Place F →₀ ℝ):Pole:=
 f.sum (fun v r => r•(Cell.place F v).pole)
open Classical in
def ofFun (f:Label → ℝ):Pole:=
 if h:Generated f then ⟨f,h⟩ else 0
def growth (a:Qbar):Pole:=
 ofFun (Sum.elim (fun x => Real.log (x.abs a)) 0)
end Pole
def hgt (a:Qbar):ℝ:=(Pole.growth a)⁺.width
end BSD.P2
end
namespace BSD.P2
section
abbrev PlaceOver (v:Place ℚ):={x:AbsPlace // x.base=v}
end
section
variable {F L:Level}
lemma Level.below_smul (h:F≤L) (g:L.G) (x:Place L):
  below h (g•x)=restr h g•below h x:=
 letI:Algebra F L:=(incl h).toAlgebra
 x.below_smul_restrictNormal F g
namespace AbsPlace
lemma abs_res (x:AbsPlace) (a:F):(x.res F).abs a=x.abs a:=
 (x.abs_coe a).symm
lemma abs_base (x:AbsPlace) (q:ℚ):x.abs q=x.base.abs q:=by
 obtain ⟨F⟩:Nonempty Level:=inferInstance
 rw [← x.below F, ← Place.abs_algebraMap,abs_res]
 rfl
lemma ext_abs {x y:AbsPlace} (h : ∀ a,x.abs a=y.abs a):x=y:=
 ext fun F => Place.ext_abs fun a => by rw [abs_res,abs_res,h]
lemma AbsoluteImpl.below_res (x:AbsPlace) (h:F≤L):
  Level.below h (x.res L)=x.res F:=by
 let:Algebra F L:=(Level.incl h).toAlgebra
 apply Place.ext_abs
 intro a
 change ((x.res L).below F).abs a=_
 rw [← Place.abs_algebraMap,abs_res,abs_res]
 rfl
instance:SMul GQ AbsPlace where
 smul g x:=
  { base:=x.base
    abs:=x.abs.comp g.symm.toAlgHom.toRingHom.injective
    res F:=F.res g•x.res F
    below F:=by rw [Place.below_smul,below]
    abs_coe {F} a:=by
     change x.abs (g⁻¹ a)=(F.res g•x.res F).abs a
     rw [Place.abs_smul,abs_res, ← F.coe_res g⁻¹ a,map_inv]
     rfl }
@[simp] lemma base_smul (g:GQ) (x:AbsPlace):(g•x).base=x.base:=rfl
@[simp] lemma res_smul (g:GQ) (x:AbsPlace) (F:Level):
  (g•x).res F=F.res g•x.res F:=rfl
lemma abs_smul_apply (g:GQ) (x:AbsPlace) (a:Qbar):
  (g•x).abs (g a)=x.abs a:=
 congrArg x.abs (g.symm_apply_apply a)
instance:MulAction GQ AbsPlace where
 one_smul x:=ext fun _ => by rw [res_smul,map_one,one_smul]
 mul_smul g h x:=ext fun _ => by rw [res_smul,res_smul,res_smul,map_mul,mul_smul]
instance:ContinuousSMul GQ AbsPlace where
 continuous_smul:=continuous_induced_rng.mpr (continuous_pi fun F =>
  (continuous_of_discreteTopology (f:=fun p:F.G×Place F => p.1•p.2)).comp
   ((F.continuous_res.comp continuous_fst).prodMk
    ((continuous_res F).comp continuous_snd)))
@[simp] lemma isArch_smul (g:GQ) (x:AbsPlace):
  (g•x).IsArch ↔ x.IsArch:=Iff.rfl
lemma exists_smul_eq {x y:AbsPlace} (h:x.base=y.base):
  ∃ g:GQ,g•x=y:=by
 let s (F:Level):={g:GQ | (g•x).res F=y.res F}
 have smono:Antitone s:=by
  intro F L h g hg
  show (g•x).res F=y.res F
  simpa only [AbsoluteImpl.below_res] using congrArg (Level.below h)
   (show (g•x).res L=y.res L from hg)
 have scl (F):IsClosed (s F):=
  isClosed_eq ((continuous_res F).comp (continuous_id'.smul continuous_const)) continuous_const
 have sne (F):(s F).Nonempty:=by
  obtain ⟨g,hg⟩:=Place.exists_smul_eq
   (show (x.res F).below ℚ=(y.res F).below ℚ by rw [below,below,h])
  obtain ⟨σ,rfl⟩:=F.surjective_res g
  exact ⟨σ,hg⟩
 obtain ⟨g,hg⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  s smono.directed_ge sne (fun F => (scl F).isCompact) scl
 exact ⟨g,ext (Set.mem_iInter.mp hg)⟩
end AbsPlace
variable {v:Place ℚ}
namespace PlaceOver
def origin (v:Place ℚ):PlaceOver v:=
  ⟨{ base:=v
     abs:=v.absClosure
     res F:=v.over F.toIntermediateField.val
     below _:=v.below_over _
     abs_coe {F} a:=(v.abs_over F.toIntermediateField.val a).symm },
   rfl⟩
instance:Nonempty (PlaceOver v):=⟨origin v⟩
instance:MulAction GQ (PlaceOver v) where
 smul g x:=⟨g•x.1,x.2⟩
 one_smul x:=Subtype.ext (one_smul GQ x.1)
 mul_smul g h x:=Subtype.ext (mul_smul g h x.1)
@[simp] lemma val_smul (g:GQ) (x:PlaceOver v):
  (g•x).val=g•x.1:=rfl
instance:ContinuousSMul GQ (PlaceOver v) where
 continuous_smul:=continuous_induced_rng.mpr
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
instance:MulAction.IsPretransitive GQ (PlaceOver v) where
 exists_smul_eq x y:=
  let ⟨g,hg⟩:=AbsPlace.exists_smul_eq (x.2.trans y.2.symm)
  ⟨g,Subtype.ext hg⟩
instance:CompactSpace (PlaceOver v):=
 Function.Surjective.compactSpace (continuous_id'.smul continuous_const)
  (MulAction.exists_smul_eq GQ (origin v))
end PlaceOver
lemma AbsPlace.abs_origin (v:Place ℚ) (a:Qbar):
  (PlaceOver.origin v).val.abs a=v.absClosure a:=rfl
namespace PlaceOver
lemma smul_origin_eq_iff {g:GQ}:
  g•origin v=origin v ↔ g∈v.decomp:=by
 rw [Subtype.ext_iff,val_smul,v.mem_decomp_iff]
 constructor
 · intro h a
   have he:=AbsPlace.abs_smul_apply g (origin v).val a
   rw [h,AbsPlace.abs_origin,AbsPlace.abs_origin] at he
   exact he
 · intro h
   apply AbsPlace.ext_abs
   intro a
   obtain ⟨a,rfl⟩:=g.surjective a
   rw [AbsPlace.abs_smul_apply,AbsPlace.abs_origin,AbsPlace.abs_origin,h]
end PlaceOver
namespace AbsPlace
instance:TotallyDisconnectedSpace AbsPlace:=
 isEmbedding_res.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
lemma isClopen_base (v:Place ℚ):IsClopen {x:AbsPlace | x.base=v}:=
 (isClopen_discrete {v}).preimage continuous_base
lemma isClopen_res (F:Level) (w:Place F):IsClopen {x:AbsPlace | x.res F=w}:=
 (isClopen_discrete {w}).preimage (continuous_res F)
lemma isCompact_base (v:Place ℚ):IsCompact {x:AbsPlace | x.base=v}:=
 isCompact_iff_compactSpace.mpr (inferInstance:CompactSpace (PlaceOver v))
lemma isCompact_res (F:Level) (w:Place F):IsCompact {x:AbsPlace | x.res F=w}:=
 (isCompact_base (w.below ℚ)).of_isClosed_subset (isClopen_res F w).isClosed <| by
  rintro x (rfl:x.res F=w)
  exact (x.below F).symm
instance:WeaklyLocallyCompactSpace AbsPlace:=
 ⟨fun x => ⟨_,isCompact_base x.base,(isClopen_base _).isOpen.mem_nhds rfl⟩⟩
open scoped LocalNorm PlaceNorm
end AbsPlace
namespace PlaceOver
section Embedding
variable (v) {M:Type*} [NormedField M] [CharZero M] [IsAlgClosed M]
 [NormedAlgebra v.Completion M]
end Embedding
end PlaceOver
end
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD
namespace P2.Level.Isolation
open Filter Topology Polynomial NumberField
variable {K:Type} [Field K]
lemma exists_near (u:AbsoluteValue K ℝ) {r:ℝ} (hr:0≤r) {P:K[X]}
  (hs:P.Splits) (hm:P.Monic) (a:K) (ha:u (P.eval a)<r^P.natDegree):
  ∃ x,P.IsRoot x∧u (a-x)<r:=by
 by_contra! h
 rw [hs.eval_eq_prod_roots_of_monic hm,hs.natDegree_eq_card_roots] at ha
 apply ha.not_ge
 suffices ∀ l:Multiset K,(∀ x∈l,r≤u (a-x)) →
   r^l.card≤u (l.map (fun x => a-x)).prod from
  this _ (fun x hx => h _ ((mem_roots hm.ne_zero).mp hx))
 intro l
 induction l using Multiset.induction with
 | empty => simp
 | cons x l ih =>
   intro hb
   rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,map_mul]
   exact mul_le_mul (hb x (by simp)) (ih (fun y hy => hb y (by simp [hy])))
    (pow_nonneg hr _) (u.nonneg _)
lemma disk (u:AbsoluteValue K ℝ) {a b x:K} {r:ℝ}
  (h₁:u (a-x)<r) (h₂:u (b-x)<r):u (a-b)<r+r:=by
 rw [u.map_sub] at h₂
 exact (u.sub_le ..).trans_lt (add_lt_add h₁ h₂)
lemma fixes_near (u:AbsoluteValue K ℝ) (g:K →+* K) (hgu : ∀ x,u (g x)=u x)
  {r:ℝ} (hr:0≤r) {P:K[X]} (hs:P.Splits) (hm:P.Monic) (hgP:P.map g=P)
  {n:ℕ} (hd:P.natDegree=n) (b:Fin n → K)
  (hgb : ∀ i,g (b i)=b i)
  (hsep : ∀ i j,u (b i-b j)<r+r → i=j)
  (hb : ∀ i,u (P.eval (b i))<r^n)
  (x:K) (hx:P.IsRoot x):g x=x:=by
 classical
 let S:=P.roots.toFinset
 have hS {y:K}:y∈S ↔ P.IsRoot y:=by simp [S,mem_roots hm.ne_zero]
 have h (i) : ∃ y:S,u (b i-y.val)<r:=by
  obtain ⟨y,hy,hyr⟩:=exists_near u hr hs hm (b i) (hd ▸ hb i)
  exact ⟨⟨y,hS.mpr hy⟩,hyr⟩
 choose y hy using h
 have hj:Function.Injective y:=fun i j e =>
  hsep _ _ (disk u (hy i) (e.symm ▸ hy j))
 have hsur:Function.Surjective y:=by
  refine ((Fintype.bijective_iff_injective_and_card y).mpr
   ⟨hj,le_antisymm (Fintype.card_le_of_injective y hj) ?_⟩).2
  rw [Fintype.card_fin,Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans ((hs.natDegree_eq_card_roots.symm.trans hd).le)
 have hx':P.IsRoot (g x):=by simpa only [hgP] using hx.map (f:=g)
 obtain ⟨i,hi⟩:=hsur ⟨x,hS.mpr hx⟩
 obtain ⟨j,hj⟩:=hsur ⟨g x,hS.mpr hx'⟩
 have hi':u (b i-g x)<r:=by
  rw [← hgb, ← map_sub,hgu]
  simpa only [hi] using hy i
 obtain rfl:=hsep i j (disk u hi' (by simpa only [hj] using hy j))
 exact Subtype.mk.inj (hj.symm.trans hi)
variable [NumberField K] [Places K]
lemma approx {v w:Place K} (h:v≠w):
  ∃ t:ℕ → K,Tendsto (fun i => v.abs (t i)) atTop (𝓝 0) ∧
   Tendsto (fun i => w.abs (1-t i)) atTop (𝓝 0):=by
 let p:Bool → Place K:=Bool.rec v w
 have hj:Function.Injective p:=by
  rintro (_|_) (_|_) e
  · rfl
  · exact (h e).elim
  · exact (h e.symm).elim
  · rfl
 let z : ∀ b,(p b).Completion:=Bool.rec (0:v.Completion) (1:w.Completion)
 obtain ⟨x,hx,hx'⟩:=mem_closure_iff_seq_limit.mp (Place.denseRange_pi p hj z)
 choose t ht using hx
 rw [← funext ht,tendsto_pi_nhds] at hx'
 refine ⟨t, ?_, ?_⟩
 · exact (norm_zero (E:=v.Completion)) ▸ (hx' false).norm
 · simp only [Place.abs_apply,map_sub,map_one]
   have h1:Tendsto (fun i => algebraMap K w.Completion (t i)) atTop (𝓝 1):=hx' true
   simpa using (h1.const_sub 1).norm
lemma approx_fixed [IsGalois ℚ K] {v w:Place K} (h:v≠w):
  ∃ t:ℕ → K,Tendsto (fun i => v.abs (t i)) atTop (𝓝 0) ∧
   Tendsto (fun i => w.abs (1-t i)) atTop (𝓝 0) ∧
   ∀ g:Gal(K/ℚ),g•v=v → ∀ i,g (t i)=t i:=by
 let H:=MulAction.stabilizer (Gal(K/ℚ)) v
 let M:=IntermediateField.fixedField H
 have:=IsGalois.tower_top_of_isGalois ℚ M K
 have ne:v.below M≠w.below M:=by
  intro e
  obtain ⟨σ,rfl⟩:=Place.exists_smul_eq e
  have hs:σ.restrictScalars ℚ∈H:=
   IntermediateField.fixingSubgroup_fixedField H ▸
    (IntermediateField.mem_fixingSubgroup_iff M _).mpr
     (fun x hx => σ.commutes (⟨x,hx⟩:M))
  exact h <| (v.restrictScalars_smul (K:=ℚ) σ).symm.trans hs |>.symm
 obtain ⟨t,hv,hw⟩:=approx ne
 refine ⟨fun i => algebraMap M K (t i), ?_, ?_,fun g hg i => ?_⟩
 · simpa only [Place.abs_algebraMap] using hv
 · simpa only [← Place.abs_algebraMap,map_sub,map_one] using hw
 · exact (IntermediateField.mem_fixedField_iff H _).mp (t i).property g hg
lemma sep (u:Place K) (a b:K):
  ∀ᶠ r:ℝ in 𝓝[>] 0,u.abs (a-b)<r+r → a=b:=by
 by_cases h:a=b
 · exact Eventually.of_forall fun _ _ => h
 filter_upwards [eventually_nhdsWithin_of_eventually_nhds
  (gt_mem_nhds (half_pos (u.abs.pos (sub_ne_zero.mpr h))))] with r hr h'
 exact (h'.not_ge ((add_le_add hr.le hr.le).trans_eq (add_halves _))).elim
lemma witness [IsGalois ℚ K] {v w:Place K} (h:v≠w):
  ∃ (a:K) (n:ℕ) (P:K[X]) (r:ℝ),
   P.Monic∧P.natDegree=n∧0<r ∧
   (∀ σ:Gal(K/ℚ),σ•v=v → P.map σ.toRingEquiv.toRingHom=P) ∧
   (∀ σ:Gal(K/ℚ),v.abs (a-σ a)<r+r → σ=1) ∧
   v.abs (P.eval a)<r^n ∧
   (∀ i j:Fin n,w.abs ((i.val:K)-j.val)<r+r → i=j) ∧
   (∀ i:Fin n,w.abs (P.eval (i.val:K))<r^n):=by
 obtain ⟨a,ha⟩:=Field.exists_primitive_element ℚ K
 have ha':IsAlgebraic ℚ a:=Algebra.IsAlgebraic.isAlgebraic a
 rw [IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic ha'] at ha
 let n:=(minpoly ℚ a).natDegree
 have hn:n≠0:=(minpoly.natDegree_pos ha'.isIntegral).ne'
 let b (i:Fin n):K:=i.val
 obtain ⟨r,hr,hv,hw⟩:=((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)).and
  ((eventually_all.mpr (fun σ:Gal(K/ℚ) => sep v a (σ a))).and
   (eventually_all.mpr (fun i => eventually_all.mpr (fun j => sep w (b i) (b j)))))).exists
 let A:=(minpoly ℚ a).map (algebraMap ℚ K)
 have hA:A.IsMonicOfDegree n:=
  ⟨(minpoly.monic ha'.isIntegral).natDegree_map _,(minpoly.monic ha'.isIntegral).map _⟩
 have hAv:A.eval a=0:=by rw [eval_map_algebraMap,minpoly.aeval]
 let B := ∏ i,(X-C (b i))
 have hB:B.IsMonicOfDegree n:=by
  refine ⟨?_,monic_prod_X_sub_C ..⟩
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp
 have hBw (i):B.eval (b i)=0:=by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
 obtain ⟨t,htv,htw,ht⟩:=approx_fixed h
 let P k:=A+C (t k)*(B-A)
 have hP (k):(P k).IsMonicOfDegree n:=
  hA.add_right ((natDegree_C_mul_le ..).trans_lt (hB.natDegree_sub_lt hn hA))
 have hPv:Tendsto (fun k => v.abs ((P k).eval a)) atTop (𝓝 0):=by
  simpa [P,hAv] using htv.mul_const (v.abs (B.eval a))
 have hPw (i):Tendsto (fun k => w.abs ((P k).eval (b i))) atTop (𝓝 0):=by
  have hval (k):(P k).eval (b i)=(1-t k)*A.eval (b i):=by
   simp only [P,eval_add,eval_mul,eval_C,eval_sub,hBw]
   ring
  simpa [hval] using htw.mul_const (w.abs (A.eval (b i)))
 obtain ⟨k,hv',hw'⟩:=((hPv.eventually (gt_mem_nhds (pow_pos hr n))).and
  (eventually_all.mpr (fun i => (hPw i).eventually (gt_mem_nhds (pow_pos hr n))))).exists
 refine ⟨a,n,P k,r,(hP k).2,(hP k).1,hr, ?_, ?_,hv', ?_,hw'⟩
 · intro σ hσ
   let f:=σ.toRingEquiv.toRingHom
   have ha:A.map f=A:=by
    rw [Polynomial.map_map,Subsingleton.elim (f.comp _) (algebraMap ℚ K)]
   have hb:B.map f=B:=by
    simp only [B,b,Polynomial.map_prod,Polynomial.map_sub,map_X,map_natCast,
     Polynomial.map_natCast]
   have ht':f (t k)=t k:=ht _ hσ k
   rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_C,ha,hb,ht']
 · intro σ hσ
   have he:σ.toAlgHom=AlgHom.id ℚ K:=AlgHom.ext_of_adjoin_eq_top ha
    (Set.eqOn_singleton.mpr (hv σ hσ).symm)
   ext x
   exact DFunLike.congr_fun he x
 · exact fun i j e => Fin.ext (Nat.cast_injective (hw i j e))
lemma eventually_mem (x:Qbar):
  ∀ᶠ L:Level in atTop,x∈L.toIntermediateField:=by
 obtain ⟨F,hx⟩:=Level.exists_mem x
 exact (eventually_ge_atTop F).mono (fun _ h => le_iff.mp h hx)
lemma eventually_splits {F:Level} (P:F[X]):
  ∀ᶠ L:Level in atTop, ∀ h:F≤L,(P.map (incl h).toRingHom).Splits:=by
 classical
 let S:=(P.map (algebraMap F Qbar)).roots.toFinset
 filter_upwards [eventually_all.mpr (fun x:S => eventually_mem x.val)] with L hL h
 refine Splits.of_splits_map (algebraMap L Qbar) (IsAlgClosed.splits _) ?_
 rw [Polynomial.map_map]
 change ∀ x∈(P.map (algebraMap F Qbar)).roots,_
 intro x hx
 exact ⟨⟨x,hL ⟨x,Multiset.mem_toFinset.mpr hx⟩⟩,rfl⟩
lemma eventually_of_smul {F:Level} {v w:Place F} (h:v≠w):
  ∀ᶠ L in atTop, ∀ (hFL:F≤L) (x y:Place L) (g:L.G),
   below hFL x=v → below hFL y=w → g•x=x → g•y=y → restr hFL g=1:=by
 obtain ⟨a,n,P,r,hm,hd,hr,hP,hsep,hv,hsep',hw⟩:=witness h
 filter_upwards [eventually_splits P] with L hs hFL x y g hx hy hgx hgy
 let:Algebra F L:=(incl hFL).toAlgebra
 change x.below F=v at hx
 change y.below F=w at hy
 let Q:=P.map (algebraMap F L)
 have hQ:Q.Splits:=hs hFL
 have hQd:Q.natDegree=n:=(hm.natDegree_map _).trans hd
 have hQm:Q.Monic:=hm.map _
 let σ:=restr hFL g
 have hc (z:F):algebraMap F L (σ z)=g (algebraMap F L z):=incl_restr hFL g z
 have hσ:σ•v=v:=by
  rw [← hx, ← x.below_smul_of_commutes g σ (fun z => (hc z).symm),hgx]
 have hgabs (u:Place L) (hu:g•u=u) (z:L):u.abs (g z)=u.abs z:=by
  simpa only [hu,g.symm_apply_apply] using u.abs_smul g (g z)
 have hgQ:Q.map g.toRingEquiv.toRingHom=Q:=by
  have he:g.toRingEquiv.toRingHom.comp (algebraMap F L) =
    (algebraMap F L).comp σ.toRingEquiv.toRingHom:=
   RingHom.ext (fun z => (hc z).symm)
  rw [Polynomial.map_map,he, ← Polynomial.map_map,hP σ hσ]
 obtain ⟨z,hz,hnear⟩:=
  exists_near x.abs hr.le hQ hQm (algebraMap F L a)
   (by rw [hQd,eval_map_apply,x.abs_algebraMap,hx]; exact hv)
 have fixed:g z=z:=by
  refine fixes_near y.abs _ (hgabs y hgy) hr.le hQ hQm hgQ hQd
   (fun i => algebraMap F L i.val) ?_ ?_ ?_ z hz
  · intro i
    rw [map_natCast,map_natCast]
  · intro i j
    rw [← map_sub,y.abs_algebraMap,hy]
    exact hsep' i j
  · intro i
    rw [eval_map_apply,y.abs_algebraMap,hy]
    exact hw i
 apply hsep σ
 rw [← hx, ← x.abs_algebraMap,map_sub,hc]
 refine disk x.abs hnear ?_
 rw [← fixed, ← map_sub,hgabs x hgx]
 exact hnear
lemma card_of_primitive (w:FPlace K) {x:K} {m:ℕ}
  (hm : 0 < m) (hp : ¬ w.p.val ∣ m) (hx : IsPrimitiveRoot x m) :
  m≤w.q:=by
 let z:𝓞 K:=⟨x,IsIntegral.of_pow hm (hx.pow_eq_one ▸ isIntegral_one)⟩
 have hz:IsPrimitiveRoot z m:=
  IsPrimitiveRoot.of_map_of_injective hx RingOfIntegers.coe_injective
 let f:=Ideal.Quotient.mk w.asIdeal
 have hn:NeZero (m:𝓞 K ⧸ w.asIdeal):=⟨by
  rw [← map_natCast (Ideal.Quotient.mk w.asIdeal),Ne,Ideal.Quotient.eq_zero_iff_mem,
   w.natCast_mem]
  exact hp⟩
 have hy:IsPrimitiveRoot (f z) m:=by
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic _ f]
  exact Polynomial.IsRoot.map f (hz.isRoot_cyclotomic hm)
 have:=w.asIdeal.finiteQuotientOfFreeOfNeBot w.toPrime.ne_bot
 rw [w.q_eq,Ideal.absNorm_apply]
 have hj:Function.Injective (fun i:Fin m => f z^i.val):=
  fun i j h => Fin.ext (hy.pow_inj i.isLt j.isLt h)
 change m≤Nat.card (𝓞 K ⧸ w.asIdeal)
 exact (Nat.card_fin m).symm.le.trans (Nat.card_le_card_of_injective _ hj)
lemma eventually_inertiaDeg_gt (p:Nat.Primes) (n:ℕ):
  ∀ᶠ L:Level in atTop, ∀ w:FPlace L,w.p=p → n<w.inertiaDeg ℚ:=by
 let m:=p.val*p.val^n+1
 have hp:=p.property.one_lt
 have hm : 0 < m := Nat.succ_pos _
 have hm':NeZero m:=⟨hm.ne'⟩
 have hp' : ¬ p.val∣m:=by
  rw [← Nat.dvd_add_iff_right (dvd_mul_right _ _),Nat.dvd_one]
  exact hp.ne'
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_root _ (degree_cyclotomic_pos m Qbar hm).ne'
 rw [isRoot_cyclotomic_iff] at hx
 filter_upwards [eventually_mem x] with L hL w hw
 have hx':IsPrimitiveRoot (⟨x,hL⟩:L) m:=
  IsPrimitiveRoot.of_map_of_injective hx (algebraMap L Qbar).injective
 apply lt_of_not_ge
 intro h
 exact (card_of_primitive w hm (hw ▸ hp') hx').not_gt (by
  rw [w.q_eq_p_pow,hw]
  exact (Nat.pow_le_pow_right (by omega) h).trans_lt (Nat.lt_succ_of_le
   (Nat.le_mul_of_pos_left _ (by omega))))
end P2.Level.Isolation
end CurveBSD.BSD
end
end
section
open Filter
namespace CurveBSD.BSD.P2.Level
open Filter
lemma eventually_of_smul {F:Level} {v w:Place F} (h:v≠w):
  ∀ᶠ L in atTop, ∀ (hFL:F≤L) (x y:Place L) (g:L.G),
   below hFL x=v → below hFL y=w → g•x=x → g•y=y → restr hFL g=1:=by
 exact Isolation.eventually_of_smul h
lemma eventually_inertiaDeg_gt (p:Nat.Primes) (n:ℕ):
  ∀ᶠ L:Level in atTop, ∀ w:FPlace L,w.p=p → n<w.inertiaDeg ℚ:=by
 exact Isolation.eventually_inertiaDeg_gt p n
end CurveBSD.BSD.P2.Level
end
noncomputable section
open Filter
namespace CurveBSD.BSD.P2.Primary.Adapt
open Filter Matrix Real
open scoped Classical
variable {v:AbsPlace} {I:Type} [DecidableEq I] [Fintype I]
def Whole (v:AbsPlace) (A:Matrix I I Qbar):Prop:=
 ∀ i j,v.abs (A i j)≤1
def Lower (key:I → ℕ) (A:Matrix I I Qbar):Prop:=
 ∀ i j,key i<key j → A i j=0
variable {A B:Matrix I I Qbar}
lemma Lower.det {key} (h:Lower key A) (hk:Function.Injective key):
  A.det = ∏ i,A i i:=
 @Matrix.det_of_isLowerTriangular _ _ _ _ _ (LinearOrder.lift' key hk) A (fun i j ↦ h i j)
omit [DecidableEq I] in
lemma Whole.mul (h:Whole v A) (k:Whole v B) (hv : ¬v.IsArch):Whole v (A*B):=by
 intro i j; rw [Matrix.mul_apply]
 refine AbsPlace.abs_sum_le_of_not_isArch hv zero_le_one fun _ _ ↦ ?_
 rw [map_mul]; exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (h ..)) (k ..)
lemma Whole.det (h:Whole v A) (hv : ¬v.IsArch):v.abs A.det≤1:=by
 rw [det_apply']
 refine AbsPlace.abs_sum_le_of_not_isArch hv zero_le_one fun _ _ ↦ ?_
 rw [map_mul]
 refine le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (AbsPlace.abs_intCast_le_one hv _)) ?_
 rw [map_prod]
 exact Finset.prod_le_one₀ (fun _ _ ↦ v.abs.nonneg _) (fun _ _ ↦ h ..)
lemma inv_apply (A:Matrix I I Qbar) (i j):
  A⁻¹ i j=(A.updateRow j (Pi.single i 1)).det/A.det:=by
 simp [inv_def,Ring.inverse_eq_inv,adjugate_apply,div_eq_inv_mul]
lemma Whole.inv (h:Whole v A) (hv : ¬v.IsArch) (hd:v.abs A.det=1):
  Whole v A⁻¹:=by
 intro i j
 rw [inv_apply,map_div₀,hd,div_one]
 refine Whole.det (fun k l ↦ ?_) hv
 rw [updateRow_apply,Pi.single_apply]
 split_ifs
 · simp
 · simp
 · exact h ..
end CurveBSD.BSD.P2.Primary.Adapt
end
section
open Filter
namespace CurveBSD
open Polynomial Filter Topology
namespace BSD.P2.Collision
private lemma deriv_coeff (f:ℂ[X]) (n:ℕ):
  iteratedDeriv n (fun z => f.eval z) 0=n.factorial*f.coeff n:=by
 induction n generalizing f with
 | zero => simp [coeff_zero_eq_eval_zero]
 | succ n ih =>
   rw [iteratedDeriv_succ',show deriv (fun z => f.eval z)=(fun z => (derivative f).eval z) from
     funext fun _ => f.deriv,
    ih,coeff_derivative,Nat.factorial_succ]
   push_cast
   ring
lemma cauchy_quotient {q f g:ℂ[X]} {k n:ℕ} {M r:ℝ}
  (hr:0<r) (hq:X^k∣f-g*q) (hg : ∀ z, ‖z‖ ≤ r → g.eval z≠0)
  (hb : ∀ z, ‖z‖ = r → ‖f.eval z‖ / ‖g.eval z‖ ≤ M) (hn:n<k):
  ‖q.coeff n‖ * r^n≤M:=by
 let u (z):=f.eval z/g.eval z
 have pol (p:ℂ[X]) (z):AnalyticAt ℂ (fun w => p.eval w) z:=
  p.differentiable.analyticAt z
 have hu:AnalyticOnNhd ℂ u (Metric.closedBall 0 r):=fun z hz =>
  (pol _ _).div (pol _ _) (hg _ (by simpa using hz))
 have hu0:=hu (0:ℂ) (by simpa using hr.le)
 have h:(k:ℕ∞)≤analyticOrderAt (u-fun w => q.eval w) 0:=by
  obtain ⟨p,hp⟩:=hq
  have hg0:=hg 0 (by simpa using hr.le)
  rw [natCast_le_analyticOrderAt (hu0.sub (pol _ _))]
  refine ⟨(fun w => p.eval w/g.eval w),(pol _ _).div (pol _ _) hg0, ?_⟩
  filter_upwards [(pol g 0).continuousAt.eventually_ne hg0] with z hz
  simp only [Pi.sub_apply,u,sub_zero,smul_eq_mul]
  have:=congrArg (eval z) hp
  simp only [eval_sub,eval_mul,eval_pow,eval_X] at this
  field_simp
  linear_combination this
 rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu0.sub (pol _ _))] at h
 have he:=h n hn
 rw [iteratedDeriv_sub hu0.contDiffAt (pol q 0).contDiffAt,deriv_coeff,sub_eq_zero] at he
 have ht:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
  (hu.differentiableOn.diffContOnCl_ball Set.Subset.rfl)
  (fun z hz => by unfold u; rw [norm_div]; exact hb z (by simpa using hz))
 rw [he,norm_mul,Complex.norm_natCast,(le_div_iff₀ (pow_pos hr _)),mul_assoc] at ht
 exact le_of_mul_le_mul_left ht (by positivity)
lemma cauchy {f:ℂ[X]} {M r:ℝ}
  (hr:0<r) (hb : ∀ z, ‖z‖ = r → ‖f.eval z‖ ≤ M) (n:ℕ):
  ‖f.coeff n‖ * r^n≤M:=
 cauchy_quotient (f:=f) (g:=1) hr (by simp) (by simp) (by simpa) n.lt_succ_self
lemma norm_eval_deg {f:ℂ[X]} {z:ℂ} {d:ℕ} (hd:f.natDegree≤d)
  {M:ℝ} (hm : ∀ i≤d, ‖f.coeff i‖ * ‖z‖ ^ i≤M):
  ‖f.eval z‖ ≤ (d+1:ℝ)*M:=by
 rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
 apply (norm_sum_le ..).trans
 simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] using
  Finset.sum_le_sum (s:=Finset.range (d+1)) (fun i hi =>
   show ‖f.coeff i*z^i‖ ≤ M by
    rw [norm_mul,norm_pow]
    exact hm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
open Real
lemma norm_eval_exp {f:ℂ[X]} {z:ℂ} {d:ℕ} (hd:f.natDegree≤d)
  {u M:ℝ} (hm : ∀ i, ‖f.coeff i‖ ≤ M) (hu:0≤u) (hz : ‖z‖ ≤ exp u):
  ‖f.eval z‖ ≤ exp (log (d+1)+d*u)*M:=by
 rw [exp_add,exp_log (by positivity),mul_assoc,mul_comm _ M,exp_nat_mul]
 apply norm_eval_deg hd
 intro i hi
 have:0≤M:=(norm_nonneg _).trans (hm 0)
 gcongr
 · exact hm i
 · exact (pow_le_pow_left₀ (by positivity) hz i).trans
    (pow_le_pow_right₀ (one_le_exp hu) hi)
end BSD.P2.Collision
end CurveBSD
end
