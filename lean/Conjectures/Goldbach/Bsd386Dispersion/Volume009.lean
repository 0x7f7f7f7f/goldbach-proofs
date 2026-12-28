import Conjectures.Goldbach.Bsd386Dispersion.Volume003
import Conjectures.Goldbach.Bsd386Dispersion.Volume005
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Linear
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Complex.Cardinality
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.Place
open Filter Function
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma injective_finite:Function.Injective (finite:FPlace K → _):=
 fun _ _ => Place.finite.inj
lemma injective_infinite:Function.Injective (infinite:IPlace K → _):=
 fun _ _ => Place.infinite.inj
lemma eventually_cofinite_iff {P:Place K → Prop}:
  (∀ᶠ v in cofinite,P v) ↔ ∀ᶠ v in cofinite,P (.finite v):=by
 constructor
 · exact fun h => injective_finite.tendsto_cofinite.eventually h
 rw [eventually_cofinite,eventually_cofinite]
 intro h
 refine ((h.image finite).union (Set.finite_range infinite)).subset ?_
 rintro (v | v) hv
 · exact Or.inl ⟨v,hv,rfl⟩
 · exact Or.inr ⟨v,rfl⟩
variable {M:Type*}
lemma hasFiniteMulSupport_iff [One M] (f:Place K → M):
  f.HasFiniteMulSupport ↔ (fun v => f (.finite v)).HasFiniteMulSupport:=
 eventually_cofinite_iff (P:=fun v => f v=1)
lemma hasFiniteSupport_iff [Zero M] (f:Place K → M):
  f.HasFiniteSupport ↔ (fun v => f (.finite v)).HasFiniteSupport:=
 eventually_cofinite_iff (P:=fun v => f v=0)
lemma finprod_split [CommMonoid M] (f:Place K → M) (hf:f.HasFiniteMulSupport):
  ∏ᶠ v,f v=(∏ᶠ v,f (.finite v)) * ∏ᶠ v,f (.infinite v):=by
 have hd:Disjoint (Set.range (finite (K:=K))) (Set.range infinite):=by
  rw [Set.disjoint_left]
  rintro _ ⟨v,rfl⟩ ⟨_,h⟩
  cases h
 have hu:Set.univ=Set.range (finite (K:=K))∪Set.range infinite:=by
  apply Set.Subset.antisymm _ (Set.subset_univ _)
  rintro (v | v) -
  · exact Or.inl ⟨v,rfl⟩
  · exact Or.inr ⟨v,rfl⟩
 rw [← finprod_mem_univ,hu,finprod_mem_union' hd (hf.subset Set.inter_subset_right)
  (hf.subset Set.inter_subset_right),finprod_mem_range injective_finite,
  finprod_mem_range injective_infinite]
lemma finsum_split [AddCommMonoid M] (f:Place K → M) (hf:f.HasFiniteSupport):
  ∑ᶠ v,f v=(∑ᶠ v,f (.finite v)) + ∑ᶠ v,f (.infinite v):=by
 have hd:Disjoint (Set.range (finite (K:=K))) (Set.range infinite):=by
  rw [Set.disjoint_left]
  rintro _ ⟨v,rfl⟩ ⟨_,h⟩
  cases h
 have hu:Set.univ=Set.range (finite (K:=K))∪Set.range infinite:=by
  apply Set.Subset.antisymm _ (Set.subset_univ _)
  rintro (v | v) -
  · exact Or.inl ⟨v,rfl⟩
  · exact Or.inr ⟨v,rfl⟩
 rw [← finsum_mem_univ,hu,finsum_mem_union' hd (hf.subset Set.inter_subset_right)
  (hf.subset Set.inter_subset_right),finsum_mem_range injective_finite,
  finsum_mem_range injective_infinite]
end CurveBSD.BSD.Place
end
namespace CurveBSD.BSD.AbsoluteImpl
open IsDedekindDomain NumberField
variable {K:Type} [Field K]
  (a:AbsoluteValue K ℝ) (ha:IsNonarchimedean a)
include ha in
lemma abs_le_one (x:𝓞 K):a (x:K)≤1:=
 letI:=a.toNormedField
 have:IsUltrametricDist K:=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm ha
 norm_le_one_of_integral_int x.property
def center:Ideal (𝓞 K) :=
 { carrier:={x | a (x:K)<1}
 , zero_mem':=by change a 0<1; simp
 , add_mem' hx hy:=(ha _ _).trans_lt (max_lt hx hy)
 , smul_mem' x y hy:=by
    change a ((x:K)*y)<1
    rw [map_mul]
    exact (mul_le_of_le_one_left (a.nonneg _) (abs_le_one a ha x)).trans_lt hy }
lemma mem_center (x:𝓞 K):x∈center a ha ↔ a (x:K)<1:=Iff.rfl
instance:(center a ha).IsPrime where
 ne_top':=by
  rw [Ne,Ideal.eq_top_iff_one,mem_center]
  change ¬ a 1<1
  simp
 mem_or_mem' {x y} h:=by
  contrapose! h
  change ¬ a ((x:K)*y)<1
  rw [not_lt,map_mul]
  exact one_le_mul_of_one_le_of_one_le (not_lt.mp h.1) (not_lt.mp h.2)
variable [NumberField K]
lemma le_one_iff (v:HeightOneSpectrum (𝓞 K)) (hv:v.asIdeal=center a ha) (x:K):
  a x≤1 ↔ v.valuation K x≤1:=by
 have H (y:K) (hy:v.valuation K y≤1):
   a y≤1∧(a y<1 ↔ v.valuation K y<1):=by
  obtain ⟨n,⟨d,hd⟩,e⟩:=v.exists_primeCompl_mul_eq_of_integer y hy
  change d∉v.asIdeal at hd
  dsimp only at e
  have hdv:=v.valuation_eq_one_iff_notMem (K:=K) |>.mpr hd
  rw [hv,mem_center,not_lt] at hd
  have hda:a (algebraMap _ K d)=1:=
   le_antisymm (abs_le_one a ha _) hd
  have ey:=congrArg a e
  have ey':=congrArg (v.valuation K) e
  rw [map_mul,hda,mul_one] at ey
  rw [map_mul,hdv,mul_one] at ey'
  rw [ey,ey',v.valuation_lt_one_iff_mem,hv]
  exact ⟨abs_le_one a ha _,Iff.rfl⟩
 refine ⟨fun hx => ?_,fun h => (H _ h).1⟩
 by_contra! hvx
 have hxi:v.valuation K x⁻¹<1:=by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvx
 have hai:=(H _ hxi.le).2.mpr hxi
 have hx0:x≠0:=by rintro rfl; simp at hvx
 rw [map_inv₀,inv_lt_one₀ (a.pos hx0)] at hai
 exact hai.not_ge hx
include ha in
lemma exists_abs [Places K] (p:Nat.Primes) (hp:a (p.val:K)=(p.val:ℝ)⁻¹):
  ∃ v:FPlace K,v.abs=a:=by
 have hp1:(1:ℝ)<p.val:=by exact_mod_cast p.property.one_lt
 have ht:=inv_lt_one_of_one_lt₀ hp1
 have hmem:(p.val:𝓞 K)∈center a ha:=by
  rw [mem_center]
  simpa [hp] using ht
 have hne:center a ha≠⊥:=by
  intro e
  rw [e,Ideal.mem_bot] at hmem
  exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hmem
 obtain ⟨v,hv⟩:=(FPlace.equivPrime (K:=K)).surjective ⟨center a ha,inferInstance,hne⟩
 have he:v.asIdeal=center a ha:=congrArg HeightOneSpectrum.asIdeal hv
 have hvp:v.p.val=p.val:=
  (Nat.prime_dvd_prime_iff_eq v.p.property p.property).mp
   ((v.natCast_mem _).mp (he.symm ▸ hmem))
 have heq:a.IsEquiv v.abs:=by
  intro x y
  by_cases hy:y=0
  · simp [hy]
  rw [← div_le_one (a.pos hy), ← div_le_one (v.abs.pos hy),
   ← map_div₀, ← map_div₀,le_one_iff a ha v.toPrime he,
   v.abs_apply,v.norm_le_one_iff]
 obtain ⟨c,-,hc⟩:=AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
 have hvp':v.abs (p.val:K)=(p.val:ℝ)⁻¹:=by
  rw [← hvp,v.abs_apply,map_natCast, ← map_natCast (algebraMap ℚ_[v.p] v.Completion),
   norm_algebraMap',Padic.norm_p]
 have hc1:c=1:=(Real.strictAnti_rpow_of_base_lt_one (by positivity) ht).injective (by
  simpa [hp,hvp'] using congrFun hc (p.val:K))
 subst c
 exact ⟨v,DFunLike.ext _ _ fun x => by simpa using (congrFun hc x).symm⟩
end AbsoluteImpl
section
open NumberField IsDedekindDomain
open scoped LocalNorm PlaceNorm Pointwise
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L]
namespace FPlace
lemma exists_abs (a:AbsoluteValue K ℝ) (hna:IsNonarchimedean a)
  (p:Nat.Primes) (hp:a (p.val:K)=(p.val:ℝ)⁻¹):
  ∃ v:FPlace K,v.abs=a:=by
 exact AbsoluteImpl.exists_abs a hna p hp
lemma abs_lt_one_iff_mem (v:FPlace K) (x:𝓞 K):
  v.abs (x:K)<1 ↔ x∈v.asIdeal:=
 (v.norm_lt_one_iff x).trans (v.toPrime.valuation_lt_one_iff_mem _)
lemma abs_le_one (v:FPlace K) (x:𝓞 K):v.abs (x:K)≤1:=
 (v.norm_le_one_iff x).mpr (v.toPrime.valuation_le_one x)
lemma abs_p (v:FPlace K):v.abs (v.p.val:K)=(v.p.val:ℝ)⁻¹:=by
 rw [abs_apply,map_natCast,
  ← map_natCast (algebraMap ℚ_[v.p] v.Completion),norm_algebraMap',Padic.norm_p]
lemma absClosure_p (v:FPlace K):
  v.absClosure (v.p.val:AlgebraicClosure K)=(v.p.val:ℝ)⁻¹:=by
 rw [← map_natCast (algebraMap K (AlgebraicClosure K)),absClosure_algebraMap,abs_p]
lemma abs_injective:Function.Injective (abs (K:=K)):=by
 intro v w h
 apply asIdeal_injective
 ext x
 rw [← abs_lt_one_iff_mem, ← abs_lt_one_iff_mem,h]
lemma ofLocal_exists (v:FPlace K) (j:L →+* AlgebraicClosure v.Completion):
  ∃ w:FPlace L, ∀ x,w.abs x = ‖j x‖ := by
 let a:=(NormedField.toAbsoluteValue _).comp j.injective
 have hn:IsNonarchimedean a:=by
  intro x y
  change ‖j (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _
 have hp:a (v.p.val:L)=(v.p.val:ℝ)⁻¹:=by
  change ‖j _‖ = _
  rw [map_natCast, ← absClosure_p,absClosure_apply,map_natCast]
 obtain ⟨w,h⟩:=exists_abs a hn v.p hp
 exact ⟨w,DFunLike.congr_fun h⟩
def ofLocal (v:FPlace K) (j:L →+* AlgebraicClosure v.Completion):FPlace L:=
 (v.ofLocal_exists j).choose
lemma abs_ofLocal (v:FPlace K) (j:L →+* AlgebraicClosure v.Completion) (x):
  (v.ofLocal j).abs x = ‖j x‖ :=
 (v.ofLocal_exists j).choose_spec x
private lemma exists_pullback (v:FPlace K) (i:L →+* K):
  ∃ w:FPlace L, ∀ x,w.abs x=v.abs (i x):=by
 obtain ⟨w,h⟩:=v.ofLocal_exists
  ((algebraMap _ _).comp ((algebraMap K v.Completion).comp i))
 exact ⟨w,fun x => (h x).trans (norm_algebraMap' (AlgebraicClosure v.Completion)
  (algebraMap K v.Completion (i x)))⟩
lemma abs_algebraMap [Algebra K L] (w:FPlace L) (x:K):
  w.abs (algebraMap K L x)=(w.below K).abs x:=by
 obtain ⟨v,h⟩:=w.exists_pullback (algebraMap K L)
 have hv:v=w.below K:=by
  apply asIdeal_injective
  ext y
  rw [← abs_lt_one_iff_mem,h,asIdeal_below,Ideal.mem_under, ← abs_lt_one_iff_mem]
  rfl
 rw [← hv,h]
omit [NumberField K] [Places K] in
lemma abs_smul [Algebra K L] (w:FPlace L) (σ:Gal(L/K)) (x:L):
  (σ•w).abs x=w.abs (σ.symm x):=by
 obtain ⟨v,h⟩:=w.exists_pullback σ.symm.toAlgHom.toRingHom
 have hv:v=σ•w:=by
  apply asIdeal_injective
  ext y
  rw [← abs_lt_one_iff_mem,h,asIdeal_smul,Ideal.mem_pointwise_smul_iff_inv_smul_mem,
   ← abs_lt_one_iff_mem]
  rfl
 rw [← hv]
 exact h x
end FPlace
namespace IPlace
def ofLocal (v:IPlace K) (j:L →+* AlgebraicClosure v.Completion):IPlace L:=
 equivInfinite.symm (InfinitePlace.mk (v.toComplex.toAlgHom.toRingHom.comp j))
lemma abs_ofLocal (v:IPlace K) (j:L →+* AlgebraicClosure v.Completion) (x):
  (v.ofLocal j).abs x = ‖j x‖ := by
 rw [abs_eq,ofLocal,toInfinite,Equiv.apply_symm_apply]
 rfl
lemma abs_injective:Function.Injective (abs (K:=K)):=by
 intro v w h
 rw [← toInfinite_inj]
 ext
 rw [← abs_eq, ← abs_eq,h]
lemma abs_algebraMap [Algebra K L] (w:IPlace L) (x:K):
  w.abs (algebraMap K L x)=(w.below K).abs x:=by
 rw [abs_eq,abs_eq,toInfinite_below]
 rfl
omit [NumberField K] [Places K] in
lemma abs_smul [Algebra K L] (w:IPlace L) (σ:Gal(L/K)) (x:L):
  (σ•w).abs x=w.abs (σ.symm x):=by
 rw [abs_eq,abs_eq,toInfinite_smul]
 rfl
lemma abs_natCast (v:IPlace K) (n:ℕ):v.abs (n:K)=n:=by
 rw [abs_eq, ← norm_complexEmbedding,map_natCast,Complex.norm_natCast]
lemma abs_ne_finite (v:IPlace K) (w:FPlace K):v.abs≠w.abs:=by
 intro h
 have H:=w.abs_le_one ((2:ℕ):𝓞 K)
 change w.abs ((2:ℕ):K)≤1 at H
 rw [← h,abs_natCast] at H
 norm_num at H
end IPlace
namespace Place
def ofLocal:(v:Place K) → (L →+* AlgebraicClosure v.Completion) → Place L
 | .finite v,j => .finite (v.ofLocal j)
 | .infinite v,j => .infinite (v.ofLocal j)
lemma abs_ofLocal (v:Place K) (j:L →+* AlgebraicClosure v.Completion) (x):
  (v.ofLocal j).abs x = ‖j x‖ := by
 cases v with
 | finite v => exact v.abs_ofLocal j x
 | infinite v => exact v.abs_ofLocal j x
lemma abs_injective:Function.Injective (abs (K:=K)):=by
 rintro (v | v) (w | w) h
 · exact congrArg finite (FPlace.abs_injective h)
 · exact (w.abs_ne_finite v h.symm).elim
 · exact (v.abs_ne_finite w h).elim
 · exact congrArg infinite (IPlace.abs_injective h)
lemma ext_abs {v w:Place K} (h : ∀ x,v.abs x=w.abs x):v=w:=
 abs_injective (DFunLike.ext _ _ h)
lemma abs_algebraMap [Algebra K L] (w:Place L) (x:K):
  w.abs (algebraMap K L x)=(w.below K).abs x:=by
 cases w with
 | finite w => exact w.abs_algebraMap x
 | infinite w => exact w.abs_algebraMap x
omit [NumberField K] [Places K] in
lemma abs_smul [Algebra K L] (w:Place L) (σ:Gal(L/K)) (x:L):
  (σ•w).abs x=w.abs (σ.symm x):=by
 cases w with
 | finite w => exact w.abs_smul σ x
 | infinite w => exact w.abs_smul σ x
end Place
variable [Algebra K L]
namespace Place
variable (v:Place K)
def over (i:L →ₐ[K] AlgebraicClosure K):Place L:=
 v.ofLocal (v.prolong.comp i).toRingHom
lemma abs_over (i:L →ₐ[K] AlgebraicClosure K) (x:L):
  (v.over i).abs x=v.absClosure (i x):=
 v.abs_ofLocal _ _
lemma below_over (i:L →ₐ[K] AlgebraicClosure K):
  (v.over i).below K=v:=
 ext_abs fun x => by rw [← abs_algebraMap,abs_over,AlgHom.commutes,absClosure_algebraMap]
end Place
namespace FPlace
variable (v:FPlace K)
def over (i:L →ₐ[K] AlgebraicClosure K):FPlace L:=
 v.ofLocal (v.prolong.comp i).toRingHom
lemma place_over (i:L →ₐ[K] AlgebraicClosure K):
  (Place.finite v).over i = .finite (v.over i):=rfl
lemma abs_over (i:L →ₐ[K] AlgebraicClosure K) (x:L):
  (v.over i).abs x=v.absClosure (i x):=
 v.abs_ofLocal _ _
lemma below_over (i:L →ₐ[K] AlgebraicClosure K):
  (v.over i).below K=v:=
 Place.finite.inj ((Place.finite v).below_over i)
end FPlace
namespace IPlace
variable (v:IPlace K)
def over (i:L →ₐ[K] AlgebraicClosure K):IPlace L:=
 v.ofLocal (v.prolong.comp i).toRingHom
end IPlace
variable {M:Type} [Field M] [NumberField M] [Places M] [Algebra K M] [Algebra L M]
namespace Place
omit [NumberField K] [Places K] in
lemma below_smul_of_commutes (w:Place M) (σ:Gal(M/K)) (τ:Gal(L/K))
  (h : ∀ x,σ (algebraMap L M x)=algebraMap L M (τ x)):
  (σ•w).below L=τ•w.below L:=by
 apply ext_abs
 intro x
 obtain ⟨x,rfl⟩:=τ.surjective x
 rw [abs_smul, ← abs_algebraMap,abs_smul, ← h,
  AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,abs_algebraMap]
variable [IsScalarTower K L M] (L)
omit [NumberField K] [Places K] in
lemma below_smul_restrictNormal [Normal K L] (w:Place M) (σ:Gal(M/K)):
  (σ•w).below L=σ.restrictNormal L•w.below L:=
 w.below_smul_of_commutes σ _ (fun x => (σ.restrictNormal_commutes L x).symm)
lemma below_over_tower (v:Place K) (i:M →ₐ[K] AlgebraicClosure K):
  (v.over i).below L=v.over (i.comp (IsScalarTower.toAlgHom K L M)):=
 ext_abs fun x => by rw [abs_over, ← abs_algebraMap,abs_over]; rfl
end Place
namespace FPlace
variable [IsScalarTower K L M] (L)
lemma below_over_tower (v:FPlace K) (i:M →ₐ[K] AlgebraicClosure K):
  (v.over i).below L=v.over (i.comp (IsScalarTower.toAlgHom K L M)):=
 Place.finite.inj ((Place.finite v).below_over_tower L i)
end FPlace
namespace IPlace
variable [IsScalarTower K L M] (L)
lemma below_over_tower (v:IPlace K) (i:M →ₐ[K] AlgebraicClosure K):
  (v.over i).below L=v.over (i.comp (IsScalarTower.toAlgHom K L M)):=
 Place.infinite.inj ((Place.infinite v).below_over_tower L i)
end IPlace
end
section
open Topology
lemma exists_extend_norm {k F E:Type*} [Field k] [NormedField F] [NormedField E]
  [CompleteSpace E] (i:k →+* F) (hi:DenseRange i) (j:k →+* E)
  (h : ∀ x, ‖j x‖ = ‖i x‖):
  ∃ f:F →+* E,(∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x,f (i x)=j x:=by
 let:NormedField k:=NormedField.induced _ _ i i.injective
 have ui:=(AddMonoidHomClass.isometry_of_norm i (fun _ => rfl)).isUniformInducing
 have hj:=(AddMonoidHomClass.isometry_of_norm j h).uniformContinuous
 let f:=IsDenseInducing.extendRingHom ui hi hj
 have hc:Continuous f:=
  (uniformContinuous_uniformly_extend ui hi hj).continuous
 have he (x):f (i x)=j x:=uniformly_extend_of_ind ui hi hj x
 exact ⟨f,congrFun (hi.equalizer hc.norm continuous_norm
  (funext fun x => (congrArg norm (he x)).trans (h x))),he⟩
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L]
 {M:Type} [Field M] [NumberField M] [Places M]
 [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
namespace Place
section Extend
variable (v:Place K) {E:Type*} [NormedField E] [CompleteSpace E]
 (j:K →+* E) (h : ∀ x, ‖j x‖ = v.abs x)
def extend:v.Completion →+* E:=
 (exists_extend_norm _ v.dense j h).choose
lemma norm_extend (x) : ‖v.extend j h x‖ = ‖x‖ :=
 (exists_extend_norm _ v.dense j h).choose_spec.1 x
lemma extend_algebraMap (x):
  v.extend j h (algebraMap _ _ x)=j x:=
 (exists_extend_norm _ v.dense j h).choose_spec.2 x
end Extend
variable (w:Place L) {v:Place K}
def completionMap (h:w.below K=v):v.Completion →+* w.Completion:=
 v.extend ((algebraMap L _).comp (algebraMap _ L))
  (fun x => (w.abs_algebraMap x).trans (by rw [h]))
lemma norm_completionMap (h:w.below K=v) (x):
  ‖w.completionMap h x‖ = ‖x‖ :=
 v.norm_extend _ _ x
lemma completionMap_algebraMap (h:w.below K=v) (x):
  w.completionMap h (algebraMap K _ x) =
   algebraMap L _ (algebraMap K L x):=
 v.extend_algebraMap _ _ x
abbrev completionAlg (h:w.below K=v):NormedAlgebra v.Completion w.Completion:=
 letI:=(w.completionMap h).toAlgebra
 { norm_smul_le r x:=by
    rw [Algebra.smul_def]
    change ‖w.completionMap h r*x‖ ≤ _
    rw [norm_mul,norm_completionMap] }
lemma isometry_completionMap (h:w.below K=v):
  Isometry (w.completionMap h):=
 AddMonoidHomClass.isometry_of_norm _ (w.norm_completionMap h)
abbrev baseAlg (K:Type) [Field K] [Algebra K L]:Algebra K w.Completion:=
 ((algebraMap L _).comp (algebraMap K L)).toAlgebra
lemma baseAlg_tower (K:Type) [Field K] [Algebra K L]:
  letI:=w.baseAlg K; IsScalarTower K L w.Completion:=
 letI:=w.baseAlg K; .of_algebraMap_eq (fun _ => rfl)
variable (K) in
def relDegree:ℕ:=
 letI:=w.completionAlg (K:=K) rfl
 Module.finrank (w.below K).Completion w.Completion
structure IsCompletionTower (v:Place K) (w:Place L)
  [NormedAlgebra v.Completion w.Completion]:Prop where
 comm (x:K):
  algebraMap v.Completion w.Completion (algebraMap K _ x) =
   algebraMap L _ (algebraMap K L x)
lemma isCompletionTower (h:w.below K=v):
  letI:=w.completionAlg h; v.IsCompletionTower w:=
 letI:=w.completionAlg h
 ⟨w.completionMap_algebraMap h⟩
private lemma normedAlgebra_ext {F E:Type*} [NormedField F] [NormedField E]
  (a b:NormedAlgebra F E) (h:a.toAlgebra=b.toAlgebra):a=b:=by
 cases a; cases b; cases h; rfl
namespace IsCompletionTower
variable {w} [A:NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
lemma below:w.below K=v:=
 ext_abs fun x => by
  rw [← abs_algebraMap,abs_apply, ← h.comm,norm_algebraMap',abs_apply]
lemma algebraMap_eq (x:v.Completion):
  algebraMap v.Completion w.Completion x=w.completionMap h.below x:=
 congrFun (v.dense.equalizer (continuous_algebraMap _ _)
  (w.isometry_completionMap h.below).continuous
  (funext fun y => (h.comm y).trans (w.completionMap_algebraMap _ y).symm)) x
lemma eq_completionAlg:A=w.completionAlg h.below:=
 normedAlgebra_ext _ _ (Algebra.algebra_ext _ _ h.algebraMap_eq)
lemma finrank:Module.finrank v.Completion w.Completion=w.relDegree K:=by
 have e:=h.below
 subst v
 rw [h.eq_completionAlg]
 rfl
omit h in
lemma finiteDimensional (_h:v.IsCompletionTower w):FiniteDimensional v.Completion w.Completion:=
 .of_locallyCompactSpace _
lemma scalarTower [Algebra K w.Completion] [IsScalarTower K L w.Completion]:
  IsScalarTower K v.Completion w.Completion:=
 .of_algebraMap_eq fun x =>
  (IsScalarTower.algebraMap_apply K L w.Completion x).trans (h.comm x).symm
lemma scalarTower_trans {u:Place M}
  [NormedAlgebra w.Completion u.Completion] [NormedAlgebra v.Completion u.Completion]
  (hwu:w.IsCompletionTower u) (hvu:v.IsCompletionTower u):
  IsScalarTower v.Completion w.Completion u.Completion:=by
 apply IsScalarTower.of_algebraMap_eq
 refine congrFun (v.dense.equalizer (continuous_algebraMap _ _)
  ((continuous_algebraMap w.Completion u.Completion).comp
   (continuous_algebraMap v.Completion w.Completion)) ?_)
 funext x
 simp only [Function.comp_apply,hvu.comm,h.comm,hwu.comm]
 rw [IsScalarTower.algebraMap_apply K L M]
end IsCompletionTower
section Equiv
variable {L':Type} [Field L'] [NumberField L'] [Places L']
variable (w':Place L') (e:L ≃+* L')
lemma exists_completionEquiv (h : ∀ x,w'.abs (e x)=w.abs x):
  ∃ f:w.Completion ≃+* w'.Completion,(∀ x, ‖f x‖ = ‖x‖) ∧
   ∀ x,f (algebraMap L _ x)=algebraMap L' _ (e x):=by
 obtain ⟨f,hf,hc⟩:=exists_extend_norm _ w.dense
  ((algebraMap L' w'.Completion).comp e.toRingHom) h
 have hs:Function.Surjective f:=by
  intro y
  refine w'.dense.induction_on (p:=fun y => y∈Set.range f) y
   (AddMonoidHomClass.isometry_of_norm f hf).isClosedEmbedding.isClosed_range ?_
  intro x
  obtain ⟨x,rfl⟩:=e.surjective x
  exact ⟨_,hc x⟩
 exact ⟨RingEquiv.ofBijective f ⟨f.injective,hs⟩,hf,hc⟩
variable (h : ∀ x,w'.abs (e x)=w.abs x)
def completionEquiv:w.Completion ≃+* w'.Completion:=
 (w.exists_completionEquiv w' e h).choose
lemma norm_completionEquiv (x) : ‖w.completionEquiv w' e h x‖ = ‖x‖ :=
 (w.exists_completionEquiv w' e h).choose_spec.1 x
lemma completionEquiv_algebraMap (x):
  w.completionEquiv w' e h (algebraMap L _ x)=algebraMap L' _ (e x):=
 (w.exists_completionEquiv w' e h).choose_spec.2 x
end Equiv
section Aut
omit [NumberField K] [Places K]
variable (σ:Gal(L/K)) {w':Place L} (e:σ•w=w')
def autCompletionTo:w.Completion ≃+* w'.Completion:=
 w.completionEquiv w' σ.toRingEquiv (fun x => by
  rw [← e,abs_smul]
  exact congrArg w.abs (σ.symm_apply_apply x))
lemma isometry_autCompletionTo:Isometry (w.autCompletionTo σ e):=
 AddMonoidHomClass.isometry_of_norm _ (w.norm_completionEquiv _ _ _)
lemma autCompletionTo_algebraMap (x):
  w.autCompletionTo σ e (algebraMap L _ x)=algebraMap L _ (σ x):=
 w.completionEquiv_algebraMap _ _ _ x
abbrev autCompletion:w.Completion ≃+* (σ•w).Completion:=
 w.autCompletionTo σ rfl
end Aut
end Place
namespace FPlace
variable (w:FPlace L) {v:FPlace K}
abbrev completionMap (h:w.below K=v):v.Completion →+* w.Completion:=
 (Place.finite w).completionMap (v := .finite v) (congrArg Place.finite h)
abbrev completionAlg (h:w.below K=v):NormedAlgebra v.Completion w.Completion:=
 (Place.finite w).completionAlg (v := .finite v) (congrArg Place.finite h)
abbrev baseAlg (K:Type) [Field K] [Algebra K L]:Algebra K w.Completion:=
 (Place.finite w).baseAlg K
variable (K) in
abbrev relDegree:ℕ:=(Place.finite w).relDegree K
abbrev IsCompletionTower (v:FPlace K) (w:FPlace L)
  [NormedAlgebra v.Completion w.Completion]:Prop:=
 (Place.finite v).IsCompletionTower (.finite w)
lemma isCompletionTower (h:w.below K=v):
  letI:=w.completionAlg h; v.IsCompletionTower w:=
 (Place.finite w).isCompletionTower (v := .finite v) (congrArg Place.finite h)
omit [NumberField K] [Places K]
variable (σ:Gal(L/K)) {w':FPlace L}
abbrev autCompletionTo (e:σ•w=w'):w.Completion ≃+* w'.Completion:=
 (Place.finite w).autCompletionTo σ (w' := .finite w') (congrArg Place.finite e)
abbrev autCompletion:w.Completion ≃+* (σ•w).Completion:=
 w.autCompletionTo σ rfl
end FPlace
lemma Place.IsCompletionTower.below_fin {v:FPlace K} {w:FPlace L}
  [NormedAlgebra v.Completion w.Completion] (h:v.IsCompletionTower w):
  w.below K=v:=
 Place.finite.inj h.below
namespace IPlace
variable (w:IPlace L) {v:IPlace K}
abbrev completionMap (h:w.below K=v):v.Completion →+* w.Completion:=
 (Place.infinite w).completionMap (v := .infinite v) (congrArg Place.infinite h)
abbrev completionAlg (h:w.below K=v):NormedAlgebra v.Completion w.Completion:=
 (Place.infinite w).completionAlg (v := .infinite v) (congrArg Place.infinite h)
abbrev baseAlg (K:Type) [Field K] [Algebra K L]:Algebra K w.Completion:=
 (Place.infinite w).baseAlg K
variable (K) in
abbrev relDegree:ℕ:=(Place.infinite w).relDegree K
abbrev IsCompletionTower (v:IPlace K) (w:IPlace L)
  [NormedAlgebra v.Completion w.Completion]:Prop:=
 (Place.infinite v).IsCompletionTower (.infinite w)
omit [NumberField K] [Places K]
variable (σ:Gal(L/K)) {w':IPlace L}
abbrev autCompletionTo (e:σ•w=w'):w.Completion ≃+* w'.Completion:=
 (Place.infinite w).autCompletionTo σ (w' := .infinite w') (congrArg Place.infinite e)
abbrev autCompletion:w.Completion ≃+* (σ•w).Completion:=
 w.autCompletionTo σ rfl
end IPlace
lemma FPlace.isCompletionTower_rat (w:FPlace L):
  (ratPlace w.p).IsCompletionTower w:=by
 constructor
 exact RingHom.congr_fun (Subsingleton.elim
  ((algebraMap (ratPlace w.p).Completion w.Completion).comp (algebraMap ℚ _))
  ((algebraMap L _).comp (algebraMap ℚ L)))
lemma IPlace.isCompletionTower_rat (w:IPlace L):
  ratInf.IsCompletionTower w:=by
 constructor
 exact RingHom.congr_fun (Subsingleton.elim
  ((algebraMap ratInf.Completion w.Completion).comp (algebraMap ℚ _))
  ((algebraMap L _).comp (algebraMap ℚ L)))
namespace Place.IsCompletionTower
variable {v:FPlace K} {w:FPlace L}
 [NormedAlgebra v.Completion w.Completion]
end Place.IsCompletionTower
namespace Place.IsCompletionTower
variable {v:IPlace K} {w:IPlace L}
 [NormedAlgebra v.Completion w.Completion]
end Place.IsCompletionTower
end
namespace CanonicalImpl
open NumberField IsDedekindDomain
open scoped LocalNorm
variable {K:Type} [Field K] [NumberField K]
open InfinitePlace.Completion in
omit [NumberField K] in
private lemma infinite_place (v:InfinitePlace K):
  ∃ (M:InfiniteModel) (i:K →+* M.F),DenseRange i ∧ ∀ x, ‖i x‖ = v x:=by
 obtain ⟨M,e,he⟩ : ∃ (M:InfiniteModel) (e:v.Completion ≃+* M.F),Isometry e:=by
  by_cases h:v.IsReal
  · exact ⟨{ F:=ℝ },ringEquivRealOfIsReal h,isometry_extensionEmbeddingOfIsReal h⟩
  · have hc:=InfinitePlace.not_isReal_iff_isComplex.mp h
    exact ⟨{ F:=ℂ },ringEquivComplexOfIsComplex hc,isometry_extensionEmbedding v⟩
 refine ⟨M,e.toRingHom.comp (algebraMap K v.Completion),?_,?_⟩
 · have hd:DenseRange (algebraMap K v.Completion):=
    (denseRange_coe v).mono <| by rintro _ ⟨x,rfl⟩; exact ⟨WithAbs.equiv _ x,AbsoluteValue.Completion.algebraMap_def v.1 _⟩
   exact e.surjective.denseRange.comp hd he.continuous
 · intro x
   change ‖e _‖ = _
   rw [he.norm_map_of_map_zero (map_zero e)]
   exact (congrArg (fun w:v.Completion => ‖w‖) (AbsoluteValue.Completion.algebraMap_def v.1 x)).trans
    (norm_coe v ((WithAbs.equiv _).symm x))
private lemma exists_emb (v:HeightOneSpectrum (𝓞 K)) (p:Nat.Primes)
  (hp:p.val∣Ideal.absNorm v.asIdeal):
  ∃ i:K →ₐ[ℚ] AlgebraicClosure ℚ_[p],
   ∀ x, ‖i x‖ ≤ 1 ↔ v.valuation K x≤1:=by
 let E:=AlgebraicClosure ℚ_[p]
 let a (i:K →ₐ[ℚ] E):AbsoluteValue K ℝ:=
  (NormedField.toAbsoluteValue E).comp i.toRingHom.injective
 have ha (i):IsNonarchimedean (a i):=by
  intro x y
  change ‖i (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _
 let c i:=AbsoluteImpl.center (a i) (ha i)
 have hu:(v.asIdeal:Set (𝓞 K)) ⊆
   ⋃ i∈(↑(Finset.univ (α:=K →ₐ[ℚ] E)):Set (K →ₐ[ℚ] E)),(c i:Set (𝓞 K)):=by
  intro x hx
  simp only [Finset.coe_univ,Set.mem_univ,exists_prop,true_and,Set.mem_iUnion]
  change ∃ i:K →ₐ[ℚ] E, ‖i x‖ < 1
  by_contra! h
  have h1:1 ≤ ‖(Algebra.norm ℤ x:E)‖ := by
   rw [← map_intCast (algebraMap ℚ E),Algebra.coe_norm_int,
    Algebra.norm_eq_prod_embeddings,norm_prod]
   exact Finset.one_le_prod₀ (fun i _ => h i)
  rw [← map_intCast (algebraMap ℚ_[p] E),norm_algebraMap'] at h1
  apply h1.not_gt
  exact Padic.norm_intCast_lt_one_iff.mpr
   ((Int.natCast_dvd_natCast.mpr hp).trans (Ideal.absNorm_dvd_norm_of_mem hx))
 let j:K →ₐ[ℚ] E:=IsAlgClosed.lift
 obtain ⟨i,-,hi⟩:=(Ideal.subset_union_prime j j (fun _ _ _ _ => inferInstance)).mp hu
 have he:v.asIdeal=c i:=Ideal.IsMaximal.eq_of_le inferInstance
  (Ideal.IsPrime.ne_top inferInstance) hi
 exact ⟨i,AbsoluteImpl.le_one_iff _ _ v he⟩
open IntermediateField
private lemma finite_aux (v:HeightOneSpectrum (𝓞 K)) (p:Nat.Primes) (E:Type)
  [NormedField E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E]
  [CharZero E] [Algebra.IsAlgebraic ℚ_[p] E]
  (i:K →ₐ[ℚ] E) (hi : ∀ x, ‖i x‖ ≤ 1 ↔ v.valuation K x≤1):
  ∃ (M:FiniteModel) (j:K →+* M.F),DenseRange j ∧
   ∀ x, ‖j x‖ ≤ 1 ↔ v.valuation K x≤1:=by
 obtain ⟨α,hα⟩:=Field.exists_primitive_element ℚ K
 let S:=ℚ_[p]⟮i α⟯
 have:FiniteDimensional ℚ_[p] S:=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
 have hiS (x):i x∈S:=
  have H:ℚ⟮α⟯ ≤ (S.restrictScalars ℚ).comap i:=
   adjoin_simple_le_iff.mpr (mem_adjoin_simple_self ℚ_[p] (i α))
  H (show x∈ℚ⟮α⟯ by rw [hα]; trivial)
 let c:=i.toRingHom.fieldRange.topologicalClosure
 have hc:IsClosed (c:Set E):=isClosed_closure
 have hic (x):i x∈c:=subset_closure ⟨x,rfl⟩
 have hpc (x:ℚ_[p]):algebraMap ℚ_[p] E x∈c:=
  (Padic.denseRange_ratCast p).induction_on x
   (hc.preimage (continuous_algebraMap _ _))
   (fun r => by rw [map_ratCast, ← map_ratCast i]; exact hic _)
 have hSc:S.toSubfield≤c:=
  let T:IntermediateField ℚ_[p] E:={ c with algebraMap_mem':=hpc }
  show S≤T from adjoin_simple_le_iff.mpr (hic α)
 let:NontriviallyNormedField S:=
  { non_trivial:=by
     obtain ⟨x,hx⟩:=NormedField.exists_one_lt_norm ℚ_[p]
     exact ⟨algebraMap ℚ_[p] S x,hx.trans_eq (norm_algebraMap' S x).symm⟩ }
 have:LocalFld S:={ toProperSpace:=FiniteDimensional.proper ℚ_[p] S }
 let j:K →+* S:=i.toRingHom.codRestrict S hiS
 have hd:DenseRange j:=by
  apply Metric.denseRange_iff.mpr
  intro y ε hε
  have hy:(y:E)∈closure (Set.range i):=hSc y.property
  obtain ⟨_,⟨x,rfl⟩,hx⟩:=Metric.mem_closure_iff.mp hy ε hε
  exact ⟨x,hx⟩
 exact ⟨{ F:=S,p:=p },j,hd,hi⟩
private lemma finite_place (v:HeightOneSpectrum (𝓞 K)):
  ∃ (M:FiniteModel) (j:K →+* M.F),DenseRange j ∧
   ∀ x, ‖j x‖ ≤ 1 ↔ v.valuation K x≤1:=by
 obtain ⟨p,hp,hp'⟩:=
  Nat.exists_prime_and_dvd (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'
 have:Fact p.Prime:=⟨hp⟩
 obtain ⟨i,hi⟩:=exists_emb v ⟨p,hp⟩ hp'
 exact finite_aux v ⟨p,hp⟩ _ i hi
variable (K)
lemma nonempty:Nonempty (Places K):=by
 choose MF i hd h using finite_place (K:=K)
 choose MI j hd' h' using infinite_place (K:=K)
 exact ⟨{
  fin:=_
  prime:=Equiv.refl _
  finiteModel:=MF
  inf:=_
  arch:=Equiv.refl _
  infiniteModel:=MI
  q:=fun v => Ideal.absNorm v.asIdeal
  q_spec:=fun _ => rfl
  alg:=fun
   | .inl v => (i v).toAlgebra
   | .inr v => (j v).toAlgebra
  dense:=fun
   | .inl v => hd v
   | .inr v => hd' v
  finite_spec:=h
  infinite_spec:=h'
 }⟩
end CanonicalImpl
section
namespace Places
lemma nonempty (K:Type) [Field K] [NumberField K]:Nonempty (Places K):=by
 exact CanonicalImpl.nonempty K
abbrev canonical (K:Type) [Field K] [NumberField K]:Places K:=
 Classical.choice (nonempty K)
end Places
instance {k L:Type} [Field k] [Field L] [Algebra k L]
  (E:IntermediateField k L) [NumberField E]:Places E:=
 Places.canonical E
end
end CurveBSD.BSD
section
open Filter
namespace CurveBSD.BSD
open Topology Filter Polynomial
lemma mem_range_of_isIntegral {K L E:Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [IsAlgClosed L] (i:L →ₐ[K] E)
  {x:E} (hx:IsIntegral K x):
  x∈Set.range i:=
 letI:=i.toRingHom.toAlgebra
 have:IsScalarTower K L E:=
  .of_algebraMap_eq fun x => (i.commutes x).symm
 hx.mem_range_algebraMap_of_minpoly_splits (K:=L) (IsAlgClosed.splits _)
section
variable {K F E L:Type*} [Field K] [NormedField F] [NormedField E]
 [Algebra K F] [Algebra K E] [NormedAlgebra F E] [IsScalarTower K F E]
 [Field L] [Algebra K L] [IsAlgClosed L] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
lemma denseRange_algClosure (hd:DenseRange (algebraMap K F))
  (i:L →ₐ[K] E):DenseRange i:=by
 rw [Metric.denseRange_iff]
 intro x r hr
 have hx:IsIntegral F x:=Algebra.IsIntegral.isIntegral x
 let n:=(minpoly F x).natDegree
 have hn:0<n:=minpoly.natDegree_pos hx
 have hm : 0 < max ‖x‖ 1 := by positivity
 have he:0<(r/max ‖x‖ 1)^n/(n+1:ℝ):=by positivity
 obtain ⟨g,hg,hdeg,hc⟩:=
  exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd (minpoly.monic hx) he
 obtain ⟨y,hy,h⟩:=exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt he (minpoly.aeval F x)
  (minpoly.monic hx) (hg.map _) (by rw [natDegree_map,hdeg]) hc (IsAlgClosed.splits _)
 obtain ⟨y,rfl⟩:=mem_range_of_isIntegral i (x:=y)
  ⟨g,hg,(aeval_map_algebraMap F y g).symm.trans (mem_aroots.mp hy).2⟩
 refine ⟨y, ?_⟩
 rw [dist_eq_norm]
 refine h.trans_eq ?_
 rw [mul_div_cancel₀ _ (by positivity), ← Real.rpow_natCast_mul (by positivity),
  mul_inv_cancel₀ (by positivity),Real.rpow_one,div_mul_cancel₀ _ hm.ne']
end
open scoped LocalNorm PlaceNorm
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace Place
variable (v:Place K)
lemma denseRange_prolong:DenseRange v.prolong:=
 denseRange_algClosure v.dense _
lemma gal_isometry (σ:GalAbs v.Completion):Isometry σ:=
 AddMonoidHomClass.isometry_of_norm σ (norm_algHom σ.toAlgHom)
lemma loc_injective:Function.Injective v.loc:=by
 intro σ τ h
 apply DFunLike.coe_injective
 refine v.denseRange_prolong.equalizer (v.gal_isometry σ).continuous
  (v.gal_isometry τ).continuous (funext fun x => ?_)
 rw [Function.comp_apply,Function.comp_apply, ← v.loc_apply, ← v.loc_apply,h]
end Place
namespace FPlace
variable (v:FPlace K)
lemma denseRange_prolong:DenseRange v.prolong:=
 (Place.finite v).denseRange_prolong
lemma loc_injective:Function.Injective v.loc:=
 (Place.finite v).loc_injective
end FPlace
namespace IPlace
variable (v:IPlace K)
lemma loc_apply (σ:GalAbs v.Completion) (x:AlgebraicClosure K):
  v.prolong (v.loc σ x)=σ (v.prolong x):=
 (Place.infinite v).loc_apply σ x
lemma loc_injective:Function.Injective v.loc:=
 (Place.infinite v).loc_injective
end IPlace
end CurveBSD.BSD
end
namespace CurveBSD.BSD
section
section Lemmas
lemma exists_embedding_factor {F L A C:Type*} [Field F] [Field L] [Field A] [Field C]
  [Algebra F L] [Algebra F A] [Algebra F C]
  [Algebra.IsAlgebraic F L] [IsAlgClosed A]
  (i:L →ₐ[F] C) (j:A →ₐ[F] C):
  ∃ k:L →ₐ[F] A, ∀ x,j (k x)=i x:=by
 let i':L →ₐ[F] j.fieldRange:=
  i.codRestrict j.fieldRange.toSubalgebra (fun x => mem_range_of_isIntegral j
   ((Algebra.IsIntegral.isIntegral x).map i))
 exact ⟨j.equivFieldRange.symm.toAlgHom.comp i',fun x =>
  congrArg Subtype.val (j.equivFieldRange.apply_symm_apply (i' x))⟩
open UniformSpace
variable {K L F E A:Type*} [Field K] [Field L] [Algebra K L]
 [NormedField F] [NormedField E] [NormedField A] [Algebra K F]
 [NormedAlgebra F E] [NormedAlgebra F A] [IsAlgClosed A] [Algebra.IsAlgebraic F E]
lemma exists_extend_alg
  (hd:DenseRange (algebraMap K F)) (i:L →+* E) (hi:DenseRange i)
  (j:L →+* A) (hn : ∀ x, ‖j x‖ = ‖i x‖)
  (hci : ∀ x,i (algebraMap K L x)=algebraMap F E (algebraMap K F x))
  (hcj : ∀ x,j (algebraMap K L x)=algebraMap F A (algebraMap K F x)):
  ∃ f:E →ₐ[F] A, ∀ x,f (i x)=j x:=by
 let a:A →ₐ[F] Completion A:=
  { Completion.coeRingHom with commutes':=fun _ => rfl }
 obtain ⟨g,hg,h⟩:=exists_extend_norm i hi (a.toRingHom.comp j)
  (fun x => (Completion.norm_coe _).trans (hn x))
 have hcomm:g∘algebraMap F E=algebraMap F (Completion A):=by
  refine hd.equalizer
   ((AddMonoidHomClass.isometry_of_norm g hg).continuous.comp (continuous_algebraMap _ _))
   (continuous_algebraMap _ _) (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [← hci,h,RingHom.comp_apply,hcj]
  exact a.commutes _
 let g':E →ₐ[F] Completion A:={ g with commutes':=congrFun hcomm }
 obtain ⟨f,hf⟩:=exists_embedding_factor g' a
 exact ⟨f,fun x => a.injective ((hf _).trans (h x))⟩
end Lemmas
open scoped LocalNorm PlaceNorm
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
namespace Place
variable (v:Place K)
lemma mem_decomp_iff {σ:GalAbs K}:
  σ∈v.decomp ↔ ∀ x,v.absClosure (σ x)=v.absClosure x:=by
 constructor
 · rintro ⟨σ,rfl⟩
   exact v.absClosure_loc σ
 · intro h
   let j:=v.prolong.comp σ.toAlgHom
   have comm (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion) (x):
     i.toRingHom (algebraMap K _ x) =
      algebraMap v.Completion _ (algebraMap K v.Completion x):=
    (i.commutes x).trans (IsScalarTower.algebraMap_apply K v.Completion _ x)
   obtain ⟨f,hf⟩:=exists_extend_alg v.dense v.prolong.toRingHom v.denseRange_prolong
    j.toRingHom h (comm _) (comm _)
   let τ:GalAbs v.Completion:=
    AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ f)
   refine ⟨τ,AlgEquiv.ext fun x => v.prolong.injective ?_⟩
   exact (v.loc_apply τ x).trans (hf x)
namespace IsCompletionTower
variable {v} {w:Place L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
lemma exists_embeddingEquiv:
  ∃ e:{i:L →ₐ[K] AlgebraicClosure K // v.over i=w} ≃
    (w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion),
   ∀ i x,e i (algebraMap L _ x)=v.prolong (i.val x):=by
 have:=h.finiteDimensional
 let A:={i:L →ₐ[K] AlgebraicClosure K // v.over i=w}
 let B:=w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion
 have forward (i:A) : ∃ j:B, ∀ x,j (algebraMap L _ x)=v.prolong (i.val x):=by
  let j:=v.prolong.comp i.val
  exact exists_extend_alg v.dense (algebraMap L w.Completion) w.dense j.toRingHom
   (fun x => (v.abs_over i.val x).symm.trans (by rw [i.property,abs_apply]))
   (fun x => (h.comm x).symm)
   (fun x => (j.commutes x).trans (IsScalarTower.algebraMap_apply K v.Completion _ x))
 have reverse (j:B) : ∃ i:A, ∀ x,j (algebraMap L _ x)=v.prolong (i.val x):=by
  let j':L →ₐ[K] AlgebraicClosure v.Completion:=
   { j.toRingHom.comp (algebraMap L _) with
     commutes':=fun x => by
      change j (algebraMap L _ (algebraMap K L x))=_
      rw [← h.comm,AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  obtain ⟨i,hi⟩:=exists_embedding_factor j' v.prolong
  have:v.over i=w:=by
   apply ext_abs
   intro x
   rw [abs_over,absClosure_apply,hi,abs_apply]
   exact norm_algHom j _
  exact ⟨⟨i,this⟩,fun x => (hi x).symm⟩
 choose f hf using forward
 choose g hg using reverse
 refine ⟨⟨f,g,?_,?_⟩,hf⟩
 · intro i
   exact Subtype.ext (AlgHom.ext fun x => v.prolong.injective
    ((hg (f i) x).symm.trans (hf i x)))
 · intro j
   have hc (k:B):Continuous k:=
    (AddMonoidHomClass.isometry_of_norm k (norm_algHom k)).continuous
   exact DFunLike.coe_injective (w.dense.equalizer (hc _) (hc _)
    (funext fun x => (hf (g j) x).trans (hg j x).symm))
def embeddingEquiv:
  {i:L →ₐ[K] AlgebraicClosure K // v.over i=w} ≃
   (w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion):=
 h.exists_embeddingEquiv.choose
lemma embeddingEquiv_algebraMap (i) (x):
  h.embeddingEquiv i (algebraMap L _ x)=v.prolong (i.val x):=
 h.exists_embeddingEquiv.choose_spec i x
lemma exists_embedding_of_over (i:L →ₐ[K] AlgebraicClosure K) (hi:v.over i=w):
  ∃ j:w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion,
   ∀ x,j (algebraMap L _ x)=v.prolong (i x):=
 ⟨_,h.embeddingEquiv_algebraMap ⟨i,hi⟩⟩
end IsCompletionTower
lemma exists_over {w:Place L} (h:w.below K=v):
  ∃ i:L →ₐ[K] AlgebraicClosure K,v.over i=w:=by
 let:=w.completionAlg h
 have hc:=w.isCompletionTower h
 have:=hc.finiteDimensional
 let i:=hc.embeddingEquiv.symm IsAlgClosed.lift
 exact ⟨i.val,i.property⟩
lemma card_fiber_over {w:Place L} (h:w.below K=v):
  Nat.card {i:L →ₐ[K] AlgebraicClosure K // v.over i=w}=w.relDegree K:=by
 let:=w.completionAlg h
 have hc:=w.isCompletionTower h
 have:=hc.finiteDimensional
 rw [Nat.card_congr hc.embeddingEquiv,Nat.card_eq_fintype_card,AlgHom.card,hc.finrank]
lemma over_eq_iff {i j:L →ₐ[K] AlgebraicClosure K}:
  v.over i=v.over j ↔ ∃ σ∈v.decomp, ∀ x,σ (i x)=j x:=by
 constructor
 · intro h
   let:=(v.over j).completionAlg (v.below_over j)
   have hc:=(v.over j).isCompletionTower (v.below_over j)
   obtain ⟨i',hi⟩:=hc.exists_embedding_of_over i h
   obtain ⟨j',hj⟩:=hc.exists_embedding_of_over j rfl
   obtain ⟨σ,hσ⟩:=exists_gal_postcomp i' j'
   refine ⟨v.loc σ,⟨_,rfl⟩,fun x => embedding_injective v.prolong ?_⟩
   rw [loc_apply, ← hi,hσ,hj]
 · rintro ⟨σ,hσ,h⟩
   apply ext_abs
   intro x
   rw [abs_over,abs_over, ← h,(v.mem_decomp_iff.mp hσ)]
end Place
namespace FPlace
variable (v:FPlace K)
lemma exists_over {w:FPlace L} (h:w.below K=v):
  ∃ i:L →ₐ[K] AlgebraicClosure K,v.over i=w:=by
 obtain ⟨i,hi⟩:=(Place.finite v).exists_over (w := .finite w) (congrArg Place.finite h)
 exact ⟨i,Place.finite.inj hi⟩
end FPlace
namespace IPlace
variable (v:IPlace K)
lemma exists_over {w:IPlace L} (h:w.below K=v):
  ∃ i:L →ₐ[K] AlgebraicClosure K,v.over i=w:=by
 obtain ⟨i,hi⟩:=(Place.infinite v).exists_over (w := .infinite w) (congrArg Place.infinite h)
 exact ⟨i,Place.infinite.inj hi⟩
end IPlace
end
section
open scoped LocalNorm PlaceNorm
open GalAbs
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
namespace Place
variable {v:Place K} {w:Place L} [NormedAlgebra v.Completion w.Completion]
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
 (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
omit [Algebra K L] in
private lemma norm_liftCompletion (x) : ‖j x‖ = ‖x‖ := by
 let:NormedAlgebra v.Completion (AlgebraicClosure w.Completion):=
  { (inferInstance:Algebra v.Completion (AlgebraicClosure w.Completion)) with
    norm_smul_le:=by
     intro r x
     rw [Algebra.smul_def,norm_mul,
      IsScalarTower.algebraMap_apply v.Completion w.Completion (AlgebraicClosure w.Completion),
      norm_algebraMap' _ (algebraMap v.Completion w.Completion r),norm_algebraMap' _ r] }
 exact norm_algHom j x
lemma prolong_algebraMap (v:Place K) (x:K):
  v.prolong (algebraMap K _ x) =
   algebraMap _ _ (algebraMap K v.Completion x):=
 (v.prolong.commutes x).trans (IsScalarTower.algebraMap_apply K v.Completion _ x)
structure Square (v:Place K) (w:Place L) [NormedAlgebra v.Completion w.Completion]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
  (σ:GalAbs K):Prop where
 comm (x:AlgebraicClosure K):j (v.prolong (σ x))=w.prolong (i x)
namespace Square
variable {i j} {σ:GalAbs K} (s:v.Square w i j σ)
include s
lemma tower:v.IsCompletionTower w:=by
 constructor
 intro x
 have hx:=s.comm (algebraMap K _ x)
 rw [AlgEquiv.commutes,prolong_algebraMap,AlgHom.commutes,AlgHom.commutes,
  IsScalarTower.algebraMap_apply v.Completion w.Completion,
  IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),prolong_algebraMap] at hx
 exact (algebraMap _ _).injective hx
lemma absClosure_eq (x):v.absClosure (σ x)=w.absClosure (i x):=by
 rw [absClosure_apply, ← norm_liftCompletion j,s.comm,absClosure_apply]
lemma over:v.over (σ.toAlgHom.comp (embedding i))=w:=
 ext_abs fun x => by
  rw [abs_over,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,s.absClosure_eq,
   embedding_commutes,absClosure_algebraMap]
lemma restrict_loc (τ:GalAbs w.Completion):
  σ*restrict i (w.loc τ)*σ⁻¹=v.loc (restrict j τ):=by
 rw [mul_inv_eq_iff_eq_mul]
 refine AlgEquiv.ext fun x => embedding_injective v.prolong (embedding_injective j ?_)
 rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,loc_apply,s.comm,restrict_apply,
  restrict_apply,s.comm,loc_apply]
lemma mem_decomp_iff (τ:GalAbs L):
  σ*restrict i τ*σ⁻¹∈v.decomp ↔ τ∈w.decomp:=by
 constructor
 · rw [v.mem_decomp_iff,w.mem_decomp_iff]
   intro h y
   obtain ⟨x,rfl⟩:=lift_surjective i y
   specialize h (σ x)
   rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,
    show σ⁻¹ (σ x)=x by simp,s.absClosure_eq,s.absClosure_eq,
    restrict_apply] at h
   exact h
 · rintro ⟨τ,rfl⟩
   exact ⟨_,(s.restrict_loc τ).symm⟩
lemma mem_range_iff (τ:GalAbs v.Completion):
  σ⁻¹*v.loc τ*σ∈(restrict i).range ↔ τ∈(restrict j).range:=by
 constructor
 · rintro ⟨α,hα⟩
   change restrict i α=_ at hα
   have e:σ*restrict i α*σ⁻¹=v.loc τ:=by
    rw [hα]
    group
   have:α∈w.decomp:=(s.mem_decomp_iff α).mp ⟨_,e.symm⟩
   obtain ⟨α,rfl⟩:=this
   exact ⟨α,v.loc_injective ((s.restrict_loc α).symm.trans e)⟩
 · rintro ⟨τ,rfl⟩
   change σ⁻¹*v.loc (restrict j τ)*σ∈_
   rw [← s.restrict_loc]
   exact ⟨w.loc τ,by change restrict i _=_; group⟩
end Square
namespace IsCompletionTower
private lemma aux {F E A:Type*} [Field F] [Field E] [Field A] [Algebra F E]
  [Normal F E] (f g:E →+* A)
  (h : ∀ x,f (algebraMap F E x)=g (algebraMap F E x)):
  ∃ σ:Gal(E/F), ∀ x,f (σ x)=g x:=
 letI:=(g.comp (algebraMap F E)).toAlgebra
 exists_gal_precomp ({ f with commutes':=h }:E →ₐ[F] A)
  { g with commutes':=fun _ => rfl }
lemma exists_square (h:v.IsCompletionTower w)
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion):
  ∃ σ,v.Square w i j σ:=by
 obtain ⟨σ,hσ⟩:=aux (F:=K) (j.toRingHom.comp v.prolong.toRingHom)
  (w.prolong.toRingHom.comp i.toRingHom) (fun x => by
   change j (v.prolong _)=w.prolong (i _)
   rw [prolong_algebraMap,AlgHom.commutes,AlgHom.commutes,
    IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),prolong_algebraMap,
    IsScalarTower.algebraMap_apply v.Completion w.Completion,h.comm])
 exact ⟨σ,⟨hσ⟩⟩
end IsCompletionTower
namespace Square
variable {i j} {σ:GalAbs K} (s:v.Square w i j σ)
include s
lemma change_local (τ:GalAbs v.Completion):
  v.Square w i (j.comp τ.symm.toAlgHom) (v.loc τ*σ):=
 ⟨fun x => by
  rw [AlgEquiv.mul_apply,loc_apply]
  simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
  exact s.comm x⟩
lemma align:
  ∃ i',v.Square w i' j 1∧embedding i'=σ.toAlgHom.comp (embedding i):=by
 let i':=i.comp σ.symm.toAlgHom
 refine ⟨i',⟨fun x => ?_⟩,AlgHom.ext fun x => embedding_injective i' ?_⟩
 · simpa [i'] using s.comm (σ.symm x)
 · rw [embedding_commutes]
   change _=i (σ.symm (σ (embedding i x)))
   rw [AlgEquiv.symm_apply_apply,embedding_commutes]
end Square
namespace IsCompletionTower
variable (h:v.IsCompletionTower w)
include h
lemma exists_square_of_over (a:L →ₐ[K] AlgebraicClosure K) (ha:v.over a=w):
  ∃ i j,v.Square w i j 1∧embedding i=a:=by
 obtain ⟨σ,s⟩:=h.exists_square (lift _ _) (lift _ _)
 obtain ⟨_,⟨τ,rfl⟩,hτ⟩:=v.over_eq_iff.mp (s.over.trans ha.symm)
 obtain ⟨i,s',e⟩:=(s.change_local τ).align
 exact ⟨i,_,s',e.trans (AlgHom.ext hτ)⟩
end IsCompletionTower
namespace Square
variable {i j} (s:v.Square w i j 1)
include s
lemma mem_range_one (τ:GalAbs v.Completion):
  v.loc τ∈(restrict i).range ↔ τ∈(restrict j).range:=by
 simpa using s.mem_range_iff τ
end Square
omit [NormedAlgebra v.Completion w.Completion]
end Place
namespace FPlace
abbrev Square (v:FPlace K) (w:FPlace L) [NormedAlgebra v.Completion w.Completion]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
  (σ:GalAbs K):Prop:=
 (Place.finite v).Square (.finite w) i j σ
end FPlace
namespace Place.IsCompletionTower
variable {v:FPlace K} {w:FPlace L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
 (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
lemma exists_square_of_over_fin (a:L →ₐ[K] AlgebraicClosure K) (ha:v.over a=w):
  ∃ i j,v.Square w i j 1∧embedding i=a:=
 h.exists_square_of_over a (by rw [FPlace.place_over,ha])
end Place.IsCompletionTower
namespace IPlace
abbrev Square (v:IPlace K) (w:IPlace L) [NormedAlgebra v.Completion w.Completion]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
  (σ:GalAbs K):Prop:=
 (Place.infinite v).Square (.infinite w) i j σ
end IPlace
namespace Place.IsCompletionTower
variable {v:IPlace K} {w:IPlace L} [NormedAlgebra v.Completion w.Completion]
variable (h:v.IsCompletionTower w)
include h
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
 (j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
end Place.IsCompletionTower
namespace Place.Square
variable {v:FPlace K} {w:FPlace L} [NormedAlgebra v.Completion w.Completion]
variable {i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L}
 {j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion}
 {σ:GalAbs K} (s:v.Square w i j σ)
include s
end Place.Square
namespace Place.Square
variable {v:IPlace K} {w:IPlace L} [NormedAlgebra v.Completion w.Completion]
variable {i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L}
 {j:AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion}
 {σ:GalAbs K} (s:v.Square w i j σ)
include s
end Place.Square
end
end CurveBSD.BSD
end
section
section
noncomputable section
namespace CurveBSD.BSD.Common
open Polynomial
abbrev Euler (ι:Type*):=ι → Polynomial ℂ
namespace Euler
class Base (ι:Type*) where
 q:ι → ℕ
 one_lt (v:ι):1<q v
 summable {x:ℝ}:1<x → Summable (fun v ↦ (q v:ℝ)^(-x))
export Base (q)
variable {ι:Type*}
def tr (E:Euler ι) (v:ι) (n:ℕ):ℂ:=
 ((E v).roots.map (· ^ n)).sum
def IsReal (E:Euler ι):Prop:=
 ∀ v,(E v).map (starRingEnd ℂ)=E v
def without (E:Euler ι) (S:Set ι):Euler ι:=
 have:=Classical.decPred (· ∈ S)
 fun v ↦ if v∈S then 1 else E v
variable [Base ι]
def D (E:Euler ι) (v:ι) (z:ℂ):ℂ:=
 (E v).reverse.eval ((q v:ℂ)^(-z))
def DS (E:Euler ι) (S:Finset ι) (z:ℂ):ℂ:=
 ∏ v∈S,E.D v z
def L (E:Euler ι) (z:ℂ):ℂ:=
 ∏' v,(E.D v z)⁻¹
structure Good (E:Euler ι) (σ:ℝ):Prop where
 monic (v:ι):(E v).Monic
 root_le (v:ι) (x:ℂ):x∈(E v).roots → ‖x‖ ≤ (q v:ℝ)^σ
 degree_bdd : ∃ d, ∀ v,(E v).natDegree≤d
def logTerm (E:Euler ι) (v:ι) (n:ℕ) (z:ℂ):ℂ:=
 E.tr v (n+1)*((q v:ℂ)^(-z))^(n+1)/(n+1)
def logLocal (E:Euler ι) (v:ι) (z:ℂ):ℂ:=
 ∑' n,E.logTerm v n z
def logL (E:Euler ι) (z:ℂ):ℂ:=
 ∑' v,E.logLocal v z
def negDerivTerm (E:Euler ι) (v:ι) (n:ℕ) (z:ℂ):ℂ:=
 E.tr v (n+1)*((q v:ℂ)^(-z))^(n+1)*Real.log (q v)
instance:Base Nat.Primes where
 q p:=p.val
 one_lt p:=p.prop.one_lt
 summable hx:=by
  exact (Real.summable_nat_rpow.mpr (neg_lt_neg hx)).comp_injective Subtype.val_injective
@[simp] theorem q_natPrime (p:Nat.Primes):q p=p.val:=rfl
end Euler
end CurveBSD.BSD.Common
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD
namespace BSD.Common.Euler
open Polynomial Filter Finset
open scoped Topology
variable {ι:Type*} {E F:Euler ι} {σ τ:ℝ}
lemma reverse_one {R:Type*} [Semiring R]:
  (1:Polynomial R).reverse=1:=by
 simpa using (reverse_add_C (0:Polynomial R) 1)
lemma reverse_X {R:Type*} [Semiring R]:
  (X:Polynomial R).reverse=1:=by
 simpa only [one_mul,reverse_one] using (reverse_mul_X (1:Polynomial R))
lemma reverse_X_sub_C {R:Type*} [CommRing R] [Nontrivial R] (x:R):
  (X-C x).reverse=1-C x*X:=by
 rw [sub_eq_add_neg, ← map_neg,reverse_add_C,reverse_X]
 simp [sub_eq_add_neg]
lemma eval_reverse_eq_prod {R:Type*} [Field R] {P:Polynomial R}
  (h:P.Monic) (hs:P.Splits) (t:R):
  P.reverse.eval t=(P.roots.map (fun x => 1-x*t)).prod:=by
 conv_lhs => rw [hs.eq_prod_roots_of_monic h]
 generalize P.roots=s
 induction s using Multiset.induction_on with
 | empty => simp [reverse_one]
 | @cons a s ih =>
   rw [Multiset.map_cons,Multiset.prod_cons,reverse_mul_of_domain,reverse_X_sub_C,
    eval_mul,ih]
   simp
lemma without_apply (E:Euler ι) (S:Set ι) (v:ι) [Decidable (v∈S)]:
  E.without S v=if v∈S then 1 else E v:=by
 by_cases h:v∈S <;> simp [without,h]
variable [Base ι]
lemma one_lt_q (v:ι):1<(q v:ℝ):=by exact_mod_cast Base.one_lt v
lemma q_pos (v:ι):0<(q v:ℝ):=lt_trans zero_lt_one (one_lt_q v)
lemma two_le_q (v:ι):2≤(q v:ℝ):=by
 exact_mod_cast Nat.succ_le_iff.mpr (Base.one_lt v)
lemma Good.ne_zero (hE:E.Good σ) (v:ι):E v≠0:=(hE.monic v).ne_zero
lemma Good.of_dvd (hF:F.Good σ) (hm : ∀ v,(E v).Monic)
  (hd : ∀ v,E v∣F v):E.Good σ where
 monic:=hm
 root_le v x hx:=by
  apply hF.root_le
  obtain ⟨p,hp⟩:=hd v
  rw [hp,roots_mul (hp ▸ hF.ne_zero v),Multiset.mem_add]
  exact .inl hx
 degree_bdd:=by
  obtain ⟨d,h⟩:=hF.degree_bdd
  exact ⟨d,fun v => (natDegree_le_of_dvd (hd v) (hF.ne_zero v)).trans (h v)⟩
lemma Good.without (hE:E.Good σ) (S:Set ι):(E.without S).Good σ:=by
 classical
 apply hE.of_dvd
 · intro v
   rw [without_apply]
   split
   · exact monic_one
   · exact hE.monic v
 · intro v
   rw [without_apply]
   split <;> simp
lemma Good.norm_tr_le (hE:E.Good σ) (v:ι) (n:ℕ):
  ‖E.tr v n‖ ≤ (E v).natDegree*((q v:ℝ)^σ)^n:=by
 apply (norm_multiset_sum_le _).trans
 rw [Multiset.map_map]
 refine (Multiset.sum_map_le_sum_map _ (fun _ => ((q v:ℝ)^σ)^n) ?_).trans ?_
 · intro x hx
   simpa using pow_le_pow_left₀ (norm_nonneg x) (hE.root_le v x hx) n
 · simp [(IsAlgClosed.splits (E v)).natDegree_eq_card_roots]
lemma D_without (E:Euler ι) (S:Set ι) (v:ι) [Decidable (v∈S)] (z:ℂ):
  (E.without S).D v z=if v∈S then 1 else E.D v z:=by
 rw [D,without_apply]
 split
 · rw [reverse_one,eval_one]
 · rfl
lemma DS_insert [DecidableEq ι] (E:Euler ι) {v:ι} {S:Finset ι} (hv:v∉S)
  (z:ℂ):E.DS (insert v S) z=E.D v z*E.DS S z:=
 prod_insert hv
lemma D_eq_prod {v:ι} (h:(E v).Monic) (z:ℂ):
  E.D v z=((E v).roots.map (fun x => 1-x*(q v:ℂ)^(-z))).prod:=by
 exact eval_reverse_eq_prod h (IsAlgClosed.splits _) _
end BSD.Common.Euler
namespace BSD.Common.Euler
open Polynomial Filter Finset
open scoped Topology
variable {ι:Type*} {E F:Euler ι} {σ τ:ℝ}
open scoped ComplexOrder
variable [Base ι] {z:ℂ}
private lemma roots_log_sum (b:ℂ) (s:Multiset ℂ) (h : ∀ x∈s, ‖x*b‖ < 1):
  HasSum (fun n:ℕ => ((s.map (· ^ (n+1))).sum*b^(n+1))/(n+1))
   ((s.map fun x => -Complex.log (1-x*b)).sum) ∧
  Complex.exp (-((s.map fun x => -Complex.log (1-x*b)).sum)) =
   (s.map fun x => 1-x*b).prod:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | @cons x s ih =>
   simp only [Multiset.mem_cons,forall_eq_or_imp] at h
   have hb:HasSum (fun n:ℕ => (x^(n+1)*b^(n+1))/(n+1))
     (-Complex.log (1-x*b)):=by
    simpa [mul_pow] using (hasSum_nat_add_iff' 1).mpr
     (Complex.hasSum_taylorSeries_neg_log h.1)
   have hne:1-x*b≠0:=sub_ne_zero.mpr (by
    intro e
    simpa [← e] using h.1)
   simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,add_mul,add_div]
   refine ⟨hb.add (ih h.2).1, ?_⟩
   rw [neg_add,Complex.exp_add,neg_neg,Complex.exp_log hne,(ih h.2).2]
lemma norm_q_cpow_neg (v:ι) (z:ℂ):
  ‖(q v:ℂ)^(-z)‖ = (q v:ℝ)^(-z.re):=
 Complex.norm_natCast_cpow_of_pos (Nat.lt_trans Nat.zero_lt_one (Base.one_lt v)) (-z)
lemma conj_q_cpow (v:ι) (z:ℂ):
  starRingEnd ℂ ((q v:ℂ)^z)=(q v:ℂ)^(starRingEnd ℂ z):=by
 simpa using (Complex.conj_cpow (q v) (starRingEnd ℂ z) (by simp [Real.pi_ne_zero.symm])).symm
namespace Good
variable (hE:E.Good σ)
include hE
lemma norm_root_mul_lt (hz:σ<z.re) (v:ι):
  ∀ x∈(E v).roots, ‖x*(q v:ℂ)^(-z)‖ < 1:=by
 intro x hx
 rw [norm_mul]
 refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hE.root_le v x hx) (norm_nonneg _)) ?_
 rw [norm_q_cpow_neg, ← Real.rpow_add (q_pos v)]
 exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_q v) (by linarith)
lemma hasSum_logLocal (hz:σ<z.re) (v:ι):
  HasSum (fun n => E.logTerm v n z) (E.logLocal v z):=
 (roots_log_sum _ _ (hE.norm_root_mul_lt hz v)).1.summable.hasSum
lemma exp_neg_logLocal (hz:σ<z.re) (v:ι):
  Complex.exp (-E.logLocal v z)=E.D v z:=by
 let h:=roots_log_sum _ _ (hE.norm_root_mul_lt hz v)
 rw [(hE.hasSum_logLocal hz v).unique h.1,h.2,D_eq_prod (hE.monic _)]
lemma exp_logLocal (hz:σ<z.re) (v:ι):
  Complex.exp (E.logLocal v z)=(E.D v z)⁻¹:=by
 rw [← hE.exp_neg_logLocal hz,Complex.exp_neg,inv_inv]
lemma D_ne_zero (hz:σ<z.re) (v:ι):E.D v z≠0:=
 hE.exp_neg_logLocal hz v ▸ Complex.exp_ne_zero _
lemma DS_ne_zero (hz:σ<z.re) (S:Finset ι):E.DS S z≠0:=
 prod_ne_zero_iff.mpr fun _ _ => hE.D_ne_zero hz _
end Good
end BSD.Common.Euler
namespace BSD.Common.Euler
open Polynomial Filter Finset
open scoped Topology
variable {ι:Type*} {E F:Euler ι} {σ τ:ℝ}
variable [Base ι] {z:ℂ} {t:ℝ}
def majorant (t:ℝ) (v:ι) (n:ℕ):ℝ:=
 ((q v:ℝ)^(-t))^(n+1)*(1+Real.log (q v))
lemma log_q_pos (v:ι):0<Real.log (q v):=Real.log_pos (one_lt_q v)
lemma majorant_nonneg (t : ℝ) (v : ι) (n : ℕ) : 0 ≤ majorant t v n :=
 mul_nonneg (by positivity) (add_nonneg zero_le_one (log_q_pos v).le)
lemma summable_majorant_row {k:ℕ} (ht:1<t*(k+1)):
  Summable (fun v:ι => majorant t v k):=by
 let r:ℝ:=t*(k+1)
 obtain ⟨u,hu,hur⟩:=exists_between (show 1<r from ht)
 refine Summable.of_nonneg_of_le (fun v => majorant_nonneg t v k) ?_
  ((Base.summable (ι:=ι) ht).add ((Base.summable hu).div_const (r-u)))
 intro v
 have hq:=q_pos v
 unfold majorant
 rw [← Real.rpow_mul_natCast hq.le]
 push_cast
 rw [neg_mul,mul_add,mul_one]
 apply add_le_add_right
 apply le_trans (mul_le_mul_of_nonneg_left
  (Real.log_le_rpow_div hq.le (sub_pos.mpr hur)) (by positivity))
 rw [← mul_div_assoc, ← Real.rpow_add hq]
 rw [show -(t*(↑k+1))+(r-u) = -u by unfold r; ring]
lemma summable_majorant_tail {k:ℕ} (ht:1<t*(k+1)):
  Summable (fun i:ι×ℕ => majorant t i.1 (i.2+k)):=by
 have ht0:0<t:=pos_of_mul_pos_left (zero_lt_one.trans ht) (by positivity)
 have hgeo:=summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num:(0:ℝ)≤2) (-t))
  (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa))
 refine Summable.of_nonneg_of_le (fun i => majorant_nonneg t _ _) ?_
  ((summable_majorant_row (ι:=ι) ht).mul_of_nonneg hgeo
   (fun v => majorant_nonneg t v k) (fun n => pow_nonneg (by positivity) n))
 intro i
 rw [show majorant t i.1 (i.2+k) =
   majorant t i.1 k*((q i.1:ℝ)^(-t))^i.2 by
  unfold majorant; rw [add_assoc,pow_add]; ring]
 apply mul_le_mul_of_nonneg_left _ (majorant_nonneg _ _ _)
 exact pow_le_pow_left₀ (by positivity)
  (Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_q _) (neg_nonpos.mpr ht0.le)) _
lemma summable_majorant (ht:1<t):
  Summable (fun i:ι×ℕ => majorant t i.1 i.2):=
 summable_majorant_tail (k:=0) (by simpa)
namespace Good
variable (hE:E.Good σ)
include hE
lemma norm_tr_mul_le (hz:σ+t≤z.re) (v:ι) (n:ℕ)
  {d:ℕ} (hd:(E v).natDegree≤d):
  ‖E.tr v n*((q v:ℂ)^(-z))^n‖ ≤ d*((q v:ℝ)^(-t))^n:=by
 rw [norm_mul]
 apply le_trans (mul_le_mul_of_nonneg_right (hE.norm_tr_le _ _) (norm_nonneg _))
 rw [norm_pow,norm_q_cpow_neg,mul_assoc, ← mul_pow, ← Real.rpow_add (q_pos _)]
 gcongr
 · exact (one_lt_q v).le
 · linarith
lemma norm_logTerm_le (hz:σ+t≤z.re) (v:ι) (n:ℕ)
  {d:ℕ} (hd:(E v).natDegree≤d):
  ‖E.logTerm v n z‖ ≤ d*majorant t v n:=by
 rw [logTerm,norm_div]
 apply le_trans (div_le_self (norm_nonneg _) (by
  rw [← Nat.cast_add_one,Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n))
 apply (hE.norm_tr_mul_le hz v _ hd).trans
 rw [majorant, ← mul_assoc]
 exact le_mul_of_one_le_right (by positivity) (by linarith [log_q_pos v])
lemma norm_negDerivTerm_le (hz:σ+t≤z.re) (v:ι) (n:ℕ)
  {d:ℕ} (hd:(E v).natDegree≤d):
  ‖E.negDerivTerm v n z‖ ≤ d*majorant t v n:=by
 rw [negDerivTerm,norm_mul,majorant, ← mul_assoc]
 apply mul_le_mul (hE.norm_tr_mul_le hz v _ hd) _ (norm_nonneg _) (by positivity)
 rw [Complex.norm_real,Real.norm_of_nonneg (log_q_pos v).le]
 linarith
lemma summable_logTerm (hz:σ+1<z.re):
  Summable (fun i:ι×ℕ => E.logTerm i.1 i.2 z):=by
 obtain ⟨d,hd⟩:=hE.degree_bdd
 apply ((summable_majorant (t:=z.re-σ) (ι:=ι) (by linarith)).mul_left (d:ℝ)).of_norm_bounded
 intro i
 exact hE.norm_logTerm_le (by linarith) i.1 i.2 (hd _)
lemma hasSum_logL (hz:σ+1<z.re):
  HasSum (fun v => E.logLocal v z) (E.logL z):=
 (hE.summable_logTerm hz).prod.hasSum
lemma hasSum_logTerm (hz:σ+1<z.re):
  HasSum (fun i:ι×ℕ => E.logTerm i.1 i.2 z) (E.logL z):=by
 rw [show E.logL z = ∑' i:ι×ℕ,E.logTerm i.1 i.2 z from
  (hE.summable_logTerm hz).tsum_prod.symm]
 exact (hE.summable_logTerm hz).hasSum
lemma hasProd_exp (hz:σ+1<z.re):
  HasProd (fun v => (E.D v z)⁻¹) (Complex.exp (E.logL z)):=by
 have h:Tendsto (fun S => ∑ v∈S,E.logLocal v z) atTop (𝓝 (E.logL z)):=
  hE.hasSum_logL hz
 have hz':σ<z.re:=by linarith
 simpa only [HasProd,Complex.exp_sum,hE.exp_logLocal hz'] using! h.cexp
lemma exp_logL (hz:σ+1<z.re):Complex.exp (E.logL z)=E.L z:=
 (hE.hasProd_exp hz).tprod_eq.symm
lemma hasProd_L (hz:σ+1<z.re):HasProd (fun v => (E.D v z)⁻¹) (E.L z):=by
 rw [← hE.exp_logL hz]
 exact hE.hasProd_exp hz
lemma L_ne_zero (hz:σ+1<z.re):E.L z≠0:=
 hE.exp_logL hz ▸ Complex.exp_ne_zero _
end Good
open scoped ComplexOrder
lemma Good.L_without (hE:E.Good σ) (hz:σ+1<z.re) (S:Finset ι):
  (E.without S).L z=E.DS S z*E.L z:=by
 classical
 let f (v:ι):=if v∈S then E.D v z else 1
 have hf:HasProd f (E.DS S z):=by
  rw [show E.DS S z = ∏ v∈S,f v from prod_congr rfl fun v hv => (ite_eq_left hv).symm]
  exact hasProd_prod_of_ne_finset_one fun v hv => ite_eq_right hv
 apply ((hE.without _).hasProd_L hz).unique
 convert hf.mul (hE.hasProd_L hz) using 1
 ext v:1
 have hne:=hE.D_ne_zero (by linarith:σ<z.re) v
 by_cases hv:v∈S <;> simp [D_without,hv,f,hne]
end BSD.Common.Euler
namespace BSD.Common.Euler
open Polynomial Filter Finset
open scoped Topology
variable {ι:Type*} {E F:Euler ι} {σ τ:ℝ}
variable [Base ι] {z:ℂ} {k:ℕ}
lemma q_cpow (v:ι) (z:ℂ):
  (q v:ℂ)^z=Complex.exp (Real.log (q v)*z):=by
 rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (q_pos v).ne'),
  Complex.ofReal_log (q_pos v).le,Complex.ofReal_natCast]
lemma analyticAt_D (E:Euler ι) (v:ι) (z:ℂ):
  AnalyticAt ℂ (E.D v) z:=by
 unfold D
 simp_rw [q_cpow]
 exact (analyticAt_const.mul analyticAt_id.neg).cexp.aeval_polynomial (E v).reverse
lemma analyticAt_DS (E:Euler ι) (S:Finset ι) (z:ℂ):
  AnalyticAt ℂ (E.DS S) z:=by
 classical
 induction S using Finset.induction_on with
 | empty => unfold DS; simpa using (analyticAt_const (𝕜:=ℂ) (v:=(1:ℂ)) (x:=z))
 | insert v S hv ih =>
   rw [funext (E.DS_insert hv)]
   exact (E.analyticAt_D _ _).mul ih
lemma hasDerivAt_logTerm (E:Euler ι) (v:ι) (n:ℕ) (z:ℂ):
  HasDerivAt (E.logTerm v n) (-E.negDerivTerm v n z) z:=by
 unfold logTerm negDerivTerm
 simp_rw [q_cpow, ← Complex.exp_nat_mul]
 have h:=(((((hasDerivAt_id' z).neg.const_mul (Real.log (q v):ℂ)).const_mul
  ((n+1:ℕ):ℂ)).cexp).const_mul (E.tr v (n+1))).div_const (n+1)
 convert! h using 1
 have:(n:ℂ)+1≠0:=by exact_mod_cast n.succ_ne_zero
 push_cast
 simp only [Pi.neg_apply]
 field_simp
lemma analyticAt_logTerm (E:Euler ι) (v:ι) (n:ℕ) (z:ℂ):
  AnalyticAt ℂ (E.logTerm v n) z:=
 (show DifferentiableOn ℂ _ Set.univ from fun w _ =>
  (E.hasDerivAt_logTerm v n w).differentiableAt.differentiableWithinAt).analyticAt univ_mem
def tail (E:Euler ι) (k:ℕ) (z:ℂ):=
 ∑' i:ι×ℕ,E.logTerm i.1 (i.2+k) z
private lemma hp_mem {a:ℝ} (hz:a<z.re):{w:ℂ | a<w.re}∈𝓝 z:=
 (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
namespace Good
variable (hE:E.Good σ)
include hE
private lemma tail_aux (hz:σ+1/(k+1)<z.re):
  AnalyticAt ℂ (E.tail k) z ∧
  HasSum (fun i:ι×ℕ => E.negDerivTerm i.1 (i.2+k) z) (-deriv (E.tail k) z):=by
 obtain ⟨t,ht,htz⟩:=exists_between (show 1/((k:ℝ)+1)<z.re-σ by linarith)
 obtain ⟨d,hd⟩:=hE.degree_bdd
 have hsum:=(summable_majorant_tail (ι:=ι) ((div_lt_iff₀ (by positivity)).mp ht)).mul_left (d:ℝ)
 have ho:IsOpen {w:ℂ | σ+t<w.re}:=isOpen_lt continuous_const Complex.continuous_re
 have hm:=show z∈{w:ℂ | σ+t<w.re} from (by simp only [Set.mem_ofPred_eq]; linarith)
 have hf (i:ι×ℕ):DifferentiableOn ℂ (E.logTerm i.1 (i.2+k)) {w | σ+t<w.re}:=
  fun w _ => (E.analyticAt_logTerm _ _ _).differentiableAt.differentiableWithinAt
 have hb (i:ι×ℕ) (w:ℂ) (hw:σ+t<w.re):=
  hE.norm_logTerm_le hw.le i.1 (i.2+k) (hd _)
 constructor
 · exact (Complex.differentiableOn_tsum_of_summable_norm hsum hf ho hb).analyticAt (ho.mem_nhds hm)
 · have he (v:ι) (n:ℕ):=(E.hasDerivAt_logTerm v n z).deriv
   simpa only [he,neg_neg] using!
    (Complex.hasSum_deriv_of_summable_norm hsum hf ho hb hm).neg
lemma analyticAt_tail (hz:σ+1/(k+1)<z.re):AnalyticAt ℂ (E.tail k) z:=
 (hE.tail_aux hz).1
private lemma tail_zero_eq (hz:σ+1<z.re):
  E.tail 0 =ᶠ[𝓝 z] E.logL:=by
 filter_upwards [hp_mem hz] with w hw using (hE.hasSum_logTerm hw).tsum_eq
lemma analyticAt_logL (hz:σ+1<z.re):AnalyticAt ℂ E.logL z:=
 (hE.analyticAt_tail (k:=0) (by simpa)).congr (hE.tail_zero_eq hz)
lemma hasSum_negDerivTerm (hz:σ+1<z.re):
  HasSum (fun i:ι×ℕ => E.negDerivTerm i.1 i.2 z) (-deriv E.logL z):=by
 rw [← (hE.tail_zero_eq hz).deriv_eq]
 exact (hE.tail_aux (k:=0) (by simpa)).2
private lemma exp_eq (hz:σ+1<z.re):
  (Complex.exp∘E.logL) =ᶠ[𝓝 z] E.L:=by
 filter_upwards [hp_mem hz] with w hw using hE.exp_logL hw
lemma analyticAt_L (hz:σ+1<z.re):AnalyticAt ℂ E.L z:=
 (hE.analyticAt_logL hz).cexp.congr (hE.exp_eq hz)
lemma logDeriv_L (hz:σ+1<z.re):logDeriv E.L z=deriv E.logL z:=by
 have hh:=(hE.analyticAt_logL hz).differentiableAt.hasDerivAt.cexp
 rw [logDeriv_apply, ← (hE.exp_eq hz).deriv_eq]
 rw [Function.comp_def,hh.deriv, ← hE.exp_logL hz]
 field_simp
end Good
def bound (ι:Type*) [Base ι] (t:ℝ) (k:ℕ):ℝ:=
 ∑' i:ι×ℕ,majorant t i.1 (i.2+k)
lemma bound_nonneg (t:ℝ) (k:ℕ):0≤bound ι t k:=
 tsum_nonneg (fun _ => majorant_nonneg _ _ _)
namespace Good
variable (hE:E.Good σ) {d:ℕ} (hd : ∀ v,(E v).natDegree≤d) {t:ℝ}
include hE hd
lemma norm_logDeriv_le (ht:1<t) (hz:σ+t≤z.re):
  ‖logDeriv E.L z‖ ≤ d*bound ι t 0:=by
 have hz':σ+1<z.re:=by linarith
 rw [hE.logDeriv_L hz', ← norm_neg, ← (hE.hasSum_negDerivTerm hz').tsum_eq]
 exact tsum_of_norm_bounded ((summable_majorant ht).hasSum.mul_left (d:ℝ))
  (fun _ => hE.norm_negDerivTerm_le hz _ _ (hd _))
omit hd
end Good
end BSD.Common.Euler
end CurveBSD
end
namespace CurveBSD.BSD.Common
open Polynomial
section Linear
variable {k V:Type*} [Field k] [IsAlgClosed k]
 [AddCommGroup V] [Module k V] [FiniteDimensional k V]
 (f:Module.End k V)
lemma det_aeval (p:k[X]):
  LinearMap.det (aeval f p) =
   (f.charpoly.roots.map (fun x => p.eval x)).prod:=by
 let P (q:k[X]):=
  LinearMap.det (aeval f q)=(f.charpoly.roots.map (fun x => q.eval x)).prod
 have s:=IsAlgClosed.splits f.charpoly
 have m {q r} (h:P q) (h':P r):P (q*r):=by
  unfold P at *
  simp only [map_mul,h,h',eval_mul,Multiset.prod_map_mul]
 have c (a:k):P (C a):=by
  unfold P
  rw [aeval_C,Algebra.algebraMap_eq_smul_one,LinearMap.det_smul,map_one,mul_one]
  simp only [eval_C,Multiset.map_const',Multiset.prod_replicate,
   ← s.natDegree_eq_card_roots,f.charpoly_natDegree]
 have l (a:k):P (C a-X):=by
  unfold P
  simp only [map_sub,aeval_C,aeval_X, ← LinearMap.eval_charpoly,
   s.eval_eq_prod_roots,f.charpoly_monic.leadingCoeff,one_mul,eval_sub,eval_C,eval_X]
 change P p
 have hp:=IsAlgClosed.splits p
 induction hp using Submonoid.closure_induction with
 | mem q h =>
   rcases h with (⟨a,rfl⟩|⟨a,rfl⟩)
   · exact c a
   · rw [show X+C a=C (-1)*(C (-a)-X) by simp]
     exact m (c _) (l _)
 | one => simpa using c 1
 | mul _ _ _ _ i j => exact m i j
lemma roots_charpoly_aeval (p:k[X]):
  (aeval f p).charpoly.roots=f.charpoly.roots.map (fun x => p.eval x):=by
 have e:(aeval f p).charpoly =
   ((f.charpoly.roots.map (fun x => p.eval x)).map (fun a => X-C a)).prod:=by
  apply Polynomial.funext; intro t
  rw [LinearMap.eval_charpoly, ← aeval_C, ← map_sub,det_aeval,
   eval_multiset_prod]
  simp only [eval_sub,eval_C,eval_X,Multiset.map_map,Function.comp_def]
 rw [e,roots_multiset_prod_X_sub_C]
lemma roots_charpoly_pow (n:ℕ):
  (f^n).charpoly.roots=f.charpoly.roots.map (· ^ n):=by
 simpa using roots_charpoly_aeval f (X^n)
lemma trace_pow (n:ℕ):
  LinearMap.trace k V (f^n)=(f.charpoly.roots.map (· ^ n)).sum:=by
 rw [← roots_charpoly_pow]
 exact Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)
end Linear
lemma Euler.tr_eq_trace {ι:Type*} {E:Euler ι} {v:ι}
  {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {f:Module.End ℂ V} (h:E v=f.charpoly) (n:ℕ):
  E.tr v n=LinearMap.trace ℂ V (f^n):=by
 rw [tr,h,trace_pow]
section PowerSums
variable {k:Type*} [Field k] [CharZero k]
end PowerSums
end BSD.Common
section
namespace BSD
variable {K:Type} [Field K] [NumberField K] [Places K]
def FPlace.frob (v:FPlace K) (geo:Bool):Subgroup.normalizer (v.inertia:Set (GalAbs K)):=
 let a:Subgroup.normalizer (v.inertia:Set (GalAbs K)):=⟨v.arithFrob,v.arithFrob_mem_normalizer⟩
 if geo then a⁻¹ else a
@[simp] theorem FPlace.frob_true (v:FPlace K):
  (v.frob true:GalAbs K)=v.arithFrob⁻¹:=rfl
@[simp] theorem FPlace.frob_false (v:FPlace K):
  (v.frob false:GalAbs K)=v.arithFrob:=rfl
namespace Common
variable {k V:Type*} [Field k] [AddCommGroup V] [Module k V]
 (geo:Bool) (ρ:Representation k (GalAbs K) V) (v:FPlace K)
def frobOp:Module.End k (inertiaSpace ρ v.inertia):=
 inertiaRep ρ _ (v.frob geo)
@[simp] theorem frobOp_apply (x:inertiaSpace ρ v.inertia):
  (frobOp geo ρ v x:V)=ρ (v.frob geo) x:=rfl
open scoped Classical in
def frobPoly:Polynomial k:=
 if _:FiniteDimensional k (inertiaSpace ρ v.inertia)
 then (frobOp geo ρ v).charpoly else 1
variable [FiniteDimensional k V]
lemma frobPoly_eq:frobPoly geo ρ v=(frobOp geo ρ v).charpoly:=
 by rw [frobPoly,dite_eq_left (by infer_instance)]
lemma frobPoly_monic:(frobPoly geo ρ v).Monic:=by
 rw [frobPoly_eq]
 exact LinearMap.charpoly_monic _
lemma frobPoly_natDegree_le:
  (frobPoly geo ρ v).natDegree≤Module.finrank k V:=by
 rw [frobPoly_eq,LinearMap.charpoly_natDegree]
 exact Submodule.finrank_le _
lemma frobPoly_unramified (h:v.inertia≤ρ.ker):
  frobPoly geo ρ v=(ρ (v.frob geo)).charpoly:=by
 let e:inertiaSpace ρ v.inertia ≃ₗ[k] V:=
  { (inertiaSpace ρ v.inertia).subtype with
    invFun:=fun x => ⟨x,fun g => DFunLike.congr_fun (h g.2) x⟩
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl }
 have he:ρ (v.frob geo)=e.conj (frobOp geo ρ v):=by ext; rfl
 rw [frobPoly_eq,he,LinearEquiv.charpoly_conj]
end Common
end BSD
namespace BSD.Common.Euler
variable {K:Type} [Field K] [NumberField K] [Places K]
instance:Base (FPlace K) where
 q:=FPlace.q
 one_lt:=FPlace.one_lt_q
 summable {x} hx:=by
  rw [← (Equiv.sigmaFiberEquiv (FPlace.below ℚ)).summable_iff]
  rw [summable_sigma_of_nonneg (by intro; unfold Function.comp; positivity)]
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  change Summable (fun v:FPlace ℚ =>
   ∑' w:{w:FPlace K // w.below ℚ=v},(w.val.q:ℝ)^(-x))
  have h:Summable (fun v:FPlace ℚ => (v.q:ℝ)^(-x)):=
   Base.summable (ι:=Nat.Primes) hx
  refine Summable.of_nonneg_of_le (fun v => tsum_nonneg (by intro; positivity)) ?_
   (h.mul_left (Module.finrank ℚ K:ℝ))
  intro v
  rw [tsum_fintype]
  apply le_trans _ (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (v.card_fiber_le K)) (by positivity))
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun w _ => Real.rpow_le_rpow_of_nonpos
   (Nat.cast_pos.mpr v.q_pos)
   (Nat.cast_le.mpr (by simpa [w.prop] using w.val.q_below_le ℚ)) (by linarith))
lemma q_fPlace (v:FPlace K):q v=v.q:=rfl
end BSD.Common.Euler
end
namespace BSD.Common.Euler
open Polynomial
variable (K:Type) [Field K] [NumberField K] [Places K]
variable {F:Type} [Field F] [NumberField F] [Places F] [Algebra K F]
def induce (E:Euler (FPlace F)):Euler (FPlace K):=
 fun v => ∏ w:{w:FPlace F // w.below K=v},
  expand ℂ (w.val.inertiaDeg K) (E w.val)
private lemma reverse_eval_expand (p:ℂ[X]) (n:ℕ) (x:ℂ) (hx:x≠0):
  (expand ℂ n p).reverse.eval x=p.reverse.eval (x^n):=by
 have h (q:ℂ[X]) (y:ℂ) (hy:y≠0):
   q.reverse.eval y*y⁻¹^q.natDegree=q.eval y⁻¹:=by
  let:=invertibleOfNonzero (inv_ne_zero hy)
  simpa only [invOf_eq_inv,inv_inv,eval₂_id] using eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ q
 apply mul_right_cancel₀ (pow_ne_zero (expand ℂ n p).natDegree (inv_ne_zero hx))
 rw [h _ _ hx,natDegree_expand,mul_comm p.natDegree,pow_mul,inv_pow,
  h _ _ (pow_ne_zero n hx),expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,inv_pow]
lemma D_induce (E:Euler (FPlace F)) (v:FPlace K) (z:ℂ):
  (E.induce K).D v z = ∏ w:{w:FPlace F // w.below K=v},E.D w.val z:=by
 have hx:(v.q:ℂ)^(-z)≠0:=by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast v.q_pos.ne')]
  exact Complex.exp_ne_zero _
 unfold D induce
 generalize (Finset.univ:Finset {w:FPlace F // w.below K=v})=S
 classical
 induction S using Finset.induction_on with
 | empty => simp [reverse_one]
 | @insert w S hw ih =>
   rw [Finset.prod_insert hw,Finset.prod_insert hw,reverse_mul_of_domain,
    eval_mul,ih,q_fPlace,q_fPlace,
    reverse_eval_expand _ _ _ hx,
    w.val.q_eq_pow K,w.prop,Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    mul_comm _ (-z),Complex.cpow_mul_nat]
variable {E:Euler (FPlace F)} {σ:ℝ}
lemma Good.L_induce (hE:E.Good σ) {z:ℂ} (hz:σ+1<z.re):
  (E.induce K).L z=E.L z:=by
 apply HasProd.tprod_eq
 have h:=(Equiv.sigmaFiberEquiv (FPlace.below K)).hasProd_iff.mpr (hE.hasProd_L hz)
 apply h.sigma; intro v
 rw [D_induce, ← Finset.prod_inv_distrib]
 exact hasProd_fintype _
lemma natDegree_induce_le {d:ℕ} (hd : ∀ w,(E w).natDegree≤d) (v:FPlace K):
  (E.induce K v).natDegree≤d*Module.finrank K F:=by
 rw [induce, ← v.sum_ramification_inertia F,Finset.mul_sum]
 refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
 rw [natDegree_expand]
 exact Nat.mul_le_mul (hd _) (Nat.le_mul_of_pos_left _ (w.val.ramificationIdx_pos K))
lemma Good.induce (hE:E.Good σ):(E.induce K).Good σ where
 monic v:=monic_prod_of_monic _ _ fun w _ =>
  (hE.monic w.val).expand (w.val.inertiaDeg_pos K)
 degree_bdd:=hE.degree_bdd.elim fun _ hd => ⟨_,natDegree_induce_le K hd⟩
 root_le v x hx:=by
  have h:=(mem_roots'.mp hx).2
  rw [IsRoot.def,Euler.induce,eval_prod,Finset.prod_eq_zero_iff] at h
  obtain ⟨w,_,hw⟩:=h
  rw [expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X] at hw
  have hr:=hE.root_le w.val _ ((mem_roots (hE.monic _).ne_zero).mpr hw)
  rw [norm_pow,q_fPlace,w.val.q_eq_pow K,w.prop,Nat.cast_pow,
   ← Real.rpow_natCast_mul (by positivity),mul_comm _ σ,
   Real.rpow_mul_natCast (by positivity)] at hr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
   (w.val.inertiaDeg_pos K).ne').mp hr
end CurveBSD.BSD.Common.Euler
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory Topology
structure CRep (R G:Type) [CommRing R] [Group G] [TopologicalSpace G] where
 V:Type
 [add:AddCommGroup V]
 [mod:Module R V]
 [top:TopologicalSpace V]
 [topAdd:IsTopologicalAddGroup V]
 [constSMul:ContinuousConstSMul R V]
 ρ:Representation R G V
 cont:Continuous (fun x:G×V => ρ x.1 x.2)
namespace CRep
variable {R G:Type} [CommRing R] [Group G] [TopologicalSpace G]
instance projection500L40p1:BsdAux.TypeOf (@add) := @add
instance projection500L40p2:BsdAux.TypeOf (@top) := @top
instance projection500L40p3:BsdAux.TypeOf (@topAdd) := @topAdd
instance projection500L40p4:BsdAux.TypeOf (@constSMul) := @constSMul
instance (priority:=1100) projection500L41p1:BsdAux.TypeOf (@mod) := @mod
instance:CoeSort (CRep R G) Type:=⟨V⟩
section Of
variable {W:Type} [AddCommGroup W] [Module R W]
abbrev of [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousConstSMul R W]
  (ρ:Representation R G W)
  (cont:Continuous (fun x:G×W => ρ x.1 x.2)):CRep R G:=
 ⟨W,ρ,cont⟩
abbrev ofDiscrete [TopologicalSpace W] [DiscreteTopology W] [IsTopologicalGroup G] (ρ:Representation R G W)
  (cont : ∀ x, ∀ᶠ g in 𝓝 (1:G),ρ g x=x):CRep R G:=
 letI:ContinuousConstSMul R W:=⟨fun _ => continuous_of_discreteTopology⟩
 of ρ (continuous_prod_of_discrete_right.2 fun w =>
  continuous_iff_continuousAt.2 fun g =>
  (continuousAt_const (y:=ρ g w)).congr_of_eventuallyEq (by
   have h:Filter.Tendsto (fun h => g⁻¹*h) (𝓝 g) (𝓝 1):=by
    simpa only [inv_mul_cancel] using
     (show Continuous (fun h => g⁻¹*h) by fun_prop).tendsto g
   filter_upwards [h.eventually (cont w)] with h hh
   simpa using congrArg (ρ g) hh))
def discrete [IsTopologicalGroup G] (ρ:Representation R G W)
  (cont : ∀ x, ∀ᶠ g in 𝓝 (1:G),ρ g x=x):CRep R G:=
 letI:TopologicalSpace W:=⊥
 letI:DiscreteTopology W:=⟨rfl⟩
 ofDiscrete ρ cont
instance [IsTopologicalGroup G] (ρ:Representation R G W)
  (h : ∀ x, ∀ᶠ g in 𝓝 (1:G),ρ g x=x):
  DiscreteTopology (discrete ρ h):=⟨rfl⟩
end Of
variable {X Y Z:CRep R G}
lemma continuous_ρ {A:Type*} [TopologicalSpace A] {g:A → G} {x:A → X}
  (hg:Continuous g) (hx:Continuous x):
  Continuous (fun a => X.ρ (g a) (x a)):=
 X.cont.comp (hg.prodMk hx)
lemma eventually_fixed [DiscreteTopology X] (x:X):
  ∀ᶠ g in 𝓝 (1:G),X.ρ g x=x:=by
 have h:=(continuous_ρ continuous_id' (continuous_const (y:=x))).tendsto 1
 simpa only [map_one,Module.End.one_apply,nhds_discrete,Filter.tendsto_pure] using h
structure Hom (X Y:CRep R G) where
 hom:X →ₗ[R] Y
 comm (g:G) (x:X):hom (X.ρ g x)=Y.ρ g (hom x)
 cont:Continuous hom
instance:Category (CRep R G) where
 Hom:=Hom
 id _:=⟨LinearMap.id,fun _ _ => rfl,continuous_id⟩
 comp f g:=⟨g.hom.comp f.hom,fun σ x =>
  (congrArg g.hom (f.comm σ x)).trans (g.comm σ _),g.cont.comp f.cont⟩
instance:CoeFun (X ⟶ Y) (fun _ => X → Y) where
 coe f:=f.hom
lemma hom_injective:Function.Injective (Hom.hom:(X ⟶ Y) → _):=by
 rintro ⟨⟩ ⟨⟩ rfl
 rfl
lemma hom_ext {f g:X ⟶ Y} (h : ∀ x,f x=g x):f=g:=
 hom_injective (LinearMap.ext h)
@[simp]
lemma hom_id:(𝟙 X:X ⟶ X).hom=LinearMap.id:=rfl
@[simp]
lemma hom_comp (f:X ⟶ Y) (g:Y ⟶ Z):(f ≫ g).hom=g.hom.comp f.hom:=rfl
lemma id_apply (x:X):(𝟙 X) x=x:=rfl
lemma comp_apply (f:X ⟶ Y) (g:Y ⟶ Z) (x:X):(f ≫ g) x=g (f x):=rfl
lemma continuous_hom {A:Type*} [TopologicalSpace A] (f:X ⟶ Y) {x:A → X}
  (hx:Continuous x):Continuous (fun a => f (x a)):=
 f.cont.comp hx
instance:Zero (X ⟶ Y):=⟨⟨0,by simp,continuous_const⟩⟩
instance:Add (X ⟶ Y):=
 ⟨fun f g => ⟨f.hom+g.hom,by simp [Hom.comm],f.cont.add g.cont⟩⟩
instance:Neg (X ⟶ Y):=
 ⟨fun f => ⟨-f.hom,by simp [Hom.comm],f.cont.neg⟩⟩
instance:Sub (X ⟶ Y):=
 ⟨fun f g => ⟨f.hom-g.hom,by simp [Hom.comm],f.cont.sub g.cont⟩⟩
instance:SMul ℕ (X ⟶ Y):=
 ⟨fun n f => ⟨n•f.hom,by simp [Hom.comm],f.cont.const_smul n⟩⟩
instance:SMul ℤ (X ⟶ Y):=
 ⟨fun n f => ⟨n•f.hom,by simp [Hom.comm],f.cont.const_smul n⟩⟩
@[simp] lemma hom_zero:(0:X ⟶ Y).hom=0:=rfl
@[simp] lemma hom_add (f g:X ⟶ Y):(f+g).hom=f.hom+g.hom:=rfl
@[simp] lemma hom_neg (f:X ⟶ Y):(-f).hom = -f.hom:=rfl
@[simp] lemma hom_sub (f g:X ⟶ Y):(f-g).hom=f.hom-g.hom:=rfl
@[simp] lemma hom_nsmul (n:ℕ) (f:X ⟶ Y):(n•f).hom=n•f.hom:=rfl
@[simp] lemma hom_zsmul (n:ℤ) (f:X ⟶ Y):(n•f).hom=n•f.hom:=rfl
instance:AddCommGroup (X ⟶ Y):=
 hom_injective.addCommGroup (M₁:=X ⟶ Y) _ hom_zero hom_add hom_neg hom_sub
  (fun _ _ => rfl) (fun _ _ => rfl)
instance:Preadditive (CRep R G) :=
 { add_comp:=by intros; apply hom_ext; intro x; simp
 , comp_add:=by intros; apply hom_ext; intro x; simp }
instance:SMul R (X ⟶ Y):=
 ⟨fun r f => ⟨r•f.hom,by simp [Hom.comm],f.cont.const_smul r⟩⟩
@[simp] lemma hom_smul (r:R) (f:X ⟶ Y):(r•f).hom=r•f.hom:=rfl
instance:Module R (X ⟶ Y):=
 Function.Injective.module R (⟨⟨Hom.hom,hom_zero⟩,hom_add⟩:
  (X ⟶ Y) →+ (X →ₗ[R] Y)) hom_injective hom_smul
instance:Linear R (CRep R G) where
 smul_comp:=by intros; apply hom_ext; intro x; simp
 comp_smul:=by intros; apply hom_ext; intro x; simp
abbrev Hom.ofAdd {X Y:CRep ℤ G} (f:X →+ Y)
  (comm : ∀ g x,f (X.ρ g x)=Y.ρ g (f x)) (cont:Continuous f):X ⟶ Y:=
 ⟨⟨⟨f,f.map_add⟩,fun n x => by simpa only [Int.cast_id] using! map_intCast_smul f ℤ ℤ n x⟩,
  comm,cont⟩
abbrev forgetModule:CRep R G ⥤ ModuleCat R where
 obj X:=ModuleCat.of R X
 map f:=ModuleCat.ofHom f.hom
instance:(forgetModule (R:=R) (G:=G)).Additive where
 map_add:=by intros; rfl
instance:(forgetModule (R:=R) (G:=G)).Faithful where
 map_injective h:=hom_injective (congrArg ModuleCat.Hom.hom h)
section Res
variable {H:Type} [Group H] [TopologicalSpace H]
abbrev res (X:CRep R G) (φ:H →ₜ* G):CRep R H:=
 of (X.ρ.comp φ) (X.cont.comp <| (φ.continuous.comp continuous_fst).prodMk continuous_snd)
abbrev Hom.res (f:X ⟶ Y) (φ:H →ₜ* G):X.res φ ⟶ Y.res φ:=
 ⟨f.hom,fun h => f.comm (φ h),f.cont⟩
abbrev resFunctor (φ:H →ₜ* G):CRep R G ⥤ CRep R H where
 obj X:=X.res φ
 map f:=f.res φ
instance (φ:H →ₜ* G):(resFunctor (R:=R) φ).Additive where
 map_add:=by intros; rfl
end Res
abbrev ab (X:CRep R G):CRep ℤ G:=
 of (W:=X) {
  toFun:=fun g => (X.ρ g).restrictScalars ℤ
  map_one':=by ext; simp
  map_mul':=by intros; ext; simp
 } X.cont
abbrev Hom.ab (f:X ⟶ Y):X.ab ⟶ Y.ab:=
 ⟨f.hom.restrictScalars ℤ,f.comm,f.cont⟩
abbrev abFunctor:CRep R G ⥤ CRep ℤ G where
 obj:=ab
 map f:=f.ab
instance:(abFunctor (R:=R) (G:=G)).Additive where
 map_add:=by intros; rfl
end CRep
end CurveBSD.BSD.Common
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory Function Topology
variable {R G:Type} [CommRing R] [Group G] [TopologicalSpace G]
  {W X Y Z:CRep R G}
structure StrictSES (f:X ⟶ Y) (g:Y ⟶ Z):Prop where
 injective:Injective f
 exact:Function.Exact f g
 inducing:IsInducing f
 split : ∃ s:C(Z,Y), ∀ z,g (s z)=z
namespace StrictSES
variable {f:X ⟶ Y} {g:Y ⟶ Z}
lemma surjective (h:StrictSES f g):Surjective g:=
 h.split.elim fun _ e z => ⟨_,e z⟩
lemma of_discrete_right [DiscreteTopology Z] (hf:IsEmbedding f)
  (hex:Function.Exact f g) (hg:Surjective g):StrictSES f g:=
 ⟨hf.injective,hex,hf.isInducing,
  ⟨⟨_,continuous_of_discreteTopology⟩,hg.hasRightInverse.choose_spec⟩⟩
lemma of_discrete [DiscreteTopology Y] [DiscreteTopology Z]
  (hf:Injective f) (hex:Function.Exact f g) (hg:Surjective g):StrictSES f g:=
 of_discrete_right ((IsOpenEmbedding.of_continuous_injective_isOpenMap
  f.cont hf (fun _ _ => isOpen_discrete _)).isEmbedding) hex hg
end StrictSES
section Iso
def linearEquiv (e:X ≅ Y):X ≃ₗ[R] Y where
 __:=e.hom.hom
 invFun:=e.inv
 left_inv x:=congrArg (fun f:X ⟶ X => f x) e.hom_inv_id
 right_inv y:=congrArg (fun f:Y ⟶ Y => f y) e.inv_hom_id
lemma Hom.isIso (f:X ⟶ Y) (hf:IsEmbedding f) (hs:Surjective f):IsIso f:=by
 let e:=LinearEquiv.ofBijective f.hom ⟨hf.injective,hs⟩
 have comm (g:G) (y):e.symm (Y.ρ g y)=X.ρ g (e.symm y):=by
  apply e.injective
  rw [e.apply_symm_apply,show e (X.ρ g (e.symm y))=Y.ρ g (e _) from f.comm ..,
   e.apply_symm_apply]
 have cont:Continuous e.symm:=
  hf.isInducing.continuous_iff.mpr (continuous_id.congr (fun y => (e.apply_symm_apply y).symm))
 exact ⟨⟨⟨e.symm.toLinearMap,comm,cont⟩,
  hom_ext e.symm_apply_apply,hom_ext e.apply_symm_apply⟩⟩
lemma Hom.isIso_of_bijective_discrete [DiscreteTopology Y] (f:X ⟶ Y) (hf:Bijective f):
  IsIso f:=
 f.isIso ((IsOpenEmbedding.of_continuous_injective_isOpenMap f.cont hf.1
  (fun _ _ => isOpen_discrete _)).isEmbedding) hf.2
end Iso
section Sub
abbrev Stable (X:CRep R G) (S:Submodule R X) := ∀ g,S≤S.comap (X.ρ g)
abbrev subrep (X:CRep R G) (S:Submodule R X) (h:X.Stable S):CRep R G:=
 letI:ContinuousConstSMul R S:=⟨fun r => continuous_induced_rng.mpr
  (continuous_subtype_val.const_smul r)⟩
 of (X.ρ.subrepresentation S h) (continuous_induced_rng.mpr
  (continuous_ρ continuous_fst (continuous_subtype_val.comp continuous_snd)))
abbrev quotient (X:CRep R G) (S:Submodule R X) (h:X.Stable S):CRep R G:=
 letI:ContinuousConstSMul R (X ⧸ S):=⟨fun r =>
  S.isOpenQuotientMap_mkQ.isQuotientMap.continuous_iff.mpr
   (S.isOpenQuotientMap_mkQ.continuous.comp (continuous_id'.const_smul r))⟩
 of (X.ρ.quotient S h) (by
  have hq:IsOpenQuotientMap (Prod.map (id:G → G) S.mkQ):=
   .prodMap .id S.isOpenQuotientMap_mkQ
  exact hq.isQuotientMap.continuous_iff.mpr (S.isOpenQuotientMap_mkQ.continuous.comp X.cont))
variable (S:Submodule R X) (h:X.Stable S)
def subtype:X.subrep S h ⟶ X:=
 ⟨S.subtype,fun _ _ => rfl,continuous_subtype_val⟩
def mkQ:X ⟶ X.quotient S h:=
 ⟨S.mkQ,fun _ _ => rfl,S.isOpenQuotientMap_mkQ.continuous⟩
lemma isEmbedding_subtype:IsEmbedding (subtype S h):=
 .subtypeVal
end Sub
namespace Hom
variable (f:X ⟶ Y)
lemma stable_ker:X.Stable (LinearMap.ker f.hom):=by
 intro g x hx
 change f (X.ρ g x)=0
 rw [f.comm,show f x=0 from hx,map_zero]
abbrev ker:=X.subrep _ f.stable_ker
abbrev kerι:f.ker ⟶ X:=subtype _ _
lemma exact_kerι:Function.Exact f.kerι f:=by
 intro x
 constructor
 · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
 · rintro ⟨y,rfl⟩; exact y.2
lemma strictSES_ker [DiscreteTopology Y] (hf:Surjective f):StrictSES f.kerι f:=
 .of_discrete_right (isEmbedding_subtype ..) f.exact_kerι hf
end Hom
section Prod
abbrev prod (X Y:CRep R G):CRep R G:=
 of (X.ρ.prod Y.ρ) ((continuous_ρ continuous_fst (continuous_fst.comp continuous_snd)).prodMk
  (continuous_ρ continuous_fst (continuous_snd.comp continuous_snd)))
abbrev fst (X Y:CRep R G):X.prod Y ⟶ X:=
 ⟨LinearMap.fst .., fun _ _ => rfl,continuous_fst⟩
abbrev snd (X Y:CRep R G):X.prod Y ⟶ Y:=
 ⟨LinearMap.snd .., fun _ _ => rfl,continuous_snd⟩
abbrev Hom.prod (f:W ⟶ X) (g:W ⟶ Y):W ⟶ X.prod Y:=
 ⟨f.hom.prod g.hom,fun σ w => Prod.ext (f.comm σ w) (g.comm σ w),f.cont.prodMk g.cont⟩
end Prod
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory
variable {R G G' G'':Type} [CommRing R]
 [Group G] [TopologicalSpace G]
 [Group G'] [TopologicalSpace G']
 [Group G''] [TopologicalSpace G'']
 (M:CRep R G) {M' M'':CRep R G} {N:CRep R G'} {P:CRep R G''}
def invariants:Submodule R M :=
 { carrier:={x | ∀ g,M.ρ g x=x}
 , zero_mem' g:=map_zero _
 , add_mem' hx hy g:=by rw [map_add,hx g,hy g]
 , smul_mem' r _ hx g:=by rw [map_smul,hx g] }
@[simp] lemma mem_invariants (x:M):
  x∈M.invariants ↔ ∀ g,M.ρ g x=x:=Iff.rfl
@[simp] lemma ρ_invariants (g:G) (x:M.invariants):M.ρ g x=x:=x.2 g
section
def cocycles:Submodule R (G → M) :=
 { carrier:={f | Continuous f ∧ ∀ g h,f (g*h)=f g+M.ρ g (f h)}
 , zero_mem':=⟨continuous_const,by simp⟩
 , add_mem' {f f'} hf hf':=⟨hf.1.add hf'.1,fun g h => by
    simp only [Pi.add_apply,hf.2,hf'.2,map_add]
    exact add_add_add_comm ..⟩
 , smul_mem' r _ hf:=⟨hf.1.const_smul r,fun g h => by
    simp only [Pi.smul_apply,hf.2,map_smul,smul_add]⟩ }
def Z1:Type:=M.cocycles
namespace Z1
variable {M}
instance:AddCommGroup M.Z1:=inferInstanceAs (AddCommGroup M.cocycles)
instance (priority:=1100):Module R M.Z1:=inferInstanceAs (Module R M.cocycles)
instance:FunLike M.Z1 G M where
 coe z:=z.1
 coe_injective _ _ h:=Subtype.ext h
def mk (f:G → M) (cont:Continuous f)
  (mul : ∀ g h,f (g*h)=f g+M.ρ g (f h)):M.Z1:=
 ⟨f,cont,mul⟩
@[simp] lemma mk_apply (f:G → M) (cont mul) (g:G):
  mk f cont mul g=f g:=rfl
lemma ext {z z':M.Z1} (h : ∀ g,z g=z' g):z=z':=
 DFunLike.ext _ _ h
lemma continuous (z:M.Z1):Continuous z:=z.2.1
lemma mul (z:M.Z1) (g h:G):z (g*h)=z g+M.ρ g (z h):=
 z.2.2 g h
@[simp] lemma one (z:M.Z1):z 1=0:=by simpa using z.mul 1 1
@[simp] lemma zero_apply (g:G):(0:M.Z1) g=0:=rfl
@[simp] lemma add_apply (z z':M.Z1) (g:G):(z+z') g=z g+z' g:=rfl
@[simp] lemma neg_apply (z:M.Z1) (g:G):(-z) g = -z g:=rfl
@[simp] lemma sub_apply (z z':M.Z1) (g:G):(z-z') g=z g-z' g:=rfl
@[simp] lemma smul_apply (r:R) (z:M.Z1) (g:G):(r•z) g=r•z g:=rfl
@[simp] lemma nsmul_apply (n:ℕ) (z:M.Z1) (g:G):(n•z) g=n•z g:=rfl
@[simp] lemma zsmul_apply (n:ℤ) (z:M.Z1) (g:G):(n•z) g=n•z g:=rfl
def eval (g:G):M.Z1 →ₗ[R] M where
 toFun z:=z g
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
@[simp] lemma eval_apply (g:G) (z:M.Z1):eval g z=z g:=rfl
end Z1
end
def coboundary:M →ₗ[R] M.Z1 where
 toFun x := .mk (fun g => M.ρ g x-x) ((continuous_ρ (X:=M) continuous_id' (continuous_const (y:=x))).sub continuous_const) (by
  intro g h
  rw [map_sub,map_mul,Module.End.mul_apply]
  abel)
 map_add' x y:=by apply Z1.ext; intro g; simp only [Z1.mk_apply,Z1.add_apply,map_add]; abel
 map_smul' r x:=by apply Z1.ext; intro g; simp [smul_sub]
@[simp] lemma coboundary_apply (x:M) (g:G):
  M.coboundary x g=M.ρ g x-x:=rfl
lemma coboundary_eq_zero_iff (x:M):
  M.coboundary x=0 ↔ x∈M.invariants:=by
 simp [DFunLike.ext_iff,sub_eq_zero]
@[simp] lemma coboundary_invariants (x:M.invariants):M.coboundary x=0:=
 (M.coboundary_eq_zero_iff x).mpr x.2
def H1:Type:=M.Z1 ⧸ LinearMap.range M.coboundary
namespace H1
variable {M}
instance:AddCommGroup M.H1:=inferInstanceAs
 (AddCommGroup (M.Z1 ⧸ LinearMap.range M.coboundary))
instance (priority:=1100):Module R M.H1:=inferInstanceAs
 (Module R (M.Z1 ⧸ LinearMap.range M.coboundary))
def mk:M.Z1 →ₗ[R] M.H1:=
 (LinearMap.range M.coboundary).mkQ
lemma mk_surjective:Function.Surjective (mk (M:=M)):=
 Submodule.mkQ_surjective _
lemma induction_on {motive:M.H1 → Prop} (c:M.H1) (mk : ∀ z,motive (mk z)):
  motive c:=by
 obtain ⟨z,rfl⟩:=mk_surjective c
 exact mk z
lemma mk_eq_mk_iff (z z':M.Z1):
  mk z=mk z' ↔ ∃ x,M.coboundary x=z-z':=
 Submodule.Quotient.eq _
lemma mk_eq_zero_iff (z:M.Z1):
  mk z=0 ↔ ∃ x,M.coboundary x=z:=by
 simpa only [map_zero,sub_zero] using mk_eq_mk_iff z 0
@[simp] lemma mk_coboundary (x:M):mk (M.coboundary x)=0:=
 (mk_eq_zero_iff _).mpr ⟨_,rfl⟩
section
variable {A:Type*} [AddCommGroup A] [Module R A] (f:M.Z1 →ₗ[R] A)
 (hf : ∀ x,f (M.coboundary x)=0)
def desc (hf : ∀ x,f (M.coboundary x)=0):M.H1 →ₗ[R] A:=
 (LinearMap.range M.coboundary).liftQ f (by rintro _ ⟨x,rfl⟩; exact hf x)
@[simp] lemma desc_mk (z:M.Z1):desc f hf (mk z)=f z:=rfl
end
end H1
section Map
variable {M}
variable (φ:G' →ₜ* G) (u:M.res φ ⟶ N)
def mapInv:M.invariants →ₗ[R] N.invariants where
 toFun x:=⟨u x.val,fun g => by
  rw [← u.comm]
  exact congrArg u.hom (x.2 (φ g))⟩
 map_add' x y:=Subtype.ext (u.hom.map_add _ _)
 map_smul' r x:=Subtype.ext (u.hom.map_smul _ _)
def mapZ1:M.Z1 →ₗ[R] N.Z1 where
 toFun z := .mk (fun g => u (z (φ g)))
  (u.cont.comp (z.continuous.comp φ.continuous)) (by
   intro g h
   rw [map_mul,z.mul,map_add]
   exact congrArg (_ + ·) (u.comm g _))
 map_add' _ _:=Z1.ext fun _ => u.hom.map_add _ _
 map_smul' _ _:=Z1.ext fun _ => u.hom.map_smul _ _
@[simp] lemma coe_mapInv (x:M.invariants):(mapInv φ u x:N)=u x.val:=rfl
@[simp] lemma mapZ1_apply (z:M.Z1) (g:G'):mapZ1 φ u z g=u (z (φ g)):=rfl
@[simp] lemma mapZ1_coboundary (x:M):
  mapZ1 φ u (M.coboundary x)=N.coboundary (u x):=by
 apply Z1.ext; intro g
 rw [mapZ1_apply,coboundary_apply,coboundary_apply,map_sub, ← u.comm]
 rfl
def mapH1:M.H1 →ₗ[R] N.H1:=
 H1.desc (H1.mk.comp (mapZ1 φ u)) (by simp)
@[simp] lemma mapH1_mk (z:M.Z1):mapH1 φ u (H1.mk z)=H1.mk (mapZ1 φ u z):=rfl
variable (ψ:G'' →ₜ* G') (v:N.res ψ ⟶ P)
end Map
section Coefficient
variable {M} (u:M ⟶ M')
def Hom.invts:M.invariants →ₗ[R] M'.invariants:=
 mapInv (ContinuousMonoidHom.id G) u
def Hom.Z1:M.Z1 →ₗ[R] M'.Z1:=
 mapZ1 (ContinuousMonoidHom.id G) u
def Hom.H1:M.H1 →ₗ[R] M'.H1:=
 mapH1 (ContinuousMonoidHom.id G) u
@[simp] lemma Hom.coe_invts (x:M.invariants):(u.invts x:M')=u x:=rfl
@[simp] lemma Hom.Z1_apply (z:M.Z1) (g:G):u.Z1 z g=u (z g):=rfl
@[simp] lemma Hom.Z1_coboundary (x:M):
  u.Z1 (M.coboundary x)=M'.coboundary (u x):=
 mapZ1_coboundary (ContinuousMonoidHom.id G) u x
@[simp] lemma Hom.H1_mk (z:M.Z1):
  u.H1 (H1.mk z)=H1.mk (u.Z1 z):=rfl
variable (v:M' ⟶ M'')
@[simp] lemma Hom.invts_id:(𝟙 M:M ⟶ M).invts=LinearMap.id:=rfl
@[simp] lemma Hom.Z1_id:(𝟙 M:M ⟶ M).Z1=LinearMap.id:=rfl
@[simp] lemma Hom.H1_id:(𝟙 M:M ⟶ M).H1=LinearMap.id:=by ext c; obtain ⟨z,rfl⟩:=H1.mk_surjective c; rfl
variable (e:M ≅ M')
variable (u':M ⟶ M')
lemma Hom.Z1_add:(u+u').Z1=u.Z1+u'.Z1:=rfl
lemma Hom.Z1_smul (r:R):(r•u).Z1=r•u.Z1:=rfl
lemma Hom.H1_add:(u+u').H1=u.H1+u'.H1:=by
 ext c
 obtain ⟨z,rfl⟩:=H1.mk_surjective c
 simp [Hom.Z1_add]
lemma Hom.H1_smul (r:R):(r•u).H1=r•u.H1:=by
 ext c
 obtain ⟨z,rfl⟩:=H1.mk_surjective c
 simp [Hom.Z1_smul]
def h1Hom:(M ⟶ M') →ₗ[R] (M.H1 →ₗ[R] M'.H1) where
 toFun:=Hom.H1
 map_add':=Hom.H1_add
 map_smul' r u:=u.H1_smul r
@[simp] lemma h1Hom_apply:h1Hom u=u.H1:=rfl
@[simp] lemma Hom.Z1_zero:(0:M ⟶ M').Z1=0:=rfl
@[simp] lemma Hom.H1_zero:(0:M ⟶ M').H1=0:=
 h1Hom.map_zero
end Coefficient
section Rest
variable (φ:G' →ₜ* G)
def restInv:M.invariants →ₗ[R] (M.res φ).invariants:=
 mapInv φ (𝟙 _)
def restZ1:M.Z1 →ₗ[R] (M.res φ).Z1:=
 mapZ1 φ (𝟙 _)
def restH1:M.H1 →ₗ[R] (M.res φ).H1:=
 mapH1 φ (𝟙 _)
@[simp] lemma coe_restInv (x:M.invariants):
  (M.restInv φ x:M.res φ)=x.val:=rfl
@[simp] lemma restZ1_apply (z:M.Z1) (g:G'):
  M.restZ1 φ z g=z (φ g):=rfl
@[simp] lemma restZ1_coboundary (x:M):
  M.restZ1 φ (M.coboundary x)=(M.res φ).coboundary x:=rfl
@[simp] lemma restH1_mk (z:M.Z1):
  M.restH1 φ (H1.mk z)=H1.mk (M.restZ1 φ z):=rfl
variable {M} (u:M.res φ ⟶ N)
end Rest
def abZ1:M.ab.Z1 ≃+ M.Z1:=
 AddEquiv.refl _
def abH1:M.ab.H1 ≃+ M.H1:=
 AddEquiv.refl _
@[simp] lemma abZ1_apply (z:M.ab.Z1) (g:G):
  M.abZ1 z g=z g:=rfl
@[simp] lemma abZ1_symm_apply (z:M.Z1) (g:G):
  M.abZ1.symm z g=z g:=rfl
@[simp] lemma abZ1_coboundary (x:M.ab):
  M.abZ1 (M.ab.coboundary x)=M.coboundary x:=rfl
@[simp] lemma abZ1_symm_coboundary (x:M):
  M.abZ1.symm (M.coboundary x)=M.ab.coboundary x:=rfl
@[simp] lemma abH1_mk (z:M.ab.Z1):
  M.abH1 (H1.mk z)=H1.mk (M.abZ1 z):=rfl
@[simp] lemma abH1_symm_mk (z:M.Z1):
  M.abH1.symm (H1.mk z)=H1.mk (M.abZ1.symm z):=rfl
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory
variable {R G:Type} [CommRing R] [Group G] [TopologicalSpace G]
 {M N P:CRep R G} {f:M ⟶ N} {g:N ⟶ P}
structure LeftStrictSES (f:M ⟶ N) (g:N ⟶ P):Prop where
 injective:Function.Injective f
 inducing:Topology.IsInducing f
 exact:Function.Exact f g
 surjective:Function.Surjective g
namespace LeftStrictSES
variable (s:LeftStrictSES f g)
include s
variable {G':Type} [Group G'] [TopologicalSpace G']
end LeftStrictSES
end CurveBSD.BSD.Common.CRep
end
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Nonneg
open scoped ZeroObject
open CategoryTheory Limits
universe u v
variable {C:Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
noncomputable section
abbrev obj (X:ℕ → C):ℤ → C
 | .ofNat n => X n
 | .negSucc _ => 0
def diff {X:ℕ → C} (d : ∀ n,X n ⟶ X (n+1)) : ∀ i,obj X i ⟶ obj X (i+1)
 | .ofNat n => d n
 | .negSucc _ => 0
lemma sq {X:ℕ → C} (d : ∀ n,X n ⟶ X (n+1))
  (h : ∀ n,d n ≫ d (n+1)=0) (i:ℤ):diff d i ≫ diff d (i+1)=0:=by
 cases i with
 | ofNat n => exact h n
 | negSucc n => rw [diff,zero_comp]
abbrev complex (X:ℕ → C) (d : ∀ n,X n ⟶ X (n+1))
  (h : ∀ n,d n ≫ d (n+1)=0):CochainComplex C ℤ:=
 .of (obj X) (diff d) (sq d h)
lemma d {X:ℕ → C} (f : ∀ n,X n ⟶ X (n+1))
  (h : ∀ n,f n ≫ f (n+1)=0) (n:ℕ):
  (complex X f h).d n ↑(n+1)=f n:=by
 exact CochainComplex.of_d (obj X) (diff f) n
lemma isZero_neg {X:ℕ → C} {d : ∀ n,X n ⟶ X (n+1)}
  {h : ∀ n,d n ≫ d (n+1)=0} {i:ℤ} (hi:i<0):
  IsZero ((complex X d h).X i):=by
 cases i with
 | ofNat _ => simp at hi; omega
 | negSucc _ => exact isZero_zero C
section
variable {A B:CochainComplex C ℤ}
variable (hA : ∀ {i:ℤ},i<0 → IsZero (A.X i))
omit [HasZeroObject C] in
include hA in
lemma hom_ext {f g:A ⟶ B} (h : ∀ n:ℕ,f.f n=g.f n):f=g:=by
 ext i
 cases i with
 | ofNat n => exact h n
 | negSucc n => exact (hA (by omega)).eq_of_src ..
omit [HasZeroObject C] in
include hA in
lemma mk_comm (f : ∀ i,A.X i ⟶ B.X i)
  (comm : ∀ n:ℕ,f n ≫ B.d n ↑(n+1)=A.d n ↑(n+1) ≫ f ↑(n+1)) (i:ℤ):
  f i ≫ B.d i (i+1)=A.d i (i+1) ≫ f (i+1):=by
 cases i with
 | ofNat n => exact comm n
 | negSucc n => exact (hA (by omega)).eq_of_src ..
def mkHom (f : ∀ n:ℕ,A.X n ⟶ B.X n)
  (comm : ∀ n,f n ≫ B.d n ↑(n+1)=A.d n ↑(n+1) ≫ f (n+1)):A ⟶ B:=
 CochainComplex.ofHom (fun
  | .ofNat n => f n
  | .negSucc _ => 0) (mk_comm hA _ comm)
end
end
end CurveBSD.BSD.Common.Nonneg
end
namespace CurveBSD.BSD.Common.Simplex
variable {G A:Type*} [AddCommGroup A]
def δ {n:ℕ} (f:(Fin n → G) → A) (x:Fin (n+1) → G):A:=
 ∑ i:Fin (n+1),((-1:ℤ)^i.val)•f (x∘i.succAbove)
lemma δ_add {n:ℕ} (f f':(Fin n → G) → A):δ (f+f')=δ f+δ f':=by
 ext; simp [δ,smul_add,Finset.sum_add_distrib]
lemma δ_sub {n:ℕ} (f f':(Fin n → G) → A):δ (f-f')=δ f-δ f':=by
 ext; simp [δ,smul_sub,Finset.sum_sub_distrib]
lemma δ_map {B:Type*} [AddCommGroup B] {F:Type*} [FunLike F A B]
  [AddMonoidHomClass F A B] (g:F) {n:ℕ} (f:(Fin n → G) → A) (x):
  δ (fun y => g (f y)) x=g (δ f x):=by
 simp [δ,map_sum]
lemma δ_pull {H:Type*} (g:H → G) {n:ℕ} (f:(Fin n → G) → A) (x):
  δ (fun y => f (g∘y)) x=δ f (g∘x):=rfl
lemma δ_base (f:(Fin 0 → G) → A) (x):δ f x=f Fin.elim0:=by
 simp [δ,Subsingleton.elim (_:Fin 0 → G) Fin.elim0]
lemma δ_cons {n:ℕ} (f:(Fin (n+1) → G) → A) (x) (y):
  δ f (Fin.cons x y)=f y-δ (fun z => f (Fin.cons x z)) y:=by
 have h:(Fin.cons x y:_ → G)∘(0:Fin (n+2)).succAbove=y:=by ext; simp
 have h' (i:Fin (n+1)):(Fin.cons x y:_ → G)∘i.succ.succAbove =
   Fin.cons x (y∘i.succAbove):=by
  ext j
  cases j using Fin.cases <;> simp
 unfold δ
 rw [Fin.sum_univ_succ,h]
 simp [h',pow_succ,sub_eq_add_neg]
lemma δ_sq {n:ℕ} (f:(Fin n → G) → A):δ (δ f)=0:=by
 induction n with
 | zero =>
   ext x
   rw [← Fin.cons_self_tail x,δ_cons]
   simp [δ_base]
 | succ n ih =>
   ext x
   rw [← Fin.cons_self_tail x,δ_cons]
   have h g:(fun z => δ f (Fin.cons g z))=f-δ (fun z => f (Fin.cons g z)):=
    funext (δ_cons f g)
   rw [h,δ_sub,ih,sub_zero,sub_self]; rfl
end CurveBSD.BSD.Common.Simplex
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory Simplex
variable {R G H:Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
def ambModule (M:CRep R H) (ι:H →ₜ* G) (n:ℕ):
  Submodule R C(Fin (n+1) → G,M) :=
 { carrier:={f | ∀ x h,f (fun i => x i*ι h)=M.ρ h⁻¹ (f x)}
 , zero_mem':=by simp
 , add_mem' hf hg x h:=by
    rw [ContinuousMap.add_apply,hf x h,hg x h, ← map_add]; rfl
 , smul_mem' r f hf:=by
    intro x h
    rw [ContinuousMap.smul_apply,hf x h, ← map_smul]; rfl }
abbrev Amb (M:CRep R H) (ι:H →ₜ* G) (n:ℕ):Type:=M.ambModule ι n
variable {M:CRep R H} {ι:H →ₜ* G} {n:ℕ}
lemma Amb.equivariance (f:M.Amb ι n) (x) (h):
  f.1 (fun i => x i*ι h)=M.ρ h⁻¹ (f.1 x):=
 f.2 x h
def ambD (M:CRep R H) (ι:H →ₜ* G) (n:ℕ):
  M.Amb ι n →ₗ[R] M.Amb ι (n+1) where
 toFun f:=⟨⟨δ f.1,by unfold δ; fun_prop⟩,by
  intro x h
  change δ f.1 _=M.ρ h⁻¹ (δ f.1 x)
  rw [← δ_map]
  exact congrArg (fun g => δ g x) (funext (fun y => f.equivariance y h))⟩
 map_add' f g:=by
  ext x
  exact congrFun (δ_add f.1 g.1) x
 map_smul' r f:=by
  ext x
  exact δ_map (r•LinearMap.id (R:=R)) f.1 x
lemma ambD_apply (f:M.Amb ι n) (x):
  (M.ambD ι n f).1 x=δ f.1 x:=rfl
lemma ambD_sq (f:M.Amb ι n):
  M.ambD ι (n+1) (M.ambD ι n f)=0:=by
 ext x
 exact congrFun (δ_sq f.1) x
abbrev ambient (M:CRep R H) (ι:H →ₜ* G):CochainComplex (ModuleCat R) ℤ:=
 Nonneg.complex (fun n => ModuleCat.of R (M.Amb ι n)) (fun n =>
  ModuleCat.ofHom (M.ambD ι n)) (by intro n; ext f:2; exact ambD_sq f)
lemma ambient_d (n:ℕ):
  (M.ambient ι).d n ↑(n+1)=ModuleCat.ofHom (M.ambD ι n):=
 Nonneg.d ..
section Map
variable {H' G':Type} [Group H'] [TopologicalSpace H'] [Group G'] [TopologicalSpace G']
  {N:CRep R H'} {ι':H' →ₜ* G'}
  (φ:H' →ₜ* H) (u:M.res φ ⟶ N)
  (t:C(G',G)) (ht : ∀ x h,t (x*ι' h)=t x*ι (φ h))
include ht in
def ambMap (n:ℕ):M.Amb ι n →ₗ[R] N.Amb ι' n where
 toFun f:=⟨⟨fun x => u (f.1 (t∘x)),by apply continuous_hom u; fun_prop⟩,by
  intro x h
  have et:t∘(fun i => x i*ι' h)=_:=funext (fun i => ht (x i) h)
  change u (f.1 _)=N.ρ h⁻¹ _
  rw [et,f.equivariance (fun i => t (x i)), ← map_inv]
  exact u.comm _ _⟩
 map_add' f g:=by ext; exact u.hom.map_add _ _
 map_smul' r f:=by ext; exact u.hom.map_smul _ _
lemma ambMap_apply (f:M.Amb ι n) (x):
  (ambMap φ u t ht n f).1 x=u (f.1 (t∘x)):=rfl
lemma ambMap_comm (f:M.Amb ι n):
  N.ambD ι' n (ambMap φ u t ht n f) =
   ambMap φ u t ht (n+1) (M.ambD ι n f):=by
 ext x
 exact δ_map u.hom (fun y => f.1 (t∘y)) x
def ambientMap:M.ambient ι ⟶ N.ambient ι':=
 Nonneg.mkHom Nonneg.isZero_neg
  (fun n => ModuleCat.ofHom (ambMap φ u t ht n)) (by
   intro n; rw [ambient_d,ambient_d]; ext f:2; exact ambMap_comm φ u t ht f)
end Map
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory
variable {G:Type} [Group G] {n:ℕ}
def steps (x:Fin (n+1) → G):Fin n → G:=
 fun i => x i.castSucc*(x i.succ)⁻¹
lemma steps_right (x:Fin (n+1) → G) (h:G):
  steps (fun i => x i*h)=steps x:=by
 ext; simp [steps,mul_assoc]
def walk:{n:ℕ} → G → (Fin n → G) → Fin (n+1) → G
 | 0,g,_ => fun _ => g
 | _+1,g,y => Fin.cons g (walk ((y 0)⁻¹*g) (Fin.tail y))
@[simp]
lemma walk_head (g:G) (y:Fin n → G):walk g y 0=g:=by
 cases n <;> simp [walk]
@[simp]
lemma steps_walk (g:G) (y:Fin n → G):steps (walk g y)=y:=by
 induction n generalizing g with
 | zero => exact Subsingleton.elim ..
 | succ n ih =>
   ext i
   rw [walk]
   cases i using Fin.cases with
   | zero => simp [steps]
   | succ i =>
     simpa [steps,Fin.tail, ← Fin.succ_castSucc] using
      congrFun (ih ((y 0)⁻¹*g) (Fin.tail y)) i
lemma walk_steps (x:Fin (n+1) → G):walk (x 0) (steps x)=x:=by
 induction n with
 | zero => ext i; fin_cases i; rfl
 | succ n ih =>
   rw [walk,show (steps x 0)⁻¹*x 0=Fin.tail x 0 by simp [steps,Fin.tail],
    show Fin.tail (steps x)=steps (Fin.tail x) by rfl,ih,Fin.cons_self_tail]
lemma walk_one_steps (x:Fin (n+1) → G):
  walk 1 (steps x)=fun i => x i*(x 0)⁻¹:=by
 simpa [steps_right] using walk_steps (fun i => x i*(x 0)⁻¹)
variable {R:Type} [CommRing R] [TopologicalSpace G] [IsTopologicalGroup G]
lemma steps_cont:Continuous (steps (n:=n) (G:=G)):=by unfold steps; fun_prop
lemma walk_cont:Continuous (fun x:G×(Fin n → G) => walk x.1 x.2):=by
 induction n with
 | zero => simp [walk]; fun_prop
 | succ n ih =>
   refine continuous_pi fun i => ?_
   cases i using Fin.cases
   · simp; fun_prop
   · simp only [walk,Fin.cons_succ]
     have h:Continuous (fun x:G×(Fin (n+1) → G) => ((x.2 0)⁻¹*x.1,Fin.tail x.2)):=by
      unfold Fin.tail; fun_prop
     exact (continuous_apply _).comp (ih.comp h)
abbrev Cochain (M:CRep R G) (n:ℕ):=C(Fin n → G,M)
variable {M:CRep R G}
def homogenize (M:CRep R G) (n:ℕ):
  M.Cochain n ≃ₗ[R] M.Amb (ContinuousMonoidHom.id G) n where
 toFun f:=⟨⟨fun x => M.ρ (x 0)⁻¹ (f (steps x)),
   continuous_ρ ((continuous_apply _).inv) (f.continuous.comp steps_cont)⟩,by
  intro x h
  simp [steps_right]⟩
 invFun a:=⟨fun y => a.1 (walk 1 y),
  a.1.continuous.comp (walk_cont.comp (continuous_const.prodMk continuous_id))⟩
 left_inv f:=by ext; simp
 right_inv a:=by
  ext x
  change M.ρ _ (a.1 _)=_
  rw [walk_one_steps]
  have h:=a.equivariance x (x 0)⁻¹
  simp at h
  rw [h]; simp
 map_add' f g:=by ext; simp
 map_smul' r f:=by ext; simp
lemma homogenize_apply (f:M.Cochain n) (x):
  (M.homogenize n f).1 x=M.ρ (x 0)⁻¹ (f (steps x)):=rfl
def d (M:CRep R G) (n:ℕ):M.Cochain n →ₗ[R] M.Cochain (n+1):=
 (M.homogenize (n+1)).symm.toLinearMap.comp
  ((M.ambD (ContinuousMonoidHom.id G) n).comp (M.homogenize n).toLinearMap)
lemma homogenize_d (f:M.Cochain n):
  M.homogenize (n+1) (M.d n f)=M.ambD (ContinuousMonoidHom.id G) n (M.homogenize n f):=
 LinearEquiv.apply_symm_apply _ _
lemma d_sq (f:M.Cochain n):M.d (n+1) (M.d n f)=0:=by
 apply (M.homogenize _).injective
 rw [homogenize_d,homogenize_d,ambD_sq,map_zero]
abbrev cochains (M:CRep R G):CochainComplex (ModuleCat R) ℤ:=
 Nonneg.complex (fun n => ModuleCat.of R (M.Cochain n)) (fun n =>
  ModuleCat.ofHom (M.d n)) (by intro n; ext f:2; exact d_sq f)
lemma cochains_d (M:CRep R G) (n:ℕ):
  M.cochains.d n ↑(n+1)=ModuleCat.ofHom (M.d n):=
 Nonneg.d ..
abbrev H (M:CRep R G) (n:ℤ):ModuleCat R:=M.cochains.homology n
lemma d_apply (f:M.Cochain n) (x):
  M.d n f x=Simplex.δ (fun y => M.ρ (y 0)⁻¹ (f (steps y))) (walk 1 x):=rfl
lemma d_zero (f:M.Cochain 0) (x):
  M.d 0 f x=M.ρ (x 0) (f Fin.elim0)-f Fin.elim0:=by
 rw [d_apply]
 simp [Simplex.δ,Fin.sum_univ_two,walk,Subsingleton.elim (steps _) Fin.elim0,sub_eq_add_neg]
lemma d_one (f:M.Cochain 1) (x):
  M.d 1 f x=M.ρ (x 0) (f (fun _ => x 1)) -
   f (fun _ => x 0*x 1)+f (fun _ => x 0):=by
 rw [d_apply,Simplex.δ,Fin.sum_univ_three]
 have a:walk 1 x 1=(x 0)⁻¹:=by change ((x 0)⁻¹*1)=_; simp
 have b:walk 1 x 2=(x 1)⁻¹*(x 0)⁻¹:=by
  change ((x 1)⁻¹*((x 0)⁻¹*1))=_
  simp
 have h₀:steps (walk 1 x∘Fin.succ)=fun _ => x 1:=by
  ext i; fin_cases i
  change walk 1 x 1*(walk 1 x 2)⁻¹=_
  simp [a,b]
 have h₁:steps (walk 1 x∘(1:Fin 3).succAbove)=fun _ => x 0*x 1:=by
  ext i; fin_cases i
  change walk 1 x 0*(walk 1 x 2)⁻¹=_
  simp [b]
 have h₂:steps (walk 1 x∘(2:Fin 3).succAbove)=fun _ => x 0:=by
  ext i; fin_cases i
  change walk 1 x 0*(walk 1 x 1)⁻¹=_
  simp [a]
 simp [a,h₀,h₁,h₂,sub_eq_add_neg]
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory
variable {R G G' K:Type} [CommRing R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {M:CRep R G} {N:CRep R G'} {P:CRep R K}
section
variable (φ:G' →ₜ* G) (u:M.res φ ⟶ N)
def mapCochain (n:ℕ):M.Cochain n →ₗ[R] N.Cochain n where
 toFun f:=⟨fun x => u (f (φ∘x)),by apply continuous_hom u; fun_prop⟩
 map_add' f g:=by ext; exact u.hom.map_add _ _
 map_smul' r f:=by ext; exact u.hom.map_smul _ _
omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
lemma mapCochain_apply {n:ℕ} (f:M.Cochain n) (x):
  mapCochain φ u n f x=u (f (φ∘x)):=rfl
lemma homogenize_map {n:ℕ} (f:M.Cochain n):
  N.homogenize n (mapCochain φ u n f) =
   ambMap φ u ⟨φ,φ.continuous⟩ φ.map_mul n (M.homogenize n f):=by
 ext x
 erw [ambMap_apply,homogenize_apply,homogenize_apply,mapCochain_apply]
 rw [← u.comm]
 simp
 rw [show φ∘steps x=steps (φ∘x) by ext; simp [steps]]
 simp [homogenize_apply]
lemma d_map {n:ℕ} (f:M.Cochain n):
  N.d n (mapCochain φ u n f)=mapCochain φ u (n+1) (M.d n f):=by
 apply (N.homogenize (n+1)).injective
 erw [homogenize_d,homogenize_map,ambMap_comm,homogenize_map,homogenize_d]
def map:M.cochains ⟶ N.cochains:=
 Nonneg.mkHom Nonneg.isZero_neg
  (fun n => ModuleCat.ofHom (mapCochain φ u n)) (by
   intro n; rw [cochains_d,cochains_d]; ext f:2; exact d_map φ u f)
lemma map_comp (ψ:K →ₜ* G') (v:N.res ψ ⟶ P):
  map (φ.comp ψ) (M:=M) (u.res ψ ≫ v)=map φ u ≫ map ψ v:=by
 apply Nonneg.hom_ext Nonneg.isZero_neg
 intro; rfl
abbrev mapH (n:ℤ):M.H n ⟶ N.H n:=
 HomologicalComplex.homologyMap (map φ u) n
end
lemma map_id:
  map (ContinuousMonoidHom.id G) (M:=M) (𝟙 M)=𝟙 _:=by
 apply Nonneg.hom_ext Nonneg.isZero_neg
 intro; rfl
def rest (M:CRep R G) (φ:G' →ₜ* G):
  M.cochains ⟶ (M.res φ).cochains:=map φ (𝟙 _)
abbrev restH (M:CRep R G) (φ:G' →ₜ* G) (n:ℤ):
  M.H n ⟶ (M.res φ).H n:=
 HomologicalComplex.homologyMap (M.rest φ) n
variable {M':CRep R G}
abbrev Hom.cochains (u:M ⟶ M'):M.cochains ⟶ M'.cochains:=
 map (ContinuousMonoidHom.id G) u
abbrev Hom.H (u:M ⟶ M') (n:ℤ):M.H n ⟶ M'.H n:=
 HomologicalComplex.homologyMap u.cochains n
lemma rest_naturality (u:M ⟶ M') (φ:G' →ₜ* G):
  M.rest φ ≫ (u.res φ).cochains=u.cochains ≫ M'.rest φ:=by
 apply Nonneg.hom_ext Nonneg.isZero_neg
 intro; rfl
variable (R G) in
abbrev cochainsFunctor:CRep R G ⥤ CochainComplex (ModuleCat R) ℤ where
 obj:=cochains
 map u:=u.cochains
 map_id _:=map_id
 map_comp u v:=
  map_comp (ContinuousMonoidHom.id _) u (ContinuousMonoidHom.id _) v
lemma cochains_isZero_neg {i:ℤ} (hi:i<0):Limits.IsZero (M.cochains.X i):=
 Nonneg.isZero_neg hi
instance:(cochainsFunctor R G).Additive where
 map_add:=by
  intros
  apply Nonneg.hom_ext cochains_isZero_neg
  intro; rfl
variable (R G) in
abbrev HFunctor (n:ℤ):CRep R G ⥤ ModuleCat R:=
 cochainsFunctor R G ⋙ HomologicalComplex.homologyFunctor _ _ n
def homogeneousIso (M:CRep R G):
  M.cochains ≅ M.ambient (ContinuousMonoidHom.id G) where
 hom:=Nonneg.mkHom Nonneg.isZero_neg
  (fun n => ModuleCat.ofHom (M.homogenize n).toLinearMap) (by
   intro n; rw [cochains_d,ambient_d]; ext f:2
   exact (homogenize_d f).symm)
 inv:=Nonneg.mkHom Nonneg.isZero_neg
  (fun n => ModuleCat.ofHom (M.homogenize n).symm.toLinearMap) (by
   intro n; rw [cochains_d,ambient_d]; ext f:2
   apply (M.homogenize _).injective
   change M.homogenize _ (M.d n ((M.homogenize _).symm f)) =
    M.homogenize _ ((M.homogenize _).symm (M.ambD _ n f))
   rw [homogenize_d]
   simp)
 hom_inv_id:=by
  apply Nonneg.hom_ext Nonneg.isZero_neg
  intro n; ext f:2
  exact (M.homogenize _).symm_apply_apply f
 inv_hom_id:=by
  apply Nonneg.hom_ext Nonneg.isZero_neg
  intro n; ext f:2
  exact (M.homogenize _).apply_symm_apply f
def ambientRes (M:CRep R G) (ι:G →ₜ* G'):
  M.ambient ι ⟶ M.cochains:=
 ambientMap (ContinuousMonoidHom.id G) (𝟙 M) ⟨ι,ι.continuous⟩ ι.map_mul ≫
  M.homogeneousIso.inv
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory
variable {R H G:Type} [CommRing R] [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  {M M':CRep R H} {ι:H →ₜ* G}
instance:(resFunctor (R:=R) ι).Linear R where
 map_smul:=by intros; rfl
instance [IsTopologicalGroup H]:(cochainsFunctor R H).Linear R where
 map_smul:=by
  intros
  apply Nonneg.hom_ext cochains_isZero_neg
  intro; rfl
lemma ambient_isZero_neg {i:ℤ} (hi:i<0):Limits.IsZero ((M.ambient ι).X i):=
 Nonneg.isZero_neg hi
section Coeff
abbrev Hom.ambient (u:M ⟶ M') (ι:H →ₜ* G):M.ambient ι ⟶ M'.ambient ι:=
 ambientMap (ContinuousMonoidHom.id H) u (ContinuousMap.id G) (fun _ _ => rfl)
variable (R) in
abbrev ambientFunctor (ι:H →ₜ* G):CRep R H ⥤ CochainComplex (ModuleCat R) ℤ where
 obj M:=M.ambient ι
 map u:=u.ambient ι
 map_id _:=by apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl
 map_comp _ _:=by apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl
instance:(ambientFunctor R ι).Additive where
 map_add:=by
  intros
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl
instance:(ambientFunctor R ι).Linear R where
 map_smul:=by
  intros
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl
end Coeff
section Map
variable {H' G':Type} [Group H'] [TopologicalSpace H'] [Group G'] [TopologicalSpace G']
  {N:CRep R H'} {ι':H' →ₜ* G'}
  (φ:H' →ₜ* H) (u:M.res φ ⟶ N)
variable (t:C(G',G)) (ht : ∀ x h,t (x*ι' h)=t x*ι (φ h))
section Comp
variable {H'' G'':Type} [Group H''] [TopologicalSpace H''] [Group G''] [TopologicalSpace G'']
  {P:CRep R H''} {ι'':H'' →ₜ* G''}
end Comp
variable [IsTopologicalGroup H] [IsTopologicalGroup H']
end Map
variable [IsTopologicalGroup H]
lemma ambientRes_id:
  M.ambientRes (ContinuousMonoidHom.id H)=M.homogeneousIso.inv:=by
 rw [← Category.id_comp M.homogeneousIso.inv]
 refine congrArg (· ≫ M.homogeneousIso.inv) ?_
 apply Nonneg.hom_ext ambient_isZero_neg
 intro; rfl
instance:IsIso (M.ambientRes (ContinuousMonoidHom.id H)):=by
 rw [ambientRes_id]
 infer_instance
end CurveBSD.BSD.Common.CRep
end
end
namespace CurveBSD.BSD.Common
open Set Function Topology TopologicalSpace
universe u v
section
variable {X:Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X]
end
variable {G:Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
end CurveBSD.BSD.Common
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
namespace Simplex
variable {X Y A:Type} [AddCommGroup A] (u v:X → Y) {n:ℕ}
def prism:{n:ℕ} → ((Fin (n+1) → Y) → A) → (Fin n → X) → A
 | 0,_,_ => 0
 | _+1,f,x => f (Fin.cons (u (x 0)) (v∘x)) -
    prism (fun y => f (Fin.cons (u (x 0)) y)) (Fin.tail x)
lemma prism_add (f g:(Fin (n+1) → Y) → A) (x):
  prism u v (f+g) x=prism u v f x+prism u v g x:=by
 induction n with
 | zero => simp [prism]
 | succ n ih =>
   simp only [prism]
   let fy:=fun y => f (Fin.cons (u (x 0)) y)
   let gy:=fun y => g (Fin.cons (u (x 0)) y)
   change fy _+gy _-prism u v (fy+gy) _=(fy _-prism u v fy _)+(gy _-prism u v gy _)
   rw [ih]
   abel
lemma prism_sub (f g:(Fin (n+1) → Y) → A) (x):
  prism u v (f-g) x=prism u v f x-prism u v g x:=by
 rw [eq_sub_iff_add_eq, ← prism_add,sub_add_cancel]
lemma comp_cons (a:X) (x:Fin n → X):
  u∘(Fin.cons a x:Fin (n+1) → X)=Fin.cons (u a) (u∘x):=by
 ext i; cases i using Fin.cases <;> simp
lemma prism_cons (f:(Fin (n+2) → Y) → A) (a:X) (x:Fin n → X):
  prism u v f (Fin.cons a x) =
   f (Fin.cons (u a) (Fin.cons (v a) (v∘x))) -
    prism u v (fun y => f (Fin.cons (u a) y)) x:=by
 rw [prism,Fin.cons_zero,Fin.tail_cons,comp_cons]
lemma prism_δ (f:(Fin (n+1) → Y) → A) (x):
  prism u v (δ f) x+δ (prism u v f) x=f (v∘x)-f (u∘x):=by
 induction n with
 | zero =>
   rw [← Fin.cons_self_tail x,prism_cons,δ_base,δ_cons,δ_base,comp_cons,comp_cons]
   simp [prism,Subsingleton.elim (_:Fin 0 → Y) Fin.elim0]
 | succ n ih =>
   obtain ⟨a,x,rfl⟩ : ∃ a, ∃ y,x=Fin.cons a y:=⟨_,_,(Fin.cons_self_tail x).symm⟩
   rw [prism_cons,δ_cons,δ_cons,δ_cons,comp_cons,comp_cons]
   let g:=fun y => f (Fin.cons (u a) y)
   let h:=fun y => g (Fin.cons (v a) y)
   have e₁:(fun y => δ f (Fin.cons (u a) y))=f-δ g:=funext (δ_cons _ _)
   have e₂:(fun z => prism u v f (Fin.cons a z)) =
     (fun z => h (v∘z))-prism u v g:=funext (prism_cons _ _ _ _)
   rw [e₁,e₂,prism_sub,δ_sub,Pi.sub_apply,δ_pull,
    (eq_sub_iff_add_eq.mpr (ih g x))]
   unfold h g
   abel
lemma prism_natural {X' Y' B:Type} [AddCommGroup B] (u' v':X' → Y')
  (p:X → X') (q:Y → Y') (hu : ∀ x,u' (p x)=q (u x)) (hv : ∀ x,v' (p x)=q (v x))
  (b:A →+ B)
  (f:(Fin (n+1) → Y) → A) (g:(Fin (n+1) → Y') → B)
  (h : ∀ y,g (q∘y)=b (f y)) (x):
  prism u' v' g (p∘x)=b (prism u v f x):=by
 induction n with
 | zero => simp [prism]
 | succ n ih =>
   rw [prism,prism,map_sub,Function.comp_apply,hu,
    show v'∘p∘x=q∘v∘x from funext fun i => hv _, ← comp_cons,h]
   congr 1
   refine ih _ _ ?_ (Fin.tail x)
   intro y
   rw [← comp_cons,h]
lemma continuous_prism {P:Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [IsTopologicalAddGroup A] (hu:Continuous u) (hv:Continuous v)
  {f:P → (Fin (n+1) → Y) → A} (hf:Continuous (fun py:P×_ => f py.1 py.2))
  {x:P → Fin n → X} (hx:Continuous x):
  Continuous (fun p => prism u v (f p) (x p)):=by
 induction n with
 | zero => simp [prism]; exact continuous_const
 | succ n ih =>
   have hb:Continuous (fun py:P×(Fin (n+1) → Y) =>
     f py.1 (Fin.cons (u (x py.1 0)) py.2)):=by
    have hc:Continuous (fun py:P×(Fin (n+1) → Y) =>
      (Fin.cons (u (x py.1 0)) py.2:Fin (n+2) → Y)):=by
     refine continuous_pi fun i => ?_
     cases i using Fin.cases <;> simp <;> fun_prop
    exact hf.comp (continuous_fst.prodMk hc)
   simp only [prism]
   exact (hb.comp (continuous_id.prodMk (continuous_pi fun _ =>
    hv.comp ((continuous_apply _).comp hx)))).sub
    (ih hb (continuous_pi fun i => (continuous_apply i.succ).comp hx))
end Simplex
namespace Nonneg
open Limits HomologicalComplex
universe u v
variable {C:Type u} [Category.{v} C] [Preadditive C]
 {A B:CochainComplex C ℤ} {f g:A ⟶ B}
 (h : ∀ n:ℕ,A.X ↑(n+1) ⟶ B.X n)
def homotopyHom (i:ℤ):(j:ℤ) → A.X i ⟶ B.X j
 | .negSucc _ => 0
 | .ofNat n => if e:i = ↑(n+1) then eqToHom (congrArg A.X e) ≫ h n else 0
lemma homotopyHom_pos (n:ℕ):homotopyHom h ↑(n+1) n=h n:=by
 change homotopyHom h _ (.ofNat n)=_
 rw [homotopyHom,dite_eq_left rfl,eqToHom_refl,Category.id_comp]
def mkHomotopy (hA : ∀ {i:ℤ},i<0 → IsZero (A.X i))
  (zero:A.d 0 1 ≫ h 0=f.f 0-g.f 0)
  (succ : ∀ n:ℕ,A.d ↑(n+1) ↑(n+2) ≫ h (n+1)+h n ≫ B.d n ↑(n+1) =
   f.f ↑(n+1)-g.f ↑(n+1)):
  Homotopy f g where
 hom:=homotopyHom h
 zero i j ne:=by
  cases j with
  | negSucc _ => rfl
  | ofNat n =>
    rw [homotopyHom,dite_eq_right (fun e => ne e.symm)]
 comm i:=by
  cases i with
  | negSucc n => exact (hA (by omega)).eq_of_src ..
  | ofNat n =>
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (.ofNat n) ↑(n+1) from rfl),
      homotopyHom_pos h n]
    symm
    apply eq_sub_iff_add_eq.mp
    cases n with
    | zero =>
      erw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (.negSucc 0) (.ofNat 0) from rfl),
       homotopyHom,zero_comp,add_zero]
      exact zero
    | succ n =>
      erw [prevD_eq _ (show (ComplexShape.up ℤ).Rel n (.ofNat (n+1)) from rfl),
       homotopyHom_pos h n]
      exact succ n
end Nonneg
namespace CRep
open Simplex
variable {R X Y G H:Type} [CommRing R]
  [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
section Prism
variable {M:CRep R G} {N:CRep R H} {ι:G →ₜ* Y} {j:H →ₜ* X}
  (φ:H →ₜ* G) (b:M.res φ ⟶ N)
  (u v:C(X,Y))
  (hu : ∀ x h,u (x*j h)=u x*ι (φ h))
  (hv : ∀ x h,v (x*j h)=v x*ι (φ h))
include hu hv in
def ambPrism (n:ℕ):M.Amb ι (n+1) →ₗ[R] N.Amb j n where
 toFun f:=⟨⟨fun x => b (prism u v f.1 x),b.cont.comp
  (continuous_prism u v u.continuous v.continuous
   (f.1.continuous.comp continuous_snd) continuous_id')⟩,by
  intro x h
  change b (prism u v f.1 ((· * j h)∘x))=N.ρ h⁻¹ (b (prism u v f.1 x))
  rw [← b.comm]
  congr 1
  exact prism_natural u v u v _ (· * ι (φ h)) (fun x => hu x h) (fun x => hv x h)
   ((M.res φ).ρ h⁻¹).toAddMonoidHom f.1 f.1 (fun y => by
    change f.1 (fun i => y i*ι (φ h))=M.ρ (φ h⁻¹) _
    rw [f.equivariance,map_inv φ]) x⟩
 map_add' f g:=by
  ext x
  exact (congrArg b (prism_add u v f.1 g.1 x)).trans (b.hom.map_add ..)
 map_smul' r f:=by
  ext x
  have h:=prism_natural u v u v id id (fun _ => rfl) (fun _ => rfl)
   ((r•LinearMap.id (R:=R)).toAddMonoidHom) f.1 (r•f).1 (fun _ => rfl) x
  exact (congrArg b h).trans (b.hom.map_smul ..)
def prismHomotopy:Homotopy (ambientMap φ b v hv) (ambientMap φ b u hu):=
 Nonneg.mkHomotopy (fun n => ModuleCat.ofHom (ambPrism φ b u v hu hv n)) Nonneg.isZero_neg
  (by
   erw [ambient_d 0]
   ext f x
   change b (prism u v (δ f.1) x)=b (f.1 (v∘x))-b (f.1 (u∘x))
   rw [← map_sub, ← prism_δ,δ_base,prism,add_zero])
  (by
   intro n
   rw [ambient_d,ambient_d]
   ext f x
   change b (prism u v (δ f.1) x)+δ (fun y => b (prism u v f.1 y)) x =
    b (f.1 (v∘x))-b (f.1 (u∘x))
   rw [δ_map, ← map_add,prism_δ,map_sub])
end Prism
variable (M:CRep R G)
section Pull
variable {ι:G →ₜ* Y} {j:G →ₜ* X}
  (u:C(X,Y)) (hu : ∀ x g,u (x*j g)=u x*ι g)
  (v:C(Y,X)) (hv : ∀ y g,v (y*ι g)=v y*j g)
abbrev ambientPull:M.ambient ι ⟶ M.ambient j:=
 ambientMap (ContinuousMonoidHom.id G) (𝟙 M) u hu
def ambientPullComp:
  Homotopy (ambientPull M u hu ≫ ambientPull M v hv) (𝟙 _):=by
 let p:=prismHomotopy (ι:=ι) (j:=ι) (ContinuousMonoidHom.id G) (𝟙 M)
  (.id _) (u.comp v) (fun _ _ => rfl) (by
   intro y g; rw [ContinuousMap.comp_apply,hv,hu]; rfl)
 refine (Homotopy.ofEq ?_).trans (p.trans (Homotopy.ofEq ?_)) <;>
  exact Nonneg.hom_ext Nonneg.isZero_neg (fun _ => rfl)
def ambientPullEquiv:HomotopyEquiv (M.ambient ι) (M.ambient j):=
 ⟨_,_,ambientPullComp M u hu v hv,ambientPullComp M v hv u hu⟩
include hv in
lemma ambientPull_quasiIso:QuasiIso (ambientPull M u hu):=by
 change QuasiIso (ambientPullEquiv M u hu v hv).hom
 infer_instance
end Pull
end CRep
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.Common
structure Law (α:Type*) [Finite α] where
 mass:α → ℝ
 mass_nonneg (x : α) : 0 ≤ mass x
 mass_sum [Fintype α] : ∑ x,mass x=1
namespace Law
open scoped Classical
variable {α β:Type*} [Finite α] [Finite β]
instance:FunLike (Law α) α ℝ where
 coe:=mass
 coe_injective _ _ h:=by cases ‹Law α›; cases ‹Law α›; congr
lemma ext {μ ν:Law α} (h : ∀ x,μ x=ν x):μ=ν:=
 DFunLike.ext _ _ h
lemma nonneg (μ:Law α) (x:α):0≤μ x:=μ.mass_nonneg x
@[simp] lemma sum_eq_one [Fintype α] (μ:Law α) : ∑ x,μ x=1:=μ.mass_sum
section Expect
variable {V:Type*} [AddCommMonoid V] [Module ℝ V]
def expect (μ:Law α) (f:α → V):V:=
 letI:=Fintype.ofFinite α
 ∑ x,μ x•f x
lemma expect_eq [inst:Fintype α] (μ:Law α) (f:α → V):
  μ.expect f = ∑ x,μ x•f x:=by
 cases Subsingleton.elim inst (Fintype.ofFinite α)
 rfl
@[simp] lemma expect_const (μ:Law α) (c:V):
  μ.expect (fun _ => c)=c:=by
 let:=Fintype.ofFinite α
 rw [expect_eq, ← Finset.sum_smul,sum_eq_one,one_smul]
lemma expect_add (μ:Law α) (f g:α → V):
  μ.expect (fun x => f x+g x)=μ.expect f+μ.expect g:=by
 simp only [expect,smul_add,Finset.sum_add_distrib]
lemma expect_smul {R:Type*} [Monoid R] [DistribMulAction R V] [SMulCommClass ℝ R V]
  (μ:Law α) (r:R) (f:α → V):
  μ.expect (fun x => r•f x)=r•μ.expect f:=by
 simp only [expect,smul_comm (_:ℝ) r,Finset.smul_sum]
lemma expect_sum {ι:Type*} (μ:Law α) (s:Finset ι) (f:ι → α → V):
  μ.expect (fun x => ∑ i∈s,f i x) = ∑ i∈s,μ.expect (f i):=by
 simp only [expect,Finset.smul_sum]
 rw [Finset.sum_comm]
lemma expect_single [DecidableEq α] (μ:Law α) (x:α) (v:V):
  μ.expect (fun y => if y=x then v else 0)=μ x•v:=by
 simp [expect]
end Expect
lemma expect_nonneg (μ:Law α) {f:α → ℝ} (hf : ∀ x,0≤f x):
  0≤μ.expect f:=by
 let:=Fintype.ofFinite α
 rw [expect_eq]
 exact Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (hf x)
@[simp] lemma expect_indicator [DecidableEq α] (μ:Law α) (x:α):
  μ.expect (fun y => if y=x then 1 else 0)=μ x:=by
 rw [expect_single,smul_eq_mul,mul_one]
lemma ext_expect {μ ν:Law α}
  (h : ∀ f:α → ℝ,μ.expect f=ν.expect f):μ=ν:=by
 apply Law.ext; intro x
 rw [← expect_indicator,h,expect_indicator]
def uniform (α:Type*) [Finite α] [Nonempty α]:Law α where
 mass _:=(Nat.card α:ℝ)⁻¹
 mass_nonneg _:=inv_nonneg.mpr (Nat.cast_nonneg _)
 mass_sum:=by simp [Nat.card_eq_fintype_card]
lemma uniform_apply [Nonempty α] (x:α):
  uniform α x=(Nat.card α:ℝ)⁻¹:=rfl
def point (x:α):Law α where
 mass y:=if y=x then 1 else 0
 mass_nonneg _:=by split <;> simp
 mass_sum:=by simp
lemma point_apply [DecidableEq α] (x y:α):
  point x y=if y=x then 1 else 0:=by
 change (point x).mass y=_
 dsimp [point]
 split_ifs <;> rfl
def bind (μ:Law α) (ν:α → Law β):Law β where
 mass y:=μ.expect (fun x => ν x y)
 mass_nonneg y:=expect_nonneg _ (fun x => (ν x).nonneg y)
 mass_sum:=by
  intro
  rw [← expect_sum (f:=fun y x => ν x y)]
  simp
lemma bind_apply (μ:Law α) (ν:α → Law β) (y:β):
  μ.bind ν y=μ.expect (fun x => ν x y):=rfl
def map (μ:Law α) (f:α → β):Law β:=μ.bind fun x => point (f x)
lemma map_apply [DecidableEq β] (μ:Law α) (f:α → β) (y:β):
  μ.map f y=μ.expect (fun x => if f x=y then 1 else 0):=by
 simp only [map,bind_apply,point_apply,eq_comm (a:=y)]
section
variable {V:Type*} [AddCommMonoid V] [Module ℝ V]
lemma expect_uniform [Nonempty α] [Fintype α] (f:α → V):
  (uniform α).expect f=(Nat.card α:ℝ)⁻¹ • ∑ x,f x:=by
 simp only [expect_eq,uniform_apply,Finset.smul_sum]
@[simp] lemma expect_point (x:α) (f:α → V):(point x).expect f=f x:=by
 let:=Fintype.ofFinite α
 simp [expect_eq,point_apply]
@[simp] lemma expect_bind (μ:Law α) (ν:α → Law β) (f:β → V):
  (μ.bind ν).expect f=μ.expect (fun x => (ν x).expect f):=by
 simp only [expect,bind_apply,Finset.sum_smul,Finset.smul_sum,smul_eq_mul,mul_smul]
 rw [Finset.sum_comm]
@[simp] lemma expect_map (μ:Law α) (f:α → β) (g:β → V):
  (μ.map f).expect g=μ.expect (fun x => g (f x)):=by simp [map]
end
@[simp] lemma map_id (μ:Law α):μ.map id=μ:=by
 apply ext_expect
 simp
lemma map_map {γ:Type*} [Finite γ] (μ:Law α) (f:α → β) (g:β → γ):
  (μ.map f).map g=μ.map (g∘f):=by
 apply ext_expect
 simp
lemma map_apply_of_injective (μ:Law α) {f:α → β} (hf:Function.Injective f) (x:α):
  μ.map f (f x)=μ x:=by
 simp [map_apply,hf.eq_iff]
lemma map_apply_of_notMem (μ:Law α) {f:α → β} {y:β} (hy:y∉Set.range f):
  μ.map f y=0:=by
 have : ∀ x,f x≠y:=fun x h => hy ⟨_,h⟩
 simp [map_apply,this]
lemma ext_uniform [Nonempty α] (μ:Law α) (h : ∀ x y,μ x=μ y):μ=uniform α:=by
 let:=Fintype.ofFinite α
 apply Law.ext; intro x
 rw [uniform_apply,Nat.card_eq_fintype_card]
 have hx:=μ.sum_eq_one
 conv_lhs at hx =>
  arg 2; ext y; rw [h y x]
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hx
 exact eq_inv_of_mul_eq_one_right hx
lemma map_uniform_of_bijective [Nonempty α] [Nonempty β]
  {f:α → β} (hf:Function.Bijective f):(uniform α).map f=uniform β:=by
 apply ext_uniform
 rintro x y
 obtain ⟨x,rfl⟩:=hf.2 x
 obtain ⟨y,rfl⟩:=hf.2 y
 rw [map_apply_of_injective _ hf.1,map_apply_of_injective _ hf.1,
  uniform_apply,uniform_apply]
lemma map_uniform_of_homogeneous [Nonempty α] [Nonempty β]
  (f:α → β)
  (h : ∀ x y:β, ∃ (a:α → α) (b:β → β),
   Function.Bijective a∧Function.Injective b∧b x=y∧f∘a=b∘f):
  (uniform α).map f=uniform β:=by
 apply ext_uniform
 intro x y
 obtain ⟨a,b,ha,hb,rfl,he⟩:=h x y
 conv_rhs =>
  rw [← map_uniform_of_bijective ha,map_map,he, ← map_map]
 exact (map_apply_of_injective _ hb x).symm
section Group
variable {G G':Type*} [Group G] [Group G'] [Finite G] [Finite G']
lemma map_uniform_of_surjective (f:G →* G') (hf:Function.Surjective f):
  (uniform G).map f=uniform G':=by
 apply map_uniform_of_homogeneous
 intro x y
 obtain ⟨g,hg⟩:=hf (y*x⁻¹)
 refine ⟨(g * ·),(f g * ·), ?_, ?_, ?_, ?_⟩
 · exact Group.mulLeft_bijective _
 · exact (Group.mulLeft_bijective _).1
 · simp [hg]
 · ext; simp
def coset (S:Subgroup G) (g:G):Law G:=
 (uniform S).map (fun s => g*s)
lemma coset_apply (S:Subgroup G) (g x:G) [Decidable (g⁻¹*x∈S)]:
  coset S g x=if g⁻¹*x∈S then (Nat.card S:ℝ)⁻¹ else 0:=by
 let f:S → G:=fun s => g*s
 change (uniform S).map f x=_
 split
 · rename_i h
   let s:S:=⟨_,h⟩
   have hf:Function.Injective f:=fun _ _ he => Subtype.ext (mul_left_cancel he)
   have:f s=x:=by simp [f,s]
   rw [← this,map_apply_of_injective _ hf,uniform_apply]
 · rename_i h
   apply map_apply_of_notMem
   rintro ⟨s,rfl⟩
   apply h
   simp [f]
lemma expect_coset {V:Type*} [AddCommMonoid V] [Module ℝ V]
  (S:Subgroup G) [Fintype S] (g:G) (f:G → V):
  (coset S g).expect f=(Nat.card S:ℝ)⁻¹ • ∑ s:S,f (g*s):=by
 rw [coset,expect_map,expect_uniform]
def IsCentral (μ:Law G):Prop:=
 ∀ x g:G,μ (x*g*x⁻¹)=μ g
end Group
end Law
end CurveBSD.BSD.Common
end
namespace CurveBSD
open Cardinal
namespace BSD.Common
lemma exists_equivComplex (K:Type) [NontriviallyNormedField K] [LocalFld K]:
  Nonempty (AlgebraicClosure K ≃+* ℂ):=by
 have card : #(AlgebraicClosure K)=𝔠:=by
  apply le_antisymm
  · obtain ⟨_,_,h⟩:=PolishSpace.exists_nat_nat_continuous_surjective K
    refine (Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le ?_ aleph0_lt_continuum.le)
    simpa using mk_le_of_surjective h
  · exact (continuum_le_cardinal_of_nontriviallyNormedField K).trans
     (mk_le_of_injective (algebraMap K _).injective)
 apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
 · rw [card]; exact aleph0_lt_continuum
 · rw [← Cardinal.eq,mk_complex,card]
noncomputable abbrev padicComplex (p:Nat.Primes):Algebra ℚ_[p] ℂ:=
 ((exists_equivComplex ℚ_[p]).some.toRingHom.comp (algebraMap ℚ_[p] _)).toAlgebra
end BSD.Common
end CurveBSD
