import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Diagonal
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

section
namespace NatAdelicMatrixBounds
private theorem powerInverse (x : NNReal) (j : ℤ) : x⁻¹ ^ j = (x ^ j)⁻¹ := inv_zpow x j
private theorem powerNegative (x : NNReal) (j : ℤ) : x ^ (-j) = (x ^ j)⁻¹ := zpow_neg x j
private theorem powerProduct (x : NNReal) (i j : ℤ) : x ^ (i*j) = (x ^ i)^j := zpow_mul x i j
end NatAdelicMatrixBounds
open NatAdelicMatrixBounds

section
/- SPDX-License-Identifier: Apache-2.0
Additive compact representatives over a global function field.
We apply the finite adelic index theorem of Nyll (AdelicGenus)
to F-valued families obtained by reduction modulo local integers.
The compact product argument follows CuspidalLocalFactor. -/

namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Filter
open scoped Pointwise
noncomputable section

variable {F : Type} [Field F]

lemma local_approx_integral (v : Place F) (a : LocalField v) :
    ∃ r : F, a - embedLocal v r ∈ LocalIntegers v ∧ (a ∈ LocalIntegers v → r = 0) := by
  by_cases ha : a ∈ LocalIntegers v
  · exact ⟨0, by simpa using ha, fun _ => rfl⟩
  have hd : DenseRange (embedLocal v) := by
    exact UniformSpace.Completion.denseRange_coe.comp
      (WithVal.equiv v.val.valuation).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  have ho : IsOpen {z : LocalField v | a - z ∈ LocalIntegers v} :=
    ((localOpen F).out v).preimage (continuous_const.sub continuous_id)
  obtain ⟨r, hr⟩ := hd.exists_mem_open ho ⟨a, by simp⟩
  exact ⟨r, hr, fun h => (ha h).elim⟩

variable (k : Type) [Field k] [Finite k]

section RationalModel
variable [Algebra k F]

def curvePlaces : Place F ≃ AlgebraicCurve.Place k F where
  toFun v := by
    have : IsDiscreteValuationRing v.val := v.property
    exact asCurvePlace k v.val
  invFun w := ⟨w.toValuationSubring, inferInstance⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := AlgebraicCurve.Place.ext rfl

theorem rational_approx (x : Adeles F) :
    ∃ f : AlgebraicCurve.adeleSpace k F, ∀ v : Place F,
      x v - embedLocal v (f.val (curvePlaces k v)) ∈ LocalIntegers v := by
  classical
  let e := curvePlaces (F := F) k
  choose r hr hr0 using fun v : Place F => local_approx_integral v (x v)
  let f := r ∘ e.symm
  have hfin : (Function.support f).Finite := by
    have ht : {v : Place F | x v ∉ LocalIntegers v}.Finite :=
      eventually_cofinite.mp x.property
    exact (ht.preimage e.symm.injective.injOn).subset fun w hw h => hw (hr0 (e.symm w) h)
  let D : AlgebraicCurve.Divisor k F :=
    ∑ w ∈ hfin.toFinset, Finsupp.single w (-(w.ord (f w)))
  have hf : f ∈ AlgebraicCurve.adeleBdd D := by
    intro w
    by_cases h : f w = 0
    · rw [h, map_zero]
      exact zero_le
    · have hm : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr h
      have he : D w = -(w.ord (f w)) := by
        simp [D, Finsupp.single_apply, hm]
      rw [he, w.adicValuation_eq_exp_neg_ord h]
  refine ⟨⟨f, AlgebraicCurve.adeleBdd_le_adeleSpace hf⟩, ?_⟩
  intro v
  change x v - embedLocal v (r (e.symm (e v))) ∈ LocalIntegers v
  rw [e.symm_apply_apply]
  exact hr v

end RationalModel

variable [Algebra (RatFunc k) F] [FunctionField k F]

include k in
theorem integral_adelic_compact : IsCompact (integralAdeles F : Set (Adeles F)) := by
  let B (v : Place F) := (LocalIntegers v : Set (LocalField v))
  let : ∀ v : Place F, CompactSpace (B v) := fun v =>
    isCompact_iff_compactSpace.mp (C3.GroupModel.compact_localIntegers k v)
  have h : Continuous (RestrictedProduct.structureMap LocalField B cofinite) :=
    RestrictedProduct.isEmbedding_structureMap.continuous
  have he := isCompact_range h
  rw [RestrictedProduct.range_structureMap] at he
  exact he

section FiniteClass
variable [Algebra k F]

theorem rational_approx_congr (x y : Adeles F)
    (f g : AlgebraicCurve.adeleSpace k F)
    (hf : ∀ v : Place F, x v - embedLocal v (f.val (curvePlaces k v)) ∈ LocalIntegers v)
    (hg : ∀ v : Place F, y v - embedLocal v (g.val (curvePlaces k v)) ∈ LocalIntegers v)
    (hc : f - g ∈ AlgebraicCurve.adeleBddPrincipal k F 0) :
    ∃ r : F, x - globalDiagonal k r - y ∈ integralAdeles F := by
  obtain ⟨b, hb, d, hd, he⟩ := Submodule.mem_sup.mp hc
  change b.val ∈ AlgebraicCurve.adeleBdd (0 : AlgebraicCurve.Divisor k F) at hb
  change d.val ∈ AlgebraicCurve.globalSub k F at hd
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, ?_⟩
  intro v
  let w := curvePlaces k v
  have hr' : r = d.val w := congrFun hr w
  have he' : b.val w + d.val w = f.val w - g.val w :=
    congrFun (congrArg Subtype.val he) w
  have hb' : embedLocal v (b.val w) ∈ LocalIntegers v := by
    change Valued.v (embedLocal v (b.val w)) ≤ 1
    rw [localValue, ValuationSubring.valuation_le_one_iff]
    exact w.mem_iff_adicValuation_le_one.mpr (by
      simpa only [Finsupp.zero_apply, WithZero.exp_zero] using hb w)
  have h := add_mem (sub_mem (hf v) (hg v)) hb'
  change x v - embedLocal v r - y v ∈ LocalIntegers v
  have eq : b.val w = f.val w - g.val w - r := by
    rw [eq_sub_iff_add_eq, hr', he']
  rw [eq, map_sub, map_sub] at h
  convert h using 1
  change x v - embedLocal v r - y v =
    (x v - embedLocal v (f.val w)) - (y v - embedLocal v (g.val w)) +
    ((embedLocal v (f.val w) - embedLocal v (g.val w)) - embedLocal v r)
  abel

end FiniteClass

/-- The completed adelic quotient by integral and principal adeles is finite. -/
theorem finite_additive_reps :
    ∃ B : Set (Adeles F), B.Finite ∧ ∀ x : Adeles F, ∃ r : F, ∃ b ∈ B,
      x - globalDiagonal k r - b ∈ integralAdeles F := by
  classical
  rcases isEmpty_or_nonempty (Place F) with h | hv
  · refine ⟨{0}, Set.finite_singleton _, fun x => ⟨0, 0, rfl, ?_⟩⟩
    intro w
    exact isEmptyElim w
  obtain ⟨v⟩ := hv
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w := curvePlaces k v
  obtain ⟨t, ht, hfd, hsep⟩ := coordinateFromLocalParameter w
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hfd hsep
  obtain ⟨_, h⟩ := AlgebraicCurve.exists_genus_riemannIndex_of_stichtenothGenusExists
    (genusFromParameter w t ht hfd hsep)
  let S := AlgebraicCurve.adeleBddPrincipal k F 0
  have : Module.Finite k (↥(AlgebraicCurve.adeleSpace k F) ⧸ S) := (h 0).1
  have : Finite (↥(AlgebraicCurve.adeleSpace k F) ⧸ S) := Module.finite_of_finite k
  choose f hf using fun x : Adeles F => rational_approx k x
  let cl (x : Adeles F) : ↥(AlgebraicCurve.adeleSpace k F) ⧸ S :=
    Submodule.Quotient.mk (f x)
  choose rep hrep using fun c : Set.range cl => c.property
  refine ⟨Set.range rep, Set.finite_range _, fun x => ?_⟩
  let c : Set.range cl := ⟨cl x, Set.mem_range_self x⟩
  have hc : f x - f (rep c) ∈ S := (Submodule.Quotient.eq S).mp (hrep c).symm
  obtain ⟨r, hr⟩ := rational_approx_congr k x (rep c) _ _ (hf x) (hf _) hc
  exact ⟨r, rep c, Set.mem_range_self _, hr⟩

theorem additive_compact_cover :
    ∃ C : Set (Adeles F), IsCompact C ∧
      ∀ x : Adeles F, ∃ r : F, x - globalDiagonal k r ∈ C := by
  obtain ⟨B, hB, h⟩ := finite_additive_reps (F := F) k
  refine ⟨B + (integralAdeles F : Set (Adeles F)),
    hB.isCompact.add (integral_adelic_compact k), fun x => ?_⟩
  obtain ⟨r, b, hb, hr⟩ := h x
  exact ⟨r, b, hb, _, hr, add_sub_cancel _ _⟩

theorem additive_quotient_compact :
    CompactSpace (Adeles F ⧸ (globalDiagonal k (F := F)).toAddMonoidHom.range) := by
  let D := (globalDiagonal k (F := F)).toAddMonoidHom.range
  let q := QuotientAddGroup.mk' D
  have hq : Continuous q := QuotientAddGroup.continuous_mk
  obtain ⟨C, hc, h⟩ := additive_compact_cover (F := F) k
  apply isCompact_univ_iff.mp
  have he : q '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨r, hr⟩ := h x
    have hz : q (globalDiagonal k r) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨r, rfl⟩
    exact ⟨_, hr, by rw [map_sub, hz, sub_zero]; rfl⟩
  exact he ▸ hc.image hq

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Basic topology and countability for applying additive Haar arguments
to finite products of function-field adeles. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

variable {F : Type} [Field F]

theorem vector_addGroup (n : ℕ) :
    IsTopologicalAddGroup (Fin n → Adeles F) := inferInstance

theorem vector_t2 (n : ℕ) : T2Space (Fin n → Adeles F) := inferInstance

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

include k in
theorem field_countable : Countable F := by
  let : Countable (RatFunc k) := by
    let q : Polynomial k × Polynomial k → RatFunc k := fun p =>
      algebraMap (Polynomial k) (RatFunc k) p.1 / algebraMap (Polynomial k) (RatFunc k) p.2
    exact Function.Surjective.countable (f := q)
      (fun x => ⟨(x.num, x.denom), RatFunc.num_div_denom x⟩)
  exact Countable.of_moduleFinite (R := RatFunc k)

include k in
theorem adeles_locallyCompact : LocallyCompactSpace (Adeles F) := by
  have ho : IsOpen (integralAdeles F : Set (Adeles F)) :=
    RestrictedProduct.isOpen_forall_mem (R := LocalField)
      (A := fun v : Place F => (LocalIntegers v : Set (LocalField v))) (localOpen F).out
  exact (integral_adelic_compact (F := F) k).locallyCompactSpace_of_mem_nhds_of_addGroup
    (ho.mem_nhds (integralAdeles F).zero_mem)

include k in
theorem vector_locallyCompact (n : ℕ) : LocallyCompactSpace (Fin n → Adeles F) := by
  have := adeles_locallyCompact (F := F) k
  infer_instance

theorem vector_compact_cover (n : ℕ) :
    ∃ C : Set (Fin n → Adeles F), IsCompact C ∧
      ∀ x : Fin n → Adeles F, ∃ r : Fin n → F,
        x - (fun i => globalDiagonal k (r i)) ∈ C := by
  obtain ⟨B, hB, h⟩ := additive_compact_cover (F := F) k
  refine ⟨{x | ∀ i, x i ∈ B}, isCompact_pi_infinite (s := fun _ : Fin n => B) (fun _ => hB), ?_⟩
  intro x
  choose r hr using fun i => h (x i)
  exact ⟨r, hr⟩

include k in
theorem adeles_noncompact (v : Place F) : NoncompactSpace (Adeles F) := by
  have : Infinite (RatFunc k) := Infinite.of_injective
    (algebraMap (Polynomial k) (RatFunc k)) (IsFractionRing.injective _ _)
  have : Infinite F := Infinite.of_injective (algebraMap (RatFunc k) F)
    (algebraMap (RatFunc k) F).injective
  let D := (globalDiagonal k (F := F)).toAddMonoidHom.range
  let _ : DiscreteTopology D := diagonalDiscrete v k
  have hcl : IsClosed (D : Set (Adeles F)) := AddSubgroup.isClosed_of_discreteTopology
  have hin : Function.Injective (globalDiagonal k (F := F)) := by
    intro a b h
    exact (embedLocal v).injective (congrArg (fun x : Adeles F => x v) h)
  apply not_compactSpace_iff.mp
  intro h
  exact Set.infinite_range_of_injective hin
    (hcl.isCompact.finite (isDiscrete_iff_discreteTopology.mpr inferInstance))

include k in
theorem vector_noncompact {n : ℕ} (hn : 0 < n) (v : Place F) :
    NoncompactSpace (Fin n → Adeles F) := by
  apply not_compactSpace_iff.mp
  intro h
  let i : Fin n := ⟨0, hn⟩
  exact not_compactSpace_iff.mpr (adeles_noncompact k v)
    (Function.Surjective.compactSpace (f := fun x : Fin n → Adeles F => x i)
      (continuous_apply i) (fun y => ⟨fun _ => y, rfl⟩))

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A compact-cover form of the Blichfeldt argument. The translates
of the covering set need neither be disjoint nor form a partition. -/
namespace GRNormalization
open MeasureTheory Set
open scoped Pointwise ENNReal Function
variable {A L : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A] [NoncompactSpace A] [MeasurableSpace A]
    [BorelSpace A] [AddCommGroup L] [Countable L]

theorem short_vector (δ : L →+ A)
    (cover : ∃ C : Set A, IsCompact C ∧ ∀ x, ∃ r, x - δ r ∈ C)
    (μ : Measure A) [Measure.IsAddHaarMeasure μ] [Measure.Regular μ] :
    ∃ B : Set A, IsCompact B ∧ ∀ T : A →+ A, MeasurePreserving T μ μ →
        ∃ r : L, r ≠ 0 ∧ T (δ r) ∈ B := by
  obtain ⟨C,hc,h⟩ := cover
  have lt : μ C < μ univ := by
    rw [measure_univ_of_isAddLeftInvariant]
    exact hc.measure_lt_top
  obtain ⟨K,_,hk,hK⟩ := isOpen_univ.exists_lt_isCompact lt
  refine ⟨(fun z : A × A => z.1 - z.2) '' (K ×ˢ K),
    (hk.prod hk).image (continuous_fst.sub continuous_snd),fun T ht => ?_⟩
  let s := T ⁻¹' K
  have ms : MeasurableSet s := ht.measurable hk.measurableSet
  let U (i : L) := C ∩ ((δ i + ·) ⁻¹' s)
  have mU (i : L) : MeasurableSet (U i) :=
    hc.measurableSet.inter ((continuous_const.add continuous_id).measurable ms)
  have cov : s ⊆ ⋃ i, ((-δ i + ·) ⁻¹' U i) := by
    intro x hx
    obtain ⟨i,hi⟩ := h x
    exact mem_iUnion.mpr ⟨i,by simpa [U,sub_eq_neg_add] using And.intro hi hx⟩
  by_contra! bad
  have hd : Pairwise (Disjoint on U) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have ai : T (δ i + x) ∈ K := hi.2
    have aj : T (δ j + x) ∈ K := hj.2
    exact bad (i-j) (sub_ne_zero.mpr hij) ⟨(_, _),⟨ai,aj⟩,by simp [map_sub]⟩
  apply hK.not_ge
  calc
    μ K = μ s := (ht.measure_preimage hk.measurableSet.nullMeasurableSet).symm
    _ ≤ μ (⋃ i, ((-δ i + ·) ⁻¹' U i)) := measure_mono cov
    _ ≤ ∑' i, μ ((-δ i + ·) ⁻¹' U i) := measure_iUnion_le _
    _ = ∑' i, μ (U i) := tsum_congr fun i => measure_preimage_add μ _ _
    _ = μ (⋃ i, U i) := (measure_iUnion hd mU).symm
    _ ≤ μ C := measure_mono (iUnion_subset fun i => inter_subset_left)
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MeasureTheory
noncomputable section
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F]

def adelicVector (n : ℕ) : (Fin n → F) →+ (Fin n → Adeles F) where
  toFun x i := globalDiagonal k (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add _ (x i) (y i)

theorem uniform_adelic_short {n : ℕ} (hn : 0 < n) (v : Place F) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    ∃ B : Set (Fin n → Adeles F), IsCompact B ∧
      ∀ T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F), addEquivAddHaarChar T = 1 →
        ∃ r : Fin n → F, r ≠ 0 ∧ T (adelicVector k n r) ∈ B := by
  let _ := vector_locallyCompact (F := F) k n
  let _ : MeasurableSpace (Fin n → Adeles F) := borel _
  let _ : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
  let _ := field_countable (F := F) k
  let _ := vector_noncompact k hn v
  let μ : Measure (Fin n → Adeles F) := Measure.addHaar
  obtain ⟨B,hB,h⟩ := short_vector (adelicVector (F := F) k n) (vector_compact_cover k n) μ
  refine ⟨B,hB,fun T hT => h T.toAddEquiv.toAddMonoidHom ⟨T.continuous.measurable,?_⟩⟩
  have e := addEquivAddHaarChar_smul_map μ T
  rw [hT,one_smul] at e
  exact e

end
end GRNormalization
end

section
namespace GRNormalization
open scoped NNReal
open Matrix

/-- A change of sign on one row conjugates a transvection to its inverse,
including in characteristic two. -/
theorem trans_char {K : Type} [Field K] {n : ℕ}
    (φ : Matrix.GeneralLinearGroup (Fin n) K →* ℝ≥0)
    (t : Matrix.TransvectionStruct (Fin n) K)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : g.val = t.toMatrix) : φ g = 1 := by
  let d : Fin n → K := fun i => if i = t.i then -1 else 1
  have hd : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i = t.i <;> simp [d,hi]
    · simp [h]
  let D : Matrix.GeneralLinearGroup (Fin n) K := ⟨diagonal d,diagonal d,hd,hd⟩
  have hD : D*D = 1 := Units.ext hd
  have key : diagonal d * Matrix.single t.i t.j t.c * diagonal d =
      Matrix.single t.i t.j (-t.c) := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases hi : i = t.i
    · subst i
      by_cases hj : j = t.j
      · subst j
        simp [d,t.hij.symm]
      · simp [Ne.symm hj]
    · simp [Ne.symm hi]
  have hc : D*g*D*g = 1 := by
    apply Units.ext
    change (diagonal d * g.val * diagonal d) * g.val = 1
    rw [hg,TransvectionStruct.toMatrix]
    have aux : diagonal d * transvection t.i t.j t.c * diagonal d =
        transvection t.i t.j (-t.c) := by
      rw [transvection,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hd,key]
      rfl
    rw [aux, transvection_mul_transvection_same _ _ t.hij, neg_add_cancel, transvection_zero]
  have hp := congrArg φ hc
  have hu := congrArg φ hD
  rw [map_mul,map_one] at hu
  rw [map_mul,map_mul,map_mul,map_one,mul_right_comm (φ D) (φ g),hu,one_mul] at hp
  exact (pow_eq_one_iff_of_nonneg (show 0 ≤ φ g from zero_le) (by decide : (2 : ℕ) ≠ 0)).mp
    (by rw [sq]; exact hp)

end GRNormalization
end

section
namespace GRNormalization
open scoped NNReal
open Matrix

/-- The product of all cyclic shifts of a diagonal matrix is scalar.
    We take the product in the commutative group of diagonal entries. -/
theorem diag_char {K : Type} [Field K] {n : ℕ}
    (φ : Matrix.GeneralLinearGroup (Fin n) K →* ℝ≥0)
    (D : Fin n → K) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hg : g.val = Matrix.diagonal D) :
    φ g ^ n = φ (Matrix.GeneralLinearGroup.scalar (Fin n) (Matrix.GeneralLinearGroup.det g)) := by
  classical
  by_cases hn : n = 0
  · subst n
    have hs : Matrix.GeneralLinearGroup.scalar (Fin 0) (Matrix.GeneralLinearGroup.det g) = 1 := by
      apply Units.ext
      ext i
      exact Fin.elim0 i
    rw [hs, map_one, pow_zero]
  let _ : NeZero n := ⟨hn⟩
  have hd : IsUnit D := Matrix.isUnit_diagonal.mp (hg ▸ g.isUnit)
  let δ := Units.map (Matrix.diagonalRingHom (Fin n) K).toMonoidHom
  let r (σ : Equiv.Perm (Fin n)) : (Fin n → K)ˣ :=
    ⟨D ∘ σ, hd.unit.inv ∘ σ,
      funext fun i => congrFun hd.unit.val_inv (σ i),
      funext fun i => congrFun hd.unit.inv_val (σ i)⟩
  have rot (σ : Equiv.Perm (Fin n)) : φ (δ (r σ)) = φ g := by
    let P : Matrix.GeneralLinearGroup (Fin n) K :=
      ⟨σ.permMatrix K, (σ⁻¹).permMatrix K,
        by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
        by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
    have inter : δ (r σ) * P = P * g := by
      apply Units.ext
      change Matrix.diagonal (D ∘ σ) * σ.permMatrix K = σ.permMatrix K * g.val
      rw [hg]
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : σ i = j
      · subst j
        exact mul_comm _ _
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hij]
    have e := congrArg φ inter
    rw [map_mul, map_mul, mul_comm (φ P)] at e
    exact mul_right_cancel₀ ((Group.isUnit P).map φ).ne_zero e
  have prod : δ (∏ j : Fin n, r (Equiv.addRight j)) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (Matrix.GeneralLinearGroup.det g) := by
    apply Units.ext
    change Matrix.diagonal (↑(∏ j : Fin n, r (Equiv.addRight j)) : Fin n → K) =
      Matrix.diagonal (fun _ => g.val.det)
    rw [hg, Matrix.det_diagonal, Units.coe_prod]
    apply congrArg Matrix.diagonal
    funext i
    rw [Finset.prod_apply]
    exact Equiv.prod_comp (Equiv.addLeft i) D
  rw [← prod]
  change φ g ^ n = (φ.comp δ) (∏ j : Fin n, r (Equiv.addRight j))
  rw [map_prod]
  simp only [MonoidHom.comp_apply, rot, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The scalar determinant identity for positive characters on GL. -/
namespace GRNormalization
open Matrix
open scoped NNReal
variable {K : Type} [Field K] {n : ℕ}

theorem general_char (φ : Matrix.GeneralLinearGroup (Fin n) K →* ℝ≥0)
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    φ g ^ n = φ (Matrix.GeneralLinearGroup.scalar (Fin n) (Matrix.GeneralLinearGroup.det g)) := by
  let D := (Matrix.GeneralLinearGroup.scalar (Fin n) (R := K)).comp
    (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ)
  let P (X : Matrix (Fin n) (Fin n) K) :=
    ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g.val = X → φ g ^ n = φ (D g)
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val
    (Matrix.GeneralLinearGroup.det_ne_zero g) _ _ _ g rfl
  · exact fun d _ x h => diag_char φ d x h
  · intro t x hx
    have hd : Matrix.GeneralLinearGroup.det x = 1 := by
      apply Units.ext
      change x.val.det = 1
      rw [hx]
      simp
    unfold D
    rw [trans_char φ t x hx,one_pow,MonoidHom.comp_apply,hd,map_one,map_one]
  · intro A B hA hB pA pB x hx
    let a := Matrix.GeneralLinearGroup.mkOfDetNeZero A hA
    let b := Matrix.GeneralLinearGroup.mkOfDetNeZero B hB
    have he : x = a*b := Units.ext hx
    rw [he,map_mul,mul_pow,pA a rfl,pB b rfl,map_mul D,map_mul]

theorem det_one_char (φ : Matrix.GeneralLinearGroup (Fin n) K →* ℝ≥0) (hn : 0 < n)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : Matrix.GeneralLinearGroup.det g = 1) :
    φ g = 1 := by
  have h := general_char φ g
  rw [hg,map_one,map_one] at h
  exact (pow_left_inj₀ zero_le zero_le hn.ne').mp (h.trans (one_pow n).symm)


open MeasureTheory
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]

noncomputable def actionChar {G : Type} [Group G] (T : G → (A ≃ₜ+ A))
    (h1 : T 1 = ContinuousAddEquiv.refl A)
    (hmul : ∀ g h, T (g*h) = (T h).trans (T g)) : G →* ℝ≥0 where
  toFun g := addEquivAddHaarChar (T g)
  map_one' := by rw [h1,addEquivAddHaarChar_refl]
  map_mul' g h := by rw [hmul,addEquivAddHaarChar_trans,mul_comm]

theorem volume_det_one (T : Matrix.GeneralLinearGroup (Fin n) K → (A ≃ₜ+ A))
    (h1 : T 1 = ContinuousAddEquiv.refl A)
    (hmul : ∀ g h, T (g*h) = (T h).trans (T g))
    (hn : 0 < n) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hg : Matrix.GeneralLinearGroup.det g = 1) :
    addEquivAddHaarChar (T g) = 1 :=
  det_one_char (actionChar T h1 hmul) hn g hg

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Normalize additive Haar measure on the given compact open set. -/
namespace GRNormalization
open MeasureTheory TopologicalSpace Set
open scoped NNReal ENNReal Pointwise

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]

theorem char_tiles (T : A ≃ₜ+ A) {K : Set A} (hc : IsCompact K) (ho : IsOpen K)
    (hn : K.Nonempty) {ι : Type} [Fintype ι] (a : ι → A)
    (hd : Pairwise (fun i j => Disjoint (a i +ᵥ (T '' K)) (a j +ᵥ (T '' K))))
    (he : (⋃ i, a i +ᵥ (T '' K)) = K) :
    (Fintype.card ι : ℝ≥0) * addEquivAddHaarChar T = 1 := by
  let B : PositiveCompacts A := ⟨⟨K, hc⟩, by simpa only [ho.interior_eq] using hn⟩
  let μ : Measure A := Measure.addHaarMeasure B
  have hK : μ K = 1 := Measure.addHaarMeasure_self
  have hs : (addEquivAddHaarChar T : ℝ≥0∞) = μ (T '' K) := by
    have hh := addEquivAddHaarChar_smul_preimage μ (X := T '' K) T
    rwa [Set.preimage_image_eq _ T.injective, hK, ENNReal.smul_def, smul_eq_mul, mul_one] at hh
  have hm (i : ι) : MeasurableSet (a i +ᵥ (T '' K)) :=
    ((hc.image T.continuous).vadd (a i)).measurableSet
  have eq : (Fintype.card ι : ℝ≥0∞) * (addEquivAddHaarChar T : ℝ≥0∞) = 1 := by
    calc
      _ = ∑ _i : ι, μ (T '' K) := by simp [hs]
      _ = ∑' i, μ (a i +ᵥ (T '' K)) := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun i _ => (measure_vadd μ (a i) (T '' K)).symm
      _ = μ (⋃ i, a i +ᵥ (T '' K)) := (measure_iUnion hd hm).symm
      _ = 1 := by rw [he, hK]
  exact_mod_cast eq

theorem char_stable (T : A ≃ₜ+ A) {K : Set A} (hc : IsCompact K) (ho : IsOpen K)
    (hn : K.Nonempty) (he : T '' K = K) : addEquivAddHaarChar T = 1 := by
  have h := char_tiles T hc ho hn (fun _ : Unit => (0 : A))
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (by
      simp only [he, zero_vadd]
      exact Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.Subset.rfl)
        (Set.subset_iUnion (fun _ : Unit => K) ()))
  simpa using h

theorem char_stable_subgroup (T : A ≃ₜ+ A) (K : AddSubgroup A)
    (hc : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (he : ∀ x : A, T x ∈ K ↔ x ∈ K) : addEquivAddHaarChar T = 1 := by
  apply char_stable T hc ho ⟨0, K.zero_mem⟩
  ext x
  obtain ⟨y, rfl⟩ := T.surjective x
  rw [T.injective.mem_set_image]
  exact (he y).symm

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   The completion has the same residue classes as the original place.
   Approximate to one uniformizer, using the density argument from
   GRNormalization.local_approx_integral in AddCompactGR. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan IsLocalRing

variable {F : Type} [Field F] (v : Place F) (o : C3.NormalizedOrders F)
  (π : (LocalField v)ˣ) (hπ : (o.ord v π).toAdd = 1)

include o hπ in
theorem div_integral_iff (x : LocalField v) :
    x / π.val ∈ LocalIntegers v ↔ Valued.v x < 1 := by
  by_cases h : x = 0
  · simp [h]
  let u := Units.mk0 x h
  have hi := o.integral v u⁻¹
  rw [map_inv] at hi
  change 0 ≤ -(o.ord v u).toAdd ↔ Valued.v ((u⁻¹).val) ≤ 1 at hi
  rw [neg_nonneg, Units.val_inv_eq_inv_val, map_inv₀,
    inv_le_one₀ (Valued.v.pos_iff.mpr u.ne_zero)] at hi
  have hd := o.integral v (u * π⁻¹)
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hd
  change 0 ≤ (o.ord v u).toAdd + -(o.ord v π).toAdd ↔ x * π.val⁻¹ ∈ LocalIntegers v at hd
  rw [div_eq_mul_inv, ← hd, hπ]
  change _ ↔ Valued.v u.val < 1
  rw [lt_iff_not_ge, ← hi]
  omega

include o hπ in
theorem same_residue_iff (a b : v.val) :
    (embedLocal v a.val - embedLocal v b.val) / π.val ∈ LocalIntegers v ↔
      residue v.val a = residue v.val b := by
  rw [div_integral_iff v o π hπ, ← map_sub, localValue,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.val.valuation_lt_one_iff]
  rfl

include o hπ in
theorem residue_tiles :
    ∃ a : IsLocalRing.ResidueField v.val → LocalField v,
      (∀ i, a i ∈ LocalIntegers v) ∧
      ∀ x ∈ LocalIntegers v, ∃! i, ∃ y ∈ LocalIntegers v, x = a i + π.val * y := by
  choose r hr using (residue_surjective (R := v.val))
  let a := fun i => embedLocal v (r i).val
  have hd : DenseRange (embedLocal v) := by
    exact UniformSpace.Completion.denseRange_coe.comp
      (WithVal.equiv v.val.valuation).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  refine ⟨a, ?_, ?_⟩
  · intro i
    change Valued.v (embedLocal v (r i).val) ≤ 1
    rw [localValue, v.val.valuation_le_one_iff]
    exact (r i).property
  intro x hx
  have ho : IsOpen {z : LocalField v | (x-z)/π.val ∈ LocalIntegers v} :=
    ((localOpen F).out v).preimage ((continuous_const.sub continuous_id).div_const _)
  obtain ⟨b,hb⟩ := hd.exists_mem_open ho ⟨x, by simp⟩
  change (x - embedLocal v b) / π.val ∈ LocalIntegers v at hb
  have hnear : x - embedLocal v b ∈ LocalIntegers v :=
    ((div_integral_iff v o π hπ _).mp hb).le
  have hbi : b ∈ v.val := by
    rw [← v.val.valuation_le_one_iff, ← localValue]
    change embedLocal v b ∈ LocalIntegers v
    exact sub_sub_cancel x (embedLocal v b) ▸ sub_mem hx hnear
  let u : v.val := ⟨b,hbi⟩
  let i := residue v.val u
  have hi : (embedLocal v b - a i) / π.val ∈ LocalIntegers v :=
    (same_residue_iff v o π hπ u (r i)).mpr (hr i).symm
  refine ⟨i, ⟨(x-a i)/π.val, ?_, ?_⟩, ?_⟩
  · have h := add_mem hb hi
    rwa [← add_div, sub_add_sub_cancel] at h
  · rw [mul_div_cancel₀ _ π.ne_zero, add_sub_cancel]
  · rintro j ⟨y,hy,he⟩
    have hs : (embedLocal v b - a j)/π.val ∈ LocalIntegers v := by
      have hy' : (x-a j)/π.val ∈ LocalIntegers v := by
        rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ π.ne_zero]
        exact hy
      have h := sub_mem hy' hb
      rwa [← sub_div, sub_sub_sub_cancel_left] at h
    have hu := (same_residue_iff v o π hπ u (r j)).mp hs
    exact (hr j).symm.trans hu.symm

open scoped Pointwise

include o hπ in
theorem residue_tiles_sets (T : LocalField v → LocalField v)
    (hT : ∀ x, T x = π.val * x) :
    let K := (LocalIntegers v : Set (LocalField v))
    ∃ a : IsLocalRing.ResidueField v.val → LocalField v,
      Pairwise (fun i j => Disjoint (a i +ᵥ (T '' K)) (a j +ᵥ (T '' K))) ∧
      (⋃ i, a i +ᵥ (T '' K)) = K := by
  intro K
  obtain ⟨a,ha,hcover⟩ := residue_tiles v o π hπ
  have hu := (o.integral v π).mp (by rw [hπ]; decide)
  have tile (i : ResidueField v.val) (x : LocalField v) :
      x ∈ a i +ᵥ (T '' K) ↔ ∃ y ∈ LocalIntegers v, x = a i + π.val * y := by
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,congrArg (a i + ·) (hT y)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨T y,⟨y,hy,rfl⟩,congrArg (a i + ·) (hT y)⟩
  have mem (i : ResidueField v.val) {x : LocalField v}
      (h : x ∈ a i +ᵥ (T '' K)) : x ∈ LocalIntegers v := by
    obtain ⟨y,hy,rfl⟩ := (tile i x).mp h
    exact add_mem (ha i) (mul_mem hu hy)
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      hij ((hcover x (mem i hi)).unique ((tile i x).mp hi) ((tile j x).mp hj))
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact mem i hi
    · intro hx
      obtain ⟨i,hi,_⟩ := hcover x hx
      exact ⟨i,(tile i x).mpr hi⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A single local residue tiling lifts to the integral adelic vectors. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MeasureTheory
open scoped Pointwise NNReal

variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

theorem char_coordinate (v : Place F) (i : Fin n) (π : (LocalField v)ˣ)
    (hπ : π.val ∈ LocalIntegers v)
    (T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F))
    (ht : ∀ x, T x i v = π.val * x i v)
    (ha : ∀ x j w, j ≠ i ∨ w ≠ v → T x j w = x j w)
    {ι : Type} [Fintype ι] (a : ι → LocalField v)
    (hrep : ∀ l, a l ∈ LocalIntegers v)
    (htile : ∀ z ∈ LocalIntegers v, ∃! l, ∃ y ∈ LocalIntegers v, z = a l + π.val * y) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    (Fintype.card ι : ℝ≥0) * addEquivAddHaarChar T = 1 := by
  classical
  let _ := vector_locallyCompact (F := F) k n
  let _ : MeasurableSpace (Fin n → Adeles F) := borel _
  let _ : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
  let K := {x : Fin n → Adeles F | ∀ j, x j ∈ integralAdeles F}
  have hK : IsCompact K :=
    isCompact_pi_infinite (s := fun _ : Fin n => (integralAdeles F : Set (Adeles F)))
      (fun _ => integral_adelic_compact k)
  have hO : IsOpen (integralAdeles F : Set (Adeles F)) :=
    RestrictedProduct.isOpen_forall_mem (R := LocalField)
      (A := fun w : Place F => (LocalIntegers w : Set (LocalField w))) (localOpen F).out
  have ho : IsOpen K := by
    simp only [K, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => hO.preimage (continuous_apply j)
  let b (l : ι) : Fin n → Adeles F := Pi.single i (singleLocal v (a l))
  have hb (l : ι) : b l i v = a l := by simp [b]
  have he (l : ι) (x : Fin n → Adeles F) (j : Fin n) (w : Place F)
      (h : j ≠ i ∨ w ≠ v) : (b l + T x) j w = x j w := by
    change b l j w + T x j w = x j w
    rw [ha x j w h, add_eq_right]
    by_cases hj : j = i
    · subst j
      have hne : w ≠ v := h.resolve_left (not_not.mpr rfl)
      simp [b, singleLocal_other v _ hne]
    · simp [b, Pi.single_eq_of_ne hj]
  have tile (l : ι) (x : Fin n → Adeles F) :
      x ∈ b l +ᵥ (T '' K) ↔ x ∈ K ∧
        ∃ y ∈ LocalIntegers v, x i v = a l + π.val * y := by
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      change (b l + T u) ∈ K ∧ ∃ y ∈ LocalIntegers v, b l i v + T u i v = a l + π.val * y
      refine ⟨?_, u i v, hu i v, by rw [hb, ht]⟩
      intro j w
      change (b l + T u) j w ∈ LocalIntegers w
      by_cases h : j ≠ i ∨ w ≠ v
      · rw [he l u j w h]
        exact hu j w
      · push Not at h
        obtain ⟨rfl, rfl⟩ := h
        change b l j w + T u j w ∈ _
        rw [hb, ht]
        exact add_mem (hrep l) (mul_mem hπ (hu j w))
    · rintro ⟨hx, y, hy, hyx⟩
      obtain ⟨u, hu⟩ := T.surjective (x - b l)
      have e : b l + T u = x := by rw [hu, add_sub_cancel]
      refine ⟨T u, ⟨u, ?_, rfl⟩, e⟩
      intro j w
      change u j w ∈ LocalIntegers w
      by_cases h : j ≠ i ∨ w ≠ v
      · rw [← he l u j w h, e]
        exact hx j w
      · have hu' := congrArg (fun t : Fin n → Adeles F => t i v) e
        change b l i v + T u i v = x i v at hu'
        rw [hb, ht, hyx] at hu'
        have e' : u i v = y := mul_left_cancel₀ π.ne_zero (add_left_cancel hu')
        push Not at h
        obtain ⟨rfl, rfl⟩ := h
        rwa [e']
  apply char_tiles T hK ho ⟨0, fun _ => (integralAdeles F).zero_mem⟩ b
  · intro l m hlm
    apply Set.disjoint_left.mpr
    intro x hl hm
    obtain ⟨hx, h₁⟩ := (tile l x).mp hl
    exact hlm ((htile _ (hx i v)).unique h₁ ((tile m x).mp hm).2)
  · ext x
    simp only [Set.mem_iUnion, tile]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨l, hl⟩ := (htile _ (hx i v)).exists
    exact ⟨l, hx, hl⟩

end GRNormalization
end

section
namespace GRNormalization
open Matrix ResearchSupport.Defs.Ramanujan.C3
open scoped NNReal
variable {K : Type} [Field K] {n : ℕ}

theorem char_from_order (hn : 0 < n) (φ : MatGroup n K →* ℝ≥0)
    (v : Kˣ →* Multiplicative ℤ)
    (units : ∀ u, v u = 1 → φ (GeneralLinearGroup.scalar (Fin n) u) = 1)
    (E : MatGroup n K) (hE : (v (GeneralLinearGroup.det E)).toAdd = 1)
    (g : MatGroup n K) :
    φ g = φ E ^ (v (GeneralLinearGroup.det g)).toAdd := by
  let e := (v (GeneralLinearGroup.det g)).toAdd
  have unit (x : MatGroup n K) (hx : v (GeneralLinearGroup.det x) = 1) : φ x = 1 := by
    apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
    rw [general_char,units _ hx,one_pow]
  have h : v (GeneralLinearGroup.det (g * E ^ (-e).toNat * (E ^ e.toNat)⁻¹)) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [map_mul,map_pow,map_inv, toAdd_mul, toAdd_pow, toAdd_inv, toAdd_one, hE]
    change e + _ + _ = 0
    simp only [nsmul_eq_mul,mul_one]
    omega
  have hh := unit _ h
  have ha : φ g * φ E ^ (-e).toNat = φ E ^ e.toNat := by
    calc
      _ = φ (g * E ^ (-e).toNat) := by rw [map_mul,map_pow]
      _ = φ ((g * E ^ (-e).toNat * (E ^ e.toNat)⁻¹) * E ^ e.toNat) := by rw [inv_mul_cancel_right]
      _ = _ := by rw [map_mul,hh,one_mul,map_pow]
  have hne : φ E ≠ 0 := (Group.isUnit E).map φ |>.ne_zero
  change φ g = φ E ^ e
  apply mul_right_cancel₀ (pow_ne_zero (-e).toNat hne)
  rw [ha,← zpow_natCast,← zpow_natCast,← zpow_add₀ hne]
  congr 1
  omega

theorem char_from_tile (hn : 0 < n) (φ : MatGroup n K →* ℝ≥0)
    (v : Kˣ →* Multiplicative ℤ)
    (units : ∀ u, v u = 1 → φ (GeneralLinearGroup.scalar (Fin n) u) = 1)
    (E : MatGroup n K) (hE : (v (GeneralLinearGroup.det E)).toAdd = 1)
    (Q : ℝ≥0) (tile : Q * φ E = 1) (g : MatGroup n K) :
    φ g = Q ^ (-(v (GeneralLinearGroup.det g)).toAdd) := by
  have hi : φ E = Q⁻¹ := eq_inv_of_mul_eq_one_right tile
  rw [char_from_order hn φ v units E hE,hi,powerInverse,powerNegative]

theorem normalize_product {ι : Type} (s : Finset ι) (d : ι → ℕ) (m : ι → ℤ)
    (q : ℝ≥0) (hq : q ≠ 0) (h : ∑ i ∈ s, (d i : ℤ) * m i = 0) :
    ∏ i ∈ s, (q ^ d i) ^ (-m i) = 1 := by
  have aux (t : Finset ι) : ∏ i ∈ t, (q ^ d i) ^ (-m i) =
      q ^ (-(∑ i ∈ t, (d i : ℤ) * m i)) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih,neg_add,zpow_add₀ hq,
        ← mul_neg, powerProduct, zpow_natCast]
  rw [aux s,h,neg_zero,zpow_zero]
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3 MeasureTheory Matrix
open scoped NNReal
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

set_option maxHeartbeats 1600000 in
theorem local_modulus (hn : 0 < n) (v : ResearchSupport.Defs.Ramanujan.Place F) (o : NormalizedOrders F)
    (T : MatGroup n (LocalField v) → (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F))
    (h1 : T 1 = ContinuousAddEquiv.refl _)
    (hmul : ∀ g h, T (g*h) = (T h).trans (T g))
    (hv : ∀ g x j, T g x j v = (g.val.mulVec (fun i => x i v)) j)
    (ho : ∀ g x j w, w ≠ v → T g x j w = x j w)
    (g : MatGroup n (LocalField v)) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    addEquivAddHaarChar (T g) =
      (Nat.card (IsLocalRing.ResidueField v.val) : ℝ≥0) ^
        (-(o.ord v (GeneralLinearGroup.det g)).toAdd) := by
  classical
  let _ := vector_locallyCompact (F := F) k n
  let _ : MeasurableSpace (Fin n → Adeles F) := borel _
  let _ : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
  let φ := actionChar T h1 hmul
  have units (u : (LocalField v)ˣ) (hu : o.ord v u = 1) :
      φ (GeneralLinearGroup.scalar (Fin n) u) = 1 := by
    let U := GeneralLinearGroup.scalar (Fin n) u
    let B := {x : Fin n → Adeles F | ∀ j, x j ∈ integralAdeles F}
    have hc : IsCompact B :=
      isCompact_pi_infinite (s := fun _ : Fin n => (integralAdeles F : Set (Adeles F)))
        (fun _ => integral_adelic_compact k)
    have hO : IsOpen (integralAdeles F : Set (Adeles F)) :=
      RestrictedProduct.isOpen_forall_mem (R := LocalField)
        (A := fun w : ResearchSupport.Defs.Ramanujan.Place F => (LocalIntegers w : Set (LocalField w))) (localOpen F).out
    have hb : IsOpen B := by
      change IsOpen {x : Fin n → Adeles F | ∀ j, x j ∈ integralAdeles F}
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => hO.preimage (continuous_apply j)
    apply char_stable (T U) hc hb ⟨0,fun j => (integralAdeles F).zero_mem⟩
    ext x
    obtain ⟨y,rfl⟩ := (T U).surjective x
    rw [(T U).injective.mem_set_image]
    apply forall_congr'
    intro j
    symm
    change (∀ w, T U y j w ∈ LocalIntegers w) ↔ (∀ w, y j w ∈ LocalIntegers w)
    apply forall_congr'
    intro w
    by_cases e : w = v
    · subst w
      rw [hv]
      change (diagonal (fun _ => u.val)).mulVec _ j ∈ LocalIntegers v ↔ _
      rw [mulVec_diagonal]
      have h1' := (o.integral v u).mp (by rw [hu];exact le_rfl)
      have h2' := (o.integral v u⁻¹).mp (by rw [map_inv,hu,inv_one];exact le_rfl)
      refine ⟨fun h => ?_,fun h => mul_mem h1' h⟩
      simpa only [← mul_assoc,Units.inv_mul,one_mul] using mul_mem h2' h
    · rw [ho _ _ _ _ e]
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨π,hπ⟩ := o.onto v (Multiplicative.ofAdd 1)
  have one : (o.ord v π).toAdd = 1 := congrArg Multiplicative.toAdd hπ
  let d : Fin n → LocalField v := fun j => if j = i then π.val else 1
  have hd : (diagonal d).det = π.val := by simp [det_diagonal,d]
  let E := GeneralLinearGroup.mkOfDetNeZero (diagonal d) (hd.trans_ne π.ne_zero)
  have hE : GeneralLinearGroup.det E = π := Units.ext hd
  refine char_from_tile hn φ (o.ord v) units E (by rw [hE];exact one) _ ?_ g
  let _ := C3.FrobWork.residue_finite F k v
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField v.val)
  obtain ⟨a,ha,ht⟩ := residue_tiles v o π one
  rw [Nat.card_eq_fintype_card]
  apply char_coordinate k v i π ((o.integral v π).mp (by rw [one];omega)) (T E) _ _ a ha ht
  · intro x
    rw [hv]
    change (diagonal d).mulVec _ i = _
    rw [mulVec_diagonal]
    simp [d]
  · intro x j w hj
    by_cases h : w = v
    · subst w
      rw [hv]
      change (diagonal d).mulVec _ j = _
      rw [mulVec_diagonal]
      simp [d,hj.resolve_right (not_not.mpr rfl)]
    · exact ho _ _ _ _ h
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Integral adelic vectors form a compact open set. Preserving integrality
at all places therefore implies trivial additive Haar modulus. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MeasureTheory

variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

theorem integral_modulus (T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F))
    (h : ∀ (v : Place F) x, (∀ j, T x j v ∈ LocalIntegers v) ↔
                           ∀ j, x j v ∈ LocalIntegers v) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    addEquivAddHaarChar T = 1 := by
  let _ := vector_locallyCompact (F := F) k n
  let _ : MeasurableSpace (Fin n → Adeles F) := borel _
  let _ : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
  let K := {x : Fin n → Adeles F | ∀ j, x j ∈ integralAdeles F}
  have hc : IsCompact K :=
    isCompact_pi_infinite (s := fun _ : Fin n => (integralAdeles F : Set (Adeles F)))
      (fun _ => integral_adelic_compact k)
  have ho : IsOpen K := by
    have hi : IsOpen (integralAdeles F : Set (Adeles F)) :=
      RestrictedProduct.isOpen_forall_mem (R := LocalField)
        (A := fun v : Place F => (LocalIntegers v : Set (LocalField v))) (localOpen F).out
    simp only [K, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => hi.preimage (continuous_apply j)
  apply char_stable T hc ho ⟨0, fun _ => (integralAdeles F).zero_mem⟩
  ext x
  obtain ⟨y, rfl⟩ := T.surjective x
  rw [T.injective.mem_set_image]
  exact ⟨fun hy j v => (h v y).mpr (fun i => hy i v) j,
    fun ht j v => (h v y).mp (fun i => ht i v) j⟩

theorem integral_mulVec_iff {L : Type} [Field L] (O : ValuationSubring L)
    (g : C3.MatGroup n L) (hg : g ∈ C3.integralGL O n) (x : Fin n → L) :
    (∀ j, g.val.mulVec x j ∈ O) ↔ ∀ j, x j ∈ O := by
  have act (m : Matrix (Fin n) (Fin n) L) (hm : ∀ i j, m i j ∈ O)
      (z : Fin n → L) (hz : ∀ j, z j ∈ O) (i : Fin n) : m.mulVec z i ∈ O := by
    change (∑ j, m i j * z j) ∈ O
    exact O.sum_mem (fun j _ => mul_mem (hm i j) (hz j))
  refine ⟨fun hy => ?_, fun hx => act g.val hg.1 x hx⟩
  have he := act (g⁻¹).val hg.2 _ hy
  have hi : (g⁻¹).val * g.val = 1 := g.inv_val
  simpa only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] using he

theorem integral_matrix_modulus (g : ∀ v : Place F, C3.MatGroup n (LocalField v))
    (hg : ∀ v, g v ∈ C3.integralGL (LocalIntegers v) n)
    (T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F))
    (ht : ∀ v x j, T x j v = (g v).val.mulVec (fun i => x i v) j) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    addEquivAddHaarChar T = 1 := by
  apply integral_modulus k T
  intro v x
  simp only [ht v]
  exact integral_mulVec_iff _ _ (hg v) _

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   Realize a one-place action by one matrix over the adele ring. Its
   entries are those of the identity plus an adelic correction at v. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
noncomputable section

variable {F : Type} [Field F] (n : ℕ) (v : Place F)

private def placeMat (g : C3.MatGroup n (LocalField v)) :
    Matrix (Fin n) (Fin n) (Adeles F) := by
  classical
  exact Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) (Adeles F)) i j +
    singleLocal v (g.val i j - (1 : Matrix (Fin n) (Fin n) (LocalField v)) i j)

private def readPlace (w : Place F) : Adeles F →+* LocalField w :=
  RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField w

private theorem placeMat_at (g : C3.MatGroup n (LocalField v)) :
    (placeMat n v g).map (readPlace v) = g.val := by
  classical
  ext i j
  simp only [placeMat, Matrix.map_apply, of_apply, map_add, Matrix.one_apply,
    apply_ite (readPlace v), map_zero, map_one]
  change _ + (singleLocal v _ v) = _
  rw [singleLocal_at]
  exact add_sub_cancel _ _

private theorem placeMat_off (g : C3.MatGroup n (LocalField v))
    (w : Place F) (h : w ≠ v) : (placeMat n v g).map (readPlace w) = 1 := by
  classical
  ext i j
  simp only [placeMat, Matrix.map_apply, of_apply, map_add, Matrix.one_apply,
    apply_ite (readPlace w), map_zero, map_one]
  change _ + (singleLocal v _ w) = _
  rw [singleLocal_other v _ h, add_zero]

private def placeApply (g : C3.MatGroup n (LocalField v)) (x : Fin n → Adeles F) :=
  (placeMat n v g).mulVec x

private theorem place_at (g : C3.MatGroup n (LocalField v)) (x : Fin n → Adeles F)
    (j : Fin n) : placeApply n v g x j v = g.val.mulVec (fun i => x i v) j := by
  change readPlace v ((placeMat n v g).mulVec x j) = _
  rw [RingHom.map_mulVec, placeMat_at]
  rfl

private theorem place_off (g : C3.MatGroup n (LocalField v)) (x : Fin n → Adeles F)
    (j : Fin n) (w : Place F) (hw : w ≠ v) : placeApply n v g x j w = x j w := by
  change readPlace w ((placeMat n v g).mulVec x j) = _
  rw [RingHom.map_mulVec, placeMat_off n v g w hw, one_mulVec]
  rfl

private theorem place_one (x : Fin n → Adeles F) : placeApply n v 1 x = x := by
  funext j
  apply RestrictedProduct.ext
  intro w
  rcases eq_or_ne w v with rfl|hw
  · rw [place_at, Units.val_one, one_mulVec]
  · exact place_off n v _ _ _ _ hw

private theorem place_mul (g h : C3.MatGroup n (LocalField v)) (x : Fin n → Adeles F) :
    placeApply n v (g*h) x = placeApply n v g (placeApply n v h x) := by
  funext j
  apply RestrictedProduct.ext
  intro w
  rcases eq_or_ne w v with rfl|hw
  · simp only [place_at, Units.val_mul, mulVec_mulVec]
  · rw [place_off n v _ _ _ _ hw, place_off n v _ _ _ _ hw, place_off n v _ _ _ _ hw]

private theorem place_continuous (g : C3.MatGroup n (LocalField v)) :
    Continuous (placeApply n v g) :=
  (continuous_const (y := placeMat n v g)).matrix_mulVec continuous_id

def placeAction (g : C3.MatGroup n (LocalField v)) :
    (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F) where
  toFun := placeApply n v g
  invFun := placeApply n v g⁻¹
  left_inv x := by rw [← place_mul, inv_mul_cancel, place_one]
  right_inv x := by rw [← place_mul, mul_inv_cancel, place_one]
  map_add' x y := mulVec_add _ x y
  continuous_toFun := place_continuous n v g
  continuous_invFun := place_continuous n v g⁻¹

theorem placeAction_one : placeAction n v 1 = ContinuousAddEquiv.refl _ :=
  ContinuousAddEquiv.ext (place_one n v)

theorem placeAction_mul (g h : C3.MatGroup n (LocalField v)) :
    placeAction n v (g*h) = (placeAction n v h).trans (placeAction n v g) :=
  ContinuousAddEquiv.ext (place_mul n v g h)

theorem placeAction_at (g : C3.MatGroup n (LocalField v)) (x : Fin n → Adeles F) (j : Fin n) :
    placeAction n v g x j v = (g.val.mulVec (fun i => x i v)) j :=
  place_at n v g x j

theorem placeAction_off (g : C3.MatGroup n (LocalField v)) (x : Fin n → Adeles F)
    (j : Fin n) (w : Place F) (h : w ≠ v) :
    placeAction n v g x j w = x j w :=
  place_off n v g x j w h

end
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MeasureTheory Matrix
open scoped NNReal
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

theorem adelic_modulus (hn : 0 < n) (o : C3.NormalizedOrders F)
    (g : ∀ v : Place F, C3.MatGroup n (LocalField v))
    (s : Finset (Place F)) (T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F))
    (hs : ∀ v ∈ s, ∀ x j, T x j v = (g v).val.mulVec (fun i => x i v) j)
    (ho : ∀ v ∉ s, ∀ x, (∀ j, T x j v ∈ LocalIntegers v) ↔ ∀ j, x j v ∈ LocalIntegers v) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    addEquivAddHaarChar T = ∏ v ∈ s, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ≥0) ^
      (-(o.ord v (GeneralLinearGroup.det (g v))).toAdd) := by
  classical
  let _ := vector_locallyCompact (F := F) k n
  let _ : MeasurableSpace (Fin n → Adeles F) := borel _
  let _ : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
  induction s using Finset.induction_on generalizing T with
  | empty =>
    rw [Finset.prod_empty]
    exact integral_modulus k T (fun v => ho v (Finset.notMem_empty _))
  | @insert v s hv ih =>
    let U := placeAction n v (g v)
    let W := U.symm.trans T
    have out (x) (j) (w) (e : w ≠ v) : U.symm x j w = x j w := by
      have t := placeAction_off n v (g v) (U.symm x) j w e
      change U (U.symm x) j w = _ at t
      rw [U.apply_symm_apply] at t
      exact t.symm
    have hw (w) (h : w ∈ s) (x) (j) : W x j w = (g w).val.mulVec (fun i => x i w) j := by
      have ne : w ≠ v := by rintro rfl;exact hv h
      change T (U.symm x) j w = _
      rw [hs w (Finset.mem_insert_of_mem h)]
      simp_rw [out x _ w ne]
    have hi (w) (h : w ∉ s) (x) :
        (∀ j, W x j w ∈ LocalIntegers w) ↔ ∀ j, x j w ∈ LocalIntegers w := by
      by_cases e : w = v
      · subst w
        have eq (j) : W x j v = x j v := by
          change T (U.symm x) j v = _
          rw [hs v (Finset.mem_insert_self _ _), ← placeAction_at n v (g v)]
          exact congrArg (fun z : Fin n → Adeles F => z j v) (U.apply_symm_apply x)
        simp_rw [eq]
      · change (∀ j, T (U.symm x) j w ∈ LocalIntegers w) ↔ _
        rw [ho w (by simp [e,h])]
        simp_rw [out x _ w e]
    have et : T = U.trans W := by
      apply ContinuousAddEquiv.ext
      intro x
      change T x = T (U.symm (U x))
      rw [U.symm_apply_apply]
    rw [Finset.prod_insert hv,et,addEquivAddHaarChar_trans,ih W hw hi]
    congr 1
    exact local_modulus k hn v o (placeAction n v) (placeAction_one n v)
      (placeAction_mul n v) (placeAction_at n v) (placeAction_off n v) (g v)

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   Placewise integral matrices and their inverses give mutually inverse
   continuous actions on a finite product of the additive adeles. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix Filter
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

private def familyMatrix (g : ∀ v : Place F, C3.MatGroup n (LocalField v))
    (hg : ∀ᶠ v in cofinite, g v ∈ C3.integralGL (LocalIntegers v) n) :
    Matrix (Fin n) (Fin n) (Adeles F) :=
  Matrix.of fun i j => ⟨fun v => (g v).val i j, hg.mono fun _ h => h.1 i j⟩

private theorem family_eval (g : ∀ v : Place F, C3.MatGroup n (LocalField v))
    (hg : ∀ᶠ v in cofinite, g v ∈ C3.integralGL (LocalIntegers v) n)
    (v : Place F) (x : Fin n → Adeles F) (j : Fin n) :
    (familyMatrix g hg).mulVec x j v = (g v).val.mulVec (fun i => x i v) j := by
  let r : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  change r ((familyMatrix g hg).mulVec x j) = _
  rw [RingHom.map_mulVec]
  rfl

private theorem family_continuous (M : Matrix (Fin n) (Fin n) (Adeles F)) :
    Continuous (fun x => M.mulVec x) :=
  (continuous_const (y := M)).matrix_mulVec continuous_id

theorem adele_action (g : ∀ v : Place F, C3.MatGroup n (LocalField v))
    (hg : ∀ᶠ v in Filter.cofinite, g v ∈ C3.integralGL (LocalIntegers v) n) :
    ∃ T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F),
      ∀ v x j, T x j v = (g v).val.mulVec (fun i => x i v) j := by
  let u := fun v => (g v)⁻¹
  have hu : ∀ᶠ v in cofinite, u v ∈ C3.integralGL (LocalIntegers v) n :=
    hg.mono fun v h => (C3.integralGL (LocalIntegers v) n).inv_mem h
  let M := familyMatrix g hg
  let N := familyMatrix u hu
  let T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F) :=
    { toFun := fun x => M.mulVec x
      invFun := fun x => N.mulVec x
      left_inv := by
        intro x
        funext j
        apply RestrictedProduct.ext
        intro v
        simp only [N, M, family_eval]
        simp only [u, mulVec_mulVec, Units.inv_mul, one_mulVec]
      right_inv := by
        intro x
        funext j
        apply RestrictedProduct.ext
        intro v
        simp only [N, M, family_eval]
        simp only [u, mulVec_mulVec, Units.mul_inv, one_mulVec]
      map_add' := fun x y => mulVec_add M x y
      continuous_toFun := family_continuous M
      continuous_invFun := family_continuous N }
  exact ⟨T, family_eval g hg⟩

end
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

theorem det_order_zero {F : Type} [Field F] {n : ℕ} (o : C3.NormalizedOrders F)
    (v : Place F) (g : C3.MatGroup n (LocalField v))
    (hg : g ∈ C3.integralGL (LocalIntegers v) n) :
    (o.ord v (Matrix.GeneralLinearGroup.det g)).toAdd = 0 := by
  have nonneg (x : C3.MatGroup n (LocalField v))
      (hx : ∀ i j, x.val i j ∈ LocalIntegers v) :
      0 ≤ (o.ord v (Matrix.GeneralLinearGroup.det x)).toAdd := by
    apply (o.integral v _).mpr
    let M : Matrix (Fin n) (Fin n) (LocalIntegers v) :=
      Matrix.of fun i j => ⟨x.val i j, hx i j⟩
    have he : (LocalIntegers v).subtype.mapMatrix M = x.val := rfl
    change x.val.det ∈ LocalIntegers v
    rw [← he, ← RingHom.map_det]
    exact M.det.property
  have hi := nonneg g⁻¹ hg.2
  rw [map_inv, map_inv] at hi
  change 0 ≤ -(o.ord v (Matrix.GeneralLinearGroup.det g)).toAdd at hi
  exact le_antisymm (neg_nonneg.mp hi) (nonneg g hg.1)

end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MeasureTheory Matrix Filter
open scoped NNReal
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

theorem residue_card (v : Place F) :
    Nat.card (IsLocalRing.ResidueField v.val) = Nat.card k ^ C3.placeDegree k v := by
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let w := curvePlaces (F := F) k v
  let _ : Finite w.ResidueField := C3.FrobWork.residue_finite F k v
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite w.ResidueField
  change Nat.card w.ResidueField = Nat.card k ^ Nat.log (Nat.card k) (Nat.card w.ResidueField)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := k) (V := w.ResidueField),Nat.log_pow Fintype.one_lt_card]

theorem modulus_one (hn : 0 < n) (o : C3.NormalizedOrders F)
    (g : ∀ v : Place F, C3.MatGroup n (LocalField v))
    (hg : ∀ᶠ v in cofinite, g v ∈ C3.integralGL (LocalIntegers v) n)
    (hz : ∑ᶠ v, (C3.placeDegree k v : ℤ) * (o.ord v (GeneralLinearGroup.det (g v))).toAdd = 0)
    (T : (Fin n → Adeles F) ≃ₜ+ (Fin n → Adeles F))
    (ht : ∀ v x j, T x j v = (g v).val.mulVec (fun i => x i v) j) :
    letI := vector_locallyCompact (F := F) k n
    letI : MeasurableSpace (Fin n → Adeles F) := borel _
    letI : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
    addEquivAddHaarChar T = 1 := by
  classical
  let _ := vector_locallyCompact (F := F) k n
  let _ : MeasurableSpace (Fin n → Adeles F) := borel _
  let _ : BorelSpace (Fin n → Adeles F) := ⟨rfl⟩
  have hf : {v | g v ∉ C3.integralGL (LocalIntegers v) n}.Finite := hg
  let s := hf.toFinset
  have outside (v) (h : v ∉ s) : g v ∈ C3.integralGL (LocalIntegers v) n := by
    by_contra hn'
    exact h (hf.mem_toFinset.mpr hn')
  have eq := adelic_modulus k hn o g s T (fun v _ => ht v) (by
    intro v hv x
    simp only [ht]
    exact integral_mulVec_iff _ _ (outside v hv) _)
  let m (v : Place F) := (o.ord v (GeneralLinearGroup.det (g v))).toAdd
  have hs : ∑ v ∈ s, (C3.placeDegree k v : ℤ) * m v = 0 := by
    rw [← hz]
    symm
    apply finsum_eq_sum_of_support_subset
    intro v h
    by_contra hv
    exact h (by simp [det_order_zero o v _ (outside v hv)])
  have hpos : (Nat.card k : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := k)).ne'
  apply eq.trans
  simp only [residue_card k,Nat.cast_pow]
  exact normalize_product s (C3.placeDegree k) m (Nat.card k) hpos hs

theorem short_of_degree_zero (hn : 0 < n) (v₀ : Place F) :
    ∃ B : Set (Fin n → Adeles F), IsCompact B ∧
      ∀ (o : C3.NormalizedOrders F) (g : ∀ v : Place F, C3.MatGroup n (LocalField v)),
      (∀ᶠ v in cofinite, g v ∈ C3.integralGL (LocalIntegers v) n) →
      (∑ᶠ v, (C3.placeDegree k v : ℤ) * (o.ord v (GeneralLinearGroup.det (g v))).toAdd = 0) →
      ∃ r : Fin n → F, r ≠ 0 ∧ ∃ z ∈ B,
        ∀ v j, z j v = (g v).val.mulVec (fun i => embedLocal v (r i)) j := by
  obtain ⟨B,hB,h⟩ := uniform_adelic_short k hn v₀
  refine ⟨B,hB,fun o g hg hz => ?_⟩
  obtain ⟨T,ht⟩ := adele_action g hg
  obtain ⟨r,hr,hm⟩ := h T (modulus_one k hn o g hg hz T ht)
  exact ⟨r,hr,_,hm,fun v j => ht v _ j⟩
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The determinant is represented by the formal matrix of forward slots.
In particular, no inverse slot is needed for the polynomial. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

variable {F : Type} [Field F] {n : ℕ}

noncomputable def determinantCharacter (H : C3.GroupModel F n) :
    C3.RationalCharacter H where
  p := (Matrix.of fun i j : Fin n =>
    (MvPolynomial.X (true, i, j) : C3.Reg n F)).det
  χ K _ _ := Matrix.GeneralLinearGroup.det.comp (H.points K).subtype
  value K _ _ x := by
    let ev := MvPolynomial.eval₂Hom (algebraMap F K) (C3.entriesInv x.val)
    let M := Matrix.of fun i j : Fin n =>
      (MvPolynomial.X (true, i, j) : C3.Reg n F)
    have he : ev.mapMatrix M = x.val.val := by
      ext i j
      change ev (MvPolynomial.X (true, i, j)) = x.val.val i j
      unfold ev
      rw [MvPolynomial.eval₂Hom_X']
      rfl
    change x.val.val.det = ev M.det
    rw [RingHom.map_det, he]

theorem determinant_degree (H : C3.GroupModel F n) :
    (determinantCharacter H).p.totalDegree ≤ n := by
  dsimp only [determinantCharacter]
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  rw [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  simp [MvPolynomial.totalDegree_X]

theorem determinant_component (H : C3.GroupModel F n) (v : Place F) (x : H.localPoints v) :
    (determinantCharacter H).component v x = Matrix.GeneralLinearGroup.det x.val :=
  rfl

end GRNormalization
end

section
namespace GRNormalization

/-- A common finite family of operators propagates one short vector
to a basis, with a bound independent of the equivariant map. -/
theorem cyclic_basis {ι : Type} [Finite ι] {F V W : Type} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace W]
    (B : ι → Module.End F V) (U : ι → W → W) (hU : ∀ i, Continuous (U i))
    (hB : ∀ x : V, x ≠ 0 → Submodule.span F (Set.range fun i => B i x) = ⊤)
    (C : Set W) (hC : IsCompact C) :
    ∃ K : Set W, IsCompact K ∧ ∀ f : V → W, (∀ i x, f (B i x) = U i (f x)) →
      (∃ x ≠ 0, f x ∈ C) →
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V, ∀ i, f (b i) ∈ K := by
  classical
  refine ⟨⋃ i, U i '' C, isCompact_iUnion (fun i => hC.image (hU i)), ?_⟩
  rintro f hf ⟨x,hx,hfx⟩
  obtain ⟨κ,a,_,hspan,hli⟩ := exists_linearIndependent' F (fun i => B i x)
  have : Finite κ := hli.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (hspan.trans (hB x hx)).ge
  let e : κ ≃ Fin (Module.finrank F V) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b])
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, show b (e.symm i) = B (a (e.symm i)) x from
    Module.Basis.mk_apply _ _ _, hf]
  exact Set.mem_iUnion.mpr ⟨_, Set.mem_image_of_mem _ hfx⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Apply the uniform short-vector bound to the scalar one-dimensional
representation, then project its compact set onto the sole coordinate. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix Filter

theorem scalar_short {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v₀ : Place F) :
    ∃ S : Set (Adeles F), IsCompact S ∧
      ∀ (o : C3.NormalizedOrders F) (a : (Adeles F)ˣ),
        (∑ᶠ v, (C3.placeDegree k v : ℤ) *
          (o.ord v (Units.map (RestrictedProduct.evalRingHom
            (B := LocalIntegers) LocalField v).toMonoidHom a)).toAdd = 0) →
        ∃ r : F, r ≠ 0 ∧ a.val * globalDiagonal k r ∈ S := by
  obtain ⟨B, hB, h⟩ := short_of_degree_zero (n := 1) k zero_lt_one v₀
  refine ⟨(fun z : Fin 1 → Adeles F => z 0) '' B,
    hB.image (continuous_apply 0), fun o a ha => ?_⟩
  let ev (v : Place F) : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  let u (v : Place F) := Units.map (ev v).toMonoidHom a
  let g (v : Place F) := GeneralLinearGroup.scalar (Fin 1) (u v)
  have hg : ∀ᶠ v in cofinite, g v ∈ C3.integralGL (LocalIntegers v) 1 := by
    filter_upwards [a.val.property, (a⁻¹).val.property] with v hv hw
    constructor
    · intro i j
      rw [Subsingleton.elim j i]
      change diagonal (fun _ : Fin 1 => a.val v) i i ∈ LocalIntegers v
      rw [diagonal_apply_eq]
      exact hv
    · intro i j
      rw [Subsingleton.elim j i]
      change diagonal (fun _ : Fin 1 => (a⁻¹).val v) i i ∈ LocalIntegers v
      rw [diagonal_apply_eq]
      exact hw
  have hdet (v : Place F) : GeneralLinearGroup.det (g v) = u v := by
    simp [g, GeneralLinearGroup.det_scalar]
  obtain ⟨r, hr, z, hz, he⟩ := h o g hg (by simp only [hdet]; exact ha)
  refine ⟨r 0, ?_, z, hz, ?_⟩
  · intro h0
    apply hr
    funext i
    rw [Subsingleton.elim i 0]
    exact h0
  · apply RestrictedProduct.ext
    intro v
    change z 0 v = a.val v * embedLocal v (r 0)
    rw [he]
    change (diagonal (fun _ : Fin 1 => a.val v)).mulVec _ 0 = _
    rw [mulVec_diagonal]

end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan
open scoped Pointwise

theorem compact_inverse_from_short {F : Type} [Field F]
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (v : Place F) (C S : Set (Adeles F)) (hc : IsCompact C) (hs : IsCompact S) :
    ∃ D : Set (Adeles F), IsCompact D ∧
      ∀ x ∈ C, ∀ y : Adeles F, x*y = 1 →
        (∃ r : F, r ≠ 0 ∧ y * globalDiagonal k r ∈ S) → y ∈ D := by
  let Δ := (globalDiagonal k (F := F)).toAddMonoidHom.range
  let _ : DiscreteTopology Δ := diagonalDiscrete v k
  have closed : IsClosed (Δ : Set (Adeles F)) := AddSubgroup.isClosed_of_discreteTopology
  have discrete : IsDiscrete (Δ : Set (Adeles F)) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  have fin : (C * S ∩ (Δ : Set (Adeles F))).Finite :=
    ((hc.mul hs).inter_right closed).finite (discrete.mono Set.inter_subset_right)
  have inj : Function.Injective (globalDiagonal k (F := F)) := by
    intro a b h
    exact (embedLocal v).injective (congrArg (fun x : Adeles F => x v) h)
  let T := (globalDiagonal k (F := F)) ⁻¹' (C * S ∩ (Δ : Set (Adeles F)))
  have hT : T.Finite := fin.preimage inj.injOn
  let j : F → Adeles F := fun r => globalDiagonal k r⁻¹
  refine ⟨S * (j '' T), hs.mul (hT.image j).isCompact, ?_⟩
  rintro x hx y hxy ⟨r,hr,hy⟩
  have ht : r ∈ T := by
    refine ⟨?_, ⟨r,rfl⟩⟩
    have h := Set.mul_mem_mul hx hy
    rw [← mul_assoc, hxy, one_mul] at h
    exact h
  have h := Set.mul_mem_mul hy (Set.mem_image_of_mem j ht)
  unfold j at h
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, mul_one] at h
  exact h

end GRNormalization
end

section
namespace GRNormalization

/-- Bounding the entries and the reciprocal determinant bounds the inverse
without any continuity assumption on inversion in the coefficient ring. -/
theorem bounded_matrix_inverse {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) R)) (D : Set R)
    (hc : IsCompact C) (hd : IsCompact D) :
    ∃ K : Set (Matrix (Fin n) (Fin n) R), IsCompact K ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin n) R, g.val ∈ C →
        ((Matrix.GeneralLinearGroup.det g)⁻¹).val ∈ D → (g⁻¹).val ∈ K := by
  let f : R × Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R :=
    fun p => p.1 • p.2.adjugate
  have h : Continuous f := continuous_fst.smul continuous_snd.matrix_adjugate
  refine ⟨f '' (D ×ˢ C), (hd.prod hc).image h, ?_⟩
  intro g hg hdet
  refine ⟨(((Matrix.GeneralLinearGroup.det g)⁻¹).val,g.val), ⟨hdet,hg⟩, ?_⟩
  apply g.mul_right_inj.mp
  dsimp only [f]
  rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, ← Matrix.GeneralLinearGroup.val_det_apply,
    Units.inv_mul, one_smul, Units.mul_inv]

end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan MeasureTheory Matrix Filter
noncomputable section
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

def matrixDegree (o : C3.NormalizedOrders F)
    (g : Matrix.GeneralLinearGroup (Fin n) (Adeles F)) : ℤ :=
  ∑ᶠ v : Place F, (C3.placeDegree k v : ℤ) *
    (o.ord v (Units.map (RestrictedProduct.evalRingHom (B := LocalIntegers)
      LocalField v).toMonoidHom (GeneralLinearGroup.det g))).toAdd

theorem inverse_of_degree_zero (v₀ : Place F)
    (C : Set (Matrix (Fin n) (Fin n) (Adeles F))) (hc : IsCompact C) :
    ∃ K : Set (Matrix (Fin n) (Fin n) (Adeles F)), IsCompact K ∧
      ∀ (o : C3.NormalizedOrders F) (g : Matrix.GeneralLinearGroup (Fin n) (Adeles F)),
        g.val ∈ C → matrixDegree k o g = 0 → (g⁻¹).val ∈ K := by
  obtain ⟨S,hS,hs⟩ := scalar_short k v₀
  have hC : IsCompact (Matrix.det '' C) := hc.image continuous_id.matrix_det
  obtain ⟨D,hd,help⟩ := compact_inverse_from_short k v₀ _ S hC hS
  obtain ⟨K,hK,b⟩ := bounded_matrix_inverse C D hc hd
  refine ⟨K,hK,fun o g hg hz => b g hg ?_⟩
  let a := GeneralLinearGroup.det g
  apply help a.val (Set.mem_image_of_mem Matrix.det hg) _ a.mul_inv
  apply hs o a⁻¹
  change ∑ᶠ v : Place F, (C3.placeDegree k v : ℤ) *
    (o.ord v (Units.map (RestrictedProduct.evalRingHom (B := LocalIntegers)
      LocalField v).toMonoidHom a⁻¹)).toAdd = 0
  simp only [map_inv,toAdd_inv,mul_neg,finsum_neg_distrib,neg_eq_zero]
  exact hz

theorem degree_zero_basis (hn : 0 < n) (v₀ : Place F)
    (H : C3.GroupModel F n) {ι : Type} [Finite ι]
    (B : ι → Module.End F (Fin n → F))
    (U : ι → (Fin n → Adeles F) → (Fin n → Adeles F))
    (hU : ∀ i, Continuous (U i))
    (hB : ∀ x : Fin n → F, x ≠ 0 → Submodule.span F (Set.range fun i => B i x) = ⊤) :
    ∃ K : Set (Fin n → Adeles F), IsCompact K ∧
      ∀ (o : C3.NormalizedOrders F) (g : H.adelic),
      (∀ χ : C3.RationalCharacter H, χ.p.totalDegree ≤ n → C3.characterDegree k o χ g = 0) →
      ∀ f : (Fin n → F) → Fin n → Adeles F,
      (∀ i x, f (B i x) = U i (f x)) →
      (∀ x v j, f x j v = (g v).val.val.mulVec (fun i => embedLocal v (x i)) j) →
      ∃ b : Module.Basis (Fin (Module.finrank F (Fin n → F))) F (Fin n → F),
        ∀ i, f (b i) ∈ K := by
  obtain ⟨C,hc,hs⟩ := short_of_degree_zero k hn v₀
  obtain ⟨K,hK,h⟩ := cyclic_basis B U hU hB C hc
  refine ⟨K,hK,fun o g hz f equiv ev => h f equiv ?_⟩
  obtain ⟨r,hr,z,hz',he⟩ := hs o (fun v => (g v).val) g.property
    (hz (determinantCharacter H) (determinant_degree H))
  have eq : f r = z := by
    funext i
    apply RestrictedProduct.ext
    intro v
    exact (ev r v i).trans (he v i).symm
  exact ⟨r,hr,eq.symm ▸ hz'⟩

end
end GRNormalization
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Taking entries in the adele ring gives an injective group map.
   The inverse matrix is obtained by taking the entries of the inverse
   group element, so continuity only requires the entry functions. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Filter Matrix
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

private def adelicEntries (g : H.adelic) : Matrix (Fin n) (Fin n) (Adeles F) :=
  Matrix.of fun i j => ⟨fun v => (g v).val.val i j, g.property.mono fun _ h => h.1 i j⟩

private def atV (v : Place F) : Adeles F →+* LocalField v :=
  RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v

private theorem adelicEntries_eval (g : H.adelic) (v : Place F) :
    (atV v).mapMatrix (adelicEntries H g) = (g v).val.val := rfl

private theorem adelicEntries_mul (g h : H.adelic) :
    adelicEntries H (g*h) = adelicEntries H g * adelicEntries H h := by
  apply Matrix.ext
  intro i j
  apply RestrictedProduct.ext
  intro v
  have he : (atV v).mapMatrix (adelicEntries H (g*h)) =
      (atV v).mapMatrix (adelicEntries H g * adelicEntries H h) := by
    rw [map_mul,adelicEntries_eval,adelicEntries_eval,adelicEntries_eval]
    rfl
  exact congrArg (fun M => M i j) he

private def entriesHom : H.adelic →* Matrix (Fin n) (Fin n) (Adeles F) where
  toFun := adelicEntries H
  map_mul' := adelicEntries_mul H
  map_one' := by
    apply Matrix.ext
    intro i j
    apply RestrictedProduct.ext
    intro v
    have h : (atV v).mapMatrix (adelicEntries H 1) =
        (atV v).mapMatrix (1 : Matrix (Fin n) (Fin n) (Adeles F)) := by
      rw [map_one,adelicEntries_eval]
      rfl
    exact congrArg (fun M => M i j) h

def adeleGL : H.adelic →* Matrix.GeneralLinearGroup (Fin n) (Adeles F) :=
  (entriesHom H).toHomUnits

theorem adeleGL_eval (g : H.adelic) (v : Place F) :
    Matrix.GeneralLinearGroup.map
      (RestrictedProduct.evalRingHom (B := LocalIntegers) (𝓕 := cofinite) LocalField v)
      (adeleGL H g) = (g v).val := by
  apply Units.ext
  rfl

theorem adeleGL_apply (g : H.adelic) (i j : Fin n) (v : Place F) :
    (adeleGL H g).val i j v = (g v).val.val i j := rfl

theorem adeleGL_diag (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (x : H.points F) :
    adeleGL H (H.diagonal k x) = Matrix.GeneralLinearGroup.map (globalDiagonal k) x.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply RestrictedProduct.ext
  intro v
  rfl

theorem adeleGL_injective : Function.Injective (adeleGL H) := by
  intro g h e
  apply RestrictedProduct.ext
  intro v
  apply Subtype.ext
  rw [← adeleGL_eval,← adeleGL_eval,e]

theorem continuous_adeleGL : Continuous (adeleGL H) := by
  have hv : Continuous (fun g : H.adelic => (adeleGL H g).val) := by
    apply continuous_matrix
    intro i j
    let f := fun (v : Place F) (x : H.localPoints v) => x.val.val i j
    have hf : ∀ᶠ v in cofinite, Set.MapsTo (f v) (H.level v) (LocalIntegers v) :=
      Eventually.of_forall fun _ _ hx => hx.1 i j
    refine RestrictedProduct.mapAlong_continuous (𝓕₁ := cofinite) (𝓕₂ := cofinite)
      (A₁ := fun v => (H.level v : Set (H.localPoints v)))
      (A₂ := fun v => (LocalIntegers v : Set (LocalField v))) (fun v => ↥(H.localPoints v))
      LocalField id tendsto_id f hf ?_
    intro v
    have h : Continuous (fun x : H.localPoints v => x.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact h.matrix_elem i j
  refine Units.continuous_iff.mpr ⟨hv,?_⟩
  simpa only [Function.comp_def, map_inv] using hv.comp
    (continuous_inv : Continuous (fun g : H.adelic => g⁻¹))

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A local-membership criterion for matrices over the full adele ring.
The diagonal pullback is adapted from GroupModel.preimage_diagonal in
Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi. -/

namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix Filter

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

theorem adeleGL_range (g : GeneralLinearGroup (Fin n) (Adeles F)) :
    g ∈ (adeleGL H).range ↔ ∀ v : Place F,
      GeneralLinearGroup.map
        (RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v) g ∈
          H.localPoints v := by
  let ev (v : Place F) : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  constructor
  · rintro ⟨y, rfl⟩ v
    rw [adeleGL_eval]
    exact (y v).property
  · intro hg
    have hint (M : Matrix (Fin n) (Fin n) (Adeles F)) :
        ∀ᶠ v : Place F in cofinite, ∀ i j, M i j v ∈ LocalIntegers v := by
      simp only [Filter.eventually_all]
      exact fun i j => (M i j).property
    let y : H.adelic := ⟨fun v => ⟨GeneralLinearGroup.map (ev v) g, hg v⟩, by
      filter_upwards [hint g.val, hint (g⁻¹).val] with v hv hw
      change GeneralLinearGroup.map (ev v) g ∈ C3.integralGL (LocalIntegers v) n
      refine ⟨hv, ?_⟩
      rw [← map_inv]
      exact hw⟩
    refine ⟨y, ?_⟩
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply RestrictedProduct.ext
    intro v
    exact congrArg (fun M : C3.MatGroup n (LocalField v) => M.val i j)
      (adeleGL_eval H y v)

theorem adeleGL_closed :
    IsClosed ((adeleGL H).range : Set (GeneralLinearGroup (Fin n) (Adeles F))) := by
  let ev (v : Place F) : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  have eq : ((adeleGL H).range : Set (GeneralLinearGroup (Fin n) (Adeles F))) =
      ⋂ v : Place F, (GeneralLinearGroup.map (n := Fin n) (ev v)) ⁻¹'
        (H.localPoints v : Set (C3.MatGroup n (LocalField v))) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
    exact adeleGL_range H g
  rw [eq]
  refine isClosed_iInter fun v => (C3.GroupModel.closed_localPoints H v).preimage ?_
  have hc : Continuous (ev v) := RestrictedProduct.continuous_eval v
  have hM : Continuous ((ev v).mapMatrix (m := Fin n)) :=
    continuous_matrix fun i j => hc.comp (continuous_id.matrix_elem i j)
  exact Continuous.units_map ((ev v).mapMatrix (m := Fin n)).toMonoidHom hM

theorem adeleGL_preimage (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Place F) :
    (GeneralLinearGroup.map (n := Fin n) (globalDiagonal k (F := F))).range.comap
      (adeleGL H) = (H.diagonal k).range := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    let j : F →ₐ[F] LocalField v := Algebra.ofId F (LocalField v)
    have he : GeneralLinearGroup.map j.toRingHom y = (x v).val := by
      rw [← adeleGL_eval H x v, ← hy]
      exact Units.ext rfl
    have hm : y ∈ H.points F := (C3.modelBaseChange H j y).mp
      (he.symm ▸ (x v).property)
    refine ⟨⟨y, hm⟩, adeleGL_injective H ?_⟩
    rw [adeleGL_diag]
    exact hy
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, (adeleGL_diag H k y).symm⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A compact neighbourhood over the full integral adelic lattice.
We use LocalExtraction.fullLevel_compact and GroupModel.level_compact_open
from CuspidalLocalFactor. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan
abbrev AdeleGL (F : Type) [Field F] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) (Adeles F)
variable {F : Type} [Field F] {n : ℕ}

def integralBidirectional (F : Type) [Field F] (n : ℕ) : Set (AdeleGL F n) :=
  {x | (∀ i j, x.val i j ∈ integralAdeles F) ∧ (∀ i j, (x⁻¹).val i j ∈ integralAdeles F)}

theorem integralBi_open : IsOpen (integralBidirectional F n) := by
  have hO : IsOpen (integralAdeles F : Set (Adeles F)) :=
    RestrictedProduct.isOpen_forall_mem (R := LocalField)
      (A := fun v : Place F => (LocalIntegers v : Set (LocalField v))) (localOpen F).out
  let B := {x : Matrix (Fin n) (Fin n) (Adeles F) | ∀ i j, x i j ∈ integralAdeles F}
  have hB : IsOpen B := by
    simp only [B,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO.preimage (continuous_id.matrix_elem i j)
  exact (hB.preimage Units.continuous_val).inter (hB.preimage Units.continuous_coe_inv)

theorem integralBi_one : (1 : AdeleGL F n) ∈ integralBidirectional F n := by
  have h (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) (Adeles F)) i j ∈ integralAdeles F := by
    rw [Matrix.one_apply]
    split
    · exact fun v => (LocalIntegers v).one_mem
    · exact (integralAdeles F).zero_mem
  exact ⟨h,by rw [inv_one];exact h⟩

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

include k in
theorem full_preimage (H : C3.GroupModel F n) (ρ : H.adelic →* AdeleGL F n)
    (hρ : ∀ g i j v, (ρ g).val i j v = (g v).val.val i j) :
    IsCompact (ρ ⁻¹' integralBidirectional F n) := by
  have e : ρ ⁻¹' integralBidirectional F n =
      (C3.LocalExtraction.fullLevel H.level : Set H.adelic) := by
    ext x
    change ((∀ i j v, (ρ x).val i j v ∈ LocalIntegers v) ∧
      (∀ i j v, ((ρ x)⁻¹).val i j v ∈ LocalIntegers v)) ↔
      ∀ v, x v ∈ H.level v
    rw [← map_inv]
    simp_rw [hρ]
    exact ⟨fun h v => ⟨fun i j => h.1 i j v,fun i j => h.2 i j v⟩,
      fun h => ⟨fun i j v => (h v).1 i j, fun i j v => (h v).2 i j⟩⟩
  rw [e]
  exact C3.LocalExtraction.fullLevel_compact H.level fun v =>
    (C3.GroupModel.level_compact_open k H v).1

end GRNormalization
end

section
namespace GRNormalization
open Filter

/-- At the identity, remove the closed image of the part of the compact
    preimage outside a chosen open set. Injectivity keeps the identity.
    Translation then gives the embedding on the whole group. -/
theorem group_embedding_of_nhds {H A : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →* A) (hf : Continuous f) (hinj : Function.Injective f)
    (U : Set A) (hu : U ∈ nhds (1 : A)) (hc : IsCompact (f ⁻¹' U)) :
    Topology.IsEmbedding f := by
  refine ⟨IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_, hinj⟩
  apply le_antisymm
  · apply Filter.map_le_iff_le_comap.mp
    have ht := hf.tendsto (1 : H)
    rwa [map_one] at ht
  · intro s hs
    obtain ⟨W,hsub,hopen,hW⟩ := mem_nhds_iff.mp hs
    have closed := ((hc.diff hopen).image hf).isClosed
    have avoid : (1 : A) ∈ (f '' ((f ⁻¹' U) \ W))ᶜ := by
      rintro ⟨x,hx,he⟩
      have h : x = 1 := hinj (he.trans (map_one f).symm)
      exact hx.2 (h.symm ▸ hW)
    refine mem_comap.mpr ⟨_,inter_mem hu (closed.isOpen_compl.mem_nhds avoid),?_⟩
    intro x hx
    apply hsub
    by_contra hn
    exact hx.2 ⟨x,⟨hx.1,hn⟩,rfl⟩

theorem group_embedding {H A : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →* A) (hf : Continuous f) (hinj : Function.Injective f)
    (U : Set A) (ho : IsOpen U) (hu : 1 ∈ U) (hc : IsCompact (f ⁻¹' U)) :
    Topology.IsEmbedding f :=
  group_embedding_of_nhds f hf hinj U (ho.mem_nhds hu) hc

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   A finite family of witnesses cuts down compact representatives
   to a closed embedded subgroup. Choose representatives only for
   witnesses actually realized by an element of the rational subgroup. -/
namespace GRNormalization
open scoped Pointwise

theorem finite_descent {A H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] (ρ : H →* A) (emb : Topology.IsClosedEmbedding ρ)
    (Γ : Subgroup A) (K : Set A) (hK : IsCompact K) (Z : Set H)
    {X : Type} (B : Set X) (hB : B.Finite) (R : A → X → Prop)
    (sep : ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ w ∈ B, R a w → R b w → a * b⁻¹ ∈ ρ.range)
    (cover : ∀ z ∈ Z, ∃ a ∈ Γ, ∃ k ∈ K, ρ z = a * k ∧ ∃ w ∈ B, R a w) :
    ∃ C : Set H, IsCompact C ∧ ∀ z ∈ Z, ∃ a ∈ Γ.comap ρ, ∃ b ∈ C, z = a*b := by
  classical
  let T := {w ∈ B | ∃ a ∈ Γ, R a w}
  have hT : T.Finite := hB.subset fun _ h => h.1
  let _ : Finite T := hT
  choose rep hrep hrel using fun w : T => w.property.2
  refine ⟨ρ ⁻¹' (Set.range rep * K),
    emb.isCompact_preimage ((Set.finite_range rep).isCompact.mul hK), ?_⟩
  intro z hz
  obtain ⟨a,ha,k,hk,he,w,hw,hr⟩ := cover z hz
  let t : T := ⟨w, hw, a, ha, hr⟩
  obtain ⟨δ,hδ⟩ := sep a ha (rep t) (hrep t) w hw hr (hrel t)
  refine ⟨δ, ?_, δ⁻¹ * z, ?_, (mul_inv_cancel_left δ z).symm⟩
  · change ρ δ ∈ Γ
    rw [hδ]
    exact Γ.mul_mem ha (Γ.inv_mem (hrep t))
  · change ρ (δ⁻¹ * z) ∈ Set.range rep * K
    refine ⟨rep t, Set.mem_range_self t, k, hk, ?_⟩
    rw [map_mul, map_inv, hδ, he, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

end GRNormalization
end

section
namespace GRNormalization
open Matrix
variable {R S : Type} [CommRing R] [CommRing S] {p q : ℕ}

/-- A block upper triangular unit, with its inverse given explicitly. -/
def upperUnit (a : GL (Fin p) R) (d : GL (Fin q) R) (b : Matrix (Fin p) (Fin q) R) :
    GL (Fin p ⊕ Fin q) R where
  val := fromBlocks a.val b 0 d.val
  inv := fromBlocks (a⁻¹).val (-((a⁻¹).val * b * (d⁻¹).val)) 0 (d⁻¹).val
  val_inv := by
    rw [fromBlocks_multiply]
    have hl : a.val * ((a⁻¹).val * b * (d⁻¹).val) = b * (d⁻¹).val := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [Matrix.mul_neg,hl]
    simp
  inv_val := by
    rw [fromBlocks_multiply]
    have hr : (a⁻¹).val * b * (d⁻¹).val * d.val = (a⁻¹).val * b := by
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    simp only [Matrix.neg_mul,hr]
    simp

section
variable (a : GL (Fin p) R) (d : GL (Fin q) R) (b : Matrix (Fin p) (Fin q) R)

@[simp] theorem upperUnit_val : (upperUnit a d b).val = fromBlocks a.val b 0 d.val := rfl

@[simp] theorem upperUnit_inv_val : ((upperUnit a d b)⁻¹).val =
    fromBlocks (a⁻¹).val (-((a⁻¹).val * b * (d⁻¹).val)) 0 (d⁻¹).val := rfl

theorem upper_mul (a' : GL (Fin p) R) (d' : GL (Fin q) R) (b' : Matrix (Fin p) (Fin q) R) :
    upperUnit a d b * upperUnit a' d' b' =
      upperUnit (a * a') (d * d') (a.val * b' + b * d'.val) := by
  apply Units.ext
  simp [fromBlocks_multiply]

theorem upper_map (f : R →+* S) (a : GL (Fin p) R) (d : GL (Fin q) R)
    (b : Matrix (Fin p) (Fin q) R) :
    GeneralLinearGroup.map f (upperUnit a d b) =
      upperUnit (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d) (b.map f) := by
  apply Units.ext
  change (fromBlocks a.val b 0 d.val).map f = fromBlocks (a.val.map f) (b.map f) 0 (d.val.map f)
  rw [fromBlocks_map]
  have h : (0 : Matrix (Fin q) (Fin p) R).map f = 0 := by ext; simp
  rw [h]

theorem upper_inv : (upperUnit a d b)⁻¹ =
    upperUnit a⁻¹ d⁻¹ (-((a⁻¹).val * b * (d⁻¹).val)) := Units.ext rfl

theorem upper_unique (a' : GL (Fin p) R) (d' : GL (Fin q) R)
    (b' : Matrix (Fin p) (Fin q) R)
    (h : upperUnit a d b = upperUnit a' d' b') : a = a' ∧ d = d' ∧ b = b' := by
  have he := congrArg Units.val h
  rw [upperUnit_val, upperUnit_val] at he
  obtain ⟨ha,hb,_,hd⟩ := fromBlocks_inj.mp he
  exact ⟨Units.ext ha, Units.ext hd, hb⟩

end

private theorem split_inverse (x y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R)
    (hx : x.toBlocks₂₁ = 0) (hy : y.toBlocks₂₁ = 0) (h : x * y = 1) :
    x.toBlocks₁₁ * y.toBlocks₁₁ = 1 ∧ x.toBlocks₂₂ * y.toBlocks₂₂ = 1 := by
  rw [← fromBlocks_toBlocks x, ← fromBlocks_toBlocks y, hx, hy, fromBlocks_multiply] at h
  have he := fromBlocks_inj.mp (h.trans fromBlocks_one.symm)
  exact ⟨by simpa using he.1, by simpa using he.2.2.2⟩

variable (g : GL (Fin p ⊕ Fin q) R)
    (hl : g.val.toBlocks₂₁ = 0) (hi : (g⁻¹).val.toBlocks₂₁ = 0)

def upperLeft : GL (Fin p) R where
  val := g.val.toBlocks₁₁
  inv := (g⁻¹).val.toBlocks₁₁
  val_inv := (split_inverse _ _ hl hi g.val_inv).1
  inv_val := (split_inverse _ _ hi hl g.inv_val).1

def upperRight : GL (Fin q) R where
  val := g.val.toBlocks₂₂
  inv := (g⁻¹).val.toBlocks₂₂
  val_inv := (split_inverse _ _ hl hi g.val_inv).2
  inv_val := (split_inverse _ _ hi hl g.inv_val).2

@[simp] theorem upperLeft_val : (upperLeft g hl hi).val = g.val.toBlocks₁₁ := rfl
@[simp] theorem upperLeft_inv_val : ((upperLeft g hl hi)⁻¹).val = (g⁻¹).val.toBlocks₁₁ := rfl
@[simp] theorem upperRight_val : (upperRight g hl hi).val = g.val.toBlocks₂₂ := rfl
@[simp] theorem upperRight_inv_val : ((upperRight g hl hi)⁻¹).val = (g⁻¹).val.toBlocks₂₂ := rfl

theorem upper_decomp : upperUnit (upperLeft g hl hi) (upperRight g hl hi) g.val.toBlocks₁₂ = g := by
  apply Units.ext
  rw [upperUnit_val, upperLeft_val, upperRight_val, ← hl, fromBlocks_toBlocks]

end GRNormalization
end

section
namespace GRNormalization

/-- As in the local compactness argument in CuspidalLocalFactor, keep the
    matrix and its inverse in separate compact sets. -/
theorem compact_matrix_units {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] {n : ℕ}
    (C D : Set (Matrix (Fin n) (Fin n) R)) (hc : IsCompact C) (hd : IsCompact D) :
    ∃ K : Set (Matrix.GeneralLinearGroup (Fin n) R), IsCompact K ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin n) R,
        g.val ∈ C → (g⁻¹).val ∈ D → g ∈ K := by
  have h : IsCompact (C ×ˢ (MulOpposite.unop ⁻¹' D)) :=
    hc.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hd)
  exact ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage h,
    fun _ h₁ h₂ => ⟨h₁,h₂⟩⟩

end GRNormalization
end

section
namespace GRNormalization
open Matrix

/-- Choose coordinates adapted to a nonzero proper subspace. The same
    coordinates work for every endomorphism preserving that subspace. -/
theorem space_split {F : Type} [Field F] {n : ℕ} (W : Submodule F (Fin n → F))
    (h₀ : W ≠ ⊥) (h₁ : W ≠ ⊤) :
    ∃ p q : ℕ, p < n ∧ q < n ∧
      ∃ (S : Matrix (Fin n) (Fin p ⊕ Fin q) F) (T : Matrix (Fin p ⊕ Fin q) (Fin n) F),
        S*T = 1 ∧ T*S = 1 ∧ ∀ g : Matrix (Fin n) (Fin n) F,
          (∀ x ∈ W, g.mulVec x ∈ W) → (T*g*S).toBlocks₂₁ = 0 := by
  classical
  obtain ⟨Z,hZ⟩ := W.exists_isCompl
  let p := Module.finrank F W
  let q := Module.finrank F Z
  have hp : p < n := by
    simpa [p] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h₁)
  have hp₀ : 0 < p := by
    simpa [p] using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h₀)
  have hsum : p+q = n := by
    simpa [p,q] using Submodule.finrank_add_eq_of_isCompl hZ
  let a : W ≃ₗ[F] (Fin p → F) := (Module.finBasis F W).equivFun
  let b : Z ≃ₗ[F] (Fin q → F) := (Module.finBasis F Z).equivFun
  let c := W.prodEquivOfIsCompl Z hZ
  let e : (Fin n → F) ≃ₗ[F] (Fin p ⊕ Fin q → F) :=
    c.symm.trans ((a.prodCongr b).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) F F).symm)
  have mem (x : Fin n → F) : x ∈ W ↔ ∀ j, e x (Sum.inr j) = 0 := by
    have h : (c.symm x).2 = 0 ↔ x ∈ W :=
      Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W Z hZ
    change x ∈ W ↔ ∀ j, b (c.symm x).2 j = 0
    rw [← h]
    constructor
    · intro h j
      rw [h, map_zero]
      rfl
    · intro hh
      apply b.injective
      rw [map_zero]
      exact funext hh
  let S := LinearMap.toMatrix' e.symm.toLinearMap
  let T := LinearMap.toMatrix' e.toLinearMap
  have hS (x) : S *ᵥ x = e.symm x := LinearMap.toMatrix'_mulVec _ _
  have hT (x) : T *ᵥ x = e x := LinearMap.toMatrix'_mulVec _ _
  refine ⟨p,q,hp,by omega,S,T,?_,?_,?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, hT, hS, e.symm_apply_apply, one_mulVec]
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, hS, hT, e.apply_symm_apply, one_mulVec]
  · intro g hg
    ext i j
    let x : Fin p ⊕ Fin q → F := Pi.single (Sum.inl j) 1
    have hx : e.symm x ∈ W := by
      rw [mem, e.apply_symm_apply]
      intro l
      simp [x]
    have hz := (mem _).mp (hg _ hx) i
    change (T*g*S).col (Sum.inl j) (Sum.inr i) = 0
    rw [← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec, hS, hT]
    exact hz

end GRNormalization
end
