import Conjectures.Liuxiv.FunctionFieldAdeleRing
import Conjectures.Liuxiv.RestrictedProductLevelSplit

/-!
# Ideles and compact open levels over a global function field

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(3),(7), pp. 8–9. This module treats
the multiplicative group. Every place, including those above infinity,
participates in the restricted product.
-/

noncomputable section

open Filter Topology
open scoped RestrictedProduct

namespace Liuxiv.RestrictedProductUnitsTopology

universe u v w
variable {ι : Type u} {R : ι → Type v} [∀ i, TopologicalSpace (R i)]

/-- A single principal piece suffices if a common cofinite set works on the domain. -/
theorem continuous_of_fixed_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} {f : X → Πʳ i, [R i, A i]} (S : Set ι) (hS : cofinite ≤ 𝓟 S)
    (hc : ∀ i, Continuous fun x => f x i) (hm : ∀ x, ∀ i ∈ S, f x i ∈ A i) :
    Continuous f := by
  let g : X → Πʳ i, [R i, A i]_[𝓟 S] :=
    fun x => ⟨fun i => f x i, eventually_principal.mpr (hm x)⟩
  have hg : Continuous g :=
    RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi hc)
  exact (RestrictedProduct.continuous_inclusion hS).comp hg

/-- It is enough to bound the exceptional indices locally on the source. -/
theorem continuous_of_local_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} {f : X → Πʳ i, [R i, A i]}
    (hc : ∀ i, Continuous fun x => f x i)
    (ht : ∀ x, ∃ S : Set ι, cofinite ≤ 𝓟 S ∧ ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f y i ∈ A i) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S, hS, h⟩ := ht x
  let U := {y | ∀ i ∈ S, f y i ∈ A i}
  have hu : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_fixed_tail S hS (fun i => (hc i).comp continuous_subtype_val)
      (fun y => y.property)
  exact hu.continuousAt h

/-- For open distinguished sets, coordinate continuity and a local uniform
    cofinite bound together characterize continuity. -/
theorem continuous_iff_local_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} (hA : ∀ i, IsOpen (A i)) (f : X → Πʳ i, [R i, A i]) :
    Continuous f ↔ (∀ i, Continuous fun x => f x i) ∧
      ∀ x, ∃ S : Set ι, cofinite ≤ 𝓟 S ∧ ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f y i ∈ A i := by
  constructor
  · intro hc
    refine ⟨fun i => (RestrictedProduct.continuous_eval i).comp hc, fun x => ?_⟩
    let S := {i | f x i ∈ A i}
    refine ⟨S, le_principal_iff.mpr (f x).2, ?_⟩
    have ho := RestrictedProduct.isOpen_forall_imp_mem hA (p := fun i => i ∈ S)
    exact (ho.preimage hc).mem_nhds fun _ h => h
  · exact fun h => continuous_of_local_tail h.1 h.2

/-- A moving exceptional coordinate shows why the cofinite bound is needed.
    Coordinatewise convergence does not imply restricted-product convergence. -/
theorem moving_exception [Infinite ι] {X : Type w} [TopologicalSpace X] (x y : X)
    (hx : IsOpen ({x} : Set X)) (hne : y ≠ x) :
    ∃ (a : ι → Πʳ _ : ι, [X, ({x} : Set X)]) (b : Πʳ _ : ι, [X, ({x} : Set X)]),
      (∀ j, Tendsto (fun i => a i j) cofinite (𝓝 (b j))) ∧
        ¬ Tendsto a cofinite (𝓝 b) := by
  classical
  let a : ι → Πʳ _ : ι, [X, ({x} : Set X)] := fun i =>
    ⟨fun j => if j = i then y else x,
      (eventually_cofinite_ne i).mono fun _ h => by simp [h]⟩
  let b : Πʳ _ : ι, [X, ({x} : Set X)] :=
    ⟨fun _ => x, Eventually.of_forall fun _ => rfl⟩
  refine ⟨a, b, fun j => ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne j] with i hi
    change x = if j = i then y else x
    rw [ite_eq_right (Ne.symm hi)]
  · intro h
    have ho : IsOpen {f : Πʳ _ : ι, [X, ({x} : Set X)] | ∀ j, f j ∈ ({x} : Set X)} :=
      RestrictedProduct.isOpen_forall_mem (fun _ => hx)
    obtain ⟨i, hi⟩ := (h.eventually (ho.eventually_mem (x := b) (fun _ => rfl))).exists
    have hb : (if i = i then y else x) = x := hi i
    exact hne (by simpa using hb)

variable [∀ i, Monoid (R i)] (K : ∀ i, Submonoid (R i))

abbrev unitsOfProduct := (Πʳ i, [R i, K i])ˣ
abbrev productOfUnits := Πʳ i, [(R i)ˣ, (K i).units]

/-- The forward map uses openness to control both tails on one neighborhood. -/
theorem continuous_unitsEquiv (hK : ∀ i, IsOpen (K i : Set (R i))) :
    Continuous (RestrictedProduct.unitsEquiv R : unitsOfProduct K → productOfUnits K) := by
  apply continuous_of_local_tail
  · intro i
    apply Units.continuous_iff.mpr
    exact ⟨(RestrictedProduct.continuous_eval i).comp Units.continuous_val,
      (RestrictedProduct.continuous_eval i).comp Units.continuous_coe_inv⟩
  · intro x
    let S := {i | x.val i ∈ K i ∧ x.inv i ∈ K i}
    have hs : cofinite ≤ 𝓟 S := le_principal_iff.mpr (x.val.2.and x.inv.2)
    let U := {f : Πʳ i, [R i, K i] | ∀ i, i ∈ S → f i ∈ K i}
    have ho : IsOpen U := RestrictedProduct.isOpen_forall_imp_mem (p := fun i => i ∈ S) hK
    have hv : ∀ᶠ y : unitsOfProduct K in 𝓝 x, y.val ∈ U :=
      (ho.preimage Units.continuous_val).mem_nhds fun _ hi => hi.1
    have hi : ∀ᶠ y : unitsOfProduct K in 𝓝 x, y.inv ∈ U :=
      (ho.preimage Units.continuous_coe_inv).mem_nhds fun _ hj => hj.2
    refine ⟨S, hs, ?_⟩
    filter_upwards [hv, hi] with y hy hy' i h
    exact ⟨hy i h, hy' i h⟩

/-- In the reverse direction every principal piece controls both maps. -/
theorem continuous_unitsEquiv_symm :
    Continuous (RestrictedProduct.unitsEquiv R :
      unitsOfProduct K ≃* productOfUnits K).symm := by
  apply Units.continuous_iff.mpr
  constructor
  · rw [RestrictedProduct.continuous_dom]
    intro S hs
    apply continuous_of_fixed_tail S hs
    · exact fun i => Units.continuous_val.comp (RestrictedProduct.continuous_eval i)
    · exact fun y i hi => (eventually_principal.mp y.2 i hi).1
  · rw [RestrictedProduct.continuous_dom]
    intro S hs
    apply continuous_of_fixed_tail S hs
    · exact fun i => Units.continuous_coe_inv.comp (RestrictedProduct.continuous_eval i)
    · exact fun y i hi => (eventually_principal.mp y.2 i hi).2

def unitsEquivTop (hK : ∀ i, IsOpen (K i : Set (R i))) :
    unitsOfProduct K ≃ₜ* productOfUnits K where
  toMulEquiv := RestrictedProduct.unitsEquiv R
  continuous_toFun := continuous_unitsEquiv K hK
  continuous_invFun := continuous_unitsEquiv_symm K

theorem unitsEquivTop_toMulEquiv (hK : ∀ i, IsOpen (K i : Set (R i))) :
    (unitsEquivTop K hK).toMulEquiv = RestrictedProduct.unitsEquiv R := by
  unfold unitsEquivTop
  rfl

end Liuxiv.RestrictedProductUnitsTopology
end

noncomputable section

namespace Liuxiv.FunctionFieldIdeleTopology
open RestrictedProductLevelSplit RestrictedProductUnitsTopology
open scoped RestrictedProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

abbrev localUnits (v : GlobalFunctionFieldPlace k F) : Subgroup v.localFieldˣ :=
  v.localIntegers.toSubmonoid.units

theorem localUnits_open (v : GlobalFunctionFieldPlace k F) :
    IsOpen (localUnits v : Set v.localFieldˣ) :=
  Submonoid.isOpen_units (U := v.localIntegers.toSubmonoid) v.localIntegers_open

theorem localUnits_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (v : GlobalFunctionFieldPlace k F) : IsCompact (localUnits v : Set v.localFieldˣ) :=
  Submonoid.units_isCompact (S := v.localIntegers.toSubmonoid) (v.localIntegers_compact h)

instance localUnitsOpenFact :
    Fact (∀ v : GlobalFunctionFieldPlace k F, IsOpen (localUnits v : Set v.localFieldˣ)) :=
  ⟨localUnits_open⟩

section Coordinates
variable (k F)

abbrev restrictedIdeles :=
  Πʳ v : GlobalFunctionFieldPlace k F, [v.localFieldˣ, localUnits v]

def ideleEquiv : (FunctionFieldAdeleRing k F)ˣ ≃ₜ* restrictedIdeles k F :=
  unitsEquivTop (fun v : GlobalFunctionFieldPlace k F => v.localIntegers.toSubmonoid)
    (fun v => v.localIntegers_open)

theorem ideleEquiv_toMulEquiv : (ideleEquiv k F).toMulEquiv = ideleGroupEquiv k F :=
  unitsEquivTop_toMulEquiv (fun v : GlobalFunctionFieldPlace k F => v.localIntegers.toSubmonoid)
    (fun v => v.localIntegers_open)

theorem ideleGroupEquiv_continuous : Continuous (ideleGroupEquiv k F) := by
  rw [← ideleEquiv_toMulEquiv]
  exact (ideleEquiv k F).continuous

theorem ideleGroupEquiv_symm_continuous : Continuous (ideleGroupEquiv k F).symm := by
  rw [← ideleEquiv_toMulEquiv]
  exact (ideleEquiv k F).symm.continuous

def integralUnits : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (fullLevel localUnits).comap (ideleGroupEquiv k F).toMonoidHom

theorem mem_integralUnits (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ integralUnits k F ↔ x.val ∈ Set.range (integralAdelesHom k F) ∧
      x.inv ∈ Set.range (integralAdelesHom k F) := by
  change ideleGroupEquiv k F x ∈ fullLevel localUnits ↔ _
  rw [mem_fullLevel, mem_range_integralAdelesHom, mem_range_integralAdelesHom]
  exact forall_and

theorem integralUnits_eq :
    integralUnits k F = (integralAdelesHom k F).range.toSubmonoid.units := by
  ext x
  exact mem_integralUnits k F x

theorem integralUnits_open : IsOpen (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
  rw [integralUnits_eq]
  exact Submonoid.isOpen_units (isOpen_range_integralAdelesHom k F)

theorem integralUnits_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    IsCompact (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
  rw [integralUnits_eq]
  exact Submonoid.units_isCompact (isCompact_range_integralAdelesHom h)

theorem locallyCompact_ideles [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    LocallyCompactSpace (FunctionFieldAdeleRing k F)ˣ := by
  have := locallyCompactSpace_adeleRing h
  infer_instance

end Coordinates

section Levels
variable (S : Finset (GlobalFunctionFieldPlace k F)) (J : Subgroup (∀ v : S, v.1.localFieldˣ))

def level : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (productLevel localUnits S J).comap (ideleGroupEquiv k F).toMonoidHom

theorem mem_level (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ level S J ↔ (fun v : S => ideleGroupEquiv k F x v.1) ∈ J ∧
      ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v :=
  mem_productLevel localUnits (S := S) (J := J) (x := ideleGroupEquiv k F x)

theorem level_open (hJ : IsOpen (J : Set (∀ v : S, v.1.localFieldˣ))) :
    IsOpen (level S J : Set (FunctionFieldAdeleRing k F)ˣ) :=
  (isOpen_productLevel localUnits S J hJ).preimage (ideleGroupEquiv_continuous k F)

theorem level_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (hJ : IsCompact (J : Set (∀ v : S, v.1.localFieldˣ))) :
    IsCompact (level S J : Set (FunctionFieldAdeleRing k F)ˣ) := by
  have hi := isCompact_productLevel localUnits S J hJ (fun i _ => localUnits_compact h i)
  change IsCompact ((ideleGroupEquiv k F) ⁻¹'
    (productLevel localUnits S J : Set (restrictedIdeles k F)))
  rw [← ideleEquiv_toMulEquiv]
  exact (ideleEquiv k F).toHomeomorph.isCompact_preimage.mpr hi

theorem exists_tail_in_open (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hL : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    ∃ T : Finset (GlobalFunctionFieldPlace k F), level T ⊥ ≤ L := by
  let L' := L.comap (ideleGroupEquiv k F).symm.toMonoidHom
  have ho : IsOpen (L' : Set (restrictedIdeles k F)) :=
    hL.preimage (ideleGroupEquiv_symm_continuous k F)
  obtain ⟨T, hT⟩ := exists_tailLevel_le_of_isOpen localUnits L' ho
  refine ⟨T, fun x hx => ?_⟩
  have hm : (ideleGroupEquiv k F).symm (ideleGroupEquiv k F x) ∈ L := hT hx
  rwa [MulEquiv.symm_apply_apply] at hm

theorem finite_index_in_level [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (hJ : IsCompact (J : Set (∀ v : S, v.1.localFieldˣ)))
    (L : Subgroup (FunctionFieldAdeleRing k F)ˣ) (hL : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    (L.subgroupOf (level S J)).FiniteIndex :=
  finite_index_inf_of_isCompact_of_isOpen _ _ (level_compact S J h hJ) hL

end Levels

section Classification

/-- The joint projection on a finite block. Its image need not be a
product of subgroups of the individual factors. -/
def block (S : Finset (GlobalFunctionFieldPlace k F)) :
    (FunctionFieldAdeleRing k F)ˣ →* (∀ v : S, v.1.localFieldˣ) where
  toFun x v := ideleGroupEquiv k F x v.1
  map_one' := by
    funext v
    rw [map_one]
    rfl
  map_mul' x y := by
    funext v
    rw [map_mul]
    rfl

theorem block_continuous (S : Finset (GlobalFunctionFieldPlace k F)) :
    Continuous (block S) :=
  continuous_pi fun v => (RestrictedProduct.continuous_eval v.1).comp
    (ideleGroupEquiv_continuous k F)

theorem block_isOpenMap (S : Finset (GlobalFunctionFieldPlace k F)) :
    IsOpenMap (block S) := by
  have ho := isOpenMap_fst.comp ((splitFinsetHomeomorph localUnits S).isOpenMap.comp
    (ideleEquiv k F).toHomeomorph.isOpenMap)
  exact ho

/-- Compactness gives a common finite exceptional set, an assertion
stronger than separate restrictedness for each point. -/
theorem compact_uniform_tail (C : Set (FunctionFieldAdeleRing k F)ˣ)
    (hC : IsCompact C) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      ∀ x ∈ C, ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v := by
  classical
  let U := fun S : Finset (GlobalFunctionFieldPlace k F) =>
    {x : (FunctionFieldAdeleRing k F)ˣ | ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v}
  have ho (S) : IsOpen (U S) :=
    (RestrictedProduct.isOpen_forall_imp_mem (p := fun v => v ∉ S) localUnits_open).preimage
      (ideleGroupEquiv_continuous k F)
  have hcov : C ⊆ ⋃ S, U S := by
    intro x _
    have hf := Filter.eventually_cofinite.mp (ideleGroupEquiv k F x).2
    refine Set.mem_iUnion.mpr ⟨hf.toFinset, fun v hv => ?_⟩
    exact Classical.byContradiction fun he => hv (hf.mem_toFinset.mpr he)
  have hm : Monotone U := by
    intro S T h x hx v hv
    exact hx v (fun hs => hv (h hs))
  obtain ⟨S, hs⟩ := hC.elim_directed_cover U ho hcov hm.directed_le
  exact ⟨S, fun _ hx => hs hx⟩

/-- Every compact open subgroup is *exactly* a level with a possibly
correlated compact open subgroup in the exceptional block. -/
theorem compact_open_eq_level (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ))
    (ho : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      IsCompact (L.map (block S) : Set (∀ v : S, v.1.localFieldˣ)) ∧
      IsOpen (L.map (block S) : Set (∀ v : S, v.1.localFieldˣ)) ∧
      L = level S (L.map (block S)) := by
  classical
  obtain ⟨A, hA⟩ := compact_uniform_tail (k := k) (F := F) (L : Set (FunctionFieldAdeleRing k F)ˣ) hc
  obtain ⟨B, hB⟩ := exists_tail_in_open L ho
  let S := A ∪ B
  have hAS : A ⊆ S := Finset.subset_union_left
  have hBS : B ⊆ S := Finset.subset_union_right
  refine ⟨S, hc.image (block_continuous S), block_isOpenMap S _ ho, le_antisymm ?_ ?_⟩
  · intro x hx
    exact (mem_level S _ x).mpr ⟨⟨x, hx, rfl⟩,
      fun v hv => hA x hx v fun ha => hv (hAS ha)⟩
  · intro x hx
    obtain ⟨⟨y, hy, he⟩, ht⟩ := (mem_level S _ x).mp hx
    have h1 (v) (hv : v ∈ S) : ideleGroupEquiv k F (y⁻¹ * x) v = 1 := by
      have heq : ideleGroupEquiv k F y v = ideleGroupEquiv k F x v := congrFun he ⟨v, hv⟩
      rw [map_mul, map_inv]
      change (ideleGroupEquiv k F y v)⁻¹ * ideleGroupEquiv k F x v = 1
      rw [heq, inv_mul_cancel]
    have hd : y⁻¹ * x ∈ level B ⊥ := by
      refine (mem_level B ⊥ _).mpr ⟨Subgroup.mem_bot.mpr (funext fun v => h1 v.1 (hBS v.2)), ?_⟩
      intro v _
      by_cases hv : v ∈ S
      · rw [h1 v hv]
        exact (localUnits v).one_mem
      · rw [map_mul, map_inv]
        exact (localUnits v).mul_mem ((localUnits v).inv_mem
          (hA y hy v fun ha => hv (hAS ha))) (ht v hv)
    simpa only [mul_inv_cancel_left] using L.mul_mem hy (hB hd)

end Classification

section Intersections
variable [DecidableEq (GlobalFunctionFieldPlace k F)]
  (S T : Finset (GlobalFunctionFieldPlace k F))
  (J : Subgroup (∀ v : S, v.1.localFieldˣ)) (L : Subgroup (∀ v : T, v.1.localFieldˣ))

theorem level_inf :
    level S J ⊓ level T L = level (S ∪ T) (productLevelInfFactor localUnits S T J L) := by
  unfold level
  rw [← Subgroup.comap_inf, productLevel_inf_eq]

theorem single_in_both {v : GlobalFunctionFieldPlace k F} (hv : v ∉ S ∪ T)
    {a : v.localFieldˣ} (ha : a ∈ localUnits v) :
    (ideleGroupEquiv k F).symm (RestrictedProduct.mulSingleMonoidHom localUnits v a) ∈
      level S J ⊓ level T L := by
  change ideleGroupEquiv k F ((ideleGroupEquiv k F).symm _) ∈
    productLevel localUnits S J ⊓ productLevel localUnits T L
  rw [MulEquiv.apply_symm_apply]
  exact mulSingle_mem_productLevel_inf localUnits S T J L hv ha

end Intersections

theorem ratFunc_X_not_mem (k : Type*) [Field k] [Finite k] :
    diagonalUnitsEmbedding (ratFunc_isGlobalFunctionField k inferInstance)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ∉ integralUnits k (RatFunc k) := by
  intro h
  exact ratFunc_diagonal_X_not_integral k ((mem_integralUnits k _ _).mp h).1

end Liuxiv.FunctionFieldIdeleTopology
end
