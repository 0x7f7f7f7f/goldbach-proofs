import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/- 相对紧的表示经过有限商延拓，模长为一的元素的整数次幂落在有限扩张的紧球内。 -/

section
namespace WeilDensityComparison

variable {W G : Type} [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]

def FiniteLift (i : W →* G) : Prop :=
  ∀ (A : Type) [Group A] [Finite A] (f : W →* A),
    IsOpen (f.ker : Set W) → ∃ h : G →* A, IsOpen (h.ker : Set G) ∧
      ∀ w, h (i w) = f w

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [CompactSpace H] [TotallyDisconnectedSpace H]

/-- A finite quotient of H separates any nontrivial element of the vertical
fiber of the closed graph. The lifting hypothesis rules out such a quotient. -/
theorem lift_compact (i : W →* G) (hi : DenseRange i) (hlift : FiniteLift i)
    (r : W →* H) (hr : Continuous r) :
    ∃ u : G → H, Continuous u ∧ ∀ w, u (i w) = r w := by
  let φ := i.prod r
  let C := φ.range.topologicalClosure
  have : CompactSpace C := isCompact_iff_compactSpace.mp
    φ.range.isClosed_topologicalClosure.isCompact
  let l : W →* C := φ.codRestrict C fun w => φ.range.le_topologicalClosure ⟨w,rfl⟩
  let q := (MonoidHom.fst G H).comp C.subtype
  let p := (MonoidHom.snd G H).comp C.subtype
  have hq : Continuous q := continuous_fst.comp continuous_subtype_val
  have hp : Continuous p := continuous_snd.comp continuous_subtype_val
  have hd : DenseRange l := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    exact Set.Subset.rfl
  have hinj : Function.Injective q := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hv : p x = 1 := by
      by_contra hne
      obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (isClosed_singleton (x := p x)).isOpen_compl (Ne.symm hne)
      let N := (V : Subgroup H)
      have : Finite (H ⧸ N) := N.quotient_finite_of_isOpen V.isOpen
      let f := (QuotientGroup.mk' N).comp r
      have hker : IsOpen (f.ker : Set W) := by
        change IsOpen (r ⁻¹' ((QuotientGroup.mk' N).ker : Set H))
        rw [QuotientGroup.ker_mk']
        exact V.isOpen.preimage hr
      obtain ⟨a, ha, hw⟩ := hlift _ f hker
      have ho : IsOpen {y : C | q y ∈ a.ker ∧ p y ∉ N} :=
        (ha.preimage hq).inter (V.isClosed.isOpen_compl.preimage hp)
      obtain ⟨w, hw₁, hw₂⟩ := hd.exists_mem_open ho
        ⟨x, by rw [hx]; exact a.ker.one_mem, fun h => hV h rfl⟩
      change a (i w) = 1 at hw₁
      rw [hw] at hw₁
      exact hw₂ ((QuotientGroup.eq_one_iff (N := N) (r w)).mp hw₁)
    exact Subtype.ext (Prod.ext hx hv)
  have hsurj : Function.Surjective q := by
    have hb : Set.range i ⊆ Set.range q := by
      rintro _ ⟨w,rfl⟩
      exact ⟨l w,rfl⟩
    exact fun x => closure_minimal hb (isCompact_range hq).isClosed (hi x)
  let e := Equiv.ofBijective q ⟨hinj, hsurj⟩
  have hci : Continuous e.symm := (hq.homeoOfEquivCompactToT2 (f := e)).symm.continuous
  refine ⟨p ∘ e.symm, hp.comp hci, fun w => ?_⟩
  have he : e.symm (i w) = l w := e.symm_apply_eq.mpr rfl
  rw [Function.comp_apply, he]
  rfl

end WeilDensityComparison
end

section
namespace WeilDensityComparison

theorem ultra (l : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
    [NormedAlgebra (Padic l) k] : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
  have : IsUltrametricDist k := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    intro n
    rw [← map_natCast (algebraMap (Padic l) k), norm_algebraMap']
    exact IsUltrametricDist.norm_natCast_le_one (Padic l) n
  exact IsUltrametricDist.norm_add_le_max

end WeilDensityComparison
end

section
namespace WeilDensityComparison

variable {W G : Type} [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
    [IsTopologicalGroup W] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

/-- Keep the inverse coordinate as well, so the closure of the image stays
inside a compact subgroup of the units. -/
theorem lift_monoid {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [T2Space M] [TotallyDisconnectedSpace M]
    (i : W →* G) (hi : DenseRange i) (hlift : FiniteLift i)
    (R : W →* M) (hc : Continuous R)
    (hK : ∃ K : Set M, IsCompact K ∧ ∀ w, R w ∈ K) :
    ∃ F : G → M, Continuous F ∧ ∀ w, F (i w) = R w := by
  obtain ⟨K, hK, hk⟩ := hK
  let r := R.toHomUnits
  let H := r.range.topologicalClosure
  have hr : Continuous r := Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩
  have hcompact : IsCompact (Units.embedProduct M ⁻¹' (K ×ˢ (MulOpposite.op '' K))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hK.prod (hK.image MulOpposite.continuous_op))
  have hH : IsCompact (H : Set Mˣ) := by
    apply hcompact.of_isClosed_subset r.range.isClosed_topologicalClosure
    apply closure_minimal _ hcompact.isClosed
    rintro _ ⟨w,rfl⟩
    exact ⟨hk w, _, hk w⁻¹, rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hv : Continuous (fun x : H => (x.val : M)) := Units.continuous_val.comp continuous_subtype_val
  have : TotallyDisconnectedSpace H := by
    refine ⟨fun s _ hs x hx y hy => Subtype.ext (Units.ext ?_)⟩
    exact (hs.image _ hv.continuousOn).subsingleton ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  let b := r.codRestrict H fun w => r.range.le_topologicalClosure ⟨w,rfl⟩
  have hb : Continuous b := hr.subtype_mk _
  obtain ⟨u, hu, hw⟩ := lift_compact i hi hlift b hb
  exact ⟨fun g => ((u g).val : M), hv.comp hu,
    fun w => congrArg (fun x : H => (x.val : M)) (hw w)⟩

theorem extend_entry {l : ℕ} [Fact l.Prime] {k : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] {n : ℕ}
    (i : W →* G) (hi : DenseRange i) (hlift : FiniteLift i)
    (R : W →* Matrix (Fin n) (Fin n) k) (hc : Continuous R)
    (hK : ∃ K : Set (Matrix (Fin n) (Fin n) k), IsCompact K ∧ ∀ w, R w ∈ K)
    (a b : Fin n) : ∃ F : G → k, Continuous F ∧ ∀ w, F (i w) = R w a b := by
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (ultra l k)
  have : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) k) := by
    refine ⟨fun s _ hs x hx y hy => ?_⟩
    ext i j
    exact (hs.image _ (continuous_id.matrix_elem i j).continuousOn).subsingleton
      ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  obtain ⟨F,hF,h⟩ := lift_monoid i hi hlift R hc hK
  exact ⟨fun g => F g a b, hF.matrix_elem a b,
    fun w => congrArg (fun X : Matrix (Fin n) (Fin n) k => X a b) (h w)⟩

end WeilDensityComparison
end

section
namespace WeilDensityComparison

theorem unit_powers_compact {l : ℕ} [Fact l.Prime] {k : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    (x : k) (hx : ‖x‖ = 1) : ∃ K : Set k, IsCompact K ∧ ∀ a : ℤ, x ^ a ∈ K := by
  let L := IntermediateField.adjoin (Padic l) ({x} : Set k)
  let U : Submodule (Padic l) k := L.toSubalgebra.toSubmodule
  have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self (Padic l) x
  have hxi : IsIntegral (Padic l) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hdim : FiniteDimensional (Padic l) U := IntermediateField.adjoin.finiteDimensional hxi
  have hprop : ProperSpace U := FiniteDimensional.proper (Padic l) U
  refine ⟨Subtype.val '' Metric.closedBall (0 : U) 1,
    (isCompact_closedBall _ _).image continuous_subtype_val, ?_⟩
  intro a
  have ha : x ^ a ∈ U := L.toSubfield.zpow_mem hxL a
  refine ⟨⟨x ^ a, ha⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x ^ a‖ ≤ 1
  rw [norm_zpow, hx, one_zpow]

end WeilDensityComparison
end
