import Mathlib
import Conjectures.BookProblems.BookProblem461

/-!
# A zero-dimensional perfect preimage

P. Nyikos, *Generalized Kurepa and MAD Families and Topology*, Problem 8, p. 11.
The Hausdorff convention is on p. 1. See https://people.math.sc.edu/nyikos/Ku.pdf.

We use the full trace atlas and the Boolean patches of BookProblem461.
For the paper problem and its irreducible strengthening we close the graph of the
membership vectors in the product with the original space. The first projection
is proper and onto. The second separates points and sends each compact subset
into one metrizable Boolean patch. In particular no global countability or
ω-boundedness hypothesis is needed to obtain the perfect map. For infinite
weight, restriction to a minimal closed domain preserves the weight as well.
Below the continuum the identity on X suffices. In all cases the source can
have the cardinality of X. We developed this synthesis with Codex using the
public Goldbach solution to
Book Problem 461, https://www.goldbach.tech/api/v1/tasks/L-book-problems-book-problem-461 .
For the forward patch principle see Nyikos, Theorem 1.2. For background
on zero-dimensional perfect maps compare A. V. Arhangel'skii, Mappings
and spaces, §5, and van Mill and Woods (1982), Lemmas 1.4 and 1.5.
-/

/-!
# Minimal closed restrictions of proper surjections

Compactness is needed only on individual fibers. No separation, compactness or
nonemptiness assumptions on the ambient spaces are necessary.
-/

/-!
# Cardinal bounds for locally compact spaces and proper maps

Below the continuum a locally compact Hausdorff space has a clopen basis.
At or above the continuum a proper surjection preserves cardinality provided
the compact subspaces of its domain are metrizable.
-/

namespace PerfectSize

open Cardinal TopologicalSpace

/-- Complete regularity descends from the one-point compactification. -/
theorem zeroDimensionalSpace_of_mk_lt_continuum {X : Type} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] (hX : mk X < continuum) :
    ZeroDimensionalSpace X := by
  have : CompletelyRegularSpace X :=
    (OnePoint.isOpenEmbedding_coe (X := X)).isInducing.completelyRegularSpace
  exact CompletelyRegularSpace.zeroDimensionalSpace_of_cardinalMk_lt_continuum hX

/-- A compact metrizable space embeds in the Hilbert cube. -/
private theorem mk_le_continuum (K : Type) [TopologicalSpace K] [CompactSpace K]
    [MetrizableSpace K] : mk K ≤ continuum := by
  let := metrizableSpaceMetric K
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := K)
  calc
    mk K ≤ mk (ℕ → unitInterval) := mk_le_of_injective hf.injective
    _ = continuum := by
      rw [mk_arrow, lift_id, lift_id, mk_unitInterval, mk_nat, continuum_power_aleph0]

/-- The fibers are compact and metrizable, so each adds at most continuum many
points to the sum over the target. -/
theorem mk_eq_of_isProperMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : continuum ≤ mk X) {p : Y → X} (hp : IsProperMap p) (hs : Function.Surjective p)
    (hY : ∀ K : Set Y, IsCompact K → MetrizableSpace K) : mk Y = mk X := by
  refine le_antisymm ?_ (mk_le_of_surjective hs)
  calc
    mk Y ≤ mk X * continuum := by
      refine mk_le_mk_mul_of_mk_preimage_le p fun x ↦ ?_
      have hK : IsCompact (p ⁻¹' {x}) := hp.isCompact_preimage isCompact_singleton
      have := isCompact_iff_compactSpace.mp hK
      have := hY _ hK
      exact mk_le_continuum _
    _ = mk X := mul_eq_left (aleph0_le_continuum.trans hX) hX continuum_ne_zero

end PerfectSize

namespace MinimalPerfect

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

/-- A proper map preserves intersections of nonempty downward directed families
of closed sets. -/
theorem image_iInter_of_directed (hp : IsProperMap p) {ι : Type*} [Nonempty ι]
    (F : ι → Set Y) (hF : ∀ i, IsClosed (F i)) (hd : Directed (· ⊇ ·) F) :
    p '' (⋂ i, F i) = ⋂ i, p '' F i := by
  refine Subset.antisymm (subset_iInter fun i ↦ image_mono (iInter_subset F i)) ?_
  intro x hx
  by_contra h
  have hdis : Disjoint (p ⁻¹' {x}) (⋂ i, F i) :=
    disjoint_left.mpr fun y hy hF' ↦ h ⟨y, hF', hy⟩
  obtain ⟨i, hi⟩ := (hp.isCompact_preimage isCompact_singleton).elim_directed_family_closed
    F hF hdis hd
  obtain ⟨y, hy, he⟩ := mem_iInter.mp hx i
  exact disjoint_left.mp hi (show y ∈ p ⁻¹' {x} from he) hy

/-- Every proper surjection restricts to a proper surjection on a closed set
which has no smaller closed subset mapping onto the target. -/
theorem restrict_surjection (hp : IsProperMap p) (hs : Function.Surjective p) :
    ∃ C : Set Y, IsClosed C ∧
      let q : C → X := fun y ↦ p y.val
      Function.Surjective q ∧ IsProperMap q ∧
        ∀ A : Set C, IsClosed A → q '' A = univ → A = univ := by
  let S := {C : Set Y | IsClosed C ∧ p '' C = univ}
  have hu : univ ∈ S := ⟨isClosed_univ, (image_univ.trans hs.range_eq)⟩
  obtain ⟨C, -, hmin⟩ := zorn_superset_nonempty S (fun c hc hchain hne ↦ by
    have : Nonempty c := nonempty_coe_sort.mpr hne
    have hrev : IsChain (· ≥ ·) c := hchain.symm
    have hclosed : ∀ A ∈ c, IsClosed A := fun A hA ↦ (hc hA).1
    refine ⟨⋂₀ c, ⟨isClosed_sInter hclosed, ?_⟩, fun _ hA ↦ sInter_subset_of_mem hA⟩
    rw [sInter_eq_iInter, image_iInter_of_directed hp Subtype.val
      (fun A : c ↦ hclosed _ A.property) hrev.directedOn.directed_val]
    exact eq_univ_of_forall fun x ↦ mem_iInter.mpr fun A ↦
      (hc A.property).2.symm ▸ mem_univ x) univ hu
  obtain ⟨hC, honto⟩ := hmin.prop
  refine ⟨C, hC, ?_, hp.restrict hC, ?_⟩
  · intro x
    obtain ⟨y, hy, he⟩ := honto.symm ▸ mem_univ x
    exact ⟨⟨y, hy⟩, he⟩
  · intro A hA hq
    have hmem : Subtype.val '' A ∈ S :=
      ⟨hC.isProperMap_subtypeVal.isClosedMap A hA, (image_image p Subtype.val A).trans hq⟩
    have hle : C ⊆ Subtype.val '' A :=
      hmin.le_of_le hmem (image_subset_iff.mpr fun y _ ↦ y.property)
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨z, hz, he⟩ := hle y.property
    exact Subtype.ext he ▸ hz

/-- Every lift of a dense subset through an irreducible closed map has dense range.
The lift need not be continuous. -/
theorem denseRange_lift (hp : IsClosedMap p)
    (hmin : ∀ A : Set Y, IsClosed A → p '' A = univ → A = univ)
    {D : Set X} (hD : Dense D) (f : D → Y) (hf : ∀ d, p (f d) = d.val) :
    DenseRange f := by
  refine denseRange_iff_closure_range.mpr (hmin _ isClosed_closure ?_)
  refine (hp _ isClosed_closure).dense_iff.mp (hD.mono ?_)
  intro x hx
  exact ⟨f ⟨x, hx⟩, subset_closure (mem_range_self _), hf ⟨x, hx⟩⟩

end MinimalPerfect

open Set TopologicalSpace Topology Atlas461 NyikosForward461

namespace NyikosPreimage

noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- The membership vector need not vary continuously, so take the graph closure. -/
def graph (A : Atlas X) : Set (X × (A.F → Bool)) :=
  range fun x : X => (x, evalF A.F x)

abbrev Resolution (A : Atlas X) := ↥(closure (graph A))

def project (A : Atlas X) (z : Resolution A) : X := z.val.1

def code (A : Atlas X) (z : Resolution A) : A.F → Bool := z.val.2

lemma onto (A : Atlas X) : Function.Surjective (project A) := by
  intro x
  exact ⟨⟨(x, evalF A.F x), subset_closure (mem_range_self x)⟩, rfl⟩

lemma proper (A : Atlas X) : IsProperMap (project A) :=
  isProperMap_fst_of_compactSpace.comp isClosed_closure.isProperMap_subtypeVal

lemma continuous_code (A : Atlas X) : Continuous (code A) :=
  continuous_snd.comp continuous_subtype_val

variable {A : Atlas X}

lemma code_mem (z : Resolution A) : code A z ∈ closure (range (evalF A.F)) := by
  have hm : MapsTo Prod.snd (graph A) (range (evalF A.F)) := by
    rintro _ ⟨x, rfl⟩
    exact mem_range_self x
  exact hm.closure continuous_snd z.property

/-- An open region on which a bit is constant keeps that bit on its entire preimage. -/
lemma forced {U : Set X} (hu : IsOpen U) {i : A.F} {b : Bool}
    (h : ∀ x ∈ U, evalF A.F x i = b) {z : Resolution A} (hz : project A z ∈ U) :
    code A z i = b := by
  let S : Set (X × (A.F → Bool)) := (Prod.fst ⁻¹' U)ᶜ ∪ {w | w.2 i = b}
  have hc : IsClosed S :=
    (hu.preimage continuous_fst).isClosed_compl.union
      (isClosed_eq ((continuous_coord i).comp continuous_snd) continuous_const)
  have hs : graph A ⊆ S := by
    rintro _ ⟨x, rfl⟩
    exact or_iff_not_imp_left.mpr fun hn => h x (not_not.mp hn)
  exact (closure_minimal hs hc z.property).resolve_left fun hn => hn hz

/-- Compact support lets us apply the atlas trace bound to the patch itself. -/
lemma small_patch (i : A.F) : (cut i.val A.F).Countable := by
  obtain ⟨D, hd, hi, hu⟩ := A.supp _ i.property
  refine ((A.small D hd hu).image fun t => i.val ∩ t).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨D ∩ p, ⟨p, hp, rfl⟩, ?_⟩
  exact (inter_assoc i.val D p).symm.trans
    (congrArg (· ∩ p) (inter_eq_self_of_subset_left hi))

variable [LocallyCompactSpace X]

/-- The atlas affords one positive bit over an entire compact set, with its
underlying patch confined to any prescribed open neighborhood. -/
lemma positive (hA : A.U = univ) {K U : Set X} (hk : IsCompact K) (hu : IsOpen U)
    (hku : K ⊆ U) :
    ∃ i : A.F, i.val ⊆ U ∧ ∀ z : Resolution A, project A z ∈ K → code A z i = true := by
  obtain ⟨D, hd, hkd, hdu⟩ := exists_compact_between hk hu hku
  obtain ⟨p, hp, hdp, hpu⟩ := A.patch D U hd (by rw [hA]; exact subset_univ _) hu hdu
  let i : A.F := ⟨p, hp⟩
  refine ⟨i, hpu, fun z hz => forced isOpen_interior ?_ (hkd hz)⟩
  intro x hx
  exact (eval_true x i).mpr (hdp (interior_subset hx))

variable [T2Space X]

/-- Distinct first projections can be separated by one bit. -/
lemma code_injective (hA : A.U = univ) : Function.Injective (code A) := by
  intro z w he
  refine Subtype.ext (Prod.ext ?_ he)
  change project A z = project A w
  by_contra hne
  obtain ⟨U, V, hu, hv, hz, hw, hd⟩ := t2_separation hne
  obtain ⟨i, hi, h⟩ := positive hA isCompact_singleton hu (singleton_subset_iff.mpr hz)
  have hw' : code A w i = false := by
    refine forced hv ?_ hw
    intro x hx
    exact Bool.eq_false_iff.mpr fun e => disjoint_left.mp hd (hi ((eval_true x i).mp e)) hx
  exact Bool.eq_false_iff.mp hw' ((congrFun he i).symm.trans (h z (mem_singleton _)))

lemma zero_dimensional (hA : A.U = univ) : ZeroDimensionalSpace (Resolution A) := by
  have : LocallyCompactSpace (Resolution A) := isClosed_closure.locallyCompactSpace
  have : TotallyDisconnectedSpace (Resolution A) :=
    ⟨isTotallyDisconnected_of_image (continuous_code A).continuousOn (code_injective hA)
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  infer_instance

/-- The code embeds each compactum in a single metrizable Boolean patch. -/
lemma compact_metrizable (hA : A.U = univ) {K : Set (Resolution A)} (hk : IsCompact K) :
    MetrizableSpace K := by
  obtain ⟨i, -, hi⟩ := positive hA (hk.image (proper A).continuous) isOpen_univ (subset_univ _)
  have bit (z : K) : code A z.val i = true := hi z.val (mem_image_of_mem _ z.property)
  let f : K → ↥(patch i) := fun z =>
    ⟨⟨code A z.val, code_mem z.val, i, bit z⟩, bit z⟩
  have hf : Continuous f :=
    (((continuous_code A).comp continuous_subtype_val).subtype_mk
      (fun z : K => show code A z.val ∈ carrier A.F from ⟨code_mem z.val, i, bit z⟩)).subtype_mk
      (fun z => bit z)
  have hinj : Function.Injective f := by
    intro z w he
    exact Subtype.ext (code_injective hA (congrArg (fun v : ↥(patch i) => v.val.val) he))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : MetrizableSpace ↥(patch i) := patch_metrizable i (small_patch i)
  exact (hf.isClosedEmbedding hinj).isEmbedding.metrizableSpace

lemma locally_metrizable (hA : A.U = univ) : LocalMetric (Resolution A) := by
  have : LocallyCompactSpace (Resolution A) := isClosed_closure.locallyCompactSpace
  intro z
  obtain ⟨K, hk, hz, -⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_univ (subset_univ _)
  have : MetrizableSpace K := compact_metrizable hA hk
  exact ⟨interior K, hz (mem_singleton _), isOpen_interior,
    (IsEmbedding.inclusion (interior_subset (s := K))).metrizableSpace⟩

open Cardinal

omit [LocallyCompactSpace X] [T2Space X] in
/-- Finite unions of basic opens containing an entire fiber give a base downstairs. -/
lemma weight_le_of_perfect {Y : Type} [TopologicalSpace Y] {p : Y → X}
    (hs : Function.Surjective p) (hp : IsProperMap p) {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ)
    (hw : Weight X κ) {B : Set (Set Y)} (hb : IsTopologicalBasis B) : κ ≤ Cardinal.mk B := by
  classical
  let W (t : Finset B) := ⋃ b ∈ t, b.val
  let V (t : Finset B) := (p '' (W t)ᶜ)ᶜ
  have mem (t : Finset B) (x : X) : x ∈ V t ↔ p ⁻¹' {x} ⊆ W t := by
    constructor
    · intro hx y hy
      exact Classical.byContradiction fun hn => hx ⟨y, hn, hy⟩
    · rintro h ⟨y, hy, e⟩
      exact hy (h e)
  have basis : IsTopologicalBasis (range V) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have ho : IsOpen (W t) := isOpen_iUnion fun b => isOpen_iUnion fun _ => hb.isOpen b.property
      exact (hp.isClosedMap _ ho.isClosed_compl).isOpen_compl
    intro x U hx hu
    let S : Set B := {b | b.val ⊆ p ⁻¹' U}
    have cover : p ⁻¹' {x} ⊆ ⋃ b ∈ S, b.val := by
      intro y hy
      have hy' : y ∈ p ⁻¹' U := by
        change p y ∈ U
        rwa [show p y = x from hy]
      obtain ⟨b, h, hyb, hbu⟩ := hb.exists_subset_of_mem_open hy' (hu.preimage hp.continuous)
      exact mem_iUnion₂.mpr ⟨⟨b, h⟩, hbu, hyb⟩
    obtain ⟨T, hT, hf, hc⟩ :=
      (hp.isCompact_preimage (isCompact_singleton (x := x))).elim_finite_subcover_image
        (b := S) (c := Subtype.val) (fun b _ => hb.isOpen b.property) cover
    refine ⟨V hf.toFinset, mem_range_self _, (mem _ _).mpr ?_, ?_⟩
    · simpa only [W, Set.Finite.mem_toFinset] using hc
    intro x' hx'
    obtain ⟨y, rfl⟩ := hs x'
    obtain ⟨b, hbt, hyb⟩ := mem_iUnion₂.mp ((mem _ _).mp hx' (show y ∈ p ⁻¹' {p y} from rfl))
    exact hT (hf.mem_toFinset.mp hbt) hyb
  have hle : κ ≤ Cardinal.mk (Finset B) := (hw.2 ⟨_, basis, rfl⟩).trans mk_range_le
  rcases finite_or_infinite B with h | h
  · exact ((hk.trans hle).not_gt mk_lt_aleph0).elim
  · exact hle.trans_eq (mk_finset_of_infinite B)

/-- A minimum base gives a cover by relatively compact sets. Their preimages
have countable bases because their closures lie in compact metrizable spaces. -/
lemma same_weight (hA : A.U = Set.univ) {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ) (hw : Weight X κ) :
    Weight (Resolution A) κ := by
  have lower : ∀ {B : Set (Set (Resolution A))}, IsTopologicalBasis B → κ ≤ Cardinal.mk B :=
    fun hb => weight_le_of_perfect (onto A) (proper A) hk hw hb
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hb, rfl⟩ := hw.1
    let I := {b : B // IsCompact (closure b.val)}
    let V (i : I) := project A ⁻¹' i.val.val
    have ho (i : I) : IsOpen (V i) := (hb.isOpen i.val.property).preimage (proper A).continuous
    have hc : ⋃ i, V i = Set.univ := by
      apply iUnion_eq_univ_iff.mpr
      intro z
      obtain ⟨C, hC, hz, -⟩ := exists_compact_between (isCompact_singleton (x := project A z))
        isOpen_univ (subset_univ _)
      obtain ⟨b, h, hzb, hbC⟩ := hb.exists_subset_of_mem_open (hz (mem_singleton _)) isOpen_interior
      exact ⟨⟨⟨b, h⟩, hC.closure_of_subset (hbC.trans interior_subset)⟩, hzb⟩
    have hsc (i : I) : SecondCountableTopology (V i) := by
      have hK := (proper A).isCompact_preimage i.property
      have : CompactSpace ↥(project A ⁻¹' closure i.val.val) := isCompact_iff_compactSpace.mp hK
      have : MetrizableSpace ↥(project A ⁻¹' closure i.val.val) := compact_metrizable hA hK
      exact (IsEmbedding.inclusion (preimage_mono (f := project A)
        (subset_closure (s := i.val.val)))).secondCountableTopology
    let D (i : I) := image (Subtype.val : V i → Resolution A) '' countableBasis (V i)
    have hd : IsTopologicalBasis (⋃ i, D i) :=
      isTopologicalBasis_of_cover ho hc fun i => isBasis_countableBasis (V i)
    refine ⟨_, hd, le_antisymm ?_ (lower hd)⟩
    refine (mk_iUnion_le D).trans (Cardinal.mul_le_of_le hk (mk_subtype_le _) ?_)
    exact ciSup_le' fun i => (le_aleph0_iff_set_countable.mpr
      ((countable_countableBasis (V i)).image _)).trans hk
  · rintro _ ⟨B, hb, rfl⟩
    exact lower hb

end

end NyikosPreimage

namespace NyikosPreimage

open Cardinal hiding univ
open scoped Cardinal

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- An arbitrary subspace inherits local metrizability. -/
lemma metric_subspace (h : LocalMetric Z) (C : Set Z) : LocalMetric C := by
  intro x
  obtain ⟨U,xu,ho,hm⟩ := h x.val
  let W : Set C := Subtype.val ⁻¹' U
  let j (w : W) : U := ⟨w.val.val,w.property⟩
  have embed : IsEmbedding ((Subtype.val : C → Z) ∘ (Subtype.val : W → C)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have e : IsEmbedding j := IsEmbedding.of_comp
    (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk
      (fun w : W => show w.val.val ∈ U from w.property))
    continuous_subtype_val embed
  exact ⟨W,xu,ho.preimage continuous_subtype_val,e.metrizableSpace⟩

/-- The same weight bound survives restriction to any surjective closed part. -/
lemma retained_weight {C : Set Z} {p : C → X} (hs : Function.Surjective p)
    (hp : IsProperMap p) {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ)
    (hx : Weight X κ) (hz : Weight Z κ) : Weight C κ := by
  have lower : ∀ {B : Set (Set C)}, IsTopologicalBasis B → κ ≤ mk B :=
    fun b => weight_le_of_perfect hs hp hk hx b
  obtain ⟨B,hB,rfl⟩ := hz.1
  have h := isTopologicalBasis_subtype hB (fun z => z ∈ C)
  exact ⟨⟨_,h,le_antisymm mk_image_le (lower h)⟩,by
    rintro _ ⟨D,b,rfl⟩
    exact lower b⟩

/-- One irreducible perfect preimage for both parts of Nyikos's question,
with no regularity requirement on the infinite weight. -/
theorem minimal_perfect [T2Space X] [LocallyCompactSpace X] (hm : LocalMetric X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
      T2Space Y ∧ LocallyCompactSpace Y ∧ LocalMetric Y ∧ ZeroDimensionalSpace Y ∧
      Function.Surjective p ∧ IsProperMap p ∧
      (∀ S : Set Y, IsClosed S → p '' S = univ → S = univ) ∧
      mk Y = mk X ∧ (OmegaBound X → OmegaBound Y) ∧
      (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → Weight X κ → Weight Y κ) := by
  rcases lt_or_ge (mk X) continuum with small|big
  · refine ⟨X,inferInstance,id,inferInstance,inferInstance,hm,
      PerfectSize.zeroDimensionalSpace_of_mk_lt_continuum small,
      Function.surjective_id,isProperMap_id,?_,rfl,id,fun _ _ h => h⟩
    intro S _ e
    simpa using e
  obtain ⟨A,hA⟩ := Atlas.full (charts_of_metric hm)
  have : LocallyCompactSpace (Resolution A) := isClosed_closure.locallyCompactSpace
  have : ZeroDimensionalSpace (Resolution A) := zero_dimensional hA
  obtain ⟨C,hC,s,p,m⟩ := MinimalPerfect.restrict_surjection (proper A) (onto A)
  refine ⟨C,inferInstance,_,inferInstance,hC.locallyCompactSpace,
    metric_subspace (locally_metrizable hA) C, inferInstance,s,p,m,?_,?_,?_⟩
  · have es := PerfectSize.mk_eq_of_isProperMap big (proper A) (onto A)
      (fun _ h => compact_metrizable hA h)
    exact le_antisymm ((mk_set_le C).trans_eq es) (mk_le_of_surjective s)
  · intro hb a ha
    have hc := p.isCompact_preimage (hb _ (ha.image (fun c : C => project A c.val)))
    exact hc.closure_of_subset fun _ hx => subset_closure (mem_image_of_mem _ hx)
  · intro κ hk hx
    exact retained_weight s p hk hx (same_weight hA hk hx)

end NyikosPreimage

theorem Conjectures.BookProblems.NyikosPerfectResolution : (by
  classical
  exact
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      (∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ TopologicalSpace.MetrizableSpace U) →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
        T2Space Y ∧ LocallyCompactSpace Y ∧
        (∀ y : Y, ∃ V : Set Y, y ∈ V ∧ IsOpen V ∧ TopologicalSpace.MetrizableSpace V) ∧
        ZeroDimensionalSpace Y ∧ Function.Surjective p ∧ IsProperMap p ∧
        (∀ S : Set Y, IsClosed S → p '' S = Set.univ → S = Set.univ) ∧
        Cardinal.mk Y = Cardinal.mk X ∧
        ((∀ s : Set X, s.Countable → IsCompact (closure s)) →
          ∀ s : Set Y, s.Countable → IsCompact (closure s)) ∧
        (∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
          IsLeast {c | ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
            Cardinal.mk B = c} κ →
          IsLeast {c | ∃ B : Set (Set Y), TopologicalSpace.IsTopologicalBasis B ∧
            Cardinal.mk B = c} κ)) := by
  intro X _ _ _ hm
  exact NyikosPreimage.minimal_perfect hm
