import Conjectures.Bsd.PortNeutralUnitary.A32

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- WeakLimit.Portmanteau.lean
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {ι : Type*}
open TopologicalSpace BoundedContinuousFunction
variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
namespace ContinuitySet
variable {μ : Measure α} {s : Set α}

lemma piSystem (μ : Measure α) : IsPiSystem {s | ContinuitySet μ s} :=
  fun _ hs _ ht _ ↦ inter hs ht

lemma of_ac (h : ContinuitySet μ s) {ν : Measure α} (hac : ν ≪ μ) :
    ContinuitySet ν s :=
  ⟨h.measurableSet, hac h.null⟩

lemma preimage_ae [OpensMeasurableSpace β] {f : α → β} {t : Set β}
    (h : ContinuitySet (μ.map f) t) (hm : Measurable f) (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    ContinuitySet μ (f ⁻¹' t) := by
  refine ⟨hm h.measurableSet, ?_⟩
  have he := h.null
  rw [Measure.map_apply hm isClosed_frontier.measurableSet] at he
  refine measure_mono_null_ae ?_ he
  filter_upwards [hc] with x hx
  intro hx'
  change f x ∈ frontier t
  change x ∈ frontier (f ⁻¹' t) at hx'
  rw [frontier, Set.mem_sdiff, mem_closure_iff_frequently,
    mem_interior_iff_mem_nhds] at hx' ⊢
  exact ⟨fun hn ↦ hx'.1 (hx.eventually hn), fun hi ↦ hx'.2 (hx hi)⟩

lemma preimage [OpensMeasurableSpace α] [BorelSpace β] {f : α → β} {t : Set β}
    (h : ContinuitySet (μ.map f) t) (hf : Continuous f) :
    ContinuitySet μ (f ⁻¹' t) :=
  h.preimage_ae hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt)
variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma exists_iInter (μ : Measure α) [SFinite μ] (hs : IsClosed s) :
    ∃ t : ℕ → Set α, s = ⋂ n, t n ∧ ∀ n, ContinuitySet μ (t n) := by
  let := pseudoMetrizableSpacePseudoMetric α
  obtain ⟨r, hr, hp⟩ := exists_null_frontiers_thickening μ s
  refine ⟨_, ?_, fun n ↦ ⟨Metric.isOpen_thickening.measurableSet, (hp n).2⟩⟩
  refine hs.closure_eq.symm.trans <| (Metric.closure_eq_iInter_thickening' s (range r)
    (range_subset_iff.mpr fun n ↦ (hp n).1) ?_).trans ?_
  · intro ε he
    obtain ⟨n, hn⟩ := (hr.eventually_lt_const he).exists
    exact ⟨r n, mem_range_self n, (hp n).1, hn.le⟩
  · ext; simp

lemma exists_iUnion (μ : Measure α) [SFinite μ] (hs : IsOpen s) :
    ∃ t : ℕ → Set α, s = ⋃ n, t n ∧ ∀ n, ContinuitySet μ (t n) := by
  obtain ⟨t, ht, hc⟩ := exists_iInter μ hs.isClosed_compl
  exact ⟨fun n ↦ (t n)ᶜ, by rw [← compl_iInter, ← ht, compl_compl], fun n ↦ (hc n).compl⟩

lemma generate (μ : Measure α) [SFinite μ] :
    ‹MeasurableSpace α› = MeasurableSpace.generateFrom {s | ContinuitySet μ s} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h ↦ measurableSet h)
  refine BorelSpace.measurable_eq.le.trans ?_
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
  obtain ⟨t, rfl, h⟩ := exists_iInter μ hs
  exact MeasurableSet.iInter fun n ↦ MeasurableSpace.measurableSet_generateFrom (h n)
end ContinuitySet
namespace WeakLimit
variable {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}

lemma unique [PseudoMetrizableSpace α] [BorelSpace α] [l.NeBot] {ρ : Measure α}
    (h : WeakLimit l μ ν) (h' : WeakLimit l μ ρ) : ν = ρ := by
  have := h.finite
  have := h'.finite
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ)
    (ContinuitySet.generate (ν + ρ)) (ContinuitySet.piSystem _)
    (iUnion_const _) (fun _ ↦ ContinuitySet.univ) (fun _ ↦ measure_ne_top _ _) fun s hs ↦ ?_
  change ContinuitySet _ _ at hs
  exact tendsto_nhds_unique (h.apply hs.left) (h'.apply hs.right)

lemma map_ae [OpensMeasurableSpace β] (h : WeakLimit l μ ν)
    {f : α → β} (hm : Measurable f) (hc : ∀ᵐ x ∂ν, ContinuousAt f x) :
    WeakLimit l (fun i ↦ (μ i).map f) (ν.map f) := by
  have := h.finite
  refine ⟨inferInstance, fun hs ↦ ?_⟩
  simp only [Measure.map_apply hm hs.measurableSet]
  exact h.apply (hs.preimage_ae hm hc)

lemma map [OpensMeasurableSpace α] [BorelSpace β] (h : WeakLimit l μ ν)
    {f : α → β} (hf : Continuous f) :
    WeakLimit l (fun i ↦ (μ i).map f) (ν.map f) :=
  h.map_ae hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt)

lemma of_finiteMeasure [PseudoMetrizableSpace α] [BorelSpace α]
    {m : ι → FiniteMeasure α} {n : FiniteMeasure α} (h : Tendsto m l (𝓝 n)) :
    WeakLimit l (fun i ↦ (m i : Measure α)) n := by
  refine ⟨inferInstance, fun {s} hs ↦ (tendsto_iff_ultrafilter ..).mpr fun u hu ↦ ?_⟩
  let p (s : Set α) := (u.map (fun i ↦ (m i : Measure α) s)).lim
  have hp (s) : Tendsto (fun i ↦ (m i : Measure α) s) u (𝓝 (p s)) :=
    Ultrafilter.le_nhds_lim _
  have hmn := h.mono_left hu
  have le (t) (ht : ContinuitySet n t) : p t ≤ (n : Measure α) t := by
    rw [← (hp t).limsup_eq, ← measure_closure_of_null_frontier ht.null]
    exact LE.le.trans
      (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono subset_closure))
      (FiniteMeasure.limsup_measure_closed_le_of_tendsto hmn isClosed_closure)
  have ge : (n : Measure α) s ≤ p s := by
    apply ENNReal.le_of_add_le_add_right (measure_ne_top (n : Measure α) sᶜ)
    rw [measure_add_measure_compl hs.measurableSet]
    refine le_trans ?_ (add_le_add le_rfl (le _ hs.compl))
    apply le_of_eq
    refine tendsto_nhds_unique ?_ ((hp s).add (hp sᶜ))
    simp only [measure_add_measure_compl hs.measurableSet, ← FiniteMeasure.ennreal_mass]
    exact (ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp hmn
  rw [le_antisymm ge (le s hs)]
  exact hp s

omit [TopologicalSpace α] in
lemma exists_finiteMeasure (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i)) :
    ∃ m : ι → FiniteMeasure α, μ =ᶠ[l] fun i ↦ (m i : Measure α) := by
  classical
  exact ⟨fun i ↦ if h : IsFiniteMeasure (μ i) then ⟨μ i,h⟩ else 0,
    hfin.mono fun i hi ↦ by dsimp only; erw [dite_eq_left hi] <;> rfl⟩

private lemma exists_tendsto_compact [MetrizableSpace α] [BorelSpace α] [CompactSpace α]
    {u : Ultrafilter ι} {m : ι → FiniteMeasure α} {c : ℝ≥0}
    (h : ∀ᶠ i in u, (m i : Measure α) univ ≤ c) :
    ∃ n, Tendsto m u (𝓝 n) := by
  obtain ⟨n, _, hn⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace α c).ultrafilter_le_nhds
      (u.map m) (le_principal_iff.mpr (h.mono fun i hi ↦
        ENNReal.coe_le_coe.mp (FiniteMeasure.ennreal_mass.trans_le hi)))
  exact ⟨n,hn⟩

lemma exists_compact [MetrizableSpace α] [BorelSpace α] [CompactSpace α]
    {u : Ultrafilter ι} {c : ℝ≥0} (h : ∀ᶠ i in u, μ i univ ≤ c) :
    ∃ ν, WeakLimit u μ ν := by
  obtain ⟨m, he⟩ := exists_finiteMeasure (μ := μ)
    (h.mono fun _ hi ↦ ⟨hi.trans_lt ENNReal.coe_lt_top⟩)
  obtain ⟨n, hn⟩ := exists_tendsto_compact (m := m)
    ((he.and h).mono fun _ hh ↦ hh.1 ▸ hh.2)
  exact ⟨_, (of_finiteMeasure hn).congr he.symm⟩

lemma eventually_le (h : WeakLimit l μ ν) : ∃ c : ℝ≥0, ∀ᶠ i in l, μ i univ ≤ c := by
  have := h.finite
  obtain ⟨c, hc⟩ := exists_between (measure_lt_top ν univ)
  exact ⟨c.toNNReal, by rw [ENNReal.coe_toNNReal hc.2.ne]; exact (h.apply .univ).eventually_le_const hc.1⟩

private lemma compact_tendsto [MetrizableSpace α] [BorelSpace α] [CompactSpace α]
    {m : ι → FiniteMeasure α} {n : FiniteMeasure α}
    (h : WeakLimit l (fun i ↦ (m i : Measure α)) n) : Tendsto m l (𝓝 n) := by
  obtain ⟨c,hc⟩ := h.eventually_le
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨p,hp⟩ := exists_tendsto_compact (u := u) (m := m) (hc.filter_mono hu)
  have : p = n := Subtype.ext <| (of_finiteMeasure hp).unique (h.monotone hu)
  exact this ▸ hp

lemma tendsto [OpensMeasurableSpace α] {m : ι → FiniteMeasure α} {n : FiniteMeasure α}
    (h : WeakLimit l (fun i ↦ (m i : Measure α)) n) : Tendsto m l (𝓝 n) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : α → Icc (-‖f‖) ‖f‖ := fun x ↦ ⟨f x, abs_le.mp (f.norm_coe_le_norm x)⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  let z := mkOfCompact (α := Icc (-‖f‖) ‖f‖) ⟨Subtype.val, continuous_subtype_val⟩
  have eq (p : FiniteMeasure α) :
      ∫ x, f x ∂p = ∫ y, z y ∂(p.map g) := by
    rw [FiniteMeasure.toMeasure_map,
      integral_map hg.measurable.aemeasurable z.continuous.aestronglyMeasurable]
    rfl
  simp_rw [eq]
  have hlim : Tendsto (fun i ↦ (m i).map g) l (𝓝 (n.map g)) :=
    compact_tendsto (by simpa only [FiniteMeasure.toMeasure_map] using h.map hg)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim z

lemma integral_bcf [OpensMeasurableSpace α] (h : WeakLimit l μ ν) (f : α →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨m, he⟩ := exists_finiteMeasure h.eventually_finite
  have hm := (h.congr he).tendsto (n := ⟨ν,h.finite⟩)
  refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm f).congr' ?_
  exact he.symm.mono fun _ eq ↦ by dsimp only at eq ⊢; rw [eq]

lemma of_integral_bcf [PseudoMetrizableSpace α] [BorelSpace α] [IsFiniteMeasure ν]
    (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i))
    (hint : ∀ f : α →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν))) :
    WeakLimit l μ ν := by
  obtain ⟨m,he⟩ := exists_finiteMeasure hfin
  refine (of_finiteMeasure (m := m) (n := ⟨ν,inferInstance⟩) ?_).congr he.symm
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    (hint f).congr' (he.mono fun _ eq ↦ ?_)
  rw [eq]

lemma integral_compact [OpensMeasurableSpace α] [CompactSpace α]
    (h : WeakLimit l μ ν) {f : α → ℝ} (hf : Continuous f) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) :=
  h.integral_bcf (mkOfCompact ⟨f,hf⟩)

lemma integral [OpensMeasurableSpace α] (h : WeakLimit l μ ν)
    {f : α → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) :=
  h.integral_bcf ⟨⟨f,hf⟩, C + C, fun x y ↦ (dist_le_norm_add_norm ..).trans
    (add_le_add (hb x) (hb y))⟩
variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma closed (h : WeakLimit l μ ν) {s} (hs : IsClosed s) :
    limsup (fun i ↦ μ i s) l ≤ ν s := by
  obtain ⟨m, he⟩ := exists_finiteMeasure h.eventually_finite
  have hm := (h.congr he).tendsto (n := ⟨ν,h.finite⟩)
  exact le_trans (limsup_le_limsup (he.mono fun i eq ↦
    le_of_eq <| congrArg (fun v : Measure α ↦ v s) eq))
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hs)

lemma isOpen (h : WeakLimit l μ ν) {s} (hs : IsOpen s) :
    ν s ≤ liminf (fun i ↦ μ i s) l := by
  rcases l.eq_or_neBot with rfl|hl
  · simp
  have := h.finite
  obtain ⟨t,rfl,ht⟩ := ContinuitySet.exists_iUnion ν hs
  rw [measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n ↦ ?_
  have hc : ContinuitySet ν (accumulate t n) := by
    induction n with
    | zero => simpa using ht 0
    | succ n ih => rw [accumulate_succ]; exact ih.union (ht _)
  rw [← (h.apply hc).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono (accumulate_subset_iUnion n))

lemma ae_closed [l.NeBot] (h : WeakLimit l μ ν) {s} (hs : IsClosed s)
    (hae : ∀ᶠ i in l, ∀ᵐ x ∂μ i, x ∈ s) : ∀ᵐ x ∂ν, x ∈ s := by
  rw [ae_iff]
  exact nonpos_iff_eq_zero.mp ((h.isOpen hs.isOpen_compl).trans
    (liminf_le_of_frequently_le <| hae.frequently.mono fun _ he ↦ (ae_iff.mp he).le))

omit [PseudoMetrizableSpace α] [BorelSpace α] in
lemma of_open_closed [IsFiniteMeasure ν]
    (ho : ∀ s, IsOpen s → ν s ≤ liminf (fun i ↦ μ i s) l)
    (hc : ∀ s, IsClosed s → limsup (fun i ↦ μ i s) l ≤ ν s) :
    WeakLimit l μ ν :=
  ⟨inferInstance, fun hs ↦ tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
    interior_subset subset_closure hs.null (ho _ isOpen_interior) (hc _ isClosed_closure)⟩

lemma exists_isCompact [T2Space α] {u : Ultrafilter ι} {c : ℝ≥0}
    (h : ∀ᶠ i in u, μ i univ ≤ c) {K : Set α} (hK : IsCompact K)
    (hs : ∀ᶠ i in u, ∀ᵐ x ∂μ i, x ∈ K) :
    ∃ ν, WeakLimit u μ ν := by
  obtain ⟨m,he⟩ := exists_finiteMeasure (μ := μ)
    (h.mono fun _ hi ↦ ⟨hi.trans_lt ENNReal.coe_lt_top⟩)
  obtain ⟨n, _, hn⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact c hK).ultrafilter_le_nhds
      (u.map m) (le_principal_iff.mpr (show
        ∀ᶠ i in u, (m i).mass ≤ c ∧ m i Kᶜ = 0 from by
          filter_upwards [he,h,hs] with i he hi hs
          rw [he] at hi hs
          exact ⟨ENNReal.coe_le_coe.mp (FiniteMeasure.ennreal_mass.trans_le hi),
            by simpa using (show (m i : Measure α) Kᶜ = 0 from ae_iff.mp hs)⟩))
  exact ⟨_, (of_finiteMeasure (m := m) (n := n) hn).congr he.symm⟩

omit [PseudoMetrizableSpace α] in
lemma of_map [PseudoMetrizableSpace β] [BorelSpace β]
    {f : α → β} (hf : Topology.IsInducing f)
    (h : WeakLimit l (fun i ↦ (μ i).map f) (ν.map f)) :
    WeakLimit l μ ν := by
  have hm := hf.continuous.measurable
  have : IsFiniteMeasure ν := ⟨by simpa [Measure.map_apply hm] using h.finite.measure_univ_lt_top⟩
  apply of_open_closed
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := hf.isOpen_iff.mp hs
    simpa only [Measure.map_apply hm ht.measurableSet] using h.isOpen ht
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := hf.isClosed_iff.mp hs
    simpa only [Measure.map_apply hm ht.measurableSet] using h.closed ht

omit [PseudoMetrizableSpace α] in
lemma exists_of_tight [PolishSpace α] {u : Ultrafilter ι} {c : ℝ≥0}
    (h : ∀ᶠ i in u, μ i univ ≤ c)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set α, IsCompact K ∧ ∀ᶠ i in u, μ i Kᶜ ≤ ε) :
    ∃ ν, WeakLimit u μ ν := by
  let := metrizableSpaceMetric α
  obtain ⟨f,hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := α)
  have hm := hf.continuous.measurableEmbedding hf.injective
  obtain ⟨ρ,hr⟩ := exists_compact (μ := fun i ↦ (μ i).map f)
    (u := u) (c := c) (by simpa [Measure.map_apply hm.measurable] using h)
  refine ⟨ρ.comap f, of_map hf.toIsInducing ?_⟩
  rw [hm.map_comap, Measure.restrict_eq_self_of_ae_mem]
  · exact hr
  rw [ae_iff]
  change ρ (range f)ᶜ = 0
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε he ↦ ?_)
  obtain ⟨K,hK,hε⟩ := ht ε he
  refine (measure_mono (compl_subset_compl.mpr (image_subset_range f K))).trans ?_
  refine (hr.isOpen (hK.image hf.continuous).isClosed.isOpen_compl).trans ?_
  simp only [hm.map_apply, preimage_compl, preimage_image_eq _ hf.injective]
  exact liminf_le_of_frequently_le hε.frequently
end WeakLimit
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C06.Label.Lim.lean
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
open Sheet Conjectures.Bsd.SeedC03.Sheet
open Filter MeasureTheory Set
open scoped Topology ENNReal
open TopologicalSpace Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D : Sheet} [D.Length] [D.Ranked] {Y : D.Ob} {α : Type*} [MeasurableSpace α]
variable {κ : Type*} [Countable κ] {s : κ → Set α}

lemma tendsto_cut_iUnion [Preorder κ] (M : Label Y.End α)
    (hs : ∀ i, MeasurableSet (s i)) (hm : Monotone s) :
    Tendsto (fun i ↦ M.cut (s i)) atTop (𝓝 (M.cut (⋃ i, s i))) :=
  ((Arr.continuous_im.comp Ob.Hom.continuous_arr).tendsto _).comp (M.tendsto_event_iUnion hs hm)

lemma tendsto_cut_iInter [Preorder κ] (M : Label Y.End α)
    (hs : ∀ i, MeasurableSet (s i)) (hm : Antitone s) :
    Tendsto (fun i ↦ M.cut (s i)) atTop (𝓝 (M.cut (⋂ i, s i))) :=
  ((Arr.continuous_im.comp Ob.Hom.continuous_arr).tendsto _).comp (M.tendsto_event_iInter hs hm)

lemma cut_iUnion_le (M : Label Y.End α) (hs : ∀ i, MeasurableSet (s i))
    {b : D.Cut} (h : ∀ i, M.cut (s i) ≤ b) :
    M.cut (⋃ i, s i) ≤ b := by
  classical
  rw [iUnion_eq_iUnion_finset]
  have hm (t : Finset κ) : MeasurableSet (⋃ i ∈ t, s i) :=
    .iUnion fun _ ↦ .iUnion fun _ ↦ hs _
  apply le_of_tendsto (M.tendsto_cut_iUnion hm (fun _ _ h ↦ biUnion_subset_biUnion_left h))
  apply Eventually.of_forall
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t _ ih =>
    rw [Finset.set_biUnion_insert, M.cut_union (hs i) (hm t)]
    exact sup_le (h i) ih

lemma le_cut_iInter (M : Label Y.End α) (hs : ∀ i, MeasurableSet (s i))
    {b : D.Cut} (hb : b ≤ Y.full) (h : ∀ i, b ≤ M.cut (s i)) :
    b ≤ M.cut (⋂ i, s i) := by
  classical
  rw [iInter_eq_iInter_finset]
  have hm (t : Finset κ) : MeasurableSet (⋂ i ∈ t, s i) :=
    .iInter fun _ ↦ .iInter fun _ ↦ hs _
  apply ge_of_tendsto (M.tendsto_cut_iInter hm (fun _ _ h ↦ biInter_subset_biInter_left h))
  apply Eventually.of_forall
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | insert i t _ ih =>
    rw [Finset.set_biInter_insert, M.cut_inter (hs i) (hm t)]
    exact le_inf (h i) ih
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Filter Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
open Filter MeasureTheory Set
open scoped Topology ENNReal
open Sheet.UP
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
variable {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D}
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob}
open TopologicalSpace Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {l l' : F.UPLink} {L : ∀ i, Label (X i).End α} {M : Label Y.End α}
variable {X' : ∀ i, (C i).Ob} {Y' : D.Ob}
variable {L' : ∀ i, Label (X' i).End α} {M' : Label Y'.End α}
namespace Lim

lemma mk' (hp : ∀ s, ContinuitySet M.law s →
    l.Arr l (fun i ↦ (L i).proj s) (M.proj s)) : l.Lim L M where
  src := (hp _ .univ).host.mono fun i hi ↦ hi.src.symm.trans ((L i).src_proj _)
  tgt := (hp _ .univ).src.symm.trans (M.src_proj _)
  proj := hp _

lemma congr (h : l.Lim L M) (hl : ∀ᶠ i in U, (L i).Same (L' i)) (hm : M.Same M') :
    l.Lim L' M' := by
  induction hm using Label.Same.recRefl
  exact mk' fun _ hs ↦ (h.proj hs).congr (hl.mono fun _ hi ↦ hi.proj_eq _)

lemma cut [F.PP] (h : l.Lim L M) {s} (hs : ContinuitySet M.law s) :
    l.Cut (fun i ↦ (L i).cut s) (M.cut s) := (h.proj hs).im

lemma weakLimit [F.PP] [F.LengthPreserving] (h : l.Lim L M) :
    WeakLimit (U : Filter ι) (fun i ↦ (L i).law) M.law := by
  refine WeakLimit.of_real fun s hs ↦ ?_
  simpa only [Label.law_real _ hs.measurableSet, Label.rr_event] using (h.proj hs).len
variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]

lemma map_ae [OpensMeasurableSpace β] (h : l.Lim L M) {f : α → β}
    (hm : Measurable f) (hc : ∀ᵐ x ∂M.law, ContinuousAt f x) :
    l.Lim (fun i ↦ (L i).map f) (M.map f) := by
  refine mk' fun s hs ↦ ?_
  simp_rw [Label.proj_map _ hm hs.measurableSet]
  rw [M.law_map hm] at hs
  exact h.proj (hs.preimage_ae hm hc)

lemma map [OpensMeasurableSpace α] [BorelSpace β] (h : l.Lim L M)
    {f : α → β} (hf : Continuous f) : l.Lim (fun i ↦ (L i).map f) (M.map f) :=
  h.map_ae hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt)
variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma same (h : l.Lim L M) (h' : l.Lim L M') : M.Same M' := by
  obtain rfl := h.tgt; obtain rfl := h'.tgt
  apply Label.Same.of_eq
  refine Label.ext_of_generateFrom (ContinuitySet.generate (M.law + M'.law)).symm fun s hs ↦ ?_
  change ContinuitySet _ _ at hs
  exact Ob.Hom.ext ((h.proj hs.left).unique (h'.proj hs.right))

lemma same_label [Nonempty α] (h : l.Lim L M) : M.Same (l.label L) := by
  obtain rfl := h.tgt
  exact h.same (Label.pick_spec ⟨M,h⟩)

lemma stable [F.PP] (h : l.Lim L M)
    {a : ∀ i, (C i).Cut} {b} (hc : l.Cut a b) (ha : ∀ᶠ i in U, (L i).Stable (a i)) :
    M.Stable b := by
  obtain rfl := h.tgt
  exact Label.stable_of_generateFrom (ContinuitySet.generate M.law).symm hc.le_full fun s hs ↦
    ((h.proj hs).map hc).mono hc (ha.mono fun _ hi ↦ hi.map_le s)

lemma intertwines (h : l.Lim L M) (h' : l'.Lim L' M')
    {f : ∀ i, (C i).Arr} {g} (hf : l.Arr l' f g)
    (ha : ∀ᶠ i in U, (L i).Intertwines (L' i) (f i)) :
    M.Intertwines M' g := by
  obtain rfl := h.tgt; obtain rfl := h'.tgt
  apply Label.intertwines_of_generateFrom (ContinuitySet.generate (M.law + M'.law)).symm hf.on
  intro s hs
  change ContinuitySet _ _ at hs
  exact ((hf.comp (h.proj hs.left)).congr (ha.mono fun _ hi ↦ hi.comm s)).unique
    ((h'.proj hs.right).comp hf)

lemma commutes [PseudoMetrizableSpace β] [BorelSpace β]
    {K : ∀ i, Label (X i).End β} {N : Label Y.End β}
    (h : l.Lim L M) (hk : l.Lim K N) (ha : ∀ᶠ i in U, (L i).Commutes (K i)) :
    M.Commutes N := by
  intro s
  refine N.commute_of_generateFrom (ContinuitySet.generate N.law).symm fun t ht ↦ ?_
  have hw := h.intertwines h (hk.proj ht) (ha.mono fun _ hi ↦ hi.intertwines_proj t)
  exact Ob.Hom.ext (hw.comm s).symm
end Lim
section Existence
variable [PseudoMetrizableSpace α] [BorelSpace α] [F.PP] [F.LengthPreserving]

lemma exists_lim (l : F.UPLink) [CompleteSpace l.tgt.End] (hx : ∀ᶠ i in U, l.src i = X i)
    {μ : Measure α} (hw : WeakLimit (U : Filter ι) (fun i ↦ (L i).law) μ) :
    ∃ M : Label l.tgt.End α, l.Lim L M := by
  have := hw.finite
  let e (s : Set α) : l.tgt.End := ⟨l.arr l (fun i ↦ (L i).proj s), by exact Arr.on_iff.mpr ⟨src_arr l l fun i => (L i).proj s, tgt_arr l l fun i => (L i).proj s⟩⟩
  have he (s) : l.Arr l (fun i ↦ (L i).proj s) (e s).arr :=
    l.arr_self l (hx.mono fun i hi ↦ by rw [hi]; exact (L i).on_proj s)
  have hgen : Label.OnGen {s | ContinuitySet μ s} e := by
    refine ⟨⟨.empty, fun _ ↦ ContinuitySet.compl, fun _ _ ↦ ContinuitySet.union⟩,
      (ContinuitySet.generate μ).symm, ?_, ?_, ?_⟩
    · exact Ob.Hom.ext ((he univ).unique ((Arr.id_of l hx).congr (by simp)))
    · intro s hs
      change ContinuitySet _ _ at hs
      exact Ob.Hom.ext ((he sᶜ).unique (((Arr.id_of l hx).sub (he s)).congr
        (Eventually.of_forall fun i ↦ ((L i).proj_compl hs.measurableSet).symm)))
    · intro s t hs ht
      change ContinuitySet _ _ at hs ht
      exact Ob.Hom.ext ((he (s ∩ t)).unique (((he s).comp (he t)).congr
        (Eventually.of_forall fun i ↦ ((L i).proj_inter hs.measurableSet ht.measurableSet).symm)))
  have hm (s) (hs : ContinuitySet μ s) : μ s = ENNReal.ofReal (rr (e s)) := by
    refine tendsto_nhds_unique (hw.apply hs) ?_
    simp_rw [Conjectures.Bsd.RadcomMegaC07C08.Label.law_apply _ hs.measurableSet, Label.rr_event]
    rw [Ob.Hom.rr_eq]
    exact ENNReal.tendsto_ofReal (he s).len
  obtain ⟨M,hμ,hm⟩ := hgen.exists_of_law μ hm
  refine ⟨M, .mk' (fun s hs ↦ ?_)⟩
  rw [hμ] at hs
  rw [← M.arr_event s, hm s hs]
  exact he s
variable (l : F.UPLink) [CompleteSpace l.tgt.End] (hx : ∀ᶠ i in U, l.src i = X i)
include hx

lemma lim_label_of_weakLimit [Nonempty α] {μ : Measure α}
    (hw : WeakLimit (U : Filter ι) (fun i ↦ (L i).law) μ) : l.Lim L (l.label L) :=
  Label.pick_spec (l.exists_lim hx hw)

lemma exists_lim_isCompact [T2Space α] {K : Set α} (hK : IsCompact K)
    (ha : ∀ᶠ i in U, ∀ᵐ x ∂(L i).law, x ∈ K) :
    ∃ M : Label l.tgt.End α, l.Lim L M := by
  have hr := l.rk
  obtain ⟨b,hb⟩ := exists_gt l.tgt.rk
  have h : ∀ᶠ i in U, (L i).law univ ≤ b.toNNReal := by
    filter_upwards [hr.eventually_le_const hb, hx] with i h hx
    rw [hx] at h
    rw [Label.law_univ, Ob.Hom.rr_one]
    exact ENNReal.ofReal_le_ofReal h
  obtain ⟨μ,hw⟩ := WeakLimit.exists_isCompact h hK ha
  exact l.exists_lim hx hw

lemma exists_lim_compact [T2Space α] [CompactSpace α]
    (L : ∀ i, Label (X i).End α) : ∃ M : Label l.tgt.End α, l.Lim L M :=
  l.exists_lim_isCompact hx isCompact_univ (by simp)

lemma lim_label_isCompact [Nonempty α] [T2Space α] {K : Set α} (hK : IsCompact K)
    (ha : ∀ᶠ i in U, ∀ᵐ x ∂(L i).law, x ∈ K) : l.Lim L (l.label L) :=
  Label.pick_spec (l.exists_lim_isCompact hx hK ha)

lemma lim_label [Nonempty α] [T2Space α] [CompactSpace α]
    (L : ∀ i, Label (X i).End α) : l.Lim L (l.label L) :=
  Label.pick_spec (l.exists_lim_compact hx L)
end Existence
namespace Lim
variable [F.PP]
section
variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma cut_open (h : l.Lim L M) {s} (hs : IsOpen s) :
    M.cut s ≤ l.cut (fun i ↦ (L i).cut s) := by
  obtain ⟨t, he, ht⟩ := ContinuitySet.exists_iUnion M.law hs
  conv_lhs => rw [he]
  refine M.cut_iUnion_le (fun n ↦ (ht n).measurableSet) fun n ↦ ?_
  rw [← (h.cut (ht n)).eq]
  exact l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono hs.measurableSet ((subset_iUnion _ n).trans he.ge))

lemma cut_closed (h : l.Lim L M) {s} (hs : IsClosed s) :
    l.cut (fun i ↦ (L i).cut s) ≤ M.cut s := by
  obtain rfl := h.tgt
  obtain ⟨t, he, ht⟩ := ContinuitySet.exists_iInter M.law hs
  conv_rhs => rw [he]
  refine M.le_cut_iInter (fun n ↦ (ht n).measurableSet) (l.cut_le_full _) fun n ↦ ?_
  rw [← (h.cut (ht n)).eq]
  exact l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono (ht n).measurableSet (he.le.trans (iInter_subset _ n)))
end

omit [TopologicalSpace α] in
private lemma projAux (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (s) (hs : MeasurableSet s)
    (hc : (M.cut s ≤ l.cut (fun i ↦ (L i).cut s) ∧
        M.cut sᶜ ≤ l.cut (fun i ↦ (L i).cut sᶜ)) ∨
      (l.cut (fun i ↦ (L i).cut s) ≤ M.cut s ∧
        l.cut (fun i ↦ (L i).cut sᶜ) ≤ M.cut sᶜ)) :
    l.Arr l (fun i ↦ (L i).proj s) (M.proj s) := by
  subst Y
  let p := l.arr l (fun i ↦ (L i).proj s)
  have ha : l.Arr l (fun i ↦ (L i).proj s) p :=
    l.arr_self l (hx.mono fun i hi ↦ by rw [hi]; exact (L i).on_proj s)
  have hp : p.Proj l.tgt :=
    ⟨ha.on, ((ha.comp ha).congr (Eventually.of_forall fun i ↦ ((L i).isProj s).idem)).unique ha⟩
  have him : l.cut (fun i ↦ (L i).cut s) = p.im := ha.im.eq
  have hk := ha.ker.eq
  simp_rw [Label.ker_proj _ hs] at hk
  rw [him, hk, ← M.ker_proj hs] at hc
  have eq : p = M.proj s :=
    hc.elim (fun h ↦ hp.uniq (M.isProj _) h.1 h.2)
      (fun h ↦ ((M.isProj _).uniq hp h.1 h.2).symm)
  exact eq ▸ ha

lemma of_cut_le (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, ContinuitySet M.law s → M.cut s ≤ l.cut (fun i ↦ (L i).cut s)) : l.Lim L M :=
  mk' fun s hs ↦ projAux hx hy s hs.measurableSet (.inl ⟨h _ hs,h _ hs.compl⟩)

lemma of_le_cut (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, ContinuitySet M.law s → l.cut (fun i ↦ (L i).cut s) ≤ M.cut s) : l.Lim L M :=
  mk' fun s hs ↦ projAux hx hy s hs.measurableSet (.inr ⟨h _ hs,h _ hs.compl⟩)
variable [OpensMeasurableSpace α]

lemma of_cut_open (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, IsOpen s → M.cut s ≤ l.cut (fun i ↦ (L i).cut s)) : l.Lim L M := by
  refine of_cut_le hx hy fun s hs ↦ ?_
  rw [← (M.cut_eq_iff isOpen_interior.measurableSet hs.measurableSet).mpr
    (interior_ae_eq_of_null_frontier hs.null)]
  exact (h _ isOpen_interior).trans (l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono hs.measurableSet interior_subset))

lemma of_cut_closed (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, IsClosed s → l.cut (fun i ↦ (L i).cut s) ≤ M.cut s) : l.Lim L M := by
  refine of_le_cut hx hy fun s hs ↦ ?_
  rw [← (M.cut_eq_iff isClosed_closure.measurableSet hs.measurableSet).mpr
    (closure_ae_eq_of_null_frontier hs.null)]
  exact (l.cut_mono (Eventually.of_forall fun i ↦
      (L i).cut_mono isClosed_closure.measurableSet subset_closure)).trans
    (h _ isClosed_closure)
end Lim
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end

-- C06.Label.LimTensor.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Filter Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
open Filter MeasureTheory Set
open scoped Topology ENNReal
open Sheet.UP
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
variable {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D}
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob}
open TopologicalSpace Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {l l' : F.UPLink} {L : ∀ i, Label (X i).End α} {M : Label Y.End α}
variable {X' : ∀ i, (C i).Ob} {Y' : D.Ob}
variable {L' : ∀ i, Label (X' i).End α} {M' : Label Y'.End α}
namespace Lim
variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]

lemma of_open_basis [OpensMeasurableSpace α] [SecondCountableTopology α] [F.PP]
    (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, IsOpen s → ∀ x ∈ s, ∃ t, IsOpen t ∧ x ∈ t ∧ t ⊆ s ∧
      M.cut t ≤ l.cut (fun i ↦ (L i).cut t)) :
    l.Lim L M := by
  refine of_cut_open hx hy fun s hs ↦ ?_
  choose t ho hmem hsub hcut using (fun x : s ↦ h s hs x x.2)
  obtain ⟨I,hI,hbig⟩ := isOpen_iUnion_countable t ho
  have := hI.to_subtype
  have he : (⋃ x : I, t x) = s := by
    rw [iUnion_subtype, hbig]
    exact Subset.antisymm (iUnion_subset hsub) (fun x hx ↦
      mem_iUnion.mpr ⟨⟨x,hx⟩, hmem _⟩)
  conv_lhs => rw [← he]
  refine M.cut_iUnion_le (fun x : I ↦ (ho x).measurableSet) fun x ↦ ?_
  exact (hcut x).trans (l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono hs.measurableSet (hsub x)))
section Pair
variable [BorelSpace α] [BorelSpace β]
variable {J : ∀ i, Label (X i).End (α × β)} {K : Label Y.End (α × β)}

omit [BorelSpace β] in
lemma fst (h : l.Lim J K) : l.Lim (fun i ↦ (J i).fst) K.fst :=
  h.map_ae measurable_fst (Eventually.of_forall fun _ ↦ continuous_fst.continuousAt)

omit [BorelSpace α] in
lemma snd (h : l.Lim J K) : l.Lim (fun i ↦ (J i).snd) K.snd :=
  h.map_ae measurable_snd (Eventually.of_forall fun _ ↦ continuous_snd.continuousAt)
variable [F.PP] [PseudoMetrizableSpace α] [PseudoMetrizableSpace β]
variable [SecondCountableTopology α] [SecondCountableTopology β]

lemma of_fst_snd (h : l.Lim (fun i ↦ (J i).fst) K.fst)
    (h' : l.Lim (fun i ↦ (J i).snd) K.snd) : l.Lim J K := by
  refine of_open_basis h.src h.tgt fun s hs x hx ↦ ?_
  obtain ⟨u,v,hu,hv,hxu,hxv,hsu⟩ := isOpen_prod_iff.mp hs x.1 x.2 hx
  refine ⟨_, hu.prod hv, ⟨hxu,hxv⟩,hsu,?_⟩
  simp_rw [Label.cut_prod _ hu.measurableSet hv.measurableSet]
  rw [cut_inf]
  exact inf_le_inf (h.cut_open hu) (h'.cut_open hv)

lemma pair_right [StandardBorelSpace α] [StandardBorelSpace β] [CompleteSpace Y.End]
    {N : Label Y.End β} (h : l.Lim (fun i ↦ (J i).fst) M)
    (h' : l.Lim (fun i ↦ (J i).snd) N) : l.Lim J (M.pair N) := by
  have hc := h.commutes h' (Eventually.of_forall fun i ↦ (J i).commutes_fst_snd)
  apply of_fst_snd
  · rwa [Label.fst_pair hc]
  · rwa [Label.snd_pair hc]

lemma pair [StandardBorelSpace α] [StandardBorelSpace β] [CompleteSpace Y.End]
    [∀ i, CompleteSpace (X i).End]
    {P : ∀ i, Label (X i).End β} {N : Label Y.End β}
    (h : l.Lim L M) (h' : l.Lim P N) (hc : ∀ᶠ i in U, (L i).Commutes (P i)) :
    l.Lim (fun i ↦ (L i).pair (P i)) (M.pair N) :=
  pair_right
    (h.congr (hc.mono fun _ hi ↦ .of_eq (Label.fst_pair hi).symm) (.refl _))
    (h'.congr (hc.mono fun _ hi ↦ .of_eq (Label.snd_pair hi).symm) (.refl _))
end Pair
section Pi
variable {κ : Type*} {A : κ → Type*} [∀ j, TopologicalSpace (A j)] [∀ j, MeasurableSpace (A j)]
variable [∀ j, BorelSpace (A j)]
variable {J : ∀ i, Label (X i).End (∀ j, A j)} {K : Label Y.End (∀ j, A j)}

lemma coord (h : l.Lim J K) (j) : l.Lim (fun i ↦ (J i).coord j) (K.coord j) :=
  h.map_ae (measurable_pi_apply j) (Eventually.of_forall fun _ ↦ (continuous_apply j).continuousAt)
variable [Countable κ] [∀ j, SecondCountableTopology (A j)] [∀ j, PseudoMetrizableSpace (A j)] [F.PP]

lemma of_coord (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ j, l.Lim (fun i ↦ (J i).coord j) (K.coord j)) :
    l.Lim J K := by
  classical
  subst Y
  refine of_open_basis hx rfl fun s hs x hxs ↦ ?_
  obtain ⟨t,u,hu,hsub⟩ := isOpen_pi_iff.mp hs x hxs
  have hopen (t' : Finset κ) (ht : t' ⊆ t) : IsOpen ((t' : Set κ).pi u) :=
    isOpen_set_pi t'.finite_toSet fun j hj ↦ (hu j (ht hj)).1
  refine ⟨_, hopen t (by rfl), fun j hj ↦ (hu j hj).2, hsub, ?_⟩
  generalize hfix : t = t'
  have ht : t' ⊆ t := hfix.ge
  clear hfix
  induction t' using Finset.induction_on with
  | empty =>
    have he := l.cut_congr (hx.mono fun i hi ↦ congrArg Ob.full hi)
    simpa using he.le
  | insert j r _ ih =>
    obtain ⟨hj,hr⟩ := Finset.insert_subset_iff.mp ht
    have e : ((↑(insert j r) : Set κ).pi u) =
        (fun x : ∀ j, A j ↦ x j) ⁻¹' u j ∩ (r : Set κ).pi u := by
      ext; simp [Set.mem_pi]
    simp_rw [e, Label.cut_inter _ (measurable_pi_apply j (hu j hj).1.measurableSet)
      (hopen r hr).measurableSet, ← Label.cut_map _ (measurable_pi_apply j)
      (hu j hj).1.measurableSet]
    rw [cut_inf]
    exact inf_le_inf ((h j).cut_open (hu j hj).1) (ih hr)
end Pi

lemma of_zero (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y) (hz : Y.rk = 0) :
    l.Lim L M := by
  subst Y
  refine mk' fun s _ ↦ ⟨hx.mono fun i hi ↦ by rw [hi]; exact (L i).on_proj s, ?_⟩
  apply Arr.ext (by simp) (by simp)
  intro x
  have h (f : D.Arr) (hf : f.tgt = l.tgt) : f x = 0 := by
    have := f.apply_mem x
    rw [hf, Ob.rk_eq_zero.mp hz] at this
    exact this
  rw [h _ (by simp), h _ (by simp)]
section Tensor
variable [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
variable [∀ i, (C i).ProductLength]
variable [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym] [Nonempty α]

lemma tensorRight (h : l.Lim L M) (hx' : ∀ᶠ i in U, l'.src i = X' i) (hy' : l'.tgt = Y') :
    (l * l').Lim (fun i ↦ (L i).tensorRight (X' i)) (M.tensorRight Y') := by
  obtain rfl := h.tgt
  subst Y'
  rcases l'.tgt.rk_nonneg.eq_or_lt with he|he
  · exact of_zero ((h.src.and hx').mono fun i hi ↦ congrArg₂ (· * ·) hi.1 hi.2)
      rfl (by rw [Ob.rk_mul, ← he, mul_zero])
  · refine mk' fun s hs ↦ ?_
    have hz := hs.null
    rw [Label.law_tensorRight, Measure.smul_apply, smul_eq_mul] at hz
    simp_rw [Label.proj_tensorRight]
    exact (h.proj ⟨hs.measurableSet, (mul_eq_zero.mp hz).resolve_left
      (ENNReal.ofReal_pos.mpr he).ne'⟩).mul (Arr.id_of l' hx')

lemma tensorLeft (h : l.Lim L M) (hx' : ∀ᶠ i in U, l'.src i = X' i) (hy' : l'.tgt = Y') :
    (l' * l).Lim (fun i ↦ (L i).tensorLeft (X' i)) (M.tensorLeft Y') := by
  obtain rfl := h.tgt
  subst Y'
  rcases l'.tgt.rk_nonneg.eq_or_lt with he|he
  · exact of_zero ((hx'.and h.src).mono fun i hi ↦ congrArg₂ (· * ·) hi.1 hi.2)
      rfl (by rw [Ob.rk_mul, ← he, zero_mul])
  · refine mk' fun s hs ↦ ?_
    have hz := hs.null
    rw [Label.law_tensorLeft, Measure.smul_apply, smul_eq_mul] at hz
    simp_rw [Label.proj_tensorLeft]
    exact (Arr.id_of l' hx').mul (h.proj ⟨hs.measurableSet, (mul_eq_zero.mp hz).resolve_left
      (ENNReal.ofReal_pos.mpr he).ne'⟩)

lemma tensor [F.PP] [PseudoMetrizableSpace α] [BorelSpace α]
    [SecondCountableTopology α] [StandardBorelSpace α]
    [PseudoMetrizableSpace β] [BorelSpace β]
    [SecondCountableTopology β] [StandardBorelSpace β] [Nonempty β]
    [∀ i, CompleteSpace (X i * X' i).End] [CompleteSpace (Y * Y').End]
    {K : ∀ i, Label (X' i).End β} {N : Label Y'.End β}
    (h : l.Lim L M) (h' : l'.Lim K N) :
    (l * l').Lim (fun i ↦ (L i).tensor (K i)) (M.tensor N) :=
  (h.tensorRight h'.src h'.tgt).pair (h'.tensorLeft h.src h.tgt)
    (Eventually.of_forall fun i ↦ (L i).commutes_cylinders (K i))
end Tensor
section Transport
variable [F.PP] [PseudoMetrizableSpace α] [BorelSpace α] {f : ∀ i, (C i).Arr} {g : D.Arr}

lemma of_epi (h : l.Lim L M) (hf : l.Arr l' f g)
    (ha : ∀ᶠ i in U, (L i).Intertwines (L' i) (f i))
    (ht : M.Intertwines M' g) (he : g.Epi) : l'.Lim L' M' := by
  refine of_cut_open ?_ (hf.tgt.symm.trans ht.on.tgt) fun s hs ↦ ?_
  · filter_upwards [ha,hf.host] with i hi hi'
    exact hi'.tgt.symm.trans hi.on.tgt
  · rw [← ht.map_cut_epi he]
    refine (g.map_mono (h.cut_open hs)).trans ?_
    rw [← hf.cut_map]
    exact l'.cut_mono (ha.mono fun _ hi ↦ by
      rw [hi.map_cut]
      exact inf_le_right)

lemma of_mono (h' : l'.Lim L' M') (hf : l.Arr l' f g)
    (ha : ∀ᶠ i in U, (L i).Intertwines (L' i) (f i))
    (ht : M.Intertwines M' g) (hm : g.Mono) : l.Lim L M := by
  refine of_cut_closed ?_ (hf.src.symm.trans ht.on.src) fun s hs ↦ ?_
  · filter_upwards [ha,hf.host] with i hi hi'
    exact hi'.src.symm.trans hi.on.src
  · rw [← ht.comap_cut_mono hm]
    refine le_trans ?_ (g.comap_mono (h'.cut_closed hs))
    rw [← hf.cut_comap]
    exact l.cut_mono (ha.mono fun _ hi ↦ by
      rw [hi.comap_cut]
      exact le_sup_left)
end Transport
end Lim
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end

-- C06.Split.Lim.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink.Lim
open Filter TopologicalSpace Label
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
    {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D} [F.PP]
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [PseudoMetrizableSpace G]
    {a b c : F.UPLink} {X Y Z : ∀ i, (C i).Ob} {X' Y' Z' : D.Ob}

lemma isProd [SecondCountableTopology G] [StandardBorelSpace G] [Mul G] [ContinuousMul G]
    [CompleteSpace X'.End]
    {L M N : ∀ i, Label (X i).End G} {L' M' N' : Label X'.End G}
    (hl : a.Lim L L') (hm : a.Lim M M') (hn : a.Lim N N')
    (h : ∀ᶠ i in U, IsProd (L i) (M i) (N i)) : IsProd L' M' N' := by
  let J (i) := (L i).pair (M i)
  have e : ∀ᶠ i in U, (J i).fst = L i ∧ (J i).snd = M i ∧ (J i).map (fun x => x.1*x.2) = N i := by
    filter_upwards [h] with i hi
    obtain ⟨K, l, m, n⟩ := hi
    unfold J
    rw [pair_eq l m]
    exact ⟨l, m, n⟩
  have p : a.Lim J (L'.pair M') := pair_right
    (hl.congr (e.mono fun _ k => .of_eq k.1.symm) (.refl _))
    (hm.congr (e.mono fun _ k => .of_eq k.2.1.symm) (.refl _))
  have g := hl.commutes hm (h.mono fun _ k => k.commutes)
  exact ⟨_, Label.fst_pair g, Label.snd_pair g, ((p.map continuous_mul).same
    (hn.congr (e.mono fun _ k => .of_eq k.2.2.symm) (.refl _))).eq⟩
variable [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).ProductLength] [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym]
  {N : ∀ i, Label (X i * Z i).End G} {N' : Label (X'*Z').End G}

lemma insertFactor [Nonempty G] (hn : (a*c).Lim N N')
    (sx : ∀ᶠ i in U, a.src i = X i) (tx : a.tgt = X')
    (sy : ∀ᶠ i in U, b.src i = Y i) (ty : b.tgt = Y')
    (sz : ∀ᶠ i in U, c.src i = Z i) (tz : c.tgt = Z') :
    (a*b*c).Lim (fun i => (N i).insertFactor (Y i)) (N'.insertFactor Y') := by
  subst X' Y' Z'
  have e : (c*b).Arr (b*c) (fun i => (Z i).swap (Y i)) (c.tgt.swap b.tgt) :=
    (Arr.swap c b).congr ((sz.and sy).mono fun _ h => congrArg₂ _ h.1 h.2)
  have f := (Arr.id_of a sx).mul e
  rw [← mul_assoc a, ← mul_assoc a] at f
  exact (hn.tensorRight sy rfl).of_epi f
    (.of_forall fun i => (N i).into_insert_right _) (N'.into_insert_right _) (by exact Arr.Iso.epi (Arr.Iso.mul (Ob.iso_id a.tgt) (Ob.iso_swap c.tgt b.tgt)))
variable [SecondCountableTopology G] [StandardBorelSpace G] [Group G] [ContinuousMul G]
  {L : ∀ i, Label (X i * Y i).End G} {L' : Label (X'*Y').End G}
  {M : ∀ i, Label (Y i * Z i).End G} {M' : Label (Y'*Z').End G}

lemma triangle [CompleteSpace (X'*Y'*Z').End]
    (hl : (a*b).Lim L L') (hm : (b*c).Lim M M') (hn : (a*c).Lim N N')
    (sx : ∀ᶠ i in U, a.src i = X i) (tx : a.tgt = X')
    (sy : ∀ᶠ i in U, b.src i = Y i) (ty : b.tgt = Y')
    (sz : ∀ᶠ i in U, c.src i = Z i) (tz : c.tgt = Z')
    (h : ∀ᶠ i in U, Triangle (L i) (M i) (N i)) :
    Triangle L' M' N' := by
  have e : (a*b*c).Lim (fun i => ((M i).tensorLeft (X i)).rehost (X i * Y i * Z i))
      ((M'.tensorLeft X').rehost (X'*Y'*Z')) := by
    rw [mul_assoc a]
    exact (hm.tensorLeft sx tx).congr (.of_forall fun _ => (rehost_same _ (by (expose_names; exact Eq.symm (mul_assoc (X x) (Y x) (Z x))))).symm)
      (rehost_same _ (by exact Eq.symm (mul_assoc X' Y' Z'))).symm
  exact (hl.tensorRight sz tz).isProd e (hn.insertFactor sx tx sy ty sz tz) h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink.Lim
end
end

-- C06.Split.Compact.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Round
open Sheet MeasureTheory Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter TopologicalSpace
open Sheet.Map.UPLink
open scoped Topology
section
variable {U : Ultrafilter ℕ} {W V : Coh} [W.Core] [V.Core]

private lemma clear_mul {A B : W.C.Ob} {x y} (h : W.Clear A x) (k : W.Clear B y) :
    W.Clear (A*B) (x*y) :=
  ⟨h.reg.mul k.reg, h.neutral.mul k.neutral, by rw [h.reg.deg_mul k.reg, h.eq, k.eq]; simp⟩

private lemma clear_cyl {P B : W.C.Ob} (p : W.Neutral P) (b : W.Neutral B) {y}
    (hy : W.Clear (P*B) y) : W.Clear (P*B*B) (gcyl B P B y) := by
  have t := clear_mul b.clear_full hy
  rw [← mul_assoc] at t
  exact t.map ((W.isom_swap b.bundle p.bundle).toIntegral.mul (W.integral_id b.bundle))
    ((p.mul b).mul b)
variable [UPTheory] {L : Limit U (fun _ => W) V}

omit [W.Core] [V.Core] in
private lemma cost_limit (p a b : L.BLink) {x y : ℕ → W.G.Cut} {x' y' : V.G.Cut}
    (hx : (p.g * a.g).Cut x x') (hy : (p.g * b.g).Cut y y') :
    Tendsto (fun n ↦ cost (p.src n) (a.src n) (x n) (b.src n) (y n)) U
      (𝓝 (cost p.tgt a.tgt x' b.tgt y')) := by
  have l := hx.mul (Cut.full b.g)
  have m := (Cut.full a.g).mul hy
  rw [← mul_assoc] at m
  have r := ((Arr.swap a.g p.g).mul (Arr.id b.g)).map m
  unfold cost gcyl gen
  rw [p.eta_tgt, a.eta_tgt, b.eta_tgt]
  refine (l.dist r).congr' ?_
  filter_upwards [p.eta_src, a.eta_src, b.eta_src] with n h k e
  rw [h,k,e]
  rfl

private lemma clear_limit (a : L.BLink) {y : ℕ → W.G.Cut} (h : ∀ n, W.Clear (a.src n) (y n)) :
    ∃ y', V.Clear a.tgt y' ∧ a.g.Cut y y' := by
  have c := a.cut_self (.of_forall fun n ↦ (h n).reg.toHost)
  obtain ⟨r, d⟩ := a.relax.lower c (.of_forall fun n ↦ (h n).reg)
    (tendsto_const_nhds.congr fun n ↦ (h n).eq.symm)
  exact ⟨_, Reg.clear_of_nonneg r (a.neutral (.of_forall fun n ↦ (h n).neutral)) d, c⟩

private lemma spec_limit (b : L.BLink) (h : ∀ n, Spectator (b.src n)) : Spectator b.tgt :=
  ⟨b.neutral (.of_forall fun n ↦ (h n).neutral),
   tendsto_nhds_unique b.r (tendsto_const_nhds.congr fun n ↦ (h n).rank.symm)⟩

private lemma descLimits [FreeUl U] [W.Scaled] (D : L.Const) (ret : Returns D.toStrong) :
    DescLimits W where
  mul := Neutral.mul
  clear_bot := Neutral.clear_bot
  clear_inf_sup _ h k := ⟨h.inf k, h.sup k⟩
  right _ a h := clear_mul h a.clear_full
  cyl a b := clear_cyl a b
  scale h := by
    obtain ⟨S, _, _, n, -, r, -⟩ := Scaled.exists_scale (W := W) _ h
    exact ⟨S, n, r⟩
  limit {P A x} hp ha hx B y h k := by
    have adm : Adm U (fun _ ↦ W) B := .of_neutral (.of_forall fun n ↦ (h n).neutral)
      ⟨1, .of_forall fun n ↦ (h n).rank.le⟩
    let p := D.blink hp.bundle
    let a := D.blink ha.bundle
    let b := L.bLink adm
    have xx := D.const_cut hx.split_le_mul
    rw [D.link_mul] at xx
    obtain ⟨z, t, yy⟩ := clear_limit (p*b) k
    obtain ⟨C, w, hc, hw, l, e⟩ := desc D.toStrong ret hx ⟨b.tgt, z, spec_limit b h, t, rfl, rfl⟩
    refine ⟨_, _, hc, hw, U, inferInstance, FreeUl.le_atTop U, ?_, ?_⟩
    · rw [l]; exact yy.len
    · rw [e]; exact cost_limit p a b xx yy

private structure Align (a : L.BLink) (A : ℕ → W.C.Ob) (A' : V.C.Ob) : Prop where
  src : a.src = A
  tgt : a.tgt = A'
  neutral : V.Neutral A'
variable {a b : L.BLink} {A B : ℕ → W.C.Ob} {A' B' : V.C.Ob}

omit [W.Core] [V.Core] in
private lemma Align.s (h : Align a A A') :
    ∀ᶠ n in U, a.g.src n = gen (A n) := by
  rw [← h.src]; exact a.eta_src.mono fun _ e ↦ e.symm

omit [W.Core] [V.Core] in
private lemma Align.t (h : Align a A A') : a.g.tgt = gen A' := by
  rw [← h.tgt]; exact a.eta_tgt.symm

private lemma unit_align (L : Limit U (fun _ ↦ W) V) (h : ∀ n, W.Bundle (A n))
    (l : Tendsto (fun n ↦ W.slope (A n)) U (𝓝 1)) :
    ∃ a : L.BLink, ∃ A', Align a A A' ∧ V.slope A' = 1 := by
  let a := L.bLink ⟨.of_forall h, .of_tendsto l⟩
  have e := tendsto_nhds_unique a.slope l
  refine ⟨a, a.tgt, ⟨rfl, rfl, ?_⟩, e⟩
  rw [Neutral, a.bundle_tgt.semi_iff, e]
  simp [SLaw.lower_iff, SLaw.upper_iff]
variable {G : Type} [MeasurableSpace G] [TopologicalSpace G] [MetrizableSpace G]
  [CompactSpace G] [BorelSpace G]

omit [W.Core] in
private lemma label_limit (a : L.BLink) (ha : V.Neutral a.tgt)
    {X : ℕ → W.G.Ob} {Y : V.G.Ob} (e : Y = gen a.tgt)
    {M : ∀ n, Label (X n).End G} (h : ∀ n, (M n).IntegralOn (a.src n)) :
    ∃ N : Label Y.End G, N.IntegralOn a.tgt ∧ a.g.Lim M N := by
  have eq : Y = a.g.tgt := e.trans a.eta_tgt
  clear e
  subst Y
  obtain ⟨N, l⟩ := a.g.exists_lim_compact (a.eta_src.mono fun n g ↦ ((h n).obj.trans g).symm) M
  have clear (s) (hs : ContinuitySet N.law s) : V.Clear a.tgt (N.cut s) :=
    (a.integral a (l.proj hs) (.of_forall fun n ↦ (h n).proj s)).clear_im ha ha
  exact ⟨_, .of_clear_generator ha a.eta_tgt.symm (ContinuitySet.generate N.law).symm
    (fun _ hs ↦ ⟨clear _ hs, clear _ (ContinuitySet.compl hs)⟩), l⟩

private lemma edge_limit (ha : Align a A A') (hb : Align b B B')
    {M : ∀ n, Label (gen (A n) * gen (B n)).End G}
    (h : ∀ n, (M n).IntegralOn (A n * B n)) :
    ∃ N : Label (gen A' * gen B').End G, N.IntegralOn (A'*B') ∧ (a.g*b.g).Lim M N := by
  obtain ⟨rfl, rfl, n⟩ := ha
  obtain ⟨rfl, rfl, k⟩ := hb
  exact label_limit (a*b) (n.mul k) (gen_mul _ _).symm h
variable [Group G] [ContinuousMul G] [StandardBorelSpace G]
  {o : Root W G} {p : Root V G}

private lemma shore (hp : p.Valid) (ha : Align a (fun _ ↦ o.A) p.A)
    (z : (a.g*a.g).Lim (fun _ ↦ o.Z) p.Z)
    (s : ℕ → Shore o) (h : ∀ n, (s n).Valid)
    (l : Tendsto (fun n ↦ W.slope (s n).B) U (𝓝 1)) :
    ∃ b : L.BLink, ∃ t : Shore p, t.Valid ∧ V.slope t.B = 1 ∧
      Align b (fun n ↦ (s n).B) t.B ∧ (a.g*b.g).Lim (fun n ↦ (s n).U) t.U := by
  obtain ⟨b, B, hb, e⟩ := unit_align L (fun n ↦ (h n).bundle) l
  obtain ⟨M, i, g⟩ := edge_limit ha hb (fun n ↦ (h n).integral)
  exact ⟨b, ⟨B, M⟩, ⟨hp, hb.neutral.bundle, i,
    z.triangle g g ha.s ha.t ha.s ha.t hb.s hb.t (.of_forall fun n ↦ (h n).triangle)⟩, e, hb, g⟩

omit [UPTheory] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G] [BorelSpace G]
  [ContinuousMul G] [StandardBorelSpace G] in
private lemma nonzero {d : Duel p} (h : d.Valid) (l : V.slope d.l.B = 1)
    (r : V.slope d.r.B = 1) : p.game.law d ≠ 0 := by
  intro e
  have q : d.V.law = 0 := congrArg FiniteMeasure.toMeasure e
  have t := d.V.len_proj MeasurableSet.univ
  rw [← Label.len_cut, Label.cut_univ, q, measureReal_zero] at t
  change (gen d.l.B * gen d.r.B).rk = 0 at t
  rw [Ob.rk_mul] at t
  change V.r _ * V.r _ = 0 at t
  rw [← h.left.bundle.slope_mass, ← h.right.bundle.slope_mass, l, r, SLaw.mass_one,
    mul_one] at t
  exact one_ne_zero t

private lemma duel_limit (hp : p.Valid) (ha : Align a (fun _ ↦ o.A) p.A)
    (z : (a.g*a.g).Lim (fun _ ↦ o.Z) p.Z)
    (w : ℕ → Duel o) (h : ∀ n, (w n).Valid)
    (l : Tendsto (fun n ↦ W.slope (w n).l.B) U (𝓝 1))
    (r : Tendsto (fun n ↦ W.slope (w n).r.B) U (𝓝 1)) :
    ∃ μ, Success p μ ∧ Tendsto (fun n ↦ o.game.prob (w n)) U (𝓝 μ) := by
  obtain ⟨b, s, hs, es, hb, g⟩ := shore hp ha z _ (fun n ↦ (h n).left) l
  obtain ⟨c, t, ht, et, hc, k⟩ := shore hp ha z _ (fun n ↦ (h n).right) r
  obtain ⟨M, i, f⟩ := edge_limit hb hc (fun n ↦ (h n).integral)
  let d : Duel p := ⟨s, t, M⟩
  have hd : d.Valid := ⟨hs, ht, i, g.triangle f k ha.s ha.t hb.s hb.t hc.s hc.t
    (.of_forall fun n ↦ (h n).triangle)⟩
  have lim : Tendsto (fun n ↦ o.game.law (w n)) U (𝓝 (p.game.law d)) :=
    WeakLimit.tendsto f.weakLimit
  exact ⟨_, ⟨d, hd, es, et, rfl⟩, FiniteMeasure.tendsto_normalize_of_tendsto lim
    (nonzero hd es et)⟩

private lemma get [FreeUl U] [W.Scaled] (D : L.Const) (ret : Returns D.toStrong) :
    Compactness W where
  desc := descLimits D ret
  duel {G} _ _ _ _ _ _ _ {o} w h l r := by
    let := metrizableSpaceMetric G
    have : PolishSpace G := inferInstance
    have ho := (h 0).left.root
    obtain ⟨p, hp, e, back⟩ := duel ret ho
    let b := D.blink ho.neutral.bundle
    have ha : Align b (fun _ ↦ o.A) p.A := ⟨rfl, e.left, hp.neutral⟩
    have z : (b.g*b.g).Lim (fun _ ↦ o.Z) p.Z := by
      refine Lim.mk' fun s _ ↦ ?_
      have g := D.const_arr (o.Z.on_proj s)
      rw [D.link_mul, e.proj] at g
      exact g
    have le := FreeUl.le_atTop U
    obtain ⟨μ, ok, lim⟩ := duel_limit hp ha z w h (l.mono_left le) (r.mono_left le)
    obtain ⟨d, hd, el, er, rfl⟩ := back μ ok
    exact ⟨d, hd, el, er, U, inferInstance, le, lim⟩
end

theorem compactTheory [UPTheory] [Limit.Theory.{0}] [Limit.DiagTheory.{0}]
    [ReturnTheory.{0}] : CompactTheory where
  compact W _ _ _ _ _ := by
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    obtain ⟨V, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ ↦ W)
    exact get L.const (ReturnTheory.returns _ _)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Round
end
end

-- C06.Split.CellDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
variable {W : Coh} {P : W.C.Ob} {x y : W.G.Cut}

structure Box (P : W.C.Ob) (x y : W.G.Cut) : Prop where
  left : W.Reg P x
  right : W.Reg P y
  le : x ≤ y
open Classical in
def peak (P : W.C.Ob) (x y : W.G.Cut) (t : ℝ) : W.G.Cut :=
  if _h : Nonempty (Set.Icc x y) then (((W.D P).interval x y).hi t).val else x

lemma peak_eq [Nonempty (Set.Icc x y)] (P : W.C.Ob) (t : ℝ) :
    peak P x y t = (((W.D P).interval x y).hi t).val :=
  dite_eq_left ‹_›

lemma Box.bundle (h : Box P x y) : W.Bundle P := h.left.bundle

lemma Box.fact (h : Box P x y) : Fact (x ≤ y) := ⟨h.le⟩

lemma Box.nonempty (h : Box P x y) : Nonempty (Set.Icc x y) := ⟨⟨x, le_rfl, h.le⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C03.Slope.SegmentTail.lean
section
section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
open Set
variable {t : ℝ}
lemma unique_split {a b c d : SLaw} (e : a + b = c + d)
    (al : a.Lower t) (bu : b.Upper t) (cl : c.Lower t) (du : d.Upper t)
    (m : a.mass = c.mass) : a = c ∧ b = d := by
  have f (s) (ge : t ≤ s) : a.call s = c.call s := by
    simpa [(bu.mono ge).call, (du.mono ge).call] using congrArg (·.call s) e
  have p : a.moment = c.moment := by
    have x := al.put
    have y := cl.put
    rw [a.put_eq, f t le_rfl, m] at x
    rw [c.put_eq] at y
    linarith
  have ac : a = c := SLaw.call_ext fun s => by
    rcases le_total t s with g|g
    · exact f s g
    · have q := (al.mono g).put.trans (cl.mono g).put.symm
      rwa [a.put_eq, c.put_eq, p, m, sub_left_inj] at q
  rw [ac] at e
  exact ⟨ac, SLaw.call_ext fun s => by simpa using congrArg (·.call s) e⟩
open MeasureTheory

lemma lower_restrict_Ioi (a : SLaw) (t) : (a.restrict (Ioi t)).Lower t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h

lemma upper_restrict_Iio (a : SLaw) (t) : (a.restrict (Iio t)).Upper t :=
  (ae_restrict_mem measurableSet_Iio).mono fun _ h => le_of_lt h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
open Conjectures.Bsd.SeedC03.Deg
open Filter Conjectures.Bsd.SeedC03.Deg.FullOn
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Segment DistRank
variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {D : Deg L ℝ} {a b x u : L} {s t : ℝ}
namespace Segment
open Filter

omit [OrderBot L] [LenZero L] in
lemma complete_icc (a b : L) : IsComplete (Icc a b) := by
  intro f hf le
  obtain ⟨x,_,hx⟩ := IicComplete.complete b f hf (le.trans (principal_mono.mpr Icc_subset_Iic_self))
  have := hf.1
  exact ⟨x, isClosed_Icc.mem_of_tendsto (tendsto_id'.mpr hx) (le_principal_iff.mp le), hx⟩

omit [OrderBot L] [LenZero L] in
lemma iicComplete_icc (a b : L) : IicComplete (Icc a b) :=
  have := (complete_icc a b).completeSpace_coe
  ⟨fun _ => isClosed_Iic.isComplete⟩
variable (h : D.Segment a b)
include h

lemma hi_interval [Nonempty (Icc a b)] (t) :
    ((D.interval a b).hi t : L) = (D.onSeg a b).hi t := by
  have := h.fact
  have := iicComplete_icc a b
  refine (h.closedLaw.le_hi ((h.opt_interval _).mp (h.full.hi_opt t))).antisymm ?_
  have o := h.closedLaw.hi_opt t
  exact h.full.le_hi ((h.opt_interval ⟨_,o.1.2⟩).mpr o)

lemma lo_interval [Nonempty (Icc a b)] (t) :
    ((D.interval a b).lo t : L) = (D.onSeg a b).lo t := by
  have := h.fact
  have := iicComplete_icc a b
  apply Eq.symm
  refine (h.closedLaw.lo_le ((h.opt_interval _).mp (h.full.lo_opt t))).antisymm ?_
  have o := h.closedLaw.lo_opt t
  exact h.full.lo_le ((h.opt_interval ⟨_,o.1.2⟩).mpr o)

lemma Ici (t) : (D.seg a b).μ.real (Ici t) = len ((D.onSeg a b).hi t) - len a := by
  have := h.fact
  have := iicComplete_icc a b
  rw [seg, h.full.Ici, len_icc, h.hi_interval]

lemma Ioi (t) : (D.seg a b).μ.real (Ioi t) = len ((D.onSeg a b).lo t) - len a := by
  have := h.fact
  have := iicComplete_icc a b
  rw [seg, h.full.Ioi, len_icc, h.lo_interval]
end Segment

open MeasureTheory
lemma Segment.split_hi (h : D.Segment a b) (t) :
    D.seg a ((D.onSeg a b).hi t) = (D.seg a b).restrict (Set.Ici t) ∧
    D.seg ((D.onSeg a b).hi t) b = (D.seg a b).restrict (Iio t) := by
  have o := h.closedLaw.hi_opt t
  have l := h.pre o.1
  have r := h.post o.1
  obtain ⟨hl,hr⟩ := (l.opt_iff r).mp o
  refine SLaw.unique_split ?_ hl hr (SLaw.lower_restrict_Ici ..)
    (SLaw.upper_restrict_Iio ..) ?_
  · rw [← l.add r o, ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
  · rw [l.mass, SLaw.mass_restrict, h.Ici]

lemma FullOn.split_hi (h : D.FullOn u) (t) :
    D.seg ⊥ (D.hi t) = D.slope.restrict (Set.Ici t) ∧
    D.seg (D.hi t) u = D.slope.restrict (Iio t) := by
  rw [← h.seg, ← h.onSeg.hi]
  exact h.whole.split_hi t

lemma Segment.split_lo (h : D.Segment a b) (t) :
    D.seg a ((D.onSeg a b).lo t) = (D.seg a b).restrict (Set.Ioi t) ∧
    D.seg ((D.onSeg a b).lo t) b = (D.seg a b).restrict (Iic t) := by
  have o := h.closedLaw.lo_opt t
  have l := h.pre o.1
  have r := h.post o.1
  obtain ⟨hl,hr⟩ := (l.opt_iff r).mp o
  refine SLaw.unique_split ?_ hl hr (SLaw.lower_restrict_Ioi ..)
    (SLaw.upper_restrict_Iic ..) ?_
  · rw [← l.add r o, ← compl_Ioi, SLaw.restrict_add_compl _ measurableSet_Ioi]
  · rw [l.mass, SLaw.mass_restrict, h.Ioi]

lemma FullOn.split_lo (h : D.FullOn u) (t) :
    D.seg ⊥ (D.lo t) = D.slope.restrict (Set.Ioi t) ∧
    D.seg (D.lo t) u = D.slope.restrict (Iic t) := by
  rw [← h.seg, ← h.onSeg.lo]
  exact h.whole.split_lo t

omit [IicComplete L] in
lemma FullOn.split_mid (h : D.FullOn u) (ob : D.Opt s b) (oa : D.Opt t a) (ab : a ≤ b)
    {A B : Set ℝ} (ea : D.seg ⊥ a = D.slope.restrict A)
    (eb : D.seg ⊥ b = D.slope.restrict B) (m : MeasurableSet A) (sub : A ⊆ B) :
    D.seg a b = D.slope.restrict (B \ A) := by
  have e := (h.left oa.1).add_of_opt (h.segment oa.1 ob.1 ab) oa
  rw [ea, eb] at e
  have f : D.slope.restrict A + D.slope.restrict (B \ A) = D.slope.restrict B := by
    apply SLaw.ext
    simp only [SLaw.μ_add, SLaw.μ_restrict]
    have w := Measure.restrict_add_restrict_compl (μ := D.slope.μ.restrict B) m
    rwa [Measure.restrict_restrict m, Measure.restrict_restrict m.compl,
      inter_eq_self_of_subset_left sub, inter_comm _ B, ← sdiff_eq] at w
  refine SLaw.call_ext fun r => ?_
  simpa using congrArg (·.call r) (e.symm.trans f.symm)
namespace FullOn
variable (h : D.FullOn u)
include h

lemma split_Ico (st : s ≤ t) :
    D.seg (D.hi t) (D.hi s) = D.slope.restrict (Ico s t) := by
  rw [← Ici_sdiff_Ici]
  exact h.split_mid (h.hi_opt _) (h.hi_opt _) (h.antitone_hi st)
    (h.split_hi _).1 (h.split_hi _).1 measurableSet_Ici (Ici_subset_Ici.mpr st)

lemma split_Ioo (st : s < t) :
    D.seg (D.hi t) (D.lo s) = D.slope.restrict (Ioo s t) := by
  rw [← Ioi_sdiff_Ici]
  exact h.split_mid (h.lo_opt _) (h.hi_opt _) (h.lo_hi st)
    (h.split_hi _).1 (h.split_lo _).1 measurableSet_Ici (fun _ k => st.trans_le k)

lemma split_Icc (st : s ≤ t) :
    D.seg (D.lo t) (D.hi s) = D.slope.restrict (Icc s t) := by
  rw [← Ici_sdiff_Ioi]
  exact h.split_mid (h.hi_opt _) (h.lo_opt _) ((h.antitone_lo st).trans (h.lo_le_hi _))
    (h.split_lo _).1 (h.split_hi _).1 measurableSet_Ioi (fun _ k => st.trans (le_of_lt k))

lemma split_Ioc (st : s ≤ t) :
    D.seg (D.lo t) (D.lo s) = D.slope.restrict (Ioc s t) := by
  rw [← Ioi_sdiff_Ioi]
  exact h.split_mid (h.lo_opt _) (h.lo_opt _) (h.antitone_lo st)
    (h.split_lo _).1 (h.split_lo _).1 measurableSet_Ioi (Ioi_subset_Ioi st)
end FullOn
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- C06.Split.Cell.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Coh Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped NNReal
variable {W : Coh} {A B : W.C.Ob} {x y z : W.G.Cut}
namespace Box

lemma trans {x y z} (b : Box A x y) (c : Box A y z) : Box A x z :=
  ⟨b.left, c.right, b.le.trans c.le⟩

lemma low (hx : W.Reg A x) : Box A ⊥ x :=
  ⟨hx.bundle.reg_bot, hx, bot_le⟩

lemma full (ha : W.Bundle A) : Box A ⊥ (gen A).full :=
  low ha.reg_full
variable [W.Metric] (b : Box A x y)
include b

lemma seg : (W.D A).Segment x y :=
  b.left.segment b.right b.le

lemma mass : (cellLaw A x y).mass = len y - len x := b.seg.mass

lemma moment : (cellLaw A x y).moment = W.deg A y - W.deg A x := b.seg.moment

lemma peak_hi (t) : peak A x y t = ((W.D A).onSeg x y).hi t := by
  have := b.nonempty
  exact (peak_eq A t).trans (b.seg.hi_interval t)

lemma opt (t) : ((W.D A).onSeg x y).Opt t (peak A x y t) :=
  (b.peak_hi t).symm ▸ b.seg.closedLaw.hi_opt t

lemma lower (t) : Box A x (peak A x y t) :=
  ⟨b.left, (b.opt t).1.1, (b.opt t).1.2.1⟩

lemma upper (t) : Box A (peak A x y t) y :=
  ⟨(b.opt t).1.1, b.right, (b.opt t).1.2.2⟩

lemma tail (t) :
    len (peak A x y t) - len x = (cellLaw A x y).μ.real (Set.Ici t) :=
  (b.peak_hi t).symm ▸ (b.seg.Ici t).symm

lemma call (t) :
    (cellLaw A x y).call t = (W.D A).score t (peak A x y t) - (W.D A).score t x :=
  (b.seg.call t).trans (congrArg (· - _) (b.opt t).2.symm)

lemma score_le (t) (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y) :
    (W.D A).score t z ≤ (W.D A).score t (peak A x y t) :=
  (b.seg.score_le ⟨hz, l, r⟩ t).trans_eq (b.opt t).2.symm

lemma le_call (t) (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y) :
    (W.D A).score t z - (W.D A).score t x ≤ (cellLaw A x y).call t := by
  rw [b.call]; exact sub_le_sub (b.score_le t hz l r) le_rfl

lemma le_put (t) (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y) :
    (W.D A).score t z - (W.D A).score t y ≤ (cellLaw A x y).put t :=
  (sub_le_sub (b.seg.score_le ⟨hz, l, r⟩ t) le_rfl).trans_eq (b.seg.put t).symm

lemma le_peak {t} (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y)
    (e : (W.D A).score t (peak A x y t) ≤ (W.D A).score t z) :
    z ≤ peak A x y t := by
  rw [b.peak_hi]
  exact b.seg.closedLaw.le_hi ⟨⟨hz, l, r⟩, ((b.score_le t hz l r).antisymm e).trans (b.opt t).2⟩

lemma score_diff (t) : (W.D A).score t y - (W.D A).score t x =
    (cellLaw A x y).moment - t * (cellLaw A x y).mass := by
  rw [b.mass, b.moment]
  change W.deg _ _ - _ - (W.deg _ _ - _) = _
  ring

lemma peak_smul {x' y' z'} (l : Box B x' z') (r : Box B z' y') {c : ℝ≥0} {t}
    (e : cellLaw B x' y' = c • cellLaw A x y)
    (g : cellLaw B x' z' = c • cellLaw A x (peak A x y t)) :
    peak B x' y' t = z' := by
  have d := l.trans r
  have m := b.lower t
  symm
  refine eq_of_len (d.le_peak l.right l.le r.le ?_) ?_
  · rw [← sub_le_sub_iff_right ((W.D B).score t x'), ← d.call, l.score_diff, e, g,
      SLaw.call_smul, b.call, m.score_diff, SLaw.moment_smul, SLaw.mass_smul]
    exact le_of_eq (by ring)
  · rw [← sub_le_sub_iff_right (len x'), d.tail, e, SLaw.μ_smul,
      MeasureTheory.measureReal_nnreal_smul_apply, ← l.mass, g, SLaw.mass_smul, m.mass, b.tail]
end Box
variable [W.Metric]

lemma cellLaw_full (ha : W.Bundle A) : cellLaw A ⊥ (gen A).full = W.slope A :=
  ha.fullOn.seg

lemma mass_low (hx : W.Reg A x) : (cellLaw A ⊥ x).mass = len x := by
  rw [(Box.low hx).mass, LenZero.len_bot, sub_zero]

lemma moment_low (hx : W.Reg A x) : (cellLaw A ⊥ x).moment = W.deg A x := by
  rw [(Box.low hx).moment, hx.bundle.deg_bot, sub_zero]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Cat.Slice.MapTensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Slice
variable {C D : Sheet} [C.Tensor] [D.Tensor]
  (F : C.Map D) [F.Sym] {s t : C.Slice}

theorem over_split (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t)
    (v : (F.slice (s*t)).Valid) (w : (F.slice s * F.slice t).Valid) :
    Over (F.slice (s*t)) (F.slice s * F.slice t)
      (F.split s.host t.host) (F.split s.obj t.obj) :=
  ⟨v,w,by exact Arr.on_iff.mpr ⟨Eq.trans (src_split F s.host t.host) (Eq.symm (Eq.trans (host_slice F (s * t)) (congrArg (fun x => F.5 x) (host_mul s t)))), Eq.trans (tgt_split F s.host t.host) (Eq.symm (Eq.trans (host_mul (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => x * (slice F t).host) (host_slice F s)) (congrArg (fun x => F.ob s.host * x) (host_slice F t)))))⟩,by exact Arr.on_iff.mpr ⟨Eq.trans (src_split F s.obj t.obj) (Eq.symm (Eq.trans (obj_slice F (s * t)) (congrArg (fun x => F.5 x) (obj_mul s t)))), Eq.trans (tgt_split F s.obj t.obj) (Eq.symm (Eq.trans (obj_mul (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => x * (slice F t).obj) (obj_slice F s)) (congrArg (fun x => F.ob s.obj * x) (obj_slice F t)))))⟩,F.split s.mid t.mid,by exact Arr.on_iff.mpr ⟨Eq.trans (src_split F s.mid t.mid) (Eq.symm (Eq.trans (mid_slice F (s * t)) (congrArg (fun x => F.5 x) (mid_mul s t)))), Eq.trans (tgt_split F s.mid t.mid) (Eq.symm (Eq.trans (mid_mul (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => x * (slice F t).mid) (mid_slice F s)) (congrArg (fun x => F.ob s.mid * x) (mid_slice F t)))))⟩,
    (F.split_nat_on h.i k.i a.mid a.host b.mid b.host).symm,
    (F.split_nat_on h.p k.p a.mid a.obj b.mid b.obj).symm⟩
variable [F.StrictMul]

theorem slice_one : F.slice 1 = 1 :=
  Slice.ext F.ob_one F.ob_one F.ob_one F.arr_one F.arr_one

theorem slice_mul (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t) :
    F.slice (s*t) = F.slice s * F.slice t := by
  refine Slice.ext (F.ob_mul a.host b.host) (F.ob_mul a.mid b.mid)
    (F.ob_mul a.obj b.obj) ?_ ?_
  · (focus (rewrite [i_slice,i_mul,i_mul,i_slice,i_slice,arr_mul]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i h)) ((sliceDom_iff F).mp a).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i h)) ((sliceDom_iff F).mp a).left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i k)) ((sliceDom_iff F).mp b).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i k)) ((sliceDom_iff F).mp b).left; try with_reducible rfl))
  · (focus (rewrite [p_slice,p_mul,p_mul,p_slice,p_slice,arr_mul]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p h)) ((sliceDom_iff F).mp a).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p h)) ((sliceDom_iff F).mp a).right.right; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p k)) ((sliceDom_iff F).mp b).right.left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p k)) ((sliceDom_iff F).mp b).right.right; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Slice.Tensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
open Conjectures.Bsd.SeedC03.Coh.Saturated
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Slice
variable {W : Coh} {s t : W.C.Slice} {A B : W.C.Ob}
namespace Sat

theorem plus (h : W.Sat s) (k : W.Sat t) : W.Sat ((Sheet.HasPlus.plus s t)) := by
  refine ⟨h.valid.plus k.valid, h.host.plus k.host, h.obj.plus k.obj, ?_⟩
  rw [h.valid.hi_plus k.valid]
  exact h.hi.box k.hi

theorem eta_plus [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice ((Sheet.HasPlus.plus s t)) = (Sheet.HasPlus.plus (W.η.slice s) (W.η.slice t)) :=
  W.η.slice_plus h.valid k.valid (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η s.host, ⟨Map.dom_all W.η s.mid, Map.dom_all W.η s.obj⟩⟩) (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η t.host, ⟨Map.dom_all W.η t.mid, Map.dom_all W.η t.obj⟩⟩)

theorem mul (h : W.Sat s) (k : W.Sat t) : W.Sat (s * t) := by
  refine ⟨h.valid.mul_flat k.valid h.host.flat k.mid.flat,
    h.host.mul k.host, h.obj.mul k.obj, ?_⟩
  rw [hi_mul]
  exact h.hi.mul k.hi h.host k.host

theorem eta_mul [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice (s*t) = W.η.slice s * W.η.slice t :=
  W.η.slice_mul h.valid k.valid (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η s.host, ⟨Map.dom_all W.η s.mid, Map.dom_all W.η s.obj⟩⟩) (by exact (Map.sliceDom_iff W.η).mpr ⟨Map.dom_all W.η t.host, ⟨Map.dom_all W.η t.mid, Map.dom_all W.η t.obj⟩⟩)

theorem cell_iso (h : W.Sat s) :
    ∃ g, ((Sheet.Arr.On g (W.cell s.host (W.η.slice s).lo (W.η.slice s).hi) s.obj)) ∧ g.Iso := by
  obtain ⟨g,o,i⟩ := h.over_slice
  exact ⟨g.inv, ⟨by rw [Arr.src_inv, o.obj.tgt, obj_slice],
    by rw [Arr.tgt_inv, o.obj.src]⟩, i.inv⟩
end Sat
namespace Reg
variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem cell_iso_mul (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, ((Sheet.Arr.On g (W.cell (A*B) (X*Y' ⊔ X'*Y) (X'*Y')) (W.cell A X X' * W.cell B Y Y'))) ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).cell_iso
  rw [p.eta_mul q,hi_mul,p.eta.lo_mul q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h

theorem cell_iso_mul_full (x : W.Reg A X) (x' : W.Reg A X') (a : X ≤ X') (b : W.Bundle B) :
    ∃ g, ((Sheet.Arr.On g (W.cell (A*B) (X * (W.η.ob B).full) (X' * (W.η.ob B).full)) (W.cell A X X' * B))) ∧ g.Iso := by
  have p := x.slice x' a
  have h := (p.mul b.whole).cell_iso
  rw [p.eta_mul b.whole, eta_whole, hi_mul, p.eta.lo_mul_whole,
    x.eta_lo_slice x' a, x.eta_hi_slice x' a, Ob.hi_whole] at h
  exact h

theorem cell_iso_full_mul (y : W.Reg B Y) (y' : W.Reg B Y') (b : Y ≤ Y') (a : W.Bundle A) :
    ∃ g, ((Sheet.Arr.On g (W.cell (A*B) ((W.η.ob A).full * Y) ((W.η.ob A).full * Y')) (A * W.cell B Y Y'))) ∧ g.Iso := by
  have p := y.slice y' b
  have h := (a.whole.mul p).cell_iso
  rw [a.whole.eta_mul p, eta_whole, hi_mul, p.eta.lo_whole_mul,
    y.eta_lo_slice y' b, y.eta_hi_slice y' b, Ob.hi_whole] at h
  exact h

theorem cell_iso_plus (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, ((Sheet.Arr.On g (W.cell ((Sheet.HasPlus.plus A B)) ((W.η.ob A).box (W.η.ob B) X Y)
      ((W.η.ob A).box (W.η.ob B) X' Y')) ((Sheet.HasPlus.plus (W.cell A X X') (W.cell B Y Y'))))) ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.plus q).cell_iso
  rw [p.eta_plus q,p.eta.hi_plus q.eta,p.eta.lo_plus q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h
variable (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
  (a : X ≤ X') (b : Y ≤ Y')
include x x' y y' a b

theorem sat_ells :
    W.sat (A*B) (X*Y' ⊔ X'*Y) = W.sat A X * W.sat B Y' ⊔ W.sat A X' * W.sat B Y := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).sat_lo
  rw [p.eta_mul q,p.eta.lo_mul q.eta,p.valid.lo_mul q.valid,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b,
    x.lo_slice x' a,x'.hi_slice,y.lo_slice y' b,y'.hi_slice] at h
  exact h

theorem sat_sup_ells :
    W.sat (A*B) (X*Y' ⊔ X'*Y) = W.sat (A*B) (X*Y') ⊔ W.sat (A*B) (X'*Y) := by
  rw [x.sat_ells x' y y' a b, x.sat_mul y', x'.sat_mul y]

theorem deg_ells :
    W.deg (A*B) (X*Y' ⊔ X'*Y) =
      W.deg (A*B) (X*Y') + W.deg (A*B) (X'*Y) - W.deg (A*B) (X*Y) := by
  obtain ⟨g,p,i⟩ := x.cell_iso_mul x' y y' a b
  have h := W.d_iso p i
  have l : X*Y' ⊔ X'*Y ≤ X'*Y' := sup_le (mul_le_mul_left a _) (mul_le_mul_right b _)
  rw [((x.mul y').sup (x'.mul y)).d_cell (x'.mul y') l,x'.deg_mul y',
    W.d_mul (x.cell x' a), x.r_cell x' a, x.d_cell x' a, y.r_cell y' b, y.d_cell y' b] at h
  rw [x.deg_mul y', x'.deg_mul y, x.deg_mul y]
  linarith only [h]

omit [W.Strict] in
theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  rw [Cut.mul_inf_mul_cut x.le x'.le y'.le y.le, inf_eq_left.mpr a, inf_eq_right.mpr b]

theorem inf_ells_sat :
    W.sat A X * W.sat B Y' ⊓ W.sat A X' * W.sat B Y = W.sat A X * W.sat B Y := by
  rw [← x.sat_mul y', ← x'.sat_mul y, ← x.sat_mul y,
    ← (x.mul y').sat_inf (x'.mul y), x.inf_ells x' y y' a b]
end Reg
namespace Saturated
variable [W.Strict] {X X' Y Y' : W.C.Cut}
  (x : W.Saturated A X) (x' : W.Saturated A X')
  (y : W.Saturated B Y) (y' : W.Saturated B Y')
  (a : X ≤ X') (b : Y ≤ Y') (ha : W.Bundle A) (hb : W.Bundle B)
include x x' y y' a b ha hb

theorem ells : W.Saturated (A*B) (X*Y' ⊔ X'*Y) := by
  have p := ha.reg x.le
  have p' := ha.reg x'.le
  have q := hb.reg y.le
  have q' := hb.reg y'.le
  have h := ((p.mul q').sup (p'.mul q)).saturated
  rwa [p.sat_ells p' q q' (W.η.cut_mono a) (W.η.cut_mono b), x.sat_eq rfl,
    x'.sat_eq rfl, y.sat_eq rfl, y'.sat_eq rfl] at h

theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  have h := (ha.reg x.le).inf_ells_sat (ha.reg x'.le) (hb.reg y.le) (hb.reg y'.le)
    (W.η.cut_mono a) (W.η.cut_mono b)
  rwa [x.sat_eq rfl, x'.sat_eq rfl, y.sat_eq rfl, y'.sat_eq rfl] at h
end Saturated
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C06.Split.DuelOps.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Arr Cut Coh Label MeasureTheory
variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G} [Group G]
  {s : Shore o} {d : Duel o} {P Q : W.C.Ob} {x y : W.G.Cut}

lemma Root.Valid.bundle (h : o.Valid) : W.Bundle o.A := h.neutral.bundle

lemma Duel.Valid.root (h : d.Valid) : o.Valid := h.left.root

@[simp] lemma Shore.pad_B (s : Shore o) (P : W.C.Ob) : (s.pad P).B = P * s.B := rfl
namespace Duel
variable (d : Duel o)

@[simp] lemma padLeft_l : (d.padLeft P).l = d.l.pad P := rfl

@[simp] lemma padLeft_r : (d.padLeft P).r = d.r := rfl

@[simp] lemma padRight_l : (d.padRight P).l = d.l := rfl

@[simp] lemma padRight_r : (d.padRight P).r = d.r.pad P := rfl

@[simp] lemma pad_l : (d.pad P Q).l = d.l.pad P := rfl

@[simp] lemma pad_r : (d.pad P Q).r = d.r.pad Q := rfl

lemma padLeft_l_B : (d.padLeft P).l.B = P * d.l.B := rfl

lemma padLeft_r_B : (d.padLeft P).r.B = d.r.B := rfl

lemma padRight_l_B : (d.padRight P).l.B = d.l.B := rfl

lemma padRight_r_B : (d.padRight P).r.B = P * d.r.B := rfl

lemma pad_l_B : (d.pad P Q).l.B = P * d.l.B := rfl

lemma pad_r_B : (d.pad P Q).r.B = Q * d.r.B := rfl
end Duel
section
variable [W.Strict]

lemma Shore.pad_U (s : Shore o) (P : W.C.Ob) :
    (s.pad P).U.Same (s.U.insertFactor (gen P)) :=
  rehost_same _ (by exact Eq.trans (mul_assoc (gen o.A) (gen P) (gen s.B)) (Eq.symm (congrArg (fun x => gen o.A * x) (Eq.trans (congrArg (fun x => W.η.5 x) (pad_B s P)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η s.B))))))

lemma Duel.padLeft_V (d : Duel o) (P : W.C.Ob) :
    (d.padLeft P).V.Same (d.V.tensorLeft (gen P)) :=
  rehost_same _ (by exact Eq.symm (Eq.trans (Eq.trans (congrArg (fun x => x * gen (d.padLeft P).r.B) (Eq.trans (congrArg (fun x => W.η.5 x) (padLeft_l_B d)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η d.l.B)))) (congrArg (fun x => W.η.ob P * W.η.ob d.l.B * W.η.5 x) (padLeft_r_B d))) (mul_assoc (W.η.ob P) (W.η.ob d.l.B) (W.η.5 d.r.B))))

lemma Duel.padRight_V (d : Duel o) (P : W.C.Ob) :
    (d.padRight P).V.Same (d.V.insertFactor (gen P)) :=
  rehost_same _ (by exact Eq.trans (mul_assoc (gen d.l.B) (gen P) (gen d.r.B)) (Eq.symm (Eq.trans (congrArg (fun x => W.η.5 x * gen (d.padRight P).r.B) (padRight_l_B d)) (congrArg (fun x => W.η.5 d.l.B * x) (Eq.trans (congrArg (fun x => W.η.5 x) (padRight_r_B d)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η d.r.B)))))))

lemma Duel.law_padLeft (d : Duel o) (P : W.C.Ob) :
    o.game.law (d.padLeft P) = (W.r P).toNNReal • o.game.law d := by
  apply Subtype.ext
  exact (d.padLeft_V P).law_eq.trans (law_tensorLeft ..)

lemma Duel.law_padRight (d : Duel o) (P : W.C.Ob) :
    o.game.law (d.padRight P) = (W.r P).toNNReal • o.game.law d := by
  apply Subtype.ext
  exact (d.padRight_V P).law_eq.trans (law_insertFactor ..)

lemma Duel.law_pad (d : Duel o) (P Q : W.C.Ob) :
    o.game.law (d.pad P Q) = (W.r P * W.r Q).toNNReal • o.game.law d := by
  rw [pad, law_padLeft, law_padRight, Real.toNNReal_mul (W.r_nonneg _), mul_smul]
variable [MeasurableMul₂ G]

lemma Shore.Valid.pad (h : s.Valid) (p : W.Bundle P) : (s.pad P).Valid where
  root := h.root
  bundle := p.mul h.bundle
  integral := by
    have k := h.integral.insertFactor h.root.bundle p h.bundle
    rw [mul_assoc (G := W.C.Ob)] at k
    exact k.of_same (s.pad_U P)
  triangle := h.triangle.add₃ (gen P) (by exact Eq.trans (congrArg (fun x => W.η.5 x) (pad_B s P)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η s.B))) (s.pad_U P) (s.pad_U P)

lemma Duel.Valid.padLeft (h : d.Valid) (p : W.Bundle P) : (d.padLeft P).Valid where
  left := h.left.pad p
  right := h.right
  integral := by
    have k := h.integral.tensorLeft p
    rw [← mul_assoc (G := W.C.Ob)] at k
    exact k.of_same (d.padLeft_V P)
  triangle := h.triangle.add₂ (gen P) (by exact Eq.trans (congrArg (fun x => W.η.5 x) (padLeft_l_B d)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η d.l.B))) (d.l.pad_U P) (d.padLeft_V P)

lemma Duel.Valid.padRight (h : d.Valid) (p : W.Bundle P) : (d.padRight P).Valid where
  left := h.left
  right := h.right.pad p
  integral := by
    have k := h.integral.insertFactor h.left.bundle p h.right.bundle
    rw [mul_assoc (G := W.C.Ob)] at k
    exact k.of_same (d.padRight_V P)
  triangle := h.triangle.add₃ (gen P) (by exact Eq.trans (congrArg (fun x => W.η.5 x) (padRight_r_B d)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η d.r.B))) (d.padRight_V P) (d.r.pad_U P)

lemma Duel.Valid.pad (h : d.Valid) (p : W.Bundle P) (q : W.Bundle Q) :
    (d.pad P Q).Valid :=
  (h.padRight q).padLeft p

omit [W.Strict] in
lemma Duel.Valid.stable [MeasurableInv G] (h : d.Valid) (hx : d.l.Inv x) (hy : d.r.Inv y) :
    d.V.Stable (x * y) :=
  h.triangle.stable_rect h.root.pos.ne' hx.reg.le hy.reg.le hx.stable hy.stable
end
namespace Shore

omit [Group G] in
lemma Inv.inf (h : s.Inv x) (k : s.Inv y) : s.Inv (x ⊓ y) := by
  refine ⟨h.reg.inf k.reg, ?_⟩
  rw [mul_inf_cut le_rfl h.reg.le k.reg.le]
  exact h.stable.inf k.stable

omit [Group G] in
lemma Inv.sup (h : s.Inv x) (k : s.Inv y) : s.Inv (x ⊔ y) := by
  refine ⟨h.reg.sup k.reg, ?_⟩
  rw [mul_sup_cut]
  exact h.stable.sup k.stable

lemma Valid.inv_bot (h : s.Valid) : s.Inv ⊥ :=
  ⟨h.bundle.reg_bot, by simpa using s.U.stable_bot⟩

lemma Valid.inv_full (h : s.Valid) : s.Inv (gen s.B).full :=
  ⟨h.bundle.reg_full, by rw [← full_mul]; exact s.U.stable_full⟩

omit [Group G] in
lemma eq_of_same {t : Shore o} (e : s.B = t.B) (h : s.U.Same t.U) : s = t := by
  obtain ⟨_, _⟩ := s; obtain ⟨_, _⟩ := t; cases e
  exact congrArg _ h.eq
variable [W.Strict]

lemma pad_pad (s : Shore o) (P Q : W.C.Ob) : (s.pad Q).pad P = s.pad (P * Q) := by
  apply eq_of_same (by exact Eq.trans (Eq.trans (pad_B (s.pad Q) P) (congrArg (fun x => P * x) (pad_B s Q))) (Eq.symm (Eq.trans (pad_B s (P * Q)) (mul_assoc P Q s.B))))
  refine ((s.pad Q).pad_U P).trans (Same.trans ?_ (s.pad_U _).symm)
  rw [show gen (P*Q) = gen P * gen Q by exact Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η Q)]
  exact insert_assoc _ _ (by exact Eq.trans (congrArg (fun x => W.η.5 x) (pad_B s Q)) (Map.ob_mul W.η (Map.dom_all W.η Q) (Map.dom_all W.η s.B))) (s.pad_U Q)

lemma Inv.pad (h : s.Inv x) (k : W.Reg P y) : (s.pad P).Inv (y*x) := by
  refine ⟨k.mul h.reg, Stable.of_same ?_ (s.pad_U P)⟩
  have e := (s.U.into_insert_left (gen P)).map_stable (h.stable.tensorLeft k.le)
  (focus (rewrite [← mul_assoc y, map_mul_id, map_swap_mul, mul_assoc _ y] at e; rotate_left; exact k.le; exact le_refl (gen o.A).full; exact Eq.mpr (congrArg (fun x => y * (gen o.A).full ≤ x.full) (src_swap (gen P) (gen o.A))) (mul_le_full k.le (le_refl (gen o.A).full)); exact h.reg.le; try with_reducible rfl))
  exact e

lemma Valid.inv_cut (h : s.Valid) (E : Set G) : (s.pad o.A).Inv (s.U.cut E) := by
  refine ⟨h.integral.reg _, Stable.of_same ?_ (s.pad_U o.A)⟩
  have g := h.triangle.isProd.commutes_right.symm.stable_cut E
  rw [(rehost_same _ (by exact Eq.symm (mul_assoc (gen o.A) (gen o.A) (gen s.B)))).cut_eq, cut_tensorLeft] at g
  exact g

lemma Valid.inv_map (h : s.Valid) {f : W.G.Arr} (hf : W.Integral P Q f)
    (hx : (s.pad P).Inv x) : (s.pad Q).Inv ((f * (gen s.B).id).map x) := by
  refine ⟨(hf.mul (W.integral_id h.bundle)).reg_map hx.reg, ?_⟩
  have ee : s.U.Intertwines s.U ((gen o.A).id * (gen s.B).id) := by
    rw [← id_mul]; exact s.U.intertwines_id
  have hi := (ee.insertFactor (by exact on_iff.mpr ⟨src_id (gen o.A), tgt_id (gen o.A)⟩) hf.on (by exact on_iff.mpr ⟨src_id (gen s.B), tgt_id (gen s.B)⟩)).of_same (s.pad_U P) (s.pad_U Q)
  (focus (rewrite [← map_id_mul (X := gen o.A), ← mul_assoc]; rotate_left; exact le_refl (gen o.A).full; exact le_trans hx.reg.le (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (f * (gen s.B).id).src.full) (Eq.trans (congrArg (fun x => W.η.5 x) (pad_B s P)) (Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η s.B)))) (congrArg (fun x => (W.η.ob P * W.η.ob s.B).full ≤ x.full) (Eq.trans (src_mul f (gen s.B).id) (Eq.trans (congrArg (fun x => x * (gen s.B).id.src) (on_iff.mp hf.on).left) (congrArg (fun x => W.η.ob P * x) (src_id (gen s.B))))))) (le_refl (W.η.ob P * W.η.ob s.B).full)); try with_reducible rfl))
  exact hi.map_stable hx.stable
end Shore
variable {x' y' : W.G.Cut}

omit [Group G] in
structure Shore.Window (s : Shore o) (x x' : W.G.Cut) : Prop where
  lo : s.Inv x
  hi : s.Inv x'
  le : x ≤ x'

omit [Group G] in
lemma Shore.Window.sat (i : s.Window x x') : W.Sat (W.slice s.B x x') :=
  i.lo.reg.slice i.hi.reg i.le

omit [Group G] in
lemma Shore.Window.low (i : s.Window x x') : (W.η.slice (W.slice s.B x x')).lo = x :=
  i.lo.reg.eta_lo_slice i.hi.reg i.le

omit [Group G] in
lemma Shore.Window.high (i : s.Window x x') : (W.η.slice (W.slice s.B x x')).hi = x' :=
  i.lo.reg.eta_hi_slice i.hi.reg i.le

lemma Shore.Valid.window (h : s.Valid) : s.Window ⊥ (gen s.B).full :=
  ⟨h.inv_bot, h.inv_full, bot_le⟩
variable [W.Strict] [MeasurableMul₂ G]

private lemma shoreSlice (h : s.Valid) (i : s.Window x x') :
    ∃ L : Label (gen o.A * gen (W.cell s.B x x')).End G,
      OnSlice ((gen o.A).whole * W.η.slice (W.slice s.B x x')) s.U L ∧
      Shore.Valid (o := o) ⟨W.cell s.B x x', L⟩ := by
  have v := valid_whole (gen o.A)
  have w := i.sat.eta
  obtain ⟨L, hL⟩ := exists_onSlice (L := s.U) (v.mul w) rfl rfl
    (by rw [w.lo_whole_mul, i.low]; exact i.lo.stable)
    (by rw [Slice.hi_mul, hi_whole, i.high]; exact i.hi.stable)
  refine ⟨L, hL, h.root, i.sat.obj, ?_, ?_⟩
  · have a := h.root.bundle.whole
    apply h.integral.slice (a.mul i.sat)
    rw [a.eta_mul i.sat, eta_whole]
    exact hL
  · refine h.triangle.slice v v w ?_ hL hL
    rw [← Slice.whole_mul]
    exact onSlice_whole _

omit [Group G] [MeasurableMul₂ G] in
lemma windows_low (i : d.l.Window x x') (j : d.r.Window y y') :
    (W.η.slice (W.slice d.l.B x x' * W.slice d.r.B y y')).lo = x*y' ⊔ x'*y := by
  rw [i.sat.eta_mul j.sat, i.sat.eta.lo_mul j.sat.eta, i.low, i.high, j.low, j.high]

omit [Group G] [MeasurableMul₂ G] in
lemma windows_high (i : d.l.Window x x') (j : d.r.Window y y') :
    (W.η.slice (W.slice d.l.B x x' * W.slice d.r.B y y')).hi = x'*y' := by
  rw [i.sat.eta_mul j.sat, Slice.hi_mul, i.high, j.high]

lemma Duel.Valid.slice [MeasurableInv G] (h : d.Valid)
    (i : d.l.Window x x') (j : d.r.Window y y') :
    ∃ e : Duel o, e.Valid ∧ e.l.B = W.cell d.l.B x x' ∧ e.r.B = W.cell d.r.B y y' ∧
      OnSlice (W.η.slice (W.slice d.l.B x x' * W.slice d.r.B y y')) d.V e.V := by
  obtain ⟨L, a, hL⟩ := shoreSlice h.left i
  obtain ⟨N, b, hN⟩ := shoreSlice h.right j
  have v := i.sat.mul j.sat
  have k := i.sat.eta_mul j.sat
  obtain ⟨M, c⟩ := exists_onSlice (L := d.V)
    (Y := gen (W.cell d.l.B x x') * gen (W.cell d.r.B y y'))
    v.eta (by rw [k]; rfl) (by rw [k]; rfl)
    (by rw [windows_low i j]; exact (h.stable i.lo j.hi).sup (h.stable i.hi j.lo))
    (by rw [windows_high i j]; exact h.stable i.hi j.hi)
  refine ⟨⟨⟨_, L⟩, ⟨_, N⟩, M⟩, ⟨hL, hN, h.integral.slice v c, ?_⟩, rfl, rfl, c⟩
  rw [k] at c
  exact h.triangle.slice (valid_whole (gen o.A)) i.sat.eta j.sat.eta a c b
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
