import Mathlib

/-!
Open-cover spectra of first countable spaces and their separable enlargements.

Motivated by R. Z. Buzyakova’s Problem 471 in Open Problems in Topology II,
Chapter 26. Compare the transcription by the Formal Conjectures Authors,
Apache 2.0, https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter26.lean .

We combine a Bing–Hanner modification as in Dow’s double construction
(Generalized side-conditions and Moore–Mrówka, preprint Lemma 7.3,
https://doi.org/10.1016/j.topol.2015.10.016) with a countable dense extension.
The latter realizes the remainder substitution of Dow and Porter,
Cardinalities of H-closed spaces, Topology Proceedings 7 (1982), Fact 0.1.
Compare the embedding argument of Tkachenko, Lemma 4.6,
https://arxiv.org/abs/1509.02874 . For consistent topological input see Dow
and Juhász, Proposition 2.2, https://arxiv.org/abs/2012.02751 .
The two-parameter application and formal proofs are our synthesis with Codex.
No forcing argument or unconditional answer to 471 is asserted.
-/

open Set Filter Topology
open Cardinal hiding univ
open scoped Cardinal

namespace CoverSpectrum

variable {X : Type} [t : TopologicalSpace X]

abbrev isolateRemainder (D : Set X) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ D, x ∈ U → U ∈ 𝓝 x
  isOpen_univ _ _ _ := univ_mem
  isOpen_inter _ _ hs ht x hx h := inter_mem (hs x hx h.1) (ht x hx h.2)
  isOpen_sUnion _ h x hx hU := by
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp hU
    exact mem_of_superset (h u hu x hx hxu) (subset_sUnion_of_mem hu)

theorem isolate_t2 [T2Space X] (D : Set X) : @T2Space X (isolateRemainder D) := by
  refine @T2Space.mk X (isolateRemainder D) ?_
  intro x y h
  obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation h
  exact ⟨u, v, fun _ _ h' => hu.mem_nhds h', fun _ _ h' => hv.mem_nhds h', hxu, hyv, hd⟩

theorem ambient_countable [RegularSpace X] {D : Set X} (hd : Dense D)
    [FirstCountableTopology D] {x : X} (hx : x ∈ D) : (𝓝 x).IsCountablyGenerated := by
  let y : D := ⟨x, hx⟩
  obtain ⟨B, hB⟩ := exists_antitone_basis (𝓝 y)
  have h : (𝓝 x).HasBasis (fun _ : ℕ => True)
      (fun n => closure (Subtype.val '' B n)) := by
    constructor
    intro u
    constructor
    · intro hu
      obtain ⟨v, hv, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hu
      obtain ⟨n, hn⟩ := hB.mem_iff.mp (continuous_subtype_val.continuousAt (x := y) hv)
      exact ⟨n, trivial, (closure_minimal (image_subset_iff.mpr hn) hc).trans hsub⟩
    · rintro ⟨n, _, hn⟩
      exact mem_of_superset (hd.isDenseInducing_val.closure_image_mem_nhds (hB.mem n)) hn
  exact h.isCountablyGenerated

theorem isolate_first [RegularSpace X] {D : Set X} (hd : Dense D)
    [FirstCountableTopology D] : @FirstCountableTopology X (isolateRemainder D) := by
  refine @FirstCountableTopology.mk X (isolateRemainder D) ?_
  intro x
  by_cases hx : x ∈ D
  · have he : @nhds X (isolateRemainder D) x = 𝓝 x := by
      apply le_antisymm
      · exact le_nhds_iff.mpr fun u hu ho =>
          @IsOpen.mem_nhds X (isolateRemainder D) x u (fun _ _ h => ho.mem_nhds h) hu
      · exact (@le_nhds_iff X (isolateRemainder D) x _).mpr fun _ h ho => ho x hx h
    rw [he]
    exact ambient_countable hd hx
  · have ho : @IsOpen X (isolateRemainder D) {x} := by
      intro z hz h
      exact False.elim (hx ((mem_singleton_iff.mp h) ▸ hz))
    rw [(@isOpen_singleton_iff_nhds_eq_pure X (isolateRemainder D) x).mp ho]
    infer_instance

/-- Subcover bound below μ for covers of size at most κ, using ambient opens. -/
def Spectrum (A : Set X) (μ κ : Cardinal.{0}) : Prop :=
  ∀ (I : Type), mk I ≤ κ → ∀ U : I → Set X, (∀ i, IsOpen (U i)) →
    A ⊆ ⋃ i, U i → ∃ J : Set I, mk J < μ ∧ A ⊆ ⋃ i ∈ J, U i

variable {μ κ : Cardinal.{0}}

private theorem supplement {Y I : Type} (U : I → Set Y) (hall : univ ⊆ ⋃ i, U i)
    {J : Set I} (hJ : mk J < μ) (hμ : ℵ₀ ≤ μ) (hmiss : mk ((⋃ i ∈ J, U i)ᶜ : Set Y) < μ) :
    ∃ L : Set I, mk L < μ ∧ univ ⊆ ⋃ i ∈ L, U i := by
  choose f hf using fun y => mem_iUnion.mp (hall (mem_univ y))
  refine ⟨J ∪ f '' (⋃ i ∈ J, U i)ᶜ, (mk_union_le _ _).trans_lt
    (add_lt_of_lt hμ hJ (mk_image_le.trans_lt hmiss)), ?_⟩
  intro y _
  by_cases h : y ∈ ⋃ i ∈ J, U i
  · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨i, Or.inl hi, hy⟩
  · exact mem_iUnion₂.mpr ⟨f y, Or.inr ⟨y, h, rfl⟩, hf y⟩

/-- Resolving a compact space at the complement of a core. -/
theorem isolate_spectrum [CompactSpace X] [T2Space X] {D : Set X} (hne : D.Nonempty)
    (hμ : ℵ₀ ≤ μ) (hle : μ ≤ κ) :
    @Spectrum X (isolateRemainder D) univ μ κ ↔
      Spectrum D μ κ ∧ ∀ C : Set X, IsCompact C → Disjoint D C → mk C < μ := by
  constructor
  · intro h
    constructor
    · intro I hI U ho hc
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i₀, _⟩ := mem_iUnion.mp (hc hx)
      have op (i : I) : @IsOpen X (isolateRemainder D) (U i ∪ Dᶜ) := by
        intro y hy hm
        exact mem_of_superset ((ho i).mem_nhds (hm.resolve_right (not_not.mpr hy))) subset_union_left
      have cov : univ ⊆ ⋃ i, U i ∪ Dᶜ := by
        intro y _
        by_cases hy : y ∈ D
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hy)
          exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
        · exact mem_iUnion.mpr ⟨i₀, Or.inr hy⟩
      obtain ⟨J, hJ, hcov⟩ := h I hI _ op cov
      refine ⟨J, hJ, ?_⟩
      intro y hy
      obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
      exact mem_iUnion₂.mpr ⟨i, hi, hu.resolve_right (not_not.mpr hy)⟩
    · intro C hC hd
      by_contra! hm
      obtain ⟨S, hS⟩ := le_mk_iff_exists_set.mp hm
      have : Nonempty S := mk_ne_zero_iff.mp (by rw [hS]; exact (aleph0_pos.trans_le hμ).ne')
      let f : S → X := fun i => i.val.val
      have fi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
      let U (i : S) := {f i} ∪ (range f)ᶜ
      have op (i : S) : @IsOpen X (isolateRemainder D) (U i) := by
        intro y hy _
        apply mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp hd hy))
        exact subset_trans (compl_subset_compl.mpr (range_subset_iff.mpr fun j => j.val.property))
          subset_union_right
      have cov : univ ⊆ ⋃ i, U i := by
        intro y _
        by_cases hy : y ∈ range f
        · obtain ⟨i, rfl⟩ := hy
          exact mem_iUnion.mpr ⟨i, Or.inl rfl⟩
        · exact mem_iUnion.mpr ⟨Classical.choice this, Or.inr hy⟩
      obtain ⟨J, hJ, hcov⟩ := h S (hS.le.trans hle) U op cov
      have allJ : J = univ := by
        apply eq_univ_iff_forall.mpr
        intro i
        obtain ⟨j, hj, hu⟩ := mem_iUnion₂.mp (hcov (mem_univ (f i)))
        have eq : i = j := fi (hu.resolve_right (not_not.mpr (mem_range_self i)))
        exact eq.symm ▸ hj
      rw [allJ, mk_univ, hS] at hJ
      exact lt_irrefl _ hJ
  · rintro ⟨hD,hr⟩ I hI U ho hc
    let W := fun i => interior (U i)
    have hcov : D ⊆ ⋃ i, W i := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ x))
      exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (ho i x hx hi)⟩
    obtain ⟨A, hA, hsub⟩ := hD I hI W (fun _ => isOpen_interior) hcov
    have hop : IsOpen (⋃ i ∈ A, W i) := isOpen_biUnion fun _ _ => isOpen_interior
    have hrest := hr _ hop.isClosed_compl.isCompact
      (disjoint_left.mpr fun _ hx hn => hn (hsub hx))
    apply supplement U hc hA hμ
    refine (mk_le_mk_of_subset (compl_subset_compl.mpr ?_)).trans_lt hrest
    exact iUnion₂_mono fun _ _ => interior_subset

section Extension

variable {Y : Type} [TopologicalSpace Y] {e : X → Y}

theorem tight_enlargement [FirstCountableTopology X] (he : IsClosedEmbedding e)
    (hr : (range e)ᶜ.Countable) (A : Set Y) (y : Y) (hy : y ∈ closure A) :
    ∃ B ⊆ A, B.Countable ∧ y ∈ closure B := by
  have hdec : A ⊆ e '' (e ⁻¹' A) ∪ (A ∩ (range e)ᶜ) := by
    intro z hz
    by_cases h : z ∈ range e
    · obtain ⟨x, rfl⟩ := h
      exact Or.inl ⟨x, hz, rfl⟩
    · exact Or.inr ⟨hz, h⟩
  have hcl := closure_mono hdec hy
  rw [closure_union, he.closure_image_eq] at hcl
  rcases hcl with ⟨x, hx, rfl⟩ | hu
  · obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hx
    refine ⟨range (e ∘ s), ?_, countable_range _, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hs i
    · exact mem_closure_of_tendsto ((he.continuous.tendsto x).comp ht)
        (Eventually.of_forall fun i => mem_range_self i)
  · exact ⟨_, inter_subset_left, hr.mono inter_subset_right, hu⟩

theorem singleton_enlargement [T1Space X] [T1Space Y] [FirstCountableTopology X]
    (he : IsClosedEmbedding e) (hr : (range e)ᶜ.Countable)
    (hi : ∀ y ∉ range e, IsOpen ({y} : Set Y)) (y : Y) : IsGδ ({y} : Set Y) := by
  by_cases h : y ∈ range e
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨U, ho, hU⟩ := (IsGδ.singleton x).eq_iInter_nat
    choose V hv hm using fun n => he.isInducing.isOpen_iff.mp (ho n)
    have ht : range e = ((range e)ᶜ)ᶜ := (compl_compl _).symm
    have hg : IsGδ (range e) := ht.symm ▸ hr.isGδ_compl
    have heq : ({e x} : Set Y) = range e ∩ ⋂ i, V i := by
      calc
        _ = e '' ({x} : Set X) := image_singleton.symm
        _ = e '' (e ⁻¹' ⋂ i, V i) := by rw [hU, preimage_iInter]; simp only [hm]
        _ = _ := by rw [image_preimage_eq_inter_range, inter_comm]
    rw [heq]
    exact hg.inter (IsGδ.iInter_of_isOpen hv)
  · exact (hi y h).isGδ

end Extension

/-- A copy of X with a countable extra layer. -/
inductive Extension (X : Type)
  | point (x : X)
  | extra (a : ℕ × ℕ)

namespace Extension

variable {Z : Type} [TopologicalSpace Z] (f : X → Z) (d : ℕ → Z)

/-- The points of X retain their relative topology. An open set containing x
also includes a cofinite collection of copies of the dense sequence near f x. -/
abbrev attached : TopologicalSpace (Extension X) where
  IsOpen U := IsOpen (point ⁻¹' U) ∧
    ∀ x, point x ∈ U → ∃ V ∈ 𝓝 (f x), ∃ S : Set (ℕ × ℕ), S.Finite ∧
      ∀ i j : ℕ, d i ∈ V → (i, j) ∉ S → extra (i, j) ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨univ, univ_mem, ∅, finite_empty, fun _ _ _ _ => trivial⟩⟩
  isOpen_inter _ _ ha hb := by
    refine ⟨ha.1.inter hb.1, ?_⟩
    intro x hx
    obtain ⟨v, hv, m, fm, hm⟩ := ha.2 x hx.1
    obtain ⟨w, hw, n, fn, hn⟩ := hb.2 x hx.2
    exact ⟨v ∩ w, inter_mem hv hw, m ∪ n, fm.union fn, fun i j h hij =>
      ⟨hm i j h.1 (fun k => hij (Or.inl k)), hn i j h.2 (fun k => hij (Or.inr k))⟩⟩
  isOpen_sUnion S h := by
    constructor
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun u hu => (h u hu).1
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp hx
      obtain ⟨v, hv, n, fn, hn⟩ := (h u hu).2 x hxu
      exact ⟨v, hv, n, fn, fun i j hi hj => mem_sUnion.mpr ⟨u, hu, hn i j hi hj⟩⟩

theorem point_closedEmbedding :
    @IsClosedEmbedding X (Extension X) t (attached f d) point := by
  let _ := attached f d
  have hcont : Continuous (point : X → Extension X) := continuous_def.mpr fun _ h => h.1
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcont
    (fun _ _ h => point.inj h) ?_
  intro A hA
  apply isOpen_compl_iff.mp
  have ht : point ⁻¹' ((point '' A : Set (Extension X))ᶜ) = Aᶜ := by
    rw [preimage_compl, preimage_image_eq _ (fun _ _ h => point.inj h)]
  refine ⟨ht.symm ▸ hA.isOpen_compl, ?_⟩
  intro x _
  refine ⟨univ, univ_mem, ∅, finite_empty, ?_⟩
  rintro i j _ _ ⟨z, _, h⟩
  cases h

omit t in
private theorem empty_extra (a : ℕ × ℕ) :
    point ⁻¹' ({extra a} : Set (Extension X)) = ∅ := by
  ext
  simp

theorem outside_open : ∀ y ∉ range (point : X → Extension X),
    @IsOpen _ (attached f d) {y} := by
  rintro (x | a) hy
  · exact (hy (mem_range_self x)).elim
  · constructor
    · rw [empty_extra]; exact isOpen_empty
    · intro x hx
      cases mem_singleton_iff.mp hx

omit t in
theorem countable_outside : (range (point : X → Extension X))ᶜ.Countable := by
  refine (countable_range (extra : ℕ × ℕ → Extension X)).mono ?_
  rintro (x | a) hy
  · exact (hy (mem_range_self x)).elim
  · exact mem_range_self a

theorem separated [T2Space Z] (hf : Continuous f) (hi : Function.Injective f) :
    @T2Space (Extension X) (attached f d) := by
  let _ := attached f d
  have hpair : ∀ a : ℕ × ℕ, IsOpen ({extra a} : Set (Extension X)) ∧
      IsOpen ({extra a}ᶜ : Set (Extension X)) := by
    intro a
    refine ⟨outside_open f d _ (by rintro ⟨x, h⟩; cases h), ?_⟩
    constructor
    · rw [preimage_compl, empty_extra, compl_empty]; exact isOpen_univ
    · intro x _
      exact ⟨univ, univ_mem, {a}, finite_singleton _, fun i j _ h e => h (extra.inj e)⟩
  let p : Extension X → Z := fun z =>
    match z with
    | point x => f x
    | extra a => d a.1
  have hopen : ∀ u : Set Z, IsOpen u → IsOpen (p ⁻¹' u) := by
    intro u hu
    exact ⟨hu.preimage hf, fun _ hx => ⟨u, hu.mem_nhds hx, ∅, finite_empty, fun _ _ h _ => h⟩⟩
  constructor
  rintro (x | a) (y | b) h
  · have hne : f x ≠ f y := fun he => h (congrArg point (hi he))
    obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := t2_separation hne
    exact ⟨_, _, hopen U hu, hopen V hv, hx, hy, hd.preimage p⟩
  · exact ⟨_, _, (hpair b).2, (hpair b).1, h, rfl, disjoint_compl_left⟩
  · exact ⟨_, _, (hpair a).1, (hpair a).2, rfl, Ne.symm h, disjoint_compl_right⟩
  · exact ⟨_, _, (hpair a).1, (hpair a).2, rfl, Ne.symm h, disjoint_compl_right⟩

theorem extra_dense (hd : DenseRange d) :
    @Dense (Extension X) (attached f d) (range extra) := by
  let _ := attached f d
  rintro (x | a)
  · apply mem_closure_iff.mpr
    intro U ho hx
    obtain ⟨V, hv, n, fn, hn⟩ := ho.2 x hx
    obtain ⟨i, hi⟩ := hd.mem_nhds hv
    obtain ⟨j, hj⟩ := (fn.image Prod.snd).exists_notMem
    exact ⟨extra (i, j), hn i j hi (fun h => hj ⟨_, h, rfl⟩), mem_range_self (i, j)⟩
  · exact subset_closure (mem_range_self a)

theorem separable (hd : DenseRange d) : @TopologicalSpace.SeparableSpace
    (Extension X) (attached f d) := by
  let _ := attached f d
  exact TopologicalSpace.SeparableSpace.of_denseRange _ (extra_dense f d hd)

/-- Every open neighborhood of the copy has finite complement.
This is the point where compactness of the target is used. -/
theorem cofinite [CompactSpace Z] (hf : Function.Surjective f)
    (U : Set (Extension X)) (hu : @IsOpen _ (attached f d) U)
    (h : ∀ x, point x ∈ U) : Uᶜ.Finite := by
  have hZ (z : Z) : ∃ V ∈ 𝓝 z, ∃ S : Set (ℕ × ℕ), S.Finite ∧
      ∀ i j : ℕ, d i ∈ V → (i, j) ∉ S → extra (i, j) ∈ U := by
    obtain ⟨x, rfl⟩ := hf z
    exact hu.2 x (h x)
  choose V hv S hs hh using hZ
  obtain ⟨F, _, hF⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hv x)
  refine Set.Finite.subset ((F.finite_toSet.biUnion fun i _ => hs i).image extra) ?_
  rintro (x | ⟨i,j⟩) hy
  · exact (hy (h x)).elim
  obtain ⟨z,hz,hi⟩ := mem_iUnion₂.mp (hF (mem_univ (d i)))
  have hm : (i,j) ∈ S z := Classical.byContradiction fun hn => hy (hh z i j hi hn)
  exact ⟨(i,j), mem_iUnion₂.mpr ⟨z,hz,hm⟩, rfl⟩

/-- A finite union can be chosen dense even if no small subcover exists. -/
theorem finite_dense [CompactSpace Z] (hf : Function.Surjective f) (hd : DenseRange d)
    (I : Type) (U : I → Set (Extension X)) (ho : ∀ i, @IsOpen _ (attached f d) (U i))
    (hc : univ ⊆ ⋃ i, U i) :
    ∃ A : Set I, A.Finite ∧ @Dense _ (attached f d) (⋃ i ∈ A, U i) := by
  have hz (z : Z) : ∃ k : I, ∃ V ∈ 𝓝 z, ∃ S : Set (ℕ × ℕ), S.Finite ∧
      ∀ i j : ℕ, d i ∈ V → (i,j) ∉ S → extra (i,j) ∈ U k := by
    obtain ⟨x,rfl⟩ := hf z
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hc (mem_univ (point x)))
    exact ⟨k,(ho k).2 x hk⟩
  choose k V hv S hs hh using hz
  obtain ⟨F, _, hF⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hv x)
  choose g hg using fun a => mem_iUnion.mp (hc (mem_univ (extra a)))
  let _ := attached f d
  refine ⟨k '' (F : Set Z) ∪ g '' (⋃ z ∈ (F : Set Z), S z), (F.finite_toSet.image k).union
    ((F.finite_toSet.biUnion fun z _ => hs z).image g), Dense.mono ?_ (extra_dense f d hd)⟩
  rintro _ ⟨⟨i,j⟩, rfl⟩
  obtain ⟨z,hz,hi⟩ := mem_iUnion₂.mp (hF (mem_univ (d i)))
  by_cases ha : (i,j) ∈ S z
  · exact mem_iUnion₂.mpr ⟨g (i,j),Or.inr ⟨_,mem_iUnion₂.mpr ⟨z,hz,ha⟩,rfl⟩,hg _⟩
  · exact mem_iUnion₂.mpr ⟨k z,Or.inl ⟨z,hz,rfl⟩,hh z i j hi ha⟩

end Extension

/-- Closed embeddings which leave only finitely many points outside any
neighborhood of the image preserve every infinite subcover bound. -/
theorem cofinite_spectrum {Y : Type} [TopologicalSpace Y] {e : X → Y} [Nonempty X] (he : IsClosedEmbedding e)
    (hc : ∀ U : Set Y, IsOpen U → (∀ x, e x ∈ U) → Uᶜ.Finite)
    (hμ : ℵ₀ ≤ μ) :
    Spectrum (univ : Set Y) μ κ ↔ Spectrum (univ : Set X) μ κ := by
  constructor
  · intro h I hI U ho hu
    let V (i : I) := (e '' (U i)ᶜ)ᶜ
    have op (i : I) : IsOpen (V i) :=
      (he.isClosedMap _ (ho i).isClosed_compl).isOpen_compl
    have eq (i : I) (x : X) : e x ∈ V i ↔ x ∈ U i := by
      simp [V, he.injective.mem_set_image]
    have cov : univ ⊆ ⋃ i, V i := by
      intro y _
      by_cases hy : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hu (mem_univ x))
        exact mem_iUnion.mpr ⟨i, (eq i x).mpr hi⟩
      · obtain ⟨x⟩ := ‹Nonempty X›
        obtain ⟨i, _⟩ := mem_iUnion.mp (hu (mem_univ x))
        exact mem_iUnion.mpr ⟨i, fun h => hy (image_subset_range _ _ h)⟩
    obtain ⟨J,hJ,hsub⟩ := h I hI V op cov
    refine ⟨J,hJ,?_⟩
    intro x _
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hsub (mem_univ (e x)))
    exact mem_iUnion₂.mpr ⟨i,hi,(eq i x).mp hx⟩
  · intro h I hI U ho hu
    obtain ⟨J,hJ,hsub⟩ := h I hI (fun i => e ⁻¹' U i)
      (fun i => (ho i).preimage he.continuous) (fun x _ => by
        rw [← preimage_iUnion]
        exact hu (mem_univ (e x)))
    refine supplement U hu hJ hμ (lt_of_lt_of_le (mk_lt_aleph0_iff.mpr
      (finite_coe_iff.mpr (hc _ (isOpen_biUnion fun i _ => ho i) ?_))) hμ)
    intro x
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hsub (mem_univ x))
    exact mem_iUnion₂.mpr ⟨i,hi,hx⟩

theorem compact_iff_spectrum :
    CompactSpace X ↔ ∀ ν : Cardinal.{0}, Spectrum (univ : Set X) ℵ₀ ν := by
  constructor
  · intro _ _ I _ U ho hu
    obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U ho hu
    exact ⟨J, mk_lt_aleph0_iff.mpr (finite_coe_iff.mpr J.finite_toSet), hJ⟩
  · intro h
    constructor
    apply isCompact_iff_finite_subcover.mpr
    intro I U ho hu
    obtain ⟨J,hJ,hsub⟩ := h (mk I) I le_rfl U ho hu
    have hf := finite_coe_iff.mp (mk_lt_aleph0_iff.mp hJ)
    exact ⟨hf.toFinset, by simpa using hsub⟩

/-- Compactness of the coarser realization uses the same cofinite argument. -/
theorem coarser_compact [CompactSpace X] [Nonempty X] (d : ℕ → X) :
    @CompactSpace (Extension X) (Extension.attached (id : X → X) d) := by
  let _ := Extension.attached (id : X → X) d
  apply compact_iff_spectrum.mpr
  intro ν
  apply (cofinite_spectrum (Extension.point_closedEmbedding id d)
    (Extension.cofinite id d Function.surjective_id) le_rfl).mpr
  exact compact_iff_spectrum.mp ‹CompactSpace X› ν

/-- One pair realizes the whole spectrum, including finite and countable subcovers. -/
theorem simultaneous [Nonempty X] [CompactSpace X] [T2Space X]
    [TopologicalSpace.SeparableSpace X] {D : Set X} (hd : Dense D)
    [FirstCountableTopology D] :
    ∃ (ρ : TopologicalSpace X) (Y : Type) (u : TopologicalSpace Y)
      (v : TopologicalSpace Y) (e : X → Y),
      @T2Space X ρ ∧ @FirstCountableTopology X ρ ∧ @Continuous X X ρ t id ∧
      @T2Space Y u ∧ @TopologicalSpace.SeparableSpace Y u ∧
      @T2Space Y v ∧ @CompactSpace Y v ∧ @Continuous Y Y u v id ∧
      @IsClosedEmbedding X Y ρ u e ∧ @IsClosedEmbedding X Y t v e ∧
      (range e)ᶜ.Countable ∧ @Dense Y u (range e)ᶜ ∧
      (∀ y ∉ range e, @IsOpen Y u {y}) ∧
      (∀ W, @IsOpen Y u W → range e ⊆ W → Wᶜ.Finite) ∧
      (∀ (I : Type) (U : I → Set Y), (∀ i, @IsOpen Y u (U i)) → univ ⊆ ⋃ i, U i →
        ∃ J : Set I, J.Finite ∧ @Dense Y u (⋃ i ∈ J, U i)) ∧
      (let _ : TopologicalSpace Y := u
       (∀ y : Y, IsGδ ({y} : Set Y)) ∧
       ∀ (A : Set Y) (y : Y), y ∈ closure A → ∃ B ⊆ A, B.Countable ∧ y ∈ closure B) ∧
      ∀ μ κ : Cardinal.{0}, ℵ₀ ≤ μ → μ ≤ κ →
        (@Spectrum Y u univ μ κ ↔ @Spectrum X ρ univ μ κ) ∧
        (@Spectrum X ρ univ μ κ ↔ @Spectrum X t D μ κ ∧
          ∀ C : Set X, @IsCompact X t C → Disjoint D C → mk C < μ) := by
  obtain ⟨d, h⟩ := TopologicalSpace.exists_dense_seq X
  let ρ := isolateRemainder D
  let _ := t
  let u := @Extension.attached X ρ X t id d
  let v := Extension.attached (id : X → X) d
  let _ := u
  have hT : @T2Space X ρ := isolate_t2 D
  have hF : @FirstCountableTopology X ρ := isolate_first hd
  have hI : @Continuous X X ρ t id :=
    (@continuous_def X X ρ t id).mpr fun _ ho _ _ hx => ho.mem_nhds hx
  have hU : @T2Space (Extension X) u :=
    @Extension.separated X ρ X t id d _ hI Function.injective_id
  have hE := @Extension.point_closedEmbedding X ρ X t id d
  have hN := @Extension.cofinite X ρ X t id d _ Function.surjective_id
  have hR := @Extension.countable_outside X
  have hO := @Extension.outside_open X ρ X t id d
  refine ⟨ρ, Extension X, u, v, Extension.point, hT, hF, hI, hU,
    @Extension.separable X ρ X t id d h, Extension.separated id d continuous_id Function.injective_id,
    coarser_compact d, ?_, hE, Extension.point_closedEmbedding id d, hR, ?_, hO,
    fun W hw hsub => hN W hw (fun x => hsub (mem_range_self x)),
    @Extension.finite_dense X ρ X t id d _ Function.surjective_id h, ?_, ?_⟩
  · apply (@continuous_def _ _ u v id).mpr
    intro W hw
    exact ⟨fun _ _ hx => hw.1.mem_nhds hx, hw.2⟩
  · refine Dense.mono ?_ (@Extension.extra_dense X ρ X t id d h)
    rintro _ ⟨a, rfl⟩ ⟨x, he⟩
    cases he
  · let _ : TopologicalSpace (Extension X) := u
    let _ : TopologicalSpace X := ρ
    exact ⟨singleton_enlargement hE hR hO, tight_enlargement hE hR⟩
  · intro μ κ hμ hle
    refine ⟨?_, isolate_spectrum hd.nonempty hμ hle⟩
    let _ := ρ
    exact cofinite_spectrum hE hN hμ

/-- A noncompact core admitting finite reductions strictly below its own
cardinality has exactly one obstruction interval at each cover size. -/
theorem core_threshold {D : Set X} (hn : ¬ IsCompact D)
    (hsmall : ∀ (I : Type), mk I < mk D → ∀ U : I → Set X,
      (∀ i, IsOpen (U i)) → D ⊆ ⋃ i, U i →
        ∃ J : Set I, J.Finite ∧ D ⊆ ⋃ i ∈ J, U i)
    (hμ : ℵ₀ ≤ μ) :
    Spectrum D μ κ ↔ κ < mk D ∨ mk D < μ := by
  constructor
  · intro h
    by_contra! he
    apply hn
    apply isCompact_iff_finite_subcover.mpr
    intro I U ho hu
    classical
    choose p hp using fun x : D => mem_iUnion.mp (hu x.property)
    obtain ⟨A,ha,hs⟩ := h D he.1 (fun x => U (p x)) (fun x => ho _) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩)
    obtain ⟨B,hb,ht⟩ := hsmall A (ha.trans_le he.2) (fun i => U (p i.val)) (fun _ => ho _)
      (fun x hx => by
        obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
        exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩)
    refine ⟨hb.toFinset.image (fun i => p i.val), ?_⟩
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨i,hb.mem_toFinset.mpr hi,rfl⟩,hx'⟩
  · rintro (h | h) I hI U ho hu
    · obtain ⟨A,ha,hs⟩ := hsmall I (hI.trans_lt h) U ho hu
      exact ⟨A,(mk_lt_aleph0_iff.mpr (finite_coe_iff.mpr ha)).trans_le hμ,hs⟩
    · choose p hp using fun x : D => mem_iUnion.mp (hu x.property)
      exact ⟨range p, mk_range_le.trans_lt h,
        fun x hx => mem_iUnion₂.mpr ⟨p ⟨x,hx⟩, mem_range_self _, hp ⟨x,hx⟩⟩⟩

omit t in
theorem size_of_dense_layer {Y : Type} {e : X → Y} (h : Function.Injective e)
    (hr : (range e)ᶜ.Countable) (hx : ℵ₀ ≤ mk X) : mk Y = mk X := by
  refine le_antisymm ?_ (mk_le_of_injective h)
  have hr' : mk ((range e)ᶜ : Set Y) ≤ ℵ₀ := mk_le_aleph0_iff.mpr hr.to_subtype
  calc
    mk Y = mk ((range e ∪ (range e)ᶜ) : Set Y) := by rw [union_compl_self, mk_univ]
    _ ≤ mk X + ℵ₀ := (mk_union_le _ _).trans (add_le_add mk_range_le hr')
    _ = mk X := Cardinal.add_eq_left hx hx

theorem exact_spectrum [CompactSpace X] [T2Space X] [TopologicalSpace.SeparableSpace X]
    {D : Set X} (hd : Dense D) (hne : D ≠ univ)
    [FirstCountableTopology D] (hi : ℵ₀ ≤ mk D)
    (hsmall : ∀ (I : Type), mk I < mk D → ∀ U : I → Set X,
      (∀ i, IsOpen (U i)) → D ⊆ ⋃ i, U i →
        ∃ J : Set I, J.Finite ∧ D ⊆ ⋃ i ∈ J, U i)
    (hr : ∀ C : Set X, IsCompact C → Disjoint D C → C.Finite) :
    ∃ (Y : Type) (u : TopologicalSpace Y),
      mk Y = mk X ∧ T2Space Y ∧
      (∃ v : TopologicalSpace Y, @T2Space Y v ∧ @CompactSpace Y v ∧ @Continuous Y Y u v id) ∧
      (∃ E : Set Y, E.Countable ∧ Dense E ∧ ∀ y ∈ E, IsOpen ({y} : Set Y)) ∧
      (∀ (A : Set Y) (y : Y), y ∈ closure A → ∃ B ⊆ A, B.Countable ∧ y ∈ closure B) ∧
      (∀ y : Y, IsGδ ({y} : Set Y)) ∧
      (∀ (I : Type) (U : I → Set Y), (∀ i, IsOpen (U i)) → univ ⊆ ⋃ i, U i →
        ∃ J : Set I, J.Finite ∧ Dense (⋃ i ∈ J, U i)) ∧
      ∀ μ κ : Cardinal.{0}, ℵ₀ ≤ μ → μ ≤ κ →
        (Spectrum (univ : Set Y) μ κ ↔ κ < mk D ∨ mk D < μ) := by
  have hx := hi.trans (mk_set_le D)
  have : Nonempty X := mk_ne_zero_iff.mp (aleph0_pos.trans_le hx).ne'
  have hn : ¬ IsCompact D := fun hc => hne (hc.isClosed.closure_eq.symm.trans hd.closure_eq)
  have cr := fun μ κ hμ => core_threshold (μ := μ) (κ := κ) hn hsmall hμ
  obtain ⟨ρ,Y,u,v,e,_,_,_,hT,_,hV,hC,hI,he,_,hR,hE,hO,_,hF,⟨hG,hL⟩,h⟩ := simultaneous hd
  let _ := u
  refine ⟨Y,u,size_of_dense_layer he.injective hR hx,hT,⟨v,hV,hC,hI⟩,
    ⟨_,hR,hE,hO⟩,hL,hG,hF,?_⟩
  intro μ κ hμ hle
  have hfin : ∀ C : Set X, @IsCompact X t C → Disjoint D C → mk C < μ :=
    fun C hc hdc => (mk_lt_aleph0_iff.mpr (finite_coe_iff.mpr (hr C hc hdc))).trans_le hμ
  obtain ⟨hY,hX⟩ := h μ κ hμ hle
  exact hY.trans (hX.trans ((and_iff_left hfin).trans (cr μ κ hμ)))

end CoverSpectrum

theorem Conjectures.BookProblems.ExactCoverSpectrum : (by
  classical
  exact
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace.SeparableSpace X] {D : Set X},
      Dense D → D ≠ Set.univ → FirstCountableTopology D → Cardinal.aleph0 ≤ Cardinal.mk D →
      (∀ (I : Type), Cardinal.mk I < Cardinal.mk D → ∀ U : I → Set X,
        (∀ i, IsOpen (U i)) → D ⊆ ⋃ i, U i →
          ∃ J : Set I, J.Finite ∧ D ⊆ ⋃ i ∈ J, U i) →
      (∀ C : Set X, IsCompact C → Disjoint D C → C.Finite) →
      ∃ (Y : Type) (u : TopologicalSpace Y),
        Cardinal.mk Y = Cardinal.mk X ∧ T2Space Y ∧
        (∃ v : TopologicalSpace Y, @T2Space Y v ∧ @CompactSpace Y v ∧ @Continuous Y Y u v id) ∧
        (∃ E : Set Y, E.Countable ∧ Dense E ∧ ∀ y ∈ E, IsOpen ({y} : Set Y)) ∧
        (∀ (A : Set Y) (y : Y), y ∈ closure A → ∃ B ⊆ A, B.Countable ∧ y ∈ closure B) ∧
        (∀ y : Y, IsGδ ({y} : Set Y)) ∧
        (∀ (I : Type) (U : I → Set Y), (∀ i, IsOpen (U i)) → Set.univ ⊆ ⋃ i, U i →
          ∃ J : Set I, J.Finite ∧ Dense (⋃ i ∈ J, U i)) ∧
        ∀ μ κ : Cardinal.{0}, Cardinal.aleph0 ≤ μ → μ ≤ κ →
          ((∀ (I : Type), Cardinal.mk I ≤ κ → ∀ U : I → Set Y,
            (∀ i, IsOpen (U i)) → Set.univ ⊆ ⋃ i, U i →
              ∃ J : Set I, Cardinal.mk J < μ ∧ Set.univ ⊆ ⋃ i ∈ J, U i) ↔
            (κ < Cardinal.mk D ∨ Cardinal.mk D < μ))) := by
  intro X _ _ _ _ D hd hne hf hi hsmall hr
  exact CoverSpectrum.exact_spectrum hd hne hi hsmall hr
