import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonRightFirstMovement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalOwnerRootCommonRankFromOriginalPrefix

/-! # Relative regularity at the first-moving comparison critical point

The comparison graph fixes every source-owned function whose domain and values
are below its critical point.  A short cofinal graph in the source would
therefore be fixed as an unbounded graph at the moved image, contradicting the
source bound supplied by the same graph.  The rank-numbering handoff keeps the
inaccessible and closure certificates as separate explicit inputs.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

private theoremₛ sc_omega_bound_failure_l {ω X δ : M.Domain} :
    ¬ Sc_omega_bound_d ω X δ ↔ ∃ f, M.mem f X ∧ Fn0_d ω δ f ∧
      ∀ β, M.mem β δ → ∃ n y, Rd_entry_d n y f ∧ ¬ M.mem y β := by
  classical
  unfold Sc_omega_bound_d
  constructor
  · intro h
    apply Classical.byContradiction
    intro noUnbounded
    apply h
    intro f hfX hfn
    apply Classical.byContradiction
    intro noBound
    apply noUnbounded
    refine ⟨f, hfX, hfn, ?_⟩
    intro β hβ
    apply Classical.byContradiction
    intro noEscape
    apply noBound
    refine ⟨β, hβ, ?_⟩
    intro n y hny
    apply Classical.byContradiction
    intro outside
    exact noEscape ⟨n, y, hny, outside⟩
  · rintro ⟨f, hfX, hfn, hunbound⟩ hall
    obtain_dep ⟨β, hβ, hbound⟩ := hall f hfX hfn
    obtain_dep ⟨n, y, hny, hy⟩ := hunbound β hβ
    exact hy (hbound n y hny)

variable (Z : M.Models ZF)

/-- The actual comparison critical point is regular relative to its source.
    No ambient rank or inaccessible-closure hypothesis is used. -/
theoremₛ js_cover_critical_regular_l
    {ω μ K W R c d Y S j χ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j μ χ) :
    Sc_regular_d W μ := by
  intro δ hδ
  apply Classical.byContradiction
  intro hbound
  obtain_dep ⟨f, hfW, hfn, hunbound⟩ := (sc_omega_bound_failure_l).mp hbound
  have hδj : Rd_entry_d δ δ j := critical.fixed δ hδ
  have hfj : Rd_entry_d f f j :=
    compare.fixed_function_l Z source.omega source.transitive ty sourceModel target
      hδj (fun n hn => critical.fixed n (critical.ordinal.transitive δ hδ n hn))
      source.cardinal_mem hfW hfn
      (fun n y hny => critical.fixed y ((hfn.bound_l hny).2))
  let φ : Formula 1 3 :=
    .forallMem (.bound 1)
      (.existsMem (.bound 1)
        (.existsMem (.bound 3)
          (.conj (rd_entry0_m (.bound 1) .newest (.bound 5))
            (.neg (.mem .newest (.bound 2))))))
  let ρ : Env M 3 :=
    ⟨Fin.cases δ (Fin.cases μ (Fin.cases f (fun _ => δ))), fun _ => δ⟩
  let η : Env M 3 :=
    ⟨Fin.cases δ (Fin.cases χ (Fin.cases f (fun _ => δ))), fun _ => δ⟩
  have readρ : Formula.satisfies ρ φ ↔
      ∀ β, M.mem β μ → ∃ n, M.mem n δ ∧ ∃ y, M.mem y μ ∧
        Rd_entry_d n y f ∧ ¬ M.mem y β := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1] <;> rfl
  have readη : Formula.satisfies η φ ↔
      ∀ β, M.mem β χ → ∃ n, M.mem n δ ∧ ∃ y, M.mem y χ ∧
        Rd_entry_d n y f ∧ ¬ M.mem y β := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1] <;> rfl
  have sourceUnbounded : Formula.satisfies ρ φ := (readρ).mpr (by
    intro β hβ
    obtain_dep ⟨n, y, hny, hy⟩ := hunbound β hβ
    exact ⟨n, (hfn.bound_l hny).1, y,
      (hfn.bound_l hny).2, hny, hy⟩)
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive ty sourceModel target
    compare φ (by dsimp only [φ]; decide)
    (.forallMem _ (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))))
    ρ η (Fin.cases hδj (Fin.cases critical.image (Fin.cases hfj (fun i => Fin.elim0 i))))
  have targetUnbounded := (readη).mp (transfer.mp sourceUnbounded)
  have hμχ : M.mem μ χ := by
    have le := compare.ordinal_le_l Z source.omega source.transitive ty sourceModel target
      critical.image critical.ordinal
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal critical.ordinal_image with eq | lt | gt
    · exact (critical.moved eq).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) χ (le χ gt)).elim
  obtain_dep ⟨n, _, y, _, hny, hy⟩ := targetUnbounded μ hμχ
  exact hy ((hfn.bound_l hny).2)

/-- Package the proved relative regularity with the rank-size certificate.
    The latter is obtained only from the two independent explicit certificates. -/
theoremₛ js_cover_critical_local_bound_l
    {ω μ K W R c d Y S j χ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j μ χ)
    (rootClosure : Sc_inaccessible_closure_d (kp_pair_l (ZF.modelsKP Z)) ω W)
    (rootInaccessible : Sc_inaccessible_d ω W μ) :
    Sc_regular_d W μ ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) W μ := by
  exact ⟨js_cover_critical_regular_l Z source sourceModel target ty compare critical,
    (rootClosure μ rootInaccessible).2⟩

/-- Read the lower rank enumerations below an ordinal bound below the critical
    point.  This is the exact input shape of the common-rank numbering consumer. -/
theoremₛ js_cover_critical_rank_numberings_l
    {μ W α : M.Domain}
    (sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) W μ) (ordμ : M.IsOrdinal μ)
    (hαμ : M.mem α μ) :
    ∀ ζ, M.mem ζ α → ∃ A β e,
      M.mem A W ∧ Vr_d W ζ A ∧ M.mem β μ ∧ M.mem e W ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e β A ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e β A := by
  intro ζ hζ
  have hζμ : M.mem ζ μ := ordμ.transitive α hαμ ζ hζ
  obtain_dep ⟨A, β, e, hA, rankA, hβ, he, bij⟩ := sizes.lower ζ hζμ
  exact ⟨A, β, e, hA, rankA, hβ, he, bij.1.1, bij.2⟩

/-- Actual consumer of the local rank-size bound: construct the common relative
    rank segment used by the terminal owner/root chain. -/
theoremₛ js_cover_critical_common_rank_of_local_bound_l
    {ω μ K K' O P W R c d f χ α V τ Eroot : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O P)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f μ χ)
    (bound : Sc_regular_d W μ ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) W μ)
    (hαμ : M.mem α μ)
    (hV : M.mem V W) (rankW : Vr_d W α V)
    (sharedRoot : Ja_value_d Eroot τ V) (height : Ra_height_d α V)
    (hμV : M.mem μ V) (lim : M.IsLimitOrdinal α) :
    ∃ common,
      M.mem common O ∧ M.mem common W ∧
      Vr_d O α common ∧ Vr_d W α common ∧
      Ra_height_d α common ∧ Ja_value_d Eroot τ common ∧ M.mem μ common ∧
      Rd_entry_d common common f ∧
      (∀ x, M.mem x common → Rd_entry_d x x f) ∧
      (∀ B, M.mem B O → M.MemberSubset B μ → M.mem B W) := by
  have numberings := js_cover_critical_rank_numberings_l Z bound.2 critical.ordinal hαμ
  exact js_owner_root_common_rank_prefix_of_numbering_l Z owner root
    rootModel ownerModel compare critical hαμ hV rankW sharedRoot height hμV lim numberings

/-- The same common-rank consumer with the local certificates kept explicit. -/
theoremₛ js_cover_critical_common_rank_l
    {ω μ K K' O P W R c d f χ α V τ Eroot : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O P)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f μ χ)
    (rootClosure : Sc_inaccessible_closure_d (kp_pair_l (ZF.modelsKP Z)) ω W)
    (rootInaccessible : Sc_inaccessible_d ω W μ)
    (hαμ : M.mem α μ)
    (hV : M.mem V W) (rankW : Vr_d W α V)
    (sharedRoot : Ja_value_d Eroot τ V) (height : Ra_height_d α V)
    (hμV : M.mem μ V) (lim : M.IsLimitOrdinal α) :
    ∃ common,
      M.mem common O ∧ M.mem common W ∧
      Vr_d O α common ∧ Vr_d W α common ∧
      Ra_height_d α common ∧ Ja_value_d Eroot τ common ∧ M.mem μ common ∧
      Rd_entry_d common common f ∧
      (∀ x, M.mem x common → Rd_entry_d x x f) ∧
      (∀ B, M.mem B O → M.MemberSubset B μ → M.mem B W) := by
  exact js_cover_critical_common_rank_of_local_bound_l Z owner root rootModel ownerModel
    compare critical
    (js_cover_critical_local_bound_l Z root rootModel ownerModel owner.transitive compare critical
      rootClosure rootInaccessible)
    hαμ hV rankW sharedRoot height hμV lim

/-- Relative regularity at the actual first-moving successor.  The old-root
    exchange bound makes the payload source be the original comparison root. -/
theoremₛ js_cover_first_movement_critical_regular_l
    {ω a β T Q G E A K N L D r t g s i p e h c W R d Y S μ μImage ν : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d Z ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (isRoot : M.mem r a ∨ r = a) (terminal : It_map_d G r t g)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g μ μImage)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d r ν N) (below : M.mem μ ν) :
    Sc_regular_d W μ := by
  obtain_dep ⟨ℓ, F, K₀, b, V, U, y, payload, μℓ, source, tipRow', tipModel, tV, ultra, edgeCritical⟩ :=
    Js_cover_branch_start_d.payload_at_terminal_critical_l Z start tree maps steps limits sources
      literal isRoot terminal rootRow root tw tipRow target ty critical first exchange below
  have compare := ultra.elementary_l Z root.1 tipModel.1
  exact js_cover_critical_regular_l Z source root tipModel tV compare edgeCritical

/-- First-moving local bound ready for the rank-numbering consumer. -/
theoremₛ js_cover_first_movement_critical_local_bound_l
    {ω a β T Q G E A K N L D r t g s i p e h c W R d Y S μ μImage ν : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d Z ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (isRoot : M.mem r a ∨ r = a) (terminal : It_map_d G r t g)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g μ μImage)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d r ν N) (below : M.mem μ ν)
    (rootClosure : Sc_inaccessible_closure_d (kp_pair_l (ZF.modelsKP Z)) ω W)
    (rootInaccessible : Sc_inaccessible_d ω W μ) :
    Sc_regular_d W μ ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) W μ := by
  exact ⟨js_cover_first_movement_critical_regular_l Z start tree maps steps limits sources literal
      isRoot terminal rootRow root tw tipRow target ty critical first exchange below,
    (rootClosure μ rootInaccessible).2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
