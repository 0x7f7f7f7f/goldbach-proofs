import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreFirstExchangeBound

/-! # First-move dispatch for the local two-root comparison

The first nonroot arrow on the old-root branch is read from the actual
comparison tables.  Its predecessor is the weasel root, its new exchange row
is read from the original lambda table, and its active payload lies below the
original exchange cut.  The root-cut obstruction is then applied to that
arrow.  The padding alternative is impossible at the first arrow; the two
possible owner positions (`i = one` and `one ∈ i`) are both covered by the
root-before-append lemma.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The first active arrow in the actual old-root comparison carries the
root predecessor and original-index exchange row.  Once the remaining local
comparison data at its owner are supplied, the original root-cut obstruction
excludes the candidate owner measure.  No stability structure or appended-row
stability conclusion is assumed. -/
theoremₛ js_local_core_first_move_root_cut_dispatch_l
    {ω Ω τ μ zero one β T Q G E Applied Degrees N L D α
      w W S t h : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d Z ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchangeNu : Rd_entry_d zero α N)
    (rootRow : Rd_entry_d zero w Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W S)
    (tw : M.TransitiveSet W)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (oΩ : M.IsOrdinal Ω)
    (height : Ra_height_d Ω W) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (afterRoots : M.mem one t) (terminal : It_map_d G zero t h) :
    ∃ s i p f g b d P R κ ℓ F newExchange,
      M.mem one s ∧ M.SuccessorOf s i ∧ It_pred_d T zero s ∧
      Rd_entry_d s t T ∧ Rd_entry_d i p E ∧
      It_map_d G zero s f ∧ It_map_d G s t g ∧
      (∀ κ₀ ℓ₀ F₀, It_payload_d p κ₀ ℓ₀ F₀ → M.mem κ₀ α) ∧
      Rd_entry_d i b Q ∧ Rd_entry_d zero w Q ∧ Rd_entry_d s d Q ∧
      Rd_entry_d i newExchange L ∧ M.mem zero s ∧ M.mem zero i ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) b P R ∧ M.TransitiveSet P ∧ It_active_d Z ω b w d f p ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧
      ∀ (H U : M.Domain) (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ ℓ F)
        (agree : Ea_agree_d ω κ P W) (cf : Js_internal_cofinality_d W κ μ),
        (∀ h v l, M.mem h i → Rd_entry_d h v N → Rd_entry_d h l L →
          M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l P ∧
            ∀ a f, M.mem a l → M.mem f P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l) →
        ¬ M.mem Ω P → Js_owner_measure_d Z ω P κ ℓ F H U → False := by
  obtain_dep ⟨s, i, p, f, g, oneS, successor, pred, st, move, hf, hg,
      payloadBelow, commute⟩ :=
    js_local_core_weasel_first_arrow_l Z tree maps empty second first exchangeNu
      afterRoots terminal
  have sβ : M.mem s β := (tree.order.bound s t st).1
  obtain_dep ⟨k, b, c₀, d, e₀, p₀, stepPred, ownerRow, parentRow, stageRow,
      arrow, operation, kind⟩ := steps i s sβ oneS successor
  have samePred := stepPred.unique_l Z tree.order pred sβ
  subst k
  have sameOperation := tree.moves.2 i p₀ p operation move
  subst p₀
  have sameArrow : e₀ = f := by
    obtain_dep ⟨u, uv, ue⟩ := arrow
    obtain_dep ⟨v, vu, ve⟩ := hf
    exact tree.maps.2 u e₀ f ue (kpair_unique_l M Z.1 vu uv ▸ ve)
  subst e₀
  have sameParent := tree.models.2 zero c₀ w parentRow rootRow
  subst c₀
  rcases kind with ⟨_, predEq, _, _⟩ | active
  · rcases ((tree.move_domain i).mp ⟨p, move⟩).1 with eq | oneI
    · have oneZero := eq.symm.trans predEq.symm
      exact (empty zero (oneZero ▸ second.predecessor_mem)).elim
    · exact (empty one (predEq.symm ▸ oneI)).elim
  · have data := active
    obtain_dep ⟨κ, ℓ, F, _, _, _, _, payload, _⟩ := data
    obtain_dep ⟨P, R, mp, tp⟩ := literal i b ownerRow
    obtain_dep ⟨newExchange, newCut⟩ := (tree.lambda_domain i).mpr ⟨s, sβ, successor⟩
    have zeroOne : M.mem zero one := second.predecessor_mem
    have zeroS : M.mem zero s :=
      (tree.order.ordinal.mem sβ).transitive one oneS zero zeroOne
    have zeroI := js_local_core_first_arrow_root_before_append_l Z tree second
      oneS successor pred
    have κBelow := payloadBelow κ ℓ F payload
    refine ⟨s, i, p, f, g, b, d, P, R, κ, ℓ, F, newExchange,
      oneS, successor, pred, st, move, hf, hg, payloadBelow,
      ownerRow, rootRow, stageRow, newCut, zeroS, zeroI, mp, tp, active,
      payload, κBelow, ?_⟩
    intro H U loc agree cf exchangeData noΩ measure
    exact js_local_core_first_exchange_root_cut_excluded_l Z tree second maps.omega
      sources first exchangeNu exchange oneS successor pred move payload ownerRow
      rootRow exchangeData mp tp root tw oΩ noΩ height loc agree cf measure
      ambient ατ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
