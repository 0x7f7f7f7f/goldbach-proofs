import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootIndexedLength


/-! # Native cut disagreement for the old-root comparison

The native indexed application is read again through the actual tree.  Its
completed index is unique, and the comparison's first disagreement together
with the actual row at the common cut gives first disagreement at that cut.
The resulting cut row is used in the same exact-or-short length calculation
as the old-root contradiction.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Two native indexed applications at one operation have the same completed
index.  The selected row is unique by the row function, and its three
coordinates are unique by `Rd_triple_d.unique_l`. -/
theoremₛ Steel_indexed_application_d.index_unique_l
    {ω Q E S P i l m : M.Domain}
    (table : Steel_indexed_moves_d Z ω Q E S P)
    (left : Steel_indexed_application_d ω Q E S P i l)
    (right : Steel_indexed_application_d ω Q E S P i m) : l = m := by
  obtain_dep ⟨_, _, r, _, _, _, _, _, _, _, row, _, code, _⟩ := left
  obtain_dep ⟨_, _, s, _, _, _, _, _, _, _, row', _, code', _⟩ := right
  have same := table.row_function.2 i r s row row'
  subst s
  exact (code.unique_l code').1

/-- Transport a first disagreement to an actual cut row.  If the cut is
strictly below the first disagreement, the latter's below-field gives
agreement at the cut; the supplied native cut row is the disagreement. -/
theoremₛ js_local_core_native_cut_disagreement_l
    {A B index α : M.Domain}
    (oIndex : M.IsOrdinal index)
    (first : Js_cover_first_disagreement_d A B index)
    (bound : α = index ∨ M.mem α index)
    (differsAtCut : Js_cover_sequence_disagree_d A B α) :
    Js_cover_first_disagreement_d A B α := by
  refine ⟨differsAtCut, ?_⟩
  intro k r point graph hk tag
  rcases bound with same | below
  · subst index
    exact first.below k r point graph hk tag
  · exact first.below k r point graph (oIndex.transitive α below k hk) tag

/-- Native drop-in producer for the old-root indexed-length consumer.  The
second application is obtained from the actual operation payload and the
indexed-move totality theorem.  Its index is identified with the comparison
application, the real cut row produces `cutDisagreement`, and the original
exact-or-short restriction is retained unchanged. -/
theoremₛ js_local_core_right_indexed_length_witness_native_l
    {ω zero rootCode γ T Q E G t g W R tipCode Y S κ image
      owners rows competitorOwners α : M.Domain}
    (tree : It_tree_d Z ω rootCode γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (tw : M.TransitiveSet W)
    (targetRow : Rd_entry_d t tipCode Q)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d G zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows) (oα : M.IsOrdinal α)
    (comparison : ∀ i index A, Steel_indexed_application_d ω Q E owners rows i index →
      Rd_entry_d i A owners →
      ∃ j B, Rd_entry_d j B competitorOwners ∧ Js_cover_first_disagreement_d A B index ∧
        Js_cover_sequence_disagree_d A B α ∧
        ∀ k r point graph, M.mem k α → Rd_triple_d r k point graph →
          (M.mem r A ↔ M.mem r B)) :
    Nonempty (Js_local_core_right_indexed_length_witness_d ω κ α) := by
  obtain_dep ⟨s, i, _, b, _, _, e, h, p, X, _, _, L, F, index, A, row, full,
      _, _, _, _, ownerRow, _, _, firstMap, tail,
      operation, active, _, _, payload, indexOrdinal, application,
      ownerSequenceRow, selectedRow, rowMem, tag, restricted, _⟩ :=
    js_local_core_right_critical_indexed_application_l Z tree empty root tw
      targetRow target ty literal terminal critical indexed
  obtain_dep ⟨nativeIndex, nativeApplication⟩ :=
    indexed.total i p κ L F operation payload
  have nativeIndexEq : nativeIndex = index :=
    Steel_indexed_application_d.index_unique_l Z indexed nativeApplication application
  subst nativeIndex
  obtain_dep ⟨_, B, _, disagree, differsAtCut, agree⟩ :=
    comparison i index A nativeApplication ownerSequenceRow
  have bound : α = index ∨ M.mem α index := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα indexOrdinal with same | lt | below
    · exact Or.inl same
    · exact Or.inr lt
    · obtain_dep ⟨r, point, graph, code, differs⟩ := disagree.differs
      have same := agree index r point graph below code
      exact (differs.elim (fun h => h.2 (same.mp h.1))
        (fun h => h.2 (same.mpr h.1))).elim
  have cutDisagreement : Js_cover_first_disagreement_d A B α :=
    js_local_core_native_cut_disagreement_l indexOrdinal disagree bound differsAtCut
  have indexEq : index = α := by
    rcases bound with same | below
    · exact same.symm
    · obtain_dep ⟨r, point, graph, code, differs⟩ := cutDisagreement.differs
      have same := disagree.below α r point graph below code
      exact (differs.elim (fun h => h.2 (same.mp h.1))
        (fun h => h.2 (same.mpr h.1))).elim
  have short (hL : M.mem L α) : M.mem L index ∧ ∀ v U, Rd_entry_d v U F ↔
      (∃ n, M.mem n ω ∧ Fn0_d n L v) ∧ Rd_entry_d v U full := by
    rcases restricted with ⟨eq, _⟩ | proper
    · have below : M.mem index α := eq ▸ hL
      have impossible : M.mem α α := by
        simpa only [indexEq] using below
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) α impossible).elim
    · exact proper
  obtain_dep ⟨O, Rₒ, _, ownerModel, owner⟩ :=
    (tree.sources i b ownerRow).mem_l Z (literal i b ownerRow)
  have loc := active.local_mem_l Z owner.omega owner.transitive ownerModel payload
  obtain_dep ⟨hw, hκ, hL, hF, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  let nx : Nonempty {x // M.mem x O} := ⟨⟨ω, hw⟩⟩
  let N := rt_model_l O nx
  let w : N.Domain := ⟨ω, hw⟩
  let k : N.Domain := ⟨κ, hκ⟩
  let l : N.Domain := ⟨L, hL⟩
  let ef : N.Domain := ⟨F, hF⟩
  let J := rt_pair_l owner.transitive nx Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair
  let ρ : Env N 4 := ⟨Fin.cases ef (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have pre : Ex_short_d J w k l ef :=
    (ex_short_sat_l J (rt_model_ext_l Z.1 owner.transitive nx) ρ
      (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  obtain_dep ⟨n, hnum⟩ := num_exists_l (ZF.modelsKP Z) 0
  have hn : M.mem n ω := num_mem_l Z.1 owner.omega hnum
  have ωκ : M.mem ω κ := pre.uncountable
  have κL : M.mem κ L := pre.above
  have ord := loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  obtainₛ v, fn, _ := ⟪n ↦ ω⟫ using (kp_pair_l (ZF.modelsKP Z)) via ωκ
  have vκ := fn0_of_function_l (ZF.modelsKP Z) fn
  have vFnL := vκ.mono_target_l (ord.2.transitive κ κL)
  have hv := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair
    (owner.algebra_l (ZF.modelsKP Z)).union hw (owner.transitive κ hκ) hn vκ
  let n' : N.Domain := ⟨n, owner.transitive ω hw n hn⟩
  let v' : N.Domain := ⟨v, hv⟩
  obtain_dep ⟨U, vU⟩ := pre.measures.total n' v' hn
    ((rt_fn_l owner.transitive nx Z.1 n' l v').mpr vFnL)
  have supportRow : Rd_entry_d v U.val F :=
    (rt_entry_l owner.transitive nx Z.1 v' U ef).mp vU
  exact ⟨{
    base := {
      stage := s
      moveIndex := i
      operation := p
      firstMap := e
      tailMap := h
      length := L
      extender := F
      index := index
      row := row
      full := full
      payload := payload
      tag := tag
      index_eq := indexEq
      short := short
    }
    exactOrShort := restricted
    support := n
    supportFunction := v
    supportImage := U.val
    supportMem := hn
    supportFn := vFnL
    supportRow := supportRow
  }⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
