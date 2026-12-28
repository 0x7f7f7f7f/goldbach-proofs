import Conjectures.YesMetaSetTheory.JensenSteelTerminalPrefixBranchUniqueness.CoverLeastWitnessTerminalBranches

/-! # Claim 5.4：由最短截点记录构造分支图

从记录码的首坐标读取后继末节点，以原树序作分离，再用 ZF 替代
收集每个截点的实际前驱集。末节点间的原树边用于并起这些分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_least_witness_branch_map_l
    {ω a s F W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u) :
    ∃ B,
      (∀ r β, Rd_entry_d r β B →
        ∃ n, ∃ v : Fin 11 → M.Domain, Rd_entry_d n r F ∧ Rt_tuple_d v r) ∧
      ∀ {n r : M.Domain} {v : Fin 11 → M.Domain}, Rd_entry_d n r F → Rt_tuple_d v r →
        ∃ i, M.SuccessorOf (v 0) i ∧
          ∀ β, Rd_entry_d r β B ↔
            ∀ x, M.mem x β ↔ M.mem x s ∧ Rd_entry_d x i (u 1) := by
  let U := u 1
  obtain_dep ⟨T, tr, fT, _⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z F
  obtainₛ D, dom := ⟪r ∈ T | ∃ n, rd_entry0_sat_l(n, r, F)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readDom (r : M.Domain) : M.mem r D ↔ ∃ n, Rd_entry_d n r F := by
    refine (dom r).trans ⟨And.right, ?_⟩
    rintro ⟨n, p, pair, hp⟩
    obtain_dep ⟨q, pq, qr⟩ := (kpair_union_l M pair r).mpr (Or.inr rfl)
    exact ⟨tr q (tr p (tr F fT p hp) q pq) r qr, n, p, pair, hp⟩
  obtainₛ C, _range, B, _fn, rows :=
    ⟪r ∈ D ↦ β | ∃ h q i,
      kpair0_sat_l(r, h, q) ∧ KP.succ0_sat_l(h, i) ∧
      ∀ x, x ∈ β ↔ (x ∈ s ∧ rd_entry0_sat_l(x, i, U))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro r hr b c hb hc
    obtain_dep ⟨n, nr⟩ := (readDom r).mp hr
    obtain_dep ⟨v, code, cut⟩ := source.rows n r nr
    have ov := cut.row.tree.order.ordinal
    obtain_dep ⟨tail, pair, _⟩ := code
    obtain_dep ⟨h, q, i, rPair, succ, read⟩ := hb
    obtain_dep ⟨h', q', j, rPair', succ', read'⟩ := hc
    have eqH := (kpair_injective_l M rPair pair).1
    have eqH' := (kpair_injective_l M rPair' pair).1
    subst h h'
    have ij := Structure.SuccessorOf.predecessor_eq Z.1 (ov.mem succ.predecessor_mem) succ succ'
    subst j
    exact Z.1.eq_of_same_members b c (fun x => (read x).trans (read' x).symm)
  case total =>
    intro r hr
    obtain_dep ⟨n, nr⟩ := (readDom r).mp hr
    obtain_dep ⟨v, code, cut⟩ := source.rows n r nr
    obtain_dep ⟨i, _, _, _, last, _, _, _⟩ := cut.witness
    obtain_dep ⟨β, _, spec, _⟩ := cut.terminal_branch_l Z last
    obtain_dep ⟨q, pair, _⟩ := code
    exact ⟨β, v 0, q, i, pair, last, spec⟩
  refine ⟨B, ?_, ?_⟩
  · intro r β rβ
    obtain_dep ⟨n, nr⟩ := (readDom r).mp ((rows r β).mp rβ).1
    obtain_dep ⟨v, code, _⟩ := source.rows n r nr
    exact ⟨n, v, nr, code⟩
  · intro n r v nr code
    have cut := source.row_cut_l Z nr code
    obtain_dep ⟨i, _, _, _, last, _, _, _⟩ := cut.witness
    obtain_dep ⟨q, pair, _⟩ := code
    refine ⟨i, last, fun β => (rows r β).trans ⟨?_, ?_⟩⟩
    · rintro ⟨_, h, p, j, rPair, succ, spec⟩
      have eqH := (kpair_injective_l M rPair pair).1
      subst h
      have eq := Structure.SuccessorOf.predecessor_eq Z.1
        (cut.row.tree.order.ordinal.mem last.predecessor_mem) last succ
      subst j
      exact spec
    · intro spec
      exact ⟨(readDom r).mpr ⟨n, nr⟩, v 0, q, i, pair, last, spec⟩

/-- The concrete replacement graph supplies the branch input for the union of
the nested cuts. The only relation required between endpoints is their
actual edge in the common tree. -/
theoremₛ Js_least_witness_cut_family_d.certified_terminal_branch_union_l
    {ω a s F W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u)
    (tips : ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain} {i j : M.Domain},
      Rd_entry_d n r F → Rd_entry_d m t F → Rt_tuple_d v r → Rt_tuple_d w t →
      M.SuccessorOf (v 0) i → M.SuccessorOf (w 0) j →
      M.MemberSubset (v 0) (w 0) → Rd_entry_d i j (u 1)) :
    ∃ U b, Js_cover_prefix_union_d F s U ∧
      Js_cover_tree_row_d Z ω a s U ∧ It_branch_d s (U 1) b := by
  obtain_dep ⟨B, records, read⟩ := js_cover_least_witness_branch_map_l Z source
  have branchRecord : Js_cover_terminal_branch_record_d Z ω a s F B W u := by
    refine ⟨source, ?_, records, ?_, tips⟩
    · intro n r nr
      obtain_dep ⟨v, code, cut⟩ := source.rows n r nr
      obtain_dep ⟨i, last, row⟩ := read nr code
      obtain_dep ⟨β, _, spec, _⟩ := cut.terminal_branch_l Z last
      exact ⟨β, (row β).mpr spec⟩
    · intro n r v β nr code rβ
      obtain_dep ⟨i, last, row⟩ := read nr code
      exact ⟨i, last, (row β).mp rβ⟩
  exact branchRecord.certified_branch_l Z

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
