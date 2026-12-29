import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.StackCandidateCollapsedPrefixIdentification
import Conjectures.YesMetaSetTheory.JensenSteelStackCutpointPassivePrefix.StackCutpointCollapse

/-! # 实际选中截点候选的原生谓词迹

`Ra_archive_prefix_d` 的归档行同时保存原构造索引、载体和编码谓词。这里从
该实际行恢复三元组，并证明行坐标留在选中的低层中。若原选择已经给出同一
低层上的索引谓词和原生截取，则两个截取在低层成员上逐点一致；该一致性
把原选择的索引行捕获送到归档行读出的编码谓词。最后直接把所得谓词、层、
索引和原生截取送入候选坍塌的固定前缀识别。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ rt_tuple3_triple_l {v : Fin 3 → M.Domain} {p : M.Domain}
    (tuple : Rt_tuple_d (n := 2) v p) :
    Rd_triple_d p (v 0) (v 1) (v 2) := by
  obtain_dep ⟨q, head, tail⟩ := tuple
  obtain_dep ⟨r, mid, last⟩ := tail
  have tailPair : KPair_d M q (v 1) (v 2) := by
    have hr : r = v 2 := by
      change r = v 2 at last
      exact last
    rw [hr] at mid
    exact mid
  exact ⟨q, tailPair, head⟩

include Z in
/-- 从实际归档行读出原构造索引、载体和编码谓词。归档函数属于选中低层时，
    整条图边和三元组坐标都属于该低层；同一低层上的两个原生截取随后给出
    原选择谓词与编码谓词的成员等价，并把原选择的索引行捕获送到编码谓词。 -/
theoremₛ js_stack_candidate_selected_cutpoint_native_trace_l
    {archiveFn j β N P E : M.Domain}
    (archive : Ra_archive_prefix_d archiveFn j β N P)
    (hArchive : M.mem archiveFn N)
    (indexedE : Je_seq_indexed_d E)
    (nativeE : Ra_cut_d E N P) :
    ∃ F sourceIdx originalIndex carrier row,
      Rd_entry_d j row archiveFn ∧
      Rd_triple_d row originalIndex carrier F ∧
      M.mem row N ∧ M.mem F N ∧ M.mem sourceIdx N ∧
      M.mem originalIndex N ∧ M.mem carrier N ∧
      M.IsOrdinal originalIndex ∧ M.mem sourceIdx originalIndex ∧
      Ja_value_d F originalIndex carrier ∧ Ja_value_d F sourceIdx N ∧
      Je_seq_indexed_d F ∧ Ra_cut_d F N P ∧
      (∀ x, M.mem x N → (M.mem x E ↔ M.mem x F)) := by
  obtain_dep ⟨row, v, entry, tuple, ordinal, below, stage, lower, nativeF⟩ := archive
  have trN : M.TransitiveSet N := ja_value_trans_l (ZF.models_kpi_l Z) lower
  have rowN : M.mem row N := (rd_entry_transitive_l trN hArchive entry).2
  have coords : ∀ i, M.mem (v i) N :=
    Rt_tuple_d.members_l (show Rt_tuple_d (n := 2) v row from tuple) trN rowN
  have originalN : M.mem (v 0) N := coords 0
  have carrierN : M.mem (v 1) N := coords 1
  have hF : M.mem (v 2) N := coords 2
  have sourceN : M.mem β N := trN (v 0) originalN β below
  have triple : Rd_triple_d row (v 0) (v 1) (v 2) := rt_tuple3_triple_l tuple
  have agree : ∀ x, M.mem x N → (M.mem x E ↔ M.mem x (v 2)) := by
    intro x hx
    constructor
    · intro hxE
      have hxP : M.mem x P := (ra_cut_iff_l.mp nativeE x).mpr ⟨hx, hxE⟩
      exact ((ra_cut_iff_l.mp nativeF x).mp hxP).2
    · intro hxF
      have hxP : M.mem x P := (ra_cut_iff_l.mp nativeF x).mpr ⟨hx, hxF⟩
      exact ((ra_cut_iff_l.mp nativeE x).mp hxP).2
  have indexedF : Je_seq_indexed_d (v 2) := by
    intro p hp
    exact indexedE p ((agree p (trN (v 2) hF p hp)).mpr hp)
  exact ⟨v 2, β, v 0, v 1, row, entry, triple, rowN, hF, sourceN, originalN,
    carrierN, ordinal, below, stage, lower, indexedF, nativeF, agree⟩

include Z in
/-- 实际选中截点候选的归档行给出的编码谓词直接进入候选坍塌的固定前缀识别。
    这里不要求编码谓词等于原选择谓词，也不要求两个选中标签相等；所需逐点
    成员等价和索引行捕获均由 `js_stack_candidate_selected_cutpoint_native_trace_l`
    从实际归档行及两个同终点的原生截取证明。 -/
theoremₛ js_stack_candidate_selected_cutpoint_collapsed_prefix_identification_l
    {ω κ K L X R Fsrc J O Usys A p T V q b C W i m a D Xc U Pc idx code
      CC TC g Img S Y h inv σ α heights N η P archiveFn j β E : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X Fsrc)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R Fsrc J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (candidateLevel : Ja_value_d Pc idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hN : M.mem N Xc) (hfixN : Rd_entry_d N N i)
    (hfix : ∀ x, M.mem x N → Rd_entry_d x x i)
    (height : Ra_height_d η N)
    (archive : Ra_archive_prefix_d archiveFn j β N P)
    (hArchive : M.mem archiveFn N)
    (indexedE : Je_seq_indexed_d E)
    (nativeE : Ra_cut_d E N P) :
    ∃ F sourceIdx Rlow Q,
      M.mem F N ∧ Ja_value_d F sourceIdx N ∧ Je_seq_indexed_d F ∧ Ra_cut_d F N P ∧
      Js_stack_candidate_low_graph_d N Y S σ Rlow ∧
      P = Q ∧ Ra_cut_d F N Q ∧
      Je_seq_passive_cut_d F η Q ∧ Je_seq_passive_cut_d F η P ∧
      M.MemberSubset P N ∧
      (∀ p, M.mem p P ↔
        Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p) ∧
      (∀ p, M.mem p P → ∃ i s q,
        M.mem i N ∧ M.mem s N ∧ M.mem q N ∧
        M.mem i η ∧ M.mem s p ∧ M.mem q s ∧
        KPair_d M p i q ∧ Ri_valid_d q) := by
  obtain_dep ⟨F, sourceIdx, _originalIndex, _carrier, _row, _entry, _triple, _rowN,
    hF, _sourceN, _originalN, _carrierN, _ordinal, _below, _stage, sourceLevel,
    indexed, native, _agree⟩ :=
    js_stack_candidate_selected_cutpoint_native_trace_l Z archive hArchive indexedE nativeE
  obtain_dep ⟨Rlow, Q, graph, eq, nativeQ, cutQ, passive, sub, labels, witnesses⟩ :=
    js_stack_candidate_collapsed_prefix_identification_l Z source family full limit constants
      oidx candidateLevel sourceCode inside hD witness collapse haJ ha space hN hfixN hfix
      sourceLevel height indexed hF native
  exact ⟨F, sourceIdx, Rlow, Q, hF, sourceLevel, indexed, native, graph, eq, nativeQ,
    cutQ, passive, sub, labels, witnesses⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
