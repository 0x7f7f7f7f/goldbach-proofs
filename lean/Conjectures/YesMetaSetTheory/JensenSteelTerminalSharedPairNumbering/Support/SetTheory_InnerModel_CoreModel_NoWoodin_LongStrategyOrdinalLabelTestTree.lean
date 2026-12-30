import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyHighBranchAttempts
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded

/-! # 有限序数标号行的内部调度树

树结点是内部有限行序列。第 k 行使用源枚举的 k-前缀，并通过实际行检验；
后续行延展前行，并且已经出现的目标编号所对应的每个初段前像都由该行携带。
实际无限分支因此给出 `js_long_ordinal_label_union_l` 的全部有限输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_long_schedule_prefix_d / js_long_schedule_prefix_m
    (ω Pool tests targetEnumeration V seq) in M using Z.1 :=
  ⟪∃ n, n ∈ ω ∧ Fn0_d(n, Pool, seq) ∧
    (∀ k ∈ n, ∀ row, rd_entry0_sat_l(k, row, seq) → rd_entry0_sat_l(k, row, tests)) ∧
    (∀ i ∈ n, ∀ k ∈ n, i ∈ k → ∀ row next,
      rd_entry0_sat_l(i, row, seq) → rd_entry0_sat_l(k, next, seq) → row ⊆ next) ∧
    (∀ k ∈ n, ∀ row, rd_entry0_sat_l(k, row, seq) →
      ∀ j ∈ k, ∀ b, rd_entry0_sat_l(j, b, targetEnumeration) →
        ∀ x a, rd_entry0_sat_l(x, a, row) → rd_entry0_sat_l(b, a, V) →
          ∃ y, rd_entry0_sat_l(y, b, row))⟫

section
include Z

theoremₛ js_long_finite_sequence_space_l {ω X : M.Domain} (hω : M.IsOmega ω) :
    ∃ Seq, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X Seq := by
  obtainₛ pairs, pairRead := ⟪ω × X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ graphs, graphsRead := ⟪𝒫(pairs)⟫ via Z
  obtainₛ Seq, read := ⟪s ∈ graphs | ∃ n ∈ ω, Fn0_d(n, X, s)⟫
  refine ⟨Seq, ?_⟩
  change ∀ s, M.mem s Seq ↔ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X
  intro s
  constructor
  · intro hs
    obtain_dep ⟨_, n, hn, fn⟩ := (read s).mp hs
    exact ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fn⟩
  · rintro ⟨n, hn, hf⟩
    apply (read s).mpr
    refine ⟨(graphsRead s).mpr ?_, n, hn, fn0_of_function_l (ZF.modelsKP Z) hf⟩
    intro p hp
    obtain_dep ⟨i, hi, x, hx, tag⟩ := (fn0_of_function_l (ZF.modelsKP Z) hf).1 p hp
    exact (pairRead p).mpr ⟨i, hω.transitive (ZF.modelsKP Z) n hn i hi, x, hx, tag⟩

theoremₛ js_long_schedule_prefix_prefix_l
    {ω Pool tests targetEnumeration V Seq seq candidate : M.Domain}
    (hω : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq)
    (hseq : Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq)
    (hprefix : M.mem candidate Seq) (hsub : M.MemberSubset candidate seq) :
    Js_long_schedule_prefix_d ω Pool tests targetEnumeration V candidate := by
  obtain_dep ⟨n, hn, fn, tested, nested, checked⟩ := hseq
  obtain_dep ⟨m, hm, fm⟩ := (space candidate).mp hprefix
  have entry_sub {k row} (h : Rd_entry_d k row candidate) : Rd_entry_d k row seq := by
    obtain_dep ⟨p, tag, hp⟩ := h
    exact ⟨p, tag, hsub p hp⟩
  have hmn : M.mem m n ∨ m = n := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.members_areOrdinals (ZF.modelsKP Z) m hm)
        (hω.members_areOrdinals (ZF.modelsKP Z) n hn) with same | lt | gt
    · exact Or.inr same
    · exact Or.inl lt
    · obtain_dep ⟨row, hrow⟩ := fm.2.2 n gt
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) n
        ((fn0_function_l (ZF.modelsKP Z) fn).input_mem_of_pairMember (entry_sub hrow.2))).elim
  have mem_mono {k : M.Domain} (hk : M.mem k m) : M.mem k n := by
    rcases hmn with hmn | same
    · exact ((hω.isOrdinal (ZF.modelsKP Z)).mem hn).transitive m hmn k hk
    · exact same ▸ hk
  refine ⟨m, hm, fn0_of_function_l (ZF.modelsKP Z) fm, ?_, ?_, ?_⟩
  · intro k hk row hrow
    exact tested k (mem_mono hk) row (entry_sub hrow)
  · intro i hi k hk hik row next hrow hnext
    exact nested i (mem_mono hi) k (mem_mono hk) hik row next
      (entry_sub hrow) (entry_sub hnext)
  · intro k hk row hrow j hj b hjb x a hxa hba
    exact checked k (mem_mono hk) row (entry_sub hrow) j hj b hjb x a hxa hba

theoremₛ js_long_ordinal_label_schedule_tree_l
    {ω α O V targetEnumeration tests : M.Domain}
    (hω : M.IsOmega ω) :
    ∃ Pool Seq T, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq ∧ Tree_d Seq T ∧
      ∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
        Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq := by
  obtainₛ pairs, pairRead := ⟪α × O⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Pool, poolRead := ⟪𝒫(pairs)⟫ via Z
  obtain_dep ⟨Seq, space⟩ := js_long_finite_sequence_space_l Z hω (X := Pool)
  obtainₛ T, read := ⟪s ∈ Seq | js_long_schedule_prefix_sat_l(ω, Pool, tests, targetEnumeration, V, s)⟫
  have tree : Tree_d Seq T := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact ((read s).mp hs).1
    · intro s hs t ht hts
      apply (read t).mpr
      exact ⟨ht, js_long_schedule_prefix_prefix_l Z hω space ((read s).mp hs).2 ht hts⟩
  exact ⟨Pool, Seq, T, space, tree, read⟩

theoremₛ js_long_common_later_l {ω n j : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) (hj : M.mem j ω) :
    ∃ m, M.mem m ω ∧ M.mem n m ∧ M.mem j m := by
  obtain_dep ⟨sn, hsn, hsnω⟩ := hω.1.2 n hn
  obtain_dep ⟨sj, hsj, hsjω⟩ := hω.1.2 j hj
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.members_areOrdinals (ZF.modelsKP Z) sn hsnω)
      (hω.members_areOrdinals (ZF.modelsKP Z) sj hsjω) with same | lt | gt
  · subst sj
    exact ⟨sn, hsnω, hsn.predecessor_mem, hsj.predecessor_mem⟩
  · exact ⟨sj, hsjω,
      ((hω.isOrdinal (ZF.modelsKP Z)).mem hsjω).transitive sn lt n hsn.predecessor_mem,
      hsj.predecessor_mem⟩
  · exact ⟨sn, hsnω, hsn.predecessor_mem,
      ((hω.isOrdinal (ZF.modelsKP Z)).mem hsnω).transitive sj gt j hsj.predecessor_mem⟩

theoremₛ js_long_ordinal_label_schedule_branch_l
    {ω α O V enumeration targetEnumeration tests Pool Seq T B Q q C : M.Domain}
    (hω : M.IsOmega ω) (hα : M.IsOrdinal α)
    (quotient : Js_long_branch_ordinals_d B Q q C V O)
    (sourceCover : ∀ x, M.mem x α → ∃ i, M.mem i ω ∧ Rd_entry_d i x enumeration)
    (targetCover : ∀ a, M.mem a O → ∃ j, M.mem j ω ∧ Rd_entry_d j a targetEnumeration)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq) (tree : Tree_d Seq T)
    (treeSpec : ∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq)
    (test : ∀ n row, Rd_entry_d n row tests ↔
      M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row)
    (f : M.Domain) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω Pool)
    (branch : Branch_d Seq T f) :
    ∃ label, Js_long_initial_height_d α O V label ∧
      ∀ x a, Rd_entry_d x a label ↔
        ∃ n row, Rd_entry_d n row f ∧ Rd_entry_d x a row := by
  have table : Fn0_d ω Pool f := fn0_of_function_l (ZF.modelsKP Z) hf
  have canonical (n : M.Domain) (hn : M.mem n ω) :
      ∃ s, M.mem s T ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n Pool ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s f n := by
    obtain_dep ⟨s, hs, hr, _⟩ := ds_prefix_l (kp_pair_l (ZF.modelsKP Z)) Z hω hf hn
    have hsSeq : M.mem s Seq := (space s).mpr ⟨n, hn, hs⟩
    exact ⟨s, branch s hsSeq ((ds_restrict_iff_l (kp_pair_l (ZF.modelsKP Z)) hs hf.1).mp hr), hs, hr⟩
  have entry_sub {n s : M.Domain} (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n Pool)
      (hr : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s f n) {k row : M.Domain}
      (hk : M.mem k n) (h : Rd_entry_d k row f) : Rd_entry_d k row s := by
    obtain_dep ⟨value, _, hv⟩ := hs.2.2 k hk
    have sub := (ds_restrict_iff_l (kp_pair_l (ZF.modelsKP Z)) hs hf.1).mp hr
    obtain_dep ⟨p, tag, hp⟩ := hv
    have hfValue : Rd_entry_d k value f := ⟨p, tag, sub p hp⟩
    have equal : value = row := hf.1.2 k value row hfValue h
    exact equal ▸ (show Rd_entry_d k value s from ⟨p, tag, hp⟩)
  have passes : M.MemberSubset f tests := by
    intro p hp
    obtain_dep ⟨k, hk, row, _, tag⟩ := (fn0_of_function_l (ZF.modelsKP Z) hf).1 p hp
    have hkf : Rd_entry_d k row f := ⟨p, tag, hp⟩
    obtain_dep ⟨n, hsucc, hn⟩ := hω.1.2 k hk
    obtain_dep ⟨s, hsT, hs, hr⟩ := canonical n hn
    obtain_dep ⟨length, _, hfn, tested, _, _⟩ := ((treeSpec s).mp hsT).2
    have hfun := fn0_function_l (ZF.modelsKP Z) hfn
    have same : length = n := hfun.2.1.eq Z.1 hs.2.1
    subst length
    have hkt := tested k hsucc.predecessor_mem row (entry_sub hs hr hsucc.predecessor_mem hkf)
    obtain_dep ⟨r, hrtag, hrt⟩ := hkt
    exact ((kp_pair_l (ZF.modelsKP Z)).unique tag hrtag) ▸ hrt
  have nested : ∀ n m row next, M.mem n m → Rd_entry_d n row f →
      Rd_entry_d m next f → M.MemberSubset row next := by
    intro n m row next hnm hnf hmf
    have hm : M.mem m ω := hf.input_mem_of_pairMember hmf
    obtain_dep ⟨length, hsucc, hlength⟩ := hω.1.2 m hm
    obtain_dep ⟨s, hsT, hs, hr⟩ := canonical length hlength
    obtain_dep ⟨len, _, hfn, _, nestedField, _⟩ := ((treeSpec s).mp hsT).2
    have hfun := fn0_function_l (ZF.modelsKP Z) hfn
    have same : len = length := hfun.2.1.eq Z.1 hs.2.1
    subst len
    have hnLength : M.mem n length :=
      ((hω.isOrdinal (ZF.modelsKP Z)).mem hlength).transitive m hsucc.predecessor_mem n hnm
    exact nestedField n hnLength m hsucc.predecessor_mem hnm row next
      (entry_sub hs hr hnLength hnf) (entry_sub hs hr hsucc.predecessor_mem hmf)
  have checks : ∀ j b n row x a, M.mem j ω → Rd_entry_d j b targetEnumeration →
      Rd_entry_d n row f → Rd_entry_d x a row → Rd_entry_d b a V →
      ∃ m next y, Rd_entry_d m next f ∧ Rd_entry_d y b next := by
    intro j b n row x a hj hjb hnf hxa hba
    have hn : M.mem n ω := hf.input_mem_of_pairMember hnf
    obtain_dep ⟨m, hm, hnm, hjm⟩ := js_long_common_later_l Z hω hn hj
    obtain_dep ⟨next, _, hmf⟩ := table.2.1 m hm
    have hsub : M.MemberSubset row next := nested n m row next hnm hnf hmf
    have hxnext : Rd_entry_d x a next := by
      obtain_dep ⟨p, tag, hp⟩ := hxa
      exact ⟨p, tag, hsub p hp⟩
    obtain_dep ⟨length, hsucc, hlength⟩ := hω.1.2 m hm
    obtain_dep ⟨s, hsT, hs, hr⟩ := canonical length hlength
    obtain_dep ⟨len, _, hfn, _, _, checkedField⟩ := ((treeSpec s).mp hsT).2
    have hfun := fn0_function_l (ZF.modelsKP Z) hfn
    have same : len = length := hfun.2.1.eq Z.1 hs.2.1
    subst len
    have hcheck := checkedField m hsucc.predecessor_mem next (entry_sub hs hr hsucc.predecessor_mem hmf)
      j hjm b hjb x a hxnext hba
    obtain_dep ⟨y, hy⟩ := hcheck
    exact ⟨m, next, y, hmf, hy⟩
  obtain_dep ⟨label, high, entry⟩ := js_long_ordinal_label_union_l Z hω hα
    quotient.irrefl sourceCover targetCover table test passes nested checks
  exact ⟨label, high, entry⟩

end
end YesMetaZFC.SetTheory.InnerModel.NoWoodin
