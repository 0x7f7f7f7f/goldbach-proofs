import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import YesMetaZFC.SetTheory.Ord.OrderType

/-! # Claim 5.4：从实际候选前缀选择最短截点族

本文件不把已选最短截点族作为输入。给定同一原树上的实际候选记录、候选码
载体及规范良序，先在模型内分离每个阈值下实际有见证的前缀高度，取首次
高度，再以规范良序唯一选出该高度的记录码。ZF 替代随后按给定指标集收集
这些码，并直接产出既有 `Js_least_witness_cut_family_d`。

策略存在性、不同策略所得原树的同树接口、正常性、可迭代性以及极限阈值处
的最终一致都不在本文件内证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section CandidateSyntax
variable (pairInterpretation : kpair_convention_l.Interpretation M) (ext : Extensional M)

/-- 候选记录在指定高度具有实际末模型见证。记录码本身仍只由元组唯一性
    读取；这里没有最短性或按高度的最小性。 -/
set_predicate Js_least_witness_candidate_at_height_d / js_least_witness_candidate_at_height_m
    (W κ h r) in M using pairInterpretation, ext satisfies js_least_witness_candidate_at_height_sat_l :=
  ⟪∃ v : 11, rt_tuple_sat_l(v, r) ∧ Formula.satisfies_extensionalEq_iff_eq(v[0] , h) ∧
      ∃ i d Y S, KP.succ0_sat_l(v[0] , i) ∧ rd_entry0_sat_l(i, d, v[2] ) ∧
        smdl_sat_l(d, Y, S) ∧ ∀ x ∈ κ, (x ∈ W ↔ x ∈ Y)⟫

/-- 一个被选中的候选：高度首次出现，且同高度候选由规范良序唯一 least。 -/
set_predicate Js_least_witness_selected_candidate_d / js_least_witness_selected_candidate_m
    (s A R B W κ h r) in M using pairInterpretation, ext satisfies js_least_witness_selected_candidate_sat_l :=
  ⟪h ∈ s ∧ r ∈ B ∧ rd_entry0_sat_l(κ, r, A) ∧
      Js_least_witness_candidate_at_height_d(W, κ, h, r) ∧
      (∀ h' ∈ s, ∀ r' ∈ B, rd_entry0_sat_l(κ, r', A) →
        Js_least_witness_candidate_at_height_d(W, κ, h', r') →
        (Formula.satisfies_extensionalEq_iff_eq(h, h') ∨ h ∈ h')) ∧
      (∀ r' ∈ B, rd_entry0_sat_l(κ, r', A) →
        Js_least_witness_candidate_at_height_d(W, κ, h, r') →
        (Formula.satisfies_extensionalEq_iff_eq(r, r') ∨ rd_entry0_sat_l(r, r', R)))⟫

end CandidateSyntax

theoremₛ js_least_witness_candidate_at_height_iff_l
    {ω W κ h r : M.Domain} :
    Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r ↔
      ∃ v : Fin 11 → M.Domain, Rt_tuple_d v r ∧ v 0 = h ∧
        Js_least_witness_terminal_d Z ω W κ v := by
  rfl

/-- 选择层所需的实际候选数据。`complete` 只说每个真实见证前缀都在候选
    关系中按同一高度有界读回；它不假定任何候选已经最短。 -/
structure Js_least_witness_candidate_source_d
    (ω a s A B R α W : M.Domain)
    (u : Fin 11 → M.Domain) : Prop where
  ordinal : M.IsOrdinal s
  index_ordinal : M.IsOrdinal α
  root : M.mem a s
  ambient : Js_cover_tree_row_d Z ω a s u
  candidates : ∀ κ, M.mem κ α → ∃ h r, M.mem h s ∧ M.mem r B ∧
    Rd_entry_d κ r A ∧ Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r
  rows : ∀ κ r v, M.mem κ α → Rd_entry_d κ r A → Rt_tuple_d v r →
    Js_cover_tree_row_d Z ω a s v ∧ Js_cover_tree_restriction_d v u ∧ M.mem κ (v 0)
  complete : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
    ∃ h r, M.mem h s ∧ M.mem r B ∧ Rd_entry_d κ r A ∧
      Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r ∧ h = w 0
  cofinal : ∀ i, M.mem i s → ∃ κ, M.mem κ α ∧ M.mem i κ
  order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R B

/-- 在模型内分离实际有见证的前缀高度，取得该阈值下的首次出现高度。 -/
theoremₛ Js_least_witness_candidate_source_d.first_height_l
    {ω a s A B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_candidate_source_d Z ω a s A B R α W u)
    {κ : M.Domain} (hκ : M.mem κ α) :
    ∃ h, M.mem h s ∧ ∃ r, M.mem r B ∧ Rd_entry_d κ r A ∧
      Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r ∧
      ∀ h' r', M.mem h' s → M.mem r' B → Rd_entry_d κ r' A →
        Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h' r' → (h = h' ∨ M.mem h h') := by
  have ext : Extensional M := Z.1
  obtainₛ H, readH := ⟪h ∈ s | ∃ r ∈ B,
    rd_entry0_sat_l(κ, r, A) ∧ Js_least_witness_candidate_at_height_d(W, κ, h, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨h₀, r₀, h₀s, hr₀B, hκr₀, cand₀⟩ := source.candidates κ hκ
  obtain_dep ⟨h, hH, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨h₀, (readH h₀).mpr ⟨h₀s, r₀, hr₀B, hκr₀, cand₀⟩⟩
  obtain_dep ⟨hs, r, hrB, hκr, cand⟩ := (readH h).mp hH
  refine ⟨h, hs, r, hrB, hκr, cand, ?_⟩
  intro h' r' h's hr'B hκr' cand'
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (source.ordinal.mem hs) (source.ordinal.mem h's)
      with same | before | after
  · exact Or.inl same
  · exact Or.inr before
  · exact (least h' ((readH h').mpr ⟨h's, r', hr'B, hκr', cand'⟩) after).elim

/-- 首次高度存在后，以候选码载体上的规范良序唯一选出该高度的码。 -/
theoremₛ Js_least_witness_candidate_source_d.selected_candidate_exists_l
    {ω a s A B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_candidate_source_d Z ω a s A B R α W u)
    {κ : M.Domain} (hκ : M.mem κ α) :
    ∃ h r, Js_least_witness_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s A R B W κ h r := by
  have ext : Extensional M := Z.1
  obtain_dep ⟨h, hs, r, hrB, hκr, cand, first⟩ := source.first_height_l Z hκ
  obtainₛ D, readD := ⟪r ∈ B |
    rd_entry0_sat_l(κ, r, A) ∧ Js_least_witness_candidate_at_height_d(W, κ, h, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have rD : M.mem r D := (readD r).mpr ⟨hrB, hκr, cand⟩
  obtain_dep ⟨r, hrD, least⟩ := source.order.least D
    (fun r hr => ((readD r).mp hr).1) ⟨r, rD⟩
  obtain_dep ⟨hrB, hκr, cand⟩ := (readD r).mp hrD
  refine ⟨h, r, hs, hrB, hκr, cand, fun h' hh' r' => first h' r' hh', ?_⟩
  intro r' hr'B hκr' cand'
  have r'D : M.mem r' D := (readD r').mpr ⟨hr'B, hκr', cand'⟩
  rcases least r' r'D with same | hrr'
  · exact Or.inl (Z.1.eq_of_same_members r r' same)
  · exact Or.inr hrr'

/-- 被选码及其首次高度在规范良序下唯一。 -/
theoremₛ Js_least_witness_candidate_source_d.selected_candidate_unique_l
    {ω a s A B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_candidate_source_d Z ω a s A B R α W u)
    {κ h h' r r' : M.Domain}
    (selected : Js_least_witness_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s A R B W κ h r)
    (selected' : Js_least_witness_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s A R B W κ h' r') :
    h = h' ∧ r = r' := by
  obtain_dep ⟨hs, hrB, hκr, cand, first, canonical⟩ := selected
  obtain_dep ⟨h's, hr'B, hκr', cand', first', canonical'⟩ := selected'
  have hh : h = h' ∨ M.mem h h' := first h' h's r' hr'B hκr' cand'
  have h'h : h' = h ∨ M.mem h' h := first' h hs r hrB hκr cand
  have heightEq : h = h' := by
    rcases hh with eq | hh'
    · exact eq
    · rcases h'h with eq | h'h
      · exact eq.symm
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h
          ((source.ordinal.mem hs).transitive h' h'h h hh')).elim
  subst h'
  refine ⟨rfl, ?_⟩
  rcases canonical r' hr'B hκr' cand' with eq | hrr'
  · exact eq
  · rcases canonical' r hrB hκr cand with eq | h'r
    · exact eq.symm
    · exact (source.order.irrefl hrB
        (source.order.trans hrB hr'B hrB hrr' h'r)).elim

/-- 首次高度加候选完备性排除任一严格更短的真实见证截点。 -/
theoremₛ Js_least_witness_candidate_source_d.selected_cut_l
    {ω a s A B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_candidate_source_d Z ω a s A B R α W u)
    {κ h r : M.Domain} (hκ : M.mem κ α)
    (selected : Js_least_witness_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s A R B W κ h r) :
    ∃ v, Rt_tuple_d v r ∧ M.mem κ (v 0) ∧
      Js_least_witness_cut_d Z ω a s W κ u v := by
  obtain_dep ⟨hs, hrB, hκr, cand, first, canonical⟩ := selected
  obtain_dep ⟨v, tuple, heightEq, terminal⟩ :=
    (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mp cand
  obtain_dep ⟨row, cut, thresholdMem⟩ := source.rows κ r v hκ hκr tuple
  refine ⟨v, tuple, thresholdMem, row, cut, terminal, ?_⟩
  intro w rowW cutW witnessW shorter
  obtain_dep ⟨h', r', h's, hr'B, hκr', cand', heightEq'⟩ :=
    source.complete κ w hκ rowW cutW witnessW
  have le := first h' h's r' hr'B hκr' cand'
  rw [heightEq'] at le
  have shorter' : M.mem (w 0) h := heightEq ▸ shorter
  rcases le with eq | hh
  · have loop : M.mem (w 0) (w 0) := eq ▸ shorter'
    exact KP.mem_irrefl_d (ZF.modelsKP Z) (w 0) loop
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) h
      ((source.ordinal.mem hs).transitive (w 0) shorter' h hh)

/-- 以模型内替代收集给定指标集上的最短截点码，直接产出消费者所需的族。 -/
theoremₛ Js_least_witness_candidate_source_d.select_family_l
    {ω a s A B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_candidate_source_d Z ω a s A B R α W u) :
    ∃ F, Js_least_witness_cut_family_d Z ω a s F W u := by
  have ext : Extensional M := Z.1
  obtainₛ F, fn, graph := ⟪κ ∈ α ↦ r ∈ B |
    ∃ h, Js_least_witness_selected_candidate_d(s, A, R, B, W, κ, h, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro κ hκ
    obtain_dep ⟨h, r, selected⟩ := source.selected_candidate_exists_l Z hκ
    exact ⟨r, h, selected⟩
  case unique =>
    intro κ _ r r' hr hr'
    obtain_dep ⟨h, selected⟩ := hr
    obtain_dep ⟨h', selected'⟩ := hr'
    exact (source.selected_candidate_unique_l Z selected selected').2
  case bound =>
    intro κ r _ hr
    obtain_dep ⟨h, selected⟩ := hr
    exact selected.2.1
  refine ⟨F, source.ordinal, source.root, source.ambient, ?_, ?_⟩
  · intro κ r hκr
    obtain_dep ⟨p, pair, hp⟩ := hκr
    obtain_dep ⟨hκ, h, selected⟩ := (graph κ r).mp ⟨p, pair, hp⟩
    obtain_dep ⟨v, tuple, thresholdMem, cut⟩ := source.selected_cut_l Z hκ selected
    exact ⟨v, tuple, cut⟩
  · intro i hi
    obtain_dep ⟨κ, hκα, iκ⟩ := source.cofinal i hi
    obtain_dep ⟨r, hrB, hκr⟩ := fn.2.2 κ hκα
    obtain_dep ⟨hκ, h, selected⟩ := (graph κ r).mp hκr
    obtain_dep ⟨v, tuple, thresholdMem, cut⟩ := source.selected_cut_l Z hκ selected
    exact ⟨κ, r, v, hκr, tuple,
      cut.row.tree.order.ordinal.transitive κ thresholdMem i iκ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
