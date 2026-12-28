import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverLeastWitnessPrefixSelection

/-! # Claim 5.4：从有界前缀码建立实际候选关系

本文件把同一原树上的有界码载体和真实读表定理变成 `select_family_l` 所需的
实际候选码关系。候选关系由模型内分离构造；元组唯一性负责逐点读回，真实
见证前缀的码覆盖负责候选完备性。这里不假定任何候选已经最短。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section CandidateRowSyntax
variable (pairInterpretation : kpair_convention_l.Interpretation M) (ext : Extensional M)

/-- 一个有界实际候选码：码在候选载体中，读出的末模型见证给定阈值，且
    阈值属于该前缀高度。此谓词不包含最短性或按高度的最小性。 -/
set_predicate Js_least_witness_candidate_row_d / js_least_witness_candidate_row_m
    (W α B κ r) in M using pairInterpretation, ext satisfies js_least_witness_candidate_row_sat_l :=
  ⟪κ ∈ α ∧ r ∈ B ∧ ∃ v : 11, rt_tuple_sat_l(v, r) ∧
      (∃ i d Y S, KP.succ0_sat_l(v[0] , i) ∧ rd_entry0_sat_l(i, d, v[2] ) ∧
        smdl_sat_l(d, Y, S) ∧ ∀ x ∈ κ, (x ∈ W ↔ x ∈ Y)) ∧
      κ ∈ v[0]⟫

end CandidateRowSyntax

theoremₛ js_least_witness_candidate_row_iff_l
    {ω W α B κ r : M.Domain} :
    Js_least_witness_candidate_row_d (kp_pair_l (ZF.modelsKP Z)) W α B κ r ↔
      M.mem κ α ∧ M.mem r B ∧ ∃ v : Fin 11 → M.Domain, Rt_tuple_d v r ∧
        Js_least_witness_terminal_d Z ω W κ v ∧ M.mem κ (v 0) := by
  rfl

/-- 同一原树截取操作的有界码接口。`decode` 是真实读表定理，`witness` 与
    `code_witness` 只给出实际末模型见证及其码覆盖；它们不提及候选关系、
    候选完备性、最短性或已选截点族。 -/
structure Js_least_witness_bounded_prefix_codes_d
    (ω a s B R α W : M.Domain)
    (u : Fin 11 → M.Domain) : Prop where
  ordinal : M.IsOrdinal s
  index_ordinal : M.IsOrdinal α
  root : M.mem a s
  ambient : Js_cover_tree_row_d Z ω a s u
  decode : ∀ r v, M.mem r B → Rt_tuple_d v r →
    Js_cover_tree_row_d Z ω a s v ∧ Js_cover_tree_restriction_d v u
  witness : ∀ κ, M.mem κ α → ∃ w : Fin 11 → M.Domain,
    Js_cover_tree_row_d Z ω a s w ∧ Js_cover_tree_restriction_d w u ∧
      Js_least_witness_terminal_d Z ω W κ w ∧ M.mem (w 0) s ∧ M.mem κ (w 0)
  code_witness : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
    ∃ r, M.mem r B ∧ Rt_tuple_d w r ∧ M.mem (w 0) s ∧ M.mem κ (w 0)
  cofinal : ∀ i, M.mem i s → ∃ κ, M.mem κ α ∧ M.mem i κ
  order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R B

/-- 在指标与码载体的并集上作有界分离，得到实际候选码关系。逐点读法
    同时给出真实元组、末模型见证和阈值所属高度。 -/
theoremₛ Js_least_witness_bounded_prefix_codes_d.candidate_relation_l
    {ω a s B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_bounded_prefix_codes_d Z ω a s B R α W u) :
    ∃ A, ∀ κ r, Rd_entry_d κ r A ↔
      M.mem κ α ∧ M.mem r B ∧ ∃ v : Fin 11 → M.Domain, Rt_tuple_d v r ∧
        Js_least_witness_terminal_d Z ω W κ v ∧ M.mem κ (v 0) := by
  have ext : Extensional M := Z.1
  obtainₛ D, product := ⟪α × B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ A, readA := ⟪p ∈ D | ∃ κ r, kpair0_sat_l(p, κ, r) ∧
    Js_least_witness_candidate_row_d(W, α, B, κ, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨A, fun κ r => ?_⟩
  have readRow := js_least_witness_candidate_row_iff_l Z (ω := ω)
    (W := W) (α := α) (B := B) (κ := κ) (r := r)
  constructor
  · rintro ⟨p, pair, hp⟩
    obtain_dep ⟨_, κ', r', pair', hrow⟩ := (readA p).mp hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact readRow.mp hrow
  · intro hrow
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total κ r
    have hp := (product p).mpr ⟨κ, hrow.1, r, hrow.2.1, pair⟩
    exact ⟨p, pair, (readA p).mpr ⟨hp, κ, r, pair, readRow.mpr hrow⟩⟩

/-- 实际候选关系加上真实读表/码覆盖，正好给出选择层所需的候选源。
    `rows` 由元组唯一性和 `decode` 得出；`complete` 由 `code_witness`
    在相同高度读回得出。 -/
theoremₛ Js_least_witness_bounded_prefix_codes_d.candidate_source_l
    {ω a s B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_bounded_prefix_codes_d Z ω a s B R α W u) :
    ∃ A, Js_least_witness_candidate_source_d Z ω a s A B R α W u := by
  obtain_dep ⟨A, read⟩ := source.candidate_relation_l Z
  refine ⟨A, source.ordinal, source.index_ordinal, source.root, source.ambient,
    ?_, ?_, ?_, source.cofinal, source.order⟩
  · intro κ hκ
    obtain_dep ⟨w, rowW, cutW, witnessW, properW, thresholdW⟩ := source.witness κ hκ
    obtain_dep ⟨r, hrB, code, _, _⟩ := source.code_witness κ w hκ rowW cutW witnessW
    have hκr : Rd_entry_d κ r A :=
      (read κ r).mpr ⟨hκ, hrB, w, code, witnessW, thresholdW⟩
    have candidate : Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ (w 0) r :=
      (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mpr
        ⟨w, code, rfl, witnessW⟩
    exact ⟨w 0, r, properW, hrB, hκr, candidate⟩
  · intro κ r v hκ hκr code
    obtain_dep ⟨_, hrB, w, codeW, _, thresholdW⟩ := (read κ r).mp hκr
    have eq : w = v := rt_tuple_inj_l codeW code
    subst w
    obtain_dep ⟨row, cut⟩ := source.decode r v hrB code
    exact ⟨row, cut, thresholdW⟩
  · intro κ w hκ rowW cutW witnessW
    obtain_dep ⟨r, hrB, code, properW, thresholdW⟩ :=
      source.code_witness κ w hκ rowW cutW witnessW
    have hκr : Rd_entry_d κ r A :=
      (read κ r).mpr ⟨hκ, hrB, w, code, witnessW, thresholdW⟩
    have candidate : Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ (w 0) r :=
      (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mpr
        ⟨w, code, rfl, witnessW⟩
    exact ⟨w 0, r, properW, hrB, hκr, candidate, rfl⟩

/-- 有界前缀码接口直接接入既有最短前缀选择器。 -/
theoremₛ Js_least_witness_bounded_prefix_codes_d.select_family_l
    {ω a s B R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_bounded_prefix_codes_d Z ω a s B R α W u) :
    ∃ F, Js_least_witness_cut_family_d Z ω a s F W u := by
  obtain_dep ⟨_, candidates⟩ := source.candidate_source_l Z
  exact candidates.select_family_l Z

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
