import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix

/-! # Jensen–Steel 5.8 的原树首越点表

从原操作载荷与原交换点表读取严格超过 κβ 的活动阶段。整批 η(β)
连同原模型码及下一基数 λβ 都构造成内部集合函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_cover_crossing_d / js_cover_crossing_m (E N κ i) in M :=
  ⟪∃ p κ₀ ℓ F ν, rd_entry0_sat_l(i, p, E) ∧ It_payload_d(p, κ₀, ℓ, F) ∧
    rd_entry0_sat_l(i, ν, N) ∧ κ ∈ ν⟫

variable (ext : Extensional M) in
/-- 有严格越过时取首个原活动阶段。没有越过时取原树的末节点 `t`。 -/
set_predicate Js_cover_first_crossing_d / js_cover_first_crossing_m (E N t κ i) in M using ext :=
  ⟪((i ∈ t ∧ Js_cover_crossing_d(E, N, κ, i)) ∨
    Formula.satisfies_extensionalEq_iff_eq(i, t)) ∧
    ∀ j ∈ i, ¬ Js_cover_crossing_d(E, N, κ, j)⟫

set_predicate Js_cover_next_cardinal_d / js_cover_next_cardinal_m (C β lam) in M :=
  ⟪∃ j, KP.succ0_sat_l(j, β) ∧ rd_entry0_sat_l(j, lam, C)⟫

/-- 三张集合图共享原基数编号，原交换点及原模型表。 -/
structure Js_cover_cut_tables_d (α s t C E N Q H A B : M.Domain) : Prop where
  crossing_table : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H α s
  crossing : ∀ β i, Rd_entry_d β i H ↔ M.mem β α ∧
    ∃ κ, Rd_entry_d β κ C ∧ Js_cover_first_crossing_d E N t κ i
  next_table : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A
  next_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α A
  next_cardinal : ∀ β lam, Rd_entry_d β lam A ↔ M.mem β α ∧ Js_cover_next_cardinal_d C β lam
  model_table : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) B
  model_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α B
  model : ∀ β c, Rd_entry_d β c B ↔ ∃ i, Rd_entry_d β i H ∧ Rd_entry_d i c Q

include Z in
private theoremₛ js_cover_first_crossing_exists_l {E N t κ : M.Domain} (ot : M.IsOrdinal t) :
    ∃ i, Js_cover_first_crossing_d E N t κ i := by
  obtainₛ D, read := ⟪i ∈ t | Js_cover_crossing_d(E, N, κ, i)⟫
  by_cases found : ∃ i, M.mem i D
  · obtain_dep ⟨i, hi, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) found
    obtain ⟨it, crossing⟩ := (read i).mp hi
    refine ⟨i, Or.inl ⟨it, crossing⟩, ?_⟩
    intro j ji crosses
    exact minimal j ((read j).mpr ⟨ot.transitive i it j ji, crosses⟩) ji
  · exact ⟨t, Or.inr rfl, fun j jt cross => found ⟨j, (read j).mpr ⟨jt, cross⟩⟩⟩

private theoremₛ js_cover_first_crossing_in_l {E N s t κ i : M.Domain}
    (tip : M.SuccessorOf s t) (crossing : Js_cover_first_crossing_d E N t κ i) : M.mem i s := by
  rcases crossing.1 with ⟨hi, _⟩ | rfl
  · exact (tip i).mpr (Or.inl hi)
  · exact tip.predecessor_mem

include Z in
private theoremₛ js_cover_first_crossing_unique_l {E N s t κ i j : M.Domain}
    (os : M.IsOrdinal s) (tip : M.SuccessorOf s t)
    (left : Js_cover_first_crossing_d E N t κ i) (right : Js_cover_first_crossing_d E N t κ j) :
    i = j := by
  have ot := os.mem tip.predecessor_mem
  have noEarlier {x y : M.Domain} (hx : Js_cover_first_crossing_d E N t κ x)
      (hy : Js_cover_first_crossing_d E N t κ y) (xy : M.mem x y) : False := by
    rcases hx.1 with ⟨_, cross⟩ | terminal
    · exact hy.2 x xy cross
    · subst x
      rcases hy.1 with ⟨yt, _⟩ | terminal
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) t (ot.transitive y yt t xy)
      · subst y
        exact KP.mem_irrefl_d (ZF.modelsKP Z) t xy
  rcases os.compare_eq_l Z.1 (js_cover_first_crossing_in_l tip left)
      (js_cover_first_crossing_in_l tip right) with eq | ij | ji
  · exact eq
  · exact (noEarlier left right ij).elim
  · exact (noEarlier right left ji).elim

/-- 由原树及给定至 `α` 的原基数编号构造 §5.8 的三张表。
    模型表中的每一项就是 `M^T_{η(β)}` 在原树中的代码。 -/
theoremₛ Js_phalanx_tables_d.cover_cut_tables_l
    {a s t T Q G E Applied Degree N L D α α' C : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (tip : M.SuccessorOf s t) (cards : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) C α')
    (cardLength : M.SuccessorOf α' α) :
    ∃ H A B, Js_cover_cut_tables_d Z α s t C E N Q H A B := by
  have os := tree.order.ordinal
  have oa := cards.1.mem cardLength.predecessor_mem
  obtainₛ H, indices, crossings := ⟪β ∈ α ↦ i ∈ s |
    ∃ κ, rd_entry0_sat_l(β, κ, C) ∧ Js_cover_first_crossing_d(E, N, t, κ, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtain_dep ⟨κ, card⟩ := (cards.2.2 β).mp ((cardLength β).mpr (Or.inl βα))
    obtain_dep ⟨i, first⟩ := js_cover_first_crossing_exists_l Z (os.mem tip.predecessor_mem)
      (E := E) (N := N) (κ := κ)
    exact ⟨i, κ, card, first⟩
  case unique =>
    rintro β _ i j ⟨κ, card, first⟩ ⟨κ', card', second⟩
    have eq := cards.2.1.2 β κ κ' card card'
    exact js_cover_first_crossing_unique_l Z os tip first (eq.symm ▸ second)
  case bound =>
    rintro _ _ _ ⟨_, _, first⟩
    exact js_cover_first_crossing_in_l tip first
  have nextIn {β j : M.Domain} (βα : M.mem β α) (next : M.SuccessorOf j β) : M.mem j α' := by
    have oj := KP.successor_isOrdinal (ZF.modelsKP Z) (oa.mem βα) next
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj oa with eq | ja | aj
    · exact eq.symm ▸ cardLength.predecessor_mem
    · exact (cardLength j).mpr (Or.inl ja)
    · rcases (next α).mp aj with aβ | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) α (oa.transitive β βα α aβ)).elim
      · have eq := Z.1.eq_of_same_members α β same
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) α (eq.symm ▸ βα)).elim
  obtainₛ _U, _nextRange, A, nextGraph, nextRows := ⟪β ∈ α ↦ lam | Js_cover_next_cardinal_d(C, β, lam)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtainₛ j, next := ⟪succₛ(β)⟫
    obtain_dep ⟨lam, card⟩ := (cards.2.2 j).mp (nextIn βα next)
    exact ⟨lam, j, next, card⟩
  case unique =>
    rintro _ _ lam lam' ⟨j, next, card⟩ ⟨j', next', card'⟩
    have eq := Z.1.eq_of_same_members j j' (fun x => (next x).trans (next' x).symm)
    exact cards.2.1.2 j lam lam' card (eq.symm ▸ card')
  obtainₛ _V, _modelRange, B, models, modelRows := ⟪β ∈ α ↦ c |
    ∃ i, rd_entry0_sat_l(β, i, H) ∧ rd_entry0_sat_l(i, c, Q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtain_dep ⟨i, is, row⟩ := indices.2.2 β βα
    obtain_dep ⟨c, entry⟩ := (tree.model_domain i).mp is
    exact ⟨c, i, row, entry⟩
  case unique =>
    rintro β _ c c' ⟨i, first, row⟩ ⟨i', second, row'⟩
    have eq := indices.1.2 β i i' first second
    exact tree.models.2 i c c' row (eq.symm ▸ row')
  refine ⟨H, A, B, indices, crossings, nextGraph.1, nextGraph.2.1, nextRows, models.1, models.2.1, ?_⟩
  intro β c
  exact (modelRows β c).trans ⟨And.right, fun ⟨i, row, entry⟩ =>
    ⟨indices.input_mem_of_pairMember row, i, row, entry⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
