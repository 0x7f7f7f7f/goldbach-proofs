import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead

/-! # 原型 phalanx 的替换前驱

Jensen–Steel 5.17 采用 MSS §3 的 Q/S 替换。在非终止原型处，前驱由原活动
扩张子的临界点与原基数编号匹配。构造一张内部图，终止节点置为不动点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原载荷读出的临界点，必须是某个严格较早节点的基数。 -/
set_predicate Js_cover_replacement_edge_d / js_cover_replacement_edge_m (C E β γ) in M :=
  ⟪γ ∈ β ∧ ∃ κ p L F, rd_entry0_sat_l(γ, κ, C) ∧
    rd_entry0_sat_l(β, p, E) ∧ It_payload_d(p, κ, L, F)⟫

variable (ext : Extensional M) in
set_predicate Js_cover_replacement_next_d / js_cover_replacement_next_m (B C E β γ) in M using ext :=
  ⟪(β ∈ B ∧ Formula.satisfies_extensionalEq_iff_eq(γ, β)) ∨
    (β ∉ B ∧ Js_cover_replacement_edge_d(C, E, β, γ))⟫

structure Js_cover_replacement_table_d (α B C E F : M.Domain) : Prop where
  graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F α α
  rows : ∀ β γ, Rd_entry_d β γ F ↔ M.mem β α ∧ Js_cover_replacement_next_d B C E β γ

include Z in
private theoremₛ js_cover_replacement_edge_unique_l {α C E β γ δ : M.Domain}
    (cards : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (βa : M.mem β α) (left : Js_cover_replacement_edge_d C E β γ)
    (right : Js_cover_replacement_edge_d C E β δ) : γ = δ := by
  obtain ⟨γβ, κ, p, L, F, card, atβ, payload⟩ := left
  obtain ⟨δβ, κ', p', L', F', card', atβ', payload'⟩ := right
  have eq := moves.2 β p p' atβ atβ'
  subst p'
  have crit := (It_payload_d.unique_l payload payload').1
  subst κ'
  have oβ := cards.1.1.1.mem βa
  have γa := cards.1.1.1.transitive β βa γ γβ
  have δa := cards.1.1.1.transitive β βa δ δβ
  rcases oβ.compare_eq_l Z.1 γβ δβ with eq | lt | gt
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (cards.2 γ γa δ δa lt κ κ card card')).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (cards.2 δ δa γ γa gt κ κ card' card)).elim

/-- 特殊 phalanx 提供非预鼠原型的较早临界点。仅用此存在性和原表
    的单值性，构造实际替换前驱图。 -/
theoremₛ js_cover_replacement_table_l {α B C E : M.Domain}
    (cards : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (special : ∀ β, M.mem β α → ¬ M.mem β B → ∃ γ, Js_cover_replacement_edge_d C E β γ) :
    ∃ F, Js_cover_replacement_table_d Z α B C E F := by
  obtainₛ F, fn, rows := ⟪β ∈ α ↦ γ ∈ α | Js_cover_replacement_next_d(B, C, E, β, γ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βa
    by_cases terminal : M.mem β B
    · exact ⟨β, Or.inl ⟨terminal, rfl⟩⟩
    · obtain ⟨γ, edge⟩ := special β βa terminal
      exact ⟨γ, Or.inr ⟨terminal, edge⟩⟩
  case unique =>
    rintro β βa γ δ (⟨b, eq⟩ | ⟨b, edge⟩) (⟨b', eq'⟩ | ⟨b', edge'⟩)
    · exact eq.trans eq'.symm
    · exact (b' b).elim
    · exact (b b').elim
    · exact js_cover_replacement_edge_unique_l Z cards moves βa edge edge'
  case bound =>
    rintro β γ βa (⟨_, eq⟩ | ⟨_, edge⟩)
    · exact eq.symm ▸ βa
    · exact cards.1.1.1.transitive β βa γ edge.1
  exact ⟨F, fn, rows⟩

/-- 上方替换前驱由原反射图确定。若同一图将对应的基数列与当前
    活动载荷的临界点对应起来，则下方临界点恰是这个前驱的基数。 -/
theoremₛ Js_cover_replacement_table_d.reflected_edge_l
    {α B C E C' E' H r X Y β γ p κ L F : M.Domain}
    (table : Js_cover_replacement_table_d Z α B C' E' H)
    (cards : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) C α) (upperCards : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C')
    (reflection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) r X Y)
    (images : ∀ i κ₀, Rd_entry_d i κ₀ C →
      ∃ κ₁, Rd_entry_d i κ₁ C' ∧ Rd_entry_d κ₀ κ₁ r)
    (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E')
    (row : Rd_entry_d β γ H) (nonterminal : ¬ M.mem β B)
    (lowerRow : Rd_entry_d β p E) (lower : It_payload_d p κ L F)
    (copied : ∃ p' κ' L' F', Rd_entry_d β p' E' ∧ It_payload_d p' κ' L' F' ∧
      Rd_entry_d κ κ' r ∧ Rd_entry_d L L' r ∧ Rd_entry_d F F' r) :
    Js_cover_replacement_edge_d C E β γ ∧ Rd_entry_d γ κ C ∧
      ∃ p' κ' L' F', Rd_entry_d β p' E' ∧ It_payload_d p' κ' L' F' ∧
        Rd_entry_d γ κ' C' ∧ Rd_entry_d κ κ' r ∧ Rd_entry_d L L' r ∧ Rd_entry_d F F' r := by
  obtain ⟨_, rule⟩ := (table.rows β γ).mp row
  obtain ⟨_, γβ, high, q, l, e, atγ, atβ, payload⟩ := Or.resolve_left rule
    (fun h => nonterminal h.1)
  obtain ⟨p', κ', L', F', row', upper, κr, Lr, Fr⟩ := copied
  have eq := moves.2 β q p' atβ row'
  subst q
  have crit := (It_payload_d.unique_l payload upper).1
  subst high
  obtain ⟨low, lowRow⟩ := (cards.2.2 γ).mp (table.graph.output_mem_of_pairMember row)
  obtain ⟨up, upRow, lowImage⟩ := images γ low lowRow
  have same := upperCards.2 γ up κ' upRow atγ
  have κEq := reflection.2 low κ κ' (same ▸ lowImage) κr
  subst low
  exact ⟨⟨γβ, κ, p, L, F, lowRow, lowerRow, lower⟩, lowRow,
    p', κ', L', F', row', upper, atγ, κr, Lr, Fr⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
