import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementPredecessor

/-! # 实际有限替换链

由原前驱表迭代，背景模型中的值域必有最小节点。该处不能再下降，
所以有终止节点。限制到首个终止处分解，保留原两个超幂方向的指标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_cover_replacement_run_d (ω α B F β k n G : M.Domain) : Prop where
  finite : M.mem n ω
  length : M.SuccessorOf n k
  graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G n α
  start : ∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z β G
  terminal : ∃ b, Rd_entry_d k b G ∧ M.mem b B
  earlier : ∀ i b, M.mem i k → Rd_entry_d i b G → ¬ M.mem b B
  steps : ∀ i j b c, M.SuccessorOf j i → Rd_entry_d i b G → Rd_entry_d j c G →
    Rd_entry_d b c F

/-- 构造到首个预鼠原型为止的实际内部有限函数图。只用了单值递归与正则性。 -/
theoremₛ Js_cover_replacement_table_d.decomposition_l {ω α B C E F β : M.Domain}
    (table : Js_cover_replacement_table_d Z α B C E F) (hw : M.IsOmega ω) (βa : M.mem β α) :
    ∃ k n G, Js_cover_replacement_run_d Z ω α B F β k n G := by
  obtain_dep ⟨H, run, base, step⟩ := ZFC.iterate_l (kp_pair_l (ZF.modelsKP Z)) Z hw table.graph βa
  obtain_dep ⟨z, empty, zω⟩ := hw.1.1
  obtainₛ V, values := ⟪ranₛ(H)⟫ using (kp_pair_l (ZF.modelsKP Z)) via run
  have nonempty : ∃ b, M.mem b V := ⟨β, (values β).mpr ⟨z, base z empty⟩⟩
  obtain_dep ⟨b, bV, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
  obtain_dep ⟨i, ib⟩ := (values b).mp bV
  obtain_dep ⟨j, ji, jω⟩ := hw.1.2 i (run.input_mem_of_pairMember ib)
  obtain_dep ⟨c, _, jc⟩ := run.2.2 j jω
  have bB : M.mem b B := by
    rcases ((table.rows b c).mp (step i j b c ji ib jc)).2 with ⟨yes, _⟩ | ⟨_, edge⟩
    · exact yes
    · exact (minimal c ((values c).mpr ⟨j, jc⟩) edge.1).elim
  obtainₛ D, hits := ⟪t ∈ ω | ∃ y ∈ B, rd_entry0_sat_l(t, y, H)⟫
  have iD := (hits i).mpr ⟨run.input_mem_of_pairMember ib, b, bB, ib⟩
  obtain_dep ⟨k, kD, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨i, iD⟩
  obtain_dep ⟨kω, q, qB, kq⟩ := (hits k).mp kD
  obtain_dep ⟨n, endAt, nω⟩ := hw.1.2 k kω
  obtainₛ G, cut := ⟪H ↾ n⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub := (hw.isOrdinal (ZF.modelsKP Z)).transitive n nω
  have g := cut.isSetFunctionFromTo run sub
  have zIn (e : M.Domain) (he : ∀ x, ¬ M.mem x e) : M.mem e n := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (Structure.IsOrdinal.of_no_members he)
      ((hw.isOrdinal (ZF.modelsKP Z)).mem kω) with same | less | more
    · subst e
      exact endAt.predecessor_mem
    · exact (endAt e).mpr (Or.inl less)
    · exact (he k more).elim
  refine ⟨k, n, G, nω, endAt, g, fun e he => (cut.2 e β).mpr ⟨zIn e he, base e he⟩,
    ⟨q, (cut.2 k q).mpr ⟨endAt.predecessor_mem, kq⟩, qB⟩, ?_, ?_⟩
  · intro t y tk ty yB
    have row := ((cut.2 t y).mp ty).2
    exact first t ((hits t).mpr ⟨run.input_mem_of_pairMember row, y, yB, row⟩) tk
  · intro t s x y ts tx sy
    exact step t s x y ts ((cut.2 t x).mp tx).2 ((cut.2 s y).mp sy).2

/-- 每一个实际相邻步都取当前原型的真实活动扩张子。
    轨迹在该步还未遇到预鼠，因此无需附加活动性假设。 -/
theoremₛ Js_cover_replacement_run_d.edge_l {ω α B C E F β k n G : M.Domain}
    (run : Js_cover_replacement_run_d Z ω α B F β k n G)
    (table : Js_cover_replacement_table_d Z α B C E F) (hw : M.IsOmega ω)
    {i j b c : M.Domain} (successor : M.SuccessorOf j i)
    (current : Rd_entry_d i b G) (next : Rd_entry_d j c G) :
    ¬ M.mem b B ∧ Rd_entry_d b c F ∧ Js_cover_replacement_edge_d C E b c := by
  have jn := run.graph.input_mem_of_pairMember next
  have ik : M.mem i k := by
    rcases (run.length j).mp jn with jk | eq
    · have on := (hw.isOrdinal (ZF.modelsKP Z)).mem run.finite
      exact (on.mem run.length.predecessor_mem).transitive j jk i successor.predecessor_mem
    · exact (Z.1.eq_of_same_members j k eq) ▸ successor.predecessor_mem
  have nonterminal := run.earlier i b ik current
  have change := run.steps i j b c successor current next
  have edge := ((table.rows b c).mp change).2
  exact ⟨nonterminal, change, (Or.resolve_left edge fun h => nonterminal h.1).2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
