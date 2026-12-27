import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementDecomposition

/-! # 替换分解的严格下降和唯一性

在背景模型的内部自然数上归纳。所有中间节点由真实有限图读出。
首个预鼠条件确定所取图的长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_cover_replacement_descend_d / js_cover_replacement_descend_m (G n j) in M :=
  ⟪j ∈ n → ∀ i ∈ j, ∀ b c, rd_entry0_sat_l(i, b, G) → rd_entry0_sat_l(j, c, G) → c ∈ b⟫

/-- 分解按原编号严格下降，结论对实际有限图内的任意两项成立。 -/
theoremₛ Js_cover_replacement_run_d.decreasing_l
    {ω α B C E F β k n G : M.Domain}
    (run : Js_cover_replacement_run_d Z ω α B F β k n G)
    (table : Js_cover_replacement_table_d Z α B C E F)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) :
    ∀ i j b c, M.mem i j → Rd_entry_d i b G → Rd_entry_d j c G → M.mem c b := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have on := ow.mem run.finite
  have decreasing : ∀ j, M.mem j ω → Js_cover_replacement_descend_d G n j := by
    apply hw.induction (fun j => Js_cover_replacement_descend_d G n j)
    · obtainₛ D, read := ⟪j ∈ ω | Js_cover_replacement_descend_d(G, n, j)⟫
      exact ⟨D, read⟩
    · intro z empty zn i iz b c ib zc
      exact (empty i iz).elim
    · intro j _ ih l succ ln i il b c ib lc
      have jn := on.transitive l ln j succ.predecessor_mem
      obtain_dep ⟨d, _, jd⟩ := run.graph.2.2 j jn
      have cd : M.mem c d := (run.edge_l Z table hw succ jd lc).2.2.1
      rcases (succ i).mp il with ij | same
      · have db := ih jn i ij b d ib jd
        exact (oa.mem (run.graph.output_mem_of_pairMember ib)).transitive d db c cd
      · have eq := Z.1.eq_of_same_members i j same
        subst i
        have eq := run.graph.1.2 j d b jd ib
        exact eq ▸ cd
  intro i j b c ij ib jc
  have jn := run.graph.input_mem_of_pairMember jc
  exact decreasing j (ow.transitive n run.finite j jn) jn i ij b c ib jc

variable (ext : Extensional M) in
private set_predicate Js_cover_replacement_agrees_d / js_cover_replacement_agrees_m (G H i) in M using ext :=
  ⟪∀ x y, rd_entry0_sat_l(i, x, G) → rd_entry0_sat_l(i, y, H) →
    Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

/-- 两条分解在公共定义域逐项相等。末行首次进入预鼠集合的条件
    又迫使两个定义域相等，故整个实际有限图唯一。 -/
theoremₛ Js_cover_replacement_run_d.unique_l
    {ω α B C E F β k n G l m H : M.Domain}
    (left : Js_cover_replacement_run_d Z ω α B F β k n G)
    (right : Js_cover_replacement_run_d Z ω α B F β l m H)
    (table : Js_cover_replacement_table_d Z α B C E F) (hw : M.IsOmega ω) :
    k = l ∧ n = m ∧ G = H := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have on := ow.mem left.finite
  have om := ow.mem right.finite
  have agrees : ∀ i, M.mem i ω → Js_cover_replacement_agrees_d G H i := by
    apply hw.induction (fun i => Js_cover_replacement_agrees_d G H i)
    · obtainₛ D, read := ⟪i ∈ ω | Js_cover_replacement_agrees_d(G, H, i)⟫
      exact ⟨D, read⟩
    · intro z empty x y zx zy
      exact (left.graph.1.2 z x β zx (left.start z empty)).trans
        (right.graph.1.2 z β y (right.start z empty) zy)
    · intro i _ ih j succ x y jx jy
      have hin := on.transitive j (left.graph.input_mem_of_pairMember jx) i succ.predecessor_mem
      have him := om.transitive j (right.graph.input_mem_of_pairMember jy) i succ.predecessor_mem
      obtain_dep ⟨a, _, ia⟩ := left.graph.2.2 i hin
      obtain_dep ⟨b, _, ib⟩ := right.graph.2.2 i him
      have eq := ih a b ia ib
      subst b
      exact table.graph.1.2 a x y (left.steps i j a x succ ia jx) (right.steps i j a y succ ib jy)
  have kw := ow.transitive n left.finite k left.length.predecessor_mem
  have lw := ow.transitive m right.finite l right.length.predecessor_mem
  have endEq : k = l := by
    rcases ow.compare_eq_l Z.1 kw lw with same | kl | lk
    · exact same
    · obtain ⟨a, ka, aB⟩ := left.terminal
      obtain_dep ⟨b, _, kb⟩ := right.graph.2.2 k ((right.length k).mpr (Or.inl kl))
      have eq := agrees k kw a b ka kb
      exact ((right.earlier k b kl kb) (eq ▸ aB)).elim
    · obtain ⟨b, lb, bB⟩ := right.terminal
      obtain_dep ⟨a, _, la⟩ := left.graph.2.2 l ((left.length l).mpr (Or.inl lk))
      have eq := agrees l lw a b la lb
      exact ((left.earlier l a lk la) (eq.symm ▸ bB)).elim
  subst l
  have sameLength := Structure.SuccessorOf.eq Z.1 left.length right.length
  subst m
  refine ⟨rfl, rfl, Structure.IsSetRelation.eq_of_pairMember_iff Z.1 left.graph.1.1 right.graph.1.1 ?_⟩
  intro i v
  constructor
  · intro iv
    have inn := left.graph.input_mem_of_pairMember iv
    obtain_dep ⟨w, _, iw⟩ := right.graph.2.2 i inn
    have eq := agrees i (ow.transitive n left.finite i inn) v w iv iw
    exact eq.symm ▸ iw
  · intro iv
    have inn := right.graph.input_mem_of_pairMember iv
    obtain_dep ⟨w, _, iw⟩ := left.graph.2.2 i inn
    have eq := agrees i (ow.transitive n left.finite i inn) w v iw iv
    exact eq ▸ iw

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
