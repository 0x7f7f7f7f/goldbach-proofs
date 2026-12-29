import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessActiveCopiedAgreement

/-! # Claim 5.4 active limit：第二字面源在原短支撑上的实际源族与协调律

`js_least_witness_active_copied_two_sided_agreement_l` 把第二字面源 `X'` 在顶图
`Ftop` 上的源族与协调律作为前提。本文件从实际索引数据恢复这两项：两个字面源
共享的严格极限秩段给出支撑 `ν` 上精确测试集的有限幂一致性，`Ea_agree_d.mono_l`
把它降到测度指标 `κ`，`Em_source_d.transfer_l` 与 `Ec_source_d.transfer_l` 于是把
第一侧的实际顶图源族与协调律原样转到 `X'`。

短支撑数据不另选图，也不换成另一个有限幂一致前提：同一顶图在支撑 `ν` 上的截取
图直接给出第二侧的实际短源族与短协调律，支撑始终是重叠的原短支撑 `ν`。第二个
定理以被引用定理本身为消费者，结论逐项相同，只是不再假设这两个字段；两条原始
截取图与重叠支撑原样保留在结论中。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 共同秩段的精确测试集一致性给出第二字面源在原短支撑上的实际源族与协调律。
    顶图数据在 `Ftop` 上，短支撑数据在同一截取图 `G` 上；两侧数据都由第一侧的
    实际顶图数据经 `Ea_agree_d` 转移得到，不引入新的函数载体前提。 -/
theoremₛ js_least_witness_active_second_source_trace_l
    {ω κ ν L J J' X X' R R' Ftop G : M.Domain}
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (oν : M.IsOrdinal ν) (κν : M.mem κ ν)
    (family : Em_source_d ω κ L X Ftop) (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (below : M.MemberSubset ν L)
    (cut : Momega_support_cut_d ω ν Ftop G) :
    Em_source_d ω κ L X' Ftop ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X' Ftop ∧
    Em_source_d ω κ ν X' G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G ∧
    Ea_agree_d ω ν X X' := by
  obtain_dep ⟨V, β, hVX, hVX', rank, rank', hβ, hν⟩ := commonRank
  have initial : Ea_agree_d ω ν X X' :=
    js_least_witness_common_rank_finite_agreement_l Z wide wide' hVX rank hVX' rank' hβ hν
  have belowκ : Ea_agree_d ω κ X X' := initial.mono_l Z (oν.transitive κ κν)
  have sideFamily : Em_source_d ω κ L X' Ftop := family.transfer_l belowκ
  have sideCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X' Ftop := topCoherent.transfer_l Z belowκ
  have shortFamily' : Em_source_d ω κ ν X' G :=
    Momega_support_cut_d.source_family_l Z sideFamily below cut
  have shortCoherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G :=
    js_least_witness_active_cut_coherence_l Z sideCoherent below cut
  exact ⟨sideFamily, sideCoherent, shortFamily', shortCoherent', initial⟩

/-- `js_least_witness_active_copied_two_sided_agreement_l` 的同结论版本。第二字面源
    的顶图源族与协调律不再是前提，而由上一条迹从共同秩段的有限幂一致性给出；被引用
    定理直接消费这两项。第二侧的短源族与短协调律同样取自该迹，并经结论中的截取
    唯一性 `G = G'` 与规范短图认同；两条原始截取图与重叠支撑 `ν` 逐项保留。 -/
theoremₛ js_least_witness_active_copied_second_source_agreement_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace G' κt Lt Kt Yt St N N' R₀ R₁ Ft cX cY b b' π σ
      sideCode : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κt Kt Yt St)
    (targetFamily : Em_source_d ω κt Lt Yt Ft)
    (targetCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κt Lt Yt Ft)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) cY Yt St)
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cX cY X Yt π) (hκ : Rd_entry_d κ κt π)
    (owner : M.TransitiveSet N) (owner' : M.TransitiveSet N')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' R₁)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R₀) (hωN : M.mem ω N)
    (hL : Rd_entry_d L Lt σ) (hF : Rd_entry_d Ftop Ft σ)
    (agree : Ea_maps_d ω κ X π σ)
    (targetComparison : Ep_limit_d Z ω κt Lt Yt St Ft)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) cX X R)
    (sideComparison : Ep_limit_d Z ω κ L X' R' Ftop)
    (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) sideCode X' R')
    (cutG' : Momega_support_cut_d ω ν Ftop G') :
    ∃ q c C W q' c' C' W' r H G τ i i' d j d' j' Y S Y' S' B₀ B₁,
      Ep_limit_d Z ω κ L X R Ftop ∧
      Ec_limit_d Z ω cX X cY Yt π σ q q' c C W c' C' W' ∧
      M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G₀, Momega_support_cut_d ω ν Ftop G₀ → G = G₀) ∧
      Em_source_d ω κ ν X G ∧
      Momega_active_measure_d ω X A one ν G ∧
      G = G' ∧
      Em_source_d ω κ ν X' G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G ∧
      Ea_agree_d ω ν X X' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' τ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cX c X C i ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cY c' Yt C' i' ∧
      (∀ B E, Rd_entry_d B E τ ↔
        M.mem B C ∧ ∃ u, Rd_entry_d u B q ∧ Ec_node_d π σ q' u E) ∧
      (∀ x x' B E, Rd_entry_d x x' π → Rd_entry_d x B i →
        (Rd_entry_d B E τ ↔ Rd_entry_d x' E i')) ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G cX d j ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G sideCode d' j' ∧
      It_source_d Z ω d ∧ It_source_d Z ω d' ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S' ∧
      Rd_entry_d ν B₀ j ∧ Rd_entry_d ν B₁ j' ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S ↔ Rd_entry_d x y S')) := by
  have below : M.MemberSubset ν L := oL.transitive ν νL
  obtain_dep ⟨sideFamily, sideCoherent, shortFamily', shortCoherent', initial⟩ :=
    js_least_witness_active_second_source_trace_l Z wide wide' commonRank oν κν family
      topCoherent below cutG'
  obtain_dep ⟨q, c, C, W, q', c', C', W', r, H, G, τ, i, i', d, j, d', j', Y, S, Y', S',
      B₀, B₁, rows⟩ :=
    js_least_witness_active_copied_two_sided_agreement_l Z oa lev source source' wide wide'
      shiftMap top family topCoherent sideFamily sideCoherent active ne zeroX oneX oL oν κν νL νl
      activeAt indexed commonRank target targetFamily targetCoherent targetCode hπ hκ owner owner'
      h₀ h₁ hσ theory hωN hL hF agree targetComparison hm sideComparison hm' cutG'
  obtain_dep ⟨comparison, copyGraph, rX, rE, row, gX, fullCut, topCut, rowEntry, topEntry,
      unique, shortFamily, measure, _, _, _, _, τmap, sourceMap, targetMap, copied,
      square, ultra, ultra', newSource, newSource', hn, hn', image, image', sameImage,
      sameEdges, sameRelation⟩ := rows
  have sameGraph : G = G' := unique G' cutG'
  subst G'
  refine ⟨q, c, C, W, q', c', C', W', r, H, G, τ, i, i', d, j, d', j', Y, S,
    Y', S', B₀, B₁, comparison, copyGraph, rX, rE, row, gX, fullCut, topCut,
    rowEntry, topEntry, unique, shortFamily, measure, rfl, shortFamily',
    shortCoherent', initial, τmap, sourceMap, targetMap, copied, square, ultra,
    ultra', newSource, newSource', hn, hn', image, image', sameImage, sameEdges,
    sameRelation⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
