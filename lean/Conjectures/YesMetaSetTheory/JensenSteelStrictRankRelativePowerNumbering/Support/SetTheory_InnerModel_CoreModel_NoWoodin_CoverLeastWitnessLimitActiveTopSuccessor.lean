import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessActiveBackgroundFactor
import Conjectures.YesMetaSetTheory.JensenSteelLimitAgreementCofinalLegs.CoverLeastWitnessAtLimit

/-! # Claim 5.4 active limit：极限顶上的正常主动后继

枝极限给出阈值以下的有限幂一致性。实际主动行把同一阈值短图施加到
极限模型上；完成行截取则给出背景侧同一短图上的真实超幂。两份超幂
的共同像层于是给出后继截口内的目标一致，主动测度也在同一截口内读取。

本文件不构造扩展器的存在性，也不假定扩展后的迭代树或目标一致。被动
情形不使用这里的主动行捆绑，保留原操作列且不添加 `It_step_d`。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 极限模型上的实际主动应用行。`limit` 是极限模型码，`target` 是后继
    目标码；载荷与超幂都使用同一张阈值短图 `G`。 -/
structure Js_least_witness_limit_active_top_application_d
    (Z : M.Models ZF) (I : kpair_convention_l.Interpretation M)
    (ω κ ν G owner limit target map move : M.Domain) : Prop where
  active : It_active_d Z ω owner limit target map move
  payload : It_payload_d move κ ν G
  ultra : It_ultra_d I ω κ ν G limit target map

/-- 从实际主动行构造正常后继步，并保留极限模型行。主动超幂的源必须是
    传给 `It_active_d` 的极限模型 `d`，而不是新结点的拥有者模型。 -/
theoremₛ js_least_witness_limit_active_top_step_l
    {ω κ ν G α ξ k T Q Gtree E β U Q' G' owner d b j p Y V : M.Domain}
    (application : Js_least_witness_limit_active_top_application_d Z (kp_pair_l (ZF.modelsKP Z))
      ω κ ν G owner d b j p)
    (extension : It_extension_d α ξ k T Q Gtree E β U Q' G' E)
    (moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (fresh : ∀ x, ¬ Rd_entry_d ξ x E)
    (pred : It_pred_d U k α)
    (limitRow : Rd_entry_d k d Q')
    (limitModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V)
    (sourceRow : Rd_entry_d ξ owner Q')
    (targetRow : Rd_entry_d α b Q')
    (edge : It_map_d G' k α j) :
    ∃ E', M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E' ∧
      (∀ i x, Rd_entry_d i x E' ↔ Rd_entry_d i x E ∨ i = ξ ∧ x = p) ∧
      It_step_d Z ω U Q' G' E' ξ α ∧
      It_extension_d α ξ k T Q Gtree E β U Q' G' E' ∧
      Rd_entry_d k d Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V := by
  obtain_dep ⟨E', movedFunction, read, step, extended⟩ :=
    js_least_witness_active_successor_l Z extension moveFunction fresh pred
      sourceRow limitRow targetRow edge application.active
  exact ⟨E', movedFunction, read, step, extended, limitRow, limitModel⟩

/-- 完成行截取在背景源上恢复真实短超幂；实际主动超幂保留在极限源上。
    两者的共同像层及其隶属边给出阈值后继截口内的目标一致。 -/
theoremₛ js_least_witness_limit_active_top_agreement_l
    {ω κ ν L K K' J J' Eseq α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ G c owner c' d' j' p : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d Eseq α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (activePred : Momega_active_predicate_d X Eseq Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d Eseq)
    (initial : Ea_agree_d ω ν X X')
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d Z ω κ L X R Ftop)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (cutG : Momega_support_cut_d ω ν Ftop G)
    (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (application : Js_least_witness_limit_active_top_application_d Z (kp_pair_l (ZF.modelsKP Z))
      ω κ ν G owner c' d' j' p) :
    ∃ r H d j Y S Ybg Sbg B₀ B₁,
      M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧ M.mem G X ∧
      Momega_support_cut_d ω ν H G ∧ Momega_support_cut_d ω ν Ftop G ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c d j ∧ It_source_d Z ω d ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c' d' j' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Ybg Sbg ∧
      Rd_entry_d ν B₀ j ∧ Rd_entry_d ν B₁ j' ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S ↔ Rd_entry_d x y Sbg)) ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨r, H, G₀, rX, rE, row, gX, fullCut, topCut, _, _, _,
    shortFamily, measure⟩ :=
    js_least_witness_merged_active_index_cut_l Z oa lev source shiftMap top family
      activePred ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
  have sameGraph : G₀ = G := topCut.unique_l Z.1 cutG
  subst G₀
  have below : M.MemberSubset ν L := oL.transitive ν νL
  have shortCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G :=
    js_least_witness_active_cut_coherence_l Z topCoherent below topCut
  obtain_dep ⟨qg, cg, Cg, Vg, ⟨cert⟩⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source shortFamily shortCoherent
  obtain_dep ⟨d, j, ultra, newSource⟩ :=
    js_least_witness_active_limit_it_ultra_l Z source family topCoherent below
      topCut comparison cert hm
  obtain_dep ⟨Y, S, hn, _⟩ := ultra.target_mem_l Z
  have ultra' := application.ultra
  obtain_dep ⟨Ybg, Sbg, hn', _⟩ := ultra'.target_mem_l Z
  obtain_dep ⟨B₀, _, image⟩ :=
    (ultra.elementary_l Z hm.1 hn.1).1.1.2.2 ν wide.cardinal_mem
  obtain_dep ⟨B₁, _, image'⟩ :=
    (ultra'.elementary_l Z hm'.1 hn'.1).1.1.2.2 ν wide'.cardinal_mem
  obtain_dep ⟨sameImage, sameEdges, sameRelation⟩ :=
    js_least_witness_active_index_initial_segment_ultrapower_l Z source source' wide wide'
      shortFamily initial oν κν hm hm' hn hn' ultra ultra' image image'
  have cutClosed : M.MemberSubset θ X := by
    intro T hT
    rcases (successor T).mp hT with hTν | same
    · exact source.transitive ν wide.cardinal_mem T hTν
    · exact (Z.1.eq_of_same_members T ν same).symm ▸ wide.cardinal_mem
  refine ⟨r, H, d, j, Y, S, Ybg, Sbg, B₀, B₁,
    rX, rE, row, gX, fullCut, topCut, ultra, newSource, hn,
    ultra', hn', image, image', sameImage, sameEdges, sameRelation, ?_⟩
  intro n a T hn ha hT
  exact measure n a T hn ha (cutClosed T hT)

/-- Claim 5.4 的主动极限顶后继：先构造实际扩展步，再读取完成截取超幂
    与主动超幂的共同像层。输出不包含扩展树已正常或可迭代的额外假设。 -/
theoremₛ js_least_witness_limit_active_top_successor_l
    {ω κ ν L K K' J J' Eseq α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ G c owner d b j p
      ξ k T Q Gtree E β U Q' G' : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d Eseq α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (activePred : Momega_active_predicate_d X Eseq Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d Eseq)
    (initial : Ea_agree_d ω ν X X')
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d Z ω κ L X R Ftop)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (cutG : Momega_support_cut_d ω ν Ftop G)
    (limitMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X' R')
    (application : Js_least_witness_limit_active_top_application_d Z (kp_pair_l (ZF.modelsKP Z))
      ω κ ν G owner d b j p)
    (extension : It_extension_d α ξ k T Q Gtree E β U Q' G' E)
    (moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (fresh : ∀ x, ¬ Rd_entry_d ξ x E)
    (pred : It_pred_d U k α)
    (limitRow : Rd_entry_d k d Q')
    (limitModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X' R')
    (sourceRow : Rd_entry_d ξ owner Q')
    (targetRow : Rd_entry_d α b Q')
    (edge : It_map_d G' k α j) :
    ∃ E' r H d₀ j₀ Y₀ S₀ Ybg Sbg B₀ B₁,
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E' ∧
      (∀ i x, Rd_entry_d i x E' ↔ Rd_entry_d i x E ∨ i = ξ ∧ x = p) ∧
      It_step_d Z ω U Q' G' E' ξ α ∧
      It_extension_d α ξ k T Q Gtree E β U Q' G' E' ∧
      Rd_entry_d k d Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X' R' ∧
      M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧ M.mem G X ∧
      Momega_support_cut_d ω ν H G ∧ Momega_support_cut_d ω ν Ftop G ∧
      It_active_d Z ω owner d b j p ∧ It_payload_d p κ ν G ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c d₀ j₀ ∧ It_source_d Z ω d₀ ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y₀ S₀ ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G d b j ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b Ybg Sbg ∧
      Rd_entry_d ν B₀ j₀ ∧ Rd_entry_d ν B₁ j ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j₀ ↔ Rd_entry_d x y j)) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S₀ ↔ Rd_entry_d x y Sbg)) ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨E', movedFunction, read, step, extended, preservedRow, preservedModel⟩ :=
    js_least_witness_limit_active_top_step_l Z application extension moveFunction fresh
      pred limitRow limitModel sourceRow targetRow edge
  obtain_dep ⟨r, H, d₀, j₀, Y₀, S₀, Ybg, Sbg, B₀, B₁,
      rX, rE, row, gX, fullCut, topCut, ultra₀, newSource, hn₀,
      ultraActual, hnActual, image₀, image₁, sameImage, sameEdges, sameRelation,
      measureThrough⟩ :=
    js_least_witness_limit_active_top_agreement_l Z oa lev source source' wide wide'
      shiftMap top family topCoherent activePred ne zeroX oneX oL oν κν νL νl
      activeAt indexed initial successor comparison hm cutG limitMem application
  exact ⟨E', r, H, d₀, j₀, Y₀, S₀, Ybg, Sbg, B₀, B₁,
    movedFunction, read, step, extended, preservedRow, preservedModel,
    rX, rE, row, gX, fullCut, topCut, application.active, application.payload,
    ultra₀, newSource, hn₀, ultraActual, hnActual, image₀, image₁,
    sameImage, sameEdges, sameRelation, measureThrough⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
