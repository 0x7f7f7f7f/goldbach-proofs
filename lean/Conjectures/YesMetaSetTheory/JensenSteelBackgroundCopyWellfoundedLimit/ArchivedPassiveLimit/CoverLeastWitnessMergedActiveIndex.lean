import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.CoverLeastWitnessActiveIndexAgreement
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence

/-! # Claim 5.4：从合并主动索引行恢复阈值短扩张子

原 terminal 序列的索引行给出 Jensen 索引；完成行在严格支撑上的规范截取
给出实际短图。共同严格极限秩段把两源在支撑处的有限幂一致性强合成为
`Ea_agree_d`，随后由真实超幂读取共同像层。阈值以下的图一致与后继截口
内的主动测度一致保持为两个不同结论。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- terminal 序列的索引证书与同一实际行唯一确定 Jensen 索引为序数。 -/
theoremₛ js_least_witness_indexed_active_row_ordinal_l
    {E r l κ H : M.Domain}
    (indexed : Je_seq_indexed_d E) (rE : M.mem r E)
    (row : Rd_triple_d r l κ H) : M.IsOrdinal l := by
  obtain_dep ⟨i, x, y, oi, row'⟩ := indexed r rE
  exact (row.unique_l row').1.symm ▸ oi

/-- 两源共享严格极限秩段时，支撑处的有限幂一致性由共同秩段推出。 -/
theoremₛ js_least_witness_common_rank_finite_agreement_l
    {ω ν K K' X X' R R' α V : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K' X' R')
    (hV : M.mem V X) (rank : Vr_d X α V)
    (hV' : M.mem V X') (rank' : Vr_d X' α V)
    (hα : M.IsLimitOrdinal α) (hν : M.mem ν V) :
    Ea_agree_d ω ν X X' := by
  intro n D A hn hD hA
  exact ((source.rank_agree_l Z hV rank hα hν) n D A hn hD hA).symm.trans
    ((source'.rank_agree_l Z hV' rank' hα hν) n D A hn hD hA)

/-- 从原 terminal 的索引主动行恢复完成行的规范短图。返回的截取同时保持
    原完成图与顶图的精确有限支撑方程，不另行接受短图或其截取证书。 -/
theoremₛ js_least_witness_merged_active_index_cut_l
    {ω κ ν L K R E α X Yshift shift zero one A l Ftop TopSpace : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (κν : M.mem κ ν) (νL : M.mem ν L) (νX : M.mem ν X)
    (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E) :
    ∃ r H G, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G', Momega_support_cut_d ω ν Ftop G' → G = G') ∧
      Em_source_d ω κ ν X G ∧
      Momega_active_measure_d ω X A one ν G := by
  obtain_dep ⟨r, H, rX, rE, row, seed⟩ := activeAt
  have ol : M.IsOrdinal l :=
    js_least_witness_indexed_active_row_ordinal_l indexed rE row
  obtain_dep ⟨G, _, _, gX, topCut, fullCut, unique, _, _, _, _, _, measure, _⟩ :=
    sharp4MOmega_active_completed_cut_l Z oa lev source shiftMap top family active ne
      zeroX oneX oL κν νL νX rX rE row ol νl seed
  have shortFamily : Em_source_d ω κ ν X G :=
    Momega_support_cut_d.source_family_l Z family (oL.transitive ν νL) topCut
  exact ⟨r, H, G, rX, rE, row, gX, fullCut, topCut, (fun _ _ => fullCut.entry_l), (fun _ _ => topCut.entry_l),
    unique, shortFamily, measure⟩

/-- 合并索引行、规范短图与共同秩段，在两个真实 terminal 超幂上恢复共同像。
    这里 `shift` 只用于构造顶截；`j` 与 `j'` 是两条 terminal iteration 映射。 -/
theoremₛ js_least_witness_merged_active_index_agreement_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (successor : M.SuccessorOf θ ν) :
    ∃ r H G, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G', Momega_support_cut_d ω ν Ftop G' → G = G') ∧
      Em_source_d ω κ ν X G ∧
      Ea_agree_d ω κ X X' ∧
      Momega_active_measure_d ω X A one ν G ∧
      ∀ (c c' d d' Y S Ybg Sbg j j' B₀ B₁ : M.Domain),
        Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R' →
        Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S → Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Ybg Sbg →
        It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c d j → It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c' d' j' →
        Rd_entry_d ν B₀ j → Rd_entry_d ν B₁ j' →
        B₀ = B₁ ∧
          (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
          (∀ x y, M.mem x B₀ → M.mem y B₀ →
            (Rd_entry_d x y S ↔ Rd_entry_d x y Sbg)) ∧
          ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
            ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
              (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨r, H, G, rX, rE, row, gX, fullCut, topCut, _, _, unique, shortFamily, measure⟩ :=
    js_least_witness_merged_active_index_cut_l Z oa lev source shiftMap top family active
      ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
  obtain_dep ⟨V, β, hVX, hVX', rank, rank', hβ, hν⟩ := commonRank
  have initial : Ea_agree_d ω ν X X' :=
    js_least_witness_common_rank_finite_agreement_l Z wide wide' hVX rank hVX' rank' hβ hν
  have belowκ : Ea_agree_d ω κ X X' :=
    initial.mono_l Z (oν.transitive κ κν)
  have cutClosed : M.MemberSubset θ X := by
    intro T hT
    rcases (successor T).mp hT with hTν | same
    · exact source.transitive ν wide.cardinal_mem T hTν
    · exact (Z.1.eq_of_same_members T ν same).symm ▸ wide.cardinal_mem
  refine ⟨r, H, G, rX, rE, row, gX, fullCut, topCut, (fun _ _ => fullCut.entry_l), (fun _ _ => topCut.entry_l),
    unique, shortFamily, belowκ, measure, ?_⟩
  intro c c' d d' Y S Ybg Sbg j j' B₀ B₁ hm hm' hn hn' ultra ultra' image image'
  obtain ⟨sameImage, sameEdges, sameRelation⟩ :=
    js_least_witness_active_index_initial_segment_ultrapower_l Z source source' wide wide'
      shortFamily initial oν κν hm hm' hn hn' ultra ultra' image image'
  refine ⟨sameImage, sameEdges, sameRelation, ?_⟩
  intro n a T hn ha hT
  exact measure n a T hn ha (cutClosed T hT)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
