import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalCommonPower
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSharedLayer
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix

/-! # 弱覆盖末端比较的截点层

从原序列的三元组读取被动迹。若比较侧的新图把内部后继压小，
在首个保留的扩张子索引层内用可接受性把该图送回原 weasel。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 已编号原谓词的低索引一致性决定三侧高度 `lam` 的同一个层。
    集合预鼠或终端载体的高度允许恰好等于 `lam`。 -/
theoremₛ js_cover_terminal_layer_from_rows_l
    {ω κ K W R S Y E F G μ ν η lam : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (next : Js_internal_cardinal_successor_d Z W κ lam)
    (lim : M.IsLimitOrdinal lam)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W)
    (oν : M.IsOrdinal ν) (levelS : Ja_value_d F ν S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y)
    (ordS : M.MemberSubset lam S) (ordY : M.MemberSubset lam Y)
    (rowsW : Je_seq_indexed_d E) (rowsS : Je_seq_indexed_d F) (rowsY : Je_seq_indexed_d G)
    (lowS : ∀ i x y p, M.mem i lam → Rd_triple_d p i x y → (M.mem p E ↔ M.mem p F))
    (lowY : ∀ i x y p, M.mem i lam → Rd_triple_d p i x y → (M.mem p E ↔ M.mem p G)) :
    ∃ τ B D, M.mem τ μ ∧ M.MemberSubset τ ν ∧ M.MemberSubset τ η ∧
      Ja_value_d E τ B ∧ Ja_value_d F τ B ∧ Ja_value_d G τ B ∧ Ra_height_d lam B ∧
      Ra_cut_d E B D ∧ Ra_cut_d F B D ∧ Ra_cut_d G B D := by
  have lamW := (js_phalanx_internal_successor_numbering_l Z root next).2.2.1
  obtain_dep ⟨τ, B, τW, _, sharedW, height⟩ :=
    ja_en_prefix_layer_l Z root.omega oμ levelW lim lamW
  have oτ := oμ.mem τW
  obtain_dep ⟨_, D, _, _, _, cutW, cutS, _, sharedS⟩ :=
    stacking_shared_passive_prefix_l Z oτ sharedW height (fun _ h => h) rowsW rowsS lowS
  obtain_dep ⟨_, D', _, _, _, cutW', cutY, _, sharedY⟩ :=
    stacking_shared_passive_prefix_l Z oτ sharedW height (fun _ h => h) rowsW rowsY lowY
  have same := ra_cut_unique_l Z.1 cutW' cutW
  have τS := ja_index_le_of_ordinals_l Z root.omega oτ oν sharedS levelS
    (fun x hx ox => ordS x ((height x).mpr ⟨hx, ox⟩))
  have τY := ja_index_le_of_ordinals_l Z root.omega oτ oη sharedY levelY
    (fun x hx ox => ordY x ((height x).mpr ⟨hx, ox⟩))
  exact ⟨τ, B, D, τW, τS, τY, sharedW, sharedS, sharedY, height, cutW, cutS, same ▸ cutY⟩

/-- 对角论证的目标端大小界。若首个保留的长度等于原后继，直接读取
    该长度的基数性。若严格大于原后继，把整个假定单射降入共同初段，
    再用原 weasel 的后继基数性排除它。 -/
theoremₛ js_cover_terminal_no_shrink_at_index_l
    {ω κ K W R Y E G μ η lam ell : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (next : Js_internal_cardinal_successor_d Z W κ lam)
    (limLam : M.IsLimitOrdinal lam)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (limEll : M.IsLimitOrdinal ell) (ellW : M.MemberSubset ell W) (ellY : M.mem ell Y)
    (order : lam = ell ∨ M.mem lam ell)
    (rowsW : Je_seq_indexed_d E) (rowsY : Je_seq_indexed_d G)
    (low : ∀ i x y p, M.mem i ell → Rd_triple_d p i x y → (M.mem p E ↔ M.mem p G))
    (cardinal : ∀ a f, M.mem a ell → M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ell a) :
    ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f lam κ := by
  obtain_dep ⟨oLam, κLam, lamW, cardW, _⟩ := js_phalanx_internal_successor_numbering_l Z root next
  rcases order with eq | lt
  · subst ell
    exact fun f hf => cardinal κ f κLam hf
  · obtain_dep ⟨τ, C, τY, _, upper, height⟩ :=
      ja_en_prefix_layer_l Z root.omega oη levelY limEll ellY
    have oτ := oη.mem τY
    obtain_dep ⟨_, _, _, _, _, _, _, _, upperW⟩ :=
      stacking_shared_passive_prefix_l Z oτ upper height (fun _ h => h) rowsY rowsW
        (fun i x y p hi row => (low i x y p hi row).symm)
    have τW := ja_index_le_of_ordinals_l Z root.omega oτ oμ upperW levelW
      (fun x hx ox => ellW x ((height x).mpr ⟨hx, ox⟩))
    have CW := ja_value_mono_l (ZF.models_kpi_l Z) τW upperW levelW
    obtain_dep ⟨b, B, bτ, _, lower, heightLam, descend⟩ :=
      js_phalanx_shared_layer_subsets_l Z root.omega oη levelY accY τY upper height ellY limLam lt
        (fun f hf => cardinal lam f lt hf)
    have closed := (ja_value_closed_l (ZF.models_kpi_l Z) (oτ.mem bτ) lower).1
    intro f hf inj
    have graph : M.MemberSubset f B := by
      intro p hp
      obtain_dep ⟨x, y, tag⟩ := inj.1.1.1 p hp
      have entry : Rd_entry_d x y f := ⟨p, tag, hp⟩
      have xB := ((heightLam x).mp (inj.1.input_mem_of_pairMember entry)).1
      have yLam := oLam.transitive κ κLam y (inj.1.output_mem_of_pairMember entry)
      have yB := ((heightLam y).mp yLam).1
      exact closed .opair x y x xB yB xB p (rd_opair_value_l Z.1 tag)
    exact js_phalanx_no_small_injection_l Z root oLam lamW cardW κ κLam f (CW f (descend f hf graph)) inj

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
