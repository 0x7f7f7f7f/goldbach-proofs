import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalComparisonLayer
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_owner_root_terminal_prefix_fixed_l
    {ω W R X P Y S c a d f h g x : M.Domain}
    (hw : M.IsOmega ω) (tw : M.TransitiveSet W) (tx : M.TransitiveSet X)
    (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c a W X f) (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X Y h)
    (last : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y g)
    (compose : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z g)
    (ox : M.IsOrdinal x) (fixed : Rd_entry_d x x g) :
    Rd_entry_d x x f ∧ Rd_entry_d x x h := by
  obtain_dep ⟨y, hy, xy⟩ := first.1.1.2.2 x (last.1.1.input_mem_of_pairMember fixed)
  obtain_dep ⟨z, _, yz⟩ := tail.1.1.2.2 y hy
  have zx := last.1.1.1.2 x z x (compose x y z xy yz) fixed
  have xyOrd := first.ordinal_le_l Z hw tw tx root middle xy ox
  have oy := first.ordinal_l Z hw tw tx root middle xy ox
  have yxEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x h := zx ▸ yz
  have yxOrd := tail.ordinal_le_l Z hw tx ty middle target yxEntry oy
  have yx := Z.1.eq_of_same_members y x (fun q => ⟨yxOrd q, xyOrd q⟩)
  exact ⟨yx ▸ xy, yx ▸ yxEntry⟩

theoremₛ js_owner_root_tree_prefix_fixed_below_l
    {ω a T Q G D r η t c p d W R O P Y S f h g θ θ' μ : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (rootPrefix : It_map_d G r η f) (tail : It_map_d G η t h)
    (terminal : It_map_d G r t g)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R)
    (ownerRow : Rd_entry_d η p Q) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) p O P)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tw : M.TransitiveSet W) (to : M.TransitiveSet O) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g θ θ') (μθ : M.mem μ θ) :
    ∀ x, M.mem x μ → Rd_entry_d x x f := by
  intro x hx
  have xθ : M.mem x θ := critical.ordinal.transitive μ μθ x hx
  have first := maps.typed r η f c W R p O P rootPrefix rootRow ownerRow root.1 owner.1
  have tailTyped := maps.typed η t h p O P d Y S tail ownerRow tipRow owner.1 target.1
  have last := maps.typed r t g c W R d Y S terminal rootRow tipRow root.1 target.1
  exact (js_owner_root_terminal_prefix_fixed_l Z maps.omega tw to ty root owner target
    first tailTyped last (maps.commute r η t f h g rootPrefix tail terminal)
    (critical.ordinal.mem xθ) (critical.fixed x xθ)).1

theoremₛ js_owner_root_common_rank_agreement_l
    {ω μ K K' O P W R α V : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W R)
    (hVO : M.mem V O) (rankO : Vr_d O α V)
    (hVW : M.mem V W) (rankW : Vr_d W α V)
    (lim : M.IsLimitOrdinal α) (μV : M.mem μ V) :
    Ea_agree_d ω μ O W := by
  intro n D A hn hD hA
  exact ((owner.rank_agree_l Z hVO rankO lim μV)
      n D A hn hD hA).symm.trans
    ((root.rank_agree_l Z hVW rankW lim μV)
      n D A hn hD hA)

theoremₛ js_owner_root_subset_return_of_common_rank_l
    {ω μ K K' O P W R α V : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W R)
    (hVO : M.mem V O) (rankO : Vr_d O α V)
    (hVW : M.mem V W) (rankW : Vr_d W α V)
    (lim : M.IsLimitOrdinal α) (μV : M.mem μ V) :
    ∀ C, M.mem C O → M.MemberSubset C μ → M.mem C W := by
  have agree := js_owner_root_common_rank_agreement_l Z owner root hVO rankO hVW rankW lim μV
  intro C hC sub
  exact agree.subset_l.set_l Z owner root hC sub

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
