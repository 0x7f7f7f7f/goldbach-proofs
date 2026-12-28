import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverCountableTestRootCofinalityBridge
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeFixedSpace
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix

/-! # Phalanx 前缀中的反射序数界

前缀保留施加腿在有限函数空间上的逐点固定性。对桥接回拉得到的原序数，
由临界点直接给出逐点固定性。单值性把回拉的像识别为原序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原序数不超过临界点时，逐点回拉给出反射序数的上界。若反射序数
确为原序数在同一张图下的像，二者相等，且原序数严格低于临界点。 -/
theoremₛ js_cover_mutual_induction_prefix_glue_l
    {a α T Q G E Applied Degrees N L Dtree β
      ω N₀ V₀ π Lc K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ Gc Hr η ν η' Wbar
      κ κ' K₀ K₁ C C' R R' c c' n Dspace : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L Dtree)
    (hβ : M.mem β α) (ha : M.mem a β)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (ηWbar : M.mem η Wbar)
    (bridge : Js_countable_test_root_cofinality_bridge_d Z
      ω N₀ V₀ π Lc K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ Gc Hr η ν η' Wbar
      (tbar := tbar) (abar := abar) (ηWbar := ηWbar))
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (nw : M.mem n ω)
    (space : Ep_space_d κ n Dspace)
    (η_to_critical : M.MemberSubset η κ) :
    ∃ U Q' G' E' Applied' Degrees' N' L' D',
      Js_phalanx_tables_d Z a β U Q' G' E' Applied' Degrees' N' L' D' ∧
      Js_phalanx_restriction_d β T Q G E Applied Degrees N L Dtree
        U Q' G' E' Applied' Degrees' N' L' D' ∧
      (∀ x, M.mem x Dspace → Rd_entry_d x x π) ∧
      (∀ y, M.mem y η' → ∃ x, M.mem x η ∧ Rd_entry_d x x π ∧ M.mem y x) ∧
      M.MemberSubset η' η ∧
      (Rd_entry_d η η' π → η' = η ∧ M.mem η κ) := by
  obtain_dep ⟨U, Q', G', E', Applied', Degrees', N', L', D', prefixTree, restriction⟩ :=
    tree.prefix_l Z hβ ha
  have fixed := js_cover_positive_degree_space_fixed_l Z source target mc mc' root critical nw space
  have ordinalFixed x (hx : M.mem x η) : Rd_entry_d x x π :=
    critical.fixed x (η_to_critical x hx)
  have pulledBack y (hy : M.mem y η') :
      ∃ x, M.mem x η ∧ Rd_entry_d x x π ∧ M.mem y x := by
    obtain ⟨x, z, hx, xz, yz⟩ := bridge.reflected_pointwise y hy
    have xx := ordinalFixed x hx
    have same := root.1.1.1.2 x z x xz xx
    exact ⟨x, hx, xx, same ▸ yz⟩
  obtain ⟨sourceSeq, _, sourceCofinal, _⟩ := bridge.reflected_sequences
  have oη : M.IsOrdinal η := sourceCofinal.isLimitOrdinal.1
  have bound : M.MemberSubset η' η := by
    intro y hy
    obtain ⟨x, hx, _, hyx⟩ := pulledBack y hy
    exact oη.transitive x hx y hyx
  refine ⟨U, Q', G', E', Applied', Degrees', N', L', D', prefixTree, restriction,
    fixed, pulledBack, bound, ?_⟩
  intro image
  have same : η' = η := Z.1.eq_of_same_members η' η fun x =>
    ⟨bound x, fun hx => (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mc mc' root (ordinalFixed x hx) image).mp hx⟩
  refine ⟨same, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oη critical.ordinal with eq | lt | gt
  · have ηFixed : Rd_entry_d η η π := same ▸ image
    have κFixed : Rd_entry_d κ κ π := eq ▸ ηFixed
    exact (critical.moved (root.1.1.1.2 κ κ κ' κFixed critical.image)).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (η_to_critical κ gt)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
