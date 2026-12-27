import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxExchange
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxRootRows
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor

/-! # 特殊 phalanx 的普通超幂复制

Jensen–Steel 5.16 与 MSS 2.4.6、3.17 的早根分支。固定实际原树边，
用同一反射图确定复制的临界点和首个上交换界，再把同一次实际超幂
加入稀疏树表。这里的源具有普通超幂复制定理所需的闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 指定早根的同一次复制构造实际后继、施加行及交换方块。
    临界坐标从两条复制图在原交换界以下与反射图的一致性推出。 -/
theoremₛ js_cover_copy_root_successor_l
    {α α' s₀ t₀ C E₀ N₀ Q₀ H A B U₀ P₀ V₀ R₀ r
      ω κ κ' lam ell ell' F F' KX KY KN KN' X R Y S N T N' T' P W c c' b b' q π σ j₀ V
      i s β a Tlow Qlow Glow Elow Alow Klow Dlow p degree
      Tup Qup Gup Eup Aup Kup Nup Lup Dup : M.Domain}
    (cuts : Js_cover_cut_tables_d (ZFC.models_zf_l ZC) α s₀ t₀ C E₀ N₀ Q₀ H A B)
    (cards : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) C α')
    (tU : M.TransitiveSet U₀) (tV : M.TransitiveSet V₀)
    (reflection : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U₀ P₀ V₀ R₀ r)
    (βα : M.mem β α) (card : Rd_entry_d β κ C) (reflected : Rd_entry_d κ κ' r)
    (lamRow : Rd_entry_d β lam A) (limit : M.IsLimitOrdinal lam) (inSource : M.MemberSubset lam U₀)
    (old : Js_phalanx_applied_step_d Tlow Qlow Elow Alow Klow Dlow i s β b c c q p κ ell F degree)
    (oldMaps : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Glow) (oldArrow : It_map_d Glow β s j₀)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s Tup Qup Gup Eup Aup Kup Nup Lup Dup)
    (βa : M.mem β a) (ownerRow : Rd_entry_d i b' Qup) (appliedRow : Rd_entry_d β c' Qup)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KX X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KN' N' T')
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ' Y N') (inside : M.MemberSubset N' Y)
    (branches : Sc_branch_d ω Y) (hierarchy : Sc_hierarchy_d Y) (powers : Sc_power_d Y)
    (cover : Sc_cover_d Y) (small : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ownerBranches : Sc_branch_d ω N') (ownerPowers : Sc_power_d N') (ownerCover : Sc_cover_d N')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c' Y S) (hπ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c c' X Y π)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' N' T') (hσ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b b' N N' σ)
    (rootAgreement : ∀ x y, M.mem x lam → Rd_entry_d x y r → Rd_entry_d x y π)
    (ownerAgreement : ∀ x y, M.mem x lam → Rd_entry_d x y r → Rd_entry_d x y σ)
    (len : Rd_entry_d ell ell' σ) (extender : Rd_entry_d F F' σ)
    (maps : Ea_maps_d ω κ X π σ) (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω N T κ ell F)
    (ellLimit : M.IsLimitOrdinal ell) (level : Er_level_d N ell V)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W) (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j₀) :
    ∃ U L P' W' q' j' k p' v Tnew Qnew Gnew Enew Anew Knew,
      Js_cover_exchange_table_d (ZFC.models_zf_l ZC) α A r U ∧ Rd_entry_d β L U ∧ M.mem κ' L ∧
      (∀ γ L', M.mem γ β → Rd_entry_d γ L' U → M.MemberSubset L' κ') ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q' P' W' ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' ell' F' c' q' j' ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω q q' P P' k ∧
      (∀ f, It_map_d Glow β s f → ∀ x x' y y',
        Rd_entry_d x x' π → Rd_entry_d x y f → Rd_entry_d x' y' j' → Rd_entry_d y y' k) ∧
      It_active_d (ZFC.models_zf_l ZC) ω b' c' q' j' p' ∧
      It_order_d v Tnew ∧ It_extension_d s i β Tup Qup Gup Eup v Tnew Qnew Gnew Enew ∧
      It_step_d (ZFC.models_zf_l ZC) ω Tnew Qnew Gnew Enew i s ∧ It_map_d Gnew β s j' ∧
      Js_phalanx_applied_step_d Tnew Qnew Enew Anew Knew Dup i s β b' c' c' q' p' κ' ell' F' degree ∧
      (∀ x y, M.mem x ell → Rd_entry_d x y σ → Rd_entry_d x y k) ∧ Rd_entry_d ell ell' k := by
  obtain_dep ⟨U, upper⟩ := cuts.reflected_exchange_l (ZFC.models_zf_l ZC) reflection tV
  obtain_dep ⟨κlam, L, upperRow, crossing, prior⟩ :=
    upper.first_root_l (ZFC.models_zf_l ZC) cuts cards source.omega tU tV reflection βα card reflected lamRow limit inSource
  have κπ := rootAgreement κ κ' κlam reflected
  have κσ := ownerAgreement κ κ' κlam reflected
  obtain_dep ⟨P', W', q', j', k, _, mt, copied, map, _, _, fixed, fixedLen, _, square, _⟩ :=
    ep_copy_successor_l ZC source target owner owner' agree agree' inside branches hierarchy powers
      cover small ownerBranches ownerPowers ownerCover mx my hπ κπ mn mn' hσ κσ len extender
      maps locality ellLimit level mdl ultra
  have ωσ := hσ.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega owner.transitive owner'.transitive mn mn' owner.omega_mem
  have loc' := locality.map_l (ZFC.models_zf_l ZC) source.omega mn.1 mn'.1 hσ ωσ κσ len extender
  obtain_dep ⟨B', B'N', pow⟩ := ownerPowers KN' owner'.finite.mem_l
  have reverse : Ea_agree_d ω κ' N' Y := fun n D C hn space sub => (agree' n D C hn space sub).symm
  have family := (loc'.measures_l (ZFC.models_zf_l ZC) owner'.omega (owner'.read_source_l (ZFC.models_zf_l ZC)) owner'.code owner'.theory
    (sf_finite_power_l (ZFC.models_zf_l ZC) owner'.omega owner'.transitive owner'.code owner'.theory
      (owner'.finite_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B'N' pow)).transfer_l reverse
  have coherent := (loc'.coherent_l (ZFC.models_zf_l ZC) (owner'.read_source_l (ZFC.models_zf_l ZC)) owner'.code).transfer_l (ZFC.models_zf_l ZC) reverse
  obtain_dep ⟨p', payload, active⟩ := copied.active_l (ZFC.models_zf_l ZC) (owner'.read_source_l (ZFC.models_zf_l ZC)) mn' owner'.theory
    target my loc' reverse family coherent
  obtain_dep ⟨v, Tnew, Qnew, Gnew, Enew, Anew, Knew, e, order, extension, _, _, _, _, _,
    _, readG, _, _, _, _, _, _, step, row⟩ :=
    tree.root_successor_rows_l (ZFC.models_zf_l ZC) (degree := degree) source.omega old.successor βa ownerRow appliedRow mt.1
      payload active
  have edge := (readG β s j').mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  refine ⟨U, L, P', W', q', j', k, p', v, Tnew, Qnew, Gnew, Enew, Anew, Knew,
    upper, upperRow, crossing, prior, mt, copied, map, ?_, active, order, extension, step, edge,
    row, fixed, fixedLen⟩
  intro f hf x x' y y' xx xy x'y'
  have same := js_phalanx_sparse_map_unique_l (ZFC.models_zf_l ZC) oldMaps hf oldArrow
  exact square x x' y y' xx (same ▸ xy) x'y'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
