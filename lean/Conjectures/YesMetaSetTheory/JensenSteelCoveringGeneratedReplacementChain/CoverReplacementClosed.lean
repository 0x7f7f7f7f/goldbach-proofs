import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementReverse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed

/-! # 有界 ω 闭所属源给出的替换商良基性

对原替换边构造一次覆盖所用的上方原商，使用所属源的有界 ω 闭性回收
所有下降链的共同代表。良基证明作用于本次反向复制所用的同一商。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 在上方所属模型提供有界 ω 闭性时，构造原有限替换链某条边的实际
    双侧超幂与移位。良基性来自原所属扩张子的共同纤维。 -/
theoremₛ Js_cover_replacement_run_d.closed_reverse_step_l
    {ω α B H β m n G C E C' E' i l b a p₀ p₁
      κ κ' L L' F F' K K' K₁ X R Y S c d χ U T U' T' u u' r D V : M.Domain}
    (run : Js_cover_replacement_run_d (ZFC.models_zf_l ZC) ω α B H β m n G)
    (pairs : ∀ s t b a, M.SuccessorOf t s → Rd_entry_d s b G → Rd_entry_d t a G →
      M.mem a b ∧ ∃ p γ J A p' γ' J' A',
        Rd_entry_d b p E ∧ It_payload_d p γ J A ∧ Rd_entry_d a γ C ∧
        Rd_entry_d b p' E' ∧ It_payload_d p' γ' J' A' ∧ Rd_entry_d a γ' C' ∧
        Rd_entry_d γ γ' r ∧ Rd_entry_d J J' r ∧ Rd_entry_d A A' r)
    (successor : M.SuccessorOf l i) (current : Rd_entry_d i b G) (next : Rd_entry_d l a G)
    (lowerMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E) (upperMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E')
    (owner : M.TransitiveSet U) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' K₁ U' T')
    (mu : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) u U T) (mu' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) u' U' T') (reflects : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω u u' U U' r)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U T) (ωU : M.mem ω U)
    (lowerRow : Rd_entry_d b p₀ E) (lowerPayload : It_payload_d p₀ κ L F)
    (upperRow : Rd_entry_d b p₁ E') (upperPayload : It_payload_d p₁ κ' L' F')
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S) (base : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X Y χ)
    (sectionAgreement : ∀ x y, M.mem x D → (Rd_entry_d x y χ ↔ Rd_entry_d x y r))
    (critSection : M.mem κ D)
    (tests : ∀ s A B, M.mem s ω → Ep_space_d κ s A → M.mem B X → M.MemberSubset B A → M.mem B D)
    (κt : M.TransitiveSet κ) (Lt : M.TransitiveSet L)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω κ' L' Y F')
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X F) (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' L' Y F')
    (atoms : Ea_atoms_d ω κ L F) (atoms' : Ea_atoms_d ω κ' L' F')
    (normal : En_source_d ω κ L X F) (normal' : En_source_d ω κ' L' Y F')
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U' T' κ' L' F')
    (closed : Sc_bounded_omega_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U' T') (agree : Ea_agree_d ω κ' Y U')
    (hV : M.mem V U') (powers : FilterZF.Source_d U' K₁ V) :
    M.mem a b ∧ Rd_entry_d a κ C ∧ Rd_entry_d a κ' C' ∧
    ∃ P P' Rₚ Rₚ' o o' j j' k h, Js_cover_replacement_factor_d (ZFC.models_zf_l ZC)
      ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h := by
  obtain_dep ⟨_, ab, card, card', _, _, _, _, _, _, _, _, _, _, _, system, limit, _, build⟩ :=
    run.reverse_step_l (ZFC.models_zf_l ZC) pairs successor current next lowerMoves upperMoves owner owner'.transitive
      mu mu' reflects theory ωU lowerRow lowerPayload upperRow upperPayload source target mx my base
      sectionAgreement critSection tests κt Lt family family' coherent coherent' atoms atoms' normal normal'
  have wfY : Wf_rel_d Y S := by
    intro A _ nonempty
    obtain_dep ⟨x, hx, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l ZC)) nonempty
    exact ⟨x, hx, fun y hy rel => least y hy (((my.2 y x).mp rel).2.2)⟩
  have wf := loc.closed_wf_l (ZFC.models_zf_l ZC) owner' closed (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC target.omega)
    agree hV powers system limit wfY
  exact ⟨ab, card, card', build wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
