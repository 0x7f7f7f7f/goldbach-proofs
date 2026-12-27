import Conjectures.YesMetaSetTheory.JensenSteelComparisonExcludesOldRoot.CoverComparisonOriginalLeg
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.CoveringTerminalWeaselFactor

/-! # 在原比较的首个活动步上施加短扩张子

Jensen–Steel 定理 3.1 的 weasel 末端。参数与覆盖基数从同一原后继的
实际载体读取。短因子使用原活动步所指定的拥有者、扩张子与施加源。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ Js_cover_branch_start_d.weasel_factor_l
    {ω a β T Q G E A Degrees N L D r t s i p e g κ ℓ F c X R b Y S μ z : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e g)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A Degrees N L D)
    (step : It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l V) ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (rootRow : Rd_entry_d r c Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (firstRow : Rd_entry_d s b Q) (firstModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b Y S)
    (payload : It_payload_d p κ ℓ F)
    (oμ : M.IsOrdinal μ) (μY : M.mem μ Y) (zY : M.mem z Y) :
    Js_cover_weasel_factor_d (ZFC.models_zf_l V) ω κ ℓ X c Y b F μ z := by
  obtain_dep ⟨k, o, c₀, b₀, f, p₀, pred, ownerRow, parentRow, middleRow, arrow, operation, kind⟩ := step
  have samePred := pred.unique_l (ZFC.models_zf_l V) tree.order start.predecessor start.node
  subst k
  have sameParent := tree.models.2 r c₀ c parentRow rootRow
  have sameMiddle := tree.models.2 s b₀ b middleRow firstRow
  have sameOperation := tree.moves.2 i p₀ p operation start.operation
  subst c₀ b₀ p₀
  have sameArrow : f = e := by
    obtain_dep ⟨u, uv, uf⟩ := arrow
    obtain_dep ⟨v, vu, ve⟩ := start.first_map
    exact tree.maps.2 u f e uf (kpair_unique_l M (ZFC.models_zf_l V).1 vu uv ▸ ve)
  subst f
  have active : It_active_d (ZFC.models_zf_l V) ω o c b e p := by
    rcases kind with ⟨empty, _, _, _⟩ | active
    · obtain_dep ⟨_, pair, _⟩ := payload
      obtain_dep ⟨q, _, _, _, read⟩ := pair
      exact (empty q ((read q).mpr (Or.inl rfl))).elim
    · exact active
  obtain_dep ⟨O, R₀, _, ownerModel, owner⟩ := (sources i o ownerRow).mem_l (ZFC.models_zf_l V) (literal i o ownerRow)
  obtain_dep ⟨X', R₁, _, rootModel', parent⟩ := (sources r c rootRow).mem_l (ZFC.models_zf_l V) (literal r c rootRow)
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootModel'.1 rootModel.1
  subst X' R₁
  obtain_dep ⟨Y', S', middle, trans⟩ := literal s b firstRow
  obtain ⟨sameY, sameS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) middle.1 firstModel.1
  subst Y' S'
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l (ZFC.models_zf_l V) owner parent ownerModel rootModel firstModel trans payload
  have ord := loc.ordinals_l (ZF.modelsKP (ZFC.models_zf_l V)) owner.transitive owner.code
  obtain_dep ⟨_, κO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l κO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l V) owner.omega owner.transitive ownerModel owner.theory κO ord.1)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l (ZFC.models_zf_l V) ownerκ parent ord.1
  have reverse : Ea_agree_d ω κ X O :=
    fun n D B hn space sub => (agree n D B hn space sub).symm
  have powers := js_phalanx_owner_finite_powers_l (ZFC.models_zf_l V) owner loc
  have family := (loc.measures_l (ZFC.models_zf_l V) owner.omega (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code ownerκ.theory powers).transfer_l agree
  have coherent := (loc.coherent_l (ZFC.models_zf_l V) (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code).transfer_l (ZFC.models_zf_l V) agree
  have atoms := loc.atoms_l (ZFC.models_zf_l V) (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code
  have normal := (loc.normal_l (ZFC.models_zf_l V) (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code).transfer_l (ZFC.models_zf_l V) ownerκ source reverse.subset_l
  have graph := (loc.function_l (ZFC.models_zf_l V) owner.transitive (owner.algebra_l (ZF.modelsKP (ZFC.models_zf_l V))).pair owner.code).1
  exact js_cover_weasel_parameter_factor_l (ZFC.models_zf_l V) source family coherent atoms normal ord.1 ord.2 oμ
    graph rootModel firstModel ultra μY zY

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
