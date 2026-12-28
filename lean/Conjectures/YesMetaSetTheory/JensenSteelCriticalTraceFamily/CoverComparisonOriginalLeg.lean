import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.CoverComparisonFirstArrow
import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonComponent
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 原比较树上的实际活动腿

Jensen–Steel 5.6。对首个非根节点的原活动操作，读取原拥有者、实际
良基超幂和同一条尾图。所属测度族的有限幂来自该扩张子本身。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 当首个原后继具有扩张子载荷时，同一原后继给出实际超幂，原表中的
    两张映射复合为指定终点映射。原所属和有限幂一致性保留在结论中。 -/
theoremₛ Js_cover_branch_start_d.active_leg_l
    {ω a β T Q G E A Degrees N L D r t j s i p e g κ ℓ F c X R d Y S : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e g)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (step : It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l V) ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (rootRow : Rd_entry_d r c Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (tipRow : Rd_entry_d t d Q) (tipModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (terminal : It_map_d G r t j) (payload : It_payload_d p κ ℓ F) :
    ∃ O, M.TransitiveSet O ∧ M.mem F O ∧ Ea_agree_d ω κ O X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F ∧ M.IsOrdinal κ ∧
      ∃ K, Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R ∧ Js_cover_measure_leg_d V ω κ X c Y d j ℓ F g := by
  obtain_dep ⟨k, o, c₀, b, f, p₀, pred, ownerRow, parentRow, middleRow, arrow, operation, stepKind⟩ := step
  have samePred := pred.unique_l (ZFC.models_zf_l V) tree.order start.predecessor start.node
  subst k
  have sameParent := tree.models.2 r c₀ c parentRow rootRow
  have sameOperation := tree.moves.2 i p₀ p operation start.operation
  subst c₀ p₀
  have sameArrow : f = e := by
    obtain_dep ⟨u, uv, uf⟩ := arrow
    obtain_dep ⟨v, vu, ve⟩ := start.first_map
    exact tree.maps.2 u f e uf (kpair_unique_l M (ZFC.models_zf_l V).1 vu uv ▸ ve)
  subst f
  have active : It_active_d (ZFC.models_zf_l V) ω o c b e p := by
    rcases stepKind with ⟨empty, _, _, _⟩ | active
    · obtain_dep ⟨_, pair, _⟩ := payload
      obtain_dep ⟨q, _, _, _, read⟩ := pair
      exact (empty q ((read q).mpr (Or.inl rfl))).elim
    · exact active
  obtain_dep ⟨O, R₀, _, ownerModel, owner⟩ :=
    (sources i o ownerRow).mem_l (ZFC.models_zf_l V) (literal i o ownerRow)
  obtain_dep ⟨X₀, R₁, _, rootModel', parent⟩ :=
    (sources r c rootRow).mem_l (ZFC.models_zf_l V) (literal r c rootRow)
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootModel'.1 rootModel.1
  subst X₀ R₁
  obtain_dep ⟨Y₀, S₀, middle, middleTrans⟩ := literal s b middleRow
  obtain_dep ⟨loc, agree, ultra⟩ :=
    active.read_l (ZFC.models_zf_l V) owner parent ownerModel rootModel middle middleTrans payload
  have ord := loc.ordinals_l (ZF.modelsKP (ZFC.models_zf_l V)) owner.transitive owner.code
  obtain_dep ⟨_, κO, _, owned, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l κO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l V) owner.omega owner.transitive ownerModel owner.theory κO ord.1)
  obtain_dep ⟨K, source⟩ := agree.subset_l.alphabet_l (ZFC.models_zf_l V) ownerκ parent ord.1
  have reverse : Ea_agree_d ω κ X O := fun n D B hn space sub => (agree n D B hn space sub).symm
  have powers := js_phalanx_owner_finite_powers_l (ZFC.models_zf_l V) owner loc
  have family := (loc.measures_l (ZFC.models_zf_l V) owner.omega (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code ownerκ.theory powers).transfer_l agree
  have coherent := (loc.coherent_l (ZFC.models_zf_l V) (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code).transfer_l (ZFC.models_zf_l V) agree
  have atoms := loc.atoms_l (ZFC.models_zf_l V) (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code
  have normal := (loc.normal_l (ZFC.models_zf_l V) (ownerκ.read_source_l (ZFC.models_zf_l V)) ownerκ.code).transfer_l (ZFC.models_zf_l V) ownerκ source reverse.subset_l
  have graph := (loc.function_l (ZFC.models_zf_l V) owner.transitive (owner.algebra_l (ZF.modelsKP (ZFC.models_zf_l V))).pair owner.code).1
  have first := ultra.elementary_l (ZFC.models_zf_l V) rootModel.1 middle.1
  have tail := maps.typed s t g b Y₀ S₀ d Y S start.tail_map middleRow tipRow middle.1 tipModel.1
  have last := maps.typed r t j c X R d Y S terminal rootRow tipRow rootModel.1 tipModel.1
  have commute := maps.commute r s t e g j start.first_map start.tail_map terminal
  have composition : It_comp_d e g j := by
    refine ⟨last.1.1.1.1, fun x z => ⟨?_, fun ⟨y, xy, yz⟩ => commute x y z xy yz⟩⟩
    intro xz
    obtain_dep ⟨y, hy, xy⟩ := first.1.1.2.2 x (last.1.1.input_mem_of_pairMember xz)
    obtain_dep ⟨z', _, yz⟩ := tail.1.1.2.2 y hy
    have same := last.1.1.1.2 x z' z (commute x y z' xy yz) xz
    exact ⟨y, xy, same ▸ yz⟩
  exact ⟨O, owner.transitive, owned, agree, graph, ord.1, K, source, b, Y₀, S₀, e, ord.2,
    family, coherent, atoms, normal, middle, ultra, tail, composition⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
