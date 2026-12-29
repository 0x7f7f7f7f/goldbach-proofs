import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreNonrootOriginalMeasure

/-! # 非根前驱的低索引一致性实例

Jensen–Steel 4.8 的后继步骤只读取原后继的原始活动边。该活动边给出所属模型
的短扩张子读出、拥有者到前驱的有限 `κ` 幂一致性以及前驱的 `κ` 源；反向
一致性再把同一个 `κ` 源送回拥有者。原拥有者分量因此给出前驱上的测度族和
坐标函数。交换索引的内部基数性给出前驱中 `κ⁺` 的界。晚节点自身的 Jensen
层和共同层仍是未解决的一步，见交付说明。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 完整前驱中的短双射把交换点的隶属关系编到临界点以下。将原关系码交给
    拥有者坍塌，恢复同一双射，违反交换点在拥有者中的基数性。
    与 `PhalanxExchangeBound` 中对应的私有引理逐字相同；原声明是私有的，
    故在此以新名字重新声明。 -/
private theoremₛ js_local_core_nonroot_no_short_exchange_bijection_l
    {ω κ K X V J P R cut a f : M.Domain}
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X V) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J P R)
    (back : Ea_subset_d ω κ X P) (oCut : M.IsOrdinal cut) (κcut : M.mem κ cut)
    (cardinal : ∀ b g, M.mem b cut → M.mem g P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g b cut)
    (short : a = κ ∨ M.mem a κ) (fX : M.mem f X) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a cut) : False := by
  have aP := short.elim (fun eq => eq.symm ▸ owner.cardinal_mem)
    (owner.transitive κ owner.cardinal_mem a)
  have aCut := short.elim (fun eq => eq.symm ▸ κcut) (oCut.transitive κ κcut a)
  have aκ : M.MemberSubset a κ := short.elim (fun eq x hx => eq ▸ hx) ((oCut.mem κcut).transitive a)
  obtain_dep ⟨W, hW, bound, iso⟩ := ep_transitive_code_l Z parent oCut.transitive fX bij
  have fP := (back.collapse_l Z parent owner aP
    ((owner.cardinal_small_l (ZF.modelsKP Z)).mono_l aκ) hW (fun p hp => by
      obtain_dep ⟨x, hx, y, hy, pair⟩ := bound p hp
      exact ⟨x, aκ x hx, y, aκ y hy, pair⟩) iso).2
  exact cardinal a f aCut fP bij

/-- 原后继的实际活动边给出低索引一致性。原操作不改写前驱，故 `b₀ = b`；
    活动边给出拥有者的短扩张子读出、拥有者到前驱的有限 `κ` 幂一致性和前驱
    的 `κ` 源。反向一致性沿 `κ` 的序数性把同一 `κ` 源送回拥有者。 -/
theoremₛ js_local_core_nonroot_original_move_agreement_l
    {ω T Q G E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      O R P V Kowner Kparent : M.Domain}
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (nondrop : ¬ M.mem s D)
    (actualArrow : b₀ = b → ¬ M.mem s D →
      ∃ j, It_map_d G k s j ∧ It_active_d Z ω c b₀ d j p)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c O R) (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P V)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner O R)
    (parentSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kparent P V) :
    It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ ℓ F ∧ Ea_agree_d ω κ O P ∧ Ea_subset_d ω κ P O ∧
      ∃ K₀ K₁, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ P V ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ O R := by
  have same : b₀ = b := by
    apply Classical.byContradiction
    intro different
    exact nondrop (step.drop_iff.mpr different)
  obtain_dep ⟨j, _, actualStep⟩ := actualArrow same nondrop
  have active : It_active_d Z ω c b d j p := same ▸ actualStep
  obtain_dep ⟨loc, agree, K₀, _, _, _, _, _, _, _, _, _, _, source, _⟩ :=
    active.system_l Z ownerSource parentSource owner predecessor step.payload
  have ord := loc.ordinals_l (ZF.modelsKP Z) ownerTrans ⟨c, owner⟩
  have reverse : Ea_agree_d ω κ P O := fun n D A hn space sub => (agree n D A hn space sub).symm
  obtain_dep ⟨K₁, ownerκ⟩ := reverse.subset_l.alphabet_l Z source ownerSource ord.1
  exact_pack ⟨loc, agree, reverse.subset_l, K₀, K₁, source, ownerκ⟩

/-- 原拥有者分量给出前驱上的测度族与坐标函数。相对幂集和坐标函数沿拥有者
    到前驱的有限 `κ` 幂一致性搬回，测度族的同一推前测度随族一起转移。
    这两项正是 `js_phalanx_owner_measure_return_l` 中由一致性供给的
    `familyX` 与 `fX`。 -/
theoremₛ js_local_core_nonroot_owner_measure_coordinates_l
    {ω κ ℓ F H U O R P W K K₀ K₁ : M.Domain}
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (ownerκ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ O R)
    (earlyκ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ P W)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ ℓ F)
    (agree : Ea_agree_d ω κ O P)
    (ownerMeasure : Js_owner_measure_d Z ω O κ ℓ F H U) :
    Em_source_d ω κ ℓ P F ∧
      ∃ n z a D V f, M.mem n ω ∧ M.mem z n ∧ Fn0_d n ℓ a ∧ Rd_entry_d z κ a ∧
        Ep_space_d κ n D ∧ Rd_entry_d a V F ∧ M.mem f P ∧ Ep_coord_d κ D z f ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ ∧ Ed_push_d D κ V f U := by
  obtain_dep ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, hf, coord, bij, push⟩ :=
    ownerMeasure.2.2.1
  have ownerFamily := loc.measures_l Z ownerSource.omega (ownerκ.read_source_l Z) ownerκ.code
    ownerκ.theory (js_phalanx_owner_finite_powers_l Z ownerSource loc)
  have family := ownerFamily.transfer_l agree
  have fP := Ea_subset_d.function_l Z agree.subset_l ownerκ earlyκ hn space hf coord.1
  exact_pack ⟨family, n, z, a, D, V, f, hn, hz, fa, az, space, aV, fP, coord, bij, push⟩

/-- 非下降分支中，早先坍塌 weasel 的 `κ⁺` 由交换索引界定。交换索引的内部
    基数性属于拥有者，完整前驱中的短双射只能在同一个施加前驱中取。所得
    `δ` 满足 `δ = cut` 或 `δ ∈ cut`，正是稳定性条款 (2) 所需的界。 -/
theoremₛ js_local_core_nonroot_exchange_index_bound_l
    {ω Ω T E N L i s k p κ ℓ F ν cut P V O R K₀ K₁ : M.Domain}
    (first : Js_first_exchange_d T E N)
    (funν : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) N)
    (succ : M.SuccessorOf s i)
    (pred : It_pred_d T k s)
    (earlier : M.mem k i)
    (move : Rd_entry_d i p E)
    (payload : It_payload_d p κ ℓ F)
    (νRow : Rd_entry_d k ν N)
    (cutRow : Rd_entry_d k cut L)
    (exchange : ∀ h v l, M.mem h i → Rd_entry_d h v N → Rd_entry_d h l L →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l O ∧
        ∀ a f, M.mem a l → M.mem f O → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l)
    (ownerTrans : M.TransitiveSet O)
    (oΩ : M.IsOrdinal Ω) (noΩ : ¬ M.mem Ω O)
    (height : Ra_height_d Ω P)
    (parentκ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ P V)
    (ownerκ : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ O R)
    (back : Ea_subset_d ω κ P O) :
    M.IsOrdinal cut ∧ M.mem cut O ∧ M.mem cut P ∧
      (∀ a f, M.mem a cut → M.mem f O → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a cut) ∧
      ∃ δ, Js_internal_cardinal_successor_d Z P κ δ ∧ (δ = cut ∨ M.mem δ cut) := by
  obtain_dep ⟨⟨v, vRow, κv⟩, _⟩ := (first i s p κ ℓ F succ move payload k pred.1).mp pred
  have κν : M.mem κ ν := (funν.2 k v ν vRow νRow) ▸ κv
  obtain ⟨oCut, νcut, cutO, cardinal⟩ := exchange k ν cut earlier νRow cutRow
  have κcut := νcut κ κν
  have cutΩ : M.mem cut Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oCut oΩ with eq | lt | gt
    · exact (noΩ (eq ▸ cutO)).elim
    · exact lt
    · exact (noΩ (ownerTrans cut cutO Ω gt)).elim
  have cutP := ((height cut).mp cutΩ).1
  obtain_dep ⟨δ, next, bound⟩ := js_phalanx_internal_successor_bound_l Z parentκ cutP oCut κcut
    (fun a f small fP bij =>
      js_local_core_nonroot_no_short_exchange_bijection_l Z parentκ ownerκ back oCut κcut
        cardinal small fP bij)
  exact_pack ⟨oCut, cutO, cutP, cardinal, δ, next, bound⟩

/-- 同一原后继步骤上的完整实例：低索引一致性、两侧 `κ` 源、前驱上的测度族
    与坐标呈示，以及交换索引给出的 `κ⁺` 界。 -/
theoremₛ js_local_core_nonroot_measure_agreement_instance_l
    {ω Ω T Q G E Applied Degrees Drops N L i s k c b b₀ d p κ ℓ F degree
      O R P W Kowner Kparent H U ν cut : M.Domain}
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees Drops i s k c b b₀ d p κ ℓ F degree)
    (nondrop : ¬ M.mem s Drops)
    (actualArrow : b₀ = b → ¬ M.mem s Drops →
      ∃ j, It_map_d G k s j ∧ It_active_d Z ω c b₀ d j p)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c O R) (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P W)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner O R)
    (parentSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kparent P W)
    (ownerMeasure : Js_owner_measure_d Z ω O κ ℓ F H U)
    (first : Js_first_exchange_d T E N)
    (funν : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) N)
    (earlier : M.mem k i)
    (νRow : Rd_entry_d k ν N)
    (cutRow : Rd_entry_d k cut L)
    (exchange : ∀ h v l, M.mem h i → Rd_entry_d h v N → Rd_entry_d h l L →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l O ∧
        ∀ a f, M.mem a l → M.mem f O → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l)
    (oΩ : M.IsOrdinal Ω) (noΩ : ¬ M.mem Ω O)
    (height : Ra_height_d Ω P) :
    It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ ℓ F ∧ Ea_agree_d ω κ O P ∧
      ∃ K₀ K₁, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ P W ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ O R ∧
      Em_source_d ω κ ℓ P F ∧
      (∃ n z a D V f, M.mem n ω ∧ M.mem z n ∧ Fn0_d n ℓ a ∧ Rd_entry_d z κ a ∧
        Ep_space_d κ n D ∧ Rd_entry_d a V F ∧ M.mem f P ∧ Ep_coord_d κ D z f ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ ∧ Ed_push_d D κ V f U) ∧
      ∃ δ, Js_internal_cardinal_successor_d Z P κ δ ∧ (δ = cut ∨ M.mem δ cut) := by
  obtain_dep ⟨loc, agree, reverse, K₀, K₁, earlyκ, ownerκ⟩ :=
    js_local_core_nonroot_original_move_agreement_l Z step nondrop actualArrow owner ownerTrans
      predecessor ownerSource parentSource
  obtain_dep ⟨family, n, z, a, D, V, f, hn, hz, fa, az, space, aV, fP, coord, bij, push⟩ :=
    js_local_core_nonroot_owner_measure_coordinates_l Z ownerSource ownerκ earlyκ loc agree ownerMeasure
  obtain_dep ⟨_, _, _, _, δ, next, bound⟩ :=
    js_local_core_nonroot_exchange_index_bound_l Z first funν step.successor step.predecessor earlier
      step.operation_row step.payload νRow cutRow exchange ownerTrans oΩ noΩ height earlyκ ownerκ reverse
  exact_pack ⟨loc, agree, K₀, K₁, earlyκ, ownerκ, family,
    ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, fP, coord, bij, push⟩, δ, next, bound⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
