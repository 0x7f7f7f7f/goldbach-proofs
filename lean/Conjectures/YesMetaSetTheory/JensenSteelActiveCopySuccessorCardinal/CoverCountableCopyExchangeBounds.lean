import Conjectures.YesMetaSetTheory.JensenSteelActiveCopySuccessorCardinal.CoverCountableCopyActivePrefix
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal

/-! # §5.22 活动复制后继的交换基数界

CMIP Definition 4.5 对 phalanx 的 `λβ` 有两层要求：抽象 phalanx 中，它是后续模型
看到的、不小于 `νβ` 的最小基数；由迭代树给出时，II 型扩张子取 `ln(Eβ)`，其余
取 `ν(Eβ)`。因此这里不把 `crit(E)` 当作 `ν(E)`，也不声称拥有者复制箭头取得的
像值已经识别为新扩张子的实际 `ν(E')` 或 `λ(E')`。

本文件只搬运一个已经在原侧成立的内部后继基数性质：若原拥有者中的表值
`lambdaValue` 是 `κ` 的内部后继基数，则同一拥有者图把它送到上侧拥有者中的
`lambdaValue'`，并使后者成为 `κ'` 的内部后继基数。结论同时给出该像值在
上侧拥有者中的真实无短双射界，可直接作为下一实际步骤的基数输入。

`ν` 的生成元界需要把实际活动载荷接到同一有限支撑的 `Dj_frame_d`/`Dj_real_d`
生成元谓词；当前活动载荷没有这一桥接，所以本文件不作生成元界声明。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
private theoremₛ js_internal_cardinal_successor_cardinal_bound_l
    {X κ δ : M.Domain}
    (successor : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) X κ δ) :
    M.IsOrdinal δ ∧ M.mem κ δ ∧
      ∀ a f, M.mem a δ → M.mem f X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f a δ := by
  obtain_dep ⟨trans, pairs, hκ, hδ, next⟩ := successor
  let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l X ne
  let J := rt_pair_l trans ne (ZFC.models_zf_l ZC).1 pairs
  let b : N.Domain := ⟨δ, hδ⟩
  have card : N.IsCardinal J b := next.1
  have κδ : M.mem κ δ := next.2.1
  have oδ : M.IsOrdinal δ := (rt_ordinal_iff_l trans ne (ZF.modelsKP (ZFC.models_zf_l ZC)) b).mp card.1
  refine ⟨oδ, κδ, ?_⟩
  intro a₀ f₀ aδ fX bij
  let v : N.Domain := ⟨a₀, trans δ hδ a₀ aδ⟩
  let f : N.Domain := ⟨f₀, fX⟩
  have read : N.IsSetBijectionFromTo J f v b ↔ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f₀ a₀ δ :=
    rt_bijection_l trans ne (ZFC.models_zf_l ZC).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ZC))) pairs f v b
  exact card.2 v aδ ⟨f, read.mpr bij⟩

include ZC in
private theoremₛ js_owner_copy_internal_cardinal_successor_l
    {ω κ κ' KO KO' O V O' V' b b' σ δ δ' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KO' O' V')
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b O V) (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' O' V')
    (ownerMap : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b b' O O' σ)
    (criticalImage : Rd_entry_d κ κ' σ)
    (deltaImage : Rd_entry_d δ δ' σ)
    (original : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O κ δ) :
    Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O' κ' δ' := by
  obtain_dep ⟨trans, pairs, hκ, hδ, next⟩ := original
  have hδ' : M.mem δ' O' := ownerMap.1.1.output_mem_of_pairMember deltaImage
  refine ⟨owner'.transitive, (owner'.algebra_l (ZF.modelsKP (ZFC.models_zf_l ZC))).pair, owner'.cardinal_mem, hδ', ?_⟩
  let ne : Nonempty {x // M.mem x O} := ⟨⟨κ, hκ⟩⟩
  let ne' : Nonempty {x // M.mem x O'} := ⟨⟨κ', owner'.cardinal_mem⟩⟩
  let J := rt_pair_l trans ne (ZFC.models_zf_l ZC).1 pairs
  let J' := rt_pair_l owner'.transitive ne' (ZFC.models_zf_l ZC).1 (owner'.algebra_l (ZF.modelsKP (ZFC.models_zf_l ZC))).pair
  let ρ : Env (rt_model_l O ne) 2 :=
    ⟨Fin.cases ⟨δ, hδ⟩ (fun _ => ⟨κ, hκ⟩), fun _ => ⟨δ, hδ⟩⟩
  let η : Env (rt_model_l O' ne') 2 :=
    ⟨Fin.cases ⟨δ', hδ'⟩ (fun _ => ⟨κ', owner'.cardinal_mem⟩), fun _ => ⟨δ', hδ'⟩⟩
  let φ : Formula 1 2 := Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1)
  have closed : φ.FreeClosed := Formula.isCardinalSuccessor_freeClosed _ _ _ rfl rfl
  obtainₛ zero, empty := ⟪∅[M]⟫
  have truth := spred_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) owner.omega
    ⟨b, V, b', V', mOwner.empty_pred_l _ empty, mOwner'.empty_pred_l _ empty, ownerMap⟩
    ne ne' φ closed ρ η (Fin.cases deltaImage (fun _ => criticalImage))
  have sourceRead := Formula.satisfies_isCardinalSuccessor_iff J
    (rt_model_ext_l (ZFC.models_zf_l ZC).1 trans ne) ρ .newest (.bound 1)
  have targetRead := Formula.satisfies_isCardinalSuccessor_iff J'
    (rt_model_ext_l (ZFC.models_zf_l ZC).1 owner'.transitive ne') η .newest (.bound 1)
  exact targetRead.mp (truth.mp (sourceRead.mpr next))

/-- 消费第 48 轮活动前缀。原侧 `lambdaValue` 的内部后继基数性质经同一拥有者图
    搬到上侧像值；输出同时保留完整双前缀、确切像边及上侧真实无短双射界。
    这里没有假设上侧 `ν/λ` 与新扩张子的识别等式。 -/
theoremₛ js_cover_special_copy_active_exchange_bounds_l
    {ω a α s i β T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀
      T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F'
      P W q j p degree W₀ ν lambdaValue : M.Domain}
    (bad : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀)
    (badCut : Js_phalanx_restriction_d s T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀
      T Q G E A K N L D)
    (lower : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E A K N L D)
    (upper : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (copy : Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω s Q G Q' G' H)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) s H)
    (lowerRootRow : Rd_entry_d β c Q) (upperRootRow : Rd_entry_d β c' Q')
    (lowerOwnerRow : Rd_entry_d i b Q) (upperOwnerRow : Rd_entry_d i b' Q')
    (rootCopy : Rd_entry_d β π H) (ownerCopy : Rd_entry_d i σ H)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KX X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KO' O' V')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (mTarget : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b O V) (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' O' V')
    (badMove : Rd_entry_d i p E₀)
    (badNuRow : Rd_entry_d i ν N₀) (badLambdaRow : Rd_entry_d i lambdaValue L₀)
    (nuInOwner : M.mem ν O) (lambdaInOwner : M.mem lambdaValue O)
    (rootCritical : Rd_entry_d κ κ' π) (ownerCritical : Rd_entry_d κ κ' σ)
    (lengthImage : Rd_entry_d ell ell' σ) (extenderImage : Rd_entry_d F F' σ)
    (leftAgree : Ea_agree_d ω κ X O) (rightAgree : Ea_agree_d ω κ' Y O')
    (rightInside : M.MemberSubset O' Y)
    (rightBranches : Sc_branch_d ω Y) (rightHierarchy : Sc_hierarchy_d Y)
    (rightPowers : Sc_power_d Y) (rightCover : Sc_cover_d Y)
    (rightSmall : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ownerBranches' : Sc_branch_d ω O') (ownerPowers' : Sc_power_d O')
    (ownerCover' : Sc_cover_d O')
    (finiteMaps : Ea_maps_d ω κ X π σ)
    (limitLength : M.IsLimitOrdinal ell) (level : Er_level_d O ell W₀)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j)
    (payload : It_payload_d p κ ell F)
    (active : It_active_d (ZFC.models_zf_l ZC) ω b c q j p)
    (originalLambdaCardinal : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O κ lambdaValue) :
    ∃ v P' W' q' j' p' k ν' lambdaValue' T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁
      T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ Hnew,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j ∧
      It_payload_d p κ ell F ∧ It_active_d (ZFC.models_zf_l ZC) ω b c q j p ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q' P' W' ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' ell' F' c' q' j' ∧
      It_payload_d p' κ' ell' F' ∧ It_active_d (ZFC.models_zf_l ZC) ω b' c' q' j' p' ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω q q' P P' k ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b b' O O' σ ∧
      It_order_d v T₁ ∧ It_order_d v T₂ ∧
      It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      Js_phalanx_tables_d (ZFC.models_zf_l ZC) a v T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D ∧
      Js_phalanx_tables_d (ZFC.models_zf_l ZC) a v T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D' ∧
      (∀ x value, Rd_entry_d x value N₁ ↔
        Rd_entry_d x value N ∨ x = i ∧ value = ν) ∧
      (∀ x value, Rd_entry_d x value L₁ ↔
        Rd_entry_d x value L ∨ x = i ∧ value = lambdaValue) ∧
      (∀ x value, Rd_entry_d x value N₂ ↔
        Rd_entry_d x value N' ∨ x = i ∧ value = ν') ∧
      (∀ x value, Rd_entry_d x value L₂ ↔
        Rd_entry_d x value L' ∨ x = i ∧ value = lambdaValue') ∧
      M.mem s α ∧
      (∀ h x, Rd_entry_d h x N₁ ↔
        (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Rd_entry_d h x N₀) ∧
      (∀ h x, Rd_entry_d h x L₁ ↔
        (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Rd_entry_d h x L₀) ∧
      Rd_entry_d i ν N₁ ∧ Rd_entry_d i lambdaValue L₁ ∧
      Rd_entry_d i ν' N₂ ∧ Rd_entry_d i lambdaValue' L₂ ∧
      Rd_entry_d i ν N₀ ∧ Rd_entry_d i lambdaValue L₀ ∧
      Rd_entry_d ν ν' σ ∧ Rd_entry_d lambdaValue lambdaValue' σ ∧
      M.mem ν' O' ∧ M.mem lambdaValue' O' ∧
      It_step_d (ZFC.models_zf_l ZC) ω T₁ Q₁ G₁ E₁ i s ∧ It_step_d (ZFC.models_zf_l ZC) ω T₂ Q₂ G₂ E₂ i s ∧
      Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      (∀ δ, M.mem δ s → It_limit_d T Q G δ → It_limit_d T₁ Q₁ G₁ δ) ∧
      (∀ δ, M.mem δ s → It_limit_d U Q' G' δ → It_limit_d T₂ Q₂ G₂ δ) ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) v Hnew ∧ Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, Rd_entry_d h f Hnew ↔ Rd_entry_d h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → Rd_entry_d x y σ → Rd_entry_d x y k) ∧
      Rd_entry_d ell ell' k ∧
      Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O' κ' lambdaValue' ∧
      M.IsOrdinal lambdaValue' ∧ M.mem κ' lambdaValue' ∧
      (∀ a f, M.mem a lambdaValue' → M.mem f O' →
        ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f a lambdaValue') := by
  obtain_dep ⟨v, P', W', q', j', p', k, ν', lambdaValue', T₁, Q₁, G₁, E₁, A₁, K₁, N₁, L₁,
      T₂, Q₂, G₂, E₂, A₂, K₂, N₂, L₂, Hnew, mdl, ultra, payload, active, targetModel, ultra',
      payload', active', factor, ownerMap, order, order', extension, extension', lowerPrefix,
      upperPrefix, readN₁, readL₁, readN₂, readL₂, sα, cutN, cutL, rowN₁, rowL₁, rowN₂, rowL₂,
      badNuRow, badLambdaRow, nuImage, lambdaImage, ν'O', lambdaValue'O', step, step', row, row',
      geometry, keep, keep', full, copiedRows, readH, fixed, fixedLength⟩ :=
    js_cover_special_copy_active_prefix_l ZC (degree := degree) bad badCut lower upper previous root copy domain
      lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target
      owner owner' mSource mTarget mOwner mOwner' badMove badNuRow badLambdaRow nuInOwner
      lambdaInOwner rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree
      rightInside rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches'
      ownerPowers' ownerCover' finiteMaps limitLength level mdl ultra payload active
  have upperCardinal : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O' κ' lambdaValue' :=
    js_owner_copy_internal_cardinal_successor_l ZC owner owner' mOwner mOwner' ownerMap
      ownerCritical lambdaImage originalLambdaCardinal
  obtain_dep ⟨lambdaOrdinal, criticalBelowLambda, noShort⟩ :=
    js_internal_cardinal_successor_cardinal_bound_l ZC upperCardinal
  exact ⟨v, P', W', q', j', p', k, ν', lambdaValue', T₁, Q₁, G₁, E₁, A₁, K₁, N₁, L₁,
    T₂, Q₂, G₂, E₂, A₂, K₂, N₂, L₂, Hnew, mdl, ultra, payload, active, targetModel, ultra',
    payload', active', factor, ownerMap, order, order', extension, extension', lowerPrefix,
    upperPrefix, readN₁, readL₁, readN₂, readL₂, sα, cutN, cutL, rowN₁, rowL₁, rowN₂, rowL₂,
    badNuRow, badLambdaRow, nuImage, lambdaImage, ν'O', lambdaValue'O', step, step', row, row',
    geometry, keep, keep', full, copiedRows, readH, fixed, fixedLength, upperCardinal,
    lambdaOrdinal, criticalBelowLambda, noShort⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
