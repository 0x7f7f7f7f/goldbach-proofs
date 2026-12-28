import Conjectures.YesMetaSetTheory.JensenSteelActiveCopySuccessorCardinal.CoverCountableCopyExchangeBounds
import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators

/-! # §5.22 活动复制后继的实际交换基数

在上侧拥有者中，若实际生成元上确界 ν 位于临界点之上、后继基数以下，
则此后继基数是最小的不低于 ν 的基数。生成元界沿同一拥有者复制图传递，
所需的上侧生成元原像只在扩张子的生成元上提出。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- `ν` 是 `δ` 以上、严格包住所有真实生成元的最小序数。
这里的严格成员关系同时读取 `ξ + 1 ≤ ν`，因而与原文
`sup ({ξ + 1 | ξ generator} ∪ {κ⁺})` 的严格上确界一致。 -/
def Js_actual_extender_nu_d
    (X κ δ lam j ν : M.Domain) : Prop :=
  M.IsOrdinal ν ∧
  (ν = δ ∨ M.mem δ ν) ∧
  (∀ η, Je_generator_d κ X lam j η → M.mem η ν) ∧
  ∀ θ, M.IsOrdinal θ → (θ = δ ∨ M.mem δ θ) →
    (∀ η, Je_generator_d κ X lam j η → M.mem η θ) →
    (ν = θ ∨ M.mem ν θ)

/-- 在载体 `X` 内，`λ` 是不小于实际 `ν` 的最小基数。
这是原文 λ-indexing 的交换基数，而不是临界点或未识别的表值。 -/
def Js_actual_exchange_lambda_d
    (Z : M.Models ZF) (X κ ν δ : M.Domain) : Prop :=
  ∃ (trans : M.TransitiveSet X)
    (pairs : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
    (hκ : M.mem κ X) (hδ : M.mem δ X),
    let nonempty : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
    let N := rt_model_l X nonempty
    let J := rt_pair_l trans nonempty Z.1 pairs
    N.IsCardinal J ⟨δ, hδ⟩ ∧
    (δ = ν ∨ M.mem ν δ) ∧
    ∀ θ (hθ : M.mem θ X), N.IsCardinal J ⟨θ, hθ⟩ →
      (θ = ν ∨ M.mem ν θ) → (δ = θ ∨ M.mem δ θ)

theoremₛ js_actual_exchange_lambda_of_between_l (Z : M.Models ZF)
    {X κ ν δ : M.Domain}
    (successor : Js_internal_cardinal_successor_d Z X κ δ)
    (κν : M.mem κ ν)
    (bound : ν = δ ∨ M.mem ν δ) :
    Js_actual_exchange_lambda_d Z X κ ν δ := by
  obtain_dep ⟨trans, pairs, hκ, hδ, next⟩ := successor
  refine ⟨trans, pairs, hκ, hδ, next.1, bound.elim (fun same => Or.inl same.symm) Or.inr, ?_⟩
  intro θ hθ card hνθ
  have κθ : M.mem κ θ := by
    rcases hνθ with same | before
    · exact same.symm ▸ κν
    · have oθ : M.IsOrdinal θ :=
        (rt_ordinal_iff_l trans ⟨⟨κ, hκ⟩⟩ (ZF.modelsKP Z) ⟨θ, hθ⟩).mp card.1
      exact oθ.transitive ν before κ κν
  rcases next.2.2 ⟨θ, hθ⟩ card κθ with same | before
  · exact Or.inl (congrArg Subtype.val same)
  · exact Or.inr before

/-- 消费第 48 轮上侧后继基数结论，并把上侧 λ 表项认作新扩张子的实际 λ。

上侧生成元读回、原侧生成元界和活动载荷的上确界读法作为输入。
同一个 ν 表项同时供上确界与交换基数计算使用。 -/
theoremₛ js_cover_special_copy_actual_exchange_l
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
    (originalLambdaCardinal : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O κ lambdaValue)
    (sourceGeneratorBound :
      ∀ η, Je_generator_d κ X ell j η → M.mem η lambdaValue)
    (copyGeneratorRead :
      ∀ (q0 j0 p0 : M.Domain), It_payload_d p0 κ' ell' F' →
        It_active_d (ZFC.models_zf_l ZC) ω b' c' q0 j0 p0 →
        ∀ η', Je_generator_d κ' Y ell' j0 η' →
          ∃ η, Rd_entry_d η η' σ ∧ Je_generator_d κ X ell j η)
    (upperNuSemantics :
      ∀ (q0 j0 p0 nu0 lambda0 : M.Domain), It_payload_d p0 κ' ell' F' →
        It_active_d (ZFC.models_zf_l ZC) ω b' c' q0 j0 p0 →
        Rd_entry_d ν nu0 σ → Rd_entry_d lambdaValue lambda0 σ →
        ∃ floor, M.mem κ' floor ∧ (lambda0 = floor ∨ M.mem floor lambda0) ∧
          Js_actual_extender_nu_d Y κ' floor ell' j0 nu0) :
    ∃ q' j' p' ν' lambdaValue' N₂ L₂ floor,
      It_payload_d p' κ' ell' F' ∧
      It_active_d (ZFC.models_zf_l ZC) ω b' c' q' j' p' ∧
      Rd_entry_d i ν' N₂ ∧
      Rd_entry_d i lambdaValue' L₂ ∧
      Rd_entry_d ν ν' σ ∧
      Rd_entry_d lambdaValue lambdaValue' σ ∧
      M.IsOrdinal ν' ∧ M.IsOrdinal lambdaValue' ∧
      M.MemberSubset ν' lambdaValue' ∧
      M.mem ν' O' ∧ M.mem lambdaValue' O' ∧
      (∀ a f, M.mem a lambdaValue' → M.mem f O' →
        ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f a lambdaValue') ∧
      Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) O' κ' lambdaValue' ∧
      Js_actual_extender_nu_d Y κ' floor ell' j' ν' ∧
      Js_actual_exchange_lambda_d (ZFC.models_zf_l ZC) O' κ' ν' lambdaValue' := by
  obtain_dep ⟨v, P', W', q', j', p', k, ν', lambdaValue', T₁, Q₁, G₁, E₁, A₁, K₁, N₁, L₁,
      T₂, Q₂, G₂, E₂, A₂, K₂, N₂, L₂, Hnew, mdl, ultra, payload, active, targetModel, ultra',
      payload', active', factor, ownerMap, order, order', extension, extension', lowerPrefix,
      upperPrefix, readN₁, readL₁, readN₂, readL₂, sα, cutN, cutL, rowN₁, rowL₁, rowN₂, rowL₂,
      badNuRow, badLambdaRow, nuImage, lambdaImage, ν'O', lambdaValue'O', step, step', row, row',
      geometry, keep, keep', full, copiedRows, readH, fixed, fixedLength, upperCardinal,
      lambdaOrdinal, criticalBelowLambda, noShort⟩ :=
    js_cover_special_copy_active_exchange_bounds_l ZC (degree := degree) bad badCut lower upper
      previous root copy domain lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy
      ownerCopy source target owner owner' mSource mTarget mOwner mOwner' badMove badNuRow
      badLambdaRow nuInOwner lambdaInOwner rootCritical ownerCritical lengthImage extenderImage
      leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers rightCover rightSmall
      ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength level mdl ultra payload active
      originalLambdaCardinal
  obtain_dep ⟨floor, criticalFloor, floorBound, nu⟩ :=
    upperNuSemantics q' j' p' ν' lambdaValue' payload' active' nuImage lambdaImage
  have genBound : ∀ η', Je_generator_d κ' Y ell' j' η' → M.mem η' lambdaValue' := by
    intro η' generator
    obtain_dep ⟨η, edge, original⟩ :=
      copyGeneratorRead q' j' p' payload' active' η' generator
    exact (ownerMap.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) owner.omega mOwner mOwner' edge lambdaImage).mp
      (sourceGeneratorBound η original)
  have nuBound := nu.2.2.2 lambdaValue' lambdaOrdinal floorBound genBound
  have criticalNu : M.mem κ' ν' := by
    rcases nu.2.1 with same | before
    · exact same.symm ▸ criticalFloor
    · exact nu.1.transitive floor before κ' criticalFloor
  have subset : M.MemberSubset ν' lambdaValue' := by
    rcases nuBound with same | before
    · exact fun x hx => same ▸ hx
    · exact lambdaOrdinal.transitive ν' before
  have lambdaActual := js_actual_exchange_lambda_of_between_l (ZFC.models_zf_l ZC) upperCardinal criticalNu nuBound
  exact ⟨q', j', p', ν', lambdaValue', N₂, L₂, floor, payload', active', rowN₂, rowL₂,
    nuImage, lambdaImage, nu.1, lambdaOrdinal, subset, ν'O', lambdaValue'O', noShort,
    upperCardinal, nu, lambdaActual⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
