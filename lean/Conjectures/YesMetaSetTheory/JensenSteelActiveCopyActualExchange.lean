import Conjectures.YesMetaSetTheory.JensenSteelActiveCopySuccessorCardinal.CoverCountableCopyExchangeBounds
import Conjectures.YesMetaSetTheory.JensenSteelActiveCopyActualExchange.CoverCountableCopyActualExchange

theorem Conjectures.YesMetaSetTheory.JensenSteelActiveCopyActualExchange :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Generator := fun κ X lam j η : M.Domain =>
    M.mem η lam ∧ (η = κ ∨ M.mem κ η) ∧
    ¬ ∃ ξ, M.mem ξ η ∧ ∃ f, M.mem f X ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d κ κ f ∧
      ∃ g, Row f g j ∧ Row ξ η g
  let ActualNu := fun X κ δ lam j ν : M.Domain =>
    M.IsOrdinal ν ∧ (ν = δ ∨ M.mem δ ν) ∧
    (∀ η, Generator κ X lam j η → M.mem η ν) ∧
    ∀ θ, M.IsOrdinal θ → (θ = δ ∨ M.mem δ θ) →
      (∀ η, Generator κ X lam j η → M.mem η θ) → (ν = θ ∨ M.mem ν θ)
  let ActualLambda := fun X κ ν δ : M.Domain =>
    ∃ (trans : M.TransitiveSet X)
      (pairs : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.Pair_d M p a b)
      (hκ : M.mem κ X) (hδ : M.mem δ X),
      let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
      let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne
      let J := YesMetaZFC.SetTheory.Internal.rt_pair_l trans ne Z.1 pairs
      N.IsCardinal J ⟨δ, hδ⟩ ∧ (δ = ν ∨ M.mem ν δ) ∧
        ∀ θ (hθ : M.mem θ X), N.IsCardinal J ⟨θ, hθ⟩ →
          (θ = ν ∨ M.mem ν θ) → (δ = θ ∨ M.mem δ θ)
  ∀ {ω a α s i β T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀
      T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F'
      P W q j p degree W₀ ν lambdaValue : M.Domain}
    (bad : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀)
    (badCut : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d s T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀
      T Q G E A K N L D)
    (lower : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (upper : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (copy : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z ω s Q G Q' G' H)
    (domain : M.IsDomainOf I s H)
    (lowerRootRow : Row β c Q) (upperRootRow : Row β c' Q')
    (lowerOwnerRow : Row i b Q) (upperOwnerRow : Row i b' Q')
    (rootCopy : Row β π H) (ownerCopy : Row i σ H)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ KX X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ' KY Y S)
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ KO O V) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ' KO' O' V')
    (mSource : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (mTarget : YesMetaZFC.SetTheory.Internal.Smem_d I c' Y S)
    (mOwner : YesMetaZFC.SetTheory.Internal.Smem_d I b O V) (mOwner' : YesMetaZFC.SetTheory.Internal.Smem_d I b' O' V')
    (badMove : Row i p E₀)
    (badNuRow : Row i ν N₀) (badLambdaRow : Row i lambdaValue L₀)
    (nuInOwner : M.mem ν O) (lambdaInOwner : M.mem lambdaValue O)
    (rootCritical : Row κ κ' π) (ownerCritical : Row κ κ' σ)
    (lengthImage : Row ell ell' σ) (extenderImage : Row F F' σ)
    (leftAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X O) (rightAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ' Y O')
    (rightInside : M.MemberSubset O' Y)
    (rightBranches : YesMetaZFC.SetTheory.Internal.Sc_branch_d ω Y) (rightHierarchy : YesMetaZFC.SetTheory.Internal.Sc_hierarchy_d Y)
    (rightPowers : YesMetaZFC.SetTheory.Internal.Sc_power_d Y) (rightCover : YesMetaZFC.SetTheory.Internal.Sc_cover_d Y)
    (rightSmall : YesMetaZFC.SetTheory.Internal.Sh_source_d Kp ω Y)
    (ownerBranches' : YesMetaZFC.SetTheory.Internal.Sc_branch_d ω O') (ownerPowers' : YesMetaZFC.SetTheory.Internal.Sc_power_d O')
    (ownerCover' : YesMetaZFC.SetTheory.Internal.Sc_cover_d O')
    (finiteMaps : YesMetaZFC.SetTheory.LargeCardinal.Ea_maps_d ω κ X π σ)
    (limitLength : M.IsLimitOrdinal ell) (level : YesMetaZFC.SetTheory.LargeCardinal.Er_level_d O ell W₀)
    (mdl : YesMetaZFC.SetTheory.Internal.Smem_d I q P W)
    (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ ell F c q j)
    (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ell F)
    (active : YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b c q j p)
    (originalLambdaCardinal : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z O κ lambdaValue)
    (sourceGeneratorBound :
      ∀ η, Generator κ X ell j η → M.mem η lambdaValue)
    (copyGeneratorRead :
      ∀ (q0 j0 p0 : M.Domain), YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p0 κ' ell' F' →
        YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b' c' q0 j0 p0 →
        ∀ η', Generator κ' Y ell' j0 η' →
          ∃ η, Row η η' σ ∧ Generator κ X ell j η)
    (upperNuSemantics :
      ∀ (q0 j0 p0 nu0 lambda0 : M.Domain), YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p0 κ' ell' F' →
        YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b' c' q0 j0 p0 →
        Row ν nu0 σ → Row lambdaValue lambda0 σ →
        ∃ floor, M.mem κ' floor ∧ (lambda0 = floor ∨ M.mem floor lambda0) ∧
          ActualNu Y κ' floor ell' j0 nu0),
    ∃ q' j' p' ν' lambdaValue' N₂ L₂ floor,
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p' κ' ell' F' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b' c' q' j' p' ∧
      Row i ν' N₂ ∧
      Row i lambdaValue' L₂ ∧
      Row ν ν' σ ∧
      Row lambdaValue lambdaValue' σ ∧
      M.IsOrdinal ν' ∧ M.IsOrdinal lambdaValue' ∧
      M.MemberSubset ν' lambdaValue' ∧
      M.mem ν' O' ∧ M.mem lambdaValue' O' ∧
      (∀ a f, M.mem a lambdaValue' → M.mem f O' →
        ¬ M.IsSetBijectionFromTo I f a lambdaValue') ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z O' κ' lambdaValue' ∧
      ActualNu Y κ' floor ell' j' ν' ∧
      ActualLambda O' κ' ν' lambdaValue' := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_actual_exchange_l
