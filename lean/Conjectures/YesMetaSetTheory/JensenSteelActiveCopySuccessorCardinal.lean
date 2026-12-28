import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopyPostLimit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.Card.Aleph.Basic
import Conjectures.YesMetaSetTheory.JensenSteelActiveCopySuccessorCardinal.CoverCountableCopyExchangeBounds

theorem Conjectures.YesMetaSetTheory.JensenSteelActiveCopySuccessorCardinal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Next := fun X κ δ : M.Domain =>
  ∃ (trans : M.TransitiveSet X)
    (pairs : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.Pair_d M p a b)
    (hκ : M.mem κ X) (hδ : M.mem δ X),
    let nonempty : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
    (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nonempty).IsCardinalSuccessor
      (YesMetaZFC.SetTheory.Internal.rt_pair_l trans nonempty Z.1 pairs) ⟨δ, hδ⟩ ⟨κ, hκ⟩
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
    (limitLength : M.IsLimitOrdinal ell) (level : M.mem W₀ O ∧ YesMetaZFC.SetTheory.Vr_d O ell W₀ ∧
      ∃ T f, M.mem T O ∧ M.mem f O ∧ YesMetaZFC.SetTheory.Wc_iso_d ell T W₀ f)
    (mdl : YesMetaZFC.SetTheory.Internal.Smem_d I q P W)
    (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ ell F c q j)
    (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ell F)
    (active : YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b c q j p)
    (originalLambdaCardinal : Next O κ lambdaValue),
    ∃ v P' W' q' j' p' k ν' lambdaValue' T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁
      T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ Hnew,
      YesMetaZFC.SetTheory.Internal.Smem_d I q P W ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ ell F c q j ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ell F ∧ YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b c q j p ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I q' P' W' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ' ell' F' c' q' j' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p' κ' ell' F' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b' c' q' j' p' ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω q q' P P' k ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' O O' σ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_order_d v T₁ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_order_d v T₂ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a v T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a v T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D' ∧
      (∀ x value, Row x value N₁ ↔
        Row x value N ∨ x = i ∧ value = ν) ∧
      (∀ x value, Row x value L₁ ↔
        Row x value L ∨ x = i ∧ value = lambdaValue) ∧
      (∀ x value, Row x value N₂ ↔
        Row x value N' ∨ x = i ∧ value = ν') ∧
      (∀ x value, Row x value L₂ ↔
        Row x value L' ∨ x = i ∧ value = lambdaValue') ∧
      M.mem s α ∧
      (∀ h x, Row h x N₁ ↔
        (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Row h x N₀) ∧
      (∀ h x, Row h x L₁ ↔
        (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Row h x L₀) ∧
      Row i ν N₁ ∧ Row i lambdaValue L₁ ∧
      Row i ν' N₂ ∧ Row i lambdaValue' L₂ ∧
      Row i ν N₀ ∧ Row i lambdaValue L₀ ∧
      Row ν ν' σ ∧ Row lambdaValue lambdaValue' σ ∧
      M.mem ν' O' ∧ M.mem lambdaValue' O' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T₁ Q₁ G₁ E₁ i s ∧ YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T₂ Q₂ G₂ E₂ i s ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      (∀ δ, M.mem δ s → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G δ → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T₁ Q₁ G₁ δ) ∧
      (∀ δ, M.mem δ s → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d U Q' G' δ → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T₂ Q₂ G₂ δ) ∧
      M.IsDomainOf I v Hnew ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, Row h f Hnew ↔ Row h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → Row x y σ → Row x y k) ∧
      Row ell ell' k ∧
      Next O' κ' lambdaValue' ∧
      M.IsOrdinal lambdaValue' ∧ M.mem κ' lambdaValue' ∧
      (∀ a f, M.mem a lambdaValue' → M.mem f O' →
        ¬ M.IsSetBijectionFromTo I f a lambdaValue') := by
  intro M ZC Z Kp I Row Next
  intro ω a α s i β T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ T Q G E A K N L D U Q' G' E' A' K' N' L' D' H c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' P W q j p degree W₀ ν lambdaValue bad badCut lower upper previous root copy domain lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target owner owner' mSource mTarget mOwner mOwner' badMove badNuRow badLambdaRow nuInOwner lambdaInOwner rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength level mdl ultra payload active originalLambdaCardinal
  have levelRecord : YesMetaZFC.SetTheory.LargeCardinal.Er_level_d O ell W₀ := ⟨level.1, level.2.1, level.2.2⟩
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_active_exchange_bounds_l M ZC ω a α s i β T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ T Q G E A K N L D U Q' G' E' A' K' N' L' D' H c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' P W q j p degree W₀ ν lambdaValue bad badCut lower upper previous root copy domain lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target owner owner' mSource mTarget mOwner mOwner' badMove badNuRow badLambdaRow nuInOwner lambdaInOwner rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength levelRecord mdl ultra payload active originalLambdaCardinal
