import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopyPostLimit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor
import Conjectures.YesMetaSetTheory.JensenSteelCopyActiveSuccessor.CoverCountableCopyActiveSuccessor

theorem Conjectures.YesMetaSetTheory.JensenSteelCopyActiveSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F'
      P W q j p degree W₀ : M.Domain}
    (lower : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (upper : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (copy : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z ω s Q G Q' G' H)
    (domain : M.IsDomainOf I s H)
    (lowerRootRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β c Q) (upperRootRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β c' Q')
    (lowerOwnerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b Q) (upperOwnerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b' Q')
    (rootCopy : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β π H) (ownerCopy : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i σ H)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ KX X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ' KY Y S)
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ KO O V) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ' KO' O' V')
    (mSource : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (mTarget : YesMetaZFC.SetTheory.Internal.Smem_d I c' Y S)
    (mOwner : YesMetaZFC.SetTheory.Internal.Smem_d I b O V) (mOwner' : YesMetaZFC.SetTheory.Internal.Smem_d I b' O' V')
    (rootCritical : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ' π) (ownerCritical : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ' σ)
    (lengthImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ell ell' σ) (extenderImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d F F' σ)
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
    (active : YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b c q j p),
    ∃ v P' W' q' j' p' k T₁ Q₁ G₁ E₁ A₁ K₁ T₂ Q₂ G₂ E₂ A₂ K₂ Hnew,
      YesMetaZFC.SetTheory.Internal.Smem_d I q P W ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ ell F c q j ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ell F ∧ YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b c q j p ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I q' P' W' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ' ell' F' c' q' j' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p' κ' ell' F' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b' c' q' j' p' ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω q q' P P' k ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_order_d v T₁ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_order_d v T₂ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T₁ Q₁ G₁ E₁ i s ∧ YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T₂ Q₂ G₂ E₂ i s ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      (∀ δ, M.mem δ s → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G δ → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T₁ Q₁ G₁ δ) ∧
      (∀ δ, M.mem δ s → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d U Q' G' δ → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T₂ Q₂ G₂ δ) ∧
      M.IsDomainOf I v Hnew ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h f Hnew ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y σ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y k) ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ell ell' k := by
  intro M ZC Z Kp I
  intro ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' P W q j p degree W₀ lower upper previous root copy domain lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target owner owner' mSource mTarget mOwner mOwner' rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength level mdl ultra payload active
  have levelRecord : YesMetaZFC.SetTheory.LargeCardinal.Er_level_d O ell W₀ := ⟨level.1, level.2.1, level.2.2⟩
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_active_successor_l M ZC ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' P W q j p degree W₀ lower upper previous root copy domain lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target owner owner' mSource mTarget mOwner mOwner' rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength levelRecord mdl ultra payload active
