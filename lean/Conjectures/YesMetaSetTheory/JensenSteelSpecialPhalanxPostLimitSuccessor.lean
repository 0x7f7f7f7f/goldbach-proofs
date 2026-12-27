import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxSuccessorNondrop
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementFactor
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxRootRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopySuccessorRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopyPostLimit

theorem Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let limitCover := YesMetaZFC.SetTheory.LargeCardinal.It_limit_d (M := M)
  let copies := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z
  let extSource := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let memModel := YesMetaZFC.SetTheory.Internal.Smem_d I
  let agreement := YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d (M := M)
  let branchClosure := YesMetaZFC.SetTheory.Internal.Sc_branch_d (M := M)
  let hierarchy := YesMetaZFC.SetTheory.Internal.Sc_hierarchy_d (M := M)
  let powers := YesMetaZFC.SetTheory.Internal.Sc_power_d (M := M)
  let covers := YesMetaZFC.SetTheory.Internal.Sc_cover_d (M := M)
  let smallSets := YesMetaZFC.SetTheory.Internal.Sh_source_d Kp
  let finiteTests := YesMetaZFC.SetTheory.LargeCardinal.Ea_maps_d (M := M)
  let extLocal := YesMetaZFC.SetTheory.LargeCardinal.It_local_d I
  let extLevel := YesMetaZFC.SetTheory.LargeCardinal.Er_level_d (M := M)
  let ultrapower := YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let treeOrder := YesMetaZFC.SetTheory.LargeCardinal.It_order_d (M := M)
  let extendsTree := YesMetaZFC.SetTheory.LargeCardinal.It_extension_d (M := M)
  let treeStep := YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z
  let applied := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d (M := M)
  let predecessor := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  ∀ {ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' W₀ : M.Domain}
    (lower : tables a s T Q G E A K N L D)
    (upper : tables a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (lowerLimit : limitCover T Q G i) (upperLimit : limitCover U Q' G' i)
    (copy : copies ω s Q G Q' G' H) (domain : M.IsDomainOf I s H)
    (lowerRootRow : entry β c Q) (upperRootRow : entry β c' Q')
    (lowerOwnerRow : entry i b Q) (upperOwnerRow : entry i b' Q')
    (rootCopy : entry β π H) (ownerCopy : entry i σ H)
    (source : extSource ω κ KX X R) (target : extSource ω κ' KY Y S)
    (owner : extSource ω κ KO O V) (owner' : extSource ω κ' KO' O' V')
    (mSource : memModel c X R) (mTarget : memModel c' Y S)
    (mOwner : memModel b O V) (mOwner' : memModel b' O' V')
    (rootCritical : entry κ κ' π) (ownerCritical : entry κ κ' σ)
    (lengthImage : entry ell ell' σ) (extenderImage : entry F F' σ)
    (leftAgree : agreement ω κ X O) (rightAgree : agreement ω κ' Y O')
    (leftInside : M.MemberSubset O X) (rightInside : M.MemberSubset O' Y)
    (leftBranches : branchClosure ω X) (leftHierarchy : hierarchy X)
    (leftPowers : powers X) (leftCover : covers X) (leftSmall : smallSets ω X)
    (rightBranches : branchClosure ω Y) (rightHierarchy : hierarchy Y)
    (rightPowers : powers Y) (rightCover : covers Y) (rightSmall : smallSets ω Y)
    (ownerBranches : branchClosure ω O) (ownerPowers : powers O)
    (ownerBranches' : branchClosure ω O') (ownerPowers' : powers O') (ownerCover' : covers O')
    (finiteMaps : finiteTests ω κ X π σ) (locality : extLocal ω O V κ ell F)
    (limitLength : M.IsLimitOrdinal ell) (level : extLevel O ell W₀),
    ∃ v degree P W q j p P' W' q' j' p' k T₁ Q₁ G₁ E₁ A₁ K₁ T₂ Q₂ G₂ E₂ A₂ K₂ Hnew,
      (∀ x, ¬ M.mem x degree) ∧ memModel q P W ∧ memModel q' P' W' ∧
      ultrapower ω κ ell F c q j ∧ ultrapower ω κ' ell' F' c' q' j' ∧
      elementary ω q q' P P' k ∧
      treeOrder v T₁ ∧ treeOrder v T₂ ∧
      extendsTree s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      extendsTree s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      limitCover T₁ Q₁ G₁ i ∧ limitCover T₂ Q₂ G₂ i ∧
      treeStep ω T₁ Q₁ G₁ E₁ i s ∧ treeStep ω T₂ Q₂ G₂ E₂ i s ∧
      applied T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      applied T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      ((∃ t, predecessor T₁ t s ∧ predecessor T₂ t s) ∧ (M.mem s D' → M.mem s D)) ∧
      M.IsDomainOf I v Hnew ∧ copies ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, entry h f Hnew ↔ entry h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → entry x y σ → entry x y k) ∧ entry ell ell' k := by
  intro M ZC
  dsimp only
  intro ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
  intro c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' W₀
  intro lower upper previous root lowerLimit upperLimit copy domain lowerRootRow upperRootRow
  intro lowerOwnerRow upperOwnerRow rootCopy ownerCopy src dst owner owner' mSource mTarget mOwner mOwner'
  intro rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree leftInside rightInside
  intro leftBranches leftHierarchy leftPowers leftCover leftSmall rightBranches rightHierarchy rightPowers
  intro rightCover rightSmall ownerBranches ownerPowers ownerBranches' ownerPowers' ownerCover'
  intro finiteMaps locality limitLength level
  obtain ⟨v, degree, P, W, q, j, p, P', W', q', j', p', k,
    T₁, Q₁, G₁, E₁, A₁, K₁, T₂, Q₂, G₂, E₂, A₂, K₂, Hnew,
    zero, first, second, ultra, ultra', factor, order, order', extension, extension', keep, keep',
    step, step', row, row', geo, full, copied, readH, fixed, fixedLength⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_post_limit_l ZC
      lower upper previous root lowerLimit upperLimit copy domain lowerRootRow upperRootRow
      lowerOwnerRow upperOwnerRow rootCopy ownerCopy src dst owner owner' mSource mTarget mOwner mOwner'
      rootCritical ownerCritical lengthImage extenderImage leftAgree rightAgree leftInside rightInside
      leftBranches leftHierarchy leftPowers leftCover leftSmall rightBranches rightHierarchy rightPowers
      rightCover rightSmall ownerBranches ownerPowers ownerBranches' ownerPowers' ownerCover'
      finiteMaps locality limitLength level
  exact ⟨v, degree, P, W, q, j, p, P', W', q', j', p', k,
    T₁, Q₁, G₁, E₁, A₁, K₁, T₂, Q₂, G₂, E₂, A₂, K₂, Hnew,
    zero, first, second, ultra, ultra', factor, order, order', extension, extension', keep, keep',
    step, step', row, row', ⟨geo.predecessor, geo.reflects_drop⟩, full, copied, readH, fixed, fixedLength⟩
