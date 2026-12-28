import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import Conjectures.YesMetaSetTheory.JensenSteelOldRootExchangeExclusion.LocalCoreDefinabilityOldRoot

theorem Conjectures.YesMetaSetTheory.JensenSteelOldRootExchangeExclusion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω tailCode tipCode tailRel tipRel tailMap rootCode rootRel rootMap
      X Y W seed targetSeed hull hullTable hullDomain hullDomain' hullSeq hullGraph
      hullGraph' sourceAllowed targetAllowed rootRangeSet κ rootImage : M.Domain}
    (hω : M.IsOmega ω)
    (tailTransitive : M.TransitiveSet X) (tipTransitive : M.TransitiveSet Y)
    (rootTransitive : M.TransitiveSet W)
    (tailSource : YesMetaZFC.SetTheory.Internal.Smem_d I tailCode X tailRel)
    (tipTarget : YesMetaZFC.SetTheory.Internal.Smem_d I tipCode Y tipRel)
    (rootSource : YesMetaZFC.SetTheory.Internal.Smem_d I rootCode W rootRel)
    (tailArrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω tailCode tipCode X Y tailMap)
    (rootArrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω rootCode tipCode W Y rootMap)
    (rootCritical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W rootMap κ rootImage)
    (tailFixed : Row κ κ tailMap)
    (sourceGraph : M.IsSetFunctionFromTo I hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo I hullGraph' hullDomain' Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X hullSeq)
    (tableDomain : M.IsCartesianProduct I hullDomain hullTable hullSeq)
    (rows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y hullTable hullGraph hullGraph' tailMap)
    (seedImage : YesMetaZFC.SetTheory.Ev_image_d I tailMap seed targetSeed)
    (sourceHull : YesMetaZFC.SetTheory.Fc_hull_d I ω X hullTable hullGraph seed hull)
    (sourceDef : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Row x y rootMap)
    (reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, YesMetaZFC.SetTheory.Ev_image_d I tailMap hull imageSet →
      YesMetaZFC.SetTheory.Fc_hull_d I ω Y hullTable hullGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet),
    False := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_weasel_tail_hull_root_exchange_l
