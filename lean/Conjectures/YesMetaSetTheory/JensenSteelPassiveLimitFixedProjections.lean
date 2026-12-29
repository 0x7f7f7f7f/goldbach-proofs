import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections.CoverCountableCopiedRootCoordinate
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections.CoverEarlyRootExistentialTargetTrace
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections.CoverLeastWitnessPassiveLimitLayer
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections.CoveringReflectedPrototypeRows
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections.LocalCoreOldRootInternalReflectedGraph
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections.StackIterationCandidateFactorClosure

theorem Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitFixedProjections :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a δ s F W κ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_cut_family_d Z ω a δ F W u)
    (ambient : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a s U)
    (extension : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d u U)
    {d Y S h cut Δ : M.Domain}
    (hδs : M.mem δ (U 0)) (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (κLimit : M.IsLimitOrdinal κ) (κW : M.mem κ W) (transW : M.TransitiveSet W)
    (κcut : M.MemberSubset κ cut)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n r F → M.IsOrdinal n)
    (terminalEdge : ∀ {n r} {v : Fin 11 → M.Domain} {i}, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n r F → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r →
      M.SuccessorOf (v 0) i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i δ (U 1))
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j)
    (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i δ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i δ (U 1) ∧ M.mem i (U 9))
    (steps : ∀ i stage, M.mem stage (U 0) → M.mem a stage →
      M.SuccessorOf stage i → YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω (U 1) (U 2) (U 3) (U 4) i stage)
    (limits : ∀ stage, M.mem stage (U 0) → M.mem a stage →
      M.IsLimitOrdinal stage → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d (U 1) (U 2) (U 3) stage)
    (sources : ∀ i code, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i code (U 2) → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω code)
    (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d (U 1) (U 4) (U 7))
    (exchange : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h cut (U 7)) (hδ : M.mem h δ) (oCut : M.IsOrdinal cut)
    (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ d (U 2)) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (transY : M.TransitiveSet Y),
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_agrees_d W Y κ ∧
      ∃ Qdom r, YesMetaZFC.SetTheory.InnerModel.Fn0_d Qdom Y r ∧ ∀ ξ, M.mem ξ κ → ∃ i model X R incoming,
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_limit_leg_d Z ω δ (U 1) (U 2) (U 3) d Y S W ξ
          i model X R incoming ∧ YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i incoming := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_least_witness_passive_limit_agreement_l
