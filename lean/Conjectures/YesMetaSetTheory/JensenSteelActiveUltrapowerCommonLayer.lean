import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer.CoverCountableRootSupportAmalgamation
import Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer.CoverEarlyRootExistentialRepresentative
import Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer.CoverLeastWitnessActiveIndexAgreement
import Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer.CoveringPrototypeOrdinalBound
import Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer.LocalCoreOldRootRange
import Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer.StackIterationCandidateTransport

theorem Conjectures.YesMetaSetTheory.JensenSteelActiveUltrapowerCommonLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ ν K K' J J' L G X R X' R' c c' d d' Y S Y' S' j j' B₀ B₁ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (source' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' X' R')
    (wide : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J X R) (wide' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J' X' R')
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X G)
    (initial : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω ν X X')
    (oν : M.IsOrdinal ν) (κν : M.mem κ ν)
    (hm : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (hm' : YesMetaZFC.SetTheory.Internal.Smem_d I c' X' R')
    (hn : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (hn' : YesMetaZFC.SetTheory.Internal.Smem_d I d' Y' S')
    (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L G c d j)
    (ultra' : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L G c' d' j')
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν B₀ j) (image' : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν B₁ j'),
    B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j')) ∧
      ∀ x y, M.mem x B₀ → M.mem y B₀ → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y S ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y S') := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_least_witness_active_index_initial_segment_ultrapower_l
