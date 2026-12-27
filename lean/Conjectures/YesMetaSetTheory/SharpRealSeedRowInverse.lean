import Conjectures.YesMetaSetTheory.SharpRealSeedFullPredicateOrbit
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import Conjectures.YesMetaSetTheory.SharpRealSeedRowInverse.SeedCodeRealSeedInverse
import Conjectures.YesMetaSetTheory.SharpRealSeedRowInverse.SeedCodeRealSeedRead

theorem Conjectures.YesMetaSetTheory.SharpRealSeedRowInverse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω κ c X R B u H C Q S P T J A F W G : M.Domain}
    (hw : M.IsOmega ω) (std : YesMetaZFC.SetTheory.Internal.Omega_std_d ω) (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (tr : M.TransitiveSet X) (BX : M.MemberSubset B X) (point : M.mem u X)
    (family : YesMetaZFC.SetTheory.Internal.Mc_family_d K ω κ c X B u C Q S P T J A F)
    (graph : M.IsSetFunctionFromTo I G Q W)
    (read : YesMetaZFC.SetTheory.InnerModel.SharpSeedCodeReads_d I ω c X B u H J G),
    ∃ reals rows inverse, M.IsSetBijectionFromTo I inverse rows reals ∧
      (∀ a, M.mem a reals ↔ M.mem a B ∧ M.MemberSubset a ω) ∧
      ∀ y a, edge y a inverse ↔ M.mem a reals ∧
        ∃ p, YesMetaZFC.SetTheory.Internal.Wt_seq_d I (fun _ : Fin 1 => a) p ∧ edge p y G := by
  intro M Z
  dsimp only
  intro ω κ c X R B u H C Q S P T J A F W G
  intro hw std source tr BX point family graph read
  exact YesMetaZFC.SetTheory.InnerModel.sharp_seed_real_row_inverse_l Z
    hw std source tr BX point family graph read
