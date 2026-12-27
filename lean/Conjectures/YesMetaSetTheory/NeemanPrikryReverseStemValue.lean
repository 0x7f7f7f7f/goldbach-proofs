import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairExtensionValues
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseStemValue.PrikryPairReverseStemValue
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseStemValue.PrikryPairReverseRealization
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseStemValue.PrikryPairReconstructedUnion

theorem Conjectures.YesMetaSetTheory.NeemanPrikryReverseStemValue :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {D : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {Pstar Rstar : M.Domain} {joinedPath : M.Domain → Prop},
  let Gstar := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d Pstar joinedPath
  let EStar := YesMetaZFC.Model.Forcing.Internal.extension_l M Z Pstar Rstar Pstar Gstar
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ (ZD : D.Models YesMetaZFC.SetTheory.ZF)
    {ω X F T A G : M.Domain}
    (joinOrder : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M Pstar Rstar Pstar)
    (joinGeneric : YesMetaZFC.Model.Forcing.Internal.Generic_d M Pstar Rstar Pstar Gstar)
    (hw : M.IsOmega ω)
    (space : YesMetaZFC.SetTheory.Fseq_space_d I ω X F)
    (pair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω F T A G)
    (branch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T joinedPath)
    (members : ∀ p, M.mem p Pstar ↔ ∃ s C, YesMetaZFC.SetTheory.KPair_d M p s C ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I ω F T G s C)
    (e : M.Domain → D.Domain)
    {h H : D.Domain}
    (canonical : ∀ y, D.mem y h ↔ ∃ s a, joinedPath s ∧ M.mem a s ∧ e a = y)
    (j : EStar.Domain → D.Domain)
    (jFull : ∀ a y, D.mem y (j a) ↔ ∃ x : EStar.Domain, x ∈ a ∧ j x = y)
    (jGround : ∀ a x,
      YesMetaZFC.Model.Forcing.Internal.Gval_d M Pstar Rstar Pstar Gstar a x → j x = e a)
    (jValues : ∀ τ x,
      YesMetaZFC.Model.Forcing.Internal.Qval_d M Pstar Rstar Pstar Gstar τ x →
      ∃ S, YesMetaZFC.Model.Forcing.Internal.Supp_d M Pstar S ∧ M.mem τ S ∧
        YesMetaZFC.Model.Forcing.Internal.Nv_value_d H (e S) (e τ) (j x)),
    ∃ τ hStar S,
      YesMetaZFC.Model.Forcing.Internal.Qval_d M Pstar Rstar Pstar Gstar τ hStar ∧
      YesMetaZFC.Model.Forcing.Internal.Supp_d M Pstar S ∧ M.mem τ S ∧
      YesMetaZFC.Model.Forcing.Internal.Nv_value_d H (e S) (e τ) h ∧ j hStar = h := by
  intro M D Z Pstar Rstar joinedPath
  dsimp only
  intro ZD ω X F T A G joinOrder joinGeneric hw space pair branch members e h H
  intro canonical j jFull jGround jValues
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_join_reverse_stem_value_l
    Z ZD joinOrder joinGeneric hw space pair branch members e
    canonical j jFull jGround jValues
