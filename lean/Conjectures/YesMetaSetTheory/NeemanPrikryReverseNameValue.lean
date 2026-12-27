import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairExtensionValues
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameValue.PrikryPairReverseNameValue
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameValue.PrikryPairReverseRealization
import Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameValue.PrikryPairReconstructedUnion

theorem Conjectures.YesMetaSetTheory.NeemanPrikryReverseNameValue :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {D : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {Pstar Rstar : M.Domain} {joinedPath : M.Domain → Prop},
  let Gstar := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d Pstar joinedPath
  let EStar := YesMetaZFC.Model.Forcing.Internal.extension_l M Z Pstar Rstar Pstar Gstar
  ∀ (ZD : D.Models YesMetaZFC.SetTheory.ZF)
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
        YesMetaZFC.Model.Forcing.Internal.Nv_value_d H (e S) (e τ) (j x))
    {τ : M.Domain} {hStar : EStar.Domain}
    (value : YesMetaZFC.Model.Forcing.Internal.Qval_d M Pstar Rstar Pstar Gstar τ hStar)
    (eStar : M.Domain → EStar.Domain)
    (ground : ∀ a,
      YesMetaZFC.Model.Forcing.Internal.Gval_d M Pstar Rstar Pstar Gstar a (eStar a))
    (readAll : ∀ y : EStar.Domain,
      y ∈ hStar ↔ ∃ s b, joinedPath s ∧ M.mem b s ∧ eStar b = y),
    ∃ S, YesMetaZFC.Model.Forcing.Internal.Supp_d M Pstar S ∧ M.mem τ S ∧
      YesMetaZFC.Model.Forcing.Internal.Nv_value_d H (e S) (e τ) h ∧ j hStar = h := by
  intro M D Z Pstar Rstar joinedPath
  dsimp only
  intro ZD e h H canonical j jFull jGround jValues τ hStar value eStar ground readAll
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_join_reverse_name_value_l
    Z ZD e canonical j jFull jGround jValues value eStar ground readAll
