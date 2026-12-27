import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreCommonFixedPointHull.LocalCoreComparisonHull

theorem Conjectures.YesMetaSetTheory.JensenSteelLocalCoreCommonFixedPointHull :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  (∀ {ω W R Y S b d f g T D K K' U : M.Domain}
      (hw : M.IsOmega ω) (ωW : M.mem ω W) (tw : M.TransitiveSet W) (ty : M.TransitiveSet Y)
      (source : YesMetaZFC.SetTheory.Internal.Smem_d I b W R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (left : YesMetaZFC.SetTheory.Internal.Smap_d I ω b d W Y f) (right : YesMetaZFC.SetTheory.Internal.Smap_d I ω b d W Y g)
      (terms : M.MemberSubset T ω) (sourceGraph : M.IsSetFunctionFromTo I K D W)
      (targetGraph : M.IsSetFunction I K')
      (finiteInside : ∀ n s, M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n W s →
        M.mem s W ∧ ∃ A, M.mem A W ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A s)
      (transport : ∀ {j t s p x s' x'}, (j = f ∨ j = g) → entry t t j →
        M.mem t T → YesMetaZFC.SetTheory.KPair_d M p t s → entry p x K → entry s s' j →
        entry x x' j → ∃ p', YesMetaZFC.SetTheory.KPair_d M p' t s' ∧ entry p' x' K')
      (thick : ∀ Δ, (∀ x, M.mem x Δ ↔ M.mem x W ∧ entry x x f ∧ entry x x g) → M.mem Δ U),
      ∀ x, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω W T K U x → ∃ y, entry x y f ∧ entry x y g) ∧
  (∀ {ω W Y b d f g α κ κ' μ ν : M.Domain}
      (left : YesMetaZFC.SetTheory.Internal.Smap_d I ω b d W Y f) (right : YesMetaZFC.SetTheory.Internal.Smap_d I ω b d W Y g)
      (oα : M.IsOrdinal α) (rightOrdinal : M.IsOrdinal κ') (κα : M.mem κ α)
      (agrees : ∀ x, M.mem x α → ∃ y, entry x y f ∧ entry x y g)
      (fMoves : entry κ μ f) (fDifferent : κ ≠ μ)
      (gMoves : entry κ' ν g) (gDifferent : κ' ≠ ν)
      (fFixed : ∀ x, M.mem x κ → entry x x f)
      (gFixed : ∀ x, M.mem x κ' → entry x x g),
      κ = κ') := by
  intro M Z
  dsimp only
  constructor
  · intro ω W R Y S b d f g T D K K' U
    intro hw ωW tw ty source target left right terms sourceGraph targetGraph
    intro finiteInside transport thick
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_def_common_image_l Z
      hw ωW tw ty source target left right terms sourceGraph targetGraph
      finiteInside transport thick
  · intro ω W Y b d f g α κ κ' μ ν
    intro left right oα rightOrdinal κα agrees fMoves fDifferent gMoves gDifferent fFixed gFixed
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_compare_critical_l Z
      left right oα rightOrdinal κα agrees fMoves fDifferent gMoves gDifferent fFixed gFixed
