import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFragmentIndexDomainAtSuccessor.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelTerminalFirstReductSharedLayer.CoveringTerminalFirstCommonLayer

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalFirstReductSharedLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ K W R S H Y P d j E F G μ ν η τ B lam cut N V U D π ran image lamBar
      A' C c A₀ d₀ B₀ ρ p p' seedSet γ O : M.Domain}
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (reflect : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N U V D π)
    (atLam : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d lamBar lam π) (range : M.IsRangeOf I ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (imageRows : ∀ y, M.mem y image ↔ ∃ x, M.mem x lamBar ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y π)
    (union : M.IsUnionOf cut image)
    (oμ : M.IsOrdinal μ) (levelW : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E μ W)
    (accW : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) E μ)
    (oν : M.IsOrdinal ν) (levelS : YesMetaZFC.SetTheory.InnerModel.Ja_value_d F ν S)
    (oη : M.IsOrdinal η) (levelY : YesMetaZFC.SetTheory.InnerModel.Ja_value_d G η Y)
    (accY : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) G η)
    (τW : M.mem τ μ) (τS : M.MemberSubset τ ν) (τY : M.MemberSubset τ η)
    (sharedW : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E τ B)
    (sharedS : YesMetaZFC.SetTheory.InnerModel.Ja_value_d F τ B)
    (sharedY : YesMetaZFC.SetTheory.InnerModel.Ja_value_d G τ B)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d cut B)
    (targetLarge : M.mem τ η → ∀ g, M.mem g Y → ¬ M.IsSetInjectionFromTo I g cut κ)
    (owner : YesMetaZFC.SetTheory.Internal.Smem_d I d Y P)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y P)
    (hHY : M.mem H Y) (hCY : M.mem C Y)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c S A' A₀)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d₀ H C B₀)
    (map : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c A₀ d₀ B₀ j sx.1 sy.1)
    (th : M.TransitiveSet H) (cl : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d H)
    (fixed : ∀ a, M.mem a κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a j)
    (same : ∀ y, M.mem y S → (M.mem y F ↔ M.mem y A'))
    (std : YesMetaZFC.SetTheory.InnerModel.Ra_p1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c S ρ p)
    (og : M.IsOrdinal γ) (ord : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d F γ S O)
    (seed : ∀ y, M.mem y seedSet ↔ M.mem y ρ ∨ y = p)
    (hull : YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω F S O seedSet S)
    (low : M.MemberSubset ρ κ)
    (parameter : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p p' j),
    False := by
  intro M Z
  dsimp only
  intro ω κ K W R S H Y P d j E F G μ ν η τ B lam cut N V U D π ran image lamBar
  intro A' C c A₀ d₀ B₀ ρ p p' seedSet γ O
  intro root limκ next tn tv reflect atLam range cofinal imageRows union
  intro oμ levelW accW oν levelS oη levelY accY τW τS τY sharedW sharedS sharedY height targetLarge
  intro owner theory hHY hCY sx sy map th cl fixed same std og ord seed hull low parameter
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_first_common_layer_l Z
    root limκ next tn tv reflect atLam range cofinal imageRows union
    oμ levelW accW oν levelS oη levelY accY τW τS τY sharedW sharedS sharedY height targetLarge
    owner theory hHY hCY sx sy map th cl fixed same std og ord seed hull low parameter
