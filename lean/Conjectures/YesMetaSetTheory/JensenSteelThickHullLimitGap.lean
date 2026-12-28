import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import Conjectures.YesMetaSetTheory.JensenSteelThickHullLimitGap.ThickHullLimitGap

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullLimitGap :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω Ω δ κ τ X allowed T D K Q g length seedFamily hullFamily gapFamily G H B : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ) (regular : M.IsRegularCardinal I τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo I K D X)
    (seeds : YesMetaZFC.SetTheory.InnerModel.Fn0_d length seedFamily G) (hulls : YesMetaZFC.SetTheory.InnerModel.Fn0_d length hullFamily H)
    (gaps : YesMetaZFC.SetTheory.InnerModel.Fn0_d length gapFamily B)
    (strong : ∀ i A, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i A G → YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A)
    (oldHulls : ∀ i A J, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i A G → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i J H → YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A J)
    (firstGaps : ∀ i J b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i J H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b B →
      M.mem b Ω ∧ M.mem b J ∧ ¬ M.mem b Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = b ∨ M.mem b x))
    (increasing : ∀ i j b c, M.mem i j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b B → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j c B → M.mem b c)
    (cofinal : ∀ A J, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A → YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y),
    ∃ A J c, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i C G → M.mem x C) ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A J ∧ (∀ i V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i V H → M.MemberSubset J V) ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ i b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b B → ¬ M.mem b J ∧ M.mem b c := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_limit_gap_l
