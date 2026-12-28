import Conjectures.YesMetaSetTheory.JensenSteelThickHullTwoGapHistory.ThickHullGapRecursion
import Conjectures.YesMetaSetTheory.JensenSteelThickHullLimitHistoryUnion.ThickHullGapHistoryUnion

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullLimitHistoryUnion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω Ω δ κ τ X allowed T D K Q g index length seedFamily hullFamily gapFamily
      rowFamily graphFamily F : M.Domain}
    (indexLimit : M.IsLimitOrdinal index)
    (function : YesMetaZFC.SetTheory.InnerModel.Fn0_d index rowFamily F)
    (decode : ∀ α row, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α row F →
    ∃ stage G H B, (fun row stage G H B => ∃ tail graphs, YesMetaZFC.SetTheory.KPair_d M row stage tail ∧
    YesMetaZFC.SetTheory.KPair_d M tail G graphs ∧ YesMetaZFC.SetTheory.KPair_d M graphs H B) row stage G H B ∧
      M.mem stage length ∧ M.mem G graphFamily ∧ M.mem H graphFamily ∧
      M.mem B graphFamily ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_gap_history_d I ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily G H B)
    (extendsHistory : ∀ α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ,
    M.mem α β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α rowα F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β rowβ F →
    (fun row stage G H B => ∃ tail graphs, YesMetaZFC.SetTheory.KPair_d M row stage tail ∧
    YesMetaZFC.SetTheory.KPair_d M tail G graphs ∧ YesMetaZFC.SetTheory.KPair_d M graphs H B) rowα stageα Gα Hα Bα →
    (fun row stage G H B => ∃ tail graphs, YesMetaZFC.SetTheory.KPair_d M row stage tail ∧
    YesMetaZFC.SetTheory.KPair_d M tail G graphs ∧ YesMetaZFC.SetTheory.KPair_d M graphs H B) rowβ stageβ Gβ Hβ Bβ →
    M.mem stageα stageβ ∧ M.MemberSubset Gα Gβ ∧
      M.MemberSubset Hα Hβ ∧ M.MemberSubset Bα Bβ)
    (cofinal : ∀ x, M.mem x length →
    ∃ α row stage G H B, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α row F ∧
      (fun row stage G H B => ∃ tail graphs, YesMetaZFC.SetTheory.KPair_d M row stage tail ∧
    YesMetaZFC.SetTheory.KPair_d M tail G graphs ∧ YesMetaZFC.SetTheory.KPair_d M graphs H B) row stage G H B ∧ M.mem x stage)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ) (regular : M.IsRegularCardinal I τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo I K D X),
    ∃ G H B A J c, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_gap_history_d I ω Ω δ τ X allowed T K Q g length
        seedFamily hullFamily gapFamily G H B ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i C G → M.mem x C) ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A J ∧ (∀ i V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i V H → M.MemberSubset J V) ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ i b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b B → ¬ M.mem b J ∧ M.mem b c := by
  intro M ZC Z Kp I
  intro ω Ω δ κ τ X allowed T D K Q g index length seedFamily hullFamily gapFamily rowFamily graphFamily F indexLimit function decode extendsHistory cofinal hω hcf regular ωκ τκ lengthκ limit δX hΩ gΩ bounded graph
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_limit_gap_of_chain_l M ZC ω Ω δ κ τ X allowed T D K Q g index length seedFamily hullFamily gapFamily rowFamily graphFamily F ⟨indexLimit, function, decode, extendsHistory, cofinal⟩ hω hcf regular ωκ τκ lengthκ limit δX hΩ gΩ bounded graph
