import Conjectures.YesMetaSetTheory.JensenSteelThickHullLimitGap.ThickHullLimitGap
import Conjectures.YesMetaSetTheory.JensenSteelThickHullTwoGapHistory.ThickHullGapRecursion

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullTwoGapHistory :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω Ω δ κ τ X allowed T D K U Q g base baseHull : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ) (regular : M.IsRegularCardinal I τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ allowed X)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo I K D X)
    (thickSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X T K U x)
    (baseStrong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed base)
    (baseHullRow : YesMetaZFC.SetTheory.Fc_hull_d I ω X T K base baseHull)
    (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A J, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A → YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y),
    ∃ zero one two seedFamily hullFamily gapFamily G H B b₀ Γ J c,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
      M.mem one two ∧
      M.IsOrdinal two ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d two seedFamily G ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d two hullFamily H ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d two gapFamily B ∧ M.mem b₀ c ∧
      (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x G ↔ (i = zero ∧ x = base) ∨ (i = one ∧ x = Γ)) ∧
      (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x H ↔ (i = zero ∧ x = baseHull) ∨ (i = one ∧ x = J)) ∧
      (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x B ↔ (i = zero ∧ x = b₀) ∨ (i = one ∧ x = c)) := by
  intro M ZC Z Kp I
  intro ω Ω δ κ τ X allowed T D K U Q g base baseHull hω hcf regular ωΩ τΩ Ωκ δX top limit ΩX graph thickSpec defSpec baseStrong baseHullRow gΩ bounded cofinal
  obtain ⟨zero, one, two, seedFamily, hullFamily, gapFamily, G, H, B, b₀, Γ, J, c,
    empty, oneSucc, twoSucc, oneMem, history, seedRows, hullRows, gapRows⟩ := @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_gap_history_two_l M ZC ω Ω δ κ τ X allowed T D K U Q g base baseHull hω hcf regular ωΩ τΩ Ωκ δX top limit ΩX graph thickSpec defSpec baseStrong baseHullRow gΩ bounded cofinal
  have b₀c := history.increasing zero one b₀ c oneSucc.predecessor_mem
    ((gapRows zero b₀).mpr (Or.inl ⟨rfl, rfl⟩)) ((gapRows one c).mpr (Or.inr ⟨rfl, rfl⟩))
  exact ⟨zero, one, two, seedFamily, hullFamily, gapFamily, G, H, B, b₀, Γ, J, c,
    empty, oneSucc, twoSucc, oneMem, history.lengthOrdinal, history.seeds, history.hulls, history.gaps,
    b₀c, seedRows, hullRows, gapRows⟩
