import Conjectures.YesMetaSetTheory.JensenSteelThickHullTwoGapHistory.ThickHullGapRecursion
import Conjectures.YesMetaSetTheory.JensenSteelThickHullMitchellClosure.ThickHullGapClosurePoint

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullMitchellClosure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
    (history : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_gap_history_d I ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo I K D X)
    (thickSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ b B → M.mem b ν)
    (unbounded : ∀ x, M.mem x ν →
      ∃ ξ b, M.mem ξ ν ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ b B ∧ M.mem x b)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ Aξ G → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        YesMetaZFC.SetTheory.Fc_hull_d I ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d) ∧
            (fun term e d y =>
        ∃ n P s p zero, M.mem n ω ∧ M.IsSetFunctionFromTo I s n P ∧
          (∀ x, ¬ M.mem x zero) ∧
          (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x s ↔ i = zero ∧ x = e ∨
            ∃ j, M.SuccessorOf i j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x d) ∧
          M.mem term T ∧ YesMetaZFC.SetTheory.KPair_d M p term s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p y K) term c d ν)
    (skolemWitness :
      ∀ A J b c d term ξ Aξ Jξ bξ,
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν₁ A G →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν₁ J H →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν₁ b B →
        M.mem c ν →
        (∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d) →
        (fun term e d y =>
        ∃ n P s p zero, M.mem n ω ∧ M.IsSetFunctionFromTo I s n P ∧
          (∀ x, ¬ M.mem x zero) ∧
          (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x s ↔ i = zero ∧ x = e ∨
            ∃ j, M.SuccessorOf i j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x d) ∧
          M.mem term T ∧ YesMetaZFC.SetTheory.KPair_d M p term s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p y K) term c d ν →
        M.mem ξ ν →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ Aξ G →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ Jξ H →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ bξ B →
        YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A J →
        YesMetaZFC.SetTheory.Fc_hull_d I ω X T K Aξ Jξ →
        M.MemberSubset A Aξ →
        M.MemberSubset J Jξ →
        M.mem bξ ν →
        M.mem c bξ →
        M.mem ν b →
        M.mem bξ Jξ →
        M.mem b Jξ →
        (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x d → M.mem x Jξ) →
        ∃ e y,
          M.mem e Jξ ∧ M.mem e bξ ∧ M.mem bξ y ∧ M.mem y b ∧
            (fun term e d y =>
        ∃ n P s p zero, M.mem n ω ∧ M.IsSetFunctionFromTo I s n P ∧
          (∀ x, ¬ M.mem x zero) ∧
          (∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x s ↔ i = zero ∧ x = e ∨
            ∃ j, M.SuccessorOf i j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x d) ∧
          M.mem term T ∧ YesMetaZFC.SetTheory.KPair_d M p term s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p y K) term e d y),
    ∃ A seed hull,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν₁ A G ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K seed hull ∧ ¬ M.mem ν hull := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_gap_closure_point_not_mem_l
