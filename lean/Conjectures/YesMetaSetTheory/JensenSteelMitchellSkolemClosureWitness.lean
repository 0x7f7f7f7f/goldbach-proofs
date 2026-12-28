import Conjectures.YesMetaSetTheory.JensenSteelThickHullTwoGapHistory.ThickHullGapRecursion
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Internal.TarskiVaught
import Conjectures.YesMetaSetTheory.JensenSteelMitchellSkolemClosureWitness.ThickHullGapSkolemWitness

theorem Conjectures.YesMetaSetTheory.JensenSteelMitchellSkolemClosureWitness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let TermValue := fun ω T K term e d y : M.Domain =>
    ∃ n P s p zero, M.mem n ω ∧ M.IsSetFunctionFromTo I s n P ∧
      (∀ x, ¬ M.mem x zero) ∧
      (∀ i x, Row i x s ↔ i = zero ∧ x = e ∨ ∃ j, M.SuccessorOf i j ∧ Row j x d) ∧
      M.mem term T ∧ YesMetaZFC.SetTheory.KPair_d M p term s ∧ Row p y K
  let Layout := fun n d lower upper s bound : M.Domain =>
  ∃ next, M.SuccessorOf next n ∧ M.SuccessorOf bound next ∧
    ∀ i x, Row i x s ↔
      Row i x d ∨ (i = n ∧ x = lower) ∨ (i = next ∧ x = upper)
  let TermRelation := fun ω T K term d lower upper x : M.Domain =>
  M.mem x lower ∧ ∃ y, TermValue ω T K term x d y ∧
    M.mem lower y ∧ M.mem y upper
  let TermCode := fun ω source X C J T K term P d lower upper : M.Domain =>
  ∀ n, M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n P d →
    ∀ s bound index, Layout n d lower upper s bound →
      M.mem bound index → M.mem index ω →
      ∃ formula, M.mem formula C ∧
        ∀ f, YesMetaZFC.SetTheory.Internal.Senv_agree_d I bound s f → M.IsSetFunctionFromTo I f ω J →
          ∀ x g, M.mem x X → YesMetaZFC.SetTheory.Internal.Senv_update_d I f index x g →
            (YesMetaZFC.SetTheory.Internal.Satisfies_d I ω source formula g ↔
              TermRelation ω T K term d lower upper x)
  ∀ {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ source R p C S T₀ D₀ K₀ : M.Domain}
    (history : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_gap_history_d I ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo I K D X)
    (thickSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Row zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Row ξ b B → M.mem b ν)
    (unbounded : ∀ x, M.mem x ν →
      ∃ ξ b, M.mem ξ ν ∧ Row ξ b B ∧ M.mem x b)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Row ξ Aξ G → Row η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        Row ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        YesMetaZFC.SetTheory.Fc_hull_d I ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d) ∧
            TermValue ω T K term c d ν)
    (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I source X R)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember I a x K₀ → M.PairMember I a x K)
    (formulaCode :
      ∀ A b c d term ξ Aξ Jξ bξ,
        Row ν₁ A G → Row ν₁ b B → M.mem c ν →
        (∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d) →
        TermValue ω T K term c d ν →
        M.mem ξ ν → Row ξ Aξ G → Row ξ Jξ H → Row ξ bξ B →
        TermCode ω source X C Jξ T K term A d bξ b),
    ∃ A seed hull,
      Row ν₁ A G ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K seed hull ∧ ¬ M.mem ν hull := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_gap_closure_point_skolem_l
