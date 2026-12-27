import Conjectures.YesMetaSetTheory.StackingCertifiedLimitActivation.CertifiedLimitActivation
import Conjectures.YesMetaSetTheory.StackingCertifiedSuccessorFragment.CertifiedSuccessorFragment

theorem Conjectures.YesMetaSetTheory.StackingCertifiedSuccessorFragment :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let traceOf := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let heightOf := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let functionGraph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let fragment := YesMetaZFC.SetTheory.InnerModel.Je_fragment_d (M := M)
  let cutpoint := YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d (M := M)
  let activation := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_limit_activation_d Z
  ∀ {ξ F σ τ B b N P η κ H p s r V E a T α γ A E₀ a₀ c R d S e U q k j
      χ D W Full Q ρ f : M.Domain},
    activation ξ F σ τ B b N P η κ H p s r V →
    M.IsOrdinal a → M.mem b a → jensen E a T →
    YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d K E a → traceOf E N P →
    jensen E₀ a₀ A →
    ∀ (src : predicateModel c A E₀ R) (short : predicateModel d N E S) (long : predicateModel e T E U),
    YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I c R d S q src.1 short.1 →
    YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d I d S e U k short.1 long.1 →
    YesMetaZFC.SetTheory.LargeCardinal.It_comp_d q k j → functionGraph A T j →
    M.IsOrdinal α → heightOf η N → M.mem α η → entry κ α q → entry α γ k →
    (∀ t, M.mem t α → entry t t k) → cutpoint A κ α q χ →
    (∀ t, M.mem t α → cutpoint A κ γ j t → ∃ G, M.mem G T ∧ fragment t H G) →
    functionGraph D W H → M.IsRestrictionOf I H q D → fragment α Full H →
    M.mem ρ α → (∀ h, M.mem h T → ¬ M.IsSetInjectionFromTo I h α ρ) →
    M.mem D N → M.mem Q N → M.mem f N →
    M.IsCartesianProduct I Q χ D → M.IsSetInjectionFromTo I f Q ρ →
    ∃ G, M.mem G N ∧ M.mem G T ∧ fragment χ H G ∧ fragment χ Full G ∧
      ∀ x z, entry x z G ↔ M.mem x D ∧ ∃ y, entry x y q ∧ traceOf χ y z := by
  intro M Z
  dsimp only
  intro ξ F σ τ B b N P η κ H p s r V E a T α γ A E₀ a₀ c R d S e U q k j χ D W Full Q ρ f
  intro step oa ba longLevel acceptable trace sourceLevel src short long qMap factor
  intro composition jFn oα height αη qMove kMove fixed cut earlier hFn restriction selected
  intro ρα noSmall dN qN fN product numbering
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_limit_activation_d.capture_small_cutpoint_l
    Z step oa ba longLevel acceptable trace sourceLevel src short long qMap factor composition jFn
    oα height αη qMove kMove fixed cut earlier hFn restriction selected ρα noSmall dN qN fN product numbering
