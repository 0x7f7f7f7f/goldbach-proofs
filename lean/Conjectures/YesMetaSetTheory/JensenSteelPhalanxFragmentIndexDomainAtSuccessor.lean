import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSharedLayer
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFragmentIndexDomainAtSuccessor.PhalanxMeasureIndexDomain

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxFragmentIndexDomainAtSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ K P μ Y S τ C δ ρ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K Y S)
    (oμ : M.IsOrdinal μ) (late : YesMetaZFC.SetTheory.InnerModel.Ja_value_d P μ Y)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp P μ)
    (τμ : M.mem τ μ) (shared : YesMetaZFC.SetTheory.InnerModel.Ja_value_d P τ C) (hC : YesMetaZFC.SetTheory.InnerModel.Ra_height_d ρ C)
    (ρY : M.mem ρ Y) (lim : M.IsLimitOrdinal δ) (δρ : M.mem δ ρ)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z Y κ δ),
    ∃ b B A T D e, YesMetaZFC.SetTheory.InnerModel.Ja_value_d P b B ∧ YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ B ∧
      (∀ V, M.mem V A ↔ M.mem V B ∧ M.MemberSubset V κ) ∧
      YesMetaZFC.SetTheory.FilterZF.Source_d Y κ A ∧
      (∀ a, M.mem a T ↔ M.MemberSubset a δ ∧ YesMetaZFC.SetTheory.Finite_d I ω a) ∧
      M.mem A Y ∧ M.mem T Y ∧ M.mem D Y ∧ M.IsCartesianProduct I D A T ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo I e D δ := by
  intro M Z
  dsimp only
  intro ω κ K P μ Y S τ C δ ρ source oμ late acc τμ shared hC ρY lim δρ next
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_fragment_index_domain_l Z
    source oμ late acc τμ shared hC ρY lim δρ next
