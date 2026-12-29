import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

theorem Conjectures.YesMetaSetTheory.JensenSteelRelativeCofinalityInTransitiveZf :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {N ξ τ : M.Domain}
    (tr : M.TransitiveSet N) (inh : Nonempty {x // M.mem x N})
    (pair : ∀ a b, M.mem a N → M.mem b N →
      ∃ p, M.mem p N ∧ YesMetaZFC.SetTheory.Pair_d M p a b)
    (model : (YesMetaZFC.SetTheory.InnerModel.rt_model_l N inh).Models
      YesMetaZFC.SetTheory.ZF) (hξ : M.mem ξ N),
    M.IsCofinality (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
      (YesMetaZFC.SetTheory.ZF.modelsKP Z)) τ ξ →
    ∃ μ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l N inh).Domain,
      (YesMetaZFC.SetTheory.InnerModel.rt_model_l N inh).IsCofinality
        (YesMetaZFC.SetTheory.Internal.rt_pair_l tr inh Z.1 pair) μ ⟨ξ, hξ⟩ := by
  intro M Z N ξ τ tr inh pair model hξ ambient
  obtain ⟨_, seq⟩ := ambient.hasCofinalSequence
  have limit := (YesMetaZFC.SetTheory.Internal.rt_limit_l
    tr inh (YesMetaZFC.SetTheory.ZF.modelsKP Z) ⟨ξ, hξ⟩).mpr seq.isLimitOrdinal
  exact YesMetaZFC.SetTheory.ZF.cofinality_exists_l
    (YesMetaZFC.SetTheory.Internal.rt_pair_l tr inh Z.1 pair) model limit
