import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction
import Conjectures.YesMetaSetTheory.JensenSteelNumberedFormulaTests.CoverCountableFormulaTestPool

theorem Conjectures.YesMetaSetTheory.JensenSteelNumberedFormulaTests :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c X R D W E Compat D₀ : M.Domain}
    (hw : M.IsOmega ω) (candidateProduct : M.IsCartesianProduct I W R D)
    (compatible : YesMetaZFC.SetTheory.InnerModel.Fn0_d W E Compat) (environments : M.IsFunctionSpace I E ω X)
    (small : M.CardinalLessOrEqual I R ω) (power : M.IsPowerSetOf D₀ D),
    ∃ N Pool Number Pos Neg, M.IsCartesianProduct I Pool N R ∧
      M.IsSetInjectionFromTo I Number Pool ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d Pool D₀ Pos ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d Pool D₀ Neg ∧
      ∀ p s, M.mem p Pool → M.mem s D →
    ∃ z r f a Tpos Tneg, M.mem z N ∧ M.mem r R ∧ M.mem f E ∧
      YesMetaZFC.SetTheory.KPair_d M p z r ∧ (∃ w, M.mem w W ∧ YesMetaZFC.SetTheory.KPair_d M w r s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w f Compat) ∧ YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a z ∧
      M.IsSetFunctionFromTo I f ω X ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p Tpos Pos ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p Tneg Neg ∧
      (M.mem s Tpos ↔ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c z f) ∧
      (M.mem s Tneg ↔ ¬ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c z f) ∧
      (M.mem s Tpos ↔ YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a f) ∧
      (M.mem s Tneg ↔ ¬ YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a f) ∧
      (M.mem s Tpos ↔ ¬ M.mem s Tneg) ∧
      (M.mem s Tneg ↔ ¬ M.mem s Tpos) := by
  intro M Z Kp I
  intro ω c X R D W E Compat D₀ hw candidateProduct compatible environments small power
  obtain ⟨N, Pool, Number, Pos, Neg, pool⟩ := YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_formula_test_pool_l Z (c := c) hw
    candidateProduct compatible environments small power
  refine ⟨N, Pool, Number, Pos, Neg, pool.product, pool.number, pool.positive, pool.negative, ?_⟩
  intro p s hp hs
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_countable_formula_test_pool_candidate_l Z pool hw hp hs
