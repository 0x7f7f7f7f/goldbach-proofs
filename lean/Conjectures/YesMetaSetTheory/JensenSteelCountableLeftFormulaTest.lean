import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests
import Conjectures.YesMetaSetTheory.JensenSteelCountableLeftFormulaTest.CoverCountableLeftRootTruth

theorem Conjectures.YesMetaSetTheory.JensenSteelCountableLeftFormulaTest :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω N V V₀ P P' π K K' L S C A B i a D D' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N P V P' π) (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N) (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ω N)
    (fixedω : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ω ω π) (fixed : ∀ j, M.mem j ω → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j j π)
    (imageK : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d K K' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L K')
    (capture : ∀ f, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω L f → M.mem f V)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω L S) (aF : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A) (bF : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω C B)
    (hits : ∀ j u T, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j u A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j T B →
      ∃ T', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d T T' π ∧ M.mem u T')
    (slot : M.mem i ω) (aS : M.mem a S)
    (power : M.IsPowerSetOf V V₀) (domainImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D D' π) (aD' : M.mem a D')
    {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema n) (ρ η : YesMetaZFC.SetTheory.Env M n)
    (params : ∀ j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ.bound j) (η.bound j) π),
    ∃ A' B' T f g r, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A' ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω N B' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i T B' ∧
      (∀ j u, j ≠ i → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j u A' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j u A)) ∧
      (∀ j U, j ≠ i → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j U B' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j U B)) ∧
      M.IsSetInjectionFromTo I f ω L ∧ M.mem g N ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω K g ∧
      (∀ j u U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j u A' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j U B' →
        ∃ s, M.mem s U ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g u s) ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g a r ∧ M.mem r D ∧
      (φ.toUnarySchema.denote ρ r ↔ φ.toUnarySchema.denote η a) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_left_formula_row_l
