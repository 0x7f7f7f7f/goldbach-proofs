import Conjectures.YesMetaSetTheory.JensenSteelCountableLeftFormulaTest.CoverCountableLeftRootTruth
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps
import Conjectures.YesMetaSetTheory.JensenSteelLeftRootGraphFormulaValue.CoverCountableLeftRootFormulaValue

theorem Conjectures.YesMetaSetTheory.JensenSteelLeftRootGraphFormulaValue :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω N V V₀ P P' π K K' L S C A B i a D D' X E x : M.Domain}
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
    (params : ∀ j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ.bound j) (η.bound j) π)
    (index : YesMetaZFC.SetTheory.InnerModel.Fn0_d X ω E) (xi : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i E),
    ∃ A' B' T f g U G Id j r, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A' ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω N B' ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i T B' ∧
      (∀ q u, q ≠ i → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q u A' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q u A)) ∧
      (∀ q T', q ≠ i → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q T' B' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q T' B)) ∧
      M.IsSetInjectionFromTo I f ω L ∧ M.mem g N ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω K g ∧
      (∀ q u T', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q u A' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q T' B' →
        ∃ s, M.mem s T' ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g u s) ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d ω U G ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d N N Id ∧
      (∀ q, M.mem q ω → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q Id G) ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d X N j ∧
      (∀ z y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z y j ↔ M.mem z X ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Jcr_value_d ω K L f g E A' B' G z y) ∧
      M.mem r T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x r j ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g a r ∧ M.mem r D ∧
      (φ.toUnarySchema.denote ρ r ↔ φ.toUnarySchema.denote η a) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_left_root_formula_value_l
