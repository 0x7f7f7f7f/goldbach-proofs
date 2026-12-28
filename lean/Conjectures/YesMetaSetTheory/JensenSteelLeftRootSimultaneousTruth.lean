import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps
import Conjectures.YesMetaSetTheory.JensenSteelLeftRootSimultaneousTruth.CoverCountableLeftRootSimultaneousTruth

theorem Conjectures.YesMetaSetTheory.JensenSteelLeftRootSimultaneousTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω N V V₀ P P' π K K' L S C A B i₀ i₁ a₀ a₁ D D' X E x₀ x₁ : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N P V P' π) (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N) (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ω N)
    (fixedω : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ω ω π) (fixed : ∀ j, M.mem j ω → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j j π)
    (imageK : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d K K' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L K')
    (capture : ∀ f, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω L f → M.mem f V)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω L S) (aF : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A) (bF : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω C B)
    (hits : ∀ j u T, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j u A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j T B →
      ∃ T', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d T T' π ∧ M.mem u T')
    (slot₀ : M.mem i₀ ω) (slot₁ : M.mem i₁ ω) (different : i₀ ≠ i₁)
    (a₀S : M.mem a₀ S) (a₁S : M.mem a₁ S)
    (power : M.IsPowerSetOf V V₀) (domainImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D D' π)
    (a₀D' : M.mem a₀ D') (a₁D' : M.mem a₁ D')
    {n₀ n₁ : Nat} (φ₀ : YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema n₀) (ρ₀ η₀ : YesMetaZFC.SetTheory.Env M n₀)
    (params₀ : ∀ j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ₀.bound j) (η₀.bound j) π)
    (φ₁ : YesMetaZFC.SetTheory.Definitional.Project.Delta0UnarySchema n₁) (ρ₁ η₁ : YesMetaZFC.SetTheory.Env M n₁)
    (params₁ : ∀ j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ₁.bound j) (η₁.bound j) π)
    (index : YesMetaZFC.SetTheory.InnerModel.Fn0_d X ω E) (xi₀ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x₀ i₀ E) (xi₁ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x₁ i₁ E),
    ∃ A' B' T₀ T₁ f g U G Id j r₀ r₁, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A' ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω N B' ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₀ a₀ A' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₁ a₁ A' ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₀ T₀ B' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₁ T₁ B' ∧
      (∀ q u, q ≠ i₀ → q ≠ i₁ → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q u A' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q u A)) ∧
      (∀ q T, q ≠ i₀ → q ≠ i₁ → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q T B' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q T B)) ∧
      M.IsSetInjectionFromTo I f ω L ∧ M.mem g N ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω K g ∧
      (∀ q u T, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q u A' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q T B' →
        ∃ s, M.mem s T ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g u s) ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d ω U G ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d N N Id ∧
      (∀ q, M.mem q ω → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q Id G) ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d X N j ∧
      (∀ z y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z y j ↔ M.mem z X ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Jcr_value_d ω K L f g E A' B' G z y) ∧
      M.mem r₀ T₀ ∧ M.mem r₁ T₁ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x₀ r₀ j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x₁ r₁ j ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g a₀ r₀ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω K L f g a₁ r₁ ∧
      M.mem r₀ D ∧ M.mem r₁ D ∧
      (φ₀.toUnarySchema.denote ρ₀ r₀ ↔ φ₀.toUnarySchema.denote η₀ a₀) ∧
      (φ₁.toUnarySchema.denote ρ₁ r₁ ↔ φ₁.toUnarySchema.denote η₁ a₁) ∧
      (a₀ = a₁ → r₀ = r₁) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_left_root_simultaneous_truth_l
