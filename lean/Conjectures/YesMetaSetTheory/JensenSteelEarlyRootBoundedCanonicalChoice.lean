import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootBoundedCanonicalChoice.CoverEarlyRootCanonicalSkolemChoice

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootBoundedCanonicalChoice :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω κ ℓ X R c A L u a i F J O B A₀ p T S q C W n v D U : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ B X R) (model : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω X R)
    (order : M.IsSetCodedWellOrder I L X)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O B A₀ p T S)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p T S q C W)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : YesMetaZFC.SetTheory.InnerModel.Fn0_d n ℓ v)
    (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    {k : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.BinarySchema k) (ρ : YesMetaZFC.SetTheory.Env M k)
    (bounded : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase) (params : ∀ j, M.mem (ρ.bound j) X)
    (read : ∀ s x, M.mem s D → M.mem x X →
      (φ.denote ρ s x ↔ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u a i s x))
    (total : ∀ s, M.mem s D →
      ∃ x, M.mem x U ∧ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u a i s x),
    ∃ H, M.mem H C ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_value_d Kp ω κ ℓ X A L u q H := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_value_of_bounded_choice_l
