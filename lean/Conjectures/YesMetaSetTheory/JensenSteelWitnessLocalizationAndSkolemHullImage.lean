import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Source.FinitePartial
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosure
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverComparisonOldRootRightRankInputs
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverCountableCopyRestrictedAtomRealization
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverCountablePositiveRootMasterWitnessPool
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverEarlyRootInitialOrderWitness
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverLeastWitnessCandidateRows
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.LocalCoreSkolemReflectedRowTable
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.PhalanxStabilityExchangeLimitData
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.ThickHullGapFiniteOutputRowLayout

theorem Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Witness := fun A V u a i s w : M.Domain =>
    ∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) V) ∧ YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v w ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A (v 1) (v 2) ∧ YesMetaZFC.SetTheory.InnerModel.Ra_swc_d Kp (v 0) (v 1) (v 2) (v 3) (v 4) u a i s
  ∀ {A C X L u a i s x r : M.Domain}
    (sub : M.MemberSubset C X) (trC : M.TransitiveSet C)
    (order : M.IsSetCodedWellOrder I L X)
    (predecessor_mem : ∀ t w, M.mem w X → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t w L → M.mem t X)
    (hrC : M.mem r C)
    (hr : Witness A C u a i s r)
    (initial : ∀ t, M.mem t X → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t r L → M.mem t C),
    YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A C L u a i s x ↔ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u a i s x) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c Y R : M.Domain}
    (hω : M.IsOmega ω) (hY : M.TransitiveSet Y)
    (algebra : YesMetaZFC.SetTheory.Internal.Sc_algebra_d Y) (hωY : M.mem ω Y)
    {d : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 d} (hclosed : φ.FreeClosed)
    (model : YesMetaZFC.SetTheory.Internal.Smdl_d I c Y R)
    (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) model.2.1) d)
    (hρ : ∀ i, M.mem (ρ.bound i).val Y),
    ∃ (code z f g B q : M.Domain),
      M.mem z ω ∧ YesMetaZFC.SetTheory.Internal.Sc_num_d I ω code z ∧
      (∃ E, M.IsFunctionSpace I E ω Y ∧ M.mem f E) ∧
      (YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c code f ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ) ∧
      M.mem q ω ∧ M.mem g Y ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d q Y g ∧ M.mem B Y ∧
      ∀ i, M.mem (ρ.bound i).val B) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c d X R Y S e u u' C V T D K A B H : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
    (sourceRule : YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X u C V T D K)
    (hωX : M.mem ω X)
    (baseImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u u' e)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo I s n X → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo I s n X → I.Codes p t s → M.mem p X)
    (valueBound : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo I s n X →
      ∃ C₀, M.mem C₀ X ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n C₀ s)
    (ruleFixed : ∀ t, M.mem t T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t t e)
    (seedImage : YesMetaZFC.SetTheory.Ev_image_d I e A B) (hull : YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A H),
    ∃ K' J, YesMetaZFC.SetTheory.Ev_image_d I e H J ∧ YesMetaZFC.SetTheory.Fc_hull_d I ω Y T K' B J) := by
  exact ⟨
    @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_initial_order_minimum_trace_l,
    @YesMetaZFC.SetTheory.InnerModel.NoWoodin.source_assignment_value_bound_l,
    @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_skolem_reflected_finitary_hull_iteration_image_l⟩
