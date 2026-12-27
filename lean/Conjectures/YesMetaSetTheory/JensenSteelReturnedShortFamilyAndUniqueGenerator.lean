import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortFamily
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortFamilyAndUniqueGenerator.PhalanxMeasureShortCoordinateAtoms
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortFamilyAndUniqueGenerator.PhalanxMeasureShortGenerator

theorem Conjectures.YesMetaSetTheory.JensenSteelReturnedShortFamilyAndUniqueGenerator :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let node := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fnGraph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let powerIn := YesMetaZFC.SetTheory.FilterZF.Source_d (M := M)
  let normalMeasure := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  (∀ {ω κ K L X R U P T B C : M.Domain}
    (source : node ω κ K X R) (measure : normalMeasure X κ U)
    (lim : M.IsLimitOrdinal κ) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : powerIn X κ P)
    (hT : M.mem T X) (finite : YesMetaZFC.SetTheory.Fseq_space_d I ω κ T)
    (hB : M.mem B X) (powers : powerIn X T B) (hC : M.mem C X) (families : powerIn X B C),
    ∃ F, M.mem F X ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X F ∧
      YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ L X F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω κ L F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_positive_d ω κ X F) ∧
  (∀ {ω κ K X R L F c d Y S j κ' : M.Domain}
    (source : node ω κ K X R) (ord : M.IsOrdinal κ) (hL : M.mem L X)
    (succ : M.SuccessorOf L κ) (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X F) (atoms : YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω κ L F) (normal : YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ L X F)
    (principal : YesMetaZFC.SetTheory.LargeCardinal.Ep_positive_d ω κ X F) (hm : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (hn : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L F c d j) (hκj : entry κ κ' j),
    YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j κ κ' ∧
      ∃ J O A B p T V q C W i e,
        YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J O A B p T V ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d B p T V q C W ∧
        YesMetaZFC.SetTheory.Wc_graph_d C W e ∧ M.IsSetBijectionFromTo I e C Y ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_constants_d X q i ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d i e j ∧
        (∀ α, M.mem α L → ∃ a f, YesMetaZFC.SetTheory.LargeCardinal.Ep_value_d q e a f α) ∧
        ∀ α, (M.mem α L ∧ ¬ ∃ n a f, M.mem n ω ∧ fnGraph n α a ∧
          YesMetaZFC.SetTheory.LargeCardinal.Ep_value_d q e a f α) ↔ α = κ) := by
  intro M Z
  dsimp only
  constructor
  · intro ω κ K L X R U P T B C source measure lim hL succ hP power hT finite hB powers hC families
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_measure_short_family_seed_l Z
      source measure lim hL succ hP power hT finite hB powers hC families
  · intro ω κ K X R L F c d Y S j κ' source ord hL succ family coherent atoms normal principal hm hn ultra hκj
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_measure_short_generator_l Z
      source ord hL succ family coherent atoms normal principal hm hn ultra hκj
