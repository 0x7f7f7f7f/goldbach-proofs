import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreWeaselFirstArrow.LocalCoreComparisonBranch

theorem Conjectures.YesMetaSetTheory.JensenSteelLocalCoreWeaselFirstArrow :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let iterMap := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let actualMaps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  ∀ {ω zero one β T Q G E A Degrees N L D α t h : M.Domain}
      (tree : tables one β T Q G E A Degrees N L D)
      (maps : actualMaps ω one T Q G D)
      (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
      (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N) (exchange : entry zero α N)
      (afterRoots : M.mem one t) (terminal : iterMap G zero t h),
      ∃ s i p f g, M.mem one s ∧ M.SuccessorOf s i ∧ YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T zero s ∧ entry s t T ∧
        entry i p E ∧ iterMap G zero s f ∧ iterMap G s t g ∧
        (∀ κ ℓ F, YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ℓ F → M.mem κ α) ∧
        ∀ x y z, entry x y f → entry y z g → entry x z h := by
  intro M Z
  dsimp only
  intro ω zero one β T Q G E A Degrees N L D α t h
  intro tree maps empty second first exchange afterRoots terminal
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_weasel_first_arrow_l Z
    tree maps empty second first exchange afterRoots terminal
