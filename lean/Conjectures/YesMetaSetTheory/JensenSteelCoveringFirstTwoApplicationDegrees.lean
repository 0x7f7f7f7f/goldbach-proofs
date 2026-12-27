import Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree.CoveringPrototypeProjectum
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSharedLayer
import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstTwoApplicationDegrees.CoveringProjectumCardinalReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstTwoApplicationDegrees :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp
  let lowestProjectum (ω F ν : M.Domain) :=
    (∃ i, M.mem i ω ∧ entry i ν F) ∧ ∀ i ρ, entry i ρ F → M.MemberSubset ν ρ
  let degree (ω F ν lam n : M.Domain) :=
    (n = ω ∧ M.mem lam ν) ∨
      (¬ M.mem lam ν ∧ ∃ j p q, M.mem n ω ∧ M.mem j ω ∧ M.SuccessorOf j n ∧
        entry n p F ∧ entry j q F ∧ M.mem lam p ∧ ¬ M.mem lam q ∧
        ∀ i ρ, M.mem n i → entry i ρ F → ¬ M.mem lam ρ)
  ∀ {ω κ c W R lam E μ τ V A a X F ν one two r : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ c W R)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : layer E μ W) (acc : acceptable E μ)
    (τμ : M.mem τ μ) (reflectedLow : layer E τ V) (prototypeLow : layer A τ V)
    (sharedHeight : height lam V) (indexBound : M.MemberSubset τ a)
    (oa : M.IsOrdinal a) (level : layer A a X) (prototypeAcc : acceptable A a)
    (data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : lowestProjectum ω F ν)
    (first : M.IsOrdinalOne one) (second : M.SuccessorOf two one)
    (secondRow : entry two r F) (secondLow : M.mem r lam),
    ∃ n j p q, (M.SuccessorOf one n ∨ n = one) ∧ M.SuccessorOf j n ∧
      entry n p F ∧ entry j q F ∧ M.MemberSubset lam p ∧
      M.mem q lam ∧ M.MemberSubset q κ ∧ degree ω F ν κ n ∧
      ∃ b d Y P S u, layer A b Y ∧ height p Y ∧
        YesMetaZFC.SetTheory.Internal.Spred_d I d Y P S ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_p1_d Kp ω d Y q u ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_closed_d P Y ∧ (p = lam → b = τ ∧ Y = V) ∧
        (height lam X → p = lam ∧ b = τ ∧ Y = V ∧ ∀ k, ¬ degree ω F ν lam k) := by
  intro M Z
  dsimp only
  intro ω κ c W R lam E μ τ V A a X F ν one two r
  intro source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight indexBound
  intro oa level prototypeAcc data lowest first second secondRow secondLow
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d.reflected_application_degree_first_two_l
    Z source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight indexBound
    oa level prototypeAcc data lowest first second secondRow secondLow
