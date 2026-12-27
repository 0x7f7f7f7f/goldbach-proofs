import Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree.CoveringPrototypeProjectum
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSharedLayer
import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.CoveringProjectumCardinalReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let maxDegree := fun (ω F ν lam n : M.Domain) =>
    (n = ω ∧ M.mem lam ν) ∨
      (¬ M.mem lam ν ∧ ∃ j p q, M.mem n ω ∧ M.mem j ω ∧
        M.SuccessorOf j n ∧ entry n p F ∧ entry j q F ∧
        M.mem lam p ∧ ¬ M.mem lam q ∧
        ∀ i ρ, M.mem n i → entry i ρ F → ¬ M.mem lam ρ)
  ∀ {ω κ c W R lam E μ τ V A a X F ν n : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ c W R)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : layer E μ W)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d K E μ)
    (τμ : M.mem τ μ) (reflectedLow : layer E τ V) (prototypeLow : layer A τ V)
    (sharedHeight : height lam V)
    (oa : M.IsOrdinal a) (level : layer A a X)
    (data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d Z ω A a X F)
    (degree : maxDegree ω F ν lam n) (finite : M.mem n ω)
    (masterClosed : ∀ {m p b d Y u b' Y' P e S}, M.SuccessorOf n m → entry n p F →
      YesMetaZFC.SetTheory.InnerModel.Ra_r1_d K ω A b d Y p u b' Y' P e S →
      YesMetaZFC.SetTheory.InnerModel.Ra_closed_d P Y'),
    ∃ j p q, M.SuccessorOf j n ∧ entry n p F ∧ entry j q F ∧
      M.mem lam p ∧ M.mem κ p ∧ (q = lam ∨ M.mem q lam ∧ M.MemberSubset q κ) := by
  intro M Z
  dsimp only
  intro ω κ c W R lam E μ τ V A a X F ν n
  intro source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight
  intro oa level data degree finite masterClosed
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d.reflected_degree_bound_l
    Z source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight oa level data
    degree finite masterClosed
