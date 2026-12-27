import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.CoveringPrototypeDegree
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSharedLayer
import Conjectures.YesMetaSetTheory.JensenSteelCoveringFiniteApplicationDegree.CoveringProjectumCardinalReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringFiniteApplicationDegree :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp
  let closed := YesMetaZFC.SetTheory.InnerModel.Ra_closed_d (M := M)
  let degree := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_largest_degree_d (M := M)
  ∀ {ω κ c W R lam E μ τ V A a X F ν : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ c W R)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : layer E μ W) (acc : acceptable E μ)
    (τμ : M.mem τ μ) (reflectedLow : layer E τ V) (prototypeLow : layer A τ V)
    (sharedHeight : height lam V) (indexBound : M.MemberSubset τ a)
    (oa : M.IsOrdinal a) (level : layer A a X) (prototypeAcc : acceptable A a)
    (data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_omega_projectum_d ω F ν)
    (low : M.mem ν lam)
    (masterClosed : ∀ {m n p b d Y u b' Y' P e S}, M.SuccessorOf n m →
      (∃ x, M.mem x m) → entry n p F →
      YesMetaZFC.SetTheory.InnerModel.Ra_r1_d Kp ω A b d Y p u b' Y' P e S → closed P Y'),
    ∃ n, M.mem n ω ∧ degree ω F ν κ n ∧
      ∃ j p q b d Y P S u, M.SuccessorOf j n ∧
        entry n p F ∧ entry j q F ∧ M.MemberSubset lam p ∧
        M.mem q lam ∧ M.MemberSubset q κ ∧ layer A b Y ∧ height p Y ∧
        YesMetaZFC.SetTheory.Internal.Spred_d I d Y P S ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_p1_d Kp ω d Y q u ∧ closed P Y ∧
        (∀ i ρ, M.mem i j → entry i ρ F → M.MemberSubset lam ρ) ∧
        (M.mem lam p ↔ degree ω F ν lam n) ∧
        (p = lam → b = τ ∧ Y = V) ∧
        (height lam X → p = lam ∧ b = τ ∧ Y = V ∧ ∀ k, ¬ degree ω F ν lam k) := by
  intro M Z
  dsimp only
  intro ω κ c W R lam E μ τ V A a X F ν
  intro source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight indexBound
  intro oa level prototypeAcc data lowest low masterClosed
  obtain ⟨n, certificate⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d.reflected_application_degree_l
      Z source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight indexBound
        oa level prototypeAcc data lowest low masterClosed
  exact ⟨n, certificate.finite, certificate.degree, certificate.reduct⟩
