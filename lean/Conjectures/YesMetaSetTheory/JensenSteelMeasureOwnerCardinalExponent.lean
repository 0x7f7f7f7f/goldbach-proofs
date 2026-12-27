import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.Card.Arithmetic.Basic
import Conjectures.YesMetaSetTheory.JensenSteelMeasureOwnerCardinalExponent.PhalanxMeasureCardinalArithmetic

theorem Conjectures.YesMetaSetTheory.JensenSteelMeasureOwnerCardinalExponent :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let node := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let fnGraph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let powerIn := YesMetaZFC.SetTheory.FilterZF.Source_d (M := M)
  (∀ {ω κ K X R ν P e : M.Domain}
    (source : node ω κ K X R) (ord : M.IsOrdinal κ)
    (hν : M.mem ν X) (hP : M.mem P X) (he : M.mem e X)
    (power : powerIn X κ P) (enumerates : M.IsSetBijectionFromTo I e ν P),
    ∃ F j, M.mem F X ∧ M.mem j X ∧ (∀ f, M.mem f F ↔ M.mem f X ∧ fnGraph κ ν f) ∧
      M.IsSetBijectionFromTo I j ν F) ∧
  (∀ {ω κ K X R ν P e : M.Domain}
    (source : node ω κ K X R)
    (hν : M.mem ν X) (hP : M.mem P X) (he : M.mem e X)
    (power : powerIn X κ P) (enumerates : M.IsSetBijectionFromTo I e ν P),
    let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
    let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne
    let J := YesMetaZFC.SetTheory.Internal.rt_pair_l source.transitive ne Z.1 (source.algebra_l Kp).pair
    let a : N.Domain := ⟨κ, source.cardinal_mem⟩
    let b : N.Domain := ⟨ν, hν⟩
    N.IsCardinal J a → N.IsCardinal J b → N.IsCardinalExponentiation J b b a) ∧
  (∀ {ω κ K X R ν P e : M.Domain}
    (source : node ω κ K X R)
    (hν : M.mem ν X) (hP : M.mem P X) (he : M.mem e X)
    (power : powerIn X κ P) (enumerates : M.IsSetBijectionFromTo I e ν P),
    let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
    let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ne
    let J := YesMetaZFC.SetTheory.Internal.rt_pair_l source.transitive ne Z.1 (source.algebra_l Kp).pair
    let a : N.Domain := ⟨κ, source.cardinal_mem⟩
    let b : N.Domain := ⟨ν, hν⟩
    N.IsCardinal J a → N.IsCardinalSuccessor J b a →
      ∀ cut : N.Domain, N.IsCardinal J cut → N.mem b cut →
        ∃ δ : N.Domain, N.IsCardinalExponentiation J b b a ∧
          N.IsCardinalSuccessor J δ b ∧ (δ = cut ∨ N.mem δ cut)) := by
  intro M Z
  dsimp only
  constructor
  · intro ω κ K X R ν P e source ord hν hP he power enumerates
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_measure_power_function_space_l Z
      source ord hν hP he power enumerates
  · constructor
    · intro ω κ K X R ν P e source hν hP he power enumerates
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_measure_internal_cardinal_exponent_l Z
        source hν hP he power enumerates
    · intro ω κ K X R ν P e source hν hP he power enumerates
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_measure_exponent_successor_bound_l Z
        source hν hP he power enumerates
