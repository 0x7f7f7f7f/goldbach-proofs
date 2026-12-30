import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustSequenceDecoderExistence
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet

/-!
# Background power bounds for the robust sequence decoder

This file proves the local bounds for a successor background `Ω = θ⁺` with
`θ = 2^κ` and `κ` infinite.  The successor background is stated by the two
cardinal facts `θ ∈ Ω` and `α ≤ θ` for every `α ∈ Ω`; no function-space bound
is assumed.  All cardinal representatives and function spaces are constructed
inside the same ZFC object model.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Infinite cardinal multiplication absorbs `ω` on the right.  The reverse
injection pairs each cardinal element with the internal zero of `ω`. -/
theoremₛ infinite_cardinal_multiplication_omega_l
    {ω κ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ) :
    ∃ product, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) product κ ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ product := by
  have hκCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ κ :=
    ⟨hκ.1, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ⟩
  have hωCardinal := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω
  obtainₛ product, hProduct := ⟪κ × ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨left, right, square, hLeft, hRight, hSquare, hSquareCard⟩ :=
    ZF.infiniteCardinal_selfMultiplication (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hω hωCardinal hκ
  obtain ⟨_, leftMap⟩ := hLeft.2
  obtain ⟨_, rightMap⟩ := hRight.2
  obtain ⟨_, omegaMap⟩ := hκ.2
  obtain ⟨_, rightOmegaMap⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omegaMap rightMap.1
  obtain_dep ⟨toSquare, hToSquare⟩ :=
    ZF.exists_cartesianProductInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hProduct hSquare leftMap.1 rightOmegaMap
  obtain_dep ⟨squareMap, hSquareMap⟩ := hSquareCard.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨toCardinal, hToCardinal⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hToSquare hSquareMap.1
  obtain_dep ⟨zero, _, hZeroOmega⟩ := hω.1.1
  obtainₛ fromCardinal, fn, law :=
    ⟪input ∈ κ ↦ pair ∈ product | kpair0_sat_l(pair, input, zero)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total => exact fun input _ => (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total input zero
  case unique => exact fun _ _ _ _ hPair hPair' => (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique hPair hPair'
  case bound =>
    intro input pair hInput hPair
    exact (hProduct pair).mpr ⟨input, hInput, zero, hZeroOmega, hPair⟩
  have hFromCardinal : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) fromCardinal κ product := by
    refine ⟨fn, ?_⟩
    intro first second pair hFirst hSecond
    have hFirstCode := ((law first pair).mp hFirst).2
    have hSecondCode := ((law second pair).mp hSecond).2
    exact ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hFirstCode hSecondCode).1
  have hEquinumerous : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ product :=
    ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ⟨fromCardinal, hFromCardinal⟩
      ⟨toCardinal, hToCardinal⟩
  exact ⟨product, hProduct, hκCard.1, hEquinumerous⟩

/-- Currying and `κ · ω = κ` prove `(2^κ)^ω = 2^κ` with the actual
representative of `2^κ` supplied by the exponentiation datum. -/
theoremₛ infinite_twoExponentiation_omega_l
    {ω κ θ twoBase : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hθ : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ twoBase κ) :
    M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ θ ω := by
  have hωCardinal := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω
  have hωCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω :=
    ⟨hωCardinal, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω⟩
  obtain_dep ⟨cardinalProduct, hCardinalProduct, hCardinalProductCard⟩ :=
    infinite_cardinal_multiplication_omega_l V hω hκ
  obtain_dep ⟨two, exponent, thetaSet, hTwo, hExponent, hThetaSpace, hThetaCard⟩ := hθ
  obtainₛ power, hPower := ⟪ω ⟶ thetaSet⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ flatProduct, hFlatProduct := ⟪exponent × ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ flat, hFlat := ⟪flatProduct ⟶ two⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hCurry : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) power flat :=
    ZF.equinumerous_nestedFunctionSpace (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hThetaSpace hPower hFlatProduct hFlat
  obtain_dep ⟨_, hExponentToCardinal⟩ := hExponent.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨_, hOmegaIdentity⟩ := Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω
  have hProductEquinumerous : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) flatProduct cardinalProduct :=
    ZF.equinumerous_cartesianProduct (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hFlatProduct hCardinalProduct
      hExponentToCardinal hOmegaIdentity
  have hFlatExponent : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) flatProduct exponent :=
    hProductEquinumerous.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ((hCardinalProductCard.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))).trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hExponent.2)
  have hFlatTheta : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) flat thetaSet :=
    ZF.equinumerous_functionSpace (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hFlat hThetaSpace hFlatExponent
      (Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two)
  have hThetaPower : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ power :=
    ⟨hThetaCard.1, hThetaCard.2.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ((hCurry.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hFlatTheta).symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))))⟩
  exact ⟨thetaSet, ω, power, hThetaCard, hωCard, hPower, hThetaPower⟩

/-- The actual local producer.  Cardinal monotonicity bounds the cardinality
of `ω → α` by `(2^κ)^ω`, and the preceding theorem identifies that power with
`2^κ`. -/
theoremₛ omega_functionSpace_bounded_of_cardinalLe_l
    {ω κ θ twoBase α cardinal : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hθ : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ twoBase κ)
    (hAlpha : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) cardinal α)
    (hCardinalTheta : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) cardinal θ) :
    ∃ β space, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β θ ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β space ∧
      ∀ sequence, M.mem sequence space ↔ Fn0_d ω α sequence := by
  have hωCardinal := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω
  have hωCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω :=
    ⟨hωCardinal, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω⟩
  obtainₛ space, hSpace := ⟪ω ⟶ α⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨β, hβ⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V space
  have hBetaPower : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β cardinal ω :=
    ⟨α, ω, space, hAlpha, hωCard, hSpace, hβ⟩
  have hThetaPower : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ θ ω :=
    infinite_twoExponentiation_omega_l V hω hκ hθ
  have hBetaTheta : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β θ :=
    Structure.IsCardinalExponentiation.monotone_base (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hCardinalTheta hBetaPower hThetaPower
  refine ⟨β, space, hBetaTheta, hβ, ?_⟩
  intro sequence
  rw [hSpace sequence]
  exact ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)), fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V))⟩

/-- Construct the exponentiation datum `θ = 2^κ` from the actual power set of
`κ` and an actual two-element cardinal representative. -/
theoremₛ twoExponentiation_of_powerSet_l
    {κ two θ power twoSet zero one : M.Domain}
    (hPower : M.IsPowerSetOf power κ)
    (hκ : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ κ)
    (hθ : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ power)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one) :
    M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ two κ := by
  obtainₛ space, hSpace := ⟪κ ⟶ twoSet⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hPowerSpace : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) power space :=
    ZF.equinumerous_powerSet_functionSpace (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPower hTwoValues hZeroOne hSpace
  have hThetaSpace : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ space :=
    ⟨hθ.1, hθ.2.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPowerSpace⟩
  exact ⟨twoSet, κ, space, hTwo, hκ, hSpace, hThetaSpace⟩

/-- For initial ordinals, a cardinal injection is the corresponding ordinal
comparison.  This converts the proved `β ≤ θ` bound into `β ∈ θ⁺`. -/
theoremₛ cardinal_mem_of_cardinalLessOrEqual_l
    {β θ Ω : M.Domain}
    (hβ : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β β) (hθ : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ θ)
    (hBetaTheta : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β θ)
    (hThetaOmega : M.mem θ Ω) (hOmega : M.IsOrdinal Ω) :
    M.mem β Ω := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hβ.1.1 hθ.1.1 with hEq | hLess | hGreater
  · subst θ
    exact hThetaOmega
  · exact hOmega.transitive θ hThetaOmega β hLess
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hβ.1 hGreater hBetaTheta).elim

/-- Local power bounds for the explicit successor background `Ω = θ⁺`,
where `θ = 2^κ` and `κ` is infinite.  `hThetaOmega` and `hSuccessorCover`
are precisely the two cardinal facts that `Ω` is the successor cardinal of
`θ`; they are not function-space hypotheses. -/
theoremₛ js_robust_power_bounds_of_successor_background_l
    {ω κ θ twoBase Ω : M.Domain}
    (hω : M.IsOmega ω) (_ωΩ : M.mem ω Ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hθ : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ twoBase κ)
    (hThetaOmega : M.mem θ Ω)
    (hSuccessorCover : ∀ α, M.mem α Ω → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α θ) :
    ∀ α, M.mem α Ω → ∃ β space,
      M.mem β Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β space ∧
      ∀ sequence, M.mem sequence space ↔ Fn0_d ω α sequence := by
  have hOrdinal := hΩ.isCardinal.1
  intro α hAlpha
  obtain_dep ⟨cardinal, hCardinal⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V α
  have hThetaSelf : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ θ := by
    obtain_dep ⟨_, _, _, _, _, _, hThetaCard⟩ := hθ
    exact ⟨hThetaCard.1, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ⟩
  obtain_dep ⟨alphaMap, hAlphaMap⟩ := hSuccessorCover α hAlpha
  obtain_dep ⟨cardinalMap, hCardinalMap⟩ := hCardinal.2
  obtain_dep ⟨toTheta, hToTheta⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hCardinalMap.1 hAlphaMap
  obtain_dep ⟨β, space, hBetaTheta, hBeta, hSpace⟩ :=
    omega_functionSpace_bounded_of_cardinalLe_l V hω hκ hθ hCardinal ⟨toTheta, hToTheta⟩
  have hBetaSelf : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β β :=
    ⟨hBeta.1, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β⟩
  have hBetaOmega : M.mem β Ω :=
    cardinal_mem_of_cardinalLessOrEqual_l V hBetaSelf hThetaSelf hBetaTheta hThetaOmega hOrdinal
  exact ⟨β, space, hBetaOmega, hBeta, hSpace⟩

/-- Concrete producer for `Ω = (2^κ)^+`.  The cardinal `θ` is represented by
the actual power set of `κ`; the two-element base is given by `twoSet`. -/
theoremₛ js_robust_power_bounds_of_twoPower_successor_background_l
    {ω κ two θ Ω power twoSet zero one : M.Domain}
    (hω : M.IsOmega ω) (ωΩ : M.mem ω Ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hPower : M.IsPowerSetOf power κ)
    (hθ : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ power)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (hThetaOmega : M.mem θ Ω)
    (hSuccessorCover : ∀ α, M.mem α Ω → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α θ) :
    ∀ α, M.mem α Ω → ∃ β space,
      M.mem β Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β space ∧
      ∀ sequence, M.mem sequence space ↔ Fn0_d ω α sequence := by
  have hκCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ κ :=
    ⟨hκ.1, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ⟩
  have hθPower : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ two κ :=
    twoExponentiation_of_powerSet_l V hPower hκCard hθ hTwo hTwoValues hZeroOne
  exact js_robust_power_bounds_of_successor_background_l V hω ωΩ hΩ hκ hθPower
    hThetaOmega hSuccessorCover

/-- Actual consumer of the producer: the existing robust sequence decoder is
applied without adding or weakening any of its hypotheses. -/
theoremₛ js_robust_sequence_decoder_of_successor_background_l
    {ω κ θ twoBase Ω : M.Domain}
    (hω : M.IsOmega ω) (ωΩ : M.mem ω Ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hθ : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ twoBase κ)
    (hThetaOmega : M.mem θ Ω)
    (hSuccessorCover : ∀ α, M.mem α Ω → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α θ) :
    ∃ sequences codes decoder,
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sequences ω Ω ∧ M.MemberSubset codes Ω ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) decoder codes sequences ∧
      ∀ α, M.mem α Ω → ∃ b, M.mem b Ω ∧
        Js_robust_decoder_bounds_d ω decoder α b := by
  exact js_robust_sequence_decoder_from_power_bounds_l V hω ωΩ hΩ
    (js_robust_power_bounds_of_successor_background_l V hω ωΩ hΩ hκ hθ
      hThetaOmega hSuccessorCover)

/-- Actual decoder consumer for the concrete `Ω = (2^κ)^+` background. -/
theoremₛ js_robust_sequence_decoder_of_twoPower_successor_background_l
    {ω κ two θ Ω power twoSet zero one : M.Domain}
    (hω : M.IsOmega ω) (ωΩ : M.mem ω Ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hPower : M.IsPowerSetOf power κ)
    (hθ : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ power)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (hThetaOmega : M.mem θ Ω)
    (hSuccessorCover : ∀ α, M.mem α Ω → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α θ) :
    ∃ sequences codes decoder,
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sequences ω Ω ∧ M.MemberSubset codes Ω ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) decoder codes sequences ∧
      ∀ α, M.mem α Ω → ∃ b, M.mem b Ω ∧
        Js_robust_decoder_bounds_d ω decoder α b := by
  have hκCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ κ :=
    ⟨hκ.1, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ⟩
  have hθPower : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ two κ :=
    twoExponentiation_of_powerSet_l V hPower hκCard hθ hTwo hTwoValues hZeroOne
  exact js_robust_sequence_decoder_of_successor_background_l V hω ωΩ hΩ hκ hθPower
    hThetaOmega hSuccessorCover

/-- The same producer also feeds the existing stationary-thinning consumer. -/
theoremₛ js_robust_bounded_sequence_thinning_of_successor_background_l
    {ω κ θ twoBase Ω τ Q S values : M.Domain}
    (hω : M.IsOmega ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ)
    (hθ : M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) θ twoBase κ)
    (hThetaOmega : M.mem θ Ω)
    (hSuccessorCover : ∀ α, M.mem α Ω → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α θ)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS : Oc_stationary_d Ω S)
    (hcfS : ∀ ν, M.mem ν S → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ ν)
    (hvalues : Fn0_d S Q values)
    (seqBound : ∀ ν sequence, Rd_entry_d ν sequence values → Fn0_d ω ν sequence) :
    ∃ decoder D T code fibre graph,
      Oc_club_d Ω D ∧ Oc_stationary_d Ω T ∧ M.MemberSubset T S ∧ M.MemberSubset T D ∧
      M.mem code Ω ∧ Oc_stationary_d Ω fibre ∧ M.MemberSubset fibre T ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph T Ω ∧
      (∀ ν candidate, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν candidate graph ↔
        M.mem ν T ∧ Js_robust_countable_least_code_d values decoder ν candidate) ∧
      (∀ ν, M.mem ν fibre → Rd_entry_d ν code graph) ∧
      (∀ ν ξ sequence sequence', M.mem ν fibre → M.mem ξ fibre →
        Rd_entry_d ν sequence values → Rd_entry_d ξ sequence' values →
        sequence = sequence') := by
  exact js_robust_bounded_sequence_thinning_from_power_bounds_l V hω ωΩ hΩ hτ ωτ
    hS hcfS hvalues seqBound
    (js_robust_power_bounds_of_successor_background_l V hω ωΩ hΩ hκ hθ
      hThetaOmega hSuccessorCover)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
